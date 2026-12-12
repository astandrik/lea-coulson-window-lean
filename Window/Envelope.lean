import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Numerator underlying the exceptional coefficient window. -/
def base (x : ℝ) := Real.exp ((x - 1) * Real.log (1 - x))

def poly (x : ℝ) := 1 + x - x^3/2 - x^4/3 - x^5/12
def rem (x : ℝ) := (base x - poly x) / x^6

/-- Two comparison polynomials, scaled by 240 to keep their coefficients integral. -/
def S (r x : ℝ) :=
  240 + 240*x - 120*x^3 - 80*x^4 - 20*x^5 + 2*x^6 + r*x^7
def D (r x : ℝ) :=
  240 - 360*x^2 - 320*x^3 - 100*x^4 + 12*x^5 + 7*r*x^6
def DD (r x : ℝ) :=
  -720*x - 960*x^2 - 400*x^3 + 60*x^4 + 42*r*x^5
def numerator (r x : ℝ) :=
  S r x ^ 2 + (1-x) * (S r x * DD r x - D r x ^ 2)

private theorem derivS (r x : ℝ) : HasDerivAt (S r) (D r x) x := by
  have t := hasDerivAt_id' x
  have dh := (((((((t.const_mul 240).const_add 240).sub
    ((t.fun_pow 3).const_mul 120)).sub ((t.fun_pow 4).const_mul 80)).sub
    ((t.fun_pow 5).const_mul 20)).add ((t.fun_pow 6).const_mul 2)).add
    ((t.fun_pow 7).const_mul r))
  unfold S D
  convert dh using 1 <;> first | rfl | (dsimp; norm_num; ring)

private theorem derivD (r x : ℝ) : HasDerivAt (D r) (DD r x) x := by
  have t := hasDerivAt_id' x
  have dh := ((((((t.fun_pow 2).const_mul 360).const_sub 240).sub
    ((t.fun_pow 3).const_mul 320)).sub ((t.fun_pow 4).const_mul 100)).add
    ((t.fun_pow 5).const_mul 12)).add ((t.fun_pow 6).const_mul (7*r))
  unfold D DD
  convert dh using 1 <;> first | rfl | (dsimp; norm_num; ring)

theorem positiveS {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hi : x ≤ 1) : 0 < S r x := by
  unfold S
  linarith only [hx, pow_le_one₀ hx hi (n := 3), pow_le_one₀ hx hi (n := 4),
    pow_le_one₀ hx hi (n := 5), pow_nonneg hx 6, mul_nonneg hr (pow_nonneg hx 7)]

private def H (r x : ℝ) := Real.log (S r x) - Real.log 240 - (x-1)*Real.log (1-x)
private def J (r x : ℝ) := D r x / S r x - Real.log (1-x) - 1
private def J' (r x : ℝ) := numerator r x / ((1-x) * S r x ^ 2)

private theorem derivH {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hi : x < 1) :
    HasDerivAt (H r) (J r x) x := by
  have t := hasDerivAt_id' x
  have hn : 1-x ≠ 0 := by linarith
  have dh := (((derivS r x).log (positiveS hr hx hi.le).ne').sub_const (Real.log 240)).sub
    ((t.sub_const 1).mul ((t.const_sub 1).log hn))
  unfold H J
  have hs := (positiveS hr hx hi.le).ne'
  convert dh using 1 <;> first | rfl | (field_simp; ring)

private theorem derivJ {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hi : x < 1) :
    HasDerivAt (J r) (J' r x) x := by
  have t := hasDerivAt_id' x
  have hn : 1-x ≠ 0 := by linarith
  have hs := (positiveS hr hx hi.le).ne'
  have dh := (((derivD r x).fun_div (derivS r x) hs).sub ((t.const_sub 1).log hn)).sub_const 1
  unfold J J' numerator
  convert dh using 1 <;> first | rfl | (field_simp; ring)

/-- Mean-value theorem with a supplied derivative on the closed interval. -/
theorem slope {f d : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (diff : ∀ t ∈ Icc a b, HasDerivAt f (d t) t) :
    ∃ t ∈ Ioo a b, d t = (f b - f a)/(b-a) := by
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f ab
    (fun z hz => (diff z hz).continuousAt.continuousWithinAt)
    (fun z hz => (diff z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  exact ⟨t,ht,(diff t (Ioo_subset_Icc_self ht)).deriv.symm.trans e⟩

private theorem comparison {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hi : x < 1) :
    ∃ t ∈ Ioo (0:ℝ) x, ∃ c : ℝ, 0 < c ∧ H r x = numerator r t * c := by
  obtain ⟨u,hu,first⟩ := slope hx (f := H r) (d := J r)
    (fun _ hz => derivH hr hz.1 (lt_of_le_of_lt hz.2 hi))
  obtain ⟨t,ht,second⟩ := slope hu.1 (f := J r) (d := J' r)
    (fun _ hz => derivJ hr hz.1 (lt_of_le_of_lt hz.2 (hu.2.trans hi)))
  have ht1 := ht.2.trans (hu.2.trans hi)
  have hu0 := hu.1
  have ht0 := ht.1
  have hs := positiveS hr ht0.le ht1.le
  have den : 0 < (1-t) * S r t ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hs)
  have f0 : H r 0 = 0 := by simp [H,S]
  have g0 : J r 0 = 0 := by norm_num [J,S,D]
  rw [f0,sub_zero,sub_zero] at first
  rw [g0,sub_zero,sub_zero] at second
  refine ⟨t,⟨ht0,ht.2.trans hu.2⟩,u*x/((1-t)*S r t^2),by positivity,?_⟩
  rw [← (eq_div_iff hx.ne').mp first, ← (eq_div_iff hu0.ne').mp second]
  unfold J'
  ring

private theorem num_lo {x : ℝ} (h : 0 < x) (t : x ≤ 1/6) : numerator 1 x < 0 := by
  have eq : numerator 1 x = x^5 * (-10080 + 16160*x + 36320*x^2 + 22720*x^3 +
      5040*x^4 - 584*x^5 - 400*x^6 - 19*x^7 + 11*x^8 + x^9) := by
    unfold numerator S D DD
    ring
  rw [eq]
  apply mul_neg_of_pos_of_neg (by positivity)
  have a (k : ℕ) := pow_le_pow_left₀ h.le t k
  linarith only [t,a 2,a 3,a 4,a 8,a 9,pow_nonneg h.le 5,pow_nonneg h.le 6,pow_nonneg h.le 7]

private theorem num_hi {x : ℝ} (h : 0 < x) (t : x ≤ 1/6) : 0 < numerator 2 x := by
  have eq : numerator 2 x = x^6 * (12800 + 30080*x + 22480*x^2 + 5920*x^3 -
      824*x^4 - 744*x^5 - 56*x^6 + 36*x^7 + 4*x^8) := by
    unfold numerator S D DD
    ring
  rw [eq]
  apply mul_pos (by positivity)
  have a (k : ℕ) := pow_le_pow_left₀ h.le t k
  linarith only [h, pow_nonneg h.le 2,pow_nonneg h.le 3,a 4,a 5,a 6,
    pow_nonneg h.le 7,pow_nonneg h.le 8]

private theorem log_form {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hi : x < 1) :
    H r x = Real.log (S r x / 240) - Real.log (base x) := by
  rw [H,base,Real.log_exp,Real.log_div (positiveS hr hx.le hi.le).ne' (by norm_num)]

theorem sandwich {x : ℝ} (h : 0 < x) (hx : x ≤ 1/6) :
    1/120 + x/240 < rem x ∧ rem x < 1/120 + x/120 := by
  have t : x < 1 := by linarith
  have pos : 0 < base x := Real.exp_pos _
  obtain ⟨u,hu,c,hc,lo⟩ := comparison (r := 1) (by norm_num) h t
  obtain ⟨v,hv,d,hd,hi⟩ := comparison (r := 2) (by norm_num) h t
  have a : H 1 x < 0 := lo.trans_lt (mul_neg_of_neg_of_pos (num_lo hu.1 (hu.2.le.trans hx)) hc)
  have b : 0 < H 2 x := hi.symm ▸ mul_pos (num_hi hv.1 (hv.2.le.trans hx)) hd
  rw [log_form (by norm_num) h t,sub_neg] at a
  rw [log_form (by norm_num) h t,sub_pos] at b
  have pa : 0 < S 1 x / 240 := div_pos (positiveS (by norm_num) h.le t.le) (by norm_num)
  have pb : 0 < S 2 x / 240 := div_pos (positiveS (by norm_num) h.le t.le) (by norm_num)
  have la := (Real.log_lt_log_iff pa pos).mp a
  have lb := (Real.log_lt_log_iff pos pb).mp b
  rw [rem,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  unfold S at la lb
  unfold poly
  constructor <;> linarith only [la,lb]

end TerminalWindow

