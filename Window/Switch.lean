import Window.Shape
import Window.Minimax

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- f is the normalized penultimate coefficient minus the final one. -/
def crossing (f : ℝ → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ g : ℝ, 0 < g → (f g < 0 ↔ g < c) ∧ (0 < f g ↔ c < g)

theorem crossing_unique {f : ℝ → ℝ} {a c : ℝ} (ha : crossing f a) (hc : crossing f c) :
    a = c := by
  rcases lt_trichotomy a c with h|h|h
  · have hp := ha.1.trans_lt h
    exact (lt_irrefl c ((hc.2 c hp).2.mp ((ha.2 c hp).2.mpr h))).elim
  · exact h
  · have hp := hc.1.trans_lt h
    exact (lt_irrefl a ((ha.2 a hp).2.mp ((hc.2 a hp).2.mpr h))).elim

/-- A fixed cutoff for all positive exponents, including the zero-slope boundary. -/
theorem crossing_exists {f d : ℝ → ℝ} (zero : f 0 = 0) (one : 0 < f 1)
    (diff : ∀ t, HasDerivAt f (d t) t) (mono : StrictMono d) (cont : Continuous d) :
    ∃ c ∈ Ico (0:ℝ) 1, crossing f c ∧ (c = 0 ↔ 0 ≤ d 0) := by
  have between (t : ℝ) (ht : 0 < t) : d 0 < f t/t ∧ f t/t < d t := by
    obtain ⟨z,hz,eq⟩ := slope ht (fun x _ => diff x)
    rw [zero, sub_zero, sub_zero] at eq
    exact ⟨(mono hz.1).trans_eq eq,eq.symm.trans_lt (mono hz.2)⟩
  have ratios : StrictMonoOn (fun t => f t / t) (Ioi (0:ℝ)) := by
    intro u hu v _ huv
    obtain ⟨z,hz,eq⟩ := slope huv (fun x _ => diff x)
    have pos : 0 < u := hu
    have grow := (between u pos).2.trans (mono hz.1)
    rw [eq,div_lt_div_iff₀ pos (sub_pos.mpr huv)] at grow
    change f u / u < f v / v
    rw [div_lt_div_iff₀ pos (pos.trans huv)]
    nlinarith
  by_cases h : 0 ≤ d 0
  · refine ⟨0,⟨le_rfl,zero_lt_one⟩,⟨le_rfl,?_⟩,iff_of_true rfl h⟩
    intro g hg
    have v := h.trans_lt (between g hg).1
    have hf := (lt_div_iff₀ hg).mp v
    rw [zero_mul] at hf
    exact ⟨iff_of_false hf.not_gt hg.not_gt,iff_of_true hf hg⟩
  have d1 : 0 < d 1 := by simpa using one.trans_le (show f 1 ≤ d 1 by
    simpa using (between 1 zero_lt_one).2.le)
  obtain ⟨x,hx,dx⟩ := intermediate_value_Icc (zero_le_one' ℝ) cont.continuousOn
    (show (0:ℝ) ∈ Icc (d 0) (d 1) from ⟨le_of_not_ge h,d1.le⟩)
  have xp : 0 < x := by
    rcases hx.1.eq_or_lt with e|e
    · exact (h ((congrArg d e).trans dx).ge).elim
    · exact e
  have fx := (between x xp).2
  rw [dx,div_lt_iff₀ xp,zero_mul] at fx
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (diff t).continuousAt
  obtain ⟨c,hc,fc⟩ := intermediate_value_Icc hx.2 cf.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f 1) from ⟨fx.le,one.le⟩)
  have cp := xp.trans_le hc.1
  have ct : c < 1 := lt_of_le_of_ne hc.2 (fun eq => one.ne' (eq ▸ fc))
  refine ⟨c,⟨cp.le,ct⟩,⟨cp.le,?_⟩,iff_of_false cp.ne' h⟩
  intro g hg
  have a := ratios.lt_iff_lt (show g ∈ Ioi (0:ℝ) from hg) (show c ∈ Ioi (0:ℝ) from cp)
  have b' := ratios.lt_iff_lt (show c ∈ Ioi (0:ℝ) from cp) (show g ∈ Ioi (0:ℝ) from hg)
  simpa only [fc,zero_div,div_lt_iff₀ hg,lt_div_iff₀ hg,zero_mul] using And.intro a b'

def phi (a w L g : ℝ) := w * (Real.exp (a*g) - 1) + Real.exp (-L*g) - 1

private theorem phi_diff {a w L : ℝ} (ha : 0 < a) (hw : 0 < w) (hL : 0 ≤ L) :
    ∃ d : ℝ → ℝ, d 0 = w*a - L ∧ (∀ t, HasDerivAt (phi a w L) (d t) t) ∧
      StrictMono d ∧ Continuous d := by
  let d := fun t : ℝ => w * (Real.exp (a*t) * a) + Real.exp (-L*t) * (-L)
  refine ⟨d,by simp [d,sub_eq_add_neg],?_,?_,by unfold d; fun_prop⟩
  · intro t
    have e (b : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (b*y)) (Real.exp (b*t)*b) t := by
      simpa using ((hasDerivAt_id' t).const_mul b).exp
    exact ((((e a).sub_const 1).const_mul w).add (e (-L))).sub_const 1
  intro t u lt
  have e := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left lt ha)
  have f := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left lt.le (neg_nonpos.mpr hL))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right e ha) hw)
    (mul_le_mul_of_nonpos_right f (neg_nonpos.mpr hL))

def test (k : ℕ) (d : ℝ) :=
  phi (Real.log k - Real.log ((k:ℝ)-1)) (((k:ℝ)-1)/k)
    (Real.log ((k:ℝ)+d) - Real.log k)

theorem normalized {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) (g : ℝ) :
    psi g ((k:ℝ)-1) - last k d g = (k:ℝ) * (k:ℝ)^(-g) * test k d g := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hm : (0:ℝ) < (k:ℝ)-1 := by linarith
  have hp' := add_pos_of_pos_of_nonneg hp hd
  have x : ((k:ℝ)-1)^(-g) = (k:ℝ)^(-g) * Real.exp ((Real.log k-Real.log ((k:ℝ)-1))*g) := by
    rw [Real.rpow_def_of_pos hm,Real.rpow_def_of_pos hp,← Real.exp_add]
    congr 1; ring
  have y : ((k:ℝ)+d)^(-g) = (k:ℝ)^(-g) *
      Real.exp (-(Real.log ((k:ℝ)+d)-Real.log k)*g) := by
    rw [Real.rpow_def_of_pos hp',Real.rpow_def_of_pos hp,← Real.exp_add]
    congr 1; ring
  rw [psi,last,sub_add_cancel,x,y,test,phi]
  field_simp
  ring

private theorem test_one {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    0 < test k d 1 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hm : (0:ℝ) < (k:ℝ)-1 := by linarith
  have cmp : last k d 1 ≤ last k 1 1 :=
    (last_mono hp zero_lt_one).monotoneOn hd.1 (show (1:ℝ) ∈ Ici 0 by simp) hd.2
  have small : last k 1 1 < psi 1 ((k:ℝ)-1) := by
    rw [last,psi,sub_add_cancel,Real.rpow_neg_one,Real.rpow_neg_one,Real.rpow_neg_one]
    field_simp
    nlinarith
  have p := sub_pos.mpr (cmp.trans_lt small)
  rwa [normalized hk hd.1 1,mul_pos_iff_of_pos_left (by positivity)] at p

theorem zero_test {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ ((k:ℝ)-1)/k * (Real.log k - Real.log ((k:ℝ)-1)) -
      (Real.log ((k:ℝ)+d) - Real.log k) ↔ d ≤ cutoff k := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hm : (0:ℝ) < (k:ℝ)-1 := by linarith
  have x : 1-X k = ((k:ℝ)-1) / k := by unfold X; field_simp
  have e : base (X k) = Real.exp ((((k:ℝ)-1)/k) * (Real.log k - Real.log ((k:ℝ)-1))) := by
    rw [base,show X k-1 = -(1-X k) by ring,x,Real.log_div hm.ne' hp.ne']
    congr 1; ring
  rw [cutoff,e,sub_nonneg,sub_le_iff_le_add, ← Real.exp_le_exp,
    Real.exp_log (add_pos_of_pos_of_nonneg hp hd), Real.exp_add,Real.exp_log hp]
  constructor <;> intro hy <;> linarith

theorem cutoff_exists {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    ∃ c ∈ Ico (0:ℝ) 1, crossing (test k d) c ∧ (c = 0 ↔ d ≤ cutoff k) := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hm : (0:ℝ) < (k:ℝ)-1 := by linarith
  have hg := sub_pos.mpr (Real.log_lt_log hm (by linarith : (k:ℝ)-1 < k))
  have hl := sub_nonneg.mpr (Real.log_le_log hp (le_add_of_nonneg_right hd.1))
  obtain ⟨D',v,der,mono,cont⟩ := phi_diff hg (div_pos hm hp) hl
  obtain ⟨c,hc,sign,eq⟩ := crossing_exists (f := test k d) (by simp [test,phi])
    (test_one hk hd) der mono cont
  rw [v,zero_test hk hd.1] at eq
  exact ⟨c,hc,sign,eq⟩

/-- At d=1 this is the ordinary step between K-1 and K. -/
def tau (k : ℕ) (d : ℝ) :=
  if h : 2 ≤ k ∧ d ∈ Icc (0:ℝ) 1 then (cutoff_exists h.1 h.2).choose else 0

theorem tau_spec {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    tau k d ∈ Ico (0:ℝ) 1 ∧ crossing (test k d) (tau k d) ∧ (tau k d = 0 ↔ d ≤ cutoff k) := by
  rw [tau,dif_pos (And.intro hk hd)]
  exact (cutoff_exists hk hd).choose_spec

theorem compare_last {k : ℕ} (hk : 2 ≤ k) {d g : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (hg : 0 < g) :
    (psi g ((k:ℝ)-1) < last k d g ↔ g < tau k d) ∧
    (last k d g < psi g ((k:ℝ)-1) ↔ tau k d < g) := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he := normalized hk hd.1 g
  have low := ((tau_spec hk hd).2.1.2 g hg)
  have a : 0 < (k:ℝ) * (k:ℝ)^(-g) := by positivity
  constructor
  · rw [← sub_neg,he]
    simpa only [mul_zero] using ((mul_lt_mul_iff_right₀ (b := test k d g) (c := 0) a).trans low.1)
  · rw [← sub_pos,he,mul_pos_iff_of_pos_left a]
    exact low.2

theorem tau_order {k : ℕ} (hk : 2 ≤ k) {d e : ℝ}
    (hd : d ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1) :
    tau k d < tau k e ↔ d < e ∧ 0 < tau k e := by
  have hd0 := (tau_spec hk hd).1.1
  by_cases hp : 0 < tau k e
  · have c := compare_last hk he hp
    have eq : psi (tau k e) ((k:ℝ)-1) = last k e (tau k e) :=
      le_antisymm (not_lt.mp fun h => lt_irrefl _ (c.2.mp h))
        (not_lt.mp fun h => lt_irrefl _ (c.1.mp h))
    have pk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [and_iff_left hp,← (compare_last hk hd hp).2,eq]
    exact (last_mono pk hp).lt_iff_lt hd.1 he.1
  exact iff_of_false (fun h => hp (hd0.trans_lt h)) (fun h => hp h.2)

end TerminalWindow

