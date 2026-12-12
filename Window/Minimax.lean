import Window.Grid

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Width of the set of fractional parts admitting a terminal maximum. -/
def cutoff (k : ℕ) := (k:ℝ) * (base (X k) - 1)
def width (k : ℕ) := 1 - cutoff k

def mainTerm (x : ℝ) := x^2/2 + x^3/3 + x^4/12
def approxWidth (a c : ℝ) (k : ℕ) :=
  mainTerm (X k) - (a + c * X k) * X k ^ 5

def error (a c : ℝ) (k : ℕ) := (approxWidth a c k - width k) / X k ^ 5

/-- A uniform guarantee in units of K^(-5), on the integer grid only. -/
def Guarantee (a c radius : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → |approxWidth a c k - width k| ≤ radius * X k ^ 5

theorem width_formula (k : ℕ) (hk : 2 ≤ k) :
    width k = mainTerm (X k) - Q k * X k ^ 5 := by
  have hx := grid_pos hk
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : (k:ℝ) = 1 / X k := by simp [X]
  unfold width cutoff Q mainTerm rem poly
  rw [he]
  field_simp
  ring

theorem error_eq {k : ℕ} (hk : 2 ≤ k) (a c : ℝ) :
    error a c k = Q k - (a + c * X k) := by
  rw [error,approxWidth,width_formula k hk,div_eq_iff (pow_ne_zero 5 (grid_pos hk).ne')]
  ring

theorem width_positive {k : ℕ} (hk : 2 ≤ k) : 0 < width k := by
  have small : Q k < 1 / 12 := by
    exact (sharp_discrete k hk).2.1.trans_lt (by linarith only [at_three.2])
  have hx := grid_pos hk
  have bound : X k ≤ 1 := (grid_top hk).trans (by norm_num)
  have step : X k^5 ≤ X k^4 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) bound
  rw [width_formula k hk,mainTerm]
  linarith only [step,mul_lt_mul_of_pos_right small (pow_pos hx 5),sq_nonneg (X k),pow_pos hx 3]

theorem cutoff_open {k : ℕ} (hk : 2 ≤ k) : cutoff k ∈ Ioo (0:ℝ) 1 := by
  have h := width_positive hk
  unfold width at h
  refine ⟨?_,by linarith⟩
  have hx := grid_pos hk
  have hi := grid_top hk
  have neg := Real.log_neg (x := 1 - X k) (by linarith) (by linarith)
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact mul_pos hp (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg
    (by linarith : X k - 1 < 0) neg)))

theorem guarantee_iff (a c r : ℝ) :
    Guarantee a c r ↔ ∀ k : ℕ, 2 ≤ k → |Q k - (a + c * X k)| ≤ r := by
  unfold Guarantee
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [← error_eq hk a c,error,abs_div,abs_of_pos (pow_pos (grid_pos hk) 5),
    div_le_iff₀ (pow_pos (grid_pos hk) 5)]

theorem error_limit (a c : ℝ) :
    Tendsto (error a c) atTop (𝓝 (b - a)) := by
  have hx : Tendsto X atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have ht := tends.sub ((tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := c)).mul hx))
  simp only [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (error_eq hk a c).symm

theorem limit_bound {a c r : ℝ} (h : Guarantee a c r) : |b-a| ≤ r := by
  apply le_of_tendsto (error_limit a c).abs
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [error_eq hk a c]
  exact (guarantee_iff a c r).mp h k hk

theorem optimal_values {k : ℕ} (hk : 2 ≤ k) :
    |error A m k| ≤ E ∧ (|error A m k| = E ↔ k = 2 ∨ k = 3) := by
  have he : error A m k = gap k - E := by rw [error_eq hk]; unfold A gap; ring
  rw [he]
  by_cases a : k = 2
  · subst k
    simp [gap_two,abs_of_pos pos_error]
  by_cases d : k = 3
  · subst k
    rw [gap_three,show 2*E-E=E by ring]
    simp [abs_of_pos pos_error]
  obtain ⟨l,u⟩ := inside (k := k) (by omega)
  have strict : |gap k - E| < E := abs_lt.mpr ⟨by linarith,by linarith⟩
  exact ⟨strict.le,iff_of_false strict.ne (by omega)⟩

theorem achieved : Guarantee A m E := by
  rw [guarantee_iff]
  intro k hk
  rw [← error_eq hk A m]
  exact (optimal_values hk).1

/-- The two small grid points and the limiting one force both coefficients. -/
theorem optimal {a c r : ℝ} (h : Guarantee a c r) :
    E ≤ r ∧ (r = E → a = A ∧ c = m) := by
  have h₀ := (abs_le.mp (limit_bound h)).1
  have h₂ := (abs_le.mp ((guarantee_iff a c r).mp h 2 le_rfl)).1
  have h₃ := (abs_le.mp ((guarantee_iff a c r).mp h 3 (by decide))).2
  have eq : 2*E = Q 3 - b/3 - 2*Q 2/3 := by
    unfold E gap m X
    norm_num
    ring
  norm_num [X] at h₂ h₃
  constructor
  · linarith only [h₀,h₂,h₃,eq]
  · intro ehr
    unfold A m
    constructor <;> linarith only [h₀,h₂,h₃,eq,ehr]

theorem minimax : ∃! p : ℝ × ℝ, Guarantee p.1 p.2 E := by
  refine ⟨(A,m),achieved,?_⟩
  intro p h
  exact Prod.ext ((optimal h).2 rfl).1 ((optimal h).2 rfl).2

def constRadius : ℝ := (Q 3 - b)/2
def constCenter : ℝ := (Q 3 + b)/2

theorem best_constant : Guarantee constCenter 0 constRadius ∧
    ∀ a r : ℝ, Guarantee a 0 r → constRadius ≤ r ∧ (r = constRadius → a = constCenter) := by
  constructor
  · rw [guarantee_iff]
    intro k hk
    obtain ⟨lo,hi,_⟩ := sharp_discrete k hk
    unfold constRadius constCenter
    rw [abs_le]
    constructor <;> linarith
  · intro a r h
    have low := (abs_le.mp (limit_bound h)).1
    have high := (abs_le.mp ((guarantee_iff _ _ _).mp h 3 (by decide))).2
    unfold constRadius constCenter
    exact ⟨by linarith,fun eq => by linarith⟩

theorem relative_gain : 0 < constRadius ∧ 5328/10000 < E / constRadius ∧
    E / constRadius < 533/1000 := by
  have hp : 0 < constRadius := by unfold constRadius b; linarith only [at_three.1]
  refine ⟨hp,(lt_div_iff₀ hp).mpr ?_,(div_lt_iff₀ hp).mpr ?_⟩ <;>
    unfold constRadius b <;> linarith only [numbers.1,numbers.2.1,at_three]

end TerminalWindow
