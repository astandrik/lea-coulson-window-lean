import Window.Modes

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- For rational d only rational powers with integer exponents are needed. -/
theorem power_test {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : d ∈ Ico (0:ℝ) 1) :
    (∃ g : ℝ, 0 < g ∧ uniqueLast k d g) ↔
      ((k:ℝ) / ((k:ℝ)-1)) ^ (k-1) < (1 + d/k)^k := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn : k ≠ 0 := by omega
  have a : 0 < base (X k) := Real.exp_pos _
  have u := hd.1
  have v : 0 < 1+d/k := by positivity
  rw [window_iff hk hd,cutoff,← grid_power hk]
  have lt : (k:ℝ) * (base (X k) - 1) < d ↔ base (X k) < 1 + d/k := by
    rw [add_comm,← sub_lt_iff_lt_add,lt_div_iff₀ hp,mul_comm]
  rw [lt]
  exact ⟨fun h => pow_lt_pow_left₀ h a.le hn,
    fun h => lt_of_not_ge (fun e => h.not_ge (pow_le_pow_left₀ v.le e k))⟩

/-- Conservative decimal coefficients, written as exact rationals. -/
def ar : ℝ := 8840875056 / 10^12
def cr : ℝ := 2669317090 / 10^12
def er : ℝ := 507542 / 10^9

theorem rounded : Guarantee ar cr er := by
  rw [guarantee_iff]
  intro k hk
  have x := grid_pos hk
  have y := grid_top hk
  have h := abs_le.mp ((guarantee_iff _ _ _).mp achieved k hk)
  obtain ⟨_,upper,al,au,cl,cu⟩ := numbers
  have c1 := mul_lt_mul_of_pos_right cl x
  have c2 := mul_lt_mul_of_pos_right cu x
  rw [abs_le]
  unfold ar cr er
  constructor <;> linarith only [x,y,h.1,h.2,al,au,c1,c2,upper]

/-- The two sufficient tests use a fixed-degree polynomial.
Inside the uncertainty interval use power_test. -/
theorem rational_screen {K : ℕ} (hk : 2 ≤ K) {d : ℝ} (hd : d ∈ Ico (0:ℝ) 1) :
    (d ≤ 1 - approxWidth ar cr K - er * X K^5 → ¬ ∃ g : ℝ, 0 < g ∧ uniqueLast K d g) ∧
    (1 - approxWidth ar cr K + er * X K^5 < d → ∃ g : ℝ, 0 < g ∧ uniqueLast K d g) := by
  have h := abs_le.mp (rounded K hk)
  unfold width at h
  rw [window_iff hk hd]
  exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- Uniform error in the original coordinates, including the two active integers. -/
theorem integer_error {k : ℕ} (hk : 2 ≤ k) :
    (k:ℝ)^5 * |approxWidth A m k - width k| ≤ E ∧
    ((k:ℝ)^5 * |approxWidth A m k - width k| = E ↔ k = 2 ∨ k = 3) := by
  have eq : |error A m k| = (k:ℝ)^5 * |approxWidth A m k - width k| := by
    rw [error,abs_div,abs_of_pos (pow_pos (grid_pos hk) 5)]
    simp [X,div_eq_mul_inv,mul_comm]
  rw [← eq]
  exact optimal_values hk

theorem limit_error : Tendsto (error A m) atTop (𝓝 (-E)) := by
  have h := error_limit A m
  rwa [show b - A = -E by unfold A; ring] at h

theorem active_signs : error A m 2 = -E ∧ error A m 3 = E := by
  have eq (k : ℕ) (hk : 2 ≤ k) : error A m k = gap k - E := by
    rw [error_eq hk]
    unfold gap A
    ring
  rw [eq 2 le_rfl,eq 3 (by decide),gap_two,gap_three]
  constructor <;> ring


/-- Decimal outer enclosure, rounded down on the left and up on the right. -/
theorem cutoff_ten :
    994658419335980/10^15 < cutoff 10 ∧ cutoff 10 < 994658429486821/10^15 := by
  have h := abs_le.mp (rounded 10 (by decide))
  unfold width approxWidth mainTerm X ar cr er at h
  norm_num at h
  constructor <;> linarith only [h.1,h.2]

end TerminalWindow
