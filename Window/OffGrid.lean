import Window.Polynomial

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The gap between 1/4 and 1/3 matters. This sample is off the integer grid. -/
theorem off_power : base (3/10) ^ (10:ℕ) = ((10:ℝ)/7)^7 := by
  rw [base,← Real.exp_nat_mul]
  have logeq : Real.log ((1:ℝ)-3/10) = -Real.log (10/7) := by
    rw [show (1:ℝ)-3/10 = (10/7:ℝ)⁻¹ by norm_num,Real.log_inv]
  rw [logeq]
  have e : (↑(10:ℕ):ℝ)*((3/10-1)* -Real.log (10/7)) = (↑(7:ℕ):ℝ)*Real.log (10/7) := by
    push_cast; ring
  rw [e,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem off_sample :
    10173996942/10^12 < rem (3/10) ∧ rem (3/10) < 10173996943/10^12 := by
  have p : 0 < base (3/10) := Real.exp_pos _
  have h : (0:ℝ) < (3/10)^6 := by norm_num
  have lower : (poly (3/10) + 10173996942/10^12 * (3/10)^6)^10 < ((10:ℝ)/7)^7 := by
    norm_num [poly]
  have upper : ((10:ℝ)/7)^7 < (poly (3/10) + 10173996943/10^12 * (3/10)^6)^10 := by
    norm_num [poly]
  rw [← off_power] at lower upper
  rw [rem,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor
  · rw [lt_sub_iff_add_lt,add_comm]
    exact lt_of_not_ge (fun z => lower.not_ge (pow_le_pow_left₀ p.le z 10))
  · rw [sub_lt_iff_lt_add,add_comm]
    exact lt_of_not_ge (fun z => upper.not_ge
      (pow_le_pow_left₀ (by norm_num [poly]) z 10))

theorem off_error : 53232675/10^11 < rem (3/10) - (A + m*(3/10)) ∧
    rem (3/10) - (A + m*(3/10)) < 53232677/10^11 := by
  obtain ⟨_,_,a,b',c,d⟩ := numbers
  constructor <;> linarith only [a,b',c,d,off_sample]

/-- Every affine fit satisfying the grid guarantee and just this extra sample
has strictly larger worst error. No continuous optimum is claimed. -/
theorem extra_point {a c r : ℝ} (h : Guarantee a c r)
    (w : |rem (3/10) - (a + c*(3/10))| ≤ r) :
    51993/10^8 < r ∧ E < r := by
  have h₀ := (abs_le.mp (limit_bound h)).1
  have h₂ := (abs_le.mp ((guarantee_iff a c r).mp h 2 le_rfl)).1
  have h₃ := (abs_le.mp w).2
  norm_num [X] at h₂
  unfold b at h₀
  have hr : 51993/10^8 < r := by linarith only [h₀,h₂,h₃,at_two.2,off_sample.1]
  exact ⟨hr,by linarith only [hr,numbers.2.1]⟩

theorem continuum_lower {a c r : ℝ}
    (h : ∀ x : ℝ, 0 < x → x ≤ 1/2 → |rem x - (a + c*x)| ≤ r) :
    51993/10^8 < r ∧ E < r := by
  refine extra_point (a := a) (c := c) ?_ (h _ (by norm_num) (by norm_num))
  rw [guarantee_iff]
  exact fun k hk => h (X k) (grid_pos hk) (grid_top hk)

end TerminalWindow
