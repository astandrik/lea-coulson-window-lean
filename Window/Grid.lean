import Window.Envelope

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

def X (k : ℕ) : ℝ := 1 / (k:ℝ)
def Q (k : ℕ) := rem (X k)
def b : ℝ := 1/120
def m : ℝ := 2 * (Q 2 - b)
def gap (k : ℕ) := Q k - (b + m * X k)
def E : ℝ := gap 3 / 2
def A : ℝ := b + E

theorem grid_pos {k : ℕ} (hk : 2 ≤ k) : 0 < X k := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact one_div_pos.mpr hp

theorem grid_top {k : ℕ} (hk : 2 ≤ k) : X k ≤ 1/2 := by
  unfold X
  have hi : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact one_div_le_one_div_of_le (by norm_num) hi

theorem grid_power {k : ℕ} (hk : 2 ≤ k) :
    base (X k) ^ k = ((k:ℝ) / ((k:ℝ)-1)) ^ (k-1) := by
  have ha : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hm : (0:ℝ) < k-1 := by linarith
  have h : 1-X k = ((k:ℝ)-1) / k := by unfold X; field_simp
  have j : Real.log (1-X k) = -Real.log ((k:ℝ) / ((k:ℝ)-1)) := by
    rw [h, Real.log_div hm.ne' hp.ne',Real.log_div hp.ne' hm.ne']
    ring
  rw [base, ← Real.exp_nat_mul,j]
  have z : (k:ℝ) * ((X k - 1) * -Real.log ((k:ℝ) / ((k:ℝ)-1))) =
      ((k-1:ℕ):ℝ) * Real.log ((k:ℝ) / ((k:ℝ)-1)) := by
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    unfold X
    field_simp
    ring
  rw [z,Real.exp_nat_mul,Real.exp_log (div_pos hp hm)]

/-- Check a bracket for Q(k) using only the kth powers of rational numbers. -/
private theorem bracket (k : ℕ) (hk : 2 ≤ k) (lo hi : ℝ)
    (pos : 0 ≤ poly (X k) + hi * X k^6)
    (l : (poly (X k) + lo * X k^6)^k < ((k:ℝ)/(k-1))^(k-1))
    (h : ((k:ℝ)/(k-1))^(k-1) < (poly (X k) + hi * X k^6)^k) :
    lo < Q k ∧ Q k < hi := by
  rw [← grid_power hk] at l h
  have px := grid_pos hk
  have pb : 0 < base (X k) := Real.exp_pos _
  rw [Q,rem,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · rw [lt_sub_iff_add_lt,add_comm]
    exact lt_of_not_ge (fun e => l.not_ge (pow_le_pow_left₀ pb.le e k))
  · rw [sub_lt_iff_lt_add,add_comm]
    exact lt_of_not_ge (fun e => h.not_ge (pow_le_pow_left₀ pos e k))

theorem at_two : 9667991878/10^12 < Q 2 ∧ Q 2 < 9667991879/10^12 := by
  apply bracket <;> norm_num [X,poly]

theorem at_three : 10238189142/10^12 < Q 3 ∧ Q 3 < 10238189143/10^12 := by
  apply bracket <;> norm_num [X,poly]

theorem at_four : 10003842933/10^12 < Q 4 ∧ Q 4 < 10003842934/10^12 := by
  apply bracket <;> norm_num [X,poly]

theorem at_five : 9761524159/10^12 < Q 5 ∧ Q 5 < 9761524160/10^12 := by
  apply bracket <;> norm_num [X,poly]

theorem at_six : 9567487115/10^12 < Q 6 ∧ Q 6 < 9567487116/10^12 := by
  apply bracket <;> norm_num [X,poly]

theorem tail {k : ℕ} (hk : 6 ≤ k) :
    b + X k/240 < Q k ∧ Q k < b + X k/120 := by
  have hi : (6:ℝ) ≤ k := by exact_mod_cast hk
  exact sandwich (grid_pos (by omega)) (one_div_le_one_div_of_le (by norm_num) hi)

theorem tends : Tendsto Q atTop (𝓝 b) := by
  have hx : Tendsto X atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => b)
    (h := fun k => b + X k / 120) tendsto_const_nhds
  · simpa using (tendsto_const_nhds (x := b)).add (hx.div_const 120)
  · filter_upwards [eventually_ge_atTop 6] with k hk
    have low := (tail hk).1
    have sign := grid_pos (k := k) (by omega)
    linarith
  · filter_upwards [eventually_ge_atTop 6] with k hk
    exact (tail hk).2.le

theorem sharp_discrete (k : ℕ) (hk : 2 ≤ k) :
    b < Q k ∧ Q k ≤ Q 3 ∧ (Q k = Q 3 ↔ k = 3) := by
  by_cases e : k = 3
  · subst k
    exact ⟨by unfold b; linarith only [at_three.1],le_rfl,iff_of_true rfl rfl⟩
  suffices b < Q k ∧ Q k < Q 3 from
    ⟨this.1,this.2.le,iff_of_false this.2.ne e⟩
  by_cases h : 6 ≤ k
  · have hh : X k ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    have l := tail h
    have j := grid_pos hk
    unfold b at *
    constructor <;> linarith only [l.1,l.2,hh,j,at_three.1]
  · have hsmall : k = 2 ∨ k = 4 ∨ k = 5 := by omega
    unfold b
    rcases hsmall with rfl | rfl | rfl <;> constructor <;>
      linarith only [at_two,at_four,at_five,at_three]

theorem greatest_lower {a : ℝ} (low : ∀ k ≥ 2, a ≤ Q k) : a ≤ b := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds tends
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact low k hk

theorem numbers :
    507541722/10^12 < E ∧ E < 507541725/10^12 ∧
    8840875055/10^12 < A ∧ A < 8840875058/10^12 ∧
    2669317089/10^12 < m ∧ m < 2669317092/10^12 := by
  unfold A E gap m X b
  norm_num
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [at_two,at_three]

theorem pos_error : 0 < E := by linarith only [numbers.1]

theorem slope_bounds : 2669/10^6 < m ∧ m < 2670/10^6 := by
  constructor <;> linarith only [numbers.2.2.2.2]

theorem gap_two : gap 2 = 0 := by
  unfold gap m X
  norm_num
  ring

theorem gap_three : gap 3 = 2*E := by unfold E; ring

/-- Only the points 2 and 3 need special equality cases. -/
theorem inside {k : ℕ} (hk : 4 ≤ k) : 0 < gap k ∧ gap k < 2*E := by
  by_cases h : 6 ≤ k
  · have hi : X k ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    have hpos := grid_pos (k := k) (by omega)
    have x := mul_lt_mul_of_pos_right slope_bounds.2 hpos
    have y := mul_lt_mul_of_pos_right slope_bounds.1 hpos
    unfold gap
    constructor <;> linarith only [x,y,hi,hpos,(tail h).1,(tail h).2,numbers.1]
  · have hsmall : k = 4 ∨ k = 5 := by omega
    unfold gap m X b E
    rcases hsmall with rfl | rfl <;> unfold gap m X b <;> norm_num <;> constructor <;>
      linarith only [at_three,at_two,at_four,at_five]

end TerminalWindow

