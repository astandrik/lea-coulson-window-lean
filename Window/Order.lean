import Window.Grid

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

/- Additional claims of the integer-window note (#4136). These are not
needed in the minimax proof. -/
private def T (x : ℝ) :=
  x+x^2/2+x^3/3+x^4/4+x^5/5+x^6/6+x^7/7+x^8/(8*(1-x))
private def excess (x : ℝ) := T x + Real.log (1-x)
private def top (x : ℝ) := 6-x+x*T x
private def U (x : ℝ) := 6*poly x - x*(1-3*x^2/2-4*x^3/3-5*x^4/12)
private def V (x : ℝ) := 6-x-x*Real.log (1-x)

private theorem deriv_excess {x : ℝ} (h : x < 1) :
    HasDerivAt excess (x^8 / (8*(1-x)^2)) x := by
  have t := hasDerivAt_id' x
  have n : 1-x ≠ 0 := by linarith
  have g : 8*(1-x) ≠ 0 := mul_ne_zero (by norm_num) n
  have k := ((((((t.add ((t.fun_pow 2).div_const 2)).add ((t.fun_pow 3).div_const 3)).add
    ((t.fun_pow 4).div_const 4)).add ((t.fun_pow 5).div_const 5)).add
    ((t.fun_pow 6).div_const 6)).add ((t.fun_pow 7).div_const 7))
  have f := (k.add ((t.fun_pow 8).fun_div ((t.const_sub 1).const_mul 8) g)).add
    ((t.const_sub 1).log n)
  unfold excess T
  convert f using 1 <;> first | rfl | skip
  norm_num
  field_simp
  ring

private theorem top_bound {x : ℝ} (h : 0 < x) (t : x < 1) : V x < top x := by
  obtain ⟨z,hz,eq⟩ := slope h (f := excess) (d := fun y => y^8 / (8*(1-y)^2))
    (fun _ hw => deriv_excess (hw.2.trans_lt t))
  have p := hz.1
  have q : 0 < 1-z := by linarith [hz.2]
  have e0 : excess 0 = 0 := by norm_num [excess,T]
  have gt : 0 < z^8/(8*(1-z)^2) := by positivity
  rw [eq,e0,sub_zero,sub_zero,lt_div_iff₀ h,zero_mul,excess] at gt
  unfold V top
  linarith only [mul_pos h gt]

private theorem derivative_rem {x : ℝ} (h : 0 < x) (t : x < 1) :
    HasDerivAt rem ((U x - V x * base x) / x^7) x := by
  have z := hasDerivAt_id' x
  have hn : 1-x ≠ 0 := by linarith
  have dh := ((z.sub_const 1).mul ((z.const_sub 1).log hn)).exp
  have bp : HasDerivAt base (base x * (1+Real.log (1-x))) x := by
    unfold base
    convert dh using 1 <;> first | rfl | skip
    simp only [Pi.mul_apply]
    field_simp
    ring
  have dp := (((z.const_add 1).sub ((z.fun_pow 3).div_const 2)).sub
    ((z.fun_pow 4).div_const 3)).sub ((z.fun_pow 5).div_const 12)
  have pp : HasDerivAt poly (1-3*x^2/2-4*x^3/3-5*x^4/12) x := by
    unfold poly
    convert dp using 1 <;> first | rfl | skip
    norm_num
  have rr := (bp.sub pp).fun_div (z.fun_pow 6) (pow_ne_zero 6 h.ne')
  unfold rem U V
  convert rr using 1 <;> first | rfl | skip
  simp only [Pi.sub_apply]
  norm_num
  field_simp
  ring

private theorem certificate {x : ℝ} (h : 0 < x) (t : x ≤ 1/6) :
    top x * (S 2 x / 240) < U x := by
  have hn : 0 < 1-x := by linarith
  let R := 840-4040*x-3780*x^2-1700*x^3-2530*x^4-1868*x^5-730*x^6-102*x^7+
    35*x^8+15*x^9
  have identity : 100800 * (1-x) * (U x - top x * (S 2 x / 240)) = x^7 * R := by
    unfold U top S poly T R
    field_simp
    ring
  have a (k : ℕ) := pow_le_pow_left₀ h.le t k
  have pos : 0 < R := by
    unfold R
    linarith only [t,a 2,a 3,a 4,a 5,a 6,a 7,pow_pos h 8,pow_pos h 9]
  have bnd := (mul_pos (pow_pos h 7) pos).trans_eq identity.symm
  exact sub_pos.mp (pos_of_mul_pos_right bnd (by positivity))

theorem rem_mono : StrictMonoOn rem (Ioc (0:ℝ) (1/6)) := by
  intro x hx y hy xy
  have xp := hx.1
  have yt : y ≤ 1/6 := hy.2
  obtain ⟨z,hz,eq⟩ := slope xy (f := rem) (d := fun u => (U u - V u * base u) / u^7)
    (fun _ ht => derivative_rem (xp.trans_le ht.1) (by linarith [ht.2]))
  have h := xp.trans hz.1
  have t := hz.2.le.trans yt
  have hi : z < 1 := by linarith
  have a := (sandwich h t).2
  rw [rem, div_lt_iff₀ (by positivity : 0 < z^6)] at a
  have small : base z < S 2 z / 240 := by
    unfold poly at a
    unfold S
    linarith only [a]
  have hd : 0 < top z := by
    have q : 0 < 6-z := by linarith
    have u : 0 < 1-z := by linarith
    unfold top
    exact add_pos q (by unfold T; positivity)
  have val := (mul_lt_mul_of_pos_right (top_bound h hi)
    (show 0 < base z from Real.exp_pos _)).trans
    ((mul_lt_mul_of_pos_left small hd).trans (certificate h t))
  have inc := div_pos (sub_pos.mpr val) (pow_pos h 7)
  rw [eq,lt_div_iff₀ (sub_pos.mpr xy),zero_mul] at inc
  exact sub_pos.mp inc

theorem integer_order {k j : ℕ} (h : 3 ≤ k) (lt : k < j) : Q j < Q k := by
  have far (u : ℕ) (hu : 6 ≤ u) : X u ∈ Ioc (0:ℝ) (1/6) :=
    ⟨grid_pos (by omega),one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hu)⟩
  have anti {v u : ℕ} (hv : 6 ≤ v) (hu : v < u) : Q u < Q v := by
    have vp : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
    exact rem_mono (far u (by omega)) (far v hv)
      (div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 1) vp (by exact_mod_cast hu))
  by_cases hk : 6 ≤ k
  · exact anti hk lt
  have top : Q 6 < Q k := by
    interval_cases k <;> linarith only [at_three, at_four, at_five, at_six]
  by_cases hj : 6 ≤ j
  · rcases hj.eq_or_lt with rfl|u
    · exact top
    · exact (anti (v := 6) le_rfl u).trans top
  interval_cases k <;> interval_cases j <;> linarith only [at_three, at_four, at_five,lt]

theorem exceptional_position : Q 5 > Q 2 ∧ Q 2 > Q 6 := by
  constructor <;> linarith only [at_five,at_two,at_six]

end TerminalWindow
