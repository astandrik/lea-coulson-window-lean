import Window.Envelope

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The ordinary (untruncated) coefficient, indexed by its positive argument. -/
def psi (g x : ℝ) := x * (x ^ (-g) - (x+1) ^ (-g))

def last (K d g : ℝ) := K * (K ^ (-g) - (K+d) ^ (-g))

theorem psi_pos {g x : ℝ} (hg : 0 < g) (hx : 0 < x) : 0 < psi g x := by
  exact mul_pos hx (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hx (by linarith) (neg_neg_of_pos hg)))

theorem last_mono {k g : ℝ} (hk : 0 < k) (hg : 0 < g) :
    StrictMonoOn (fun d => last k d g) (Ici 0) := by
  intro d hd e _ hde
  have pos := add_pos_of_pos_of_nonneg hk (show 0 ≤ d from hd)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left
    (Real.rpow_lt_rpow_of_neg pos (add_lt_add_right hde k) (neg_neg_of_pos hg)) _) hk

/-- Writing v=(x+1)/x separates a positive factor from the derivative of psi. -/
private def shape (g v : ℝ) := (1-g)*v^g + g/v - 1
private def ratio (x : ℝ) := (x+1) / x
private def slopePsi (g x : ℝ) := (x+1)^(-g) * shape g (ratio x)

private theorem derivPsi (g : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (psi g) (slopePsi g x) x := by
  have t := hasDerivAt_id' x
  have hx1 : 0 < x+1 := by linarith
  have d := t.mul ((t.rpow_const (p := -g) (Or.inl hx.ne')).sub
    ((t.add_const 1).rpow_const (p := -g) (Or.inl hx1.ne')))
  have powid : (x+1)^(-g) * ratio x ^ g = x^(-g) := by
    rw [ratio,Real.div_rpow hx1.le hx.le,Real.rpow_neg hx1.le,Real.rpow_neg hx.le]
    have hn := (Real.rpow_pos_of_pos hx1 g).ne'
    field_simp
  unfold psi slopePsi shape
  convert d using 1 <;> first | rfl | skip
  simp only [Pi.sub_apply]
  rw [Real.rpow_sub_one hx.ne',Real.rpow_sub_one hx1.ne',← powid]
  unfold ratio
  field_simp
  ring

private def factor (g v : ℝ) := (1-g) * v^(g+1) - 1
private def delta (g v : ℝ) := g * factor g v / v^2

private theorem derivShape (g : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (shape g) (delta g v) v := by
  have d := hasDerivAt_id' v
  have r := ((((d.rpow_const (p := g) (Or.inl hv.ne')).const_mul (1-g)).add
    ((hasDerivAt_const v g).fun_div d hv.ne')).sub_const 1)
  unfold shape delta factor
  convert r using 1 <;> first | rfl | skip
  rw [Real.rpow_sub_one hv.ne', Real.rpow_add hv, Real.rpow_one]
  field_simp
  ring

private theorem shape_strict {g v w : ℝ} (hg : 0 < g) (hv : 1 < v) (hw : v < w)
    (h : 0 ≤ shape g v) : 0 < shape g w := by
  have vp : 0 < v := by linarith
  have small : g < 1 := by
    by_contra! hge
    have r := mul_le_mul_of_nonpos_left (Real.one_lt_rpow hv hg).le
      (sub_nonpos.mpr hge)
    have a : g/v < g := (div_lt_iff₀ vp).mpr (by nlinarith)
    unfold shape at h
    linarith
  obtain ⟨u,hu,low⟩ := slope hv (f := shape g) (d := delta g)
    (fun _ hz => derivShape g (by linarith [hz.1]))
  obtain ⟨t,ht,high⟩ := slope hw (f := shape g) (d := delta g)
    (fun _ hz => derivShape g (vp.trans_le hz.1))
  have g₁ : shape g 1 = 0 := by simp [shape]
  have dl : 0 ≤ delta g u := by
    rw [low,g₁,sub_zero]
    exact div_nonneg h (by linarith)
  have up : 0 < u := by linarith [hu.1]
  have fp : 0 ≤ factor g u := by
    rw [delta,le_div_iff₀ (sq_pos_of_pos up),zero_mul] at dl
    exact nonneg_of_mul_nonneg_right dl hg
  have inc : factor g u < factor g t := by
    unfold factor
    have cmp := mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow up.le (hu.2.trans ht.1) (by linarith : 0 < g+1)) (sub_pos.mpr small)
    linarith only [cmp]
  have tp := vp.trans ht.1
  have dt : 0 < delta g t := div_pos (mul_pos hg (fp.trans_lt inc)) (sq_pos_of_pos tp)
  rw [high,lt_div_iff₀ (sub_pos.mpr hw),zero_mul] at dt
  linarith

private theorem ordered_slopes {g x y : ℝ} (hg : 0 < g) (pos : 0 < x) (lt : x < y)
    (hy : 0 ≤ slopePsi g y) : 0 < slopePsi g x := by
  have yp := pos.trans lt
  have ry : 1 < ratio y := (lt_div_iff₀ yp).mpr (by linarith)
  have rr : ratio y < ratio x := (div_lt_div_iff₀ yp pos).mpr (by nlinarith)
  have low : 0 ≤ shape g (ratio y) := nonneg_of_mul_nonneg_right hy (by positivity)
  exact mul_pos (by positivity) (shape_strict hg ry rr low)

/-- A weak rise at a later step forces a strict rise at every earlier one. -/
theorem earlier_rise {g a b : ℝ} (hg : 0 < g) (ha : 0 < a) (sep : a+1 ≤ b)
    (later : psi g b ≤ psi g (b+1)) : psi g a < psi g (a+1) := by
  have hb : 0 < b := by linarith
  obtain ⟨u,hu,eu⟩ := slope (show a < a+1 by linarith) (f := psi g) (d := slopePsi g)
    (fun _ hz => derivPsi g (ha.trans_le hz.1))
  obtain ⟨v,hv,ev⟩ := slope (show b < b+1 by linarith) (f := psi g) (d := slopePsi g)
    (fun _ hz => derivPsi g (hb.trans_le hz.1))
  have nv : 0 ≤ slopePsi g v := by
    rw [ev]; exact div_nonneg (sub_nonneg.mpr later) (by linarith)
  have nu := ordered_slopes hg (ha.trans hu.1) ((hu.2.trans_le sep).trans hv.1) nv
  rw [eu,lt_div_iff₀ (by linarith),zero_mul] at nu
  exact sub_pos.mp nu
end TerminalWindow
