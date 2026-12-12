import Window.Decision

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- All real polynomials of degree at most six, by their monomial coefficients. -/
def six (a₀ a₁ a₂ a₃ a₄ a₅ a₆ x : ℝ) :=
  a₀ + x*(a₁ + x*(a₂ + x*(a₃ + x*(a₄ + x*(a₅ + x*a₆)))))

def fits (a₀ a₁ a₂ a₃ a₄ a₅ a₆ r : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (k:ℝ)^5 * |six a₀ a₁ a₂ a₃ a₄ a₅ a₆ (X k) - width k| ≤ r

private def small (f : ℝ → ℝ) (n : ℕ) (r : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → |f (X k)| ≤ r * X k ^ n

private theorem peel {p r : ℝ} {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : small (fun x => p + x * f x) (n+1) r) : p = 0 ∧ small f n r := by
  have hx : Tendsto X atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have lt : Tendsto (fun k => |p + X k * f (X k)|) atTop (𝓝 |p|) := by
    have comp : Tendsto (fun k => f (X k)) atTop (𝓝 (f 0)) := hf.continuousAt.tendsto.comp hx
    simpa using ((tendsto_const_nhds (x := p)).add (hx.mul comp)).abs
  have rt : Tendsto (fun k => r * X k ^ (n+1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := r)).mul (hx.pow (n+1))
  have hp : |p| ≤ 0 := by
    apply le_of_tendsto_of_tendsto lt rt
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact h k hk
  have hz : p = 0 := abs_eq_zero.mp (le_antisymm hp (abs_nonneg p))
  refine ⟨hz,?_⟩
  intro k hk
  have bound : |p + X k * f (X k)| ≤ r * X k ^ (n+1) := h k hk
  have pos := grid_pos hk
  rw [hz,zero_add,abs_mul,abs_of_pos pos,pow_succ,
    show r * (X k^n * X k) = X k * (r * X k^n) by ring] at bound
  exact (mul_le_mul_iff_right₀ pos).mp bound

private theorem scale_iff {k : ℕ} (hk : 2 ≤ k) (v r : ℝ) :
    (k:ℝ)^5 * |v| ≤ r ↔ |v| ≤ r * X k ^ 5 := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [X,div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (pow_pos hp 5),mul_comm]

theorem reduce {a₀ a₁ a₂ a₃ a₄ a₅ a₆ r : ℝ} :
    fits a₀ a₁ a₂ a₃ a₄ a₅ a₆ r ↔
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1/2 ∧ a₃ = 1/3 ∧ a₄ = 1/12 ∧ Guarantee (-a₅) (-a₆) r := by
  have normal (x : ℝ) : six 0 0 (1/2) (1/3) (1/12) a₅ a₆ x =
      mainTerm x - (-a₅ + -a₆*x)*x^5 := by unfold six mainTerm; ring
  constructor
  · intro h
    have raw : Guarantee 0 0 (Q 3) := by
      rw [guarantee_iff]
      intro k hk
      obtain ⟨low,high,_⟩ := sharp_discrete k hk
      have pos : 0 < Q k := (show 0 < b by unfold b; norm_num).trans low
      simpa [abs_of_pos pos] using high
    have s : small (fun x => a₀ + x*(a₁ + x*((a₂-1/2) +
        x*((a₃-1/3) + x*((a₄-1/12) + x*(a₅+x*a₆)))))) 5 (r + Q 3) := by
      intro k hk
      have t := (scale_iff hk _ _).mp (h k hk)
      have v := raw k hk
      have eq : a₀ + X k*(a₁ + X k*((a₂-1/2) + X k*((a₃-1/3) +
          X k*((a₄-1/12) + X k*(a₅+X k*a₆))))) =
          (six a₀ a₁ a₂ a₃ a₄ a₅ a₆ (X k) - width k) - (approxWidth 0 0 k - width k) := by
        unfold six approxWidth mainTerm; ring
      dsimp only
      rw [eq,add_mul]
      exact (abs_sub _ _).trans (add_le_add t v)
    obtain ⟨e₀,h₁⟩ := peel (by fun_prop) s
    obtain ⟨e₁,h₂⟩ := peel (by fun_prop) h₁
    obtain ⟨e₂,h₃⟩ := peel (by fun_prop) h₂
    obtain ⟨e₃,h₄⟩ := peel (by fun_prop) h₃
    obtain ⟨e₄,_⟩ := peel (by fun_prop) h₄
    refine ⟨e₀,e₁,sub_eq_zero.mp e₂,sub_eq_zero.mp e₃,sub_eq_zero.mp e₄,?_⟩
    intro k hk
    have hh := (scale_iff hk _ _).mp (h k hk)
    rw [e₀,e₁,sub_eq_zero.mp e₂,sub_eq_zero.mp e₃,sub_eq_zero.mp e₄,normal] at hh
    exact hh
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,h⟩ k hk
    rw [normal,scale_iff hk]
    exact h k hk

theorem degree_six :
    fits 0 0 (1/2) (1/3) (1/12) (-A) (-m) E ∧
    ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ r : ℝ, fits a₀ a₁ a₂ a₃ a₄ a₅ a₆ r →
      E ≤ r ∧ (r = E → a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1/2 ∧ a₃ = 1/3 ∧ a₄ = 1/12 ∧
        a₅ = -A ∧ a₆ = -m) := by
  constructor
  · exact reduce.mpr ⟨rfl,rfl,rfl,rfl,rfl,by rw [neg_neg,neg_neg]; exact achieved⟩
  intro a₀ a₁ a₂ a₃ a₄ a₅ a₆ r h
  obtain ⟨a,b',c,d,e,f⟩ := reduce.mp h
  have val := optimal f
  refine ⟨val.1,fun t => ⟨a,b',c,d,e,?_,?_⟩⟩
  · exact neg_eq_iff_eq_neg.mp ((val.2 t).1)
  · exact neg_eq_iff_eq_neg.mp ((val.2 t).2)

theorem degree_five :
    fits 0 0 (1/2) (1/3) (1/12) (-constCenter) 0 constRadius ∧
    ∀ a₀ a₁ a₂ a₃ a₄ a₅ r : ℝ, fits a₀ a₁ a₂ a₃ a₄ a₅ 0 r →
      constRadius ≤ r ∧ (r = constRadius → a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1/2 ∧ a₃ = 1/3 ∧
        a₄ = 1/12 ∧ a₅ = -constCenter) := by
  constructor
  · exact reduce.mpr ⟨rfl,rfl,rfl,rfl,rfl,by rw [neg_neg,neg_zero]; exact best_constant.1⟩
  intro a₀ a₁ a₂ a₃ a₄ a₅ r h
  obtain ⟨a,b',c,d,e,f⟩ := reduce.mp h
  rw [neg_zero] at f
  have val := best_constant.2 _ _ f
  exact ⟨val.1,fun t => ⟨a,b',c,d,e,neg_eq_iff_eq_neg.mp (val.2 t)⟩⟩

end TerminalWindow
