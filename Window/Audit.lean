import Window.OffGrid
import Window.Order

/-! Literal contracts for the paper. These also guard coefficient conventions,
quantifiers over positive g, and the zero tail at index K. -/

open Set Filter Topology TerminalWindow
noncomputable section
set_option autoImplicit false

section Analytic

example {x : ℝ} (p : 0 < x) (t : x ≤ 1/6) :
    1/120 + x/240 < rem x ∧ rem x < 1/120 + x/120 := sandwich p t

example {k : ℕ} (h : 2 ≤ k) :
    base (X k)^k = ((k:ℝ) / ((k:ℝ)-1)) ^ (k-1) := grid_power h

example : 9667991878/10^12 < Q 2 ∧ Q 2 < 9667991879/10^12 := at_two
example : 10238189142/10^12 < Q 3 ∧ Q 3 < 10238189143/10^12 := at_three
example : 10003842933/10^12 < Q 4 ∧ Q 4 < 10003842934/10^12 := at_four
example : 9761524159/10^12 < Q 5 ∧ Q 5 < 9761524160/10^12 := at_five
example : Tendsto Q atTop (𝓝 (1/120)) := tends

example (k : ℕ) (h : 2 ≤ k) :
    1/120 < Q k ∧ Q k ≤ Q 3 ∧ (Q k = Q 3 ↔ k = 3) := sharp_discrete k h

example {y : ℝ} (h : ∀ k ≥ 2, y ≤ Q k) : y ≤ 1/120 := greatest_lower h

example :
    507541722/10^12 < E ∧ E < 507541725/10^12 ∧
    8840875055/10^12 < A ∧ A < 8840875058/10^12 ∧
    2669317089/10^12 < m ∧ m < 2669317092/10^12 := numbers

example {k : ℕ} (h : 4 ≤ k) :
    0 < Q k - (b + m * X k) ∧ Q k - (b + m * X k) < 2 * E := inside h

example (k : ℕ) (h : 2 ≤ k) :
    1 - k * (Real.exp ((X k - 1) * Real.log (1-X k)) - 1) =
      X k ^ 2 / 2 + X k ^ 3 / 3 + X k ^ 4 / 12 - Q k * X k ^ 5 :=
  width_formula k h

example {k : ℕ} (h : 2 ≤ k) : cutoff k ∈ Ioo (0:ℝ) 1 := cutoff_open h

example : ∀ k : ℕ, 2 ≤ k → |approxWidth A m k - width k| ≤ E * X k ^ 5 := achieved

example {a c r : ℝ} (h : Guarantee a c r) :
    E ≤ r ∧ (r = E → a = A ∧ c = m) := optimal h

example : ∃! p : ℝ × ℝ, Guarantee p.1 p.2 E := minimax

example : Guarantee constCenter 0 constRadius ∧
    ∀ a r : ℝ, Guarantee a 0 r → constRadius ≤ r ∧ (r = constRadius → a = constCenter) :=
  best_constant

example : 0 < constRadius ∧ 5328/10000 < E / constRadius ∧ E / constRadius < 533/1000 :=
  relative_gain

example {k : ℕ} (h : 2 ≤ k) :
    (k:ℝ)^5 * |approxWidth A m k - width k| ≤ E ∧
    ((k:ℝ)^5 * |approxWidth A m k - width k| = E ↔ k = 2 ∨ k = 3) := integer_error h

example : Tendsto (error A m) atTop (𝓝 (-E)) := limit_error
example : error A m 2 = -E ∧ error A m 3 = E := active_signs
example : Guarantee (8840875056/10^12) (2669317090/10^12) (507542/10^9) := rounded

example {a₀ a₁ a₂ a₃ a₄ a₅ a₆ r : ℝ} :
    (∀ k : ℕ, 2 ≤ k → (k:ℝ)^5 * |six a₀ a₁ a₂ a₃ a₄ a₅ a₆ (X k) - width k| ≤ r) ↔
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1/2 ∧ a₃ = 1/3 ∧ a₄ = 1/12 ∧ Guarantee (-a₅) (-a₆) r :=
  reduce

example :
    fits 0 0 (1/2) (1/3) (1/12) (-A) (-m) E ∧
    ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ r : ℝ, fits a₀ a₁ a₂ a₃ a₄ a₅ a₆ r →
      E ≤ r ∧ (r = E → a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1/2 ∧ a₃ = 1/3 ∧ a₄ = 1/12 ∧
        a₅ = -A ∧ a₆ = -m) := degree_six

example :
    fits 0 0 (1/2) (1/3) (1/12) (-constCenter) 0 constRadius ∧
    ∀ a₀ a₁ a₂ a₃ a₄ a₅ r : ℝ, fits a₀ a₁ a₂ a₃ a₄ a₅ 0 r →
      constRadius ≤ r ∧ (r = constRadius → a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1/2 ∧ a₃ = 1/3 ∧
        a₄ = 1/12 ∧ a₅ = -constCenter) := degree_five


example : 9567487115/10^12 < Q 6 ∧ Q 6 < 9567487116/10^12 := at_six

example : StrictMonoOn rem (Ioc (0:ℝ) (1/6)) := rem_mono
example {k j : ℕ} (h : 3 ≤ k) (lt : k < j) : Q j < Q k := integer_order h lt
example : Q 5 > Q 2 ∧ Q 2 > Q 6 := exceptional_position

example : base (3/10) ^ (10:ℕ) = ((10:ℝ)/7)^7 := off_power
example : 10173996942/10^12 < rem (3/10) ∧ rem (3/10) < 10173996943/10^12 := off_sample
example : 53232675/10^11 < rem (3/10) - (A + m*(3/10)) ∧
    rem (3/10) - (A + m*(3/10)) < 53232677/10^11 := off_error

example {a c r : ℝ} (h : Guarantee a c r)
    (w : |rem (3/10) - (a + c*(3/10))| ≤ r) : 51993/10^8 < r ∧ E < r := extra_point h w

example {a c r : ℝ}
    (h : ∀ x : ℝ, 0 < x → x ≤ 1/2 → |rem x - (a + c*x)| ≤ r) :
    51993/10^8 < r ∧ E < r := continuum_lower h

example : 994658419335980/10^15 < cutoff 10 ∧ cutoff 10 < 994658429486821/10^15 :=
  cutoff_ten

end Analytic

section Coefficients

variable {K i j : ℕ} {d e g : ℝ}

example {a y : ℝ} (hg : 0 < g) (ha : 0 < a) (h : a+1 ≤ y)
    (u : psi g y ≤ psi g (y+1)) : psi g a < psi g (a+1) := earlier_rise hg ha h u

example {f : ℝ → ℝ} {a c : ℝ} (h : crossing f a) (t : crossing f c) : a = c :=
  crossing_unique h t

example (h : 2 ≤ K) (hd : 0 ≤ d) (r : ℝ) :
    psi r ((K:ℝ)-1) - last K d r = (K:ℝ) * (K:ℝ)^(-r) * test K d r :=
  normalized h hd r

example (h : 2 ≤ K) (hd : 0 ≤ d) :
    0 ≤ ((K:ℝ)-1)/K * (Real.log K - Real.log ((K:ℝ)-1)) -
      (Real.log ((K:ℝ)+d) - Real.log K) ↔ d ≤ cutoff K := zero_test h hd

example (h : 2 ≤ K) (hd : d ∈ Icc (0:ℝ) 1) :
    tau K d ∈ Ico (0:ℝ) 1 ∧ crossing (test K d) (tau K d) ∧ (tau K d = 0 ↔ d ≤ cutoff K) :=
  tau_spec h hd

example (h : 2 ≤ K) (hd : d ∈ Icc (0:ℝ) 1) (hg : 0 < g) :
    (psi g ((K:ℝ)-1) < last K d g ↔ g < tau K d) ∧
    (last K d g < psi g ((K:ℝ)-1) ↔ tau K d < g) := compare_last h hd hg

example (h : 2 ≤ K) (hd : d ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1) :
    tau K d < tau K e ↔ d < e ∧ 0 < tau K e := tau_order h hd he

example (hd : d ∈ Ico (0:ℝ) 1) (ij : i < j) (hj : j+2 ≤ K) :
    level K d j < level K d i := decreasing hd ij hj

example (h : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) (hg : 0 < g) (u : ℕ) :
    (∀ j, coef K d g j ≤ coef K d g u) ↔ u < K ∧
      (0 < u → g ≤ level K d (u-1)) ∧ (u+1 < K → level K d u ≤ g) := maxima h hd hg u

example (h : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) (hg : 0 < g) (ij : i < j) :
    peak K d g i ∧ peak K d g j ↔ i+1 < K ∧ j = i+1 ∧ g = level K d i := ties h hd hg ij

example (h : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) (hg : 0 < g) :
    (∀ j, j ≠ K-1 → coef K d g j < coef K d g (K-1)) ↔ g < tau K d := wins h hd hg

example (h : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) :
    (∃ g : ℝ, 0 < g ∧ ∀ j, j ≠ K-1 → coef K d g j < coef K d g (K-1)) ↔ cutoff K < d :=
  window_iff h hd

example (h : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) :
    (∃ g : ℝ, 0 < g ∧ uniqueLast K d g) ↔
      ((K:ℝ) / ((K:ℝ)-1)) ^ (K-1) < (1 + d/K)^K := power_test h hd

example (h : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) :
    (d ≤ 1 - approxWidth ar cr K - er * X K^5 → ¬ ∃ g : ℝ, 0 < g ∧ uniqueLast K d g) ∧
    (1 - approxWidth ar cr K + er * X K^5 < d → ∃ g : ℝ, 0 < g ∧ uniqueLast K d g) :=
  rational_screen h hd

end Coefficients

-- Two-sided boundary controls and positive and negative K=2 examples.
example {K : ℕ} (h : 2 ≤ K) :
    ¬ ∃ g, 0 < g ∧ uniqueLast K (cutoff K) g :=
  mt (window_iff h (Ioo_subset_Ico_self (cutoff_open h))).mp (lt_irrefl _)

example : ∃ g, 0 < g ∧ uniqueLast 2 (9/10) g := by
  rw [power_test (by decide : 2 ≤ 2) (by norm_num [Set.mem_Ico])]
  norm_num

example : ¬ ∃ g, 0 < g ∧ uniqueLast 2 (4/5) g := by
  rw [power_test (by decide : 2 ≤ 2) (by norm_num [Set.mem_Ico])]
  norm_num


example : ¬ ∃ g, 0 < g ∧ uniqueLast 10 (994658424/10^9) g := by
  rw [power_test (by decide : 2 ≤ 10) (by norm_num [Set.mem_Ico])]
  norm_num

example : ∃ g, 0 < g ∧ uniqueLast 10 (994658425/10^9) g := by
  rw [power_test (by decide : 2 ≤ 10) (by norm_num [Set.mem_Ico])]
  norm_num

#print axioms TerminalWindow.sandwich
#print axioms TerminalWindow.grid_power
#print axioms TerminalWindow.at_two
#print axioms TerminalWindow.at_three
#print axioms TerminalWindow.at_four
#print axioms TerminalWindow.at_five
#print axioms TerminalWindow.tends
#print axioms TerminalWindow.sharp_discrete
#print axioms TerminalWindow.greatest_lower
#print axioms TerminalWindow.numbers
#print axioms TerminalWindow.inside
#print axioms TerminalWindow.width_formula
#print axioms TerminalWindow.cutoff_open
#print axioms TerminalWindow.achieved
#print axioms TerminalWindow.optimal
#print axioms TerminalWindow.minimax
#print axioms TerminalWindow.best_constant
#print axioms TerminalWindow.relative_gain
#print axioms TerminalWindow.integer_error
#print axioms TerminalWindow.limit_error
#print axioms TerminalWindow.active_signs
#print axioms TerminalWindow.rounded
#print axioms TerminalWindow.reduce
#print axioms TerminalWindow.degree_six
#print axioms TerminalWindow.degree_five
#print axioms TerminalWindow.earlier_rise
#print axioms TerminalWindow.crossing_unique
#print axioms TerminalWindow.normalized
#print axioms TerminalWindow.zero_test
#print axioms TerminalWindow.tau_spec
#print axioms TerminalWindow.compare_last
#print axioms TerminalWindow.tau_order
#print axioms TerminalWindow.decreasing
#print axioms TerminalWindow.maxima
#print axioms TerminalWindow.ties
#print axioms TerminalWindow.wins
#print axioms TerminalWindow.window_iff
#print axioms TerminalWindow.power_test
#print axioms TerminalWindow.rational_screen
#print axioms TerminalWindow.at_six
#print axioms TerminalWindow.rem_mono
#print axioms TerminalWindow.integer_order
#print axioms TerminalWindow.exceptional_position
#print axioms TerminalWindow.off_power
#print axioms TerminalWindow.off_sample
#print axioms TerminalWindow.off_error
#print axioms TerminalWindow.extra_point
#print axioms TerminalWindow.continuum_lower
#print axioms TerminalWindow.cutoff_ten

