import Window.Switch

open Set Filter Topology
noncomputable section
namespace TerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Indexing starts at 0. Keep the infinite zero tail in every maximum test. -/
def coef (K : ℕ) (d g : ℝ) (i : ℕ) :=
  if i+1 < K then psi g (↑(i+1 : ℕ))
  else if i+1 = K then last K d g else 0

def part (K : ℕ) (d : ℝ) (i : ℕ) := if i+2 = K then d else 1
def level (K : ℕ) (d : ℝ) (i : ℕ) := tau (i+2) (part K d i)
def peak (K : ℕ) (d g : ℝ) (i : ℕ) := ∀ j, coef K d g j ≤ coef K d g i

variable {K i j : ℕ} {d g : ℝ}

private theorem next_pair (K i : ℕ) (d g : ℝ) (hi : i+2 ≤ K) :
    coef K d g i = psi g ((↑(i+2 : ℕ):ℝ)-1) ∧
    coef K d g (i+1) = last (↑(i+2 : ℕ)) (part K d i) g := by
  constructor
  · rw [coef,if_pos (by omega : i+1 < K)]
    congr 1; push_cast; ring
  · by_cases eq : i+2 = K
    · subst K; simp [coef,part]
    · rw [coef,if_pos (show i+1+1 < K by omega),part,if_neg eq]
      rfl

private theorem part_mem (hd : d ∈ Ico (0:ℝ) 1) (K i : ℕ) :
    part K d i ∈ Icc (0:ℝ) 1 := by
  unfold part
  split
  · exact Ico_subset_Icc_self hd
  · simp

theorem steps (hd : d ∈ Ico (0:ℝ) 1) (hg : 0 < g) (hi : i+2 ≤ K) :
    (coef K d g i < coef K d g (i+1) ↔ g < level K d i) ∧
    (coef K d g (i+1) < coef K d g i ↔ level K d i < g) := by
  obtain ⟨u,v⟩ := next_pair K i d g hi
  rw [u,v]
  exact compare_last (by omega : 2 ≤ i+2) (part_mem hd K i) hg

theorem ordinary_pos (i : ℕ) : 0 < tau (i+2) 1 := by
  have n : 2 ≤ i+2 := by omega
  have hs := tau_spec n (show (1:ℝ) ∈ Icc 0 1 by simp)
  exact lt_of_le_of_ne hs.1.1 (Ne.symm (mt hs.2.2.mp (not_le_of_gt (cutoff_open n).2)))

theorem decreasing (hd : d ∈ Ico (0:ℝ) 1) (lt : i < j) (hj : j+2 ≤ K) :
    level K d j < level K d i := by
  have prev : part K d i = 1 := if_neg (by omega)
  let t := level K d j
  have ht := (tau_spec (by omega : 2 ≤ j+2) (part_mem hd K j)).1.1
  change 0 ≤ t at ht
  rcases ht.eq_or_lt with e|e
  · change t < _
    rw [← e,level,prev]
    exact ordinary_pos i
  have weak : coef K d t j ≤ coef K d t (j+1) := by
    exact not_lt.mp fun h => lt_irrefl t ((steps hd e hj).2.mp h)
  have ij := (show i+2 ≤ K by omega)
  obtain ⟨a,b'⟩ := next_pair K j d t hj
  rw [a,b'] at weak
  have pos : (0:ℝ) < ↑(j+2 : ℕ) := by positivity
  have bound : last (↑(j+2 : ℕ)) (part K d j) t ≤ psi t (↑(j+2 : ℕ)) :=
    (last_mono pos e).monotoneOn (part_mem hd K j).1 (show (1:ℝ) ∈ Ici 0 by simp)
      (part_mem hd K j).2
  have lift := weak.trans bound
  have hp : (0:ℝ) < (↑(i+2 : ℕ):ℝ)-1 := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) i)]
  have sep : (↑(i+2 : ℕ):ℝ)-1+1 ≤ (↑(j+2 : ℕ):ℝ)-1 := by
    rw [sub_add_cancel,le_sub_iff_add_le]
    exact_mod_cast (show i+2+1 ≤ j+2 by omega)
  apply (steps hd e ij).1.mp
  rw [(next_pair K i d t ij).1,(next_pair K i d t ij).2,prev]
  have h : psi t ((↑(j+2 : ℕ):ℝ)-1) ≤ psi t ((↑(j+2 : ℕ):ℝ)-1+1) := by
    simpa only [sub_add_cancel] using lift
  change psi t _ < psi t (↑(i+2 : ℕ))
  simpa only [sub_add_cancel] using earlier_rise e hp sep h

private theorem up_to (f : ℕ → ℝ) {a b : ℕ} (le : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → f i ≤ f (i+1)) : f a ≤ f b := by
  induction b,le using Nat.le_induction with
  | base => exact le_rfl
  | succ v h ih =>
    exact (ih (fun i l r => step i l (by omega))).trans (step v h (by omega))

theorem maxima (hk : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) (hg : 0 < g) (i : ℕ) :
    peak K d g i ↔ i < K ∧ (0 < i → g ≤ level K d (i-1)) ∧
      (i+1 < K → level K d i ≤ g) := by
  have miss (j : ℕ) (h : K ≤ j) : coef K d g j < coef K d g 0 := by
    rw [coef,if_neg (by omega : ¬ j+1 < K), if_neg (by omega : j+1 ≠ K),
      coef,if_pos (by omega : 0+1 < K)]
    exact psi_pos hg (by norm_num)
  constructor
  · intro hm
    have hi : i < K := lt_of_not_ge fun h => (miss i h).not_ge (hm 0)
    refine ⟨hi,?_,?_⟩
    · intro pos
      apply not_lt.mp
      intro lt
      have fail := (steps hd hg (show i-1+2 ≤ K by omega)).2.mpr lt
      rw [Nat.sub_add_cancel pos] at fail
      exact fail.not_ge (hm _)
    · intro bound
      exact not_lt.mp fun lt => ((steps hd hg (show i+2 ≤ K by omega)).1.mpr lt).not_ge (hm _)
  · rintro ⟨hi,left,right⟩
    have left_block (j : ℕ) (h : j ≤ i) : coef K d g j ≤ coef K d g i := by
      refine up_to _ h ?_
      intro l _ hl
      apply not_lt.mp
      intro down
      have dwn := (steps hd hg (show l+2 ≤ K by omega)).2.mp down
      have el : l = i-1 ∨ l < i-1 := by omega
      have cmp : level K d (i-1) ≤ level K d l := by
        rcases el with eq|lt
        · rw [eq]
        · exact (decreasing hd lt (by omega)).le
      exact dwn.not_ge ((left (by omega)).trans cmp)
    intro j
    by_cases hj : K ≤ j
    · exact (miss j hj).le.trans (left_block 0 (Nat.zero_le _))
    rcases le_total j i with u|u
    · exact left_block j u
    have down : -coef K d g i ≤ -coef K d g j := by
      refine up_to (fun l => -coef K d g l) u ?_
      intro l il lj
      apply neg_le_neg
      apply not_lt.mp
      intro rise
      have up := (steps hd hg (show l+2 ≤ K by omega)).1.mp rise
      have cmp : level K d l ≤ level K d i := by
        rcases il.eq_or_lt with eq|lt
        · rw [eq]
        · exact (decreasing hd lt (by omega)).le
      exact up.not_ge (cmp.trans (right (by omega)))
    exact neg_le_neg_iff.mp down

theorem ties (hk : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) (hg : 0 < g) (ij : i < j) :
    peak K d g i ∧ peak K d g j ↔ i+1 < K ∧ j = i+1 ∧ g = level K d i := by
  rw [maxima hk hd hg,maxima hk hd hg]
  constructor
  · rintro ⟨⟨_,_,u⟩,⟨hj,l,_⟩⟩
    have hl := l (by omega)
    have hu := u (by omega)
    have step : j = i+1 := by
      by_contra h
      have lt := decreasing (K := K) (i := i) (j := j-1) hd (by omega) (by omega)
      exact lt.not_ge (hu.trans hl)
    rw [step,Nat.add_sub_cancel] at hl
    exact ⟨by omega,step,le_antisymm hl hu⟩
  · rintro ⟨hi,rfl,rfl⟩
    refine ⟨⟨by omega,?_,fun _ => le_rfl⟩,⟨hi,?_,?_⟩⟩
    · intro h
      exact (decreasing hd (by omega) (by omega)).le
    · intro _
      rw [Nat.add_sub_cancel]
    · intro h
      exact (decreasing hd (by omega) (by omega)).le

def uniqueLast (K : ℕ) (d g : ℝ) : Prop :=
  ∀ j : ℕ, j ≠ K-1 → coef K d g j < coef K d g (K-1)

theorem wins (hk : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) (hg : 0 < g) :
    uniqueLast K d g ↔ g < tau K d := by
  have he : level K d (K-2) = tau K d := by simp [level,part,Nat.sub_add_cancel hk]
  constructor
  · intro win
    rw [← he, ← (steps hd hg (show K-2+2 ≤ K by omega)).1,
      show K-2+1=K-1 by omega]
    exact win _ (by omega)
  · intro h
    have top : peak K d g (K-1) := by
      rw [maxima hk hd hg]
      refine ⟨by omega,?_,fun t => by omega⟩
      intro _
      rw [show K-1-1=K-2 by omega,he]
      exact h.le
    intro j ne
    apply lt_of_le_of_ne (top j)
    intro eq
    have pj : peak K d g j := fun a => (top a).trans_eq eq.symm
    have hj := ((maxima hk hd hg j).mp pj).1
    obtain ⟨_,e,gapEq⟩ := (ties hk hd hg (show j < K-1 by omega)).mp ⟨pj,top⟩
    rw [show j = K-2 by omega,he] at gapEq
    exact h.ne gapEq

theorem window_iff (hk : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) :
    (∃ g : ℝ, 0 < g ∧ uniqueLast K d g) ↔ cutoff K < d := by
  have u := tau_spec hk (Ico_subset_Icc_self hd)
  constructor
  · rintro ⟨g,hg,v⟩
    have h := (wins hk hd hg).mp v
    exact lt_of_not_ge (fun e => (hg.trans h).ne ((u.2.2.mpr e).symm))
  · intro lt
    have hp : 0 < tau K d := lt_of_le_of_ne u.1.1 (Ne.symm (mt u.2.2.mp lt.not_ge))
    obtain ⟨g,hg,gt⟩ := exists_between hp
    exact ⟨g,hg,(wins hk hd hg).mpr gt⟩

/-- Rigorous decisions without evaluating the terminal cutoff d0.
The undecided band has length 2 E / K^5. -/
theorem screen (hk : 2 ≤ K) (hd : d ∈ Ico (0:ℝ) 1) :
    (d ≤ 1 - approxWidth A m K - E * X K^5 → ¬ ∃ g : ℝ, 0 < g ∧ uniqueLast K d g) ∧
    (1 - approxWidth A m K + E * X K^5 < d → ∃ g : ℝ, 0 < g ∧ uniqueLast K d g) := by
  have h := abs_le.mp (achieved K hk)
  unfold width at h
  rw [window_iff hk hd]
  exact ⟨fun _ => by linarith, fun _ => by linarith⟩

end TerminalWindow

