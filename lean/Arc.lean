import Core48

namespace P48

variable {V : Type} (E : V → V → Prop) (x : ℕ → V)

theorem arc_left (t : ℕ) (h : ∀ i, i < t → E (x (i+1)) (x i)) :
    Walk E (x t) (x 0) t := by
  induction t with
  | zero => exact .nil _
  | succ t ih =>
    exact .step (h t (by omega)) (ih fun i hi ↦ h i (by omega))

theorem arc_right (L t : ℕ) (ht : t ≤ L)
    (h : ∀ i, t ≤ i → i < L → E (x i) (x (i+1))) :
    Walk E (x t) (x L) (L-t) := by
  generalize he : L - t = d
  induction d generalizing t with
  | zero =>
    have : t = L := by omega
    subst t
    exact .nil _
  | succ d ih =>
    exact .step (h t le_rfl (by omega))
      (ih (t+1) (by omega) (fun i hi ↦ h i (by omega)) (by omega))

/-- One of the two direct routes is no longer than the walk.
Equality is possible only at the walk's own target. -/
theorem arc_bound (L : ℕ)
    (inj : ∀ i j, i ≤ L → j ≤ L → x i = x j → i = j)
    (adj : ∀ i y, 0 < i → i < L → E (x i) y → y = x (i-1) ∨ y = x (i+1))
    (b : ℕ) (hb : b = 0 ∨ b = L) (t k : ℕ) (ht : t ≤ L) (w : Walk E (x t) (x b) k) :
    ((∀ i, i < t → E (x (i+1)) (x i)) ∧ t ≤ k ∧ (t = k → b = 0)) ∨
    ((∀ i, t ≤ i → i < L → E (x i) (x (i+1))) ∧ L-t ≤ k ∧ (L-t = k → b = L)) := by
  induction k generalizing t with
  | zero =>
    have zero_eq : ∀ a c, Walk E a c 0 → a = c := by
      intro a c h
      cases h
      rfl
    have : t = b := inj t b ht (by omega) (zero_eq _ _ w)
    rcases hb with h | h
    · exact .inl ⟨fun i hi ↦ by omega, by omega, by omega⟩
    · exact .inr ⟨fun i hi hj ↦ by omega, by omega, by omega⟩
  | succ k ih =>
    by_cases h0 : t = 0
    · exact .inl ⟨fun i hi ↦ by omega, by omega, by omega⟩
    by_cases hL : t = L
    · exact .inr ⟨fun i hi hj ↦ by omega, by omega, by omega⟩
    have split_step : ∀ a c, Walk E a c (k+1) → ∃ y, E a y ∧ Walk E y c k := by
      intro a c u
      cases u with
      | step e v => exact ⟨_, e, v⟩
    obtain ⟨y, e, w'⟩ := split_step _ _ w
    rcases adj t y (by omega) (by omega) e with hy | hy
    · subst y
      rcases ih (t-1) (by omega) w' with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · left
        refine ⟨?_, by omega, by omega⟩
        intro i hi
        by_cases hi' : i < t-1
        · exact h i hi'
        rw [show i+1 = t by omega, show i = t-1 by omega]
        exact e
      · exact .inr ⟨fun i hi ↦ h i (by omega), by omega, by omega⟩
    · subst y
      rcases ih (t+1) (by omega) w' with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact .inl ⟨fun i hi ↦ h i (by omega), by omega, by omega⟩
      · right
        refine ⟨?_, by omega, by omega⟩
        intro i hi hj
        rcases hi.eq_or_lt with hi | hi
        · subst i
          exact e
        exact h i hi hj

theorem arc_win (L : ℕ) (hL : 0 < L)
    (inj : ∀ i j, i ≤ L → j ≤ L → x i = x j → i = j)
    (adj : ∀ i y, 0 < i → i < L → E (x i) y → y = x (i-1) ∨ y = x (i+1))
    (t : ℕ) (ht : t ≤ L) :
    Wins E (x t) (x 0) (x L) ↔ (∀ i, i < t → E (x (i+1)) (x i)) ∧
      (¬ (∀ i, t ≤ i → i < L → E (x i) (x (i+1))) ∨ 2*t < L) := by
  constructor
  · rintro ⟨k, w, hw⟩
    rcases arc_bound E x L inj adj 0 (.inl rfl) t k ht w with ⟨h, hk, _⟩ | ⟨h, hk, _⟩
    · refine ⟨h, or_iff_not_imp_left.mpr ?_⟩
      intro hr
      have := hw _ (arc_right E x L t ht (not_not.mp hr))
      omega
    · have := hw _ (arc_right E x L t ht h)
      omega
  · rintro ⟨h, h'⟩
    refine ⟨t, arc_left E x t h, ?_⟩
    intro k w
    rcases arc_bound E x L inj adj L (.inr rfl) t k ht w with ⟨_, hk, he⟩ | ⟨hr, hk, _⟩
    · omega
    rcases h' with hn | hl
    · exact (hn hr).elim
    omega

end P48
