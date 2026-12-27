import CycleFormula

namespace P48
open Classical in
def Claim : Prop := ∀ {n : ℕ} {V : Type}, 3 ≤ n → ∀ (D : V → V → Prop) (e : Fin n ≃ V),
    (∀ i j, (D (e i) (e j) ∨ D (e j) (e i)) ↔ off i j = 1 ∨ off j i = 1) →
    (∃ p, GoodCut (labeled D e) p) ∧
    ∀ p, GoodCut (labeled D e) p →
      (∀ v (X : Finset V) (hne : X.Nonempty), X ≠ {v} →
        ∃ s ∈ (solution (labeled D e) p).image e, distance D s v ≠ setDistance D s X hne) ∧
      ((solution (labeled D e) p).image e).card =
        (∑ k ∈ Finset.range n, if z n (family (labeled D e) p) k < n then 1 else 0) ∧
      ∀ T : Finset V, (∀ v (X : Finset V) (hne : X.Nonempty), X ≠ {v} →
        ∃ s ∈ T, distance D s v ≠ setDistance D s X hne) →
        formula (labeled D e) p ≤ T.card

theorem solution_correct : Claim := by
  intro n V hn D e h
  exact original_problem hn D e h
end P48
