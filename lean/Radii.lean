import Coords
import Mathlib.Data.Nat.Find
namespace P48
variable {n : ℕ} (E : Fin n → Fin n → Prop) (d : Bool) (u v : Fin n)

def back (t : ℕ) := ∀ i, i < t → E (ray d u (i+1)) (ray d u i)
open Classical in
noncomputable def run := Nat.findGreatest (back E d u) (n-1)
noncomputable def radius :=
  min (min (dir d u v) (run E d u))
    (max (dir d u v - run E (!d) v - 1) ((dir d u v - 1) / 2))

lemma back_iff {t : ℕ} (ht : t < n) : back E d u t ↔ t ≤ run E d u := by
  classical
  constructor
  · exact Nat.le_findGreatest (by omega)
  · intro h i hi
    have h0 : back E d u 0 := by intro j hj; omega
    have hb : back E d u (run E d u) := Nat.findGreatest_spec (Nat.zero_le _) h0
    exact hb i (by omega)

lemma ray_reverse {i : ℕ} (hi : i ≤ dir d u v) :
    ray (!d) v (dir d u v - i) = ray d u i := by
  have b := dir_lt d u v
  apply dir_inj (!d) v
  rw [dir_ray _ _ (by omega), dir_rev]
  have a := dir_add d u (ray d u i) v
  rw [dir_ray _ _ (by omega)] at a
  have := dir_lt d (ray d u i) v
  omega

lemma forward_iff {t : ℕ} (ht : t ≤ dir d u v) :
    (∀ i, t ≤ i → i < dir d u v → E (ray d u i) (ray d u (i+1))) ↔
    dir d u v - t ≤ run E (!d) v := by
  have b := dir_lt d u v
  rw [← back_iff _ _ _ (by omega)]
  constructor
  · intro h j hj
    let i := dir d u v - (j+1)
    have hi : t ≤ i ∧ i < dir d u v := by unfold i; omega
    have e := h i hi.1 hi.2
    rw [← ray_reverse d u v hi.2.le, ← ray_reverse d u v hi.2] at e
    rw [show dir d u v - i = j+1 by unfold i; omega,
        show dir d u v - (i+1) = j by unfold i; omega] at e
    exact e
  · intro h i hi hi'
    rw [← ray_reverse d u v hi'.le, ← ray_reverse d u v hi',
        show dir d u v - i = dir d u v - (i+1) + 1 by omega]
    exact h _ (by omega)

lemma ray_adj (hc : Cycle E) (i : ℕ) (y : Fin n) (hi : 0 < i) (hi' : i < dir d u v)
    (he : E (ray d u i) y) : y = ray d u (i-1) ∨ y = ray d u (i+1) := by
  have b := dir_lt d u v
  have a : dir d (ray d u i) y = 1 ∨ dir d y (ray d u i) = 1 := by
    have := (hc _ _).mp (.inl he)
    cases d
    · exact Or.symm this
    · exact this
  have z := dir_lt d u y
  rcases a with f|f
  · right
    apply dir_inj d u
    have e := dir_add d u (ray d u i) y
    rw [dir_ray _ _ (by omega), f] at e
    rw [dir_ray _ _ (by omega)]
    omega
  · left
    apply dir_inj d u
    have e := dir_add d u y (ray d u i)
    rw [dir_ray _ _ (by omega), f] at e
    rw [dir_ray _ _ (by omega)]
    omega

lemma dir_pos (h : u ≠ v) : 0 < dir d u v := by
  have := dir_sum d h
  have := dir_lt (!d) u v
  omega
lemma radius_lt (h : u ≠ v) : radius E d u v < dir d u v := by
  have := dir_pos d u v h
  unfold radius
  omega
lemma cutoff (h : u ≠ v) {t : ℕ} (ht : t ≤ dir d u v) :
    (back E d u t ∧ (¬ (∀ i, t ≤ i → i < dir d u v → E (ray d u i) (ray d u (i+1))) ∨
      2*t < dir d u v)) ↔ t ≤ radius E d u v := by
  have := dir_pos d u v h
  have := dir_lt d u v
  rw [back_iff _ _ _ (by omega), forward_iff E d u v ht]
  unfold radius
  omega
end P48
