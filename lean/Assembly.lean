import Intervals
import Greedy
namespace P48
noncomputable section
variable {n : ℕ} (E : Fin n → Fin n → Prop) (p : Fin n)

def family (l r : ℕ) : Prop :=
  0 < l ∧ r < n ∧ ∃ u v, u ≠ v ∧ l = leftEnd E u v p ∧ r = rightEnd E u v p

def solution := (picks n (family E p)).image (pos p)
def formula : ℕ := ∑ k ∈ Finset.range n, if z n (family E p) k < n then 1 else 0

theorem family_valid (l r : ℕ) (h : family E p l r) : 0 < l ∧ l ≤ r ∧ r < n := by
  obtain ⟨hl, hr, u, v, _, rfl, rfl⟩ := h
  exact ⟨hl, Nat.le_add_right _ _, hr⟩

theorem size_eq : (solution E p).card = formula E p := by
  refine Eq.trans (Finset.card_image_of_injOn ?_) (card_picks (family_valid E p))
  intro i hi j hj he
  have eq := congrArg (off p) he
  rwa [off_pos _ (lt_of_mem_picks hi), off_pos _ (lt_of_mem_picks hj)] at eq

theorem contains_cut : p ∈ solution E p := by
  have h : 0 < n := Nat.zero_lt_of_lt p.isLt
  exact Finset.mem_image.mpr ⟨0, zero_mem_picks _ h, ((off_zero _ _).mp (off_pos p h)).symm⟩

variable {E p}
theorem solution_hits (hc : Cycle E) (p : Fin n) : Hits E (solution E p) := by
  intro u v huv
  by_cases w : Wins E p u v
  · exact ⟨p, contains_cut E p, w⟩
  rw [crosses hc huv p] at w
  have hr : rightEnd E u v p < n := by omega
  have hw : family E p (leftEnd E u v p) (rightEnd E u v p) :=
    ⟨by omega, hr, u, v, huv, rfl, rfl⟩
  obtain ⟨i, hi, hl, hu⟩ := picks_hit (family_valid E p) _ _ hw
  refine ⟨pos p i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
  rw [straight hc huv p _ hr, off_pos _ (lt_of_mem_picks hi)]
  exact ⟨hl, hu⟩

theorem fixed_min (hc : Cycle E) (T : Finset (Fin n)) (hp : p ∈ T) (ht : Hits E T) :
    (solution E p).card ≤ T.card := by
  have hz : 0 ∈ T.image (off p) := Finset.mem_image.mpr ⟨p, hp, off_self p⟩
  refine le_trans Finset.card_image_le (le_trans (picks_min (family_valid E p)
    (T.image (off p)) hz ?_) Finset.card_image_le)
  rintro l r ⟨_, hr, u, v, huv, rfl, rfl⟩
  obtain ⟨s, hs, hw⟩ := ht u v huv
  exact ⟨off p s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, (straight hc huv p s hr).mp hw⟩
end
end P48
