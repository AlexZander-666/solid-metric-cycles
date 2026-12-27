import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Minimum hitting sets for integer intervals with a distinguished point 0. -/

namespace P48
noncomputable section

/-- Equation (4). The extra candidate n marks termination. -/
def stepRight (n : ℕ) (I : ℕ → ℕ → Prop) (i : ℕ) : ℕ :=
  open Classical in
  Nat.find (show ∃ r, r = n ∨ ∃ l, I l r ∧ i < l from ⟨n, Or.inl rfl⟩)

/-- The k-fold iterate in (5), including the starting point. -/
def z (n : ℕ) (I : ℕ → ℕ → Prop) (k : ℕ) : ℕ := (stepRight n I)^[k] 0

def pickIndices (n : ℕ) (I : ℕ → ℕ → Prop) : Finset ℕ :=
  (Finset.range n).filter (fun k => z n I k < n)

/-- Equation (5) in coordinates relative to the cut. -/
def picks (n : ℕ) (I : ℕ → ℕ → Prop) : Finset ℕ :=
  (pickIndices n I).image (z n I)

variable {n : ℕ} {I : ℕ → ℕ → Prop}

theorem stepRight_spec (n : ℕ) (I : ℕ → ℕ → Prop) (i : ℕ) :
    stepRight n I i = n ∨ ∃ l, I l (stepRight n I i) ∧ i < l :=
  open Classical in
  Nat.find_spec (show ∃ r, r = n ∨ ∃ l, I l r ∧ i < l from ⟨n, Or.inl rfl⟩)

theorem stepRight_le {i r : ℕ} (hr : r = n ∨ ∃ l, I l r ∧ i < l) :
    stepRight n I i ≤ r :=
  open Classical in
  Nat.find_min' (show ∃ r, r = n ∨ ∃ l, I l r ∧ i < l from ⟨n, Or.inl rfl⟩) hr

theorem z_zero (n : ℕ) (I : ℕ → ℕ → Prop) : z n I 0 = 0 := rfl

theorem z_succ (n : ℕ) (I : ℕ → ℕ → Prop) (k : ℕ) :
    z n I (k+1) = stepRight n I (z n I k) :=
  Function.iterate_succ_apply' (stepRight n I) k 0

theorem z_le (n : ℕ) (I : ℕ → ℕ → Prop) (k : ℕ) : z n I k ≤ n :=
  match k with
  | 0 => Nat.zero_le n
  | k+1 => (z_succ n I k).trans_le (stepRight_le (Or.inl rfl))

theorem zero_mem_picks (I : ℕ → ℕ → Prop) (hn : 0 < n) : 0 ∈ picks n I :=
  Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hn⟩, rfl⟩

theorem lt_of_mem_picks {x : ℕ} (hx : x ∈ picks n I) : x < n :=
  (Finset.mem_image.mp hx).elim fun _ hk =>
    hk.2 ▸ (Finset.mem_filter.mp hk.1).2

variable (h : ∀ l r, I l r → 0 < l ∧ l ≤ r ∧ r < n)
include h

theorem lt_stepRight {i : ℕ} (hi : i < n) : i < stepRight n I i :=
  (stepRight_spec n I i).elim (fun heq => heq.symm ▸ hi) fun ⟨l, hl, hil⟩ =>
    Nat.lt_of_lt_of_le hil (h l _ hl).2.1

theorem stepRight_end : stepRight n I n = n :=
  (stepRight_spec n I n).elim id fun ⟨l, hl, hnl⟩ =>
    (Nat.lt_asymm hnl (Nat.lt_of_le_of_lt (h l _ hl).2.1 (h l _ hl).2.2)).elim

theorem z_strict_step {k : ℕ} (hk : z n I k < n) : z n I k < z n I (k+1) :=
  (lt_stepRight h hk).trans_eq (z_succ n I k).symm

theorem z_mono : Monotone (z n I) :=
  monotone_nat_of_le_succ fun k =>
    (Nat.eq_or_lt_of_le (z_le n I k)).elim
      (fun heq => le_of_eq (heq.trans
        ((z_succ n I k).trans ((congrArg (stepRight n I) heq).trans (stepRight_end h))).symm))
      (fun hlt => Nat.le_of_lt (z_strict_step h hlt))

theorem z_ge_index {k : ℕ} (hk : k ≤ n) : k ≤ z n I k :=
  Nat.rec (motive := fun j => j ≤ n → j ≤ z n I j)
    (fun _ => Nat.zero_le _)
    (fun j ih hj => (Nat.eq_or_lt_of_le (z_le n I j)).elim
      (fun heq => Nat.le_trans hj (heq.symm.trans_le (z_mono h (Nat.le_succ j))))
      (fun hlt => Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (ih (Nat.le_of_succ_le hj)) (z_strict_step h hlt)))) k hk

theorem z_end : z n I n = n :=
  Nat.le_antisymm (z_le n I n) (z_ge_index h (Nat.le_refl _))

/-- The first iterate reaching l is still at most r, even for l = r. -/
theorem picks_hit (l r : ℕ) (hlr : I l r) :
    ∃ x ∈ picks n I, l ≤ x ∧ x ≤ r :=
  let hl := Nat.lt_of_le_of_lt (h l r hlr).2.1 (h l r hlr).2.2
  have hex : ∃ k, l ≤ z n I k := ⟨l, z_ge_index h hl.le⟩
  have hbound : ∀ k, k = Nat.find hex → z n I k ≤ r
    | 0, _ => Nat.zero_le _
    | j+1, heq =>
      (z_succ n I j).trans_le (stepRight_le (Or.inr
        ⟨l, hlr, Nat.lt_of_not_ge (Nat.find_min hex ((Nat.lt_succ_self j).trans_eq heq))⟩))
  have hkr := hbound (Nat.find hex) rfl
  have hkn := Nat.lt_of_le_of_lt (Nat.find_min' hex (z_ge_index h hl.le)) hl
  ⟨z n I (Nat.find hex), Finset.mem_image.mpr ⟨Nat.find hex, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hkn, Nat.lt_of_le_of_lt hkr (h l r hlr).2.2⟩, rfl⟩,
    Nat.find_spec hex, hkr⟩

theorem z_injOn : Set.InjOn (z n I) (pickIndices n I : Set ℕ) :=
  fun _ hi _ hj heq =>
    have hlt : ∀ {a b}, a ∈ pickIndices n I → a < b → z n I a < z n I b :=
      fun ha hab => Nat.lt_of_lt_of_le (z_strict_step h (Finset.mem_filter.mp ha).2)
        (z_mono h (Nat.succ_le_of_lt hab))
    Nat.le_antisymm
      (Nat.le_of_not_gt fun hji => (hlt hj hji).ne heq.symm)
      (Nat.le_of_not_gt fun hij => (hlt hi hij).ne heq)

theorem card_picks :
    (picks n I).card = ∑ k ∈ Finset.range n, if z n I k < n then 1 else 0 :=
  calc
    (picks n I).card = (pickIndices n I).card := Finset.card_image_of_injOn (z_injOn h)
    _ = (pickIndices n I).card * 1 := (Nat.mul_one _).symm
    _ = ∑ _k ∈ pickIndices n I, 1 := (Finset.sum_const_nat fun _ _ => rfl).symm
    _ = ∑ k ∈ Finset.range n, if z n I k < n then 1 else 0 := Finset.sum_filter (fun k => z n I k < n) (fun _ => (1 : ℕ))

/-- The next nonterminal value is an original right endpoint.
Its interval is disjoint from the entire earlier prefix of offsets. -/
theorem step_certificate {k : ℕ} (hk : z n I (k+1) < n) :
    ∃ l, I l (z n I (k+1)) ∧ ∀ j, j ≤ k → z n I j < l :=
  have hs := z_succ n I k
  (stepRight_spec n I (z n I k)).elim
    (fun heq => (hk.ne (hs.trans heq)).elim)
    (fun ⟨l, hl, hlt⟩ => ⟨l, hs.symm ▸ hl,
      fun _ hj => Nat.lt_of_le_of_lt (z_mono h hj) hlt⟩)

/-- Each valid index forces a point of S beyond all previous offsets. -/
theorem picks_witness (S : Finset ℕ) (h0 : 0 ∈ S)
    (hit : ∀ l r, I l r → ∃ x ∈ S, l ≤ x ∧ x ≤ r) (k : ℕ) (hk : z n I k < n) :
    ∃ x : S, x.val ≤ z n I k ∧ ∀ j, j < k → z n I j < x.val :=
  match k with
  | 0 => ⟨⟨0, h0⟩, Nat.zero_le _, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | _+1 =>
    (step_certificate h hk).elim fun l hc =>
      (hit l _ hc.1).elim fun x hx =>
        ⟨⟨x, hx.1⟩, hx.2.2, fun j hj =>
          Nat.lt_of_lt_of_le (hc.2 j (Nat.le_of_lt_succ hj)) hx.2.1⟩

theorem picks_min (S : Finset ℕ) (h0 : 0 ∈ S)
    (hit : ∀ l r, I l r → ∃ x ∈ S, l ≤ x ∧ x ≤ r) :
    (picks n I).card ≤ S.card :=
  let hw := fun k : pickIndices n I =>
    picks_witness h S h0 hit k.val (Finset.mem_filter.mp k.property).2
  let f : ↥(pickIndices n I) → ↥S := fun k => Classical.choose (hw k)
  have hlt : ∀ a b : pickIndices n I, a.val < b.val → (f a).val < (f b).val :=
    fun a b hab => Nat.lt_of_le_of_lt (Classical.choose_spec (hw a)).1
      ((Classical.choose_spec (hw b)).2 a.val hab)
  have hinj : Function.Injective f :=
    fun a b hab => Subtype.ext (Nat.le_antisymm
      (Nat.le_of_not_gt fun hba => (hlt b a hba).ne (congrArg Subtype.val hab.symm))
      (Nat.le_of_not_gt fun hab' => (hlt a b hab').ne (congrArg Subtype.val hab)))
  (Finset.card_image_of_injOn (z_injOn h)).trans_le
    (Finset.card_le_card_of_injective hinj)

end
end P48
