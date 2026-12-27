import Assembly
import Solid
import Mathlib.Logic.Equiv.Basic

namespace P48
variable {n : ℕ} {E : Fin n → Fin n → Prop}

theorem cycle_formula (hn : 3 ≤ n) (hc : Cycle E) :
    (∃ p, GoodCut E p) ∧ ∀ p, GoodCut E p →
      Solid E (solution E p) ∧ (solution E p).card = formula E p ∧
      ∀ S, Solid E S → formula E p ≤ S.card := by
  refine ⟨cut_exists hn E, ?_⟩
  intro p hp
  refine ⟨(solid_iff_hits E _).mpr (solution_hits hc p), size_eq E p, ?_⟩
  intro S hs
  obtain ⟨T, ht, hm, hl⟩ := to_cut hn hc hp S ((solid_iff_hits E S).mp hs)
  rw [← size_eq]
  exact le_trans (fixed_min hc T hm ht) hl

section Transport
variable {A B : Type} {F : A → A → Prop} {G : B → B → Prop}
lemma map_walk (f : A → B) (hf : ∀ a b, F a b → G (f a) (f b))
    {x y k} (hw : Walk F x y k) : Walk G (f x) (f y) k := by
  induction hw with
  | nil => exact .nil _
  | step e _ ih => exact .step (hf _ _ e) ih

lemma map_solid [DecidableEq B] (e : A ≃ B)
    (he : ∀ a b, F a b ↔ G (e a) (e b)) {S : Finset A}
    (hS : Solid F S) : Solid G (S.image e) := by
  rw [solid_iff_hits] at hS ⊢
  intro u v huv
  obtain ⟨s, hs, k, w, hw⟩ := hS _ _ (e.symm.injective.ne huv)
  refine ⟨e s, Finset.mem_image_of_mem _ hs, k, ?_, ?_⟩
  · simpa using map_walk e (fun a b => (he a b).mp) w
  · intro j hj
    have h' : ∀ a b, G a b → F (e.symm a) (e.symm b) := by
      intro a b h
      exact (he _ _).mpr (by simpa using h)
    exact hw j (by simpa using map_walk _ h' hj)
end Transport

variable {V : Type}
def labeled (D : V → V → Prop) (e : Fin n ≃ V) (a b : Fin n) := D (e a) (e b)

open Classical in
theorem original_problem (hn : 3 ≤ n) (D : V → V → Prop)
    (e : Fin n ≃ V) (h : ∀ i j, (D (e i) (e j) ∨ D (e j) (e i)) ↔ Adj i j) :
    (∃ p, GoodCut (labeled D e) p) ∧ ∀ p, GoodCut (labeled D e) p →
      Solid D ((solution (labeled D e) p).image e) ∧
      ((solution (labeled D e) p).image e).card = formula (labeled D e) p ∧
      ∀ T, Solid D T → formula (labeled D e) p ≤ T.card := by
  have hc : Cycle (labeled D e) := h
  obtain ⟨hex, hall⟩ := cycle_formula hn hc
  refine ⟨hex, ?_⟩
  intro p hp
  obtain ⟨hs, hc', hm⟩ := hall p hp
  refine ⟨map_solid e (fun _ _ => Iff.rfl) hs, ?_, ?_⟩
  · exact (Finset.card_image_of_injOn e.injective.injOn).trans hc'
  · intro T ht
    have he : ∀ a b, D a b ↔ labeled D e (e.symm a) (e.symm b) := by simp [labeled]
    exact le_trans (hm _ (map_solid e.symm he ht)) Finset.card_image_le
end P48
