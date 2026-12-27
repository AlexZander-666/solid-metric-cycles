import Coords

/-! Directed distances, solid resolving sets, and admissible cycle cuts. -/

namespace P48
section Distances
variable {V : Type}

/-- The minimum length of a directed walk, with infinity for an unreachable target. -/
noncomputable def distance (E : V → V → Prop) (s u : V) : WithTop ℕ := by
  classical
  exact if h : ∃ k, Walk E s u k then ↑(Nat.find h) else ⊤

/-- The distance to a nonempty finite set, allowing all distances to be infinite. -/
noncomputable def setDistance (E : V → V → Prop) (s : V) (X : Finset V) (hX : X.Nonempty) :
    WithTop ℕ :=
  (X.image (distance E s)).min' (hX.image _)

/-- Definition 1.1 for a finite vertex type. The set may contain the tested vertex. -/
def Solid (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ (v : V) (X : Finset V) (hX : X.Nonempty), X ≠ {v} →
    ∃ s ∈ S, distance E s v ≠ setDistance E s X hX

/-- Every walk provides a finite upper bound on distance. -/
lemma distance_le_walk {E : V → V → Prop} {s u : V} {k : ℕ} (h : Walk E s u k) :
    distance E s u ≤ ↑k := by
  classical
  have hk : ∃ j, Walk E s u j := ⟨k, h⟩
  rw [distance, dif_pos hk]
  exact WithTop.coe_le_coe.mpr (Nat.find_min' hk h)

/-- The walk formulation of a strict preference agrees with extended distances. -/
theorem wins_iff_distance_lt (E : V → V → Prop) (s u v : V) :
    Wins E s u v ↔ distance E s u < distance E s v := by
  classical
  constructor
  · rintro ⟨k, hku, hkv⟩
    refine lt_of_le_of_lt (distance_le_walk hku) ?_
    rw [distance]
    split
    · next h => exact WithTop.coe_lt_coe.mpr (hkv _ (Nat.find_spec h))
    · exact WithTop.coe_lt_top k
  · intro h
    unfold distance at h
    split at h
    · next hu =>
      refine ⟨Nat.find hu, Nat.find_spec hu, fun j hj ↦ ?_⟩
      exact WithTop.coe_lt_coe.mp (lt_of_lt_of_le h (distance_le_walk hj))
    · exact (not_top_lt h).elim

/-- On finite graphs, solidity is equivalent to hitting every ordered witness set. -/
theorem solid_iff_hits (E : V → V → Prop) (S : Finset V) : Solid E S ↔ Hits E S := by
  classical
  constructor
  · intro hs u v huv
    have hne : ({u, v} : Finset V) ≠ {v} := by
      intro he
      have hu : u ∈ ({u, v} : Finset V) := by simp
      rw [he] at hu
      exact huv (Finset.mem_singleton.mp hu)
    obtain ⟨s, hS, hdist⟩ := hs v {u, v} (by simp) hne
    refine ⟨s, hS, (wins_iff_distance_lt E s u v).mpr (lt_of_not_ge ?_)⟩
    intro hle
    apply hdist
    simp only [setDistance, Finset.image_insert, Finset.image_singleton, Finset.min'_pair,
      min_eq_right hle]
  · intro hs v X hX hne
    have hu : ∃ u ∈ X, u ≠ v := by
      by_contra! hall
      obtain ⟨x, hx⟩ := hX
      exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hall x hx ▸ hx, hall⟩)
    obtain ⟨u, hum, huv⟩ := hu
    obtain ⟨s, hS, hw⟩ := hs u v huv
    refine ⟨s, hS, ne_of_gt (lt_of_le_of_lt ?_ ((wins_iff_distance_lt E s u v).mp hw))⟩
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem (distance E s) hum)

end Distances

section Cuts
variable {n : ℕ}

/-- Use the tail of any one-way edge, or any vertex if every arc is reversible. -/
def GoodCut (E : Fin n → Fin n → Prop) (p : Fin n) : Prop :=
  (∃ y, E p y ∧ ¬ E y p) ∨ (∀ x y, E x y → E y x)

/-- A cut can be chosen before the hitting set is known. -/
theorem cut_exists (hn : 3 ≤ n) (E : Fin n → Fin n → Prop) : ∃ p, GoodCut E p := by
  by_cases hr : ∀ x y, E x y → E y x
  · exact ⟨⟨0, by omega⟩, Or.inr hr⟩
  · push Not at hr
    obtain ⟨p, y, h, h'⟩ := hr
    exact ⟨p, Or.inl ⟨y, h, h'⟩⟩

/-- Every nontrivial walk to a vertex with a unique possible predecessor has a
shorter prefix to that predecessor. This also applies if there is no incoming arc. -/
lemma prefix_to_predecessor {V : Type} {E : V → V → Prop} {x p q : V} {k : ℕ}
    (h : Walk E x p k) (hin : ∀ z, E z p → z = q) :
    x = p ∨ ∃ j, Walk E x q j ∧ j < k := by
  induction h with
  | nil => exact Or.inl rfl
  | @step x y p k hxy _ ih =>
    right
    rcases ih hin with heq | ⟨j, hw, hj⟩
    · subst y
      have := hin x hxy
      subst x
      exact ⟨0, Walk.nil q, Nat.zero_lt_succ _⟩
    · exact ⟨j + 1, Walk.step hxy hw, Nat.succ_lt_succ hj⟩

/-- The other neighbor is the only possible predecessor of the tail of a one-way arc. -/
lemma only_predecessor (hn : 3 ≤ n) {E : Fin n → Fin n → Prop} (hc : Cycle E)
    {p y : Fin n} (hpy : E p y) (hyp : ¬ E y p) :
    ∃ q, p ≠ q ∧ ∀ z, E z p → z = q := by
  obtain ⟨d, hd⟩ : ∃ d, dir d p y = 1 := by
    rcases (hc p y).mp (Or.inl hpy) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  refine ⟨ray (!d) p 1, ?_, ?_⟩
  · have ho := dir_ray (!d) p (show 1 < n by omega)
    intro he
    rw [← he] at ho
    simp [dir] at ho
  · intro z hz
    have hne : z ≠ y := fun he ↦ hyp (he ▸ hz)
    apply dir_inj (!d) p
    rw [dir_ray (!d) p (show 1 < n by omega)]
    have h : dir d p z = 1 ∨ dir (!d) p z = 1 := by
      have ha := (hc p z).mp (Or.inr hz)
      cases d
      · exact Or.symm ha
      · exact ha
    exact h.resolve_left fun hz' ↦ hne (dir_inj d p (hz'.trans hd.symm))

/-- Any hitting set contains the tail of every one-way arc. -/
theorem tail_mem_of_hits (hn : 3 ≤ n) {E : Fin n → Fin n → Prop} (hc : Cycle E)
    {p y : Fin n} (hpy : E p y) (hyp : ¬ E y p) {S : Finset (Fin n)} (hs : Hits E S) :
    p ∈ S := by
  obtain ⟨q, hpq, hin⟩ := only_predecessor hn hc hpy hyp
  obtain ⟨s, hS, k, hw, hlt⟩ := hs p q hpq
  rcases prefix_to_predecessor hw hin with he | ⟨j, hj, hk⟩
  · exact he ▸ hS
  · exact (Nat.lt_asymm hk (hlt j hj)).elim

/-- The rotation sending vertex a to vertex b. -/
def rotation (a b x : Fin n) : Fin n := pos b (off a x)

/-- Rotating back restores each vertex. -/
@[simp] lemma rotation_cancel (a b x : Fin n) : rotation b a (rotation a b x) = x := by
  unfold rotation
  rw [off_pos b (off_lt a x), pos_off]

/-- Rotation preserves clockwise offsets, also when it crosses the zero label. -/
lemma rotation_off (a b x y : Fin n) :
    off (rotation a b x) (rotation a b y) = off x y := by
  have hx : off b (rotation a b x) = off a x := off_pos b (off_lt a x)
  have hy : off b (rotation a b y) = off a y := off_pos b (off_lt a y)
  have h := off_add b (rotation a b x) (rotation a b y)
  have h' := off_add a x y
  have := off_lt x y
  have := off_lt (rotation a b x) (rotation a b y)
  omega

/-- In a bidirected cycle rotations preserve walks of every prescribed length. -/
lemma rotate_walk {E : Fin n → Fin n → Prop} (hc : Cycle E)
    (hr : ∀ x y, E x y → E y x) (a b : Fin n) {x y : Fin n} {k : ℕ} (hw : Walk E x y k) :
    Walk E (rotation a b x) (rotation a b y) k := by
  induction hw with
  | nil => exact Walk.nil _
  | @step x y z k hxy _ ih =>
    refine Walk.step ?_ ih
    have ha : Adj (rotation a b x) (rotation a b y) := by
      unfold Adj
      rw [rotation_off, rotation_off]
      exact (hc x y).mp (Or.inl hxy)
    exact ((hc _ _).mpr ha).elim id (hr _ _)

/-- A hitting set in a bidirected cycle can be moved to any rotation. -/
lemma rotate_hits {E : Fin n → Fin n → Prop} (hc : Cycle E)
    (hr : ∀ x y, E x y → E y x) (a b : Fin n) {S : Finset (Fin n)} (hs : Hits E S) :
    Hits E (S.image (rotation a b)) := by
  intro u v huv
  have hne : rotation b a u ≠ rotation b a v := by
    intro he
    apply huv
    simpa using congrArg (rotation a b) he
  obtain ⟨s, hS, k, hw, hlt⟩ := hs _ _ hne
  refine ⟨rotation a b s, Finset.mem_image_of_mem _ hS, k, ?_, ?_⟩
  · simpa using rotate_walk hc hr a b hw
  · intro j hj
    apply hlt
    simpa using rotate_walk hc hr b a hj

/-- Constraining a hitting set to contain an admissible cut has no extra cost. -/
theorem to_cut (hn : 3 ≤ n) {E : Fin n → Fin n → Prop} (hc : Cycle E)
    {p : Fin n} (hp : GoodCut E p) (S : Finset (Fin n)) (hs : Hits E S) :
    ∃ T, Hits E T ∧ p ∈ T ∧ T.card ≤ S.card := by
  rcases hp with ⟨y, hpy, hyp⟩ | hr
  · exact ⟨S, hs, tail_mem_of_hits hn hc hpy hyp hs, le_rfl⟩
  · obtain ⟨s, hS, _⟩ := hs ⟨0, by omega⟩ ⟨1, by omega⟩
      (fun he ↦ Nat.zero_ne_one (congrArg Fin.val he))
    refine ⟨S.image (rotation s p), rotate_hits hc hr s p hs, ?_, Finset.card_image_le⟩
    refine Finset.mem_image.mpr ⟨s, hS, ?_⟩
    exact off_inj p ((off_pos p (off_lt s s)).trans (by simp))

end Cuts
end P48
