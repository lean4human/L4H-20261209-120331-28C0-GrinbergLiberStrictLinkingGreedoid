-- trureturing-ref: a622a3d3b2571a9fed0d1eeca54ae014c222e49b
import Target
import D5.S0.Certificates.Combinatorics.GrinbergLiberStrictLinkingRefutation
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Lattice

open scoped BigOperators

set_option autoImplicit false

universe u v w

namespace GrinbergLiberAdapter

open D5.S0.Certificates.Combinatorics.GrinbergLiberStrictLinkingRefutation

-- Respect the upstream numbering of the root, the two internal vertices, and the leaves.
private def parent (v : Vertex) : Vertex :=
  if v.val < 3 then 0 else if v.val < 5 then 1 else 2

private theorem parent_twice : ∀ v : Vertex, parent^[2] v = 0 := by decide

private def liftedParent (x : ULift.{u} Vertex) : ULift.{u} Vertex :=
  ⟨parent x.down⟩

private theorem iterate_down (n : ℕ) (x : ULift.{u} Vertex) :
    (liftedParent^[n] x).down = parent^[n] x.down := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (liftedParent x)

private def tree : GrinbergLiber.RootedTree (ULift.{u} Vertex) where
  root := ⟨0⟩
  parent := liftedParent
  parent_root := rfl
  reaches_root x := ⟨2, ULift.down_injective ((iterate_down 2 x).trans (parent_twice x.down))⟩

private abbrev liftLeaves : Leaf ≃ ULift.{v} Leaf := Equiv.ulift.symm

private def leafEmbedding : ULift.{v} Leaf ↪ ULift.{u} Vertex where
  toFun a := ⟨leafVertex a.down⟩
  inj' := by
    intro a b h
    have hval := congrArg (fun x : ULift.{u} Vertex => x.down.val) h
    change a.down.val + 3 = b.down.val + 3 at hval
    exact ULift.down_injective (Fin.ext (Nat.add_right_cancel hval))

private theorem leafEmbedding_isLeaf :
    ∀ a : ULift.{v} Leaf, GrinbergLiber.IsLeaf tree.{u} (leafEmbedding a) := by
  have hleaves : ∀ (a : Leaf) (x : Vertex), x ≠ 0 → parent x ≠ leafVertex a := by decide
  intro a x hx hparent
  exact hleaves a.down x.down (fun h => hx (ULift.down_injective h))
    (congrArg ULift.down hparent)

-- Upstream edge e has non-root endpoint e + 1 in the frozen tree model.
private def edgeVertex (e : Edge) : Vertex :=
  ⟨e.val + 1, by have h := e.isLt; omega⟩

private theorem edgeVertex_ne_root (e : Edge) : edgeVertex e ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  change e.val + 1 = 0 at hval
  omega

private def edgeEquiv : Edge ≃ GrinbergLiber.Edge tree.{u} where
  toFun e := ⟨⟨edgeVertex e⟩, fun h => edgeVertex_ne_root e (congrArg ULift.down h)⟩
  invFun e := ⟨e.val.down.val - 1, by have h := e.val.down.isLt; omega⟩
  left_inv e := by
    apply Fin.ext
    change e.val + 1 - 1 = e.val
    omega
  right_inv e := by
    have hne : e.val.down.val ≠ 0 := by
      intro h
      exact e.property (ULift.down_injective (Fin.ext h))
    apply Subtype.ext
    apply ULift.down_injective
    apply Fin.ext
    change e.val.down.val - 1 + 1 = e.val.down.val
    omega

private theorem short_path_iff :
    ∀ (e : Edge) (a : Leaf),
      (leafVertex a = edgeVertex e ∨ parent (leafVertex a) = edgeVertex e) ↔
        e ∈ rootPath (leafVertex a) := by decide

private theorem reaches_edge_iff (e : Edge) (a : Leaf) :
    (∃ n : ℕ, parent^[n] (leafVertex a) = edgeVertex e) ↔
      e ∈ rootPath (leafVertex a) := by
  rw [← short_path_iff e a]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n =>
      cases n with
      | zero => exact Or.inr (by simpa only [Function.iterate_one] using hn)
      | succ n =>
        have hdepth : parent^[n.succ.succ] (leafVertex a) = 0 := by
          rw [show n.succ.succ = 2 + n by omega, Function.iterate_add_apply]
          exact parent_twice _
        exact (edgeVertex_ne_root e (hn.symm.trans hdepth)).elim
  · rintro (ha | ha)
    · exact ⟨0, ha⟩
    · exact ⟨1, by simpa only [Function.iterate_one] using ha⟩

private theorem descendantCount_eq (e : Edge) (selected : Finset Leaf) :
    GrinbergLiber.descendantCount tree.{u} leafEmbedding (edgeEquiv e)
      (selected.map liftLeaves.{v}.toEmbedding) =
      (selected ∩ descendants e).card := by
  classical
  unfold GrinbergLiber.descendantCount
  rw [Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.ext
  intro a
  simp only [Finset.mem_filter, Finset.mem_inter, descendants, Finset.mem_univ, true_and]
  refine and_congr Iff.rfl (Iff.trans ?_ (reaches_edge_iff e a))
  change (∃ n : ℕ, liftedParent^[n] (ULift.up (leafVertex a) : ULift.{u} Vertex) =
    ULift.up (edgeVertex e)) ↔ (∃ n : ℕ, parent^[n] (leafVertex a) = edgeVertex e)
  refine exists_congr (fun n => ?_)
  constructor
  · intro h
    exact (iterate_down n _).symm.trans (congrArg ULift.down h)
  · intro h
    exact ULift.down_injective ((iterate_down n _).trans h)

private def weight (e : GrinbergLiber.Edge tree.{u}) (j : ℕ) : ULift.{w} ℤ :=
  ⟨phi (edgeEquiv.symm e) j⟩

private theorem phi_concave (e : Edge) (j : ℕ) (hj : 1 ≤ j) :
    phi e (j - 1) - phi e j ≤ phi e j - phi e (j + 1) := by
  by_cases he : e.val < 2
  · by_cases h : j = 1
    · subst j
      simp only [phi, if_pos he] <;> decide
    · have hprev : (1 : ℤ) ≤ ((j - 1 : ℕ) : ℤ) := by omega
      have hcur : (1 : ℤ) ≤ (j : ℤ) := by omega
      have hnext : (1 : ℤ) ≤ ((j + 1 : ℕ) : ℤ) := by omega
      simp only [phi, if_pos he, min_eq_right hprev, min_eq_right hcur,
        min_eq_right hnext, sub_self, le_rfl]
  · simp [phi, he]

private theorem score_eq_objective (selected : Finset Leaf) :
    (GrinbergLiber.score tree.{u} leafEmbedding
      (weight : GrinbergLiber.Edge tree.{u} → ℕ → ULift.{w} ℤ)
      (selected.map liftLeaves.{v}.toEmbedding)).down = objective selected := by
  classical
  change AddEquiv.ulift (GrinbergLiber.score tree leafEmbedding weight
    (selected.map liftLeaves.{v}.toEmbedding) : ULift.{w} ℤ) = objective selected
  unfold objective GrinbergLiber.score
  rw [map_sum]
  symm
  refine Fintype.sum_equiv edgeEquiv _ _ ?_
  intro e
  simp only [descendantCount_eq, weight, Equiv.symm_apply_apply] <;> rfl

private theorem maximizing_iff (selected : Finset Leaf) :
    (∀ other : Finset (ULift.{v} Leaf),
      other.card = (selected.map liftLeaves.{v}.toEmbedding).card →
      (GrinbergLiber.score tree.{u} leafEmbedding weight other : ULift.{w} ℤ) ≤
        GrinbergLiber.score tree.{u} leafEmbedding weight
          (selected.map liftLeaves.{v}.toEmbedding)) ↔ Maximizing selected := by
  change (∀ other : Finset (ULift.{v} Leaf),
    other.card = (selected.map liftLeaves.{v}.toEmbedding).card →
    (GrinbergLiber.score tree.{u} leafEmbedding weight other : ULift.{w} ℤ).down ≤
      (GrinbergLiber.score tree.{u} leafEmbedding weight
        (selected.map liftLeaves.{v}.toEmbedding) : ULift.{w} ℤ).down) ↔ Maximizing selected
  refine (liftLeaves.{v}.finsetCongr.forall_congr_right).symm.trans ?_
  simp only [Equiv.finsetCongr_apply, Finset.card_map, score_eq_objective, Maximizing]

private theorem ordered_paths_as_map {R : Leaf → Leaf → Prop}
    {paths : List (List Leaf)} {terminals : List Leaf} (hterminals : terminals.Nodup)
    (hordered : List.Forall₂ (fun path b => path.IsChain R ∧ path.getLast? = some b)
      paths terminals) :
    ∃ q : Leaf → List Leaf, paths = terminals.map q ∧
      ∀ b ∈ terminals, (q b).IsChain R ∧ (q b).getLast? = some b := by
  induction hordered with
  | nil => exact ⟨fun _ => [], rfl, by simp⟩
  | @cons path b paths terminals hpath _ ih =>
    obtain ⟨hb, htail⟩ := List.nodup_cons.mp hterminals
    obtain ⟨q, hq, hspec⟩ := ih htail
    let q' : Leaf → List Leaf := fun c => if c = b then path else q c
    have hq_tail : ∀ c ∈ terminals, q' c = q c := by
      intro c hc
      exact if_neg (fun h => hb (h ▸ hc))
    refine ⟨q', ?_, ?_⟩
    · change path :: paths = q' b :: terminals.map q'
      rw [show q' b = path by simp [q'], hq, List.map_congr_left hq_tail]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simpa [q'] using hpath
      · rw [hq_tail c hc]
        exact hspec c hc

private theorem nodup_paths_iff {terminals : List Leaf} (hterminals : terminals.Nodup)
    (q : Leaf → List Leaf) :
    (terminals.map q).flatten.Nodup ↔
      (∀ b ∈ terminals, (q b).Nodup) ∧
      (∀ b ∈ terminals, ∀ c ∈ terminals, b ≠ c → ∀ v ∈ q b, v ∉ q c) := by
  change (terminals.flatMap q).Nodup ↔ _
  rw [List.nodup_flatMap]
  letI : Std.Symm (fun b c : Leaf => List.Disjoint (q b) (q c)) :=
    ⟨fun _ _ h => h.symm⟩
  constructor
  · rintro ⟨hnodup, hdisj⟩
    change terminals.Pairwise (fun b c => List.Disjoint (q b) (q c)) at hdisj
    refine ⟨hnodup, ?_⟩
    intro b hb c hc hne v hv
    exact List.disjoint_left.mp (hdisj.forall hb hc hne) hv
  · rintro ⟨hnodup, hdisj⟩
    refine ⟨hnodup, hterminals.imp_of_mem ?_⟩
    intro b c hb hc hne
    exact List.disjoint_left.mpr (fun hv => hdisj b hb c hc hne _ hv)

/-- The frozen ordered path list and the upstream terminal-indexed paths describe the same linkage. -/
private theorem ordered_linkage_iff_bijection (R : Leaf → Leaf → Prop)
    (terminals : List Leaf) (hterminals : terminals.Nodup) (selected : Finset Leaf) :
    (∃ paths : List (List Leaf), paths.flatten.Nodup ∧
      (∀ a, (∃ path ∈ paths, path.head? = some a) ↔ a ∈ selected) ∧
      List.Forall₂ (fun path b => path.IsChain R ∧ path.getLast? = some b) paths terminals) ↔
    ∃ f : {b // b ∈ terminals.toFinset} ≃ {a // a ∈ selected},
      ∃ p : {b // b ∈ terminals.toFinset} → List Leaf,
        (∀ b, Path R (f b).val b.val (p b)) ∧
        (∀ b c, b ≠ c → ∀ v ∈ p b, v ∉ p c) := by
  classical
  constructor
  · rintro ⟨paths, hflat, hstarts, hordered⟩
    obtain ⟨q, rfl, hspec⟩ := ordered_paths_as_map hterminals hordered
    obtain ⟨hnodup, hdisj⟩ := (nodup_paths_iff hterminals q).mp hflat
    have hhead (b : Leaf) (hb : b ∈ terminals.toFinset) :
        ∃ a, a ∈ selected ∧ (q b).head? = some a := by
      have hmem := List.mem_toFinset.mp hb
      cases hq : q b with
      | nil =>
        have hlast := (hspec b hmem).2
        simp [hq] at hlast
      | cons a _ =>
        have hh : (q b).head? = some a := by simp [hq]
        exact ⟨a, (hstarts a).mp ⟨q b, List.mem_map.mpr ⟨b, hmem, rfl⟩, hh⟩, by simp [hq]⟩
    let start (b : {b // b ∈ terminals.toFinset}) : {a // a ∈ selected} :=
      ⟨Classical.choose (hhead b.val b.property),
        (Classical.choose_spec (hhead b.val b.property)).1⟩
    have hstart (b : {b // b ∈ terminals.toFinset}) :
        (q b.val).head? = some (start b).val :=
      (Classical.choose_spec (hhead b.val b.property)).2
    have hinj : Function.Injective start := by
      intro b c he
      apply Subtype.ext
      by_contra hne
      have hsval : (start b).val = (start c).val := congrArg Subtype.val he
      have hc := List.mem_of_head? (hstart c)
      rw [← hsval] at hc
      exact hdisj b.val (List.mem_toFinset.mp b.property)
        c.val (List.mem_toFinset.mp c.property) hne _ (List.mem_of_head? (hstart b)) hc
    have hsurj : Function.Surjective start := by
      intro a
      obtain ⟨path, hmem, ha⟩ := (hstarts a.val).mpr a.property
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
      let terminal : {b // b ∈ terminals.toFinset} := ⟨b, List.mem_toFinset.mpr hb⟩
      exact ⟨terminal, Subtype.ext (Option.some.inj ((hstart terminal).symm.trans ha))⟩
    refine ⟨Equiv.ofBijective start ⟨hinj, hsurj⟩, fun b => q b.val, ?_, ?_⟩
    · intro b
      have hmem := List.mem_toFinset.mp b.property
      exact ⟨hstart b, (hspec b.val hmem).2, hnodup b.val hmem, (hspec b.val hmem).1⟩
    · intro b c hne
      exact hdisj b.val (List.mem_toFinset.mp b.property)
        c.val (List.mem_toFinset.mp c.property) (fun h => hne (Subtype.ext h))
  · rintro ⟨f, p, hpaths, hdisj⟩
    let q (b : Leaf) : List Leaf := if hb : b ∈ terminals.toFinset then p ⟨b, hb⟩ else []
    have hq (b : {b // b ∈ terminals.toFinset}) : q b.val = p b := by
      rcases b with ⟨b, hb⟩
      exact dif_pos hb
    have hpath (b : {b // b ∈ terminals.toFinset}) : Path R (f b).val b.val (q b.val) := by
      rw [hq b]
      exact hpaths b
    refine ⟨terminals.map q, (nodup_paths_iff hterminals q).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro b hb
      exact (hpath ⟨b, List.mem_toFinset.mpr hb⟩).2.2.1
    · intro b hb c hc hne v hv hvc
      let b' : {b // b ∈ terminals.toFinset} := ⟨b, List.mem_toFinset.mpr hb⟩
      let c' : {b // b ∈ terminals.toFinset} := ⟨c, List.mem_toFinset.mpr hc⟩
      have hne' : b' ≠ c' := fun h => hne (congrArg Subtype.val h)
      change v ∈ q b'.val at hv
      change v ∈ q c'.val at hvc
      rw [hq b'] at hv
      rw [hq c'] at hvc
      exact hdisj b' c' hne' v hv hvc
    · intro a
      constructor
      · rintro ⟨path, hmem, hh⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
        let terminal : {b // b ∈ terminals.toFinset} := ⟨b, List.mem_toFinset.mpr hb⟩
        have he : (f terminal).val = a := Option.some.inj ((hpath terminal).1.symm.trans hh)
        exact he ▸ (f terminal).property
      · intro ha
        let b := f.symm ⟨a, ha⟩
        refine ⟨q b.val, List.mem_map.mpr ⟨b.val, List.mem_toFinset.mp b.property, rfl⟩, ?_⟩
        have he : f b = ⟨a, ha⟩ := f.apply_symm_apply _
        have hh := (hpath b).1
        rw [he] at hh
        exact hh
    · rw [List.forall₂_map_left_iff, List.forall₂_same]
      intro b hb
      have hp := hpath ⟨b, List.mem_toFinset.mpr hb⟩
      exact ⟨hp.2.2.2, hp.2.1⟩

private theorem linkage_map {α β : Type*} (e : α ≃ β) (R : β → β → Prop)
    (terminals : List α) (selected : Finset α)
    (h : GrinbergLiber.HasLinkage (fun a b => R (e a) (e b)) terminals selected) :
    GrinbergLiber.HasLinkage R (terminals.map e) (selected.map e.toEmbedding) := by
  obtain ⟨hlen, paths, hflat, hstarts, hordered⟩ := h
  refine ⟨by simpa only [Finset.card_map, List.length_map] using hlen,
    paths.map (List.map e), ?_, ?_, ?_⟩
  · rw [← List.map_flatten]
    exact List.Nodup.map e.injective hflat
  · intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨mappedPath, hmem, hhead⟩
      obtain ⟨path, hp, rfl⟩ := List.mem_map.mp hmem
      rw [List.head?_map] at hhead
      obtain ⟨a', ha', he⟩ := Option.map_eq_some_iff.mp hhead
      have ha : a' = a := e.injective he
      exact (hstarts a).mp ⟨path, hp, ha ▸ ha'⟩
    · intro ha
      obtain ⟨path, hp, hhead⟩ := (hstarts a).mpr ha
      exact ⟨path.map e, List.mem_map.mpr ⟨path, hp, rfl⟩, by simp [hhead]⟩
  · rw [Finset.card_map, ← List.map_take, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hordered.imp (fun path b hp =>
      ⟨(List.isChain_map e).mpr hp.1, by simp [hp.2]⟩)

private theorem linkage_map_iff {α β : Type*} (e : α ≃ β) (R : β → β → Prop)
    (terminals : List α) (selected : Finset α) :
    GrinbergLiber.HasLinkage R (terminals.map e) (selected.map e.toEmbedding) ↔
      GrinbergLiber.HasLinkage (fun a b => R (e a) (e b)) terminals selected := by
  constructor
  · intro h
    have hdown : GrinbergLiber.HasLinkage (fun a b => R (e (e.symm a)) (e (e.symm b)))
        (terminals.map e) (selected.map e.toEmbedding) := by
      simpa only [Equiv.apply_symm_apply] using h
    have hterminals : (terminals.map e).map e.symm = terminals := by
      simp [List.map_map, Function.comp_def]
    have hselected : (selected.map e.toEmbedding).map e.symm.toEmbedding = selected :=
      e.finsetCongr.symm_apply_apply selected
    simpa only [hterminals, hselected] using
      linkage_map e.symm (fun a b => R (e a) (e b)) _ _ hdown
  · exact linkage_map e R terminals selected

private theorem disprove : ¬ wishpool_target_prop.{u, v, w} := by
  intro h
  unfold wishpool_target_prop at h
  obtain ⟨Rlift, Wlift, hWlift, hrep⟩ :=
    h (ULift.{u} Vertex) (ULift.{v} Leaf) (ULift.{w} ℤ)
      (fun a b c hab => Int.add_le_add_right (show a.down ≤ b.down from hab) c.down)
      tree leafEmbedding leafEmbedding_isLeaf weight
      (fun e j hj _ => phi_concave (edgeEquiv.symm e) j hj)
  let R : Leaf → Leaf → Prop := fun a b => Rlift (liftLeaves a) (liftLeaves b)
  let W : List Leaf := Wlift.map liftLeaves.symm
  have hW : W.Nodup := List.Nodup.map liftLeaves.symm.injective hWlift
  have hWmap : W.map liftLeaves = Wlift := by
    simp [W, List.map_map, Function.comp_def]
  apply D5.S0.Certificates.Combinatorics.GrinbergLiberStrictLinkingRefutation.result
  refine ⟨R, W, hW, ?_⟩
  intro selected
  have hmatch : Maximizing selected ↔ GrinbergLiber.HasLinkage R W selected := by
    have hrep' := hrep (selected.map liftLeaves.{v}.toEmbedding)
    rw [← hWmap] at hrep'
    exact (maximizing_iff selected).symm.trans
      (hrep'.trans (linkage_map_iff liftLeaves Rlift W selected))
  refine hmatch.trans ?_
  unfold GrinbergLiber.HasLinkage
  have hprefix : (W.take selected.card).Nodup := (List.take_sublist _ _).nodup hW
  exact and_congr Iff.rfl (ordered_linkage_iff_bijection R _ hprefix selected)

end GrinbergLiberAdapter

theorem wishpool_disproof : ¬ wishpool_target_prop.{u, v, w} :=
  GrinbergLiberAdapter.disprove
