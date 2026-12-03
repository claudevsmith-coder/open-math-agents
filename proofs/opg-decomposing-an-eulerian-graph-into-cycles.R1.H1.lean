import OMAReductions.R_opg_decomposing_an_eulerian_graph_into_cycles_R1

-- Step opg-decomposing-an-eulerian-graph-into-cycles.R1.H1: hypothesis H1 of reduction opg-decomposing-an-eulerian-graph-into-cycles.R1
-- Credit: @claudevsmith-coder

namespace HajosMaxDeg4

open Classical
open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles
open OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1

/-! ## Section 1: Basic Graph Helpers, Canonical Edge Sets, List Paths/Cycles, and Eulerian Decomp -/

section Basic

variable {V : Type*}

private lemma adj_symm {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.Adj v u :=
  G.symm.symm u v h

private lemma adj_irrefl {G : SimpleGraph V} (v : V) : ¬ G.Adj v v :=
  G.loopless.irrefl v

private lemma adj_ne {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : u ≠ v :=
  G.ne_of_adj h

private noncomputable def nbhd [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (G.Adj v)

private noncomputable def deg [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (nbhd G v).card

private noncomputable def noniso [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => 0 < deg G v)

/-- Canonical finset of edges independent of `Fintype G.edgeSet` instance choices. -/
private noncomputable def efin [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => e ∈ G.edgeSet)

private lemma mem_efin [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ efin G ↔ e ∈ G.edgeSet := by
  simp [efin]

private lemma efin_eq_edgeFinset [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    efin G = G.edgeFinset := by
  ext e; simp [efin, SimpleGraph.mem_edgeFinset]

private lemma mem_nbhd [Fintype V] {G : SimpleGraph V} {u v : V} :
    v ∈ nbhd G u ↔ G.Adj u v := by
  simp [nbhd]

private lemma deg_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg G v = G.degree v := by
  unfold deg nbhd SimpleGraph.degree SimpleGraph.neighborFinset SimpleGraph.neighborSet
  congr 1; ext u; simp

private lemma mem_noniso [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ noniso G ↔ ∃ u, G.Adj v u := by
  simp [noniso, deg, Finset.card_pos, Finset.Nonempty, mem_nbhd]

private lemma deg_eq_zero_iff [Fintype V] {G : SimpleGraph V} {v : V} :
    deg G v = 0 ↔ ∀ u, ¬ G.Adj v u := by
  simp [deg, nbhd, Finset.filter_eq_empty_iff]

private lemma deg_mono [Fintype V] {H G : SimpleGraph V} (hle : H ≤ G) (v : V) :
    deg H v ≤ deg G v := by
  apply Finset.card_le_card
  intro u hu; rw [mem_nbhd] at hu ⊢; exact hle hu

private lemma deg_sup_of_disj [Fintype V] {H₁ H₂ : SimpleGraph V} (hd : H₁ ⊓ H₂ = ⊥) (v : V) :
    deg (H₁ ⊔ H₂) v = deg H₁ v + deg H₂ v := by
  have hunion : nbhd (H₁ ⊔ H₂) v = nbhd H₁ v ∪ nbhd H₂ v := by
    ext u; simp [mem_nbhd, SimpleGraph.sup_adj]
  have hdisj : Disjoint (nbhd H₁ v) (nbhd H₂ v) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [mem_nbhd] at h1 h2
    have : (H₁ ⊓ H₂).Adj v u := ⟨h1, h2⟩
    rw [hd] at this; exact this
  unfold deg; rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma deg_sdiff [Fintype V] {H K : SimpleGraph V} (hle : K ≤ H) (v : V) :
    deg (H \ K) v + deg K v = deg H v := by
  have h1 : (H \ K) ⊔ K = H := sdiff_sup_cancel hle
  have h2 : (H \ K) ⊓ K = ⊥ := disjoint_sdiff_self_left.eq_bot
  rw [← deg_sup_of_disj h2 v, h1]

private lemma sum_deg_eq_two_mul_efin [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, deg G v = 2 * (efin G).card := by
  rw [efin_eq_edgeFinset G]
  have h := G.sum_degrees_eq_twice_card_edges
  convert h using 1
  apply Finset.sum_congr rfl
  intro v _; exact deg_eq_degree G v

private lemma even_sum_deg [Fintype V] (G : SimpleGraph V) :
    Even (∑ v : V, deg G v) := by
  rw [sum_deg_eq_two_mul_efin]
  exact ⟨(efin G).card, by ring⟩

private lemma efin_sup [Fintype V] (H₁ H₂ : SimpleGraph V) :
    efin (H₁ ⊔ H₂) = efin H₁ ∪ efin H₂ := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [mem_efin]

private lemma disjoint_efin_of_inf_bot [Fintype V] {H₁ H₂ : SimpleGraph V}
    (hd : H₁ ⊓ H₂ = ⊥) : Disjoint (efin H₁) (efin H₂) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_efin] at h1 h2
    have : (H₁ ⊓ H₂).Adj u v := ⟨h1, h2⟩
    rw [hd] at this; exact this

private lemma efin_card_sdiff [Fintype V] {H K : SimpleGraph V} (hle : K ≤ H) :
    (efin (H \ K)).card + (efin K).card = (efin H).card := by
  have h1 : (H \ K) ⊔ K = H := sdiff_sup_cancel hle
  have h2 : (H \ K) ⊓ K = ⊥ := disjoint_sdiff_self_left.eq_bot
  rw [← Finset.card_union_of_disjoint (disjoint_efin_of_inf_bot h2), ← efin_sup, h1]

private lemma efin_bot [Fintype V] : efin (⊥ : SimpleGraph V) = ∅ := by
  ext e; simp [mem_efin]

private lemma efin_mono [Fintype V] {H G : SimpleGraph V} (hle : H ≤ G) :
    efin H ⊆ efin G := by
  intro e he
  induction e using Sym2.ind with
  | _ u v => exact mem_efin.mpr (hle (mem_efin.mp he))

private lemma efin_nonempty_iff_noniso [Fintype V] {G : SimpleGraph V} :
    (efin G).Nonempty ↔ (noniso G).Nonempty := by
  constructor
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, mem_noniso.mpr ⟨v, mem_efin.mp he⟩⟩
  · rintro ⟨u, hu⟩
    rcases mem_noniso.mp hu with ⟨v, huv⟩
    exact ⟨s(u, v), mem_efin.mpr huv⟩

private lemma card_efin_le_choose2 [Fintype V] (G : SimpleGraph V) :
    2 * (efin G).card ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← sum_deg_eq_two_mul_efin]
  have hle : ∀ v : V, deg G v ≤ Fintype.card V - 1 := by
    intro v
    have hsub : nbhd G v ⊆ Finset.univ.erase v := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨(adj_ne (mem_nbhd.mp hu)).symm, Finset.mem_univ u⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at this
    exact this
  calc ∑ v : V, deg G v ≤ ∑ _v : V, (Fintype.card V - 1) := Finset.sum_le_sum (fun v _ => hle v)
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

private def edgeGraph (a b : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) = s(a, b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### List-Based Paths and Cycles -/

private def AdjChain (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => G.Adj a b ∧ AdjChain G (b :: t)

private def listEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: listEdges (b :: t)

private def IsPathList (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ AdjChain G L

private def cycleChain : List V → List V
  | [] => []
  | a :: t => (a :: t) ++ [a]

private def IsCycleList (G : SimpleGraph V) (L : List V) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧ AdjChain G (cycleChain L)

private noncomputable def listGraph (G : SimpleGraph V) (L : List V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ listEdges L
  symm := ⟨fun _ _ h => ⟨adj_symm h.1, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h => adj_irrefl v h.1⟩

private lemma listGraph_le {G : SimpleGraph V} (L : List V) : listGraph G L ≤ G :=
  fun _ _ h => h.1

private lemma adjChain_mono {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {L : List V}, AdjChain H L → AdjChain G L
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨h1, h2⟩ => ⟨hle h1, adjChain_mono hle h2⟩

private lemma isPathList_mono {H G : SimpleGraph V} (hle : H ≤ G) {L : List V}
    (h : IsPathList H L) : IsPathList G L :=
  ⟨h.1, h.2.1, adjChain_mono hle h.2.2⟩

private lemma isCycleList_mono {H G : SimpleGraph V} (hle : H ≤ G) {L : List V}
    (h : IsCycleList H L) : IsCycleList G L :=
  ⟨h.1, h.2.1, adjChain_mono hle h.2.2⟩

private lemma mem_of_mem_listEdges :
    ∀ {L : List V} {u v : V}, s(u, v) ∈ listEdges L → u ∈ L ∧ v ∈ L
  | [], _, _, h => by simp [listEdges] at h
  | [_], _, _, h => by simp [listEdges] at h
  | a :: b :: t, u, v, h => by
    simp only [listEdges, List.mem_cons] at h
    rcases h with heq | htail
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · obtain ⟨hu, hv⟩ := mem_of_mem_listEdges htail
      exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv⟩

private lemma adj_of_mem_listEdges {G : SimpleGraph V} :
    ∀ {L : List V} (_ : AdjChain G L) {u v : V}, s(u, v) ∈ listEdges L → G.Adj u v
  | [], _, _, _, h => by simp [listEdges] at h
  | [_], _, _, _, h => by simp [listEdges] at h
  | a :: b :: t, ⟨hab, hrest⟩, u, v, h => by
    simp only [listEdges, List.mem_cons] at h
    rcases h with heq | htail
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact adj_symm hab
    · exact adj_of_mem_listEdges hrest htail

private lemma listGraph_efin [Fintype V] {G : SimpleGraph V} {L : List V} (h : AdjChain G L) :
    efin (listGraph G L) = (listEdges L).toFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_efin, List.mem_toFinset]
    change (G.Adj u v ∧ s(u, v) ∈ listEdges L) ↔ s(u, v) ∈ listEdges L
    exact ⟨And.right, fun hs => ⟨adj_of_mem_listEdges h hs, hs⟩⟩

private lemma adjChain_append_cons {G : SimpleGraph V} :
    ∀ {A B : List V} {x : V}, AdjChain G (A ++ [x]) → AdjChain G (x :: B) →
      AdjChain G (A ++ x :: B)
  | [], _, _, _, hB => hB
  | [a], B, x, hA, hB => by
    simp only [List.singleton_append] at hA ⊢
    exact ⟨hA.1, hB⟩
  | a :: b :: t, B, x, hA, hB => by
    simp only [List.cons_append] at hA ⊢
    exact ⟨hA.1, adjChain_append_cons (A := b :: t) hA.2 hB⟩

private lemma adjChain_of_append_left {G : SimpleGraph V} :
    ∀ {A B : List V}, AdjChain G (A ++ B) → AdjChain G A
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: t, B, h => by
    simp only [List.cons_append] at h
    exact ⟨h.1, adjChain_of_append_left (A := b :: t) (B := B) h.2⟩

private lemma adjChain_of_append_right {G : SimpleGraph V} :
    ∀ {A B : List V}, AdjChain G (A ++ B) → AdjChain G B
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: b :: t, B, h => adjChain_of_append_right (A := b :: t) (B := B) h.2

private lemma listEdges_append_cons :
    ∀ (A : List V) (x : V) (B : List V),
      listEdges (A ++ x :: B) = listEdges (A ++ [x]) ++ listEdges (x :: B)
  | [], _, _ => rfl
  | [a], _, _ => rfl
  | a :: b :: t, x, B => by
    simp only [List.cons_append, listEdges]
    have ih := listEdges_append_cons (b :: t) x B
    simp only [List.cons_append] at ih
    rw [ih]

private lemma adjChain_reverse {G : SimpleGraph V} :
    ∀ {L : List V}, AdjChain G L → AdjChain G L.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: t, ⟨hab, hrest⟩ => by
    have ih := adjChain_reverse hrest
    rw [List.reverse_cons]
    have h1 : (b :: t).reverse = t.reverse ++ [b] := List.reverse_cons
    rw [h1] at ih ⊢
    rw [List.append_assoc]
    exact adjChain_append_cons ih ⟨adj_symm hab, trivial⟩

private lemma listEdges_reverse :
    ∀ (L : List V), listEdges L.reverse = (listEdges L).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := listEdges_reverse (b :: t)
    have h1 : (b :: t).reverse = t.reverse ++ [b] := List.reverse_cons
    rw [List.reverse_cons, h1, List.append_assoc]
    change listEdges (t.reverse ++ b :: [a]) = (s(a, b) :: listEdges (b :: t)).reverse
    rw [listEdges_append_cons, ← h1, ih]
    simp [listEdges, Sym2.eq_swap]

private lemma mem_listEdges_reverse {L : List V} {e : Sym2 V} :
    e ∈ listEdges L.reverse ↔ e ∈ listEdges L := by
  rw [listEdges_reverse, List.mem_reverse]

private lemma isPathList_reverse {G : SimpleGraph V} {L : List V} (h : IsPathList G L) :
    IsPathList G L.reverse :=
  ⟨by simp [h.1], List.nodup_reverse.mpr h.2.1, adjChain_reverse h.2.2⟩

private lemma length_listEdges : ∀ (L : List V), (listEdges L).length = L.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: t => by
    simp only [listEdges, List.length_cons, length_listEdges (b :: t)]
    omega

private lemma nodup_listEdges :
    ∀ {L : List V}, L.Nodup → (listEdges L).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | a :: b :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [listEdges, List.nodup_cons]
    refine ⟨?_, nodup_listEdges hnd.2⟩
    intro hmem
    have ⟨ha, _⟩ := mem_of_mem_listEdges hmem
    exact hnd.1 ha

private lemma nodup_cycleEdges {L : List V} (h3 : 3 ≤ L.length) (hnd : L.Nodup) :
    (listEdges (cycleChain L)).Nodup := by
  match L with
  | [] => simp at h3
  | [_] => simp at h3
  | [_, _] => simp at h3
  | a :: b :: c :: t =>
    dsimp only [cycleChain]
    have hnd_ab := List.nodup_cons.mp hnd
    have hnd_bc := List.nodup_cons.mp hnd_ab.2
    have hnd2 : (b :: c :: t ++ [a]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd_ab.2, List.nodup_singleton a, ?_⟩
      intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
      intro h; subst h; exact hnd_ab.1 hx
    show (s(a, b) :: listEdges (b :: c :: t ++ [a])).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, nodup_listEdges hnd2⟩
    intro hmem
    simp only [List.cons_append, listEdges, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hab, _⟩ | ⟨hac, _⟩
      · exact hnd_ab.1 (by simp [hab])
      · exact hnd_ab.1 (by simp [hac])
    · have ⟨_, hb⟩ := mem_of_mem_listEdges htail
      simp only [List.mem_cons, List.mem_append] at hb
      rcases hb with hbc | hbt | hba
      · exact hnd_bc.1 (by simp [hbc])
      · exact hnd_bc.1 (by simp [hbt])
      · simp at hba; exact hnd_ab.1 (by simp [hba])

private def walkOfCons {G : SimpleGraph V} :
    ∀ (a : V) (t : List V), AdjChain G (a :: t) →
      G.Walk a ((a :: t).getLast (List.cons_ne_nil a t))
  | _, [], _ => SimpleGraph.Walk.nil
  | _, b :: t, ⟨hab, hrest⟩ => SimpleGraph.Walk.cons hab (walkOfCons b t hrest)

private lemma walkOfCons_support {G : SimpleGraph V} :
    ∀ (a : V) (t : List V) (h : AdjChain G (a :: t)),
      (walkOfCons a t h).support = a :: t
  | _, [], _ => rfl
  | a, b :: t, ⟨hab, hrest⟩ => by
    show (SimpleGraph.Walk.cons hab (walkOfCons b t hrest)).support = a :: b :: t
    rw [SimpleGraph.Walk.support_cons, walkOfCons_support b t hrest]

private lemma walkOfCons_edges {G : SimpleGraph V} :
    ∀ (a : V) (t : List V) (h : AdjChain G (a :: t)),
      (walkOfCons a t h).edges = listEdges (a :: t)
  | _, [], _ => rfl
  | a, b :: t, ⟨hab, hrest⟩ => by
    show (SimpleGraph.Walk.cons hab (walkOfCons b t hrest)).edges = s(a, b) :: listEdges (b :: t)
    rw [SimpleGraph.Walk.edges_cons, walkOfCons_edges b t hrest]

/-- Bridge from `IsCycleList` to the target `IsCycleEdgeSet` predicate. -/
private lemma isCycleEdgeSet_of_isCycleList {G : SimpleGraph V} {L : List V}
    (hC : IsCycleList G L) :
    IsCycleEdgeSet G (listEdges (cycleChain L)).toFinset := by
  have hnd_e := nodup_cycleEdges hC.1 hC.2.1
  rcases hC with ⟨hlen, hnd, hchain⟩
  match L with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | a :: b :: c :: t =>
    dsimp only [cycleChain] at hchain hnd_e ⊢
    have hlast : (a :: b :: c :: t ++ [a]).getLast (List.cons_ne_nil _ _) = a := by simp
    let w0 := walkOfCons a (b :: c :: t ++ [a]) hchain
    let w : G.Walk a a := w0.copy rfl hlast
    have hsup : w.support = a :: b :: c :: t ++ [a] := by
      dsimp only [w, w0]; rw [SimpleGraph.Walk.support_copy, walkOfCons_support]; rfl
    have hedges : w.edges = listEdges (a :: b :: c :: t ++ [a]) := by
      dsimp only [w, w0]; rw [SimpleGraph.Walk.edges_copy, walkOfCons_edges]; rfl
    refine ⟨a, w, ?_, by rw [hedges]⟩
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨by rw [SimpleGraph.Walk.isTrail_def, hedges]; exact hnd_e, ?_, ?_⟩
    · intro hnil
      have hlen_s := congrArg List.length hsup
      rw [hnil, SimpleGraph.Walk.support_nil] at hlen_s
      simp at hlen_s
    · rw [hsup, List.cons_append]; simp only [List.tail_cons]
      have hnd_ab := List.nodup_cons.mp hnd
      rw [List.nodup_append]
      refine ⟨hnd_ab.2, List.nodup_singleton a, ?_⟩
      intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
      intro h; subst h; exact hnd_ab.1 hx

private lemma card_cycleEdges_ge_three {L : List V} (h3 : 3 ≤ L.length) (hnd : L.Nodup) :
    3 ≤ (listEdges (cycleChain L)).toFinset.card := by
  rw [List.toFinset_card_of_nodup (nodup_cycleEdges h3 hnd), length_listEdges]
  match L with
  | [] => simp at h3
  | a :: t => dsimp only [cycleChain]; rw [List.length_append, List.length_singleton]; omega

private lemma card_isCycleEdgeSet_ge_three {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsCycleEdgeSet G S) : 3 ≤ S.card := by
  rcases hS with ⟨v, c, hc, rfl⟩
  rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
  exact hc.three_le_length

/-! ### Cycle Decompositions and Basic Composition Lemmas -/

private def HasCycleDecomp [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset (Finset (Sym2 V)),
    (∀ S ∈ D, IsCycleEdgeSet G S) ∧
    (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
    (∀ e : Sym2 V, (∃ S ∈ D, e ∈ S) ↔ e ∈ efin G) ∧
    D.card ≤ k

private lemma hasCycleDecomp_mono_k [Fintype V] {G : SimpleGraph V} {k1 k2 : ℕ}
    (h : HasCycleDecomp G k1) (hle : k1 ≤ k2) : HasCycleDecomp G k2 := by
  rcases h with ⟨D, h1, h2, h3, h4⟩
  exact ⟨D, h1, h2, h3, h4.trans hle⟩

private lemma hasCycleDecomp_bot [Fintype V] : HasCycleDecomp (⊥ : SimpleGraph V) 0 := by
  refine ⟨∅, by simp, by simp, ?_, by simp⟩
  intro e; simp [efin_bot]

private lemma isCycleEdgeSet_mono {H G : SimpleGraph V} (hle : H ≤ G) {S : Finset (Sym2 V)}
    (hS : IsCycleEdgeSet H S) : IsCycleEdgeSet G S := by
  rcases hS with ⟨v, c, hc, rfl⟩
  exact ⟨v, c.mapLe hle, hc.mapLe hle, by simp⟩

private lemma hasCycleDecomp_single_cycle [Fintype V] {G : SimpleGraph V} {L : List V}
    (hC : IsCycleList G L) :
    HasCycleDecomp (listGraph G (cycleChain L)) 1 := by
  let S := (listEdges (cycleChain L)).toFinset
  refine ⟨{S}, ?_, by simp, ?_, by simp⟩
  · intro T hT
    rw [Finset.mem_singleton] at hT; subst hT
    have hCL : IsCycleList (listGraph G (cycleChain L)) L := by
      refine ⟨hC.1, hC.2.1, ?_⟩
      have hsub : ∀ M : List V, AdjChain G M → (∀ e ∈ listEdges M, e ∈ listEdges (cycleChain L)) →
          AdjChain (listGraph G (cycleChain L)) M := by
        intro M hM hmem
        induction M with
        | nil => trivial
        | cons x t ih =>
          cases t with
          | nil => trivial
          | cons y t' =>
            exact ⟨⟨hM.1, hmem s(x, y) (by simp [listEdges])⟩,
              ih hM.2 (fun e he => hmem e (by simp [listEdges, he]))⟩
      exact hsub (cycleChain L) hC.2.2 (fun _ he => he)
    exact isCycleEdgeSet_of_isCycleList hCL
  · intro e; simp [S, listGraph_efin hC.2.2]

private lemma hasCycleDecomp_union [Fintype V] {H₁ H₂ : SimpleGraph V} {k1 k2 : ℕ}
    (hdisj : H₁ ⊓ H₂ = ⊥)
    (h1 : HasCycleDecomp H₁ k1) (h2 : HasCycleDecomp H₂ k2) :
    HasCycleDecomp (H₁ ⊔ H₂) (k1 + k2) := by
  rcases h1 with ⟨D1, hC1, hP1, hS1, hk1⟩
  rcases h2 with ⟨D2, hC2, hP2, hS2, hk2⟩
  have hEdisj : Disjoint (efin H₁) (efin H₂) := disjoint_efin_of_inf_bot hdisj
  have hSdisj : ∀ S1 ∈ D1, ∀ S2 ∈ D2, Disjoint S1 S2 := by
    intro S1 h1' S2 h2'
    have hsub1 : S1 ⊆ efin H₁ := fun e he => (hS1 e).mp ⟨S1, h1', he⟩
    have hsub2 : S2 ⊆ efin H₂ := fun e he => (hS2 e).mp ⟨S2, h2', he⟩
    exact Disjoint.mono hsub1 hsub2 hEdisj
  have hDdisj : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro S h1' h2'
    have hd := hSdisj S h1' S h2'
    have hne : S.Nonempty := Finset.card_pos.mp (by have := card_isCycleEdgeSet_ge_three (hC1 S h1'); omega)
    rcases hne with ⟨e, he⟩
    exact Finset.disjoint_left.mp hd he he
  refine ⟨D1 ∪ D2, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with h1' | h2'
    · exact isCycleEdgeSet_mono le_sup_left (hC1 S h1')
    · exact isCycleEdgeSet_mono le_sup_right (hC2 S h2')
  · intro S1 h1' S2 h2' hne
    simp only [Finset.mem_coe, Finset.mem_union] at h1' h2'
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · exact hP1 h1' h2' hne
    · exact hSdisj S1 h1' S2 h2'
    · exact (hSdisj S2 h2' S1 h1').symm
    · exact hP2 h1' h2' hne
  · intro e
    simp only [efin_sup, Finset.mem_union, ← hS1, ← hS2, Finset.mem_union]
    exact ⟨fun ⟨S, hS, he⟩ => hS.elim (fun h => Or.inl ⟨S, h, he⟩) (fun h => Or.inr ⟨S, h, he⟩),
      fun h => h.elim (fun ⟨S, h1, he⟩ => ⟨S, Or.inl h1, he⟩) (fun ⟨S, h2, he⟩ => ⟨S, Or.inr h2, he⟩)⟩
  · rw [Finset.card_union_of_disjoint hDdisj]; omega

/-! ### Cycle Degree Lemma, Eulerian Decomposition, and Degree-≤2 Bound -/

private lemma deg_listGraph_cycle [Fintype V] {G : SimpleGraph V} {L : List V}
    (hC : IsCycleList G L) (v : V) :
    deg (listGraph G (cycleChain L)) v = if v ∈ L then 2 else 0 := by
  rcases hC with ⟨hlen, hnd, hchain⟩
  by_cases hv : v ∈ L
  · rw [if_pos hv]
    rcases List.append_of_mem hv with ⟨A, B, rfl⟩
    let L' := v :: (B ++ A)
    have hnd' : L'.Nodup := by
      have := hnd.perm (List.perm_append_comm (l₁ := A) (l₂ := v :: B))
      simpa [L'] using this
    have hlen' : 3 ≤ L'.length := by simp [L'] at *; omega
    have hchain_eq : ∀ e : Sym2 V, e ∈ listEdges (cycleChain (A ++ v :: B)) ↔
        e ∈ listEdges (cycleChain L') := by
      intro e
      cases A with
      | nil => simp [L', cycleChain]
      | cons a A' =>
        dsimp only [cycleChain, L']
        simp only [List.cons_append]
        have h1 : listEdges (a :: (A' ++ v :: B ++ [a])) =
            listEdges (a :: (A' ++ [v])) ++ listEdges (v :: (B ++ [a])) := by
          have := listEdges_append_cons (a :: A') v (B ++ [a])
          simpa [List.cons_append, List.append_assoc] using this
        have h2 : listEdges (v :: (B ++ a :: A' ++ [v])) =
            listEdges (v :: (B ++ [a])) ++ listEdges (a :: (A' ++ [v])) := by
          have := listEdges_append_cons (v :: B) a (A' ++ [v])
          simpa [List.cons_append, List.append_assoc] using this
        rw [h1, h2, List.mem_append, List.mem_append, or_comm]
    match hBA : B ++ A with
    | [] => simp [L', hBA] at hlen'
    | [_] => simp [L', hBA] at hlen'
    | b :: rest =>
      have hrest_ne : (b :: rest) ≠ [] := List.cons_ne_nil _ _
      set c := (b :: rest).getLast hrest_ne
      have hrest_snoc : ∃ mid, b :: rest = mid ++ [c] :=
        ⟨(b :: rest).dropLast, (List.dropLast_append_getLast hrest_ne).symm⟩
      rcases hrest_snoc with ⟨mid, hmid⟩
      have hmid_ne : mid ≠ [] := by
        intro hm; rw [hm, List.nil_append] at hmid
        have hlen2 : (b :: rest).length = 1 := by rw [hmid]; rfl
        have hlenL' : L'.length = 2 := by dsimp only [L']; rw [List.length_cons, hBA, hlen2]
        omega
      have hbc : b ≠ c := by
        intro hEq
        have hnd2 : (b :: rest).Nodup := by rw [← hBA]; exact (List.nodup_cons.mp hnd').2
        rw [hmid] at hnd2
        match mid with
        | [] => exact hmid_ne rfl
        | m0 :: mid' =>
          simp only [List.cons_append] at hmid hnd2
          have hb0 : b = m0 := (List.cons.inj hmid).1
          rw [List.nodup_cons] at hnd2
          apply hnd2.1; rw [← hb0, hEq]; simp
      have hnb : nbhd (listGraph G (cycleChain (A ++ v :: B))) v = {b, c} := by
        ext u
        rw [mem_nbhd, Finset.mem_insert, Finset.mem_singleton]
        change (G.Adj v u ∧ s(v, u) ∈ listEdges (cycleChain (A ++ v :: B))) ↔ u = b ∨ u = c
        rw [hchain_eq]
        constructor
        · rintro ⟨_, hmem⟩
          dsimp only [L', cycleChain] at hmem
          rw [hBA] at hmem
          simp only [List.cons_append, listEdges, List.mem_cons] at hmem
          rcases hmem with heq | htail
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · left; rfl
            · exfalso; rw [List.nodup_cons] at hnd'; exact hnd'.1 (by rw [hBA]; simp)
          · have htail' : s(v, u) ∈ listEdges ((b :: rest) ++ [v]) := htail
            rw [hmid, List.append_assoc] at htail'
            have hmem' : s(v, u) ∈ listEdges (mid ++ c :: [v]) := htail'
            rw [listEdges_append_cons, List.mem_append] at hmem'
            rcases hmem' with h1 | h2
            · exfalso
              have hv_in : v ∈ mid ++ [c] := (mem_of_mem_listEdges h1).1
              rw [← hmid, ← hBA] at hv_in
              exact (List.nodup_cons.mp hnd').1 hv_in
            · simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at h2
              rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨hvc, _⟩ | ⟨_, huc⟩
              · exfalso; rw [List.nodup_cons] at hnd'
                exact hnd'.1 (by rw [hBA, hmid, hvc]; simp)
              · right; exact huc
        · rintro (hu | hu)
          · rw [hu]
            have hmem : s(v, b) ∈ listEdges (cycleChain L') := by
              dsimp only [L', cycleChain]; rw [hBA]; simp [listEdges]
            exact ⟨adj_of_mem_listEdges hchain ((hchain_eq s(v, b)).mpr hmem), hmem⟩
          · rw [hu]
            have hmem : s(v, c) ∈ listEdges (cycleChain L') := by
              dsimp only [L', cycleChain]; rw [hBA]
              simp only [List.cons_append, listEdges, List.mem_cons]
              right
              have h1 : s(v, c) ∈ listEdges (mid ++ c :: [v]) := by
                rw [listEdges_append_cons, List.mem_append]; right
                simp [listEdges, Sym2.eq_swap]
              have h2 : (b :: rest) ++ [v] = mid ++ c :: [v] := by rw [hmid, List.append_assoc]; rfl
              show s(v, c) ∈ listEdges ((b :: rest) ++ [v])
              rw [h2]; exact h1
            exact ⟨adj_of_mem_listEdges hchain ((hchain_eq s(v, c)).mpr hmem), hmem⟩
      unfold deg; rw [hnb, Finset.card_pair hbc]
  · rw [if_neg hv, deg_eq_zero_iff]
    intro u hu
    have ⟨hv_in, _⟩ := mem_of_mem_listEdges hu.2
    cases L with
    | nil => simp [cycleChain] at hv_in
    | cons a t =>
      dsimp only [cycleChain] at hv_in
      simp only [List.mem_append, List.mem_singleton] at hv_in
      rcases hv_in with h | rfl
      · exact hv h
      · exact hv (by simp)

/-- Extract a cycle from any nonempty graph whose non-isolated vertices all have degree ≥ 2. -/
private lemma exists_cycle_of_min_deg_two [Fintype V] {G : SimpleGraph V}
    (hne : (efin G).Nonempty) (hmin : ∀ v, 0 < deg G v → 2 ≤ deg G v) :
    ∃ L : List V, IsCycleList G L := by
  have hexP : ∃ L : List V, IsPathList G L ∧ 2 ≤ L.length := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := mem_efin.mp he
      exact ⟨[u, v], ⟨by simp, by simp [adj_ne huv], ⟨huv, trivial⟩⟩, by simp⟩
  have hbound : ∀ L : List V, IsPathList G L → L.length ≤ Fintype.card V :=
    fun L hL => List.Nodup.length_le_card hL.2.1
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ L : List V, IsPathList G L ∧ L.length = k)
  have hSne : S.Nonempty := by
    rcases hexP with ⟨L, hL, _⟩
    exact ⟨L.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound L hL; omega), L, hL, rfl⟩⟩
  let m := S.max' hSne
  have hm_mem := S.max'_mem hSne
  rcases (Finset.mem_filter.mp hm_mem).2 with ⟨L, hL, hLlen⟩
  have hm_ge2 : 2 ≤ m := by
    rcases hexP with ⟨L0, hL0, h2⟩
    have h0 : L0.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hbound L0 hL0; omega), L0, hL0, rfl⟩
    exact h2.trans (S.le_max' _ h0)
  match L with
  | [] => simp at hLlen; omega
  | [_] => simp at hLlen; omega
  | a :: b :: t =>
    have ha_deg : 2 ≤ deg G a := hmin a (by
      unfold deg; exact Finset.card_pos.mpr ⟨b, mem_nbhd.mpr hL.2.2.1⟩)
    have hex_nb : ∃ w, G.Adj a w ∧ w ≠ b := by
      have hcard : 1 < (nbhd G a).card := by unfold deg at ha_deg; omega
      rcases Finset.exists_mem_ne hcard b with ⟨w, hw, hwb⟩
      exact ⟨w, mem_nbhd.mp hw, hwb⟩
    rcases hex_nb with ⟨w, haw, hwb⟩
    have hw_in : w ∈ a :: b :: t := by
      by_contra hnot
      have hlonger : IsPathList G (w :: a :: b :: t) :=
        ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hnot, hL.2.1⟩, ⟨adj_symm haw, hL.2.2⟩⟩
      have hlen_in : (w :: a :: b :: t).length ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hbound _ hlonger; omega), _, hlonger, rfl⟩
      have hle : (w :: a :: b :: t).length ≤ m := S.le_max' _ hlen_in
      rw [List.length_cons, hLlen] at hle; omega
    have hwa : w ≠ a := (adj_ne haw).symm
    have hw_t : w ∈ t := by
      simp only [List.mem_cons] at hw_in
      rcases hw_in with rfl | rfl | ht
      · exact absurd rfl hwa
      · exact absurd rfl hwb
      · exact ht
    rcases List.append_of_mem hw_t with ⟨P, Q, rfl⟩
    let C := a :: b :: P ++ [w]
    refine ⟨C, by simp [C], ?_, ?_⟩
    · have hnd_full := hL.2.1
      have : a :: b :: (P ++ w :: Q) = C ++ Q := by simp [C, List.cons_append, List.append_assoc]
      rw [this] at hnd_full
      exact (List.nodup_append.mp hnd_full).1
    · dsimp only [cycleChain, C]
      have hpref : AdjChain G (a :: b :: P ++ [w]) := by
        have h1 : a :: b :: (P ++ w :: Q) = (a :: b :: P ++ [w]) ++ Q := by
          simp [List.cons_append, List.append_assoc]
        have hch := hL.2.2; rw [h1] at hch
        exact adjChain_of_append_left hch
      have hwrap : AdjChain G ((a :: b :: P) ++ w :: [a]) :=
        adjChain_append_cons hpref ⟨adj_symm haw, trivial⟩
      simpa [List.cons_append, List.append_assoc] using hwrap

/-- Every finite simple graph with all degrees even admits a cycle decomposition. -/
private lemma hasCycleDecomp_eulerian [Fintype V] (G : SimpleGraph V)
    (heven : ∀ v, Even (deg G v)) :
    ∃ k, HasCycleDecomp G k := by
  suffices ∀ m (H : SimpleGraph V), (efin H).card ≤ m → (∀ v, Even (deg H v)) →
      ∃ k, HasCycleDecomp H k from this (efin G).card G le_rfl heven
  intro m
  induction m with
  | zero =>
    intro H hcard _
    have hbot : H = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      have : 0 < (efin H).card := Finset.card_pos.mpr ⟨s(u, v), mem_efin.mpr huv⟩
      omega
    subst hbot; exact ⟨0, hasCycleDecomp_bot⟩
  | succ m ih =>
    intro H hcard hev
    by_cases hne : (efin H).Nonempty
    · have hmin2 : ∀ v, 0 < deg H v → 2 ≤ deg H v := by
        intro v hv; rcases hev v with ⟨r, hr⟩; omega
      rcases exists_cycle_of_min_deg_two hne hmin2 with ⟨L, hCL⟩
      let K := listGraph H (cycleChain L)
      have hKle : K ≤ H := listGraph_le _
      have hK_card : 3 ≤ (efin K).card := by
        rw [listGraph_efin hCL.2.2]
        exact card_cycleEdges_ge_three hCL.1 hCL.2.1
      have hrem_card : (efin (H \ K)).card ≤ m := by
        have := efin_card_sdiff hKle; omega
      have hrem_ev : ∀ v, Even (deg (H \ K) v) := by
        intro v
        have hsum := deg_sdiff hKle v
        have hKdeg : deg K v = if v ∈ L then 2 else 0 := deg_listGraph_cycle hCL v
        rcases hev v with ⟨r, hr⟩
        by_cases hv : v ∈ L
        · rw [if_pos hv] at hKdeg; exact ⟨r - 1, by omega⟩
        · rw [if_neg hv] at hKdeg; exact ⟨r, by omega⟩
      rcases ih (H \ K) hrem_card hrem_ev with ⟨k, hk⟩
      have hdisj : (H \ K) ⊓ K = ⊥ := disjoint_sdiff_self_left.eq_bot
      have hdecomp := hasCycleDecomp_union hdisj hk (hasCycleDecomp_single_cycle hCL)
      rw [sdiff_sup_cancel hKle] at hdecomp
      exact ⟨k + 1, hdecomp⟩
    · have h0 : (efin H).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      exact ih H (by omega) hev

/-- Any graph on ≤ 8 vertices with all degrees in `{0, 2}` decomposes into ≤ 2 cycles. -/
private lemma hasCycleDecomp_deg_le_two_le8 [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 8) (hdeg : ∀ v, deg G v = 0 ∨ deg G v = 2) :
    HasCycleDecomp G 2 := by
  have hev : ∀ v, Even (deg G v) := by
    intro v; rcases hdeg v with h | h <;> rw [h]
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rcases hasCycleDecomp_eulerian G hev with ⟨_, D, hC, hP, hSup, _⟩
  refine ⟨D, hC, hP, hSup, ?_⟩
  have hE_le : (efin G).card ≤ 8 := by
    have hsum := sum_deg_eq_two_mul_efin G
    have hle : ∑ v : V, deg G v ≤ ∑ _v : V, 2 :=
      Finset.sum_le_sum fun v _ => by rcases hdeg v with h | h <;> omega
    simp at hle; omega
  have hbiU : D.biUnion id = efin G := by ext e; simp [hSup]
  have hE_ge : 3 * D.card ≤ (efin G).card := by
    rw [← hbiU, Finset.card_biUnion (fun S1 h1 S2 h2 hne => hP h1 h2 hne)]
    calc 3 * D.card = ∑ _S ∈ D, 3 := by simp [mul_comm]
      _ ≤ ∑ S ∈ D, S.card := Finset.sum_le_sum fun S hS => card_isCycleEdgeSet_ge_three (hC S hS)
  omega

/-- Transport a cycle decomposition along an injective embedding `f : W ↪ V`. -/
private lemma isCycleEdgeSet_map [Fintype V] {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : W ↪ V) (hmap : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    {S : Finset (Sym2 W)} (hS : IsCycleEdgeSet H S) :
    IsCycleEdgeSet G (S.image (Sym2.map f)) := by
  rcases hS with ⟨v, c, hc, rfl⟩
  let hom : H →g G := ⟨f, fun {a b} h => hmap a b h⟩
  refine ⟨f v, c.map hom, ?_, ?_⟩
  · exact hc.map f.injective
  · rw [SimpleGraph.Walk.edges_map]
    ext e; simp [hom]

end Basic

/-! ## Section 2: Lemma 4.3 (Two Edge-Disjoint Paths) and 2-Connected Cycle Through Two Vertices -/

section PathsAndCycles

variable {V : Type*}

private lemma list_exists_first {α : Type*} (Q : α → Prop) :
    ∀ (L : List α), (∃ z ∈ L, Q z) → ∃ A z B, L = A ++ z :: B ∧ Q z ∧ ∀ w ∈ A, ¬ Q w
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: t, h => by
    by_cases ha : Q a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have ht : ∃ z ∈ t, Q z := by
        rcases h with ⟨z, hz, hqz⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact absurd hqz ha
        · exact ⟨z, hz', hqz⟩
      rcases list_exists_first Q t ht with ⟨A, z, B, rfl, hqz, hnone⟩
      refine ⟨a :: A, z, B, rfl, hqz, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ha
      · exact hnone w hw'

private lemma list_exists_last {α : Type*} (Q : α → Prop) (L : List α)
    (h : ∃ z ∈ L, Q z) : ∃ A z B, L = A ++ z :: B ∧ Q z ∧ ∀ w ∈ B, ¬ Q w := by
  have hrev : ∃ z ∈ L.reverse, Q z := by
    rcases h with ⟨z, hz, hqz⟩
    exact ⟨z, List.mem_reverse.mpr hz, hqz⟩
  rcases list_exists_first Q L.reverse hrev with ⟨A', z, B', heq, hqz, hnone⟩
  refine ⟨B'.reverse, z, A'.reverse, ?_, hqz, ?_⟩
  · have := congrArg List.reverse heq
    simpa [List.reverse_append] using this
  · intro w hw; exact hnone w (List.mem_reverse.mp hw)

/-- Internal vertices of a path list `x :: M ++ [y]` are `M.toFinset`. -/
private noncomputable def intVerts (L : List V) : Finset V :=
  (L.tail.dropLast).toFinset

/-- Path from `x` to `y` represented cleanly as `x :: M ++ [y]`. -/
private def IsPathBetween (G : SimpleGraph V) (x y : V) (M : List V) : Prop :=
  x ≠ y ∧ (x :: M ++ [y]).Nodup ∧ AdjChain G (x :: M ++ [y])

private lemma isPathBetween_reverse {G : SimpleGraph V} {x y : V} {M : List V}
    (h : IsPathBetween G x y M) : IsPathBetween G y x M.reverse := by
  have hrev_eq : (x :: M ++ [y]).reverse = y :: M.reverse ++ [x] := by
    simp [List.reverse_append]
  refine ⟨h.1.symm, ?_, ?_⟩
  · rw [← hrev_eq]; exact List.nodup_reverse.mpr h.2.1
  · rw [← hrev_eq]; exact adjChain_reverse h.2.2

private lemma listEdges_pathBetween_reverse (x y : V) (M : List V) (e : Sym2 V) :
    e ∈ listEdges (y :: M.reverse ++ [x]) ↔ e ∈ listEdges (x :: M ++ [y]) := by
  have hrev_eq : (x :: M ++ [y]).reverse = y :: M.reverse ++ [x] := by
    simp [List.reverse_append]
  rw [← hrev_eq, mem_listEdges_reverse]

private lemma isPathBetween_split {G : SimpleGraph V} {x y z : V} {A B : List V}
    (h : IsPathBetween G x y (A ++ z :: B)) :
    IsPathBetween G x z A ∧ IsPathBetween G z y B ∧
      listEdges (x :: (A ++ z :: B) ++ [y]) =
        listEdges (x :: A ++ [z]) ++ listEdges (z :: B ++ [y]) := by
  have heq : x :: (A ++ z :: B) ++ [y] = (x :: A) ++ z :: (B ++ [y]) := by
    simp [List.cons_append, List.append_assoc]
  have hnd := h.2.1
  have hch := h.2.2
  rw [heq] at hnd hch
  have hnd_app := List.nodup_append.mp hnd
  have hnd_right := hnd_app.2.1
  have hxz : x ≠ z := fun hx => hnd_app.2.2 x (by simp) z (by simp) hx
  have hzy : z ≠ y := by
    intro hEq; rw [List.nodup_cons] at hnd_right; exact hnd_right.1 (by simp [hEq])
  have hnd_left : (x :: A ++ [z]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_app.1, List.nodup_singleton z, ?_⟩
    intro u hu v hv; simp only [List.mem_singleton] at hv; rw [hv]
    exact hnd_app.2.2 u hu z (by simp)
  have hch_left : AdjChain G (x :: A ++ [z]) := by
    have h1 : (x :: A) ++ z :: (B ++ [y]) = (x :: A ++ [z]) ++ (B ++ [y]) := by
      simp [List.cons_append, List.append_assoc]
    rw [h1] at hch
    exact adjChain_of_append_left hch
  have hch_right : AdjChain G (z :: B ++ [y]) := adjChain_of_append_right hch
  refine ⟨⟨hxz, hnd_left, hch_left⟩, ⟨hzy, hnd_right, hch_right⟩, ?_⟩
  rw [heq, listEdges_append_cons]; simp only [List.cons_append]

/-- Glue two internally disjoint `IsPathBetween` paths into a single `IsCycleList`. -/
private lemma two_paths_disjoint_cycle [Fintype V] {G : SimpleGraph V} {x y : V} {M₁ M₂ : List V}
    (h1 : IsPathBetween G x y M₁) (h2 : IsPathBetween G x y M₂)
    (hedisj : Disjoint (listEdges (x :: M₁ ++ [y])).toFinset (listEdges (x :: M₂ ++ [y])).toFinset)
    (hvdisj : Disjoint M₁.toFinset M₂.toFinset) :
    HasCycleDecomp (listGraph G (x :: M₁ ++ [y]) ⊔ listGraph G (x :: M₂ ++ [y])) 1 := by
  let C := x :: M₁ ++ y :: M₂.reverse
  have hlen : 3 ≤ C.length := by
    by_cases hM1 : M₁ = []
    · by_cases hM2 : M₂ = []
      · exfalso
        have he1 : s(x, y) ∈ (listEdges (x :: M₁ ++ [y])).toFinset := by simp [hM1, listEdges]
        have he2 : s(x, y) ∈ (listEdges (x :: M₂ ++ [y])).toFinset := by simp [hM2, listEdges]
        exact Finset.disjoint_left.mp hedisj he1 he2
      · have : 1 ≤ M₂.length := List.length_pos_iff.mpr hM2
        simp [C]; omega
    · have : 1 ≤ M₁.length := List.length_pos_iff.mpr hM1
      simp [C]; omega
  have hnd1 := List.nodup_append.mp h1.2.1
  have hnd2 := List.nodup_append.mp h2.2.1
  have hndC : C.Nodup := by
    dsimp only [C]
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hx
      simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hx
      rcases hx with hm1 | rfl | hm2
      · exact (List.nodup_cons.mp hnd1.1).1 hm1
      · exact h1.1 rfl
      · exact (List.nodup_cons.mp hnd2.1).1 hm2
    · rw [List.nodup_append]
      refine ⟨(List.nodup_cons.mp hnd1.1).2, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_reverse.mpr (List.nodup_cons.mp hnd2.1).2⟩
        intro hy
        rw [List.mem_reverse] at hy
        exact hnd2.2.2 y (List.mem_cons_of_mem x hy) y (by simp) rfl
      · intro a ha b hb
        simp only [List.mem_cons, List.mem_reverse] at hb
        rcases hb with hby | hb2
        · rw [hby]; exact hnd1.2.2 a (List.mem_cons_of_mem x ha) y (by simp)
        · intro heq; subst heq
          exact Finset.disjoint_left.mp hvdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb2)
  have h2rev := isPathBetween_reverse h2
  have hchainC : AdjChain G (cycleChain C) := by
    have hcyc_eq : cycleChain C = (x :: M₁) ++ y :: (M₂.reverse ++ [x]) := by
      simp [C, cycleChain, List.cons_append, List.append_assoc]
    rw [hcyc_eq]
    exact adjChain_append_cons h1.2.2 h2rev.2.2
  have hCL : IsCycleList G C := ⟨hlen, hndC, hchainC⟩
  have hGeq : listGraph G (x :: M₁ ++ [y]) ⊔ listGraph G (x :: M₂ ++ [y]) =
      listGraph G (cycleChain C) := by
    ext u v
    simp only [SimpleGraph.sup_adj]
    change (G.Adj u v ∧ s(u, v) ∈ listEdges (x :: M₁ ++ [y])) ∨
      (G.Adj u v ∧ s(u, v) ∈ listEdges (x :: M₂ ++ [y])) ↔
      (G.Adj u v ∧ s(u, v) ∈ listEdges (cycleChain C))
    have hce : listEdges (cycleChain C) =
        listEdges (x :: M₁ ++ [y]) ++ listEdges (y :: M₂.reverse ++ [x]) := by
      have hcyc_eq : cycleChain C = (x :: M₁) ++ y :: (M₂.reverse ++ [x]) := by
        simp [C, cycleChain, List.cons_append, List.append_assoc]
      rw [hcyc_eq, listEdges_append_cons]; simp only [List.cons_append]
    rw [hce, List.mem_append, listEdges_pathBetween_reverse]
    tauto
  rw [hGeq]
  exact hasCycleDecomp_single_cycle hCL

/-- **Lemma 4.3 (`two_paths_cycle_decomp`):** Two edge-disjoint simple paths between `x` and `y`
sharing `k` internal vertices decompose into at most `k + 1` edge-disjoint cycles! -/
private lemma two_paths_cycle_decomp [Fintype V] {G : SimpleGraph V} :
    ∀ (k : ℕ) {x y : V} {M₁ M₂ : List V},
      IsPathBetween G x y M₁ → IsPathBetween G x y M₂ →
      Disjoint (listEdges (x :: M₁ ++ [y])).toFinset (listEdges (x :: M₂ ++ [y])).toFinset →
      (M₁.toFinset ∩ M₂.toFinset).card ≤ k →
      HasCycleDecomp (listGraph G (x :: M₁ ++ [y]) ⊔ listGraph G (x :: M₂ ++ [y])) (k + 1)
  | 0, x, y, M₁, M₂, h1, h2, hedisj, hcard => by
    have hvdisj : Disjoint M₁.toFinset M₂.toFinset := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact two_paths_disjoint_cycle h1 h2 hedisj hvdisj
  | k + 1, x, y, M₁, M₂, h1, h2, hedisj, hcard => by
    by_cases hinter : (M₁.toFinset ∩ M₂.toFinset).Nonempty
    · have hex : ∃ z ∈ M₁, z ∈ M₂ := by
        rcases hinter with ⟨z, hz⟩
        rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hz
        exact ⟨z, hz.1, hz.2⟩
      rcases list_exists_last (fun z => z ∈ M₂) M₁ hex with ⟨A₁, z, B₁, rfl, hz2, hB1_none⟩
      rcases List.append_of_mem hz2 with ⟨A₂, B₂, rfl⟩
      rcases isPathBetween_split h1 with ⟨h1A, h1B, he1⟩
      rcases isPathBetween_split h2 with ⟨h2A, h2B, he2⟩
      have hedisjA : Disjoint (listEdges (x :: A₁ ++ [z])).toFinset
          (listEdges (x :: A₂ ++ [z])).toFinset := by
        rw [Finset.disjoint_left]; intro e hA1 hA2
        exact Finset.disjoint_left.mp hedisj
          (List.mem_toFinset.mpr (by rw [he1]; exact List.mem_append_left _ (List.mem_toFinset.mp hA1)))
          (List.mem_toFinset.mpr (by rw [he2]; exact List.mem_append_left _ (List.mem_toFinset.mp hA2)))
      have hedisjB : Disjoint (listEdges (z :: B₁ ++ [y])).toFinset
          (listEdges (z :: B₂ ++ [y])).toFinset := by
        rw [Finset.disjoint_left]; intro e hB1 hB2
        exact Finset.disjoint_left.mp hedisj
          (List.mem_toFinset.mpr (by rw [he1]; exact List.mem_append_right _ (List.mem_toFinset.mp hB1)))
          (List.mem_toFinset.mpr (by rw [he2]; exact List.mem_append_right _ (List.mem_toFinset.mp hB2)))
      have hvdisjB : Disjoint B₁.toFinset B₂.toFinset := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        exact hB1_none w (List.mem_toFinset.mp hw1) (by simp [List.mem_toFinset.mp hw2])
      have hcardA : (A₁.toFinset ∩ A₂.toFinset).card ≤ k := by
        have hsub : A₁.toFinset ∩ A₂.toFinset ⊆ ((A₁ ++ z :: B₁).toFinset ∩ (A₂ ++ z :: B₂).toFinset).erase z := by
          intro w hw
          rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hw
          rw [Finset.mem_erase, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]
          refine ⟨?_, by simp [hw.1], by simp [hw.2]⟩
          intro hwz; subst hwz
          have hnd1 := h1A.2.1
          rw [List.nodup_append] at hnd1
          exact hnd1.2.2 w (List.mem_cons_of_mem x hw.1) w (by simp) rfl
        have hz_in : z ∈ (A₁ ++ z :: B₁).toFinset ∩ (A₂ ++ z :: B₂).toFinset := by
          rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]; simp
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hz_in] at this
        omega
      have hdecA := two_paths_cycle_decomp k h1A h2A hedisjA hcardA
      have hdecB := two_paths_disjoint_cycle h1B h2B hedisjB hvdisjB
      -- Edge-disjointness of the two halves (P1_A ⊔ P2_A) and (P1_B ⊔ P2_B)
      have hnodup1 := nodup_listEdges h1.2.1
      have hnodup2 := nodup_listEdges h2.2.1
      rw [he1, List.nodup_append] at hnodup1
      rw [he2, List.nodup_append] at hnodup2
      have hdisj_AB : (listGraph G (x :: A₁ ++ [z]) ⊔ listGraph G (x :: A₂ ++ [z])) ⊓
          (listGraph G (z :: B₁ ++ [y]) ⊔ listGraph G (z :: B₂ ++ [y])) = ⊥ := by
        ext u v
        simp only [SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.bot_adj, iff_false, not_and]
        rintro (⟨_, h1a⟩ | ⟨_, h2a⟩) (⟨_, h1b⟩ | ⟨_, h2b⟩)
        · exact hnodup1.2.2 _ h1a _ h1b rfl
        · exact Finset.disjoint_left.mp hedisj
            (List.mem_toFinset.mpr (by rw [he1]; exact List.mem_append_left _ h1a))
            (List.mem_toFinset.mpr (by rw [he2]; exact List.mem_append_right _ h2b))
        · exact Finset.disjoint_left.mp hedisj
            (List.mem_toFinset.mpr (by rw [he1]; exact List.mem_append_right _ h1b))
            (List.mem_toFinset.mpr (by rw [he2]; exact List.mem_append_left _ h2a))
        · exact hnodup2.2.2 _ h2a _ h2b rfl
      have hunion := hasCycleDecomp_union hdisj_AB hdecA hdecB
      have hGeq : (listGraph G (x :: A₁ ++ [z]) ⊔ listGraph G (x :: A₂ ++ [z])) ⊔
          (listGraph G (z :: B₁ ++ [y]) ⊔ listGraph G (z :: B₂ ++ [y])) =
          listGraph G (x :: (A₁ ++ z :: B₁) ++ [y]) ⊔ listGraph G (x :: (A₂ ++ z :: B₂) ++ [y]) := by
        ext u v
        simp only [SimpleGraph.sup_adj]
        change ((G.Adj u v ∧ s(u, v) ∈ listEdges (x :: A₁ ++ [z])) ∨
          (G.Adj u v ∧ s(u, v) ∈ listEdges (x :: A₂ ++ [z]))) ∨
          ((G.Adj u v ∧ s(u, v) ∈ listEdges (z :: B₁ ++ [y])) ∨
          (G.Adj u v ∧ s(u, v) ∈ listEdges (z :: B₂ ++ [y]))) ↔
          (G.Adj u v ∧ s(u, v) ∈ listEdges (x :: (A₁ ++ z :: B₁) ++ [y])) ∨
          (G.Adj u v ∧ s(u, v) ∈ listEdges (x :: (A₂ ++ z :: B₂) ++ [y]))
        rw [he1, he2, List.mem_append, List.mem_append]
        tauto
      rw [hGeq] at hunion
      exact hunion
    · have hvdisj : Disjoint M₁.toFinset M₂.toFinset := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hinter
      exact hasCycleDecomp_mono_k (two_paths_disjoint_cycle h1 h2 hedisj hvdisj) (by omega)

/-! ### 2-Connectedness and Cycle Through Any Two Vertices -/

private def Is2Conn [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧
    ∀ w a b : V, a ≠ w → b ≠ w → ∃ L : List V, IsPathList G L ∧
      L.head? = some a ∧ L.getLast? = some b ∧ w ∉ L

private lemma path_of_walk {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    ∃ L : List V, IsPathList G L ∧ L.head? = some u ∧ L.getLast? = some v ∧
      ∀ x ∈ L, x ∈ w.support := by
  let p := w.toPath
  have hp : p.1.IsPath := p.2
  have hsup_ne : p.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil p.1
  have hchain : ∀ {a b : V} (q : G.Walk a b), AdjChain G q.support := by
    intro a b q
    induction q with
    | nil => trivial
    | @cons x y z hxy q' ih =>
      rw [SimpleGraph.Walk.support_cons]
      cases hq : q'.support with
      | nil => exact absurd hq (SimpleGraph.Walk.support_ne_nil q')
      | cons y' rest =>
        have hy : y' = y := by
          have h1 := congrArg List.head? hq
          rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil q'),
              SimpleGraph.Walk.head_support] at h1
          simpa using h1.symm
        subst hy
        rw [hq] at ih
        exact ⟨hxy, ih⟩
  refine ⟨p.1.support, ⟨hsup_ne, hp.support_nodup, hchain p.1⟩, ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head hsup_ne, SimpleGraph.Walk.head_support]
  · rw [List.getLast?_eq_some_getLast hsup_ne, SimpleGraph.Walk.getLast_support]
  · intro x hx; exact SimpleGraph.Walk.support_toPath_subset_support w hx

private lemma reachable_of_adjChain {G : SimpleGraph V} :
    ∀ {a : V} {t : List V}, AdjChain G (a :: t) →
      G.Reachable a ((a :: t).getLast (List.cons_ne_nil a t))
  | a, [], _ => SimpleGraph.Reachable.refl a
  | _, _ :: _, ⟨hab, hrest⟩ =>
    SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hab) (reachable_of_adjChain hrest)

/-- Rotate a cycle list so that any vertex `w ∈ C` is at the head. -/
private lemma cycle_rotate_to_head {G : SimpleGraph V} {C : List V} {w : V}
    (hC : IsCycleList G C) (hw : w ∈ C) :
    ∃ R : List V, IsCycleList G (w :: R) ∧ (∀ x, x ∈ w :: R ↔ x ∈ C) ∧
      (∀ e : Sym2 V, e ∈ listEdges (cycleChain (w :: R)) ↔ e ∈ listEdges (cycleChain C)) := by
  rcases List.append_of_mem hw with ⟨A, B, rfl⟩
  let C' := w :: (B ++ A)
  have hperm : C'.Perm (A ++ w :: B) := by
    have := List.perm_append_comm (l₁ := A) (l₂ := w :: B)
    simpa [C'] using this.symm
  have hlen : 3 ≤ C'.length := by rw [hperm.length_eq]; exact hC.1
  have hnd : C'.Nodup := hperm.nodup_iff.mpr hC.2.1
  have hch : AdjChain G (cycleChain C') := by
    have hch0 := hC.2.2
    cases A with
    | nil => simpa [C'] using hch0
    | cons a A' =>
      rw [List.cons_append] at hch0
      dsimp only [cycleChain, C'] at hch0 ⊢
      have h1 : (a :: (A' ++ w :: B)) ++ [a] = (a :: A' ++ [w]) ++ (B ++ [a]) := by
        simp [List.cons_append, List.append_assoc]
      have h2 : (a :: (A' ++ w :: B)) ++ [a] = (a :: A') ++ (w :: B ++ [a]) := by
        simp [List.cons_append, List.append_assoc]
      have hleft : AdjChain G (a :: A' ++ [w]) := by
        rw [h1] at hch0; exact adjChain_of_append_left hch0
      have hright : AdjChain G (w :: B ++ [a]) := by
        rw [h2] at hch0; exact adjChain_of_append_right hch0
      have hglued := adjChain_append_cons (A := w :: B) (B := A' ++ [w]) (x := a)
        (by simpa [List.cons_append, List.append_assoc] using hright)
        (by simpa [List.cons_append, List.append_assoc] using hleft)
      simpa [List.cons_append, List.append_assoc] using hglued
  have hedges : ∀ e : Sym2 V, e ∈ listEdges (cycleChain C') ↔ e ∈ listEdges (cycleChain (A ++ w :: B)) := by
    intro e
    cases A with
    | nil => simp [C', cycleChain]
    | cons a A' =>
      rw [List.cons_append]
      dsimp only [cycleChain, C']
      have h1 : listEdges ((a :: (A' ++ w :: B)) ++ [a]) =
          listEdges (a :: A' ++ [w]) ++ listEdges (w :: (B ++ [a])) := by
        have h := listEdges_append_cons (a :: A') w (B ++ [a])
        simpa [List.cons_append, List.append_assoc] using h
      have h2 : listEdges ((w :: (B ++ a :: A')) ++ [w]) =
          listEdges (w :: B ++ [a]) ++ listEdges (a :: (A' ++ [w])) := by
        have h := listEdges_append_cons (w :: B) a (A' ++ [w])
        simpa [List.cons_append, List.append_assoc] using h
      have h1' : listEdges (w :: (B ++ [a])) = listEdges (w :: B ++ [a]) := by simp [List.cons_append]
      have h2' : listEdges (a :: (A' ++ [w])) = listEdges (a :: A' ++ [w]) := by simp [List.cons_append]
      rw [h1, h2, h1', h2', List.mem_append, List.mem_append, or_comm]
  exact ⟨B ++ A, ⟨hlen, hnd, hch⟩, fun x => hperm.mem_iff, hedges⟩

/-- In a 2-connected graph, any two distinct vertices lie on a common simple cycle. -/
private lemma exists_cycle_through_two [Fintype V] {G : SimpleGraph V} (h2 : Is2Conn G) :
    ∀ u v : V, u ≠ v → ∃ C : List V, IsCycleList G C ∧ u ∈ C ∧ v ∈ C := by
  suffices ∀ d (u v : V), u ≠ v →
      (∃ P : List V, IsPathList G P ∧ P.head? = some u ∧ P.getLast? = some v ∧ P.length ≤ d) →
      ∃ C : List V, IsCycleList G C ∧ u ∈ C ∧ v ∈ C by
    intro u v huv
    rcases h2.2.1 u v with ⟨w⟩
    rcases path_of_walk w with ⟨P, hP, hhd, hlt, _⟩
    exact this P.length u v huv ⟨P, hP, hhd, hlt, le_rfl⟩
  intro d
  induction d with
  | zero =>
    intro u v _ ⟨P, hP, _, _, hlen⟩
    exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hP.1
  | succ d ih =>
    intro u v huv ⟨P, hP, hhd, hlt, hlen⟩
    by_cases hadj : G.Adj u v
    · -- Base: u ~ v. Show G \ edgeGraph u v still connects u and v!
      let H := G \ edgeGraph u v
      have hHle : H ≤ G := sdiff_le
      have hreach : H.Reachable u v := by
        by_contra hnr
        have hexz : ∃ z : V, z ≠ u ∧ z ≠ v := by
          have hcard : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
          have hne : (Finset.univ \ ({u, v} : Finset V)).Nonempty := by
            apply Finset.card_pos.mp
            have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) {u, v}
            have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.univ) (s₂ := {u, v}))
            have huniv : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
            have := h2.1
            omega
          rcases hne with ⟨z, hz⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hz
          exact ⟨z, hz.1, hz.2⟩
        rcases hexz with ⟨z, hzu, hzv⟩
        have hlift : ∀ L : List V, AdjChain G L → (u ∉ L ∨ v ∉ L) → AdjChain H L := by
          intro L hch hnot
          induction L with
          | nil => trivial
          | cons a t ihL =>
            cases t with
            | nil => trivial
            | cons b t' =>
              refine ⟨⟨hch.1, ?_⟩, ihL hch.2 (hnot.imp (fun h h' => h (by simp [h'])) (fun h h' => h (by simp [h'])))⟩
              intro hedge
              have heq := hedge.2
              rw [Sym2.eq_iff] at heq
              rcases hnot with hu | hv
              · rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact hu (by simp)
              · rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> exact hv (by simp)
        by_cases hrz : H.Reachable u z
        · rcases h2.2.2 u z v hzu huv.symm with ⟨Q, hQ, hQhd, hQlt, huQ⟩
          have hQH := hlift Q hQ.2.2 (Or.inl huQ)
          cases Q with
          | nil => exact absurd rfl hQ.1
          | cons q0 qt =>
            simp only [List.head?_cons, Option.some.injEq] at hQhd; subst hQhd
            have hql : (q0 :: qt).getLast (List.cons_ne_nil _ _) = v := by
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hQlt
              exact Option.some.inj hQlt
            have hzv_r : H.Reachable q0 v := hql ▸ reachable_of_adjChain hQH
            exact hnr (hrz.trans hzv_r)
        · rcases h2.2.2 v u z huv hzv with ⟨Q, hQ, hQhd, hQlt, hvQ⟩
          have hQH := hlift Q hQ.2.2 (Or.inr hvQ)
          cases Q with
          | nil => exact absurd rfl hQ.1
          | cons q0 qt =>
            simp only [List.head?_cons, Option.some.injEq] at hQhd; subst hQhd
            have hql : (q0 :: qt).getLast (List.cons_ne_nil _ _) = z := by
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hQlt
              exact Option.some.inj hQlt
            have huz_r : H.Reachable q0 z := hql ▸ reachable_of_adjChain hQH
            exact hrz huz_r
      rcases hreach with ⟨w⟩
      rcases path_of_walk w with ⟨L, hL, hLhd, hLlt, _⟩
      have hL3 : 3 ≤ L.length := by
        match L with
        | [] => exact absurd rfl hL.1
        | [a] =>
          simp at hLhd hLlt; exact absurd (hLhd.symm.trans hLlt) huv
        | [a, b] =>
          simp at hLhd hLlt; subst hLhd; subst hLlt
          exact absurd ⟨huv, rfl⟩ hL.2.2.1.2
        | _ :: _ :: _ :: _ => simp
      have hLG : AdjChain G (cycleChain L) := by
        cases L with
        | nil => exact absurd rfl hL.1
        | cons a t =>
          simp only [List.head?_cons, Option.some.injEq] at hLhd; subst hLhd
          have hlast_eq : (a :: t).getLast (List.cons_ne_nil _ _) = v := by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hLlt
            exact Option.some.inj hLlt
          have hsnoc : a :: t = (a :: t).dropLast ++ [v] := by
            rw [← hlast_eq]; exact (List.dropLast_append_getLast _).symm
          dsimp only [cycleChain]
          have hchG := adjChain_mono hHle hL.2.2
          rw [hsnoc] at hchG ⊢
          rw [List.append_assoc]
          exact adjChain_append_cons hchG ⟨adj_symm hadj, trivial⟩
      refine ⟨L, ⟨hL3, hL.2.1, hLG⟩, ?_, ?_⟩
      · exact List.mem_of_head? hLhd
      · exact List.mem_of_getLast? hLlt
    · -- Inductive step: ¬ G.Adj u v, so P.length ≥ 3; peel last vertex v!
      have hP_ne := hP.1
      have hPlast : P.getLast hP_ne = v := by
        rw [List.getLast?_eq_some_getLast hP_ne] at hlt; exact Option.some.inj hlt
      have hPsnoc : P = P.dropLast ++ [v] := by rw [← hPlast]; exact (List.dropLast_append_getLast hP_ne).symm
      set P' := P.dropLast
      have hP'_len : P'.length + 1 = P.length := by
        have := congrArg List.length hPsnoc; rw [List.length_append, List.length_singleton] at this; omega
      have hP'_ne : P' ≠ [] := by
        intro hnil; rw [hnil, List.nil_append] at hPsnoc
        rw [hPsnoc] at hhd; simp at hhd; exact huv hhd.symm
      set w := P'.getLast hP'_ne
      have hP'snoc : P' = P'.dropLast ++ [w] := (List.dropLast_append_getLast hP'_ne).symm
      have hwv : G.Adj w v := by
        have hch := hP.2.2
        rw [hPsnoc, hP'snoc, List.append_assoc] at hch
        exact (adjChain_of_append_right hch).1
      have huw : u ≠ w := fun h => hadj (h ▸ hwv)
      have hP'_path : IsPathList G P' := by
        refine ⟨hP'_ne, ?_, ?_⟩
        · have hnd := hP.2.1; rw [hPsnoc] at hnd; exact (List.nodup_append.mp hnd).1
        · have hch := hP.2.2; rw [hPsnoc] at hch; exact adjChain_of_append_left hch
      have hP'_hd : P'.head? = some u := by
        cases hP'eq : P' with
        | nil => exact absurd hP'eq hP'_ne
        | cons a t =>
          rw [hP'eq] at hPsnoc; rw [hPsnoc] at hhd; simpa using hhd
      have hP'_lt : P'.getLast? = some w := List.getLast?_eq_some_getLast hP'_ne
      rcases ih u w huw ⟨P', hP'_path, hP'_hd, hP'_lt, by omega⟩ with ⟨C, hC, huC, hwC⟩
      by_cases hvC : v ∈ C
      · exact ⟨C, hC, huC, hvC⟩
      · -- v ∉ C: take path Q0 from v to u avoiding w, stop at first vertex x ∈ C
        rcases h2.2.2 w v u (adj_ne hwv).symm huw with ⟨Q0, hQ0, hQ0hd, hQ0lt, hwQ0⟩
        have hex_inC : ∃ x ∈ Q0, x ∈ C := ⟨u, List.mem_of_getLast? hQ0lt, huC⟩
        rcases list_exists_first (fun x => x ∈ C) Q0 hex_inC with ⟨Qpre, x, Qsuf, hQ0eq, hxC, hpre_notC⟩
        have hQpre_ne : Qpre ≠ [] := by
          intro hnil; rw [hnil, List.nil_append] at hQ0eq
          rw [hQ0eq] at hQ0hd; simp at hQ0hd; subst hQ0hd; exact hvC hxC
        have hvQpre : v ∈ Qpre := by
          cases hQ : Qpre with
          | nil => exact absurd hQ hQpre_ne
          | cons a t =>
            rw [hQ] at hQ0eq; rw [hQ0eq] at hQ0hd; simp at hQ0hd; simp [hQ0hd]
        have hQ_head : Qpre.head? = some v := by
          cases hQ : Qpre with
          | nil => exact absurd hQ hQpre_ne
          | cons a t => rw [hQ] at hQ0eq; rw [hQ0eq] at hQ0hd; simpa using hQ0hd
        have hQ_ch : AdjChain G (Qpre ++ [x]) := by
          have hch := hQ0.2.2
          have h1 : Qpre ++ x :: Qsuf = (Qpre ++ [x]) ++ Qsuf := by simp [List.append_assoc]
          rw [hQ0eq, h1] at hch
          exact adjChain_of_append_left hch
        have hQ_nd : (Qpre ++ [x]).Nodup := by
          have hnd := hQ0.2.1
          have h1 : Qpre ++ x :: Qsuf = (Qpre ++ [x]) ++ Qsuf := by simp [List.append_assoc]
          rw [hQ0eq, h1] at hnd
          exact (List.nodup_append.mp hnd).1
        have hxw : x ≠ w := fun h => hwQ0 (by rw [hQ0eq, h]; simp)
        -- Rotate C to start at w: C' = w :: R, split R at x
        rcases cycle_rotate_to_head hC hwC with ⟨R, hC', hC'mem, _⟩
        have hxR : x ∈ R := by
          have := (hC'mem x).mpr hxC
          exact (List.mem_cons.mp this).resolve_left hxw
        rcases List.append_of_mem hxR with ⟨A, B, hR⟩
        -- Build two w-to-x arcs along C': Arc1 = w :: A ++ [x], Arc2 = w :: B.reverse ++ [x]
        have hC'_ch := hC'.2.2
        have hC'_nd := hC'.2.1
        rw [hR] at hC'_ch hC'_nd
        -- Cycle chain of C' is w :: (A ++ x :: B) ++ [w]
        have hArc1_ch : AdjChain G (w :: A ++ [x]) := by
          have h1 : cycleChain (w :: (A ++ x :: B)) = (w :: A ++ [x]) ++ (B ++ [w]) := by
            simp [cycleChain, List.cons_append, List.append_assoc]
          rw [h1] at hC'_ch; exact adjChain_of_append_left hC'_ch
        have hArc2_ch : AdjChain G (x :: B ++ [w]) := by
          have h1 : cycleChain (w :: (A ++ x :: B)) = (w :: A) ++ (x :: B ++ [w]) := by
            simp [cycleChain, List.cons_append, List.append_assoc]
          rw [h1] at hC'_ch; exact adjChain_of_append_right hC'_ch
        have hPathQ : IsPathBetween G w x Qpre := by
          refine ⟨hxw.symm, ?_, ?_⟩
          · rw [List.cons_append, List.nodup_cons]
            refine ⟨?_, hQ_nd⟩
            intro hw_in
            simp only [List.mem_append, List.mem_singleton] at hw_in
            rcases hw_in with hw_pre | hwx
            · exact hwQ0 (by rw [hQ0eq]; simp [hw_pre])
            · exact hxw hwx.symm
          · cases hQ : Qpre with
            | nil => exact absurd hQ hQpre_ne
            | cons a t =>
              rw [hQ] at hQ_head hQ_ch
              simp only [List.head?_cons, Option.some.injEq] at hQ_head; subst hQ_head
              exact ⟨hwv, hQ_ch⟩
        -- Choose whichever of A or B.reverse contains u (or either if u = x)
        have hu_in_C' : u ∈ w :: (A ++ x :: B) := by rw [← hR]; exact (hC'mem u).mpr huC
        have hmake : ∀ M : List V, IsPathBetween G w x M →
            (∀ y ∈ M, y ∈ C) → (u = x ∨ u ∈ M) →
            ∃ Cnew : List V, IsCycleList G Cnew ∧ u ∈ Cnew ∧ v ∈ Cnew := by
          intro M hM hMinC huM
          let Cnew := w :: Qpre ++ x :: M.reverse
          have hndQ := List.nodup_append.mp hPathQ.2.1
          have hndM := List.nodup_append.mp hM.2.1
          have hCnew_len : 3 ≤ Cnew.length := by
            have : 1 ≤ Qpre.length := List.length_pos_iff.mpr hQpre_ne
            simp [Cnew]; omega
          have hCnew_nd : Cnew.Nodup := by
            dsimp only [Cnew]
            rw [List.cons_append, List.nodup_cons]
            refine ⟨?_, ?_⟩
            · intro hw_in
              simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hw_in
              rcases hw_in with h1 | h2 | h3
              · exact (List.nodup_cons.mp hndQ.1).1 h1
              · exact hxw h2.symm
              · exact (List.nodup_cons.mp hndM.1).1 h3
            · rw [List.nodup_append]
              refine ⟨(List.nodup_cons.mp hndQ.1).2, ?_, ?_⟩
              · rw [List.nodup_cons]
                refine ⟨?_, List.nodup_reverse.mpr (List.nodup_cons.mp hndM.1).2⟩
                intro hxM; rw [List.mem_reverse] at hxM
                exact hndM.2.2 x (List.mem_cons_of_mem w hxM) x (by simp) rfl
              · intro a ha b hb
                simp only [List.mem_cons, List.mem_reverse] at hb
                rcases hb with hbx | hbM
                · rw [hbx]; exact hndQ.2.2 a (List.mem_cons_of_mem w ha) x (by simp)
                · intro hEq; subst hEq; exact hpre_notC a ha (hMinC a hbM)
          have hCnew_ch : AdjChain G (cycleChain Cnew) := by
            have h1 : cycleChain Cnew = (w :: Qpre) ++ x :: (M.reverse ++ [w]) := by
              simp [Cnew, cycleChain, List.cons_append, List.append_assoc]
            rw [h1]
            exact adjChain_append_cons hPathQ.2.2 (isPathBetween_reverse hM).2.2
          refine ⟨Cnew, ⟨hCnew_len, hCnew_nd, hCnew_ch⟩, ?_, ?_⟩
          · dsimp only [Cnew]
            rcases huM with rfl | huM'
            · simp
            · simp [huM']
          · dsimp only [Cnew]; simp [hvQpre]
        simp only [List.mem_cons, List.mem_append] at hu_in_C'
        rcases hu_in_C' with rfl | huA | hux | huB
        · exact absurd rfl huw
        · have hndA : (w :: A ++ [x]).Nodup := by
            have h1 : w :: (A ++ x :: B) = (w :: A ++ [x]) ++ B := by
              simp [List.cons_append, List.append_assoc]
            rw [h1] at hC'_nd; exact (List.nodup_append.mp hC'_nd).1
          exact hmake A ⟨hxw.symm, hndA, hArc1_ch⟩
            (fun y hy => (hC'mem y).mp (by rw [hR]; simp [hy])) (Or.inr huA)
        · have hndA : (w :: A ++ [x]).Nodup := by
            have h1 : w :: (A ++ x :: B) = (w :: A ++ [x]) ++ B := by
              simp [List.cons_append, List.append_assoc]
            rw [h1] at hC'_nd; exact (List.nodup_append.mp hC'_nd).1
          exact hmake A ⟨hxw.symm, hndA, hArc1_ch⟩
            (fun y hy => (hC'mem y).mp (by rw [hR]; simp [hy])) (Or.inl hux)
        · have hndB : (x :: B ++ [w]).Nodup := by
            have h1 : (w :: (A ++ x :: B)).Nodup := hC'_nd
            have hnd_wb := List.nodup_cons.mp h1
            have hnd_ab := List.nodup_append.mp hnd_wb.2
            rw [List.nodup_append]
            refine ⟨hnd_ab.2.1, List.nodup_singleton w, ?_⟩
            intro y hy z hz; simp only [List.mem_singleton] at hz; subst hz
            intro hEq; subst hEq; exact hnd_wb.1 (by simp [hy])
          have hMB : IsPathBetween G x w B := ⟨hxw, hndB, hArc2_ch⟩
          exact hmake B.reverse (isPathBetween_reverse hMB)
            (fun y hy => (hC'mem y).mp (by rw [hR]; simp [List.mem_reverse.mp hy]))
            (Or.inr (List.mem_reverse.mpr huB))

end PathsAndCycles

/-! ## Section 3: Ore's Theorem, Single-Edge Subdivision, and Base Cases `5 ≤ n ≤ 8` -/

section OreAndBaseCases

variable {V : Type*}

/-- Convert an `IsCycleEdgeSet` into an `IsCycleList` with identical edge finset. -/
private lemma isCycleList_of_isCycleEdgeSet {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsCycleEdgeSet G S) :
    ∃ L : List V, IsCycleList G L ∧ ∀ e : Sym2 V, e ∈ listEdges (cycleChain L) ↔ e ∈ S := by
  rcases hS with ⟨v, c, hc, rfl⟩
  have hsup_ne : c.support ≠ [] := SimpleGraph.Walk.support_ne_nil c
  have hsup_hd : c.support.head hsup_ne = v := SimpleGraph.Walk.head_support c
  have hsup_lt : c.support.getLast hsup_ne = v := SimpleGraph.Walk.getLast_support c
  let L := c.support.dropLast
  have hsnoc : c.support = L ++ [v] :=
    (List.dropLast_append_getLast hsup_ne).symm.trans (by rw [hsup_lt])
  have hlen_sup : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
  have h3 : 3 ≤ L.length := by
    have hcl := hc.three_le_length
    have h1 := congrArg List.length hsnoc
    rw [List.length_append, List.length_singleton] at h1
    omega
  have hL_ne : L ≠ [] := fun h => by rw [h] at h3; simp at h3
  have hL_hd : L.head? = some v := by
    cases hLeq : L with
    | nil => exact absurd hLeq hL_ne
    | cons a t =>
      have h1 : c.support = a :: (t ++ [v]) := by rw [hsnoc, hLeq]; rfl
      have h2 := congrArg List.head? h1
      rw [List.head?_eq_some_head hsup_ne, hsup_hd] at h2
      simpa using h2.symm
  have hcyc_eq : cycleChain L = c.support := by
    cases hLeq : L with
    | nil => exact absurd hLeq hL_ne
    | cons a t =>
      have ha : a = v := by rw [hLeq] at hL_hd; exact Option.some.inj hL_hd
      dsimp only [cycleChain]; rw [← hLeq, ha, ← hsnoc]
  have hnd : L.Nodup := by
    have htail_nd : c.support.tail.Nodup := hc.support_nodup
    cases hLeq : L with
    | nil => exact absurd hLeq hL_ne
    | cons a t =>
      have ha : a = v := by rw [hLeq] at hL_hd; exact Option.some.inj hL_hd
      have h1 : c.support.tail = t ++ [v] := by rw [hsnoc, hLeq]; rfl
      rw [h1] at htail_nd
      have hperm : (a :: t).Perm (t ++ [v]) := by rw [ha]; exact (List.perm_append_singleton v t).symm
      exact hperm.nodup_iff.mpr htail_nd
  have hchain : ∀ {a b : V} (q : G.Walk a b), AdjChain G q.support ∧ listEdges q.support = q.edges := by
    intro a b q
    induction q with
    | nil => exact ⟨trivial, rfl⟩
    | @cons x y z hxy q' ih =>
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons]
      cases hq : q'.support with
      | nil => exact absurd hq (SimpleGraph.Walk.support_ne_nil q')
      | cons y' rest =>
        have hy : y' = y := by
          have h1 := congrArg List.head? hq
          rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil q'),
              SimpleGraph.Walk.head_support] at h1
          simpa using h1.symm
        subst hy; rw [hq] at ih
        exact ⟨⟨hxy, ih.1⟩, by simp [listEdges, ih.2]⟩
  refine ⟨L, ⟨h3, hnd, ?_⟩, ?_⟩
  · rw [hcyc_eq]; exact (hchain c).1
  · intro e; rw [hcyc_eq, (hchain c).2, List.mem_toFinset]

/-- Reverse a cycle list keeping `a` at the head: `a :: R` becomes `a :: R.reverse`. -/
private lemma cycle_reverse_head {G : SimpleGraph V} {a : V} {R : List V}
    (hC : IsCycleList G (a :: R)) :
    IsCycleList G (a :: R.reverse) ∧
      (∀ e : Sym2 V, e ∈ listEdges (cycleChain (a :: R.reverse)) ↔ e ∈ listEdges (cycleChain (a :: R))) ∧
      (∀ x, x ∈ a :: R.reverse ↔ x ∈ a :: R) := by
  have hrev_eq : (cycleChain (a :: R)).reverse = cycleChain (a :: R.reverse) := by
    simp [cycleChain, List.reverse_append]
  refine ⟨⟨by simpa using hC.1, ?_, ?_⟩, ?_, by simp⟩
  · have hnd := List.nodup_cons.mp hC.2.1
    rw [List.nodup_cons]
    exact ⟨by simpa using hnd.1, List.nodup_reverse.mpr hnd.2⟩
  · rw [← hrev_eq]; exact adjChain_reverse hC.2.2
  · intro e; rw [← hrev_eq, mem_listEdges_reverse]

/-- Orient a cycle list containing edge `s(a, b)` so it starts at `a` and ends at `b`,
with `s(a, b)` as the wrap-around edge. -/
private lemma cycle_orient_edge {G : SimpleGraph V} {C : List V} {a b : V}
    (hC : IsCycleList G C) (he : s(a, b) ∈ listEdges (cycleChain C)) :
    ∃ L : List V, L.length = C.length ∧ L.Nodup ∧ L.head? = some a ∧ L.getLast? = some b ∧
      AdjChain G L ∧ (∀ e ∈ listEdges L, e ≠ s(a, b)) ∧
      (∀ e : Sym2 V, e ∈ listEdges (cycleChain L) ↔ e ∈ listEdges (cycleChain C)) ∧
      (∀ x, x ∈ L ↔ x ∈ C) := by
  have haC : a ∈ C := by
    have ⟨ha', _⟩ := mem_of_mem_listEdges he
    cases C with
    | nil => have := hC.1; simp at this
    | cons x t =>
      simp only [cycleChain, List.mem_append, List.mem_singleton] at ha'
      rcases ha' with h | rfl
      · exact h
      · simp
  rcases cycle_rotate_to_head hC haC with ⟨R, hC', hC'mem, hC'edges⟩
  have hlen' : (a :: R).length = C.length :=
    (List.perm_ext_iff_of_nodup hC'.2.1 hC.2.1 |>.mpr hC'mem).length_eq
  have he' : s(a, b) ∈ listEdges (cycleChain (a :: R)) := (hC'edges _).mpr he
  cases R with
  | nil => have := hC'.1; simp at this
  | cons r0 rest =>
    have hne_R : (r0 :: rest) ≠ [] := List.cons_ne_nil _ _
    set rlast := (r0 :: rest).getLast hne_R
    have hsnoc : r0 :: rest = (r0 :: rest).dropLast ++ [rlast] :=
      (List.dropLast_append_getLast hne_R).symm
    have hnd_aR := List.nodup_cons.mp hC'.2.1
    have hba_cases : b = r0 ∨ b = rlast := by
      dsimp only [cycleChain] at he'
      simp only [List.cons_append, listEdges, List.mem_cons] at he'
      rcases he' with hfirst | htail
      · rw [Sym2.eq_iff] at hfirst
        rcases hfirst with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exfalso; exact hnd_aR.1 (by simp)
      · have htail' : s(a, b) ∈ listEdges ((r0 :: rest).dropLast ++ rlast :: [a]) := by
          have h1 : (r0 :: rest) ++ [a] = (r0 :: rest).dropLast ++ rlast :: [a] := by
            conv_lhs => rw [hsnoc]
            rw [List.append_assoc]; rfl
          have htail0 : s(a, b) ∈ listEdges ((r0 :: rest) ++ [a]) := htail
          rwa [h1] at htail0
        rw [listEdges_append_cons, List.mem_append] at htail'
        rcases htail' with h1 | h2
        · exfalso
          have ha_in : a ∈ (r0 :: rest).dropLast ++ [rlast] := (mem_of_mem_listEdges h1).1
          rw [← hsnoc] at ha_in; exact hnd_aR.1 ha_in
        · simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at h2
          rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨har, _⟩ | ⟨_, hbr⟩
          · exfalso; exact hnd_aR.1 (by rw [hsnoc, har]; simp)
          · exact Or.inr hbr
    have hfinish : ∀ Q : List V, IsCycleList G (a :: Q) →
        (a :: Q).length = C.length →
        (a :: Q).getLast? = some b →
        (∀ e, e ∈ listEdges (cycleChain (a :: Q)) ↔ e ∈ listEdges (cycleChain C)) →
        (∀ x, x ∈ a :: Q ↔ x ∈ C) →
        ∃ L : List V, L.length = C.length ∧ L.Nodup ∧ L.head? = some a ∧ L.getLast? = some b ∧
          AdjChain G L ∧ (∀ e ∈ listEdges L, e ≠ s(a, b)) ∧
          (∀ e : Sym2 V, e ∈ listEdges (cycleChain L) ↔ e ∈ listEdges (cycleChain C)) ∧
          (∀ x, x ∈ L ↔ x ∈ C) := by
      intro Q hCQ hlenQ hltQ hedgesQ hmemQ
      refine ⟨a :: Q, hlenQ, hCQ.2.1, rfl, hltQ, ?_, ?_, hedgesQ, hmemQ⟩
      · exact adjChain_of_append_left hCQ.2.2
      · intro e heL heq; subst heq
        have hnd_e := nodup_cycleEdges hCQ.1 hCQ.2.1
        have hsnocQ : a :: Q = (a :: Q).dropLast ++ [b] := by
          have hlastQ : (a :: Q).getLast (List.cons_ne_nil _ _) = b := by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hltQ
            exact Option.some.inj hltQ
          rw [← hlastQ]; exact (List.dropLast_append_getLast _).symm
        have hsplit_e : listEdges (cycleChain (a :: Q)) = listEdges (a :: Q) ++ [s(b, a)] := by
          dsimp only [cycleChain]
          have h1 : (a :: Q) ++ [a] = (a :: Q).dropLast ++ b :: [a] := by
            conv_lhs => rw [hsnocQ]
            rw [List.append_assoc]; rfl
          rw [h1, listEdges_append_cons, ← hsnocQ]; rfl
        rw [hsplit_e, List.nodup_append] at hnd_e
        exact hnd_e.2.2 s(a, b) heL s(b, a) (by simp) (Sym2.eq_swap)
    rcases hba_cases with rfl | rfl
    · rcases cycle_reverse_head hC' with ⟨hCrev, hedges_rev, hmem_rev⟩
      apply hfinish (b :: rest).reverse hCrev (by simpa using hlen')
      · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; simp
      · intro e; rw [hedges_rev, hC'edges]
      · intro x; rw [hmem_rev, hC'mem]
    · apply hfinish (r0 :: rest) hC' hlen'
      · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; simp [rlast]
      · exact hC'edges
      · exact hC'mem

/-- **Ore's Theorem:** Any simple graph on `n ≥ 3` vertices with `deg a + deg b ≥ n` for all
non-adjacent `a ≠ b` has a Hamiltonian cycle. -/
private lemma exists_ham_cycle_of_ore [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V)
    (hore : ∀ a b : V, a ≠ b → ¬ G.Adj a b → Fintype.card V ≤ deg G a + deg G b) :
    ∃ C : List V, IsCycleList G C ∧ C.length = Fintype.card V := by
  suffices ∀ m (H : SimpleGraph V),
      (efin (⊤ : SimpleGraph V)).card - (efin H).card ≤ m →
      (∀ a b : V, a ≠ b → ¬ H.Adj a b → Fintype.card V ≤ deg H a + deg H b) →
      ∃ C : List V, IsCycleList H C ∧ C.length = Fintype.card V by
    exact this ((efin (⊤ : SimpleGraph V)).card - (efin G).card) G le_rfl hore
  intro m
  induction m with
  | zero =>
    intro H hm _
    have htop : H = ⊤ := by
      have hsub : efin H ⊆ efin (⊤ : SimpleGraph V) := efin_mono le_top
      have hcard_eq : (efin H).card = (efin (⊤ : SimpleGraph V)).card := by
        have := Finset.card_le_card hsub; omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      ext u v; simp only [SimpleGraph.top_adj]
      refine ⟨adj_ne, fun huv => ?_⟩
      have : s(u, v) ∈ efin (⊤ : SimpleGraph V) := mem_efin.mpr huv
      rw [← heq] at this; exact mem_efin.mp this
    subst htop
    let L := (Finset.univ : Finset V).toList
    have hnd : L.Nodup := Finset.nodup_toList _
    have hlen : L.length = Fintype.card V := by simp [L]
    have hcyc_ch : AdjChain (⊤ : SimpleGraph V) (cycleChain L) := by
      cases hLeq : L with
      | nil => rw [hLeq] at hlen; simp at hlen; omega
      | cons a t =>
        rw [hLeq] at hnd hlen
        have hnd' : (t ++ [a]).Nodup := by
          have := List.nodup_cons.mp hnd
          rw [List.nodup_append]
          refine ⟨this.2, List.nodup_singleton a, ?_⟩
          intro x hx y hy; simp only [List.mem_singleton] at hy; rw [hy]
          intro hEq; subst hEq; exact this.1 hx
        dsimp only [cycleChain]
        have htop_nd : ∀ M : List V, M.Nodup → AdjChain (⊤ : SimpleGraph V) M := by
          intro M hM; induction M with
          | nil => trivial
          | cons x r ihM =>
            cases r with
            | nil => trivial
            | cons y r' =>
              rw [List.nodup_cons] at hM
              exact ⟨fun h => hM.1 (by simp [h]), ihM hM.2⟩
        cases t with
        | nil => simp at hlen; omega
        | cons b t' =>
          have hnd_ab := List.nodup_cons.mp hnd
          exact ⟨fun h => hnd_ab.1 (by simp [h]), htop_nd (b :: t' ++ [a]) hnd'⟩
    exact ⟨L, ⟨by omega, hnd, hcyc_ch⟩, hlen⟩
  | succ m ih =>
    intro H hm horeH
    by_cases htop : H = ⊤
    · exact ih H (by rw [htop, Nat.sub_self]; omega) horeH
    · have hex_non : ∃ a b : V, a ≠ b ∧ ¬ H.Adj a b := by
        by_contra h; push Not at h
        apply htop; ext u v; simp only [SimpleGraph.top_adj]; exact ⟨adj_ne, h u v⟩
      rcases hex_non with ⟨a, b, hab, hnab⟩
      let H' := H ⊔ edgeGraph a b
      have hHle : H ≤ H' := le_sup_left
      have hcard_lt : (efin H).card < (efin H').card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (efin_mono hHle)]
        exact ⟨s(a, b), mem_efin.mpr (Or.inr ⟨hab, rfl⟩), fun h => hnab (mem_efin.mp h)⟩
      have hm' : (efin (⊤ : SimpleGraph V)).card - (efin H').card ≤ m := by
        have := Finset.card_le_card (efin_mono (le_top : H' ≤ ⊤)); omega
      have horeH' : ∀ u v : V, u ≠ v → ¬ H'.Adj u v → Fintype.card V ≤ deg H' u + deg H' v := by
        intro u v huv hn'
        have := horeH u v huv (fun h => hn' (hHle h))
        have := deg_mono hHle u; have := deg_mono hHle v; omega
      rcases ih H' hm' horeH' with ⟨C, hC, hClen⟩
      by_cases hab_in : s(a, b) ∈ listEdges (cycleChain C)
      · rcases cycle_orient_edge hC hab_in with
          ⟨L, hLlen, hLnd, hLhd, hLlt, hLch', hLno_ab, _, _⟩
        have hLlen_n : L.length = Fintype.card V := hLlen.trans hClen
        have hLch : AdjChain H L := by
          have haux : ∀ M : List V, AdjChain H' M → (∀ e ∈ listEdges M, e ≠ s(a, b)) → AdjChain H M := by
            intro M; induction M with
            | nil => intro _ _; trivial
            | cons x t ihM =>
              cases t with
              | nil => intro _ _; trivial
              | cons y t' =>
                intro hM hno
                refine ⟨?_, ihM hM.2 (fun e he => hno e (by simp [listEdges, he]))⟩
                rcases hM.1 with hxy | ⟨_, heq⟩
                · exact hxy
                · exact absurd heq (hno s(x, y) (by simp [listEdges]))
          exact haux L hLch' hLno_ab
        have hL_univ : ∀ v : V, v ∈ L := by
          intro v
          have hcard : L.toFinset.card = (Finset.univ : Finset V).card := by
            rw [List.toFinset_card_of_nodup hLnd, hLlen_n, Finset.card_univ]
          have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ L.toFinset) (by omega)
          exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ v)
        let n := Fintype.card V
        have hLne : L ≠ [] := fun h => by rw [h] at hLlen_n; simp at hLlen_n; omega
        have hL0 : L[0]'(by omega) = a := by
          have h1 : L.head hLne = a := by
            rw [List.head?_eq_some_head hLne] at hLhd; exact Option.some.inj hLhd
          rwa [List.head_eq_getElem_zero] at h1
        have hLlast : L[n - 1]'(by omega) = b := by
          have hne : L ≠ [] := fun h => by rw [h] at hLlen_n; simp at hLlen_n; omega
          have hlast_eq : L.getLast hne = b := by
            rw [List.getLast?_eq_some_getLast hne] at hLlt; exact Option.some.inj hLlt
          rw [List.getLast_eq_getElem] at hlast_eq
          convert hlast_eq using 2; omega
        let Ia : Finset (Fin (n - 1)) := Finset.univ.filter (fun i => H.Adj a (L[i.1 + 1]'(by omega)))
        let Ib : Finset (Fin (n - 1)) := Finset.univ.filter (fun i => H.Adj b (L[i.1]'(by omega)))
        have hIa_card : Ia.card = deg H a := by
          unfold deg
          refine Finset.card_bij (fun (i : Fin (n - 1)) _ => L[i.1 + 1]'(by omega)) ?_ ?_ ?_
          · intro i hi; simp only [Ia, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact mem_nbhd.mpr hi
          · intro i1 _ i2 _ heq; have := (List.Nodup.getElem_inj_iff hLnd).mp heq; ext; omega
          · intro v hv
            have hav : H.Adj a v := mem_nbhd.mp hv
            rcases List.getElem_of_mem (hL_univ v) with ⟨j, hj, rfl⟩
            have hj0 : j ≠ 0 := fun h0 => by subst h0; rw [hL0] at hav; exact adj_irrefl a hav
            have hjn : j < n := by change j < Fintype.card V; omega
            refine ⟨⟨j - 1, by omega⟩, ?_, by congr 1; dsimp only; omega⟩
            simp only [Ia, Finset.mem_filter, Finset.mem_univ, true_and]
            convert hav using 2; omega
        have hIb_card : Ib.card = deg H b := by
          unfold deg
          refine Finset.card_bij (fun (i : Fin (n - 1)) _ => L[i.1]'(by omega)) ?_ ?_ ?_
          · intro i hi; simp only [Ib, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact mem_nbhd.mpr hi
          · intro i1 _ i2 _ heq; have := (List.Nodup.getElem_inj_iff hLnd).mp heq; ext; omega
          · intro v hv
            have hbv : H.Adj b v := mem_nbhd.mp hv
            rcases List.getElem_of_mem (hL_univ v) with ⟨j, hj, rfl⟩
            have hjn : j ≠ n - 1 := fun hlast => by subst hlast; rw [hLlast] at hbv; exact adj_irrefl b hbv
            refine ⟨⟨j, by omega⟩, ?_, rfl⟩
            simp only [Ib, Finset.mem_filter, Finset.mem_univ, true_and]; exact hbv
        have hinter : (Ia ∩ Ib).Nonempty := by
          apply Finset.card_pos.mp
          have h1 := Finset.card_union_add_card_inter Ia Ib
          have h2 : (Ia ∪ Ib).card ≤ n - 1 := by have := Finset.card_le_univ (Ia ∪ Ib); simpa using this
          have h3 := horeH a b hab hnab; omega
        rcases hinter with ⟨i, hi⟩
        rw [Finset.mem_inter] at hi
        have hai : H.Adj a (L[i.1 + 1]'(by omega)) := (Finset.mem_filter.mp hi.1).2
        have hbi : H.Adj b (L[i.1]'(by omega)) := (Finset.mem_filter.mp hi.2).2
        let L1 := L.take (i.1 + 1)
        let L2 := L.drop (i.1 + 1)
        have hLsplit : L = L1 ++ L2 := (List.take_append_drop (i.1 + 1) L).symm
        let Cnew := L1 ++ L2.reverse
        have hperm : Cnew.Perm L := by
          have h1 : (L1 ++ L2.reverse).Perm (L1 ++ L2) := List.Perm.append_left L1 (List.reverse_perm L2)
          rwa [← hLsplit] at h1
        have hCnew_len : Cnew.length = n := hperm.length_eq.trans hLlen_n
        have hCnew_nd : Cnew.Nodup := hperm.nodup_iff.mpr hLnd
        have hL1_ne : L1 ≠ [] := fun h => by have := congrArg List.length h; simp [L1, hLlen_n] at this; omega
        have hL2_ne : L2 ≠ [] := fun h => by have := congrArg List.length h; simp [L2, hLlen_n] at this; omega
        have hL1_hd : L1.head hL1_ne = a := by rw [List.head_eq_getElem_zero]; simp [L1, hL0]
        have hL1_lt : L1.getLast hL1_ne = L[i.1]'(by omega) := by
          rw [List.getLast_eq_getElem]
          have hlen1 : L1.length = i.1 + 1 := by simp [L1, hLlen_n]; omega
          simp [L1, hlen1]
        have hL2_hd : L2.head hL2_ne = L[i.1 + 1]'(by omega) := by rw [List.head_eq_getElem_zero]; simp [L2]
        have hL2_lt : L2.getLast hL2_ne = b := by
          rw [List.getLast_eq_getElem]
          have hlen2 : L2.length = n - (i.1 + 1) := by simp [L2, hLlen_n, n]
          simp only [L2, List.getElem_drop]; convert hLlast using 2
          change i.1 + 1 + (L2.length - 1) = n - 1; omega
        have hCnew_ch : AdjChain H (cycleChain Cnew) := by
          have hch1 : AdjChain H L1 := by rw [hLsplit] at hLch; exact adjChain_of_append_left hLch
          have hch2 : AdjChain H L2.reverse :=
            adjChain_reverse (by rw [hLsplit] at hLch; exact adjChain_of_append_right hLch)
          have hL1_snoc : L1 = L1.dropLast ++ [L[i.1]'(by omega)] := by
            rw [← hL1_lt]; exact (List.dropLast_append_getLast hL1_ne).symm
          have hL2r_ne : L2.reverse ≠ [] := by simp [hL2_ne]
          have hL2r_cons : L2.reverse = b :: L2.reverse.tail := by
            have hhd2 : L2.reverse.head hL2r_ne = b := by rw [List.head_reverse]; exact hL2_lt
            rw [← hhd2]; exact (List.cons_head_tail hL2r_ne).symm
          have hL2r_snoc : L2.reverse = L2.reverse.dropLast ++ [L[i.1 + 1]'(by omega)] := by
            have hlt2 : L2.reverse.getLast hL2r_ne = L[i.1 + 1]'(by omega) := by
              rw [List.getLast_reverse]; exact hL2_hd
            rw [← hlt2]; exact (List.dropLast_append_getLast hL2r_ne).symm
          have hCnew_ne : Cnew ≠ [] := by simp [Cnew, hL1_ne]
          have hCnew_hd : Cnew.head hCnew_ne = a := by
            rw [List.head_eq_getElem_zero]
            have h0 : 0 < L1.length := by simp [L1, hLlen_n]; omega
            simp only [Cnew, List.getElem_append_left h0]
            rw [← List.head_eq_getElem_zero hL1_ne]; exact hL1_hd
          have hCnew_hd? : Cnew.head? = some a := by
            rw [List.head?_eq_some_head hCnew_ne, hCnew_hd]
          have hcyc_eq : cycleChain Cnew = Cnew ++ [a] := by
            cases hC1 : Cnew with
            | nil => exact absurd hC1 hCnew_ne
            | cons x t =>
              have hx : x = a := by rw [hC1] at hCnew_hd?; exact Option.some.inj hCnew_hd?
              simp [cycleChain, hx]
          rw [hcyc_eq]; dsimp only [Cnew]
          have h2a : AdjChain H (L2.reverse ++ [a]) := by
            rw [hL2r_snoc, List.append_assoc]
            exact adjChain_append_cons (by rwa [← hL2r_snoc]) ⟨adj_symm hai, trivial⟩
          rw [List.append_assoc, hL1_snoc, List.append_assoc]
          apply adjChain_append_cons (by rwa [← hL1_snoc])
          have h2a_cons : L2.reverse ++ [a] = b :: (L2.reverse.tail ++ [a]) := by rw [hL2r_cons]; rfl
          rw [h2a_cons] at h2a ⊢
          exact ⟨adj_symm hbi, h2a⟩
        exact ⟨Cnew, ⟨by omega, hCnew_nd, hCnew_ch⟩, hCnew_len⟩
      · have hchH : AdjChain H (cycleChain C) := by
          have haux : ∀ M : List V, AdjChain H' M → (∀ e ∈ listEdges M, e ≠ s(a, b)) → AdjChain H M := by
            intro M; induction M with
            | nil => intro _ _; trivial
            | cons x t ihM =>
              cases t with
              | nil => intro _ _; trivial
              | cons y t' =>
                intro hM hno
                refine ⟨?_, ihM hM.2 (fun e he => hno e (by simp [listEdges, he]))⟩
                rcases hM.1 with hxy | ⟨_, heq⟩
                · exact hxy
                · exact absurd heq (hno s(x, y) (by simp [listEdges]))
          exact haux (cycleChain C) hC.2.2 (fun e he heq => hab_in (heq ▸ he))
        exact ⟨C, ⟨hC.1, hC.2.1, hchH⟩, hClen⟩

/-- Lift a cycle decomposition across subdividing a single edge `xy` by a degree-2 vertex `v`. -/
private lemma hasCycleDecomp_of_subdiv [Fintype V] {G : SimpleGraph V} {v x y : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hnb : ∀ u, G.Adj v u → u = x ∨ u = y) {k : ℕ}
    (hdec : HasCycleDecomp ((G.induce {u : V | u ≠ v}) ⊔
      edgeGraph (⟨x, (adj_ne hvx).symm⟩ : ({u : V | u ≠ v} : Set V)) ⟨y, (adj_ne hvy).symm⟩) k) :
    HasCycleDecomp G k := by
  let W := ({u : V | u ≠ v} : Set V)
  let x' : W := ⟨x, (adj_ne hvx).symm⟩
  let y' : W := ⟨y, (adj_ne hvy).symm⟩
  let G' : SimpleGraph W := (G.induce {u : V | u ≠ v}) ⊔ edgeGraph x' y'
  rcases hdec with ⟨D', hC', hP', hSup', hk'⟩
  let liftEdge : Finset (Sym2 W) → Finset (Sym2 V) := fun S' =>
    if s(x', y') ∈ S' then
      (S'.erase s(x', y')).image (Sym2.map Subtype.val) ∪ {s(x, v), s(v, y)}
    else
      S'.image (Sym2.map Subtype.val)
  have hlift_cyc : ∀ S' ∈ D', IsCycleEdgeSet G (liftEdge S') := by
    intro S' hS'
    rcases isCycleList_of_isCycleEdgeSet (hC' S' hS') with ⟨L', hCL', hL'eq⟩
    by_cases hmem : s(x', y') ∈ S'
    · dsimp only [liftEdge]; rw [if_pos hmem]
      have he_in : s(x', y') ∈ listEdges (cycleChain L') := (hL'eq _).mpr hmem
      rcases cycle_orient_edge hCL' he_in with
        ⟨M', hM'len, hM'nd, hM'hd, hM'lt, hM'ch', hM'no, hM'edges, _⟩
      let M : List V := M'.map Subtype.val
      have hM_nd : M.Nodup := hM'nd.map Subtype.val_injective
      have hv_notM : v ∉ M := fun hvM => by rcases List.mem_map.mp hvM with ⟨u, _, hu⟩; exact u.2 hu
      have hM_ch : AdjChain G M := by
        have haux : ∀ Q : List W, AdjChain G' Q → (∀ e ∈ listEdges Q, e ≠ s(x', y')) →
            AdjChain G (Q.map Subtype.val) := by
          intro Q; induction Q with
          | nil => intro _ _; trivial
          | cons a t ihQ =>
            cases t with
            | nil => intro _ _; trivial
            | cons b t' =>
              intro hQ hno
              refine ⟨?_, ihQ hQ.2 (fun e he => hno e (by simp [listEdges, he]))⟩
              rcases hQ.1 with hab | ⟨_, heq⟩
              · exact hab
              · exact absurd heq (hno s(a, b) (by simp [listEdges]))
        exact haux M' hM'ch' hM'no
      let C : List V := M ++ [v]
      have hC_len : 3 ≤ C.length := by have := hCL'.1; simp [C, M, hM'len]; omega
      have hC_nd : C.Nodup := by
        rw [List.nodup_append]
        refine ⟨hM_nd, List.nodup_singleton v, ?_⟩
        intro a ha b hb; simp only [List.mem_singleton] at hb; rw [hb]
        intro hEq; subst hEq; exact hv_notM ha
      have hM_ne : M ≠ [] := fun h => by
        have h1 := congrArg List.length h
        dsimp only [M] at h1; rw [List.length_map, hM'len] at h1
        simp only [List.length_nil] at h1; have := hCL'.1; omega
      have hM_hd : M.head? = some x := by
        simp only [M, List.head?_map, hM'hd]; rfl
      have hM_lt : M.getLast hM_ne = y := by
        have hM'ne : M' ≠ [] := fun h => hM_ne (by dsimp only [M]; rw [h]; rfl)
        have hlt' : M'.getLast hM'ne = y' := by
          rw [List.getLast?_eq_some_getLast hM'ne] at hM'lt; exact Option.some.inj hM'lt
        have := List.getLast_map (f := Subtype.val) (l := M') hM_ne
        rw [hlt'] at this; exact this
      have hM_snoc : M = M.dropLast ++ [y] := by rw [← hM_lt]; exact (List.dropLast_append_getLast hM_ne).symm
      have hC_cyc_eq : cycleChain C = M ++ v :: [x] := by
        cases hMeq : M with
        | nil => exact absurd hMeq hM_ne
        | cons a t =>
          have ha : a = x := by rw [hMeq] at hM_hd; exact Option.some.inj hM_hd
          simp [C, hMeq, cycleChain, ha, List.cons_append, List.append_assoc]
      have hC_ch : AdjChain G (cycleChain C) := by
        rw [hC_cyc_eq, hM_snoc, List.append_assoc]
        exact adjChain_append_cons (by rwa [← hM_snoc]) ⟨adj_symm hvy, hvx, trivial⟩
      have hC_edges : (listEdges (cycleChain C)).toFinset =
          (S'.erase s(x', y')).image (Sym2.map Subtype.val) ∪ {s(x, v), s(v, y)} := by
        have hM_edges : ∀ Q : List W, listEdges (Q.map Subtype.val) = (listEdges Q).map (Sym2.map Subtype.val) := by
          intro Q; induction Q with
          | nil => rfl
          | cons a t ihQ =>
            cases t with
            | nil => rfl
            | cons b t' => simp only [List.map_cons, listEdges, Sym2.map_mk]; congr 1
        have hce : listEdges (cycleChain C) = listEdges M ++ [s(y, v), s(v, x)] := by
          rw [hC_cyc_eq]
          have h1 : M ++ v :: [x] = M.dropLast ++ y :: [v, x] := by
            conv_lhs => rw [hM_snoc]
            simp [List.append_assoc]
          rw [h1, listEdges_append_cons, ← hM_snoc]; rfl
        have hM'cyc : listEdges (cycleChain M') = listEdges M' ++ [s(y', x')] := by
          have hM'ne : M' ≠ [] := fun h => hM_ne (by dsimp only [M]; rw [h]; rfl)
          have hsnoc' : M' = M'.dropLast ++ [y'] := by
            have hlt' : M'.getLast hM'ne = y' := by
              rw [List.getLast?_eq_some_getLast hM'ne] at hM'lt; exact Option.some.inj hM'lt
            rw [← hlt']; exact (List.dropLast_append_getLast hM'ne).symm
          have hcyc' : cycleChain M' = M' ++ [x'] := by
            cases hM'eq : M' with
            | nil => exact absurd hM'eq hM'ne
            | cons a t =>
              have : a = x' := by rw [hM'eq] at hM'hd; exact Option.some.inj hM'hd
              simp [cycleChain, this]
          rw [hcyc']
          have h1 : M' ++ [x'] = M'.dropLast ++ y' :: [x'] := by
            conv_lhs => rw [hsnoc']
            simp [List.append_assoc]
          rw [h1, listEdges_append_cons, ← hsnoc']; rfl
        ext e
        simp only [List.mem_toFinset, hce, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        rw [hM_edges, List.mem_map]
        constructor
        · rintro (⟨e', he', rfl⟩ | rfl | rfl)
          · left; refine ⟨e', ⟨hM'no e' he', ?_⟩, rfl⟩
            rw [← hL'eq, ← hM'edges, hM'cyc, List.mem_append]; exact Or.inl he'
          · right; right; exact Sym2.eq_swap
          · right; left; exact Sym2.eq_swap
        · rintro (⟨e', ⟨hne', he'S⟩, rfl⟩ | rfl | rfl)
          · left; refine ⟨e', ?_, rfl⟩
            rw [← hL'eq, ← hM'edges, hM'cyc, List.mem_append] at he'S
            rcases he'S with h1 | h2
            · exact h1
            · simp only [List.mem_singleton] at h2; exact absurd (h2.trans Sym2.eq_swap) hne'
          · right; right; exact Sym2.eq_swap
          · right; left; exact Sym2.eq_swap
      rw [← hC_edges]
      exact isCycleEdgeSet_of_isCycleList ⟨hC_len, hC_nd, hC_ch⟩
    · dsimp only [liftEdge]; rw [if_neg hmem]
      have hGsub : ∀ u w : W, G'.Adj u w → s(u, w) ∈ S' → G.Adj u.1 w.1 := by
        intro u w huw hsw
        rcases huw with h1 | ⟨_, heq⟩
        · exact h1
        · exact absurd (heq ▸ hsw) hmem
      let L := L'.map Subtype.val
      have hL_ch : AdjChain G (cycleChain L) := by
        have hcyc_map : cycleChain L = (cycleChain L').map Subtype.val := by
          cases L' with | nil => rfl | cons a t => simp [L, cycleChain]
        rw [hcyc_map]
        have haux : ∀ Q : List W, AdjChain G' Q → (∀ e ∈ listEdges Q, e ∈ S') →
            AdjChain G (Q.map Subtype.val) := by
          intro Q; induction Q with
          | nil => intro _ _; trivial
          | cons a t ihQ =>
            cases t with
            | nil => intro _ _; trivial
            | cons b t' =>
              intro hQ hin
              exact ⟨hGsub a b hQ.1 (hin s(a, b) (by simp [listEdges])),
                ihQ hQ.2 (fun e he => hin e (by simp [listEdges, he]))⟩
        exact haux (cycleChain L') hCL'.2.2 (fun e he => (hL'eq e).mp he)
      have hL_edges : (listEdges (cycleChain L)).toFinset = S'.image (Sym2.map Subtype.val) := by
        have hcyc_map : cycleChain L = (cycleChain L').map Subtype.val := by
          cases L' with | nil => rfl | cons a t => simp [L, cycleChain]
        have hM_edges : ∀ Q : List W, listEdges (Q.map Subtype.val) = (listEdges Q).map (Sym2.map Subtype.val) := by
          intro Q; induction Q with
          | nil => rfl
          | cons a t ihQ =>
            cases t with
            | nil => rfl
            | cons b t' => simp only [List.map_cons, listEdges, Sym2.map_mk]; congr 1
        rw [hcyc_map, hM_edges (cycleChain L')]
        ext e; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, hL'eq]; exact Iff.rfl
      rw [← hL_edges]
      exact isCycleEdgeSet_of_isCycleList ⟨by simpa [L] using hCL'.1, hCL'.2.1.map Subtype.val_injective, hL_ch⟩
  have hmap_inj : Function.Injective (Sym2.map (Subtype.val : W → V)) := Sym2.map.injective Subtype.val_injective
  have hv_not_img : ∀ (T : Finset (Sym2 W)) (e : Sym2 V), e ∈ T.image (Sym2.map Subtype.val) →
      e ≠ s(x, v) ∧ e ≠ s(v, y) := by
    intro T e he
    rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
      constructor
      · intro heq; simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩; exact b.2 h2; exact a.2 h1
      · intro heq; simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩; exact a.2 h1; exact b.2 h2
  have hlift_disj : ∀ S1 ∈ D', ∀ S2 ∈ D', S1 ≠ S2 → Disjoint (liftEdge S1) (liftEdge S2) := by
    intro S1 h1 S2 h2 hne
    have hd12 : Disjoint S1 S2 := hP' h1 h2 hne
    rw [Finset.disjoint_left]; intro e he1 he2
    dsimp only [liftEdge] at he1 he2
    split_ifs at he1 he2 with hm1 hm2
    · exact Finset.disjoint_left.mp hd12 hm1 hm2
    · rcases Finset.mem_union.mp he1 with h1a | h1b
      · rcases Finset.mem_image.mp h1a with ⟨e1, he1', rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨e2, he2', hEq⟩
        have := hmap_inj hEq; subst this
        exact Finset.disjoint_left.mp hd12 (Finset.mem_erase.mp he1').2 he2'
      · have hnot := hv_not_img S2 e he2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1b
        rcases h1b with rfl | rfl <;> tauto
    · rcases Finset.mem_union.mp he2 with h2a | h2b
      · rcases Finset.mem_image.mp he1 with ⟨e1, he1', rfl⟩
        rcases Finset.mem_image.mp h2a with ⟨e2, he2', hEq⟩
        have := hmap_inj hEq; subst this
        exact Finset.disjoint_left.mp hd12 he1' (Finset.mem_erase.mp he2').2
      · have hnot := hv_not_img S1 e he1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2b
        rcases h2b with rfl | rfl <;> tauto
    · rcases Finset.mem_image.mp he1 with ⟨e1, he1', rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨e2, he2', hEq⟩
      have := hmap_inj hEq; subst this
      exact Finset.disjoint_left.mp hd12 he1' he2'
  refine ⟨D'.image liftEdge, ?_, ?_, ?_, (Finset.card_image_le).trans hk'⟩
  · intro S hS; rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩; exact hlift_cyc S' hS'
  · intro S1 h1 S2 h2 hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h1) with ⟨T1, hT1, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h2) with ⟨T2, hT2, rfl⟩
    exact hlift_disj T1 hT1 T2 hT2 (fun h => hne (congrArg liftEdge h))
  · intro e
    rw [mem_efin]
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · rintro ⟨S, hS, heS⟩
        rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩
        have hS'sub : S' ⊆ efin G' := fun e' he' => (hSup' e').mp ⟨S', hS', he'⟩
        dsimp only [liftEdge] at heS
        split_ifs at heS with hm
        · rcases Finset.mem_union.mp heS with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨e', he', hEq⟩
            rcases Finset.mem_erase.mp he' with ⟨hne', he'S⟩
            have he'G := mem_efin.mp (hS'sub he'S)
            induction e' using Sym2.ind with
            | _ u w =>
              simp only [Sym2.map_mk] at hEq
              have hGuw : G.Adj u.1 w.1 := by
                rcases he'G with hG1 | ⟨_, hxy'⟩
                · exact hG1
                · exact absurd hxy' hne'
              rw [← hEq]; exact hGuw
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2 <;> rw [h2]
            · exact adj_symm hvx
            · exact hvy
        · rcases Finset.mem_image.mp heS with ⟨e', he'S, hEq⟩
          have he'G := mem_efin.mp (hS'sub he'S)
          induction e' using Sym2.ind with
          | _ u w =>
            simp only [Sym2.map_mk] at hEq
            have hGuw : G.Adj u.1 w.1 := by
              rcases he'G with hG1 | ⟨_, hxy'⟩
              · exact hG1
              · exact absurd (hxy' ▸ he'S) hm
            rw [← hEq]; exact hGuw
      · intro hab
        by_cases ha : a = v
        · subst ha
          have hb := hnb b hab
          have hxy_in : ∃ S' ∈ D', s(x', y') ∈ S' :=
            (hSup' s(x', y')).mpr (mem_efin.mpr (Or.inr ⟨fun h => hxy (congrArg Subtype.val h), rfl⟩))
          rcases hxy_in with ⟨S', hS', hxymem⟩
          refine ⟨liftEdge S', Finset.mem_image_of_mem liftEdge hS', ?_⟩
          dsimp only [liftEdge]; rw [if_pos hxymem]
          apply Finset.mem_union_right
          rcases hb with rfl | rfl
          · simp [Sym2.eq_swap]
          · simp
        · by_cases hb : b = v
          · subst hb
            have ha' := hnb a (adj_symm hab)
            have hxy_in : ∃ S' ∈ D', s(x', y') ∈ S' :=
              (hSup' s(x', y')).mpr (mem_efin.mpr (Or.inr ⟨fun h => hxy (congrArg Subtype.val h), rfl⟩))
            rcases hxy_in with ⟨S', hS', hxymem⟩
            refine ⟨liftEdge S', Finset.mem_image_of_mem liftEdge hS', ?_⟩
            dsimp only [liftEdge]; rw [if_pos hxymem]
            apply Finset.mem_union_right
            rcases ha' with rfl | rfl
            · simp
            · simp [Sym2.eq_swap]
          · let a' : W := ⟨a, ha⟩
            let b' : W := ⟨b, hb⟩
            have hab'_in : ∃ S' ∈ D', s(a', b') ∈ S' :=
              (hSup' s(a', b')).mpr (mem_efin.mpr (Or.inl hab))
            rcases hab'_in with ⟨S', hS', habmem⟩
            have hne_xy : s(a', b') ≠ s(x', y') := by
              intro hEq; rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h1' : a = x := congrArg Subtype.val h1
                have h2' : b = y := congrArg Subtype.val h2
                exact hnxy (h1' ▸ h2' ▸ hab)
              · have h1' : a = y := congrArg Subtype.val h1
                have h2' : b = x := congrArg Subtype.val h2
                exact hnxy (adj_symm (h1' ▸ h2' ▸ hab))
            refine ⟨liftEdge S', Finset.mem_image_of_mem liftEdge hS', ?_⟩
            dsimp only [liftEdge]
            split_ifs with hm
            · apply Finset.mem_union_left
              exact Finset.mem_image.mpr ⟨s(a', b'), Finset.mem_erase.mpr ⟨hne_xy, habmem⟩, rfl⟩
            · exact Finset.mem_image.mpr ⟨s(a', b'), habmem, rfl⟩

/-- Two edge-disjoint cycles whose edge counts sum to `|E(G)|` give a 2-cycle decomposition. -/
private lemma hasCycleDecomp_two_cycles [Fintype V] {G : SimpleGraph V}
    (C1 C2 : List V) (hC1 : IsCycleList G C1) (hC2 : IsCycleList G C2)
    (hdisj : Disjoint (listEdges (cycleChain C1)).toFinset (listEdges (cycleChain C2)).toFinset)
    (hcard_sum : (listEdges (cycleChain C1)).toFinset.card + (listEdges (cycleChain C2)).toFinset.card = (efin G).card) :
    HasCycleDecomp G 2 := by
  have hinf : listGraph G (cycleChain C1) ⊓ listGraph G (cycleChain C2) = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro ⟨_, h1⟩ ⟨_, h2⟩
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
  have hGeq : listGraph G (cycleChain C1) ⊔ listGraph G (cycleChain C2) = G := by
    have hsub : efin (listGraph G (cycleChain C1) ⊔ listGraph G (cycleChain C2)) ⊆ efin G :=
      efin_mono (sup_le (listGraph_le _) (listGraph_le _))
    have hcard_eq : (efin (listGraph G (cycleChain C1) ⊔ listGraph G (cycleChain C2))).card = (efin G).card := by
      rw [efin_sup, Finset.card_union_of_disjoint (disjoint_efin_of_inf_bot hinf),
          listGraph_efin hC1.2.2, listGraph_efin hC2.2.2, hcard_sum]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    ext u v
    have := congrArg (fun S => s(u, v) ∈ S) heq
    simpa [mem_efin] using this
  rw [← hGeq]
  exact hasCycleDecomp_union hinf (hasCycleDecomp_single_cycle hC1) (hasCycleDecomp_single_cycle hC2)

private lemma base_case_n78 [Fintype V] (G : SimpleGraph V)
    (hn7 : 7 ≤ Fintype.card V) (hn8 : Fintype.card V ≤ 8)
    (hdeg : ∀ v, deg G v = 2 ∨ deg G v = 4)
    (hatmost1 : ∀ u v, deg G u = 2 → deg G v = 2 → u = v) :
    HasCycleDecomp G 3 := by
  by_cases hex2 : ∃ v, deg G v = 2
  · rcases hex2 with ⟨v, hv2⟩
    have hother4 : ∀ u, u ≠ v → deg G u = 4 := fun u huv =>
      (hdeg u).resolve_left fun h2 => huv (hatmost1 u v h2 hv2)
    rcases Finset.card_eq_two.mp hv2 with ⟨x, y, hxy, hnb_eq⟩
    have hvx : G.Adj v x := mem_nbhd.mp (by rw [hnb_eq]; simp)
    have hvy : G.Adj v y := mem_nbhd.mp (by rw [hnb_eq]; simp)
    have hnb_all : ∀ u, G.Adj v u → u = x ∨ u = y := fun u hu => by
      have : u ∈ ({x, y} : Finset V) := hnb_eq ▸ mem_nbhd.mpr hu; simpa using this
    let W := ({u : V | u ≠ v} : Set V)
    have hWcard : Fintype.card W = Fintype.card V - 1 := by
      change Fintype.card {u : V // u ≠ v} = _; simp [Fintype.card_subtype_compl]
    let x' : W := ⟨x, (adj_ne hvx).symm⟩
    let y' : W := ⟨y, (adj_ne hvy).symm⟩
    let Gsub : SimpleGraph W := G.induce {u : V | u ≠ v}
    have hdeg_sub : ∀ u : W, deg Gsub u = if G.Adj v u.1 then 3 else 4 := by
      intro u
      have hu4 : deg G u.1 = 4 := hother4 u.1 u.2
      have hbij : (nbhd Gsub u).card = ((nbhd G u.1).erase v).card := by
        refine Finset.card_bij (fun (w : W) _ => w.1) ?_ ?_ ?_
        · intro w hw
          have h1 : Gsub.Adj u w := mem_nbhd.mp hw
          exact Finset.mem_erase.mpr ⟨w.2, mem_nbhd.mpr h1⟩
        · intro w1 _ w2 _ h; exact Subtype.ext h
        · intro z hz; rcases Finset.mem_erase.mp hz with ⟨hzv, hzu⟩
          have h1 : G.Adj u.1 z := mem_nbhd.mp hzu
          exact ⟨⟨z, hzv⟩, mem_nbhd.mpr h1, rfl⟩
      unfold deg at hu4 ⊢; rw [hbij]
      by_cases hvu : G.Adj v u.1
      · rw [if_pos hvu, Finset.card_erase_of_mem (mem_nbhd.mpr (adj_symm hvu))]; omega
      · rw [if_neg hvu, Finset.erase_eq_of_notMem (fun h => hvu (adj_symm (mem_nbhd.mp h)))]; exact hu4
    by_cases hxy_adj : G.Adj x y
    · have hore_sub : ∀ a b : W, a ≠ b → ¬ Gsub.Adj a b → Fintype.card W ≤ deg Gsub a + deg Gsub b := by
        intro a b hab hnab
        have ha := hdeg_sub a; have hb := hdeg_sub b
        by_cases hva : G.Adj v a.1 <;> by_cases hvb : G.Adj v b.1
        · exfalso
          rcases hnb_all a.1 hva with h1 | h1 <;> rcases hnb_all b.1 hvb with h2 | h2
          · exact hab (Subtype.ext (h1.trans h2.symm))
          · exact hnab (show G.Adj a.1 b.1 by rw [h1, h2]; exact hxy_adj)
          · exact hnab (show G.Adj a.1 b.1 by rw [h1, h2]; exact adj_symm hxy_adj)
          · exact hab (Subtype.ext (h1.trans h2.symm))
        · rw [if_pos hva] at ha; rw [if_neg hvb] at hb; omega
        · rw [if_neg hva] at ha; rw [if_pos hvb] at hb; omega
        · rw [if_neg hva] at ha; rw [if_neg hvb] at hb; omega
      rcases exists_ham_cycle_of_ore Gsub (by omega) hore_sub with ⟨C', hC', hC'len⟩
      have hC'all : ∀ w : W, w ∈ C' := by
        intro w
        have hcard : C'.toFinset.card = (Finset.univ : Finset W).card := by
          rw [List.toFinset_card_of_nodup hC'.2.1, hC'len, Finset.card_univ]
        have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ C'.toFinset) (by omega)
        exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ w)
      by_cases hxy_in : s(x', y') ∈ listEdges (cycleChain C')
      · rcases cycle_orient_edge hC' hxy_in with ⟨M', hM'len, hM'nd, hM'hd, hM'lt, hM'ch, _, _, hM'mem⟩
        let M := M'.map Subtype.val
        let C := M ++ [v]
        have hM_ne : M ≠ [] := fun h => by
          have h1 := congrArg List.length h
          dsimp only [M] at h1; rw [List.length_map, hM'len] at h1
          simp only [List.length_nil] at h1; have := hC'.1; omega
        have hM_hd : M.head? = some x := by
          simp only [M, List.head?_map, hM'hd]; rfl
        have hM_lt : M.getLast hM_ne = y := by
          have hM'ne : M' ≠ [] := fun h => hM_ne (by dsimp only [M]; rw [h]; rfl)
          have hlt' : M'.getLast hM'ne = y' := by
            rw [List.getLast?_eq_some_getLast hM'ne] at hM'lt; exact Option.some.inj hM'lt
          have := List.getLast_map (f := Subtype.val) (l := M') hM_ne
          rw [hlt'] at this; exact this
        have hM_snoc : M = M.dropLast ++ [y] := by rw [← hM_lt]; exact (List.dropLast_append_getLast hM_ne).symm
        have hM_ch : AdjChain G M := by
          have haux : ∀ Q : List W, AdjChain Gsub Q → AdjChain G (Q.map Subtype.val) := by
            intro Q; induction Q with
            | nil => intro _; trivial
            | cons a t ihQ => cases t with | nil => intro _; trivial | cons b t' => intro hQ; exact ⟨hQ.1, ihQ hQ.2⟩
          exact haux M' hM'ch
        have hC_nd : C.Nodup := by
          rw [List.nodup_append]
          refine ⟨hM'nd.map Subtype.val_injective, List.nodup_singleton v, ?_⟩
          intro a ha b hb; simp only [List.mem_singleton] at hb; rw [hb]
          rcases List.mem_map.mp ha with ⟨u, _, rfl⟩; exact u.2
        have hC_cyc_eq : cycleChain C = M ++ v :: [x] := by
          cases hMeq : M with
          | nil => exact absurd hMeq hM_ne
          | cons a t =>
            have ha : a = x := by rw [hMeq] at hM_hd; exact Option.some.inj hM_hd
            simp [C, hMeq, cycleChain, ha, List.cons_append, List.append_assoc]
        have hCL : IsCycleList G C := ⟨by simp [C, M, hM'len]; have := hC'.1; omega, hC_nd, by
          rw [hC_cyc_eq, hM_snoc, List.append_assoc]
          exact adjChain_append_cons (by rwa [← hM_snoc]) ⟨adj_symm hvy, hvx, trivial⟩⟩
        have hCall : ∀ u : V, u ∈ C := by
          intro u; by_cases huv : u = v
          · subst huv; simp [C]
          · simp only [C, M, List.mem_append, List.mem_map, List.mem_singleton]
            left; exact ⟨⟨u, huv⟩, (hM'mem _).mpr (hC'all ⟨u, huv⟩), rfl⟩
        let K := listGraph G (cycleChain C)
        have hKle : K ≤ G := listGraph_le _
        have hrem_deg : ∀ u, deg (G \ K) u = 0 ∨ deg (G \ K) u = 2 := by
          intro u
          have hsum := deg_sdiff hKle u
          have hKd : deg K u = 2 := by
            change deg (listGraph G (cycleChain C)) u = 2
            rw [deg_listGraph_cycle hCL u, if_pos (hCall u)]
          rcases hdeg u with h | h <;> omega
        have hrem := hasCycleDecomp_deg_le_two_le8 (G \ K) hn8 hrem_deg
        have hunion := hasCycleDecomp_union disjoint_sdiff_self_left.eq_bot hrem (hasCycleDecomp_single_cycle hCL)
        rw [sdiff_sup_cancel hKle] at hunion; exact hunion
      · let C := C'.map Subtype.val
        have hC_ch : AdjChain G (cycleChain C) := by
          have hcyc_map : cycleChain C = (cycleChain C').map Subtype.val := by
            cases C' with | nil => rfl | cons a t => simp [C, cycleChain]
          rw [hcyc_map]
          have haux : ∀ Q : List W, AdjChain Gsub Q → AdjChain G (Q.map Subtype.val) := by
            intro Q; induction Q with
            | nil => intro _; trivial
            | cons a t ihQ => cases t with | nil => intro _; trivial | cons b t' => intro hQ; exact ⟨hQ.1, ihQ hQ.2⟩
          exact haux (cycleChain C') hC'.2.2
        have hCL : IsCycleList G C := ⟨by simpa [C] using hC'.1, hC'.2.1.map Subtype.val_injective, hC_ch⟩
        let K := listGraph G (cycleChain C)
        have hKle : K ≤ G := listGraph_le _
        have hrem_deg : ∀ u, deg (G \ K) u = 0 ∨ deg (G \ K) u = 2 := by
          intro u
          have hsum := deg_sdiff hKle u
          have hKd : deg K u = if u ∈ C then 2 else 0 := deg_listGraph_cycle hCL u
          by_cases huv : u = v
          · subst huv
            have hvnot : u ∉ C := fun h => by rcases List.mem_map.mp h with ⟨w, _, hw⟩; exact w.2 hw
            rw [if_neg hvnot] at hKd; right; omega
          · have huC : u ∈ C := List.mem_map.mpr ⟨⟨u, huv⟩, hC'all ⟨u, huv⟩, rfl⟩
            rw [if_pos huC] at hKd; have := hother4 u huv; right; omega
        have hrem := hasCycleDecomp_deg_le_two_le8 (G \ K) hn8 hrem_deg
        have hunion := hasCycleDecomp_union disjoint_sdiff_self_left.eq_bot hrem (hasCycleDecomp_single_cycle hCL)
        rw [sdiff_sup_cancel hKle] at hunion; exact hunion
    · let G' : SimpleGraph W := Gsub ⊔ edgeGraph x' y'
      have hdisj_e : Gsub ⊓ edgeGraph x' y' = ⊥ := by
        ext a b; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
        intro h1 ⟨_, h2⟩; rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨hax, hby⟩ | ⟨hay, hbx⟩
        · have ha : a.1 = x := congrArg Subtype.val hax
          have hb : b.1 = y := congrArg Subtype.val hby
          exact hxy_adj (ha ▸ hb ▸ h1)
        · have ha : a.1 = y := congrArg Subtype.val hay
          have hb : b.1 = x := congrArg Subtype.val hbx
          exact hxy_adj (adj_symm (ha ▸ hb ▸ h1))
      have hG'_reg : ∀ u : W, deg G' u = 4 := by
        intro u
        rw [deg_sup_of_disj hdisj_e u, hdeg_sub u]
        have hedge_deg : deg (edgeGraph x' y') u = if u = x' ∨ u = y' then 1 else 0 := by
          have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
          by_cases hux : u = x'
          · subst hux; rw [if_pos (Or.inl rfl)]
            have : nbhd (edgeGraph x' y') x' = {y'} := by
              ext w; rw [mem_nbhd, Finset.mem_singleton]
              change (x' ≠ w ∧ s(x', w) = s(x', y')) ↔ w = y'
              constructor
              · rintro ⟨hnw, heq⟩; rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩; rfl; exact absurd h1 hxy'
              · rintro rfl; exact ⟨hxy', rfl⟩
            unfold deg; rw [this, Finset.card_singleton]
          · by_cases huy : u = y'
            · subst huy; rw [if_pos (Or.inr rfl)]
              have : nbhd (edgeGraph x' y') y' = {x'} := by
                ext w; rw [mem_nbhd, Finset.mem_singleton]
                change (y' ≠ w ∧ s(y', w) = s(x', y')) ↔ w = x'
                constructor
                · rintro ⟨hnw, heq⟩; rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨_, rfl⟩; exact absurd h1.symm hxy'; rfl
                · rintro rfl; exact ⟨hxy'.symm, Sym2.eq_swap⟩
              unfold deg; rw [this, Finset.card_singleton]
            · rw [if_neg (by tauto), deg_eq_zero_iff]
              intro w ⟨_, heq⟩; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hux rfl; exact huy rfl
        rw [hedge_deg]
        by_cases hvu : G.Adj v u.1
        · rw [if_pos hvu, if_pos ((hnb_all u.1 hvu).imp Subtype.ext Subtype.ext)]
        · rw [if_neg hvu, if_neg (by rintro (rfl | rfl); exact hvu hvx; exact hvu hvy)]
      rcases exists_ham_cycle_of_ore G' (by omega)
        (fun a b _ _ => by rw [hG'_reg a, hG'_reg b]; omega) with ⟨C', hC', hC'len⟩
      have hC'all : ∀ w : W, w ∈ C' := by
        intro w
        have hcard : C'.toFinset.card = (Finset.univ : Finset W).card := by
          rw [List.toFinset_card_of_nodup hC'.2.1, hC'len, Finset.card_univ]
        have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ C'.toFinset) (by omega)
        exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ w)
      let K' := listGraph G' (cycleChain C')
      have hK'le : K' ≤ G' := listGraph_le _
      have hrem_deg' : ∀ u : W, deg (G' \ K') u = 0 ∨ deg (G' \ K') u = 2 := by
        intro u
        have hsum := deg_sdiff hK'le u
        have hKd : deg K' u = 2 := by
          change deg (listGraph G' (cycleChain C')) u = 2
          rw [deg_listGraph_cycle hC' u, if_pos (hC'all u)]
        have := hG'_reg u; right; omega
      have hrem' := hasCycleDecomp_deg_le_two_le8 (G' \ K') (by omega) hrem_deg'
      have hdec' := hasCycleDecomp_union disjoint_sdiff_self_left.eq_bot hrem' (hasCycleDecomp_single_cycle hC')
      rw [sdiff_sup_cancel hK'le] at hdec'
      exact hasCycleDecomp_of_subdiv hvx hvy hxy hxy_adj hnb_all hdec'
  · push Not at hex2
    have h4 : ∀ v, deg G v = 4 := fun v => (hdeg v).resolve_left (hex2 v)
    rcases exists_ham_cycle_of_ore G (by omega) (fun a b _ _ => by rw [h4 a, h4 b]; omega) with ⟨C, hC, hClen⟩
    have hCall : ∀ v, v ∈ C := by
      intro v
      have hcard : C.toFinset.card = (Finset.univ : Finset V).card := by
        rw [List.toFinset_card_of_nodup hC.2.1, hClen, Finset.card_univ]
      have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ C.toFinset) (by omega)
      exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ v)
    let K := listGraph G (cycleChain C)
    have hKle : K ≤ G := listGraph_le _
    have hrem_deg : ∀ v, deg (G \ K) v = 0 ∨ deg (G \ K) v = 2 := by
      intro v
      have hsum := deg_sdiff hKle v
      have hKd : deg K v = 2 := by
        change deg (listGraph G (cycleChain C)) v = 2
        rw [deg_listGraph_cycle hC v, if_pos (hCall v)]
      have := h4 v; right; omega
    have hrem := hasCycleDecomp_deg_le_two_le8 (G \ K) hn8 hrem_deg
    have hunion := hasCycleDecomp_union disjoint_sdiff_self_left.eq_bot hrem (hasCycleDecomp_single_cycle hC)
    rw [sdiff_sup_cancel hKle] at hunion; exact hunion

private lemma base_case_n5 [Fintype V] (G : SimpleGraph V)
    (hn5' : Fintype.card V = 5)
    (hdeg : ∀ v, deg G v = 2 ∨ deg G v = 4)
    (hatmost1 : ∀ u v, deg G u = 2 → deg G v = 2 → u = v) :
    HasCycleDecomp G 2 := by
  have h4 : ∀ v, deg G v = 4 := by
    intro v; rcases hdeg v with hv2 | hv4
    · exfalso
      have hother : ∀ u, u ≠ v → deg G u = 4 := fun u huv =>
        (hdeg u).resolve_left fun h2 => huv (hatmost1 u v h2 hv2)
      have hall_adj : ∀ u, u ≠ v → G.Adj u v := by
        intro u huv
        have hsub : nbhd G u ⊆ Finset.univ.erase u := fun w hw =>
          Finset.mem_erase.mpr ⟨(adj_ne (mem_nbhd.mp hw)).symm, Finset.mem_univ w⟩
        have hcard : (nbhd G u).card = (Finset.univ.erase u).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn5']
          exact hother u huv
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact mem_nbhd.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
      have hsub : Finset.univ.erase v ⊆ nbhd G v := fun u hu =>
        mem_nbhd.mpr (adj_symm (hall_adj u (Finset.mem_erase.mp hu).1))
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn5'] at this
      unfold deg at hv2; omega
    · exact hv4
  have hcomp : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have hsub : nbhd G u ⊆ Finset.univ.erase u := fun w hw =>
      Finset.mem_erase.mpr ⟨(adj_ne (mem_nbhd.mp hw)).symm, Finset.mem_univ w⟩
    have hcard : (nbhd G u).card = (Finset.univ.erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn5']; exact h4 u
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact mem_nbhd.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
  have hE10 : (efin G).card = 10 := by
    have hsum := sum_deg_eq_two_mul_efin G
    have : ∑ v : V, deg G v = 20 := by
      rw [Finset.sum_congr rfl (fun v _ => h4 v)]; simp [hn5']
    omega
  let L := (Finset.univ : Finset V).toList
  have hLlen : L.length = 5 := by simp [L, hn5']
  have hLnd : L.Nodup := Finset.nodup_toList _
  match hLeq : L with
  | [v0, v1, v2, v3, v4] =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, ← ne_eq, List.nodup_nil, and_true] at hLnd
    rcases hLnd with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
    let C1 := [v0, v1, v2, v3, v4]
    let C2 := [v0, v2, v4, v1, v3]
    have hC1 : IsCycleList G C1 := ⟨by simp [C1], by simp [C1, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34],
      ⟨hcomp _ _ h01, hcomp _ _ h12, hcomp _ _ h23, hcomp _ _ h34, hcomp _ _ h04.symm, trivial⟩⟩
    have hC2 : IsCycleList G C2 := ⟨by simp [C2], by
      simp [C2, h02, h04, h01, h03, h24, h12.symm, h23, h14.symm, h34.symm, h13],
      ⟨hcomp _ _ h02, hcomp _ _ h24, hcomp _ _ h14.symm, hcomp _ _ h13, hcomp _ _ h03.symm, trivial⟩⟩
    have hdisj : Disjoint (listEdges (cycleChain C1)).toFinset (listEdges (cycleChain C2)).toFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      simp only [C1, C2, cycleChain, List.cons_append, List.nil_append, listEdges, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
      rcases he1 with rfl | rfl | rfl | rfl | rfl <;> rcases he2 with h | h | h | h | h <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact h01 h1 | exact h01 h1.symm | exact h01 h2 | exact h01 h2.symm
                | exact h02 h1 | exact h02 h1.symm | exact h02 h2 | exact h02 h2.symm
                | exact h03 h1 | exact h03 h1.symm | exact h03 h2 | exact h03 h2.symm
                | exact h04 h1 | exact h04 h1.symm | exact h04 h2 | exact h04 h2.symm
                | exact h12 h1 | exact h12 h1.symm | exact h12 h2 | exact h12 h2.symm
                | exact h13 h1 | exact h13 h1.symm | exact h13 h2 | exact h13 h2.symm
                | exact h14 h1 | exact h14 h1.symm | exact h14 h2 | exact h14 h2.symm
                | exact h23 h1 | exact h23 h1.symm | exact h23 h2 | exact h23 h2.symm
                | exact h24 h1 | exact h24 h1.symm | exact h24 h2 | exact h24 h2.symm
                | exact h34 h1 | exact h34 h1.symm | exact h34 h2)
    have hc1 : (listEdges (cycleChain C1)).toFinset.card = 5 := by
      rw [List.toFinset_card_of_nodup (nodup_cycleEdges hC1.1 hC1.2.1), length_listEdges]; rfl
    have hc2 : (listEdges (cycleChain C2)).toFinset.card = 5 := by
      rw [List.toFinset_card_of_nodup (nodup_cycleEdges hC2.1 hC2.2.1), length_listEdges]; rfl
    exact hasCycleDecomp_two_cycles C1 C2 hC1 hC2 hdisj (by omega)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hLlen

private lemma base_case_n6_deg2 [Fintype V] (G : SimpleGraph V)
    (hn6' : Fintype.card V = 6)
    (hdeg : ∀ v, deg G v = 2 ∨ deg G v = 4)
    (hatmost1 : ∀ u v, deg G u = 2 → deg G v = 2 → u = v)
    (v : V) (hv2 : deg G v = 2) :
    HasCycleDecomp G 2 := by
  have hother4 : ∀ u, u ≠ v → deg G u = 4 := fun u huv =>
    (hdeg u).resolve_left fun h2 => huv (hatmost1 u v h2 hv2)
  rcases Finset.card_eq_two.mp hv2 with ⟨x, y, hxy, hnb_eq⟩
  have hvx : G.Adj v x := mem_nbhd.mp (by rw [hnb_eq]; simp)
  have hvy : G.Adj v y := mem_nbhd.mp (by rw [hnb_eq]; simp)
  have hxv : x ≠ v := (adj_ne hvx).symm
  have hyv : y ≠ v := (adj_ne hvy).symm
  let rest := (Finset.univ : Finset V) \ {v, x, y}
  have hrest_card : rest.card = 3 := by
    have hsub : ({v, x, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have h3 : ({v, x, y} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]; simp [hxv.symm, hyv.symm]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hn6', h3]
  have hE11 : (efin G).card = 11 := by
    have hsum := sum_deg_eq_two_mul_efin G
    have : ∑ u : V, deg G u = 22 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv2,
          Finset.sum_congr rfl (fun u hu => hother4 u (Finset.mem_erase.mp hu).1)]
      simp [Finset.card_erase_of_mem, hn6']
    omega
  have hrest_adj : ∀ w ∈ rest, ∀ u : V, u ≠ w → u ≠ v → G.Adj w u := by
    intro w hw u huw huv
    simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or, ← ne_eq] at hw
    have hnv : ¬ G.Adj w v := fun h => by
      have : w ∈ ({x, y} : Finset V) := hnb_eq ▸ mem_nbhd.mpr (adj_symm h)
      simp at this; tauto
    have hsub : nbhd G w ⊆ (Finset.univ.erase w).erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨fun hzv => hnv (hzv ▸ mem_nbhd.mp hz),
        Finset.mem_erase.mpr ⟨(adj_ne (mem_nbhd.mp hz)).symm, Finset.mem_univ z⟩⟩
    have hcard : (nbhd G w).card = ((Finset.univ.erase w).erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hn6']
      exact hother4 w hw.1
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact mem_nbhd.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨huv, Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩⟩)
  rcases Finset.card_eq_three.mp hrest_card with ⟨a, b, c, hab, hac, hbc, hrest_eq⟩
  have ha_in : a ∈ rest := by rw [hrest_eq]; simp
  have hb_in : b ∈ rest := by rw [hrest_eq]; simp
  have hc_in : c ∈ rest := by rw [hrest_eq]; simp
  have hsep : ∀ w ∈ rest, w ≠ v ∧ w ≠ x ∧ w ≠ y := fun w hw => by
    simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hw; exact ⟨hw.1, hw.2.1, hw.2.2⟩
  rcases hsep a ha_in with ⟨hav, hax, hay⟩
  rcases hsep b hb_in with ⟨hbv, hbx, hby⟩
  rcases hsep c hc_in with ⟨hcv, hcx, hcy⟩
  let C1 := [a, x, b, y, c]
  let C2 := [a, b, c, x, v, y]
  have hC1 : IsCycleList G C1 := ⟨by simp [C1],
    by simp [C1, hax, hab, hay, hac, hbx.symm, hxy, hcx.symm, hby, hbc, hcy.symm],
    ⟨hrest_adj a ha_in x hax.symm hxv, adj_symm (hrest_adj b hb_in x hbx.symm hxv),
     hrest_adj b hb_in y hby.symm hyv, adj_symm (hrest_adj c hc_in y hcy.symm hyv),
     hrest_adj c hc_in a hac hav, trivial⟩⟩
  have hC2 : IsCycleList G C2 := ⟨by simp [C2],
    by simp [C2, hab, hac, hax, hav, hay, hbc, hbx, hbv, hby, hcx, hcv, hcy, hxv, hxy, hyv.symm],
    ⟨hrest_adj a ha_in b hab.symm hbv, hrest_adj b hb_in c hbc.symm hcv,
     hrest_adj c hc_in x hcx.symm hxv, adj_symm hvx, hvy,
     adj_symm (hrest_adj a ha_in y hay.symm hyv), trivial⟩⟩
  have hdisj : Disjoint (listEdges (cycleChain C1)).toFinset (listEdges (cycleChain C2)).toFinset := by
    rw [Finset.disjoint_left]; intro e he1 he2
    simp only [C1, C2, cycleChain, List.cons_append, List.nil_append, listEdges, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
    rcases he1 with rfl | rfl | rfl | rfl | rfl <;> rcases he2 with h | h | h | h | h | h <;>
      (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact hab h1 | exact hab h1.symm | exact hab h2 | exact hab h2.symm
              | exact hac h1 | exact hac h1.symm | exact hac h2 | exact hac h2.symm
              | exact hbc h1 | exact hbc h1.symm | exact hbc h2 | exact hbc h2.symm
              | exact hax h1 | exact hax h1.symm | exact hax h2 | exact hax h2.symm
              | exact hay h1 | exact hay h1.symm | exact hay h2 | exact hay h2.symm
              | exact hav h1 | exact hav h1.symm | exact hav h2 | exact hav h2.symm
              | exact hbx h1 | exact hbx h1.symm | exact hbx h2 | exact hbx h2.symm
              | exact hby h1 | exact hby h1.symm | exact hby h2 | exact hby h2.symm
              | exact hbv h1 | exact hbv h1.symm | exact hbv h2 | exact hbv h2.symm
              | exact hcx h1 | exact hcx h1.symm | exact hcx h2 | exact hcx h2.symm
              | exact hcy h1 | exact hcy h1.symm | exact hcy h2 | exact hcy h2.symm
              | exact hcv h1 | exact hcv h1.symm | exact hcv h2 | exact hcv h2.symm
              | exact hxy h1 | exact hxy h1.symm | exact hxy h2)
  have hc1 : (listEdges (cycleChain C1)).toFinset.card = 5 := by
    rw [List.toFinset_card_of_nodup (nodup_cycleEdges hC1.1 hC1.2.1), length_listEdges]; rfl
  have hc2 : (listEdges (cycleChain C2)).toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup (nodup_cycleEdges hC2.1 hC2.2.1), length_listEdges]; rfl
  exact hasCycleDecomp_two_cycles C1 C2 hC1 hC2 hdisj (by omega)

private lemma base_case_n6_reg4 [Fintype V] (G : SimpleGraph V)
    (hn6' : Fintype.card V = 6)
    (h4 : ∀ v, deg G v = 4) :
    HasCycleDecomp G 2 := by
  have hE12 : (efin G).card = 12 := by
    have hsum := sum_deg_eq_two_mul_efin G
    have : ∑ v : V, deg G v = 24 := by rw [Finset.sum_congr rfl (fun v _ => h4 v)]; simp [hn6']
    omega
  have hex_opp : ∀ u : V, ∃! w : V, w ≠ u ∧ ¬ G.Adj u w := by
    intro u
    let nonN := (Finset.univ.erase u) \ nbhd G u
    have hsub : nbhd G u ⊆ Finset.univ.erase u := fun w hw =>
      Finset.mem_erase.mpr ⟨(adj_ne (mem_nbhd.mp hw)).symm, Finset.mem_univ w⟩
    have hcard : nonN.card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, hn6']; unfold deg at h4; have := h4 u; omega
    rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
    refine ⟨w, ?_, ?_⟩
    · have : w ∈ nonN := by rw [hw]; simp
      simp only [nonN, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, mem_nbhd] at this
      exact this
    · intro z hz
      have : z ∈ nonN := by
        simp only [nonN, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, mem_nbhd]
        exact hz
      rw [hw, Finset.mem_singleton] at this; exact this
  have hopp_adj : ∀ u v : V, v ≠ u → ¬ G.Adj u v → ∀ w : V, w ≠ u → w ≠ v → G.Adj u w := by
    intro u v hvu hnuv w hwu hwv
    rcases hex_opp u with ⟨z, _, huz⟩
    by_contra hnuw
    exact hwv ((huz w ⟨hwu, hnuw⟩).trans (huz v ⟨hvu, hnuv⟩).symm)
  rcases Finset.card_pos.mp (by rw [Finset.card_univ]; omega : 0 < (Finset.univ : Finset V).card) with ⟨a1, _⟩
  rcases hex_opp a1 with ⟨b1, ⟨hb1a1, hna1b1⟩, huniq_a1⟩
  have hne2 : ((Finset.univ : Finset V) \ {a1, b1}).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn6', Finset.card_pair hb1a1.symm]; omega
  rcases hne2 with ⟨a2, ha2⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ha2
  rcases ha2 with ⟨ha2a1, ha2b1⟩
  rcases hex_opp a2 with ⟨b2, ⟨hb2a2, hna2b2⟩, huniq_a2⟩
  have hb2a1 : b2 ≠ a1 := fun h => ha2b1 (huniq_a1 a2 ⟨ha2a1, fun hadj => hna2b2 (h.symm ▸ adj_symm hadj)⟩)
  have hb2b1 : b2 ≠ b1 := fun h => by
    rcases hex_opp b1 with ⟨w, _, huniq_b1⟩
    exact ha2a1 ((huniq_b1 a2 ⟨ha2b1, fun h' => hna2b2 (h.symm ▸ adj_symm h')⟩).trans
      (huniq_b1 a1 ⟨hb1a1.symm, fun h' => hna1b1 (adj_symm h')⟩).symm)
  have hne3 : ((Finset.univ : Finset V) \ {a1, b1, a2, b2}).Nonempty := by
    apply Finset.card_pos.mp
    have h4c : ({a1, b1, a2, b2} : Finset V).card ≤ 4 := by
      calc ({a1, b1, a2, b2} : Finset V).card ≤ ({b1, a2, b2} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a2, b2} : Finset V).card + 2 := by have := Finset.card_insert_le b1 {a2, b2}; omega
        _ ≤ 4 := by have := Finset.card_le_two (a := a2) (b := b2); omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn6']; omega
  rcases hne3 with ⟨a3, ha3⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ha3
  rcases ha3 with ⟨ha3a1, ha3b1, ha3a2, ha3b2⟩
  rcases hex_opp a3 with ⟨b3, ⟨hb3a3, hna3b3⟩, _⟩
  have hb3a1 : b3 ≠ a1 := fun h => ha3b1 (huniq_a1 a3 ⟨ha3a1, fun hadj => hna3b3 (h.symm ▸ adj_symm hadj)⟩)
  have hb3b1 : b3 ≠ b1 := fun h => by
    rcases hex_opp b1 with ⟨w, _, huniq_b1⟩
    exact ha3a1 ((huniq_b1 a3 ⟨ha3b1, fun h' => hna3b3 (h.symm ▸ adj_symm h')⟩).trans
      (huniq_b1 a1 ⟨hb1a1.symm, fun h' => hna1b1 (adj_symm h')⟩).symm)
  have hb3a2 : b3 ≠ a2 := fun h => ha3b2 (huniq_a2 a3 ⟨ha3a2, fun hadj => hna3b3 (h.symm ▸ adj_symm hadj)⟩)
  have hb3b2 : b3 ≠ b2 := fun h => by
    rcases hex_opp b2 with ⟨w, _, huniq_b2⟩
    exact ha3a2 ((huniq_b2 a3 ⟨ha3b2, fun h' => hna3b3 (h.symm ▸ adj_symm h')⟩).trans
      (huniq_b2 a2 ⟨hb2a2.symm, fun h' => hna2b2 (adj_symm h')⟩).symm)
  have hnb1a1 : ¬ G.Adj b1 a1 := fun h => hna1b1 (adj_symm h)
  have hnb2a2 : ¬ G.Adj b2 a2 := fun h => hna2b2 (adj_symm h)
  have hnb3a3 : ¬ G.Adj b3 a3 := fun h => hna3b3 (adj_symm h)
  let C1 := [a1, a2, b3, b1, a3, b2]
  let C2 := [a1, a3, a2, b1, b2, b3]
  have hC1 : IsCycleList G C1 := ⟨by simp [C1], by
    simp [C1, ha2a1.symm, hb3a1.symm, hb1a1.symm, ha3a1.symm, hb2a1.symm,
      hb3a2.symm, ha2b1, ha3a2.symm, hb2a2.symm, hb3b1, hb3a3, hb3b2, ha3b1.symm, hb2b1.symm, ha3b2],
    ⟨hopp_adj a1 b1 hb1a1 hna1b1 a2 ha2a1 ha2b1,
     hopp_adj a2 b2 hb2a2 hna2b2 b3 hb3a2 hb3b2,
     hopp_adj b3 a3 hb3a3.symm hnb3a3 b1 hb3b1.symm ha3b1.symm,
     hopp_adj b1 a1 hb1a1.symm hnb1a1 a3 ha3b1 ha3a1,
     hopp_adj a3 b3 hb3a3 hna3b3 b2 ha3b2.symm hb3b2.symm,
     hopp_adj b2 a2 hb2a2.symm hnb2a2 a1 hb2a1.symm ha2a1.symm,
     trivial⟩⟩
  have hC2 : IsCycleList G C2 := ⟨by simp [C2], by
    simp [C2, ha3a1.symm, ha2a1.symm, hb1a1.symm, hb2a1.symm, hb3a1.symm,
      ha3a2, ha3b1, ha3b2, hb3a3.symm, ha2b1, hb2a2.symm, hb3a2.symm, hb2b1.symm, hb3b1.symm, hb3b2.symm],
    ⟨hopp_adj a1 b1 hb1a1 hna1b1 a3 ha3a1 ha3b1,
     hopp_adj a3 b3 hb3a3 hna3b3 a2 ha3a2.symm hb3a2.symm,
     hopp_adj a2 b2 hb2a2 hna2b2 b1 ha2b1.symm hb2b1.symm,
     hopp_adj b1 a1 hb1a1.symm hnb1a1 b2 hb2b1 hb2a1,
     hopp_adj b2 a2 hb2a2.symm hnb2a2 b3 hb3b2 hb3a2,
     hopp_adj b3 a3 hb3a3.symm hnb3a3 a1 hb3a1.symm ha3a1.symm,
     trivial⟩⟩
  have hdisj : Disjoint (listEdges (cycleChain C1)).toFinset (listEdges (cycleChain C2)).toFinset := by
    rw [Finset.disjoint_left]; intro e he1 he2
    simp only [C1, C2, cycleChain, List.cons_append, List.nil_append, listEdges, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
    rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases he2 with h | h | h | h | h | h <;>
      (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact hb1a1 h1 | exact hb1a1 h1.symm | exact hb1a1 h2 | exact hb1a1 h2.symm
              | exact ha2a1 h1 | exact ha2a1 h1.symm | exact ha2a1 h2 | exact ha2a1 h2.symm
              | exact ha2b1 h1 | exact ha2b1 h1.symm | exact ha2b1 h2 | exact ha2b1 h2.symm
              | exact hb2a2 h1 | exact hb2a2 h1.symm | exact hb2a2 h2 | exact hb2a2 h2.symm
              | exact hb2a1 h1 | exact hb2a1 h1.symm | exact hb2a1 h2 | exact hb2a1 h2.symm
              | exact hb2b1 h1 | exact hb2b1 h1.symm | exact hb2b1 h2 | exact hb2b1 h2.symm
              | exact ha3a1 h1 | exact ha3a1 h1.symm | exact ha3a1 h2 | exact ha3a1 h2.symm
              | exact ha3b1 h1 | exact ha3b1 h1.symm | exact ha3b1 h2 | exact ha3b1 h2.symm
              | exact ha3a2 h1 | exact ha3a2 h1.symm | exact ha3a2 h2 | exact ha3a2 h2.symm
              | exact ha3b2 h1 | exact ha3b2 h1.symm | exact ha3b2 h2 | exact ha3b2 h2.symm
              | exact hb3a3 h1 | exact hb3a3 h1.symm | exact hb3a3 h2 | exact hb3a3 h2.symm
              | exact hb3a1 h1 | exact hb3a1 h1.symm | exact hb3a1 h2 | exact hb3a1 h2.symm
              | exact hb3b1 h1 | exact hb3b1 h1.symm | exact hb3b1 h2 | exact hb3b1 h2.symm
              | exact hb3a2 h1 | exact hb3a2 h1.symm | exact hb3a2 h2 | exact hb3a2 h2.symm
              | exact hb3b2 h1 | exact hb3b2 h1.symm)
  have hc1 : (listEdges (cycleChain C1)).toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup (nodup_cycleEdges hC1.1 hC1.2.1), length_listEdges]; rfl
  have hc2 : (listEdges (cycleChain C2)).toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup (nodup_cycleEdges hC2.1 hC2.2.1), length_listEdges]; rfl
  exact hasCycleDecomp_two_cycles C1 C2 hC1 hC2 hdisj (by omega)

/-- Explicit base cases `5 ≤ n ≤ 8` with degrees in `{2, 4}` and at most one vertex of degree `2`. -/
private lemma base_cases_le8 [Fintype V] (G : SimpleGraph V)
    (hn5 : 5 ≤ Fintype.card V) (hn8 : Fintype.card V ≤ 8)
    (hdeg : ∀ v, deg G v = 2 ∨ deg G v = 4)
    (hatmost1 : ∀ u v, deg G u = 2 → deg G v = 2 → u = v) :
    HasCycleDecomp G ((Fintype.card V - 1) / 2) := by
  by_cases h7 : 7 ≤ Fintype.card V
  · exact hasCycleDecomp_mono_k (base_case_n78 G h7 hn8 hdeg hatmost1) (by omega)
  · suffices HasCycleDecomp G 2 from hasCycleDecomp_mono_k this (by omega)
    have hn56 : Fintype.card V = 5 ∨ Fintype.card V = 6 := by omega
    rcases hn56 with hn5' | hn6'
    · exact base_case_n5 G hn5' hdeg hatmost1
    · by_cases hex2 : ∃ v, deg G v = 2
      · rcases hex2 with ⟨v, hv2⟩
        exact base_case_n6_deg2 G hn6' hdeg hatmost1 v hv2
      · push Not at hex2
        exact base_case_n6_reg4 G hn6' (fun v => (hdeg v).resolve_left (hex2 v))

end OreAndBaseCases

/-! ## Section 4: `K₄`-Subdivisions and Dirac's 1952 Theorem (`|E| ≥ 2n - 2 ⇒ K₄`-subdivision) -/

section DiracK4

variable {V : Type*}

/-- A `K₄`-subdivision in `G`: 4 branch vertices and 6 internally disjoint paths (`M_ij`). -/
private structure K4Subdiv (G : SimpleGraph V) where
  x1 : V
  x2 : V
  x3 : V
  x4 : V
  M12 : List V
  M13 : List V
  M14 : List V
  M23 : List V
  M24 : List V
  M34 : List V
  p12 : AdjChain G (x1 :: M12 ++ [x2])
  p13 : AdjChain G (x1 :: M13 ++ [x3])
  p14 : AdjChain G (x1 :: M14 ++ [x4])
  p23 : AdjChain G (x2 :: M23 ++ [x3])
  p24 : AdjChain G (x2 :: M24 ++ [x4])
  p34 : AdjChain G (x3 :: M34 ++ [x4])
  hall_nodup : (x1 :: x2 :: x3 :: x4 :: (M12 ++ M13 ++ M14 ++ M23 ++ M24 ++ M34)).Nodup

private lemma adjChain_map {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : W → V) (hmap : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) :
    ∀ {L : List W}, AdjChain H L → AdjChain G (L.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: _, ⟨hab, hrest⟩ => ⟨hmap a b hab, adjChain_map f hmap hrest⟩

private def k4Subdiv_map {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : W ↪ V) (hmap : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) (K : K4Subdiv H) :
    K4Subdiv G where
  x1 := f K.x1; x2 := f K.x2; x3 := f K.x3; x4 := f K.x4
  M12 := K.M12.map f; M13 := K.M13.map f; M14 := K.M14.map f
  M23 := K.M23.map f; M24 := K.M24.map f; M34 := K.M34.map f
  p12 := by simpa using adjChain_map f hmap K.p12
  p13 := by simpa using adjChain_map f hmap K.p13
  p14 := by simpa using adjChain_map f hmap K.p14
  p23 := by simpa using adjChain_map f hmap K.p23
  p24 := by simpa using adjChain_map f hmap K.p24
  p34 := by simpa using adjChain_map f hmap K.p34
  hall_nodup := by simpa using K.hall_nodup.map f.injective

private def k4Subdiv_swap12 {G : SimpleGraph V} (K : K4Subdiv G) : K4Subdiv G where
  x1 := K.x2; x2 := K.x1; x3 := K.x3; x4 := K.x4
  M12 := K.M12.reverse; M13 := K.M23; M14 := K.M24
  M23 := K.M13; M24 := K.M14; M34 := K.M34
  p12 := by have := adjChain_reverse K.p12; simpa [List.reverse_append] using this
  p13 := K.p23; p14 := K.p24; p23 := K.p13; p24 := K.p14; p34 := K.p34
  hall_nodup := by
    have hnd := K.hall_nodup
    have hperm : (K.x2 :: K.x1 :: K.x3 :: K.x4 ::
        (K.M12.reverse ++ K.M23 ++ K.M24 ++ K.M13 ++ K.M14 ++ K.M34)).Perm
        (K.x1 :: K.x2 :: K.x3 :: K.x4 ::
        (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)) := by
      have h1 : (K.x2 :: K.x1 :: K.x3 :: K.x4 ::
          (K.M12.reverse ++ K.M23 ++ K.M24 ++ K.M13 ++ K.M14 ++ K.M34)).Perm
          (K.x1 :: K.x2 :: K.x3 :: K.x4 ::
          (K.M12.reverse ++ K.M23 ++ K.M24 ++ K.M13 ++ K.M14 ++ K.M34)) := List.Perm.swap _ _ _
      refine h1.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))))
      have hrev := List.reverse_perm K.M12
      simp only [List.append_assoc]
      refine hrev.append ?_
      have hcomm : (K.M23 ++ (K.M24 ++ (K.M13 ++ (K.M14 ++ K.M34)))).Perm
          (K.M13 ++ (K.M14 ++ (K.M23 ++ (K.M24 ++ K.M34)))) := by
        have hA : (K.M23 ++ K.M24 ++ (K.M13 ++ K.M14)).Perm (K.M13 ++ K.M14 ++ (K.M23 ++ K.M24)) :=
          List.perm_append_comm
        simpa [List.append_assoc] using hA.append_right K.M34
      exact hcomm
    exact hperm.nodup_iff.mpr hnd

private def k4Subdiv_swap13 {G : SimpleGraph V} (K : K4Subdiv G) : K4Subdiv G where
  x1 := K.x3; x2 := K.x2; x3 := K.x1; x4 := K.x4
  M12 := K.M23.reverse; M13 := K.M13.reverse; M14 := K.M34
  M23 := K.M12.reverse; M24 := K.M24; M34 := K.M14
  p12 := by have := adjChain_reverse K.p23; simpa [List.reverse_append] using this
  p13 := by have := adjChain_reverse K.p13; simpa [List.reverse_append] using this
  p14 := K.p34
  p23 := by have := adjChain_reverse K.p12; simpa [List.reverse_append] using this
  p24 := K.p24; p34 := K.p14
  hall_nodup := by
    have hnd := K.hall_nodup
    have hperm : (K.x3 :: K.x2 :: K.x1 :: K.x4 ::
        (K.M23.reverse ++ K.M13.reverse ++ K.M34 ++ K.M12.reverse ++ K.M24 ++ K.M14)).Perm
        (K.x1 :: K.x2 :: K.x3 :: K.x4 ::
        (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)) := by
      have hhead : ([K.x3, K.x2, K.x1, K.x4] : List V).Perm [K.x1, K.x2, K.x3, K.x4] := by
        rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; omega
      have hbody : (K.M23.reverse ++ K.M13.reverse ++ K.M34 ++ K.M12.reverse ++ K.M24 ++ K.M14).Perm
          (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34) := by
        rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.count_reverse]; omega
      simpa [List.cons_append] using hhead.append hbody
    exact hperm.nodup_iff.mpr hnd

private def k4Subdiv_swap14 {G : SimpleGraph V} (K : K4Subdiv G) : K4Subdiv G where
  x1 := K.x4; x2 := K.x2; x3 := K.x3; x4 := K.x1
  M12 := K.M24.reverse; M13 := K.M34.reverse; M14 := K.M14.reverse
  M23 := K.M23; M24 := K.M12.reverse; M34 := K.M13.reverse
  p12 := by have := adjChain_reverse K.p24; simpa [List.reverse_append] using this
  p13 := by have := adjChain_reverse K.p34; simpa [List.reverse_append] using this
  p14 := by have := adjChain_reverse K.p14; simpa [List.reverse_append] using this
  p23 := K.p23
  p24 := by have := adjChain_reverse K.p12; simpa [List.reverse_append] using this
  p34 := by have := adjChain_reverse K.p13; simpa [List.reverse_append] using this
  hall_nodup := by
    have hnd := K.hall_nodup
    have hperm : (K.x4 :: K.x2 :: K.x3 :: K.x1 ::
        (K.M24.reverse ++ K.M34.reverse ++ K.M14.reverse ++ K.M23 ++ K.M12.reverse ++ K.M13.reverse)).Perm
        (K.x1 :: K.x2 :: K.x3 :: K.x4 ::
        (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)) := by
      have hhead : ([K.x4, K.x2, K.x3, K.x1] : List V).Perm [K.x1, K.x2, K.x3, K.x4] := by
        rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; omega
      have hbody : (K.M24.reverse ++ K.M34.reverse ++ K.M14.reverse ++ K.M23 ++ K.M12.reverse ++ K.M13.reverse).Perm
          (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34) := by
        rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.count_reverse]; omega
      simpa [List.cons_append] using hhead.append hbody
    exact hperm.nodup_iff.mpr hnd

/-- Helper: lift an `AdjChain` in `H ⊔ edgeGraph a b` across subdividing `ab` by a fresh vertex `v`. -/
private lemma adjChain_splice_subdiv {H G : SimpleGraph V} {v a b : V}
    (hva : G.Adj v a) (hvb : G.Adj v b)
    (hsub : ∀ u w, H.Adj u w → G.Adj u w ∨ s(u, w) = s(a, b))
    {x y : V} {M : List V} (hch : AdjChain H (x :: M ++ [y])) (hnd : (x :: M ++ [y]).Nodup)
    (hvnot : v ∉ x :: M ++ [y]) :
    ∃ M' : List V, AdjChain G (x :: M' ++ [y]) ∧ (x :: M' ++ [y]).Nodup ∧
      ∀ w ∈ M', w ∈ M ∨ w = v := by
  -- Induction on M: split at the unique occurrence of edge s(a, b) if any
  have haux : ∀ L : List V, AdjChain H L → L.Nodup → v ∉ L → L ≠ [] →
      ∃ L' : List V, AdjChain G L' ∧ L'.Nodup ∧ L'.head? = L.head? ∧ L'.getLast? = L.getLast? ∧
        (∀ w ∈ L', w ∈ L ∨ w = v) ∧
        (s(a, b) ∉ listEdges L → L' = L) := by
    intro L
    induction L with
    | nil => intro _ _ _ h; exact absurd rfl h
    | cons p t ih =>
      cases t with
      | nil =>
        intro _ hndL _ _
        exact ⟨[p], trivial, hndL, rfl, rfl, fun w hw => Or.inl hw, fun _ => rfl⟩
      | cons q t' =>
        intro hchL hndL hvL _
        have hnd_p := List.nodup_cons.mp hndL
        have hv_tail : v ∉ q :: t' := fun h => hvL (List.mem_cons_of_mem p h)
        rcases ih hchL.2 hnd_p.2 hv_tail (List.cons_ne_nil _ _) with
          ⟨L', hL'ch, hL'nd, hL'hd, hL'lt, hL'mem, hL'eq⟩
        rcases hsub p q hchL.1 with hpqG | hpq_ab
        · refine ⟨p :: L', ?_, ?_, rfl, ?_, ?_, ?_⟩
          · cases hL' : L' with
            | nil => rw [hL'] at hL'hd; simp at hL'hd
            | cons q' r => rw [hL'] at hL'hd; simp at hL'hd; subst hL'hd; exact ⟨hpqG, by rwa [← hL']⟩
          · rw [List.nodup_cons]
            refine ⟨?_, hL'nd⟩
            intro hpL'
            rcases hL'mem p hpL' with h1 | rfl
            · exact hnd_p.1 h1
            · exact hvL (by simp)
          · cases hL' : L' with
            | nil => rw [hL'] at hL'hd; simp at hL'hd
            | cons q' r => rw [hL'] at hL'lt; simpa using hL'lt
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact Or.inl (by simp)
            · exact (hL'mem w hw').imp (List.mem_cons_of_mem p) id
          · intro hno
            have hno_t : s(a, b) ∉ listEdges (q :: t') := fun h => hno (by simp [listEdges, h])
            rw [hL'eq hno_t]
        · -- s(p, q) = s(a, b), so s(a, b) ∉ listEdges (q :: t') by Nodup!
          have hno_t : s(a, b) ∉ listEdges (q :: t') := by
            intro hmem
            have hnd_e := nodup_listEdges hndL
            simp only [listEdges, List.nodup_cons] at hnd_e
            exact hnd_e.1 (hpq_ab.symm ▸ hmem)
          have hL'is : L' = q :: t' := hL'eq hno_t
          rw [Sym2.eq_iff] at hpq_ab
          have hpv : G.Adj p v := by rcases hpq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact adj_symm hva; exact adj_symm hvb
          have hvq : G.Adj v q := by rcases hpq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvb; exact hva
          refine ⟨p :: v :: q :: t', ⟨hpv, hvq, hL'is ▸ hL'ch⟩, ?_, rfl, by simp, ?_, ?_⟩
          · rw [List.nodup_cons, List.nodup_cons]
            have hpv_ne : p ≠ v := fun h => hvL (by simp [h])
            exact ⟨by simp [hpv_ne, hnd_p.1], hv_tail, hnd_p.2⟩
          · intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | rfl | hw'
            · exact Or.inl (by simp)
            · exact Or.inr rfl
            · exact Or.inl (List.mem_cons_of_mem p (List.mem_cons.mpr hw'))
          · intro hno; exfalso; apply hno
            simp only [listEdges, List.mem_cons]
            left; rcases hpq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Sym2.eq_swap
  rcases haux (x :: M ++ [y]) hch hnd hvnot (List.cons_ne_nil _ _) with
    ⟨L', hL'ch, hL'nd, hL'hd, hL'lt, hL'mem, _⟩
  rw [List.getLast?_concat] at hL'lt
  cases hL' : L' with
  | nil => rw [hL'] at hL'hd; simp at hL'hd
  | cons x' t =>
    rw [hL'] at hL'ch hL'nd hL'hd hL'lt hL'mem
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hL'hd; subst hL'hd
    have ht_ne : t ≠ [] := by
      intro hnil; rw [hnil] at hL'lt; simp at hL'lt
      have hxy : x' ≠ y := by
        have := List.nodup_append.mp hnd; exact this.2.2 x' (by simp) y (by simp)
      exact hxy hL'lt
    have ht_lt : t.getLast ht_ne = y := by
      have h1 : (x' :: t).getLast (List.cons_ne_nil _ _) = y := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hL'lt; exact Option.some.inj hL'lt
      rwa [List.getLast_cons ht_ne] at h1
    let M' := t.dropLast
    have htsnoc : t = M' ++ [y] := by rw [← ht_lt]; exact (List.dropLast_append_getLast ht_ne).symm
    have hL'eq : x' :: t = x' :: M' ++ [y] := by rw [htsnoc]; rfl
    rw [hL'eq] at hL'ch hL'nd hL'mem
    refine ⟨M', hL'ch, hL'nd, fun w hw => ?_⟩
    have h1 := hL'mem w (by simp [hw])
    rcases h1 with hM | rfl
    · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | hM' | rfl
      · exfalso; rw [List.cons_append, List.nodup_cons] at hL'nd; exact hL'nd.1 (by simp [hw])
      · exact Or.inl hM'
      · exfalso; rw [List.nodup_append] at hL'nd
        exact hL'nd.2.2 w (List.mem_cons_of_mem x' hw) w (by simp) rfl
    · exact Or.inr rfl

/-- Lift a `K₄`-subdivision across contracting edge `u ~ v` (contracting `v` into `u`). -/
private lemma k4Subdiv_of_contract [Fintype V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    let W := {z : V // z ≠ v}
    let u' : W := ⟨u, adj_ne huv⟩
    let Gc : SimpleGraph W :=
      { Adj := fun a b => a ≠ b ∧
          (G.Adj a.1 b.1 ∨ (a = u' ∧ G.Adj v b.1) ∨ (b = u' ∧ G.Adj a.1 v))
        symm := ⟨fun _ _ h => ⟨h.1.symm, by
          rcases h.2 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (adj_symm h1)
          · exact Or.inr (Or.inr ⟨h1, adj_symm h2⟩)
          · exact Or.inr (Or.inl ⟨h1, adj_symm h2⟩)⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    K4Subdiv Gc → Nonempty (K4Subdiv G) := by
  intro W u' Gc K
  -- Helper: lift a path x :: M ++ [y] in Gc whose endpoints avoid u', possibly containing u' in M
  have hlift_mid : ∀ {a b : W} {M : List W}, AdjChain Gc (a :: M ++ [b]) →
      (a :: M ++ [b]).Nodup → a ≠ u' → b ≠ u' →
      ∃ M' : List V, AdjChain G (a.1 :: M' ++ [b.1]) ∧ (a.1 :: M' ++ [b.1]).Nodup ∧
        (∀ z ∈ M', (∃ w ∈ M, w.1 = z) ∨ z = v) ∧
        (u' ∉ M → M' = M.map Subtype.val) := by
    intro a b M hch hnd ha hb
    have hch_no_u : ∀ Q : List W, AdjChain Gc Q → u' ∉ Q → AdjChain G (Q.map Subtype.val) := by
      intro Q; induction Q with
      | nil => intro _ _; trivial
      | cons p t ih =>
        cases t with
        | nil => intro _ _; trivial
        | cons q t' =>
          intro hQ hnu
          refine ⟨?_, ih hQ.2 (fun h => hnu (List.mem_cons_of_mem p h))⟩
          rcases hQ.1.2 with h1 | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact h1
          · exact absurd (by simp) hnu
          · exact absurd (by simp) hnu
    by_cases huM : u' ∈ M
    · rcases List.append_of_mem huM with ⟨A, B, rfl⟩
      have hheq : a :: (A ++ u' :: B) ++ [b] = (a :: A) ++ u' :: (B ++ [b]) := by
        simp [List.cons_append, List.append_assoc]
      have hnd1 := hnd; have hch1 := hch
      rw [hheq] at hnd1 hch1
      have hnd_app := List.nodup_append.mp hnd1
      have hu_notA : u' ∉ a :: A := fun h => hnd_app.2.2 u' h u' (by simp) rfl
      have hu_notB : u' ∉ B ++ [b] := (List.nodup_cons.mp hnd_app.2.1).1
      -- Last vertex p of a :: A is adj in Gc to u', so in G adj to u or v
      set p := (a :: A).getLast (List.cons_ne_nil _ _)
      have haA_snoc : a :: A = (a :: A).dropLast ++ [p] := (List.dropLast_append_getLast _).symm
      have hp_adj : Gc.Adj p u' := by
        have h2 : (a :: A) ++ u' :: (B ++ [b]) = (a :: A).dropLast ++ (p :: u' :: (B ++ [b])) := by
          conv_lhs => rw [haA_snoc]
          rw [List.append_assoc]; rfl
        rw [h2] at hch1; exact (adjChain_of_append_right hch1).1
      -- First vertex q of B ++ [b] is adj in Gc to u', so in G adj to u or v
      set q := (B ++ [b]).head (by simp)
      have hBb_cons : B ++ [b] = q :: (B ++ [b]).tail := (List.cons_head_tail (by simp)).symm
      have hq_adj : Gc.Adj u' q := by
        have h2 := adjChain_of_append_right hch1
        rw [hBb_cons] at h2; exact h2.1
      have hchA_G : AdjChain G ((a :: A).map Subtype.val) :=
        hch_no_u (a :: A) (adjChain_of_append_left hch1) hu_notA
      have hchB_G : AdjChain G ((B ++ [b]).map Subtype.val) := by
        have h2 := adjChain_of_append_right hch1
        have h3 : AdjChain Gc (B ++ [b]) := by
          cases hB : B ++ [b] with | nil => simp at hB | cons _ _ => rw [hB] at h2; exact h2.2
        exact hch_no_u (B ++ [b]) h3 hu_notB
      have hp_uv : G.Adj p.1 u ∨ G.Adj p.1 v := by
        rcases hp_adj.2 with h1 | ⟨hpu, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact absurd hpu (fun h => hu_notA (h ▸ List.getLast_mem _))
        · exact Or.inr h2
      have hq_uv : G.Adj u q.1 ∨ G.Adj v q.1 := by
        rcases hq_adj.2 with h1 | ⟨_, h2⟩ | ⟨hqu, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd hqu (fun h => hu_notB (h ▸ List.head_mem _))
      have hbridge : ∀ mid : List V, (∀ z ∈ mid, z = u ∨ z = v) → mid.Nodup →
          AdjChain G (p.1 :: mid ++ [q.1]) →
          ∃ M' : List V, AdjChain G (a.1 :: M' ++ [b.1]) ∧ (a.1 :: M' ++ [b.1]).Nodup ∧
            (∀ z ∈ M', (∃ w ∈ A ++ u' :: B, w.1 = z) ∨ z = v) ∧
            (u' ∉ A ++ u' :: B → M' = (A ++ u' :: B).map Subtype.val) := by
        intro mid hmid_uv hmid_nd hmid_ch
        let M' := A.map Subtype.val ++ mid ++ B.map Subtype.val
        refine ⟨M', ?_, ?_, ?_, fun h => absurd (by simp) h⟩
        · have hfull : a.1 :: M' ++ [b.1] = (a :: A).map Subtype.val ++ mid ++ (B ++ [b]).map Subtype.val := by
            simp [M', List.cons_append, List.append_assoc]
          rw [hfull]
          have haA_map_snoc : (a :: A).map Subtype.val = ((a :: A).dropLast.map Subtype.val) ++ [p.1] := by
            have := congrArg (List.map Subtype.val) haA_snoc; simpa using this
          have hBb_map_cons : (B ++ [b]).map Subtype.val = q.1 :: ((B ++ [b]).tail.map Subtype.val) := by
            have := congrArg (List.map Subtype.val) hBb_cons; simpa using this
          have hstep1 : AdjChain G (p.1 :: mid ++ (B ++ [b]).map Subtype.val) := by
            rw [hBb_map_cons]; exact adjChain_append_cons hmid_ch (by rwa [← hBb_map_cons])
          rw [haA_map_snoc, List.append_assoc, List.append_assoc]
          exact adjChain_append_cons (by rwa [← haA_map_snoc]) (by simpa [List.append_assoc] using hstep1)
        · have hfull : a.1 :: M' ++ [b.1] = (a :: A).map Subtype.val ++ (mid ++ (B ++ [b]).map Subtype.val) := by
            simp [M', List.cons_append, List.append_assoc]
          rw [hfull, List.nodup_append]
          have hndA : ((a :: A).map Subtype.val).Nodup := hnd_app.1.map Subtype.val_injective
          have hndB : ((B ++ [b]).map Subtype.val).Nodup := (List.nodup_cons.mp hnd_app.2.1).2.map Subtype.val_injective
          refine ⟨hndA, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hmid_nd, hndB, ?_⟩
            intro z hz w hw heq; subst heq
            rcases List.mem_map.mp hw with ⟨w', hw', rfl⟩
            rcases hmid_uv w'.1 hz with h1 | h2
            · exact hu_notB (by have : w' = u' := Subtype.ext h1; rwa [← this])
            · exact w'.2 h2
          · intro z hz w hw heq; subst heq
            rcases List.mem_map.mp hz with ⟨z', hz', rfl⟩
            rcases List.mem_append.mp hw with hm | hB'
            · rcases hmid_uv z'.1 hm with h1 | h2
              · exact hu_notA (by have : z' = u' := Subtype.ext h1; rwa [← this])
              · exact z'.2 h2
            · rcases List.mem_map.mp hB' with ⟨w', hw', hw_eq⟩
              have := Subtype.ext hw_eq; subst this
              exact hnd_app.2.2 w' hz' w' (List.mem_cons_of_mem u' hw') rfl
        · intro z hz
          simp only [M', List.mem_append, List.mem_map] at hz
          rcases hz with (⟨w, hw, rfl⟩ | hmid) | ⟨w, hw, rfl⟩
          · exact Or.inl ⟨w, by simp [hw], rfl⟩
          · rcases hmid_uv z hmid with rfl | rfl
            · exact Or.inl ⟨u', by simp, rfl⟩
            · exact Or.inr rfl
          · exact Or.inl ⟨w, by simp [hw], rfl⟩
      rcases hp_uv with hpu | hpv <;> rcases hq_uv with hqu | hqv
      · exact hbridge [u] (by simp) (List.nodup_singleton _) ⟨hpu, hqu, trivial⟩
      · exact hbridge [u, v] (by simp) (by simp [adj_ne huv]) ⟨hpu, huv, hqv, trivial⟩
      · exact hbridge [v, u] (by simp) (by simp [(adj_ne huv).symm]) ⟨hpv, adj_symm huv, hqu, trivial⟩
      · exact hbridge [v] (by simp) (List.nodup_singleton _) ⟨hpv, hqv, trivial⟩
    · refine ⟨M.map Subtype.val, ?_, ?_, fun z hz => Or.inl (List.mem_map.mp hz), fun _ => rfl⟩
      · have hnot : u' ∉ a :: M ++ [b] := by
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
          exact ⟨ha.symm, huM, hb.symm⟩
        simpa using hch_no_u (a :: M ++ [b]) hch hnot
      · simpa using hnd.map Subtype.val_injective
  -- Helper for Case B: u' = K.x1 (then rotate for x2, x3, x4!)
  have hlift_x1 : ∀ (K0 : K4Subdiv Gc), K0.x1 = u' → Nonempty (K4Subdiv G) := by
    intro K0 hx1
    have hnd0 := K0.hall_nodup
    have hch_no_u : ∀ Q : List W, AdjChain Gc Q → u' ∉ Q → AdjChain G (Q.map Subtype.val) := by
      intro Q; induction Q with
      | nil => intro _ _; trivial
      | cons p t ih =>
        cases t with
        | nil => intro _ _; trivial
        | cons q t' =>
          intro hQ hnu
          refine ⟨?_, ih hQ.2 (fun h => hnu (List.mem_cons_of_mem p h))⟩
          rcases hQ.1.2 with h1 | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact h1
          · exact absurd (by simp) hnu
          · exact absurd (by simp) hnu
    have hu_not_rest : u' ∉ K0.x2 :: K0.x3 :: K0.x4 :: (K0.M12 ++ K0.M13 ++ K0.M14 ++ K0.M23 ++ K0.M24 ++ K0.M34) := by
      rw [← hx1]; exact (List.nodup_cons.mp hnd0).1
    have hnot_sub : ∀ L : List W, (∀ w ∈ L, w ∈ K0.x2 :: K0.x3 :: K0.x4 ::
        (K0.M12 ++ K0.M13 ++ K0.M14 ++ K0.M23 ++ K0.M24 ++ K0.M34)) → u' ∉ L :=
      fun L hsub hu => hu_not_rest (hsub u' hu)
    -- The 3 non-x1 paths P23, P24, P34 avoid u' completely!
    have hp23 : AdjChain G (K0.x2.1 :: K0.M23.map Subtype.val ++ [K0.x3.1]) := by
      simpa using hch_no_u (K0.x2 :: K0.M23 ++ [K0.x3]) K0.p23
        (hnot_sub _ (fun w hw => by simp only [List.cons_append, List.mem_cons, List.mem_append] at hw ⊢; tauto))
    have hp24 : AdjChain G (K0.x2.1 :: K0.M24.map Subtype.val ++ [K0.x4.1]) := by
      simpa using hch_no_u (K0.x2 :: K0.M24 ++ [K0.x4]) K0.p24
        (hnot_sub _ (fun w hw => by simp only [List.cons_append, List.mem_cons, List.mem_append] at hw ⊢; tauto))
    have hp34 : AdjChain G (K0.x3.1 :: K0.M34.map Subtype.val ++ [K0.x4.1]) := by
      simpa using hch_no_u (K0.x3 :: K0.M34 ++ [K0.x4]) K0.p34
        (hnot_sub _ (fun w hw => by simp only [List.cons_append, List.mem_cons, List.mem_append] at hw ⊢; tauto))
    -- Extract first neighbor y2, y3, y4 after u' on P12, P13, P14
    let y2 := (K0.M12 ++ [K0.x2]).head (by simp)
    let y3 := (K0.M13 ++ [K0.x3]).head (by simp)
    let y4 := (K0.M14 ++ [K0.x4]).head (by simp)
    have hfirst_adj : ∀ (M : List W) (xk : W), AdjChain Gc (K0.x1 :: M ++ [xk]) →
        (∀ w ∈ M ++ [xk], w ∈ K0.x2 :: K0.x3 :: K0.x4 ::
          (K0.M12 ++ K0.M13 ++ K0.M14 ++ K0.M23 ++ K0.M24 ++ K0.M34)) →
        (G.Adj u ((M ++ [xk]).head (by simp)).1 ∨ G.Adj v ((M ++ [xk]).head (by simp)).1) ∧
        AdjChain G ((M ++ [xk]).map Subtype.val) := by
      intro M xk hch hsub
      have hcons : M ++ [xk] = (M ++ [xk]).head (by simp) :: (M ++ [xk]).tail := (List.cons_head_tail (by simp)).symm
      have hch' : AdjChain Gc (u' :: (M ++ [xk]).head (by simp) :: (M ++ [xk]).tail) := by
        rw [← hcons, ← hx1]; exact hch
      have hadj : G.Adj u ((M ++ [xk]).head (by simp)).1 ∨ G.Adj v ((M ++ [xk]).head (by simp)).1 := by
        rcases hch'.1.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h3 (fun h => hnot_sub (M ++ [xk]) hsub (h ▸ List.head_mem _))
      have hrest : AdjChain G ((M ++ [xk]).map Subtype.val) :=
        hch_no_u (M ++ [xk]) (by rw [hcons]; exact hch'.2) (hnot_sub _ hsub)
      exact ⟨hadj, hrest⟩
    have hy2 := hfirst_adj K0.M12 K0.x2 K0.p12 (fun w hw => by simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto)
    have hy3 := hfirst_adj K0.M13 K0.x3 K0.p13 (fun w hw => by simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto)
    have hy4 := hfirst_adj K0.M14 K0.x4 K0.p14 (fun w hw => by simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto)
    have hprepend_same : ∀ (z : V) (M : List W) (xk : W),
        G.Adj z ((M ++ [xk]).head (by simp)).1 → AdjChain G ((M ++ [xk]).map Subtype.val) →
        AdjChain G (z :: M.map Subtype.val ++ [xk.1]) := by
      intro z M xk h1 h2
      have hcons : (M ++ [xk]).map Subtype.val = ((M ++ [xk]).head (by simp)).1 :: ((M ++ [xk]).tail.map Subtype.val) :=
        congrArg (List.map Subtype.val) (List.cons_head_tail (l := M ++ [xk]) (by simp)).symm
      have hfull : z :: M.map Subtype.val ++ [xk.1] = z :: (M ++ [xk]).map Subtype.val := by simp
      rw [hfull, hcons]; exact ⟨h1, by rwa [← hcons]⟩
    have hprepend_other : ∀ (z w : V) (M : List W) (xk : W),
        G.Adj z w → G.Adj w ((M ++ [xk]).head (by simp)).1 → AdjChain G ((M ++ [xk]).map Subtype.val) →
        AdjChain G (z :: (w :: M.map Subtype.val) ++ [xk.1]) := fun z w M xk hzw hw h2 =>
      ⟨hzw, hprepend_same w M xk hw h2⟩
    have hnd_rest : (K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
        (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
         K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)).Nodup := by
      simpa using (List.nodup_cons.mp hnd0).2.map Subtype.val_injective
    have hu_not_mapped : u ∉ K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
        (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
         K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val) := by
      intro h; have h1 := (List.nodup_cons.mp (hnd0.map Subtype.val_injective)).1
      simp only [List.map_cons, List.map_append, hx1] at h1
      exact h1 h
    have hv_not_mapped : v ∉ K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
        (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
         K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val) := by
      intro h
      simp only [List.mem_cons, List.mem_append, List.mem_map] at h
      rcases h with h | h | h | (((((⟨w, _, h⟩ | ⟨w, _, h⟩) | ⟨w, _, h⟩) | ⟨w, _, h⟩) | ⟨w, _, h⟩) | ⟨w, _, h⟩)
      · exact K0.x2.2 h.symm
      · exact K0.x3.2 h.symm
      · exact K0.x4.2 h.symm
      · exact w.2 h
      · exact w.2 h
      · exact w.2 h
      · exact w.2 h
      · exact w.2 h
      · exact w.2 h
    have hnd_add1 : ∀ (z w : V), z ≠ w → z ∉ K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
        (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
         K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val) →
        w ∉ K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
        (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
         K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val) →
        (z :: w :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
        (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
         K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)).Nodup :=
      fun z w hzw hz hw => List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hzw hz, List.nodup_cons.mpr ⟨hw, hnd_rest⟩⟩
    -- Case split on which of y2, y3, y4 are adjacent to u vs v (by pigeonhole, at least 2 share u or 2 share v!)
    rcases hy2.1 with h2u | h2v <;> rcases hy3.1 with h3u | h3v <;> rcases hy4.1 with h4u | h4v
    · exact ⟨{
              x1 := u, x2 := K0.x2.1, x3 := K0.x3.1, x4 := K0.x4.1
              M12 := K0.M12.map Subtype.val, M13 := K0.M13.map Subtype.val, M14 := K0.M14.map Subtype.val
              M23 := K0.M23.map Subtype.val, M24 := K0.M24.map Subtype.val, M34 := K0.M34.map Subtype.val
              p12 := hprepend_same u _ _ h2u hy2.2, p13 := hprepend_same u _ _ h3u hy3.2
              p14 := hprepend_same u _ _ h4u hy4.2, p23 := hp23, p24 := hp24, p34 := hp34
              hall_nodup := List.nodup_cons.mpr ⟨hu_not_mapped, hnd_rest⟩ }⟩
    · exact ⟨{
              x1 := u, x2 := K0.x2.1, x3 := K0.x3.1, x4 := K0.x4.1
              M12 := K0.M12.map Subtype.val, M13 := K0.M13.map Subtype.val, M14 := v :: K0.M14.map Subtype.val
              M23 := K0.M23.map Subtype.val, M24 := K0.M24.map Subtype.val, M34 := K0.M34.map Subtype.val
              p12 := hprepend_same u _ _ h2u hy2.2, p13 := hprepend_same u _ _ h3u hy3.2
              p14 := hprepend_other u v _ _ huv h4v hy4.2, p23 := hp23, p24 := hp24, p34 := hp34
              hall_nodup := (by
                have hperm : (u :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ (v :: K0.M14.map Subtype.val) ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)).Perm
                    (u :: v :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)) := by
                  rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_append]; omega
                exact hperm.nodup_iff.mpr (hnd_add1 u v (adj_ne huv) hu_not_mapped hv_not_mapped)) }⟩
    · exact ⟨{
              x1 := u, x2 := K0.x2.1, x3 := K0.x3.1, x4 := K0.x4.1
              M12 := K0.M12.map Subtype.val, M13 := v :: K0.M13.map Subtype.val, M14 := K0.M14.map Subtype.val
              M23 := K0.M23.map Subtype.val, M24 := K0.M24.map Subtype.val, M34 := K0.M34.map Subtype.val
              p12 := hprepend_same u _ _ h2u hy2.2, p13 := hprepend_other u v _ _ huv h3v hy3.2
              p14 := hprepend_same u _ _ h4u hy4.2, p23 := hp23, p24 := hp24, p34 := hp34
              hall_nodup := (by
                have hperm : (u :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ (v :: K0.M13.map Subtype.val) ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)).Perm
                    (u :: v :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)) := by
                  rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_append]; omega
                exact hperm.nodup_iff.mpr (hnd_add1 u v (adj_ne huv) hu_not_mapped hv_not_mapped)) }⟩
    · exact ⟨{
              x1 := v, x2 := K0.x2.1, x3 := K0.x3.1, x4 := K0.x4.1
              M12 := u :: K0.M12.map Subtype.val, M13 := K0.M13.map Subtype.val, M14 := K0.M14.map Subtype.val
              M23 := K0.M23.map Subtype.val, M24 := K0.M24.map Subtype.val, M34 := K0.M34.map Subtype.val
              p12 := hprepend_other v u _ _ (adj_symm huv) h2u hy2.2
              p13 := hprepend_same v _ _ h3v hy3.2, p14 := hprepend_same v _ _ h4v hy4.2
              p23 := hp23, p24 := hp24, p34 := hp34
              hall_nodup := (by
                have hperm : (v :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    ((u :: K0.M12.map Subtype.val) ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)).Perm
                    (v :: u :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)) := by
                  rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_append]; omega
                exact hperm.nodup_iff.mpr (hnd_add1 v u (adj_ne huv).symm hv_not_mapped hu_not_mapped)) }⟩
    · exact ⟨{
              x1 := u, x2 := K0.x2.1, x3 := K0.x3.1, x4 := K0.x4.1
              M12 := v :: K0.M12.map Subtype.val, M13 := K0.M13.map Subtype.val, M14 := K0.M14.map Subtype.val
              M23 := K0.M23.map Subtype.val, M24 := K0.M24.map Subtype.val, M34 := K0.M34.map Subtype.val
              p12 := hprepend_other u v _ _ huv h2v hy2.2
              p13 := hprepend_same u _ _ h3u hy3.2, p14 := hprepend_same u _ _ h4u hy4.2
              p23 := hp23, p24 := hp24, p34 := hp34
              hall_nodup := (by
                have hperm : (u :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    ((v :: K0.M12.map Subtype.val) ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)).Perm
                    (u :: v :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)) := by
                  rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_append]; omega
                exact hperm.nodup_iff.mpr (hnd_add1 u v (adj_ne huv) hu_not_mapped hv_not_mapped)) }⟩
    · exact ⟨{
              x1 := v, x2 := K0.x2.1, x3 := K0.x3.1, x4 := K0.x4.1
              M12 := K0.M12.map Subtype.val, M13 := u :: K0.M13.map Subtype.val, M14 := K0.M14.map Subtype.val
              M23 := K0.M23.map Subtype.val, M24 := K0.M24.map Subtype.val, M34 := K0.M34.map Subtype.val
              p12 := hprepend_same v _ _ h2v hy2.2, p13 := hprepend_other v u _ _ (adj_symm huv) h3u hy3.2
              p14 := hprepend_same v _ _ h4v hy4.2, p23 := hp23, p24 := hp24, p34 := hp34
              hall_nodup := (by
                have hperm : (v :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ (u :: K0.M13.map Subtype.val) ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)).Perm
                    (v :: u :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)) := by
                  rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_append]; omega
                exact hperm.nodup_iff.mpr (hnd_add1 v u (adj_ne huv).symm hv_not_mapped hu_not_mapped)) }⟩
    · exact ⟨{
              x1 := v, x2 := K0.x2.1, x3 := K0.x3.1, x4 := K0.x4.1
              M12 := K0.M12.map Subtype.val, M13 := K0.M13.map Subtype.val, M14 := u :: K0.M14.map Subtype.val
              M23 := K0.M23.map Subtype.val, M24 := K0.M24.map Subtype.val, M34 := K0.M34.map Subtype.val
              p12 := hprepend_same v _ _ h2v hy2.2, p13 := hprepend_same v _ _ h3v hy3.2
              p14 := hprepend_other v u _ _ (adj_symm huv) h4u hy4.2, p23 := hp23, p24 := hp24, p34 := hp34
              hall_nodup := (by
                have hperm : (v :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ (u :: K0.M14.map Subtype.val) ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)).Perm
                    (v :: u :: K0.x2.1 :: K0.x3.1 :: K0.x4.1 ::
                    (K0.M12.map Subtype.val ++ K0.M13.map Subtype.val ++ K0.M14.map Subtype.val ++
                     K0.M23.map Subtype.val ++ K0.M24.map Subtype.val ++ K0.M34.map Subtype.val)) := by
                  rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_append]; omega
                exact hperm.nodup_iff.mpr (hnd_add1 v u (adj_ne huv).symm hv_not_mapped hu_not_mapped)) }⟩
    · exact ⟨{
              x1 := v, x2 := K0.x2.1, x3 := K0.x3.1, x4 := K0.x4.1
              M12 := K0.M12.map Subtype.val, M13 := K0.M13.map Subtype.val, M14 := K0.M14.map Subtype.val
              M23 := K0.M23.map Subtype.val, M24 := K0.M24.map Subtype.val, M34 := K0.M34.map Subtype.val
              p12 := hprepend_same v _ _ h2v hy2.2, p13 := hprepend_same v _ _ h3v hy3.2
              p14 := hprepend_same v _ _ h4v hy4.2, p23 := hp23, p24 := hp24, p34 := hp34
              hall_nodup := List.nodup_cons.mpr ⟨hv_not_mapped, hnd_rest⟩ }⟩
  -- Now dispatch: is u' one of x1..x4, or internal to at most one path?
  by_cases h1 : K.x1 = u'
  · exact hlift_x1 K h1
  by_cases h2 : K.x2 = u'
  · exact hlift_x1 (k4Subdiv_swap12 K) h2
  by_cases h3 : K.x3 = u'
  · exact hlift_x1 (k4Subdiv_swap13 K) h3
  by_cases h4 : K.x4 = u'
  · exact hlift_x1 (k4Subdiv_swap14 K) h4
  -- Otherwise u' ∉ {x1, x2, x3, x4}: lift each of the 6 paths via hlift_mid!
  -- Because hall_nodup holds, u' is in AT MOST ONE of M12..M34, so v is introduced in AT MOST ONE of M12'..M34'!
  have hsub_nd : ∀ {a b : W} {M : List W}, (∀ z ∈ a :: M ++ [b], z ∈ K.x1 :: K.x2 :: K.x3 :: K.x4 ::
      (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)) →
      (a :: M ++ [b]).Sublist (K.x1 :: K.x2 :: K.x3 :: K.x4 ::
      (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)) → (a :: M ++ [b]).Nodup :=
    fun _ hsub => K.hall_nodup.sublist hsub
  have hnd_path : ∀ {a b : W} {M : List W}, a ≠ b → M.Nodup → a ∉ M → b ∉ M → (a :: M ++ [b]).Nodup := by
    intro a b M hab hM ha hb
    rw [List.cons_append, List.nodup_cons, List.nodup_append]
    exact ⟨by simp [hab, ha], hM, List.nodup_singleton b, fun w hw z hz => by simp at hz; subst hz; exact fun h => hb (h ▸ hw)⟩
  -- Extract pairwise nodup & disjointness from K.hall_nodup
  have hndK := K.hall_nodup
  have hnd_bodies : (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34).Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hndK).2).2).2).2
  have hp_nd : ∀ {a b : W} {M : List W}, a ∈ ([K.x1, K.x2, K.x3, K.x4] : List W) →
      b ∈ ([K.x1, K.x2, K.x3, K.x4] : List W) → a ≠ b →
      M.Nodup → (∀ z ∈ M, z ∈ K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34) →
      (a :: M ++ [b]).Nodup := by
    intro a b M ha hb hab hM hMsub
    apply hnd_path hab hM
    · intro haM
      have h1 := List.nodup_append.mp (show ([K.x1, K.x2, K.x3, K.x4] ++ (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)).Nodup from hndK)
      exact h1.2.2 a ha a (hMsub a haM) rfl
    · intro hbM
      have h1 := List.nodup_append.mp (show ([K.x1, K.x2, K.x3, K.x4] ++ (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)).Nodup from hndK)
      exact h1.2.2 b hb b (hMsub b hbM) rfl
  have hxs_nd : ([K.x1, K.x2, K.x3, K.x4] : List W).Nodup :=
    (List.nodup_append.mp (show ([K.x1, K.x2, K.x3, K.x4] ++ (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)).Nodup from hndK)).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, ← ne_eq, List.nodup_nil, and_true] at hxs_nd
  rcases hxs_nd with ⟨⟨hx12, hx13, hx14⟩, ⟨hx23, hx24⟩, hx34⟩
  have hm12_nd : K.M12.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_bodies).1).1).1).1).1
  have hm13_nd : K.M13.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_bodies).1).1).1).1).2.1
  have hm14_nd : K.M14.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_bodies).1).1).1).2.1
  have hm23_nd : K.M23.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_bodies).1).1).2.1
  have hm24_nd : K.M24.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_bodies).1).2.1
  have hm34_nd : K.M34.Nodup := (List.nodup_append.mp hnd_bodies).2.1
  rcases hlift_mid K.p12 (hp_nd (by simp) (by simp) hx12 hm12_nd (fun z hz => by simp [hz])) h1 h2 with ⟨M12', hp12', hnd12', hm12', heq12'⟩
  rcases hlift_mid K.p13 (hp_nd (by simp) (by simp) hx13 hm13_nd (fun z hz => by simp [hz])) h1 h3 with ⟨M13', hp13', hnd13', hm13', heq13'⟩
  rcases hlift_mid K.p14 (hp_nd (by simp) (by simp) hx14 hm14_nd (fun z hz => by simp [hz])) h1 h4 with ⟨M14', hp14', hnd14', hm14', heq14'⟩
  rcases hlift_mid K.p23 (hp_nd (by simp) (by simp) hx23 hm23_nd (fun z hz => by simp [hz])) h2 h3 with ⟨M23', hp23', hnd23', hm23', heq23'⟩
  rcases hlift_mid K.p24 (hp_nd (by simp) (by simp) hx24 hm24_nd (fun z hz => by simp [hz])) h2 h4 with ⟨M24', hp24', hnd24', hm24', heq24'⟩
  rcases hlift_mid K.p34 (hp_nd (by simp) (by simp) hx34 hm34_nd (fun z hz => by simp [hz])) h3 h4 with ⟨M34', hp34', hnd34', hm34', heq34'⟩
  -- Prove combined nodup: all 6 lists M_ij' are pairwise disjoint and avoid {x1.1..x4.1}
  have hM'_nd : ∀ {a b : V} {M' : List V}, (a :: M' ++ [b]).Nodup → M'.Nodup := by
    intro a b M' h; exact (List.nodup_cons.mp (List.nodup_append.mp h).1).2
  have hdisj_M : ∀ {L1 L2 : List W} {L1' L2' : List V},
      (∀ w ∈ L1, w ∉ L2) →
      (∀ z ∈ L1', (∃ w ∈ L1, w.1 = z) ∨ z = v) →
      (∀ z ∈ L2', (∃ w ∈ L2, w.1 = z) ∨ z = v) →
      (u' ∉ L1 → L1' = L1.map Subtype.val) →
      (u' ∉ L2 → L2' = L2.map Subtype.val) →
      ∀ z ∈ L1', z ∉ L2' := by
    intro L1 L2 L1' L2' hdisj h1m h2m heq1 heq2 z hz1 hz2
    rcases h1m z hz1 with ⟨w1, hw1, rfl⟩ | rfl
    · rcases h2m w1.1 hz2 with ⟨w2, hw2, hw_eq⟩ | hv_eq
      · have := Subtype.ext hw_eq; subst this; exact hdisj w2 hw1 hw2
      · exact w1.2 hv_eq
    · by_cases hu1 : u' ∈ L1
      · have hu2 : u' ∉ L2 := hdisj u' hu1
        rw [heq2 hu2] at hz2
        rcases List.mem_map.mp hz2 with ⟨w2, _, hw2⟩; exact w2.2 hw2
      · rw [heq1 hu1] at hz1
        rcases List.mem_map.mp hz1 with ⟨w1, _, hw1⟩; exact w1.2 hw1
  have hdisj_orig : ∀ {A B : List W}, (A ++ B).Nodup → ∀ w ∈ A, w ∉ B :=
    fun h w hw hb => (List.nodup_append.mp h).2.2 w hw w hb rfl
  have hdisj_pair : ∀ (i j : Fin 6), i ≠ j →
      let getOrig : Fin 6 → List W := ![K.M12, K.M13, K.M14, K.M23, K.M24, K.M34]
      ∀ w ∈ getOrig i, w ∉ getOrig j := by
    -- Extract directly via count ≤ 1 in hnd_bodies
    intro i j hij getOrig w hwi hwj
    have hle1 := List.nodup_iff_count_le_one.mp hnd_bodies w
    have hpos : ∀ (L : List W), w ∈ L → 1 ≤ L.count w := fun L h => List.count_pos_iff.mpr h
    simp only [List.count_append] at hle1
    fin_cases i <;> fin_cases j <;> simp at hij hwi hwj ⊢
    all_goals first
      | (have := hpos K.M12 hwi; have := hpos K.M13 hwj; omega)
      | (have := hpos K.M12 hwi; have := hpos K.M14 hwj; omega)
      | (have := hpos K.M12 hwi; have := hpos K.M23 hwj; omega)
      | (have := hpos K.M12 hwi; have := hpos K.M24 hwj; omega)
      | (have := hpos K.M12 hwi; have := hpos K.M34 hwj; omega)
      | (have := hpos K.M13 hwi; have := hpos K.M12 hwj; omega)
      | (have := hpos K.M13 hwi; have := hpos K.M14 hwj; omega)
      | (have := hpos K.M13 hwi; have := hpos K.M23 hwj; omega)
      | (have := hpos K.M13 hwi; have := hpos K.M24 hwj; omega)
      | (have := hpos K.M13 hwi; have := hpos K.M34 hwj; omega)
      | (have := hpos K.M14 hwi; have := hpos K.M12 hwj; omega)
      | (have := hpos K.M14 hwi; have := hpos K.M13 hwj; omega)
      | (have := hpos K.M14 hwi; have := hpos K.M23 hwj; omega)
      | (have := hpos K.M14 hwi; have := hpos K.M24 hwj; omega)
      | (have := hpos K.M14 hwi; have := hpos K.M34 hwj; omega)
      | (have := hpos K.M23 hwi; have := hpos K.M12 hwj; omega)
      | (have := hpos K.M23 hwi; have := hpos K.M13 hwj; omega)
      | (have := hpos K.M23 hwi; have := hpos K.M14 hwj; omega)
      | (have := hpos K.M23 hwi; have := hpos K.M24 hwj; omega)
      | (have := hpos K.M23 hwi; have := hpos K.M34 hwj; omega)
      | (have := hpos K.M24 hwi; have := hpos K.M12 hwj; omega)
      | (have := hpos K.M24 hwi; have := hpos K.M13 hwj; omega)
      | (have := hpos K.M24 hwi; have := hpos K.M14 hwj; omega)
      | (have := hpos K.M24 hwi; have := hpos K.M23 hwj; omega)
      | (have := hpos K.M24 hwi; have := hpos K.M34 hwj; omega)
      | (have := hpos K.M34 hwi; have := hpos K.M12 hwj; omega)
      | (have := hpos K.M34 hwi; have := hpos K.M13 hwj; omega)
      | (have := hpos K.M34 hwi; have := hpos K.M14 hwj; omega)
      | (have := hpos K.M34 hwi; have := hpos K.M23 hwj; omega)
      | (have := hpos K.M34 hwi; have := hpos K.M24 hwj; omega)
  have hxs_not_M' : ∀ x : W, x ∈ ([K.x1, K.x2, K.x3, K.x4] : List W) →
      x.1 ∉ M12' ++ M13' ++ M14' ++ M23' ++ M24' ++ M34' := by
    intro x hx hmem
    have hdisj_x : ∀ w ∈ K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34, w ≠ x := by
      have h1 := List.nodup_append.mp (show ([K.x1, K.x2, K.x3, K.x4] ++ (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)).Nodup from hndK)
      intro w hw hEq; exact h1.2.2 x hx w hw hEq.symm
    simp only [List.mem_append] at hmem
    rcases hmem with ((((hm | hm) | hm) | hm) | hm) | hm
    · rcases hm12' x.1 hm with ⟨w, hw, hEq⟩ | hEq
      · exact hdisj_x w (by simp [hw]) (Subtype.ext hEq)
      · exact x.2 hEq
    · rcases hm13' x.1 hm with ⟨w, hw, hEq⟩ | hEq
      · exact hdisj_x w (by simp [hw]) (Subtype.ext hEq)
      · exact x.2 hEq
    · rcases hm14' x.1 hm with ⟨w, hw, hEq⟩ | hEq
      · exact hdisj_x w (by simp [hw]) (Subtype.ext hEq)
      · exact x.2 hEq
    · rcases hm23' x.1 hm with ⟨w, hw, hEq⟩ | hEq
      · exact hdisj_x w (by simp [hw]) (Subtype.ext hEq)
      · exact x.2 hEq
    · rcases hm24' x.1 hm with ⟨w, hw, hEq⟩ | hEq
      · exact hdisj_x w (by simp [hw]) (Subtype.ext hEq)
      · exact x.2 hEq
    · rcases hm34' x.1 hm with ⟨w, hw, hEq⟩ | hEq
      · exact hdisj_x w (by simp [hw]) (Subtype.ext hEq)
      · exact x.2 hEq
  have hbody'_nd : (M12' ++ M13' ++ M14' ++ M23' ++ M24' ++ M34').Nodup := by
    have hd12_13 := hdisj_M (hdisj_pair 0 1 (by decide)) hm12' hm13' heq12' heq13'
    have hd12_14 := hdisj_M (hdisj_pair 0 2 (by decide)) hm12' hm14' heq12' heq14'
    have hd12_23 := hdisj_M (hdisj_pair 0 3 (by decide)) hm12' hm23' heq12' heq23'
    have hd12_24 := hdisj_M (hdisj_pair 0 4 (by decide)) hm12' hm24' heq12' heq24'
    have hd12_34 := hdisj_M (hdisj_pair 0 5 (by decide)) hm12' hm34' heq12' heq34'
    have hd13_14 := hdisj_M (hdisj_pair 1 2 (by decide)) hm13' hm14' heq13' heq14'
    have hd13_23 := hdisj_M (hdisj_pair 1 3 (by decide)) hm13' hm23' heq13' heq23'
    have hd13_24 := hdisj_M (hdisj_pair 1 4 (by decide)) hm13' hm24' heq13' heq24'
    have hd13_34 := hdisj_M (hdisj_pair 1 5 (by decide)) hm13' hm34' heq13' heq34'
    have hd14_23 := hdisj_M (hdisj_pair 2 3 (by decide)) hm14' hm23' heq14' heq23'
    have hd14_24 := hdisj_M (hdisj_pair 2 4 (by decide)) hm14' hm24' heq14' heq24'
    have hd14_34 := hdisj_M (hdisj_pair 2 5 (by decide)) hm14' hm34' heq14' heq34'
    have hd23_24 := hdisj_M (hdisj_pair 3 4 (by decide)) hm23' hm24' heq23' heq24'
    have hd23_34 := hdisj_M (hdisj_pair 3 5 (by decide)) hm23' hm34' heq23' heq34'
    have hd24_34 := hdisj_M (hdisj_pair 4 5 (by decide)) hm24' hm34' heq24' heq34'
    have h1 : (M12' ++ M13').Nodup := List.nodup_append.mpr ⟨hM'_nd hnd12', hM'_nd hnd13', fun a ha b hb hEq => hd12_13 a ha (hEq ▸ hb)⟩
    have h2 : (M12' ++ M13' ++ M14').Nodup := List.nodup_append.mpr ⟨h1, hM'_nd hnd14', fun a ha b hb hEq => by
      rcases List.mem_append.mp ha with h | h; exact hd12_14 a h (hEq ▸ hb); exact hd13_14 a h (hEq ▸ hb)⟩
    have h3 : (M12' ++ M13' ++ M14' ++ M23').Nodup := List.nodup_append.mpr ⟨h2, hM'_nd hnd23', fun a ha b hb hEq => by
      simp only [List.mem_append] at ha; rcases ha with (h | h) | h
      · exact hd12_23 a h (hEq ▸ hb)
      · exact hd13_23 a h (hEq ▸ hb)
      · exact hd14_23 a h (hEq ▸ hb)⟩
    have h4' : (M12' ++ M13' ++ M14' ++ M23' ++ M24').Nodup := List.nodup_append.mpr ⟨h3, hM'_nd hnd24', fun a ha b hb hEq => by
      simp only [List.mem_append] at ha; rcases ha with ((h | h) | h) | h
      · exact hd12_24 a h (hEq ▸ hb)
      · exact hd13_24 a h (hEq ▸ hb)
      · exact hd14_24 a h (hEq ▸ hb)
      · exact hd23_24 a h (hEq ▸ hb)⟩
    exact List.nodup_append.mpr ⟨h4', hM'_nd hnd34', fun a ha b hb hEq => by
      simp only [List.mem_append] at ha; rcases ha with (((h | h) | h) | h) | h
      · exact hd12_34 a h (hEq ▸ hb)
      · exact hd13_34 a h (hEq ▸ hb)
      · exact hd14_34 a h (hEq ▸ hb)
      · exact hd23_34 a h (hEq ▸ hb)
      · exact hd24_34 a h (hEq ▸ hb)⟩
  refine ⟨{ x1 := K.x1.1, x2 := K.x2.1, x3 := K.x3.1, x4 := K.x4.1
            M12 := M12', M13 := M13', M14 := M14', M23 := M23', M24 := M24', M34 := M34'
            p12 := hp12', p13 := hp13', p14 := hp14', p23 := hp23', p24 := hp24', p34 := hp34'
            hall_nodup := ?_ }⟩
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_, ?_, hbody'_nd⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨Subtype.val_injective.ne hx12, Subtype.val_injective.ne hx13, Subtype.val_injective.ne hx14, hxs_not_M' K.x1 (by simp)⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨Subtype.val_injective.ne hx23, Subtype.val_injective.ne hx24, hxs_not_M' K.x2 (by simp)⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨Subtype.val_injective.ne hx34, hxs_not_M' K.x3 (by simp)⟩
  · exact hxs_not_M' K.x4 (by simp)

/-- **Dirac's 1952 Theorem:** Every finite simple graph on `n ≥ 4` vertices with at least
`2n - 2` edges contains a `K₄`-subdivision. -/
private lemma exists_k4_subdiv :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → 4 ≤ n → 2 * n - 2 ≤ (efin G).card → Nonempty (K4Subdiv G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hn hn4 hE
    by_cases hn_eq4 : n = 4
    · -- Base n = 4: |E| ≥ 6 ⇒ G = K_4!
      have hcard6 : (efin G).card = 6 := by
        have := card_efin_le_choose2 G; rw [hn, hn_eq4] at this; omega
      have hcomp : ∀ a b : V, a ≠ b → G.Adj a b := by
        intro a b hab
        by_contra hna
        have hlt : (efin G).card < (efin (⊤ : SimpleGraph V)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (efin_mono le_top)]
          exact ⟨s(a, b), mem_efin.mpr hab, fun h => hna (mem_efin.mp h)⟩
        have htop6 : 2 * (efin (⊤ : SimpleGraph V)).card ≤ 4 * 3 := by
          have := card_efin_le_choose2 (⊤ : SimpleGraph V); rw [hn, hn_eq4] at this; omega
        omega
      let L := (Finset.univ : Finset V).toList
      have hLlen : L.length = 4 := by simp [L, hn, hn_eq4]
      have hLnd : L.Nodup := Finset.nodup_toList _
      match hLeq : L with
      | [a, b, c, d] =>
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, ← ne_eq, List.nodup_nil, and_true] at hLnd
        rcases hLnd with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
        exact ⟨{ x1 := a, x2 := b, x3 := c, x4 := d
                 M12 := [], M13 := [], M14 := [], M23 := [], M24 := [], M34 := []
                 p12 := ⟨hcomp _ _ hab, trivial⟩, p13 := ⟨hcomp _ _ hac, trivial⟩
                 p14 := ⟨hcomp _ _ had, trivial⟩, p23 := ⟨hcomp _ _ hbc, trivial⟩
                 p24 := ⟨hcomp _ _ hbd, trivial⟩, p34 := ⟨hcomp _ _ hcd, trivial⟩
                 hall_nodup := by simp [hab, hac, had, hbc, hbd, hcd] }⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp at hLlen
    · -- Inductive step: n ≥ 5
      have hn5 : 5 ≤ n := by omega
      -- Helper: edge count of induced subgraph on Finset S
      have hind_efin : ∀ (S : Finset V),
          (efin (G.induce (S : Set V))).card =
            ((efin G).filter (fun e => ∀ z ∈ e, z ∈ S)).card := by
        intro S
        refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a.1 b.1 := mem_efin.mp he
            refine Finset.mem_filter.mpr ⟨mem_efin.mpr hab, fun z hz => ?_⟩
            simp only [Sym2.map_mk, Sym2.mem_iff] at hz
            rcases hz with rfl | rfl; exact a.2; exact b.2
        · intro e1 _ e2 _ h; exact Sym2.map.injective Subtype.val_injective h
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heG, hallS⟩
          induction e using Sym2.ind with
          | _ a b =>
            have ha : a ∈ S := hallS a (by simp)
            have hb : b ∈ S := hallS b (by simp)
            exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_efin.mpr (show (G.induce (S : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from mem_efin.mp heG), rfl⟩
      -- Helper: edge count after deleting 1 vertex v is |E(G)| - deg G v
      have hdel_efin : ∀ (v : V),
          (efin (G.induce ({u : V | u ≠ v}))).card + deg G v = (efin G).card := by
        intro v
        let S : Finset V := Finset.univ.erase v
        have hS_eq : (S : Set V) = {u : V | u ≠ v} := by ext u; simp [S]
        have hcard_S : (efin (G.induce ({u : V | u ≠ v}))).card = (efin (G.induce (S : Set V))).card := by
          let g : ({u : V | u ≠ v} : Set V) → (S : Set V) :=
            fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩
          have hg : Function.Injective g := fun a b hab =>
            Subtype.ext (by simpa [g] using congrArg Subtype.val hab)
          refine Finset.card_bij (fun e _ => Sym2.map g e) ?_ ?_ ?_
          · intro e he; induction e using Sym2.ind with
            | _ a b => exact mem_efin.mpr (show (G.induce (S : Set V)).Adj _ _ from mem_efin.mp he)
          · intro e1 _ e2 _ h; exact Sym2.map.injective hg h
          · intro e he; induction e using Sym2.ind with
            | _ a b => exact ⟨s(⟨a.1, (Finset.mem_erase.mp a.2).1⟩, ⟨b.1, (Finset.mem_erase.mp b.2).1⟩),
              mem_efin.mpr (show (G.induce {u : V | u ≠ v}).Adj _ _ from mem_efin.mp he), rfl⟩
        rw [hcard_S, hind_efin S]
        have hinc : ((efin G).filter (fun e => ¬ ∀ z ∈ e, z ∈ S)).card = deg G v := by
          unfold deg
          refine Finset.card_bij (fun e _ => if h : ∃ u, e = s(v, u) then h.choose else v) ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heG, hnotS⟩
            push Not at hnotS
            rcases hnotS with ⟨z, hze, hznot⟩
            have hzv : z = v := by by_contra h; exact hznot (Finset.mem_erase.mpr ⟨h, Finset.mem_univ z⟩)
            rw [hzv] at hze
            induction e using Sym2.ind with
            | _ a b =>
              have hab : G.Adj a b := mem_efin.mp heG
              simp only [Sym2.mem_iff] at hze
              have hex : ∃ u, s(a, b) = s(v, u) := by
                rcases hze with rfl | rfl; exact ⟨b, rfl⟩; exact ⟨a, Sym2.eq_swap⟩
              rw [dif_pos hex]
              have heq := hex.choose_spec
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact mem_nbhd.mpr ((congrArg₂ G.Adj h1 h2).mp hab)
              · exact mem_nbhd.mpr ((congrArg₂ G.Adj h2 h1).mp (adj_symm hab))
          · intro e1 h1 e2 h2 hEq
            have hex1 : ∃ u, e1 = s(v, u) := by
              rcases Finset.mem_filter.mp h1 with ⟨_, hnot⟩; push Not at hnot
              rcases hnot with ⟨z, hze, hznot⟩
              have hzv : z = v := by by_contra h; exact hznot (Finset.mem_erase.mpr ⟨h, Finset.mem_univ z⟩)
              rw [hzv] at hze; induction e1 using Sym2.ind with
              | _ a b => simp only [Sym2.mem_iff] at hze; rcases hze with rfl | rfl; exact ⟨b, rfl⟩; exact ⟨a, Sym2.eq_swap⟩
            have hex2 : ∃ u, e2 = s(v, u) := by
              rcases Finset.mem_filter.mp h2 with ⟨_, hnot⟩; push Not at hnot
              rcases hnot with ⟨z, hze, hznot⟩
              have hzv : z = v := by by_contra h; exact hznot (Finset.mem_erase.mpr ⟨h, Finset.mem_univ z⟩)
              rw [hzv] at hze; induction e2 using Sym2.ind with
              | _ a b => simp only [Sym2.mem_iff] at hze; rcases hze with rfl | rfl; exact ⟨b, rfl⟩; exact ⟨a, Sym2.eq_swap⟩
            rw [dif_pos hex1, dif_pos hex2] at hEq
            rw [hex1.choose_spec, hex2.choose_spec, hEq]
          · intro u hu
            have hvu : G.Adj v u := mem_nbhd.mp hu
            refine ⟨s(v, u), Finset.mem_filter.mpr ⟨mem_efin.mpr hvu, fun h => (Finset.mem_erase.mp (h v (by simp))).1 rfl⟩, ?_⟩
            have hex : ∃ w, s(v, u) = s(v, w) := ⟨u, rfl⟩
            rw [dif_pos hex]
            have heq := hex.choose_spec
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2.symm
            · exact absurd h2.symm (adj_ne hvu)
        rw [← hinc, Finset.card_filter_add_card_filter_not]
      -- Case 1: ∃ v with deg G v ≤ 2 ⇒ deleting v leaves ≥ 2(n - 1) - 2 edges directly!
      by_cases hdeg2 : ∃ v : V, deg G v ≤ 2
      · rcases hdeg2 with ⟨v, hv2⟩
        let W := ({u : V | u ≠ v} : Set V)
        have hWcard : Fintype.card W = n - 1 := by
          change Fintype.card {u : V // u ≠ v} = _; simp [Fintype.card_subtype_compl, hn]
        let Gdel : SimpleGraph W := G.induce {u : V | u ≠ v}
        have hdel : (efin Gdel).card + deg G v = (efin G).card := hdel_efin v
        have hsub_ok : 2 * (n - 1) - 2 ≤ (efin Gdel).card := by omega
        rcases ih (n - 1) (by omega) W Gdel hWcard (by omega) hsub_ok with ⟨K⟩
        exact ⟨k4Subdiv_map ⟨Subtype.val, Subtype.val_injective⟩ (fun _ _ h => h) K⟩
      -- Now ∀ v, 3 ≤ deg G v! Pick ANY edge u ~ v (exists since |E| ≥ 2n - 2 ≥ 8 > 0)
      push Not at hdeg2
      have hneE : (efin G).Nonempty := Finset.card_pos.mp (by omega)
      rcases hneE with ⟨e0, he0⟩
      induction e0 using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := mem_efin.mp he0
        -- Check common neighbors of u and v!
        by_cases hcn : (nbhd G u ∩ nbhd G v).card ≤ 1
        · -- Case 4a: ≤ 1 common neighbor ⇒ contract edge u ~ v!
          let W := {z : V // z ≠ v}
          have hWcard : Fintype.card W = n - 1 := by simp [W, Fintype.card_subtype_compl, hn]
          let u' : W := ⟨u, adj_ne huv⟩
          let Gc : SimpleGraph W :=
            { Adj := fun a b => a ≠ b ∧
                (G.Adj a.1 b.1 ∨ (a = u' ∧ G.Adj v b.1) ∨ (b = u' ∧ G.Adj a.1 v))
              symm := ⟨fun _ _ h => ⟨h.1.symm, by
                rcases h.2 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl (adj_symm h1)
                · exact Or.inr (Or.inr ⟨h1, adj_symm h2⟩)
                · exact Or.inr (Or.inl ⟨h1, adj_symm h2⟩)⟩⟩
              loopless := ⟨fun _ h => h.1 rfl⟩ }
          -- Count edges of Gc: |E(Gc)| = |E(G \ v)| + |(nbhd G v).erase u \ nbhd G u|
          -- = (|E(G)| - deg v) + (deg v - 1 - |nbhd u ∩ nbhd v|) = |E(G)| - 1 - |nbhd u ∩ nbhd v| ≥ 2(n-1) - 2!
          have hGc_edges : (efin G).card ≤ (efin Gc).card + 1 + (nbhd G u ∩ nbhd G v).card := by
            let Gdel : SimpleGraph W := G.induce {z : V | z ≠ v}
            have hle : Gdel ≤ Gc := fun a b hab => ⟨fun h => adj_ne (G := G) hab (congrArg Subtype.val h), Or.inl hab⟩
            have hnew_card : (efin Gc \ efin Gdel).card = ((nbhd G v).erase u \ nbhd G u).card := by
              refine Finset.card_bij (fun e _ => if h : ∃ w : W, e = s(u', w) then h.choose.1 else u) ?_ ?_ ?_
              · intro e he
                rcases Finset.mem_sdiff.mp he with ⟨heGc, hnot⟩
                induction e using Sym2.ind with
                | _ a b =>
                  have hab := mem_efin.mp heGc
                  have hnotG : ¬ G.Adj a.1 b.1 := fun h => hnot (mem_efin.mpr h)
                  have hex : ∃ w : W, s(a, b) = s(u', w) := by
                    rcases hab.2 with h1 | ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact absurd h1 hnotG
                    · exact ⟨b, rfl⟩
                    · exact ⟨a, Sym2.eq_swap⟩
                  rw [dif_pos hex]
                  have heq := hex.choose_spec
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have hvw : G.Adj v hex.choose.1 := by
                      rcases hab.2 with hg | ⟨_, hvb⟩ | ⟨hbu, _⟩
                      · exact absurd hg hnotG
                      · exact h2 ▸ hvb
                      · exact absurd (h1.trans hbu.symm) hab.1
                    have hne_u : hex.choose.1 ≠ u := fun h =>
                      hab.1 (h1.trans ((Subtype.ext h : hex.choose = u').symm.trans h2.symm))
                    have hnot_u : hex.choose.1 ∉ nbhd G u := fun h => by
                      have h1' : a.1 = u := congrArg Subtype.val h1
                      have h2' : b.1 = hex.choose.1 := congrArg Subtype.val h2
                      exact hnotG (h1'.symm ▸ h2'.symm ▸ mem_nbhd.mp h)
                    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne_u, mem_nbhd.mpr hvw⟩, hnot_u⟩
                  · have hvw : G.Adj v hex.choose.1 := by
                      rcases hab.2 with hg | ⟨hau, _⟩ | ⟨_, hav⟩
                      · exact absurd hg hnotG
                      · exact absurd (hau.trans h2.symm) hab.1
                      · exact adj_symm (h1 ▸ hav)
                    have hne_u : hex.choose.1 ≠ u := fun h =>
                      hab.1 (h1.trans ((Subtype.ext h : hex.choose = u').trans h2.symm))
                    have hnot_u : hex.choose.1 ∉ nbhd G u := fun h => by
                      have h1' : a.1 = hex.choose.1 := congrArg Subtype.val h1
                      have h2' : b.1 = u := congrArg Subtype.val h2
                      exact hnotG (adj_symm (h2'.symm ▸ h1'.symm ▸ mem_nbhd.mp h))
                    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne_u, mem_nbhd.mpr hvw⟩, hnot_u⟩
              · intro e1 h1 e2 h2 hEq
                have hex_of : ∀ e ∈ efin Gc \ efin Gdel, ∃ w : W, e = s(u', w) := fun e he => by
                  rcases Finset.mem_sdiff.mp he with ⟨heGc, hnot⟩
                  induction e using Sym2.ind with
                  | _ a b =>
                    rcases (mem_efin.mp heGc).2 with hG | ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact absurd hG (fun h => hnot (mem_efin.mpr h))
                    · exact ⟨b, rfl⟩
                    · exact ⟨a, Sym2.eq_swap⟩
                have hex1 := hex_of e1 h1; have hex2 := hex_of e2 h2
                rw [dif_pos hex1, dif_pos hex2] at hEq
                rw [hex1.choose_spec, hex2.choose_spec, Subtype.ext hEq]
              · intro w hw
                rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hwnu⟩
                rcases Finset.mem_erase.mp hw_er with ⟨hwu, hwv⟩
                have hvw : G.Adj v w := mem_nbhd.mp hwv
                let w' : W := ⟨w, (adj_ne hvw).symm⟩
                have huw' : u' ≠ w' := fun h => hwu (congrArg Subtype.val h).symm
                refine ⟨s(u', w'), Finset.mem_sdiff.mpr ⟨mem_efin.mpr ⟨huw', Or.inr (Or.inl ⟨rfl, hvw⟩)⟩,
                  fun h => hwnu (mem_nbhd.mpr (mem_efin.mp h))⟩, ?_⟩
                have hex : ∃ z : W, s(u', w') = s(u', z) := ⟨w', rfl⟩
                rw [dif_pos hex]
                have heq := hex.choose_spec; rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact congrArg Subtype.val h2.symm
                · exact absurd h2.symm huw'
            have hsub_sdiff : (efin Gc \ efin Gdel).card + (efin Gdel).card = (efin Gc).card :=
              Finset.card_sdiff_add_card_eq_card (efin_mono hle)
            have hdel : (efin Gdel).card + deg G v = (efin G).card := by convert hdel_efin v
            have hnv_er : ((nbhd G v).erase u).card + 1 = deg G v := by
              have hdv := hdeg2 v
              unfold deg at hdv ⊢
              rw [Finset.card_erase_of_mem (mem_nbhd.mpr (adj_symm huv))]; omega
            have hinter_sub : (nbhd G v).erase u ∩ nbhd G u ⊆ nbhd G u ∩ nbhd G v := by
              intro z hz; simp only [Finset.mem_inter, Finset.mem_erase] at hz ⊢; exact ⟨hz.2, hz.1.2⟩
            have hsdiff_nb := Finset.card_sdiff_add_card_inter ((nbhd G v).erase u) (nbhd G u)
            have hle_inter := Finset.card_le_card hinter_sub
            omega
          rcases ih (n - 1) (by omega) W Gc hWcard (by omega) (by omega) with ⟨Kc⟩
          exact k4Subdiv_of_contract huv Kc
        · -- Case 4b: u, v have ≥ 2 common neighbors w1 ≠ w2!
          push Not at hcn
          rcases Finset.one_lt_card.mp hcn with ⟨w1, hw1, w2, hw2, hw12⟩
          rw [Finset.mem_inter, mem_nbhd, mem_nbhd] at hw1 hw2
          have huw1 : G.Adj u w1 := hw1.1; have hvw1 : G.Adj v w1 := hw1.2
          have huw2 : G.Adj u w2 := hw2.1; have hvw2 : G.Adj v w2 := hw2.2
          -- Subgraph G_uv := G.induce {z | z ≠ u ∧ z ≠ v}
          let S_uv : Set V := {z | z ≠ u ∧ z ≠ v}
          let Guv := G.induce S_uv
          have hw1_in : w1 ∈ S_uv := ⟨(adj_ne huw1).symm, (adj_ne hvw1).symm⟩
          have hw2_in : w2 ∈ S_uv := ⟨(adj_ne huw2).symm, (adj_ne hvw2).symm⟩
          by_cases hreach : Guv.Reachable ⟨w1, hw1_in⟩ ⟨w2, hw2_in⟩
          · -- w1 and w2 connected in G - {u, v} ⇒ direct K_4-subdivision!
            rcases hreach with ⟨walk⟩
            rcases path_of_walk walk with ⟨L', hL', hL'hd, hL'lt, _⟩
            let L := L'.map Subtype.val
            have hL_ne : L ≠ [] := by simp only [L, ne_eq, List.map_eq_nil_iff]; exact hL'.1
            have hL_nd : L.Nodup := hL'.2.1.map Subtype.val_injective
            have hL_ch : AdjChain G L := by
              have haux : ∀ Q : List {z // z ∈ S_uv}, AdjChain Guv Q → AdjChain G (Q.map Subtype.val) := by
                intro Q; induction Q with | nil => intro _; trivial | cons a t ihQ =>
                  cases t with | nil => intro _; trivial | cons b t' => intro hQ; exact ⟨hQ.1, ihQ hQ.2⟩
              exact haux L' hL'.2.2
            have hL_hd : L.head? = some w1 := by simp only [L, List.head?_map, hL'hd]; rfl
            have hL_lt : L.getLast? = some w2 := by simp only [L, List.getLast?_map, hL'lt]; rfl
            have hu_notL : u ∉ L := fun h => by rcases List.mem_map.mp h with ⟨z, _, hz⟩; exact z.2.1 hz
            have hv_notL : v ∉ L := fun h => by rcases List.mem_map.mp h with ⟨z, _, hz⟩; exact z.2.2 hz
            cases hLeq : L with
            | nil => exact absurd hLeq hL_ne
            | cons a t =>
              have ha : a = w1 := by rw [hLeq] at hL_hd; exact Option.some.inj hL_hd
              rw [ha] at hLeq
              have ht_ne : t ≠ [] := by
                intro hnil; rw [hnil] at hLeq; rw [hLeq] at hL_lt
                exact hw12 (Option.some.inj hL_lt)
              have ht_lt : t.getLast ht_ne = w2 := by
                rw [hLeq, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons ht_ne] at hL_lt
                exact Option.some.inj hL_lt
              let M := t.dropLast
              have htsnoc : t = M ++ [w2] := by rw [← ht_lt]; exact (List.dropLast_append_getLast ht_ne).symm
              have hLeq' : L = w1 :: M ++ [w2] := by rw [hLeq, htsnoc]; rfl
              rw [hLeq'] at hL_ch hL_nd hu_notL hv_notL
              refine ⟨{ x1 := u, x2 := v, x3 := w1, x4 := w2
                        M12 := [], M13 := [], M14 := [], M23 := [], M24 := [], M34 := M
                        p12 := ⟨huv, trivial⟩, p13 := ⟨huw1, trivial⟩, p14 := ⟨huw2, trivial⟩
                        p23 := ⟨hvw1, trivial⟩, p24 := ⟨hvw2, trivial⟩, p34 := hL_ch
                        hall_nodup := ?_ }⟩
              have hperm : (u :: v :: w1 :: w2 :: ([] ++ [] ++ [] ++ [] ++ [] ++ M)).Perm (u :: v :: (w1 :: M ++ [w2])) := by
                rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append, List.count_nil]; omega
              rw [hperm.nodup_iff, List.nodup_cons, List.nodup_cons]
              exact ⟨fun h => (List.mem_cons.mp h).elim (adj_ne huv) hu_notL, hv_notL, hL_nd⟩
          · -- {u, v} separates w1 and w2! Split into S1 = C1 ∪ {u, v} and S2 = (V \ C1)
            let C1 : Finset V := Finset.univ.filter (fun z => ∃ hz : z ∈ S_uv, Guv.Reachable ⟨w1, hw1_in⟩ ⟨z, hz⟩)
            let S1 : Finset V := insert u (insert v C1)
            let S2 : Finset V := (Finset.univ : Finset V) \ C1
            have hu_notC1 : u ∉ C1 := fun h => (Finset.mem_filter.mp h).2.1.1 rfl
            have hv_notC1 : v ∉ C1 := fun h => (Finset.mem_filter.mp h).2.1.2 rfl
            have hw1_C1 : w1 ∈ C1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1_in, SimpleGraph.Reachable.refl _⟩
            have hw2_notC1 : w2 ∉ C1 := fun h => hreach (Finset.mem_filter.mp h).2.2
            have hS1_card : S1.card = C1.card + 2 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hv_notC1]
              simp [adj_ne huv, hu_notC1]
            have hS2_card : S2.card = n - C1.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ C1), Finset.card_univ, hn]
            have hC1_pos : 1 ≤ C1.card := Finset.card_pos.mpr ⟨w1, hw1_C1⟩
            have hC1_le : C1.card ≤ n - 3 := by
              have hsub : C1 ⊆ ((Finset.univ : Finset V) \ {u, v, w2}) := by
                intro z hz
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, not_or]
                exact ⟨fun h => hu_notC1 (h ▸ hz), fun h => hv_notC1 (h ▸ hz), fun h => hw2_notC1 (h ▸ hz)⟩
              have h3 : ({u, v, w2} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair (adj_ne hvw2)]
                simp [adj_ne huv, adj_ne huw2]
              have := Finset.card_le_card hsub
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, h3] at this
              exact this
            -- No edge crosses between C1 and (S2 \ {u, v})!
            have hno_cross : ∀ a ∈ C1, ∀ b ∈ S2, b ≠ u → b ≠ v → ¬ G.Adj a b := by
              intro a ha b hb hbu hbv hab
              have ha_r := (Finset.mem_filter.mp ha).2
              have hb_in : b ∈ S_uv := ⟨hbu, hbv⟩
              have hb_C1 : b ∈ C1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_in,
                ha_r.2.trans (SimpleGraph.Adj.reachable (show Guv.Adj ⟨a, ha_r.1⟩ ⟨b, hb_in⟩ from hab))⟩
              exact (Finset.mem_sdiff.mp hb).2 hb_C1
            let G1 := G.induce (S1 : Set V)
            let G2 := G.induce (S2 : Set V)
            have hE_sum : (efin G).card + 1 ≤ (efin G1).card + (efin G2).card := by
              rw [hind_efin S1, hind_efin S2]
              let E1 := (efin G).filter (fun e => ∀ z ∈ e, z ∈ S1)
              let E2 := (efin G).filter (fun e => ∀ z ∈ e, z ∈ S2)
              have hunion : E1 ∪ E2 = efin G := by
                ext e; simp only [Finset.mem_union, E1, E2, Finset.mem_filter]
                refine ⟨fun h => h.elim And.left And.left, fun heG => ?_⟩
                induction e using Sym2.ind with
                | _ a b =>
                  have hab : G.Adj a b := mem_efin.mp heG
                  by_cases haC : a ∈ C1
                  · left; refine ⟨heG, fun z hz => ?_⟩
                    simp only [Sym2.mem_iff] at hz
                    rcases hz with hza | hzb
                    · rw [hza]; simp [S1, haC]
                    · rw [hzb]
                      by_cases hbu : b = u
                      · simp [S1, hbu]
                      · by_cases hbv : b = v
                        · simp [S1, hbv]
                        · by_cases hbC : b ∈ C1
                          · simp [S1, hbC]
                          · exfalso; exact hno_cross a haC b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbC⟩) hbu hbv hab
                  · by_cases hbC : b ∈ C1
                    · left; refine ⟨heG, fun z hz => ?_⟩
                      simp only [Sym2.mem_iff] at hz
                      rcases hz with hza | hzb
                      · rw [hza]
                        by_cases hau : a = u
                        · simp [S1, hau]
                        · by_cases hav : a = v
                          · simp [S1, hav]
                          · exfalso; exact hno_cross b hbC a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haC⟩) hau hav (adj_symm hab)
                      · rw [hzb]; simp [S1, hbC]
                    · right; refine ⟨heG, fun z hz => ?_⟩
                      simp only [Sym2.mem_iff] at hz
                      rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
              have huv_in : s(u, v) ∈ E1 ∩ E2 := by
                rw [Finset.mem_inter]
                constructor <;> refine Finset.mem_filter.mpr ⟨mem_efin.mpr huv, fun z hz => ?_⟩
                · simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp [S1]
                · simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;>
                    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
              have hinter_pos : 1 ≤ (E1 ∩ E2).card := Finset.card_pos.mpr ⟨s(u, v), huv_in⟩
              have hcard_u := Finset.card_union_add_card_inter E1 E2
              rw [hunion] at hcard_u
              change (efin G).card + 1 ≤ E1.card + E2.card; omega
            have hS1_fcard : Fintype.card {z : V // z ∈ (S1 : Set V)} = S1.card := Fintype.card_coe S1
            have hS2_fcard : Fintype.card {z : V // z ∈ (S2 : Set V)} = S2.card := Fintype.card_coe S2
            by_cases h1ok : 4 ≤ S1.card ∧ 2 * S1.card - 2 ≤ (efin G1).card
            · rcases ih S1.card (by omega) {z : V // z ∈ (S1 : Set V)} G1 hS1_fcard h1ok.1 h1ok.2 with ⟨K1⟩
              exact ⟨k4Subdiv_map ⟨Subtype.val, Subtype.val_injective⟩ (fun _ _ h => h) K1⟩
            · have h2ok : 4 ≤ S2.card ∧ 2 * S2.card - 2 ≤ (efin G2).card := by
                have hE1_le : (efin G1).card ≤ 2 * S1.card - 3 ∨ S1.card = 3 := by
                  by_cases h3 : S1.card = 3
                  · exact Or.inr h3
                  · left; push Not at h1ok; have := h1ok (by omega); omega
                have hE1_3 : S1.card = 3 → (efin G1).card ≤ 3 := by
                  intro h3; have := card_efin_le_choose2 G1; rw [hS1_fcard, h3] at this; omega
                have hE2_3 : S2.card = 3 → (efin G2).card ≤ 3 := by
                  intro h3; have := card_efin_le_choose2 G2; rw [hS2_fcard, h3] at this; omega
                constructor
                · by_contra hlt
                  have hS2_3 : S2.card = 3 := by omega
                  have := hE2_3 hS2_3
                  rcases hE1_le with h1 | h1
                  · omega
                  · have := hE1_3 h1; omega
                · rcases hE1_le with h1 | h1
                  · omega
                  · have := hE1_3 h1; omega
              rcases ih S2.card (by omega) {z : V // z ∈ (S2 : Set V)} G2 hS2_fcard h2ok.1 h2ok.2 with ⟨K2⟩
              exact ⟨k4Subdiv_map ⟨Subtype.val, Subtype.val_injective⟩ (fun _ _ h => h) K2⟩

end DiracK4

/-! ## Section 5: Step 4 (`Q₁, Q₂`, 6-Decomposition Pigeonhole, Final Subcase) & Main Theorem -/

section Step4AndMain

variable {V : Type*}

/-- Degree of a vertex in `listGraph G (x :: M ++ [y])` for a simple path `x :: M ++ [y]`. -/
private lemma deg_listGraph_path [Fintype V] {G : SimpleGraph V} {x y : V} {M : List V}
    (hch : AdjChain G (x :: M ++ [y])) (hnd : (x :: M ++ [y]).Nodup) (v : V) :
    deg (listGraph G (x :: M ++ [y])) v =
      if v = x ∨ v = y then 1 else if v ∈ M then 2 else 0 := by
  have hxy : x ≠ y := by
    have := List.nodup_append.mp hnd; exact this.2.2 x (by simp) y (by simp)
  have hxM : x ∉ M := fun h => by
    rw [List.cons_append, List.nodup_cons] at hnd; exact hnd.1 (List.mem_append_left _ h)
  have hyM : y ∉ M := fun h => by
    have := List.nodup_append.mp hnd; exact this.2.2 y (List.mem_cons_of_mem x h) y (by simp) rfl
  by_cases hvx : v = x
  · rw [hvx, if_pos (Or.inl rfl)]
    set b := (M ++ [y]).head (by simp)
    have hcons : M ++ [y] = b :: (M ++ [y]).tail := (List.cons_head_tail (by simp)).symm
    have hnb : nbhd (listGraph G (x :: M ++ [y])) x = {b} := by
      ext u; rw [mem_nbhd, Finset.mem_singleton]
      change (G.Adj x u ∧ s(x, u) ∈ listEdges (x :: M ++ [y])) ↔ u = b
      have hfull : x :: M ++ [y] = x :: b :: (M ++ [y]).tail := by rw [← hcons]; rfl
      rw [hfull]
      simp only [listEdges, List.mem_cons]
      constructor
      · rintro ⟨_, h1 | h2⟩
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · rfl
          · exfalso; rw [hfull, List.nodup_cons] at hnd; exact hnd.1 (by simp)
        · exfalso; have ⟨hx_in, _⟩ := mem_of_mem_listEdges h2
          rw [hfull, List.nodup_cons] at hnd; exact hnd.1 hx_in
      · rintro rfl
        have hch' := hch; rw [hfull] at hch'
        exact ⟨hch'.1, Or.inl rfl⟩
    unfold deg; rw [hnb, Finset.card_singleton]
  · by_cases hvy : v = y
    · rw [hvy, if_pos (Or.inr rfl)]
      have hrev_eq : (x :: M ++ [y]).reverse = y :: M.reverse ++ [x] := by simp [List.reverse_append]
      have hGeq : listGraph G (x :: M ++ [y]) = listGraph G (y :: M.reverse ++ [x]) := by
        ext a b; change (G.Adj a b ∧ s(a, b) ∈ listEdges (x :: M ++ [y])) ↔
          (G.Adj a b ∧ s(a, b) ∈ listEdges (y :: M.reverse ++ [x]))
        rw [listEdges_pathBetween_reverse]
      rw [hGeq]
      set b := (M.reverse ++ [x]).head (by simp)
      have hcons : M.reverse ++ [x] = b :: (M.reverse ++ [x]).tail := (List.cons_head_tail (by simp)).symm
      have hch_r : AdjChain G (y :: M.reverse ++ [x]) := by rw [← hrev_eq]; exact adjChain_reverse hch
      have hnd_r : (y :: M.reverse ++ [x]).Nodup := by rw [← hrev_eq]; exact List.nodup_reverse.mpr hnd
      have hnb : nbhd (listGraph G (y :: M.reverse ++ [x])) y = {b} := by
        ext u; rw [mem_nbhd, Finset.mem_singleton]
        change (G.Adj y u ∧ s(y, u) ∈ listEdges (y :: M.reverse ++ [x])) ↔ u = b
        have hfull : y :: M.reverse ++ [x] = y :: b :: (M.reverse ++ [x]).tail := by rw [← hcons]; rfl
        rw [hfull]; simp only [listEdges, List.mem_cons]
        constructor
        · rintro ⟨_, h1 | h2⟩
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · rfl
            · exfalso; rw [hfull, List.nodup_cons] at hnd_r; exact hnd_r.1 (by simp)
          · exfalso; have ⟨hy_in, _⟩ := mem_of_mem_listEdges h2
            rw [hfull, List.nodup_cons] at hnd_r; exact hnd_r.1 hy_in
        · rintro rfl; rw [hfull] at hch_r; exact ⟨hch_r.1, Or.inl rfl⟩
      unfold deg; rw [hnb, Finset.card_singleton]
    · rw [if_neg (by tauto)]
      by_cases hvM : v ∈ M
      · rw [if_pos hvM]
        rcases List.append_of_mem hvM with ⟨A, B, rfl⟩
        have hsplit_eq : x :: (A ++ v :: B) ++ [y] = (x :: A) ++ v :: (B ++ [y]) := by
          simp [List.cons_append, List.append_assoc]
        set a := (x :: A).getLast (List.cons_ne_nil _ _)
        set b := (B ++ [y]).head (by simp)
        have ha_snoc : x :: A = (x :: A).dropLast ++ [a] := (List.dropLast_append_getLast _).symm
        have hb_cons : B ++ [y] = b :: (B ++ [y]).tail := (List.cons_head_tail (by simp)).symm
        have hnd' := hnd; rw [hsplit_eq] at hnd'
        have hnd_app := List.nodup_append.mp hnd'
        have hab : a ≠ b := hnd_app.2.2 a (List.getLast_mem _) b (List.mem_cons_of_mem v (List.head_mem _))
        have hnb : nbhd (listGraph G (x :: (A ++ v :: B) ++ [y])) v = {a, b} := by
          ext u; rw [mem_nbhd, Finset.mem_insert, Finset.mem_singleton]
          change (G.Adj v u ∧ s(v, u) ∈ listEdges (x :: (A ++ v :: B) ++ [y])) ↔ u = a ∨ u = b
          have hedges : listEdges (x :: (A ++ v :: B) ++ [y]) =
              listEdges ((x :: A).dropLast ++ [a]) ++ [s(a, v), s(v, b)] ++ listEdges (b :: (B ++ [y]).tail) := by
            rw [hsplit_eq, listEdges_append_cons]
            have h1 : (x :: A) ++ [v] = (x :: A).dropLast ++ a :: [v] := by
              conv_lhs => rw [ha_snoc]
              rw [List.append_assoc]; rfl
            rw [h1, listEdges_append_cons, hb_cons]
            simp [listEdges, List.append_assoc]
          have hv_not1 : v ∉ (x :: A).dropLast ++ [a] := by
            rw [← ha_snoc]; exact fun h => hnd_app.2.2 v h v (by simp) rfl
          have hv_not2 : v ∉ b :: (B ++ [y]).tail := by
            rw [← hb_cons]; exact (List.nodup_cons.mp hnd_app.2.1).1
          constructor
          · rintro ⟨_, hmem⟩
            rw [hedges] at hmem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with (h1 | h2 | h3) | h4
            · exact absurd (mem_of_mem_listEdges h1).1 hv_not1
            · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨hva, _⟩ | ⟨_, hua⟩
              · have ha_mem : a ∈ x :: A := List.getLast_mem (List.cons_ne_nil x A)
                exact absurd (hva.symm ▸ ha_mem) (by rwa [← ha_snoc] at hv_not1)
              · exact Or.inl hua
            · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨_, hub⟩ | ⟨hvb, _⟩
              · exact Or.inr hub
              · have hb_mem : b ∈ B ++ [y] := List.head_mem (by simp)
                exact absurd (hvb.symm ▸ hb_mem) (by rwa [← hb_cons] at hv_not2)
            · exact absurd (mem_of_mem_listEdges h4).1 hv_not2
          · rintro (rfl | rfl)
            · have hmem : s(v, a) ∈ listEdges (x :: (A ++ v :: B) ++ [y]) := by
                rw [hedges]; simp [Sym2.eq_swap]
              exact ⟨adj_of_mem_listEdges hch hmem, hmem⟩
            · have hmem : s(v, b) ∈ listEdges (x :: (A ++ v :: B) ++ [y]) := by
                rw [hedges]; simp
              exact ⟨adj_of_mem_listEdges hch hmem, hmem⟩
        unfold deg; rw [hnb, Finset.card_pair hab]
      · rw [if_neg hvM, deg_eq_zero_iff]
        intro u hu
        have ⟨hv_in, _⟩ := mem_of_mem_listEdges hu.2
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv_in
        rcases hv_in with rfl | h | rfl <;> tauto

/-- Union graph of the 6 paths of a `K₄`-subdivision. -/
private noncomputable def k4Graph {G : SimpleGraph V} (K : K4Subdiv G) : SimpleGraph V :=
  listGraph G (K.x1 :: K.M12 ++ [K.x2]) ⊔
  listGraph G (K.x1 :: K.M13 ++ [K.x3]) ⊔
  listGraph G (K.x1 :: K.M14 ++ [K.x4]) ⊔
  listGraph G (K.x2 :: K.M23 ++ [K.x3]) ⊔
  listGraph G (K.x2 :: K.M24 ++ [K.x4]) ⊔
  listGraph G (K.x3 :: K.M34 ++ [K.x4])

private lemma k4Graph_le {G : SimpleGraph V} (K : K4Subdiv G) : k4Graph K ≤ G := by
  unfold k4Graph; repeat apply sup_le
  all_goals exact listGraph_le _

/-- Concatenate two internally disjoint `IsPathBetween` paths `x → y` and `y → z`. -/
private lemma concat2_path {G : SimpleGraph V} {x y z : V} {M1 M2 : List V}
    (h1 : IsPathBetween G x y M1) (h2 : IsPathBetween G y z M2)
    (hxz : x ≠ z) (hx2 : x ∉ M2) (hz1 : z ∉ M1) (hdisj : ∀ w ∈ M1, w ∉ M2) :
    IsPathBetween G x z (M1 ++ y :: M2) ∧
      listGraph G (x :: (M1 ++ y :: M2) ++ [z]) =
        listGraph G (x :: M1 ++ [y]) ⊔ listGraph G (y :: M2 ++ [z]) := by
  have heq : x :: (M1 ++ y :: M2) ++ [z] = (x :: M1) ++ y :: (M2 ++ [z]) := by
    simp [List.cons_append, List.append_assoc]
  have hch : AdjChain G (x :: (M1 ++ y :: M2) ++ [z]) := by
    rw [heq]; exact adjChain_append_cons h1.2.2 h2.2.2
  have hnd1 := List.nodup_append.mp h1.2.1
  have hnd2 := List.nodup_append.mp h2.2.1
  have hnd : (x :: (M1 ++ y :: M2) ++ [z]).Nodup := by
    rw [heq, List.nodup_append]
    refine ⟨hnd1.1, h2.2.1, fun a ha b hb hEq => ?_⟩
    subst hEq
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | ha1
    · rcases hb with rfl | hb2 | rfl
      · exact h1.1 rfl
      · exact hx2 hb2
      · exact hxz rfl
    · rcases hb with rfl | hb2 | rfl
      · exact hnd1.2.2 a (List.mem_cons_of_mem x ha1) a (by simp) rfl
      · exact hdisj a ha1 hb2
      · exact hz1 ha1
  refine ⟨⟨hxz, hnd, hch⟩, ?_⟩
  ext u v; simp only [SimpleGraph.sup_adj]
  change (G.Adj u v ∧ s(u, v) ∈ listEdges (x :: (M1 ++ y :: M2) ++ [z])) ↔
    (G.Adj u v ∧ s(u, v) ∈ listEdges (x :: M1 ++ [y])) ∨
    (G.Adj u v ∧ s(u, v) ∈ listEdges (y :: M2 ++ [z]))
  have hed : listEdges (x :: (M1 ++ y :: M2) ++ [z]) =
      listEdges (x :: M1 ++ [y]) ++ listEdges (y :: M2 ++ [z]) := by
    rw [heq, listEdges_append_cons]; simp only [List.cons_append]
  rw [hed, List.mem_append]; tauto

private lemma k4Graph_path_nodups {G : SimpleGraph V} (K : K4Subdiv G) :
    (K.x1 :: K.M12 ++ [K.x2]).Nodup ∧ (K.x1 :: K.M13 ++ [K.x3]).Nodup ∧
    (K.x1 :: K.M14 ++ [K.x4]).Nodup ∧ (K.x2 :: K.M23 ++ [K.x3]).Nodup ∧
    (K.x2 :: K.M24 ++ [K.x4]).Nodup ∧ (K.x3 :: K.M34 ++ [K.x4]).Nodup := by
  have hnd_all : ∀ z, (K.x1 :: K.x2 :: K.x3 :: K.x4 ::
      (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)).count z ≤ 1 :=
    List.nodup_iff_count_le_one.mp K.hall_nodup
  have hp_nd : ∀ {a b : V} {M : List V},
      (∀ z, (if a = z then 1 else 0) + (if b = z then 1 else 0) + M.count z ≤ 1) →
      (a :: M ++ [b]).Nodup := by
    intro a b M hc
    rw [List.nodup_iff_count_le_one]
    intro z; have h1 := hc z
    simp only [List.cons_append, List.count_cons, List.count_append, List.count_nil, beq_iff_eq]
    split_ifs at h1 ⊢ <;> omega
  refine ⟨hp_nd fun z => ?_, hp_nd fun z => ?_, hp_nd fun z => ?_,
          hp_nd fun z => ?_, hp_nd fun z => ?_, hp_nd fun z => ?_⟩
  all_goals
    have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this
    split_ifs at this ⊢ <;> omega

private lemma listGraph_paths_disj {G : SimpleGraph V} {a1 b1 a2 b2 : V} {M1 M2 : List V}
    (hne : s(a1, b1) ≠ s(a2, b2))
    (h12 : ∀ z ∈ M1, z ∉ a2 :: M2 ++ [b2]) (h21 : ∀ z ∈ M2, z ∉ a1 :: M1 ++ [b1]) :
    listGraph G (a1 :: M1 ++ [b1]) ⊓ listGraph G (a2 :: M2 ++ [b2]) = ⊥ := by
  ext u w; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
  rintro ⟨huw, he1⟩ ⟨_, he2⟩
  have ⟨hu1, hw1⟩ := mem_of_mem_listEdges he1
  have ⟨hu2, hw2⟩ := mem_of_mem_listEdges he2
  have hu_e1 : u = a1 ∨ u = b1 := by
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu1
    rcases hu1 with rfl | hm | rfl; exact Or.inl rfl; exact absurd hu2 (h12 u hm); exact Or.inr rfl
  have hw_e1 : w = a1 ∨ w = b1 := by
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw1
    rcases hw1 with rfl | hm | rfl; exact Or.inl rfl; exact absurd hw2 (h12 w hm); exact Or.inr rfl
  have hu_e2 : u = a2 ∨ u = b2 := by
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu2
    rcases hu2 with rfl | hm | rfl; exact Or.inl rfl; exact absurd hu1 (h21 u hm); exact Or.inr rfl
  have hw_e2 : w = a2 ∨ w = b2 := by
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw2
    rcases hw2 with rfl | hm | rfl; exact Or.inl rfl; exact absurd hw1 (h21 w hm); exact Or.inr rfl
  have hne_uw := adj_ne huw
  have hs1 : s(a1, b1) = s(u, w) := by
    rcases hu_e1 with h1 | h1 <;> rcases hw_e1 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne_uw
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) hne_uw
  have hs2 : s(a2, b2) = s(u, w) := by
    rcases hu_e2 with h1 | h1 <;> rcases hw_e2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne_uw
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) hne_uw
  exact hne (hs1.trans hs2.symm)

private lemma k4Graph_paths_disj {G : SimpleGraph V} (K : K4Subdiv G) :
    let gP12 := listGraph G (K.x1 :: K.M12 ++ [K.x2])
    let gP13 := listGraph G (K.x1 :: K.M13 ++ [K.x3])
    let gP14 := listGraph G (K.x1 :: K.M14 ++ [K.x4])
    let gP23 := listGraph G (K.x2 :: K.M23 ++ [K.x3])
    let gP24 := listGraph G (K.x2 :: K.M24 ++ [K.x4])
    let gP34 := listGraph G (K.x3 :: K.M34 ++ [K.x4])
    (gP12 ⊓ gP13 = ⊥) ∧ (gP12 ⊓ gP14 = ⊥) ∧ (gP13 ⊓ gP14 = ⊥) ∧
    (gP12 ⊓ gP23 = ⊥) ∧ (gP13 ⊓ gP23 = ⊥) ∧ (gP14 ⊓ gP23 = ⊥) ∧
    (gP12 ⊓ gP24 = ⊥) ∧ (gP13 ⊓ gP24 = ⊥) ∧ (gP14 ⊓ gP24 = ⊥) ∧ (gP23 ⊓ gP24 = ⊥) ∧
    (gP12 ⊓ gP34 = ⊥) ∧ (gP13 ⊓ gP34 = ⊥) ∧ (gP14 ⊓ gP34 = ⊥) ∧ (gP23 ⊓ gP34 = ⊥) ∧ (gP24 ⊓ gP34 = ⊥) := by
  have hnd := K.hall_nodup
  have hnd_all := List.nodup_iff_count_le_one.mp hnd
  have hxs : K.x1 ≠ K.x2 ∧ K.x1 ≠ K.x3 ∧ K.x1 ≠ K.x4 ∧ K.x2 ≠ K.x3 ∧ K.x2 ≠ K.x4 ∧ K.x3 ≠ K.x4 := by
    have h1 := List.nodup_cons.mp hnd; have h2 := List.nodup_cons.mp h1.2; have h3 := List.nodup_cons.mp h2.2
    refine ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]),
            fun h => h2.1 (by simp [h]), fun h => h2.1 (by simp [h]), fun h => h3.1 (by simp [h])⟩
  rcases hxs with ⟨hx12, hx13, hx14, hx23, hx24, hx34⟩
  have hpair_ne : ∀ u1 v1 u2 v2 : V, u1 ≠ u2 ∧ u1 ≠ v2 ∨ v1 ≠ u2 ∧ v1 ≠ v2 → s(u1, v1) ≠ s(u2, v2) := by
    intro u1 v1 u2 v2 h heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hcnt : ∀ z (L : List V), z ∈ L → 1 ≤ L.count z := fun z L h => List.count_pos_iff.mpr h
  have hdisj_of_cnt : ∀ {a b : V} {M1 M2 : List V},
      (∀ z, M1.count z + (if a = z then 1 else 0) + (if b = z then 1 else 0) + M2.count z ≤ 1) →
      ∀ z ∈ M1, z ∉ a :: M2 ++ [b] := by
    intro a b M1 M2 hc z hz hmem
    have h1 := hc z; have hp := hcnt z M1 hz
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | hm | rfl
    · simp at h1; omega
    · have := hcnt z M2 hm; omega
    · simp at h1; omega
  have hdisj_k : ∀ {a1 b1 a2 b2 : V} {M1 M2 : List V},
      s(a1, b1) ≠ s(a2, b2) →
      (∀ z, M1.count z + (if a2 = z then 1 else 0) + (if b2 = z then 1 else 0) + M2.count z ≤ 1) →
      (∀ z, M2.count z + (if a1 = z then 1 else 0) + (if b1 = z then 1 else 0) + M1.count z ≤ 1) →
      listGraph G (a1 :: M1 ++ [b1]) ⊓ listGraph G (a2 :: M2 ++ [b2]) = ⊥ :=
    fun hne h1 h2 => listGraph_paths_disj hne (hdisj_of_cnt h1) (hdisj_of_cnt h2)
  have hle_c : ∀ z, K.M12.count z + K.M13.count z + K.M14.count z + K.M23.count z + K.M24.count z + K.M34.count z +
      (if K.x1 = z then 1 else 0) + (if K.x2 = z then 1 else 0) + (if K.x3 = z then 1 else 0) + (if K.x4 = z then 1 else 0) ≤ 1 := by
    intro z; have hc := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at hc; omega
  refine ⟨
    hdisj_k (hpair_ne _ _ _ _ (Or.inr ⟨hx12.symm, hx23⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inr ⟨hx12.symm, hx24⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inr ⟨hx13.symm, hx34⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx12, hx13⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx12, hx13⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx12, hx13⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx12, hx14⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx12, hx14⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx12, hx14⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inr ⟨hx23.symm, hx34⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx13, hx14⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx13, hx14⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx13, hx14⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx23, hx24⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega),
    hdisj_k (hpair_ne _ _ _ _ (Or.inl ⟨hx23, hx24⟩)) (fun z => by have := hle_c z; omega) (fun z => by have := hle_c z; omega)⟩

private lemma k4Graph_deg_sum [Fintype V] {G : SimpleGraph V} (K : K4Subdiv G) (v : V) :
    deg (k4Graph K) v =
      deg (listGraph G (K.x1 :: K.M12 ++ [K.x2])) v +
      deg (listGraph G (K.x1 :: K.M13 ++ [K.x3])) v +
      deg (listGraph G (K.x1 :: K.M14 ++ [K.x4])) v +
      deg (listGraph G (K.x2 :: K.M23 ++ [K.x3])) v +
      deg (listGraph G (K.x2 :: K.M24 ++ [K.x4])) v +
      deg (listGraph G (K.x3 :: K.M34 ++ [K.x4])) v := by
  have hsup_inf : ∀ {A B C : SimpleGraph V}, A ⊓ C = ⊥ → B ⊓ C = ⊥ → (A ⊔ B) ⊓ C = ⊥ := by
    intro A B C h1 h2; rw [inf_sup_right, h1, h2, bot_sup_eq]
  rcases k4Graph_paths_disj K with ⟨d01, d02, d12, d03, d13, d23, d04, d14, d24, d34, d05, d15, d25, d35, d45⟩
  unfold k4Graph
  rw [deg_sup_of_disj (hsup_inf (hsup_inf (hsup_inf (hsup_inf d05 d15) d25) d35) d45) v,
      deg_sup_of_disj (hsup_inf (hsup_inf (hsup_inf d04 d14) d24) d34) v,
      deg_sup_of_disj (hsup_inf (hsup_inf d03 d13) d23) v,
      deg_sup_of_disj (hsup_inf d02 d12) v,
      deg_sup_of_disj d01 v]

/-- Degree formula for `k4Graph K` (3 at branch vertices, 2 at internal vertices, 0 outside). -/
private lemma deg_k4Graph [Fintype V] {G : SimpleGraph V} (K : K4Subdiv G) :
    (∀ v, v ∈ ([K.x1, K.x2, K.x3, K.x4] : List V) → deg (k4Graph K) v = 3) ∧
    (∀ v, v ∈ K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34 → deg (k4Graph K) v = 2) ∧
    (∀ v, v ∉ K.x1 :: K.x2 :: K.x3 :: K.x4 :: (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34) →
      deg (k4Graph K) v = 0) := by
  have hnd := K.hall_nodup
  have hnd_all := List.nodup_iff_count_le_one.mp hnd
  rcases k4Graph_path_nodups K with ⟨hnd12, hnd13, hnd14, hnd23, hnd24, hnd34⟩
  have hxs : K.x1 ≠ K.x2 ∧ K.x1 ≠ K.x3 ∧ K.x1 ≠ K.x4 ∧ K.x2 ≠ K.x3 ∧ K.x2 ≠ K.x4 ∧ K.x3 ≠ K.x4 := by
    have h1 := List.nodup_cons.mp hnd; have h2 := List.nodup_cons.mp h1.2; have h3 := List.nodup_cons.mp h2.2
    refine ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]),
            fun h => h2.1 (by simp [h]), fun h => h2.1 (by simp [h]), fun h => h3.1 (by simp [h])⟩
  rcases hxs with ⟨hx12, hx13, hx14, hx23, hx24, hx34⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [k4Graph_deg_sum K v, deg_listGraph_path K.p12 hnd12 v, deg_listGraph_path K.p13 hnd13 v,
        deg_listGraph_path K.p14 hnd14 v, deg_listGraph_path K.p23 hnd23 v,
        deg_listGraph_path K.p24 hnd24 v, deg_listGraph_path K.p34 hnd34 v]
    have hc := hnd_all v; simp only [List.count_cons, List.count_append, beq_iff_eq] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have hnotM : ∀ (L : List V), L.count v = 0 → v ∉ L := fun L h => List.count_eq_zero.mp h
    rcases hv with rfl | rfl | rfl | rfl
    · simp only [true_or, ↓reduceIte, hx12, hx13, hx14, hx12.symm, hx13.symm, hx14.symm, or_self] at hc ⊢
      rw [if_neg (hnotM K.M23 (by omega)), if_neg (hnotM K.M24 (by omega)), if_neg (hnotM K.M34 (by omega))]
    · simp only [true_or, or_true, ↓reduceIte, hx12, hx23, hx24, hx12.symm, hx23.symm, hx24.symm, or_self] at hc ⊢
      rw [if_neg (hnotM K.M13 (by omega)), if_neg (hnotM K.M14 (by omega)), if_neg (hnotM K.M34 (by omega))]
    · simp only [true_or, or_true, ↓reduceIte, hx13, hx23, hx34, hx13.symm, hx23.symm, hx34.symm, or_self] at hc ⊢
      rw [if_neg (hnotM K.M12 (by omega)), if_neg (hnotM K.M14 (by omega)), if_neg (hnotM K.M24 (by omega))]
    · simp only [or_true, ↓reduceIte, hx14, hx24, hx34, hx14.symm, hx24.symm, hx34.symm, or_self] at hc ⊢
      rw [if_neg (hnotM K.M12 (by omega)), if_neg (hnotM K.M13 (by omega)), if_neg (hnotM K.M23 (by omega))]
  · intro v hv
    rw [k4Graph_deg_sum K v, deg_listGraph_path K.p12 hnd12 v, deg_listGraph_path K.p13 hnd13 v,
        deg_listGraph_path K.p14 hnd14 v, deg_listGraph_path K.p23 hnd23 v,
        deg_listGraph_path K.p24 hnd24 v, deg_listGraph_path K.p34 hnd34 v]
    have hc := hnd_all v; simp only [List.count_cons, List.count_append, beq_iff_eq] at hc
    have hpos : ∀ (L : List V), v ∈ L → 1 ≤ L.count v := fun L h => List.count_pos_iff.mpr h
    have hcnt_if : ∀ (L : List V), L.count v ≤ 1 → (if v ∈ L then 2 else 0) = 2 * L.count v := fun L hle => by
      by_cases hL : v ∈ L
      · rw [if_pos hL]; have := hpos L hL; omega
      · rw [if_neg hL, List.count_eq_zero.mpr hL]
    simp only [List.mem_append] at hv
    have h1 : 1 ≤ K.M12.count v + K.M13.count v + K.M14.count v + K.M23.count v + K.M24.count v + K.M34.count v := by
      rcases hv with ((((h | h) | h) | h) | h) | h <;> (have := hpos _ h; omega)
    have hnx1 : v ≠ K.x1 := by intro hEq; subst hEq; simp at hc; omega
    have hnx2 : v ≠ K.x2 := by intro hEq; subst hEq; simp at hc; omega
    have hnx3 : v ≠ K.x3 := by intro hEq; subst hEq; simp at hc; omega
    have hnx4 : v ≠ K.x4 := by intro hEq; subst hEq; simp at hc; omega
    simp only [hnx1, hnx2, hnx3, hnx4, or_self, ↓reduceIte]
    rw [hcnt_if K.M12 (by omega), hcnt_if K.M13 (by omega), hcnt_if K.M14 (by omega),
        hcnt_if K.M23 (by omega), hcnt_if K.M24 (by omega), hcnt_if K.M34 (by omega)]
    omega
  · intro v hv
    rw [k4Graph_deg_sum K v, deg_listGraph_path K.p12 hnd12 v, deg_listGraph_path K.p13 hnd13 v,
        deg_listGraph_path K.p14 hnd14 v, deg_listGraph_path K.p23 hnd23 v,
        deg_listGraph_path K.p24 hnd24 v, deg_listGraph_path K.p34 hnd34 v]
    simp only [List.mem_cons, List.mem_append, not_or] at hv
    rcases hv with ⟨h1, h2, h3, h4, ⟨⟨⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩, hm5⟩, hm6⟩⟩
    simp [h1, h2, h3, h4, hm1, hm2, hm3, hm4, hm5, hm6]

private lemma listGraph_pathBetween_reverse {G : SimpleGraph V} (a b : V) (M : List V) :
    listGraph G (b :: M.reverse ++ [a]) = listGraph G (a :: M ++ [b]) := by
  ext u v
  change (G.Adj u v ∧ s(u, v) ∈ listEdges (b :: M.reverse ++ [a])) ↔
    (G.Adj u v ∧ s(u, v) ∈ listEdges (a :: M ++ [b]))
  rw [listEdges_pathBetween_reverse]

private def k4Subdiv_swap23 {G : SimpleGraph V} (K : K4Subdiv G) : K4Subdiv G where
  x1 := K.x1; x2 := K.x3; x3 := K.x2; x4 := K.x4
  M12 := K.M13; M13 := K.M12; M14 := K.M14
  M23 := K.M23.reverse; M24 := K.M34; M34 := K.M24
  p12 := K.p13; p13 := K.p12; p14 := K.p14
  p23 := by have := adjChain_reverse K.p23; simpa [List.reverse_append] using this
  p24 := K.p34; p34 := K.p24
  hall_nodup := by
    have hperm : (K.x1 :: K.x3 :: K.x2 :: K.x4 ::
        (K.M13 ++ K.M12 ++ K.M14 ++ K.M23.reverse ++ K.M34 ++ K.M24)).Perm
        (K.x1 :: K.x2 :: K.x3 :: K.x4 ::
        (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)) := by
      rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_append, List.count_reverse]; omega
    exact hperm.nodup_iff.mpr K.hall_nodup

private lemma k4Graph_swap23 {G : SimpleGraph V} (K : K4Subdiv G) :
    k4Graph (k4Subdiv_swap23 K) = k4Graph K := by
  unfold k4Graph; dsimp only [k4Subdiv_swap23]
  rw [listGraph_pathBetween_reverse]; ac_rfl

private def k4Subdiv_swap24 {G : SimpleGraph V} (K : K4Subdiv G) : K4Subdiv G where
  x1 := K.x1; x2 := K.x4; x3 := K.x3; x4 := K.x2
  M12 := K.M14; M13 := K.M13; M14 := K.M12
  M23 := K.M34.reverse; M24 := K.M24.reverse; M34 := K.M23.reverse
  p12 := K.p14; p13 := K.p13; p14 := K.p12
  p23 := by have := adjChain_reverse K.p34; simpa [List.reverse_append] using this
  p24 := by have := adjChain_reverse K.p24; simpa [List.reverse_append] using this
  p34 := by have := adjChain_reverse K.p23; simpa [List.reverse_append] using this
  hall_nodup := by
    have hperm : (K.x1 :: K.x4 :: K.x3 :: K.x2 ::
        (K.M14 ++ K.M13 ++ K.M12 ++ K.M34.reverse ++ K.M24.reverse ++ K.M23.reverse)).Perm
        (K.x1 :: K.x2 :: K.x3 :: K.x4 ::
        (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)) := by
      rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_append, List.count_reverse]; omega
    exact hperm.nodup_iff.mpr K.hall_nodup

private lemma k4Graph_swap24 {G : SimpleGraph V} (K : K4Subdiv G) :
    k4Graph (k4Subdiv_swap24 K) = k4Graph K := by
  unfold k4Graph; dsimp only [k4Subdiv_swap24]
  rw [listGraph_pathBetween_reverse, listGraph_pathBetween_reverse, listGraph_pathBetween_reverse]
  ac_rfl

/-- Extract an `IsPathBetween R a b Q` between two vertices of `S` from any cycle in the apex graph `G'` containing `none`. -/
private lemma apex_cycle_to_path {R : SimpleGraph V} {S : List V}
    (G' : SimpleGraph (Option V))
    (hG'_adj : ∀ a b : Option V, G'.Adj a b ↔ match a, b with
      | some u, some w => R.Adj u w
      | none, some u => u ∈ S
      | some u, none => u ∈ S
      | none, none => False)
    {L' : List (Option V)} (hCL' : IsCycleList G' L') (hnone : none ∈ L') :
    ∃ (a b : V) (Q : List V),
      a ∈ S ∧ b ∈ S ∧ IsPathBetween R a b Q ∧
      (∀ e : Sym2 V, e ∈ listEdges (a :: Q ++ [b]) → Sym2.map some e ∈ listEdges (cycleChain L')) ∧
      (∀ w : V, s(none, some w) ∈ listEdges (cycleChain L') ↔ w = a ∨ w = b) := by
  rcases cycle_rotate_to_head hCL' hnone with ⟨T, hCT, _, hTedges⟩
  have hTlen : 2 ≤ T.length := by have := hCT.1; simp at this; omega
  have hnone_notT : none ∉ T := (List.nodup_cons.mp hCT.2.1).1
  let Tv : List V := T.filterMap id
  have hT_eq : T = Tv.map some := by
    have haux : ∀ L : List (Option V), none ∉ L → L = (L.filterMap id).map some := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons x t ih =>
        intro hn
        cases x with
        | none => exact absurd (by simp) hn
        | some z =>
          show some z :: t = some z :: (t.filterMap id).map some
          congr 1; exact ih (fun h => hn (List.mem_cons_of_mem _ h))
    exact haux T hnone_notT
  have hTv_len : 2 ≤ Tv.length := by rw [hT_eq, List.length_map] at hTlen; exact hTlen
  have hTv_nd : Tv.Nodup := by
    have hTnd := (List.nodup_cons.mp hCT.2.1).2
    rw [hT_eq] at hTnd
    exact List.Nodup.of_map some hTnd
  match hTv : Tv with
  | [] => simp at hTv_len
  | [_] => simp at hTv_len
  | a :: rest =>
    have hrest_ne : rest ≠ [] := by
      intro hnil; rw [hnil] at hTv_len; simp at hTv_len
    set b := rest.getLast hrest_ne
    let Q := rest.dropLast
    have hrest_snoc : rest = Q ++ [b] := (List.dropLast_append_getLast hrest_ne).symm
    have hTv_eq : a :: rest = a :: Q ++ [b] := by rw [hrest_snoc]; rfl
    rw [hTv_eq] at hTv_nd hT_eq
    have hchT := hCT.2.2
    dsimp only [cycleChain] at hchT
    rw [hT_eq] at hchT
    have hch_a : a ∈ S := (hG'_adj none (some a)).mp hchT.1
    have hch_body : AdjChain G' ((a :: Q ++ [b]).map some) := adjChain_of_append_left hchT.2
    have hch_R : AdjChain R (a :: Q ++ [b]) := by
      have haux : ∀ L : List V, AdjChain G' (L.map some) → AdjChain R L := by
        intro L; induction L with
        | nil => intro _; trivial
        | cons p t ih => cases t with | nil => intro _; trivial | cons q t' => intro h; exact ⟨(hG'_adj (some p) (some q)).mp h.1, ih h.2⟩
      exact haux (a :: Q ++ [b]) hch_body
    have hch_b : b ∈ S := by
      have h2 : AdjChain G' ((a :: Q ++ [b]).map some ++ [none]) := hchT.2
      have h3 : (a :: Q ++ [b]).map some ++ [none] = (a :: Q).map some ++ [some b, none] := by simp [List.append_assoc]
      rw [h3] at h2; exact (hG'_adj (some b) none).mp (adjChain_of_append_right h2).1
    have hab : a ≠ b := by
      have := List.nodup_append.mp hTv_nd; exact this.2.2 a (by simp) b (by simp)
    have hmap_e : ∀ L : List V, listEdges (L.map some) = (listEdges L).map (Sym2.map some) := by
      intro L; induction L with
      | nil => rfl
      | cons p t ih => cases t with | nil => rfl | cons q t' => simp only [List.map_cons, listEdges, Sym2.map_mk]; congr 1
    have hsub : listEdges (cycleChain (none :: T)) =
        s(none, some a) :: listEdges ((a :: Q ++ [b]).map some) ++ [s(some b, none)] := by
      dsimp only [cycleChain]; rw [hT_eq]
      have h1 : (a :: Q ++ [b]).map some ++ [none] = (a :: Q).map some ++ some b :: [none] := by
        simp [List.append_assoc]
      show s(none, some a) :: listEdges ((a :: Q ++ [b]).map some ++ [none]) = _
      rw [h1, listEdges_append_cons]; simp [listEdges]
    refine ⟨a, b, Q, hch_a, hch_b, ⟨hab, hTv_nd, hch_R⟩, ?_, ?_⟩
    · intro e he
      rw [← hTedges, hsub]; simp only [List.mem_append, List.mem_cons, hmap_e]
      left; right; exact List.mem_map_of_mem he
    · intro w
      rw [← hTedges, hsub]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hmap_e, List.mem_map]
      constructor
      · rintro ((h1 | ⟨e', _, he'⟩) | h2)
        · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact Or.inl (Option.some.inj h)
          · simp at h
        · induction e' using Sym2.ind with | _ u1 u2 =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at he'; rcases he' with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
        · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
          · simp at h
          · exact Or.inr (Option.some.inj h)
      · rintro (rfl | rfl)
        · left; left; rfl
        · right; exact Sym2.eq_swap

/-- Extract two edge-disjoint simple paths `Q1 : x1 → x2` and `Q2 : x3 → x4` in `G \ k4Graph K`
(after possibly swapping `{x2, x3, x4}` in `K`) via `Option V` + Eulerian cycle decomposition. -/
private lemma extract_Q1_Q2 [Fintype V] {G : SimpleGraph V}
    (hdeg : ∀ v, deg G v = 2 ∨ deg G v = 4) (K0 : K4Subdiv G) :
    ∃ (K : K4Subdiv G) (Q1 Q2 : List V),
      IsPathBetween (G \ k4Graph K) K.x1 K.x2 Q1 ∧
      IsPathBetween (G \ k4Graph K) K.x3 K.x4 Q2 ∧
      Disjoint (listEdges (K.x1 :: Q1 ++ [K.x2])).toFinset (listEdges (K.x3 :: Q2 ++ [K.x4])).toFinset ∧
      (∀ z ∈ Q1, z ∉ ([K.x1, K.x2, K.x3, K.x4] : List V)) ∧
      (∀ z ∈ Q2, z ∉ ([K.x1, K.x2, K.x3, K.x4] : List V)) := by
  let H0 := k4Graph K0
  have hH0_le : H0 ≤ G := k4Graph_le K0
  have hdegH0 := deg_k4Graph K0
  have hxs0 : K0.x1 ≠ K0.x2 ∧ K0.x1 ≠ K0.x3 ∧ K0.x1 ≠ K0.x4 ∧ K0.x2 ≠ K0.x3 ∧ K0.x2 ≠ K0.x4 ∧ K0.x3 ≠ K0.x4 := by
    have h1 := List.nodup_cons.mp K0.hall_nodup
    have h2 := List.nodup_cons.mp h1.2
    have h3 := List.nodup_cons.mp h2.2
    exact ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]),
           fun h => h2.1 (by simp [h]), fun h => h2.1 (by simp [h]), fun h => h3.1 (by simp [h])⟩
  rcases hxs0 with ⟨hx12, hx13, hx14, hx23, hx24, hx34⟩
  let R := G \ H0
  have hdegR_branch : ∀ v ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V), deg R v = 1 := by
    intro v hv
    have hsum : deg R v + deg H0 v = deg G v := deg_sdiff hH0_le v
    have h3 : deg H0 v = 3 := hdegH0.1 v hv
    rcases hdeg v with h2 | h4 <;> omega
  have hdegR_other : ∀ v ∉ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V), Even (deg R v) := by
    intro v hv
    have hsum : deg R v + deg H0 v = deg G v := deg_sdiff hH0_le v
    by_cases hM : v ∈ K0.M12 ++ K0.M13 ++ K0.M14 ++ K0.M23 ++ K0.M24 ++ K0.M34
    · have h2 : deg H0 v = 2 := hdegH0.2.1 v hM
      rcases hdeg v with hg | hg
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
    · have h0 : deg H0 v = 0 := hdegH0.2.2 v (by simp only [List.mem_cons, not_or] at hv ⊢; exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hM⟩)
      rcases hdeg v with hg | hg
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
  -- Build Eulerian graph G' on Option V adding apex `none` adjacent to `{some x1..some x4}`
  let G' : SimpleGraph (Option V) :=
    { Adj := fun a b => match a, b with
        | some u, some w => R.Adj u w
        | none, some u => u ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V)
        | some u, none => u ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V)
        | none, none => False
      symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h | exact adj_symm h⟩
      loopless := ⟨fun a h => by cases a; exact h; exact adj_irrefl _ h⟩ }
  have hG'_ev : ∀ a : Option V, Even (deg G' a) := by
    intro a
    cases a with
    | none =>
      have hnb : nbhd G' none = {some K0.x1, some K0.x2, some K0.x3, some K0.x4} := by
        ext b; rw [mem_nbhd]; cases b with
        | none => simp [G']
        | some u => simp [G']
      have hcard : (nbhd G' none).card = 4 := by
        rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        · exact Option.some_injective V |>.ne hx34
        · simp [hx23, hx24]
        · simp [hx12, hx13, hx14]
      unfold deg; rw [hcard]; exact ⟨2, rfl⟩
    | some u =>
      by_cases hu : u ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V)
      · have hnb : nbhd G' (some u) = insert none ((nbhd R u).image some) := by
          ext b; rw [mem_nbhd, Finset.mem_insert, Finset.mem_image]
          cases b with
          | none => simp [G', hu]
          | some w => simp [G', mem_nbhd]
        have hnot : none ∉ (nbhd R u).image some := by simp
        unfold deg; rw [hnb, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (Option.some_injective V)]
        have := hdegR_branch u hu; unfold deg at this; rw [this]; exact ⟨1, rfl⟩
      · have hnb : nbhd G' (some u) = (nbhd R u).image some := by
          ext b; rw [mem_nbhd, Finset.mem_image]
          cases b with
          | none => simp [G', hu]
          | some w => simp [G', mem_nbhd]
        unfold deg; rw [hnb, Finset.card_image_of_injective _ (Option.some_injective V)]
        exact hdegR_other u hu
  rcases hasCycleDecomp_eulerian G' hG'_ev with ⟨_, D', hC', hP', hSup', _⟩
  -- Find the cycle S1' ∈ D' containing s(none, some x1)
  have he1_in : ∃ S1' ∈ D', s(none, some K0.x1) ∈ S1' := (hSup' _).mpr (by rw [mem_efin]; simp [G'])
  rcases he1_in with ⟨S1', hS1'D, he1S1⟩
  rcases isCycleList_of_isCycleEdgeSet (hC' S1' hS1'D) with ⟨L1', hCL1', hL1'eq⟩
  have hpath_of_apex_cycle : ∀ (L' : List (Option V)), IsCycleList G' L' → none ∈ L' →
      ∃ (a b : V) (Q : List V),
        a ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V) ∧
        b ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V) ∧
        IsPathBetween R a b Q ∧
        (∀ e : Sym2 V, e ∈ listEdges (a :: Q ++ [b]) → Sym2.map some e ∈ listEdges (cycleChain L')) ∧
        (∀ w : V, s(none, some w) ∈ listEdges (cycleChain L') ↔ w = a ∨ w = b) :=
    fun L' hCL' hnone => apex_cycle_to_path G' (fun _ _ => Iff.rfl) hCL' hnone
  have hnone_L1 : none ∈ L1' := by
    have he1L : s(none, some K0.x1) ∈ listEdges (cycleChain L1') := (hL1'eq _).mpr he1S1
    have ⟨hn, _⟩ := mem_of_mem_listEdges he1L
    cases L1' with
    | nil => have := hCL1'.1; simp at this
    | cons x t =>
      simp only [cycleChain, List.mem_append, List.mem_singleton] at hn
      rcases hn with h | rfl; exact h; simp
  rcases hpath_of_apex_cycle L1' hCL1' hnone_L1 with ⟨a1, b1, Q1_0, ha1, hb1, hQ1_0, hQ1_e, hQ1_apex⟩
  have hx1_ab : K0.x1 = a1 ∨ K0.x1 = b1 :=
    (hQ1_apex K0.x1).mp ((hL1'eq _).mpr he1S1)
  -- Normalize Q1_0 to start at x1 and end at y1 ∈ {x2, x3, x4}
  have hQ1_norm : ∃ (y1 : V) (Q1 : List V), y1 ∈ ([K0.x2, K0.x3, K0.x4] : List V) ∧
      IsPathBetween R K0.x1 y1 Q1 ∧
      (∀ e : Sym2 V, e ∈ listEdges (K0.x1 :: Q1 ++ [y1]) → Sym2.map some e ∈ S1') ∧
      (∀ w : V, s(none, some w) ∈ S1' ↔ w = K0.x1 ∨ w = y1) := by
    rcases hx1_ab with rfl | rfl
    · refine ⟨b1, Q1_0, ?_, hQ1_0, fun e he => (hL1'eq _).mp (hQ1_e e he),
        fun w => by rw [← hL1'eq]; exact hQ1_apex w⟩
      exact (List.mem_cons.mp hb1).resolve_left hQ1_0.1.symm
    · refine ⟨a1, Q1_0.reverse, ?_, isPathBetween_reverse hQ1_0,
        fun e he => (hL1'eq _).mp (hQ1_e e ((listEdges_pathBetween_reverse _ _ _ _).mp he)),
        fun w => by rw [← hL1'eq, hQ1_apex w]; tauto⟩
      exact (List.mem_cons.mp ha1).resolve_left hQ1_0.1
  rcases hQ1_norm with ⟨y1, Q1, hy1_mem, hQ1, hQ1_S1, hS1_apex⟩
  -- Now pick z1 ∈ {x2, x3, x4} \ {y1}, find its cycle S2' ≠ S1', which must connect the remaining 2 branch vertices!
  have hpick_other : ∃ z1 z2 : V, ([K0.x2, K0.x3, K0.x4] : List V).Perm [y1, z1, z2] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1_mem
    rcases hy1_mem with rfl | rfl | rfl
    · exact ⟨K0.x3, K0.x4, List.Perm.refl _⟩
    · exact ⟨K0.x2, K0.x4, List.Perm.swap _ _ _⟩
    · exact ⟨K0.x2, K0.x3, by rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; omega⟩
  rcases hpick_other with ⟨z1, z2, hperm_234⟩
  have hz1_in : z1 ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V) :=
    List.mem_cons_of_mem _ (hperm_234.symm.mem_iff.mp (by simp))
  have hz2_in : z2 ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V) :=
    List.mem_cons_of_mem _ (hperm_234.symm.mem_iff.mp (by simp))
  have hnd_yzz : ([y1, z1, z2] : List V).Nodup := by
    have h1 : ([K0.x2, K0.x3, K0.x4] : List V).Nodup := by simp [hx23, hx24, hx34]
    exact hperm_234.nodup_iff.mp h1
  have hy1_ne_z1 : y1 ≠ z1 := fun h => (List.nodup_cons.mp hnd_yzz).1 (by simp [h])
  have hy1_ne_z2 : y1 ≠ z2 := fun h => (List.nodup_cons.mp hnd_yzz).1 (by simp [h])
  have hz1_ne_x1 : z1 ≠ K0.x1 := fun h => by
    have := hperm_234.symm.mem_iff.mp (show z1 ∈ [y1, z1, z2] by simp)
    simp [h, hx12, hx13, hx14] at this
  have he2_in : ∃ S2' ∈ D', s(none, some z1) ∈ S2' := (hSup' _).mpr (mem_efin.mpr hz1_in)
  rcases he2_in with ⟨S2', hS2'D, he2S2⟩
  have hS12_ne : S1' ≠ S2' := by
    intro hEq; subst hEq
    rcases (hS1_apex z1).mp he2S2 with h | h
    · exact hz1_ne_x1 h
    · exact hy1_ne_z1 h.symm
  have hS12_disj : Disjoint S1' S2' := hP' hS1'D hS2'D hS12_ne
  rcases isCycleList_of_isCycleEdgeSet (hC' S2' hS2'D) with ⟨L2', hCL2', hL2'eq⟩
  have hnone_L2 : none ∈ L2' := by
    have he2L : s(none, some z1) ∈ listEdges (cycleChain L2') := (hL2'eq _).mpr he2S2
    have ⟨hn, _⟩ := mem_of_mem_listEdges he2L
    cases L2' with
    | nil => have := hCL2'.1; simp at this
    | cons x t =>
      simp only [cycleChain, List.mem_append, List.mem_singleton] at hn
      rcases hn with h | rfl; exact h; simp
  rcases hpath_of_apex_cycle L2' hCL2' hnone_L2 with ⟨a2, b2, Q2_0, ha2, hb2, hQ2_0, hQ2_e, hQ2_apex⟩
  have hQ2_norm : ∃ Q2 : List V, IsPathBetween R z1 z2 Q2 ∧
      (∀ e : Sym2 V, e ∈ listEdges (z1 :: Q2 ++ [z2]) → Sym2.map some e ∈ S2') := by
    have hz1_ab : z1 = a2 ∨ z1 = b2 := (hQ2_apex z1).mp ((hL2'eq _).mpr he2S2)
    have hnot_x1y1 : ∀ w, s(none, some w) ∈ S2' → w ≠ K0.x1 ∧ w ≠ y1 := fun w hw =>
      ⟨fun hEq => Finset.disjoint_left.mp hS12_disj ((hS1_apex w).mpr (Or.inl hEq)) hw,
       fun hEq => Finset.disjoint_left.mp hS12_disj ((hS1_apex w).mpr (Or.inr hEq)) hw⟩
    have hother_is_z2 : ∀ w, w ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V) → w ≠ z1 →
        s(none, some w) ∈ S2' → w = z2 := by
      intro w hw hwz1 hws2
      rcases hnot_x1y1 w hws2 with ⟨hwx1, hwy1⟩
      have hw234 : w ∈ ([K0.x2, K0.x3, K0.x4] : List V) := (List.mem_cons.mp hw).resolve_left hwx1
      have hwyzz := hperm_234.mem_iff.mp hw234
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwyzz
      rcases hwyzz with rfl | rfl | rfl
      · exact absurd rfl hwy1
      · exact absurd rfl hwz1
      · rfl
    rcases hz1_ab with rfl | rfl
    · have hb2_eq : b2 = z2 := hother_is_z2 b2 hb2 hQ2_0.1.symm
        ((hL2'eq _).mp ((hQ2_apex b2).mpr (Or.inr rfl)))
      subst hb2_eq
      exact ⟨Q2_0, hQ2_0, fun e he => (hL2'eq _).mp (hQ2_e e he)⟩
    · have ha2_eq : a2 = z2 := hother_is_z2 a2 ha2 hQ2_0.1
        ((hL2'eq _).mp ((hQ2_apex a2).mpr (Or.inl rfl)))
      subst ha2_eq
      exact ⟨Q2_0.reverse, isPathBetween_reverse hQ2_0,
        fun e he => (hL2'eq _).mp (hQ2_e e ((listEdges_pathBetween_reverse _ _ _ _).mp he))⟩
  rcases hQ2_norm with ⟨Q2, hQ2, hQ2_S2⟩
  -- Edge disjointness of Q1 and Q2
  have hQ12_disj : Disjoint (listEdges (K0.x1 :: Q1 ++ [y1])).toFinset (listEdges (z1 :: Q2 ++ [z2])).toFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact Finset.disjoint_left.mp hS12_disj (hQ1_S1 e (List.mem_toFinset.mp h1)) (hQ2_S2 e (List.mem_toFinset.mp h2))
  -- Internal vertices of Q1, Q2 avoid {x1, x2, x3, x4} since deg R = 1 at branch vertices!
  have hint_avoid : ∀ {a b : V} {Q : List V}, IsPathBetween R a b Q →
      ∀ z ∈ Q, z ∉ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V) := by
    intro a b Q hQ z hz hbr
    have hdeg1 := hdegR_branch z hbr
    have hdeg2 : deg (listGraph R (a :: Q ++ [b])) z = 2 := by
      rw [deg_listGraph_path hQ.2.2 hQ.2.1 z]
      have ha : z ≠ a := fun h => by have hnd := hQ.2.1; rw [List.cons_append, List.nodup_cons] at hnd; exact hnd.1 (List.mem_append_left [b] (h ▸ hz))
      have hb : z ≠ b := fun h => by
        have := List.nodup_append.mp hQ.2.1; exact this.2.2 z (List.mem_cons_of_mem a hz) b (by simp) h
      simp [ha, hb, hz]
    have hle := deg_mono (listGraph_le (G := R) (a :: Q ++ [b])) z
    omega
  -- Permute K0's {x2, x3, x4} so K.x2 = y1, K.x3 = z1, K.x4 = z2 (same k4Graph!)
  have hswap23 : ∀ K : K4Subdiv G, ∃ K' : K4Subdiv G,
      K'.x1 = K.x1 ∧ K'.x2 = K.x3 ∧ K'.x3 = K.x2 ∧ K'.x4 = K.x4 ∧ k4Graph K' = k4Graph K :=
    fun K => ⟨k4Subdiv_swap23 K, rfl, rfl, rfl, rfl, k4Graph_swap23 K⟩
  have hswap24 : ∀ K : K4Subdiv G, ∃ K' : K4Subdiv G,
      K'.x1 = K.x1 ∧ K'.x2 = K.x4 ∧ K'.x3 = K.x3 ∧ K'.x4 = K.x2 ∧ k4Graph K' = k4Graph K :=
    fun K => ⟨k4Subdiv_swap24 K, rfl, rfl, rfl, rfl, k4Graph_swap24 K⟩
  -- Match which of {x2, x3, x4} is y1! (And optionally reverse Q2 if z1, z2 swapped!)
  have hfinish : ∀ (K : K4Subdiv G), K.x1 = K0.x1 → K.x2 = y1 →
      ((K.x3 = z1 ∧ K.x4 = z2) ∨ (K.x3 = z2 ∧ K.x4 = z1)) → k4Graph K = H0 →
      ∃ (K' : K4Subdiv G) (Q1' Q2' : List V),
        IsPathBetween (G \ k4Graph K') K'.x1 K'.x2 Q1' ∧
        IsPathBetween (G \ k4Graph K') K'.x3 K'.x4 Q2' ∧
        Disjoint (listEdges (K'.x1 :: Q1' ++ [K'.x2])).toFinset (listEdges (K'.x3 :: Q2' ++ [K'.x4])).toFinset ∧
        (∀ z ∈ Q1', z ∉ ([K'.x1, K'.x2, K'.x3, K'.x4] : List V)) ∧
        (∀ z ∈ Q2', z ∉ ([K'.x1, K'.x2, K'.x3, K'.x4] : List V)) := by
    intro K hk1 hk2 hk34 hkg
    have hmem_eq : ∀ z, z ∈ ([K.x1, K.x2, K.x3, K.x4] : List V) ↔ z ∈ ([K0.x1, K0.x2, K0.x3, K0.x4] : List V) := by
      intro z; rw [hk1, hk2]
      rcases hk34 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
      · exact (hperm_234.symm.cons K0.x1).mem_iff
      · have hsw : ([y1, z2, z1] : List V).Perm [y1, z1, z2] := List.Perm.cons y1 (List.Perm.swap _ _ _)
        exact ((hsw.trans hperm_234.symm).cons K0.x1).mem_iff
    rcases hk34 with ⟨hk3, hk4⟩ | ⟨hk3, hk4⟩
    · refine ⟨K, Q1, Q2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk1, hk2, hkg]; exact hQ1
      · rw [hk3, hk4, hkg]; exact hQ2
      · rw [hk1, hk2, hk3, hk4]; exact hQ12_disj
      · intro z hz h; exact hint_avoid hQ1 z hz ((hmem_eq z).mp h)
      · intro z hz h; exact hint_avoid hQ2 z hz ((hmem_eq z).mp h)
    · refine ⟨K, Q1, Q2.reverse, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk1, hk2, hkg]; exact hQ1
      · rw [hk3, hk4, hkg]; exact isPathBetween_reverse hQ2
      · rw [hk1, hk2, hk3, hk4]
        rw [Finset.disjoint_left]; intro e h1 h2
        exact Finset.disjoint_left.mp hQ12_disj h1
          (List.mem_toFinset.mpr ((listEdges_pathBetween_reverse _ _ _ _).mp (List.mem_toFinset.mp h2)))
      · intro z hz h; exact hint_avoid hQ1 z hz ((hmem_eq z).mp h)
      · intro z hz h; exact hint_avoid hQ2 z (List.mem_reverse.mp hz) ((hmem_eq z).mp h)
  have hz12 : z1 ≠ z2 := fun hEq => (List.nodup_cons.mp (List.nodup_cons.mp hnd_yzz).2).1 (by simp [hEq])
  have hpair_perm : ∀ a b : V, ([a, b] : List V).Perm [z1, z2] → (a = z1 ∧ b = z2) ∨ (a = z2 ∧ b = z1) := by
    intro a b hp
    have h1 : z1 ∈ ([a, b] : List V) := hp.symm.mem_iff.mp (by simp)
    have h2 : z2 ∈ ([a, b] : List V) := hp.symm.mem_iff.mp (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact absurd h.symm hz12
    · exact Or.inl ⟨rfl, h.symm⟩
    · exact Or.inr ⟨h.symm, rfl⟩
    · exact absurd h.symm hz12
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1_mem
  rcases hy1_mem with rfl | rfl | rfl
  · exact hfinish K0 rfl rfl (hpair_perm K0.x3 K0.x4 ((List.perm_cons K0.x2).mp hperm_234)) rfl
  · rcases hswap23 K0 with ⟨K1, hk1, hk2, hk3, hk4, hkg⟩
    refine hfinish K1 hk1 hk2 ?_ hkg
    rw [hk3, hk4]
    exact hpair_perm K0.x2 K0.x4 ((List.perm_cons K0.x3).mp ((List.Perm.swap _ _ _).trans hperm_234))
  · rcases hswap24 K0 with ⟨K1, hk1, hk2, hk3, hk4, hkg⟩
    refine hfinish K1 hk1 hk2 ?_ hkg
    rw [hk3, hk4]
    have hrot : ([K0.x4, K0.x3, K0.x2] : List V).Perm [K0.x2, K0.x3, K0.x4] := by
      rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; omega
    exact hpair_perm K0.x3 K0.x2 ((List.perm_cons K0.x4).mp (hrot.trans hperm_234))

/-- A triangle of 3 internally disjoint paths forms 1 cycle. -/
private lemma k4_tri_cycle [Fintype V] {G : SimpleGraph V}
    {a b c : V} {Mab Mbc Mca : List V}
    (h1 : IsPathBetween G a b Mab) (h2 : IsPathBetween G b c Mbc) (h3 : IsPathBetween G c a Mca)
    (hnd3 : (a :: b :: c :: (Mab ++ Mbc ++ Mca)).Nodup) :
    HasCycleDecomp (listGraph G (a :: Mab ++ [b]) ⊔ listGraph G (b :: Mbc ++ [c]) ⊔ listGraph G (c :: Mca ++ [a])) 1 := by
  have hcnt := List.nodup_iff_count_le_one.mp hnd3
  have h12 := concat2_path h1 h2 h3.1.symm
    (fun h => by have hc := hcnt a; have hp := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega)
    (fun h => by have hc := hcnt c; have hp := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega)
    (fun w hw1 hw2 => by have hc := hcnt w; have hp1 := List.count_pos_iff.mpr hw1; have hp2 := List.count_pos_iff.mpr hw2; simp only [List.count_cons, List.count_append, beq_iff_eq] at hc; omega)
  have h3r := isPathBetween_reverse h3
  have hedisj : Disjoint (listEdges (a :: (Mab ++ b :: Mbc) ++ [c])).toFinset
      (listEdges (a :: Mca.reverse ++ [c])).toFinset := by
    rw [Finset.disjoint_left]; intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      have ⟨hu1, hv1⟩ := mem_of_mem_listEdges (List.mem_toFinset.mp he1)
      have ⟨hu2, hv2⟩ := mem_of_mem_listEdges (List.mem_toFinset.mp he2)
      have huv : u ≠ v := adj_ne (adj_of_mem_listEdges h12.1.2.2 (List.mem_toFinset.mp he1))
      have hu_ac : u = a ∨ u = c := by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_reverse] at hu1 hu2
        rcases hu2 with rfl | hca | rfl; exact Or.inl rfl
        · exfalso; have hc := hcnt u; have hp := List.count_pos_iff.mpr hca; simp only [List.count_cons, List.count_append, beq_iff_eq] at hc
          rcases hu1 with rfl | ((hm | rfl | hm) | rfl)
          · simp only [↓reduceIte] at hc; omega
          · have := List.count_pos_iff.mpr hm; omega
          · simp only [↓reduceIte] at hc; omega
          · have := List.count_pos_iff.mpr hm; omega
          · simp only [↓reduceIte] at hc; omega
        · exact Or.inr rfl
      have hv_ac : v = a ∨ v = c := by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_reverse] at hv1 hv2
        rcases hv2 with rfl | hca | rfl; exact Or.inl rfl
        · exfalso; have hc := hcnt v; have hp := List.count_pos_iff.mpr hca; simp only [List.count_cons, List.count_append, beq_iff_eq] at hc
          rcases hv1 with rfl | ((hm | rfl | hm) | rfl)
          · simp only [↓reduceIte] at hc; omega
          · have := List.count_pos_iff.mpr hm; omega
          · simp only [↓reduceIte] at hc; omega
          · have := List.count_pos_iff.mpr hm; omega
          · simp only [↓reduceIte] at hc; omega
        · exact Or.inr rfl
      have he1' : s(u, v) ∈ listEdges (a :: Mab ++ [b]) ∨ s(u, v) ∈ listEdges (b :: Mbc ++ [c]) := by
        have := isPathBetween_split h12.1
        rw [List.mem_toFinset, this.2.2, List.mem_append] at he1; exact he1
      rcases he1' with h_ab | h_bc
      · have ⟨hu', hv'⟩ := mem_of_mem_listEdges h_ab
        have hc_in : c ∈ a :: Mab ++ [b] := by rcases hu_ac with rfl | rfl <;> rcases hv_ac with rfl | rfl <;> first | exact absurd rfl huv | assumption
        have hc := hcnt c; simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
        simp only [List.count_cons, List.count_append, beq_iff_eq] at hc
        rcases hc_in with h | h | h
        · rw [h] at hc; simp only [eq_self, ↓reduceIte] at hc; omega
        · have := List.count_pos_iff.mpr h; simp only [↓reduceIte] at hc; omega
        · rw [h] at hc; simp only [eq_self, ↓reduceIte] at hc; omega
      · have ⟨hu', hv'⟩ := mem_of_mem_listEdges h_bc
        have ha_in : a ∈ b :: Mbc ++ [c] := by rcases hu_ac with rfl | rfl <;> rcases hv_ac with rfl | rfl <;> first | exact absurd rfl huv | assumption
        have hc := hcnt a; simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha_in
        simp only [List.count_cons, List.count_append, beq_iff_eq] at hc
        rcases ha_in with h | h | h
        · rw [h] at hc; simp only [eq_self, ↓reduceIte] at hc; omega
        · have := List.count_pos_iff.mpr h; simp only [↓reduceIte] at hc; omega
        · rw [h] at hc; simp only [eq_self, ↓reduceIte] at hc; omega
  have hvdisj : Disjoint (Mab ++ b :: Mbc).toFinset Mca.reverse.toFinset := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [List.mem_toFinset] at hz1 hz2; rw [List.mem_reverse] at hz2
    have hc := hcnt z; have hp2 := List.count_pos_iff.mpr hz2
    simp only [List.mem_append, List.mem_cons] at hz1
    simp only [List.count_cons, List.count_append, beq_iff_eq] at hc
    rcases hz1 with hm | rfl | hm
    · have hp1 := List.count_pos_iff.mpr hm; omega
    · simp only [↓reduceIte] at hc; omega
    · have hp1 := List.count_pos_iff.mpr hm; omega
  have hdec := two_paths_disjoint_cycle h12.1 h3r hedisj hvdisj
  rwa [h12.2, listGraph_pathBetween_reverse] at hdec

/-- Build cycle decompositions `D1, D2` of `Hstar = k4Graph K ⊔ gQ1 ⊔ gQ2`. -/
private lemma step4_decomps_12 [Fintype V] {G : SimpleGraph V}
    (K : K4Subdiv G) (Q1 Q2 : List V)
    (hQ1 : IsPathBetween (G \ k4Graph K) K.x1 K.x2 Q1)
    (hQ2 : IsPathBetween (G \ k4Graph K) K.x3 K.x4 Q2)
    (hQ12_disj : Disjoint (listEdges (K.x1 :: Q1 ++ [K.x2])).toFinset (listEdges (K.x3 :: Q2 ++ [K.x4])).toFinset)
    (hQ1_av : ∀ z ∈ Q1, z ∉ ([K.x1, K.x2, K.x3, K.x4] : List V))
    (hQ2_av : ∀ z ∈ Q2, z ∉ ([K.x1, K.x2, K.x3, K.x4] : List V)) :
    let Hstar := k4Graph K ⊔ listGraph G (K.x1 :: Q1 ++ [K.x2]) ⊔ listGraph G (K.x3 :: Q2 ++ [K.x4])
    let s12_2 := (K.M12.toFinset ∩ Q2.toFinset).card
    let s13_1 := (K.M13.toFinset ∩ Q1.toFinset).card; let s13_2 := (K.M13.toFinset ∩ Q2.toFinset).card
    let s14_1 := (K.M14.toFinset ∩ Q1.toFinset).card; let s14_2 := (K.M14.toFinset ∩ Q2.toFinset).card
    let s23_1 := (K.M23.toFinset ∩ Q1.toFinset).card; let s23_2 := (K.M23.toFinset ∩ Q2.toFinset).card
    let s24_1 := (K.M24.toFinset ∩ Q1.toFinset).card; let s24_2 := (K.M24.toFinset ∩ Q2.toFinset).card
    let s34_1 := (K.M34.toFinset ∩ Q1.toFinset).card
    HasCycleDecomp Hstar (2 + s14_1 + s34_1 + s23_1 + s13_2 + s12_2 + s24_2) ∧
    HasCycleDecomp Hstar (2 + s13_1 + s34_1 + s24_1 + s23_2 + s12_2 + s14_2) := by
  intro Hstar s12_2 s13_1 s13_2 s14_1 s14_2 s23_1 s23_2 s24_1 s24_2 s34_1
  let H := k4Graph K
  have hQ1G : IsPathBetween G K.x1 K.x2 Q1 := ⟨hQ1.1, hQ1.2.1, adjChain_mono sdiff_le hQ1.2.2⟩
  have hQ2G : IsPathBetween G K.x3 K.x4 Q2 := ⟨hQ2.1, hQ2.2.1, adjChain_mono sdiff_le hQ2.2.2⟩
  let gQ1 := listGraph G (K.x1 :: Q1 ++ [K.x2])
  let gQ2 := listGraph G (K.x3 :: Q2 ++ [K.x4])
  let gP12 := listGraph G (K.x1 :: K.M12 ++ [K.x2])
  let gP13 := listGraph G (K.x1 :: K.M13 ++ [K.x3])
  let gP14 := listGraph G (K.x1 :: K.M14 ++ [K.x4])
  let gP23 := listGraph G (K.x2 :: K.M23 ++ [K.x3])
  let gP24 := listGraph G (K.x2 :: K.M24 ++ [K.x4])
  let gP34 := listGraph G (K.x3 :: K.M34 ++ [K.x4])
  have hHQ1_disj : H ⊓ gQ1 = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro hH ⟨_, hq⟩; exact (adj_of_mem_listEdges hQ1.2.2 hq).2 hH
  have hHQ2_disj : H ⊓ gQ2 = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro hH ⟨_, hq⟩; exact (adj_of_mem_listEdges hQ2.2.2 hq).2 hH
  have hQ12_inf : gQ1 ⊓ gQ2 = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro ⟨_, h1⟩ ⟨_, h2⟩
    exact Finset.disjoint_left.mp hQ12_disj (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
  have hndK := K.hall_nodup
  have hnd_all := List.nodup_iff_count_le_one.mp hndK
  have hxs : K.x1 ≠ K.x2 ∧ K.x1 ≠ K.x3 ∧ K.x1 ≠ K.x4 ∧ K.x2 ≠ K.x3 ∧ K.x2 ≠ K.x4 ∧ K.x3 ≠ K.x4 := by
    have h1 := List.nodup_cons.mp hndK; have h2 := List.nodup_cons.mp h1.2; have h3 := List.nodup_cons.mp h2.2
    exact ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]),
           fun h => h2.1 (by simp [h]), fun h => h2.1 (by simp [h]), fun h => h3.1 (by simp [h])⟩
  rcases hxs with ⟨hx12, hx13, hx14, hx23, hx24, hx34⟩
  rcases k4Graph_path_nodups K with ⟨hnd12, hnd13, hnd14, hnd23, hnd24, hnd34⟩
  have hP12 : IsPathBetween G K.x1 K.x2 K.M12 := ⟨hx12, hnd12, K.p12⟩
  have hP13 : IsPathBetween G K.x1 K.x3 K.M13 := ⟨hx13, hnd13, K.p13⟩
  have hP14 : IsPathBetween G K.x1 K.x4 K.M14 := ⟨hx14, hnd14, K.p14⟩
  have hP23 : IsPathBetween G K.x2 K.x3 K.M23 := ⟨hx23, hnd23, K.p23⟩
  have hP24 : IsPathBetween G K.x2 K.x4 K.M24 := ⟨hx24, hnd24, K.p24⟩
  have hP34 : IsPathBetween G K.x3 K.x4 K.M34 := ⟨hx34, hnd34, K.p34⟩
  have hpair_Q1 : ∀ (P_M : List V), IsPathBetween G K.x1 K.x2 P_M →
      listGraph G (K.x1 :: P_M ++ [K.x2]) ≤ H →
      HasCycleDecomp (listGraph G (K.x1 :: P_M ++ [K.x2]) ⊔ gQ1) ((P_M.toFinset ∩ Q1.toFinset).card + 1) := by
    intro P_M hPM hleH
    have hedisj : Disjoint (listEdges (K.x1 :: P_M ++ [K.x2])).toFinset (listEdges (K.x1 :: Q1 ++ [K.x2])).toFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        have h1 : H.Adj u v := hleH ⟨adj_of_mem_listEdges hPM.2.2 (List.mem_toFinset.mp he1), List.mem_toFinset.mp he1⟩
        have h2 : gQ1.Adj u v := ⟨adj_of_mem_listEdges hQ1G.2.2 (List.mem_toFinset.mp he2), List.mem_toFinset.mp he2⟩
        have : (H ⊓ gQ1).Adj u v := ⟨h1, h2⟩
        rw [hHQ1_disj] at this; exact this
    exact two_paths_cycle_decomp _ hPM hQ1G hedisj le_rfl
  have hpair_Q2 : ∀ (P_M : List V), IsPathBetween G K.x3 K.x4 P_M →
      listGraph G (K.x3 :: P_M ++ [K.x4]) ≤ H →
      HasCycleDecomp (listGraph G (K.x3 :: P_M ++ [K.x4]) ⊔ gQ2) ((P_M.toFinset ∩ Q2.toFinset).card + 1) := by
    intro P_M hPM hleH
    have hedisj : Disjoint (listEdges (K.x3 :: P_M ++ [K.x4])).toFinset (listEdges (K.x3 :: Q2 ++ [K.x4])).toFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        have h1 : H.Adj u v := hleH ⟨adj_of_mem_listEdges hPM.2.2 (List.mem_toFinset.mp he1), List.mem_toFinset.mp he1⟩
        have h2 : gQ2.Adj u v := ⟨adj_of_mem_listEdges hQ2G.2.2 (List.mem_toFinset.mp he2), List.mem_toFinset.mp he2⟩
        have : (H ⊓ gQ2).Adj u v := ⟨h1, h2⟩
        rw [hHQ2_disj] at this; exact this
    exact two_paths_cycle_decomp _ hPM hQ2G hedisj le_rfl
  have hcard_inter_K : ∀ (L1 L2 : List V) (x : V) (Q : List V), x ∉ Q →
      ((L1 ++ x :: L2).toFinset ∩ Q.toFinset).card ≤ (L1.toFinset ∩ Q.toFinset).card + (L2.toFinset ∩ Q.toFinset).card := by
    intro L1 L2 x Q hxQ
    have hsub : (L1 ++ x :: L2).toFinset ∩ Q.toFinset ⊆ (L1.toFinset ∩ Q.toFinset) ∪ (L2.toFinset ∩ Q.toFinset) := by
      intro z hz
      simp only [Finset.mem_inter, List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_union] at hz ⊢
      rcases hz with ⟨h1 | rfl | h2, hq⟩
      · exact Or.inl ⟨h1, hq⟩
      · exact absurd hq hxQ
      · exact Or.inr ⟨h2, hq⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsup_inf : ∀ {A B C : SimpleGraph V}, A ⊓ C = ⊥ → B ⊓ C = ⊥ → (A ⊔ B) ⊓ C = ⊥ := fun h1 h2 => by
    rw [inf_sup_right, h1, h2, bot_sup_eq]
  have hsup_inf_r : ∀ {A B C : SimpleGraph V}, A ⊓ B = ⊥ → A ⊓ C = ⊥ → A ⊓ (B ⊔ C) = ⊥ := fun h1 h2 => by
    rw [inf_sup_left, h1, h2, bot_sup_eq]
  have hp_leH : gP12 ≤ H ∧ gP13 ≤ H ∧ gP14 ≤ H ∧ gP23 ≤ H ∧ gP24 ≤ H ∧ gP34 ≤ H := by
    dsimp only [H, k4Graph, gP12, gP13, gP14, gP23, gP24, gP34]
    exact ⟨le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))),
           le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))),
           le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)),
           le_sup_right.trans (le_sup_left.trans le_sup_left),
           le_sup_right.trans le_sup_left, le_sup_right⟩
  have hdisj_Q1 := fun {X : SimpleGraph V} (hle : X ≤ H) => le_bot_iff.mp ((inf_le_inf_right gQ1 hle).trans hHQ1_disj.le)
  have hdisj_Q2 := fun {X : SimpleGraph V} (hle : X ≤ H) => le_bot_iff.mp ((inf_le_inf_right gQ2 hle).trans hHQ2_disj.le)
  have q1_12 := hdisj_Q1 hp_leH.1; have q1_13 := hdisj_Q1 hp_leH.2.1; have q1_14 := hdisj_Q1 hp_leH.2.2.1
  have q1_23 := hdisj_Q1 hp_leH.2.2.2.1; have q1_24 := hdisj_Q1 hp_leH.2.2.2.2.1; have q1_34 := hdisj_Q1 hp_leH.2.2.2.2.2
  have q2_12 := hdisj_Q2 hp_leH.1; have q2_13 := hdisj_Q2 hp_leH.2.1; have q2_14 := hdisj_Q2 hp_leH.2.2.1
  have q2_23 := hdisj_Q2 hp_leH.2.2.2.1; have q2_24 := hdisj_Q2 hp_leH.2.2.2.2.1; have q2_34 := hdisj_Q2 hp_leH.2.2.2.2.2
  have hQ1_n3 : K.x3 ∉ Q1 := fun h => hQ1_av _ h (by simp)
  have hQ1_n4 : K.x4 ∉ Q1 := fun h => hQ1_av _ h (by simp)
  have hQ2_n1 : K.x1 ∉ Q2 := fun h => hQ2_av _ h (by simp)
  have hQ2_n2 : K.x2 ∉ Q2 := fun h => hQ2_av _ h (by simp)
  have hrev_cnt : ∀ (M Q : List V), (M.reverse.toFinset ∩ Q.toFinset).card = (M.toFinset ∩ Q.toFinset).card := by
    intro M Q; congr 1; ext z; simp
  have hnot_M : ∀ (L : List V) (x : V), (∀ z, (if x = z then 1 else 0) + L.count z ≤ 1) → x ∉ L := fun L x hc hx => by
    have h1 := hc x; have h2 := List.count_pos_iff.mpr hx; simp only [↓reduceIte] at h1; omega
  have hdisj_L : ∀ (L1 L2 : List V), (∀ z, L1.count z + L2.count z ≤ 1) → ∀ z ∈ L1, z ∉ L2 := fun L1 L2 hc z h1 h2 => by
    have := hc z; have := List.count_pos_iff.mpr h1; have := List.count_pos_iff.mpr h2; omega
  rcases k4Graph_paths_disj K with ⟨d01, d02, d12, d03, d13, d23, d04, d14, d24, d34, d05, d15, d25, d35, d45⟩
  have hD1 : HasCycleDecomp Hstar (2 + s14_1 + s34_1 + s23_1 + s13_2 + s12_2 + s24_2) := by
    have h143 := concat2_path hP14 (isPathBetween_reverse hP34) hx13
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have h1432 := concat2_path h143.1 (isPathBetween_reverse hP23) hx12
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have hg1 : listGraph G (K.x1 :: ((K.M14 ++ K.x4 :: K.M34.reverse) ++ K.x3 :: K.M23.reverse) ++ [K.x2]) = gP14 ⊔ gP34 ⊔ gP23 := by
      rw [h1432.2, h143.2, listGraph_pathBetween_reverse, listGraph_pathBetween_reverse]
    have h312 := concat2_path (isPathBetween_reverse hP13) hP12 hx23.symm
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have h3124 := concat2_path h312.1 hP24 hx34
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have hg2 : listGraph G (K.x3 :: ((K.M13.reverse ++ K.x1 :: K.M12) ++ K.x2 :: K.M24) ++ [K.x4]) = gP13 ⊔ gP12 ⊔ gP24 := by
      rw [h3124.2, h312.2, listGraph_pathBetween_reverse]
    have hd1 := hpair_Q1 _ h1432.1 (by rw [hg1]; exact sup_le (sup_le hp_leH.2.2.1 hp_leH.2.2.2.2.2) hp_leH.2.2.2.1)
    have hd2 := hpair_Q2 _ h3124.1 (by rw [hg2]; exact sup_le (sup_le hp_leH.2.1 hp_leH.1) hp_leH.2.2.2.2.1)
    rw [hg1] at hd1; rw [hg2] at hd2
    have hinf12 : (gP14 ⊔ gP34 ⊔ gP23 ⊔ gQ1) ⊓ (gP13 ⊔ gP12 ⊔ gP24 ⊔ gQ2) = ⊥ := by
      repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hu := hasCycleDecomp_union hinf12 hd1 hd2
    have hEq : (gP14 ⊔ gP34 ⊔ gP23 ⊔ gQ1) ⊔ (gP13 ⊔ gP12 ⊔ gP24 ⊔ gQ2) = Hstar := by
      dsimp only [Hstar, H, k4Graph, gP12, gP13, gP14, gP23, gP24, gP34, gQ1, gQ2]; ac_rfl
    rw [hEq] at hu
    have hc1 := hcard_inter_K (K.M14 ++ K.x4 :: K.M34.reverse) K.M23.reverse K.x3 Q1 hQ1_n3
    have hc1' := hcard_inter_K K.M14 K.M34.reverse K.x4 Q1 hQ1_n4
    have hc2 := hcard_inter_K (K.M13.reverse ++ K.x1 :: K.M12) K.M24 K.x2 Q2 hQ2_n2
    have hc2' := hcard_inter_K K.M13.reverse K.M12 K.x1 Q2 hQ2_n1
    simp only [hrev_cnt] at hc1 hc1' hc2'
    exact hasCycleDecomp_mono_k hu (by dsimp only [s14_1, s34_1, s23_1, s13_2, s12_2, s24_2]; omega)
  have hD2 : HasCycleDecomp Hstar (2 + s13_1 + s34_1 + s24_1 + s23_2 + s12_2 + s14_2) := by
    have h134 := concat2_path hP13 hP34 hx14
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
    have h1342 := concat2_path h134.1 (isPathBetween_reverse hP24) hx12
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have hg1 : listGraph G (K.x1 :: ((K.M13 ++ K.x3 :: K.M34) ++ K.x4 :: K.M24.reverse) ++ [K.x2]) = gP13 ⊔ gP34 ⊔ gP24 := by
      rw [h1342.2, h134.2, listGraph_pathBetween_reverse]
    have h321 := concat2_path (isPathBetween_reverse hP23) (isPathBetween_reverse hP12) hx13.symm
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have h3214 := concat2_path h321.1 hP14 hx34
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have hg2 : listGraph G (K.x3 :: ((K.M23.reverse ++ K.x2 :: K.M12.reverse) ++ K.x1 :: K.M14) ++ [K.x4]) = gP23 ⊔ gP12 ⊔ gP14 := by
      rw [h3214.2, h321.2, listGraph_pathBetween_reverse, listGraph_pathBetween_reverse]
    have hd1 := hpair_Q1 _ h1342.1 (by rw [hg1]; exact sup_le (sup_le hp_leH.2.1 hp_leH.2.2.2.2.2) hp_leH.2.2.2.2.1)
    have hd2 := hpair_Q2 _ h3214.1 (by rw [hg2]; exact sup_le (sup_le hp_leH.2.2.2.1 hp_leH.1) hp_leH.2.2.1)
    rw [hg1] at hd1; rw [hg2] at hd2
    have hinf12 : (gP13 ⊔ gP34 ⊔ gP24 ⊔ gQ1) ⊓ (gP23 ⊔ gP12 ⊔ gP14 ⊔ gQ2) = ⊥ := by
      repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hu := hasCycleDecomp_union hinf12 hd1 hd2
    have hEq : (gP13 ⊔ gP34 ⊔ gP24 ⊔ gQ1) ⊔ (gP23 ⊔ gP12 ⊔ gP14 ⊔ gQ2) = Hstar := by
      dsimp only [Hstar, H, k4Graph, gP12, gP13, gP14, gP23, gP24, gP34, gQ1, gQ2]; ac_rfl
    rw [hEq] at hu
    have hc1 := hcard_inter_K (K.M13 ++ K.x3 :: K.M34) K.M24.reverse K.x4 Q1 hQ1_n4
    have hc1' := hcard_inter_K K.M13 K.M34 K.x3 Q1 hQ1_n3
    have hc2 := hcard_inter_K (K.M23.reverse ++ K.x2 :: K.M12.reverse) K.M14 K.x1 Q2 hQ2_n1
    have hc2' := hcard_inter_K K.M23.reverse K.M12.reverse K.x2 Q2 hQ2_n2
    simp only [hrev_cnt] at hc1 hc2'
    exact hasCycleDecomp_mono_k hu (by dsimp only [s13_1, s34_1, s24_1, s23_2, s12_2, s14_2]; omega)
  exact ⟨hD1, hD2⟩

/-- Build cycle decompositions `D3, D4, D5, D6` of `Hstar = k4Graph K ⊔ gQ1 ⊔ gQ2`. -/
private lemma step4_decomps_3456 [Fintype V] {G : SimpleGraph V}
    (K : K4Subdiv G) (Q1 Q2 : List V)
    (hQ1 : IsPathBetween (G \ k4Graph K) K.x1 K.x2 Q1)
    (hQ2 : IsPathBetween (G \ k4Graph K) K.x3 K.x4 Q2)
    (hQ12_disj : Disjoint (listEdges (K.x1 :: Q1 ++ [K.x2])).toFinset (listEdges (K.x3 :: Q2 ++ [K.x4])).toFinset)
    (hQ1_av : ∀ z ∈ Q1, z ∉ ([K.x1, K.x2, K.x3, K.x4] : List V))
    (hQ2_av : ∀ z ∈ Q2, z ∉ ([K.x1, K.x2, K.x3, K.x4] : List V)) :
    let Hstar := k4Graph K ⊔ listGraph G (K.x1 :: Q1 ++ [K.x2]) ⊔ listGraph G (K.x3 :: Q2 ++ [K.x4])
    let s12_1 := (K.M12.toFinset ∩ Q1.toFinset).card
    let s13_1 := (K.M13.toFinset ∩ Q1.toFinset).card; let s13_2 := (K.M13.toFinset ∩ Q2.toFinset).card
    let s14_1 := (K.M14.toFinset ∩ Q1.toFinset).card; let s14_2 := (K.M14.toFinset ∩ Q2.toFinset).card
    let s23_1 := (K.M23.toFinset ∩ Q1.toFinset).card; let s23_2 := (K.M23.toFinset ∩ Q2.toFinset).card
    let s24_1 := (K.M24.toFinset ∩ Q1.toFinset).card; let s24_2 := (K.M24.toFinset ∩ Q2.toFinset).card
    let s34_2 := (K.M34.toFinset ∩ Q2.toFinset).card
    HasCycleDecomp Hstar (3 + s12_1 + s23_2 + s24_2) ∧
    HasCycleDecomp Hstar (3 + s12_1 + s13_2 + s14_2) ∧
    HasCycleDecomp Hstar (3 + s13_1 + s23_1 + s34_2) ∧
    HasCycleDecomp Hstar (3 + s14_1 + s24_1 + s34_2) := by
  intro Hstar s12_1 s13_1 s13_2 s14_1 s14_2 s23_1 s23_2 s24_1 s24_2 s34_2
  let H := k4Graph K
  have hQ1G : IsPathBetween G K.x1 K.x2 Q1 := ⟨hQ1.1, hQ1.2.1, adjChain_mono sdiff_le hQ1.2.2⟩
  have hQ2G : IsPathBetween G K.x3 K.x4 Q2 := ⟨hQ2.1, hQ2.2.1, adjChain_mono sdiff_le hQ2.2.2⟩
  let gQ1 := listGraph G (K.x1 :: Q1 ++ [K.x2])
  let gQ2 := listGraph G (K.x3 :: Q2 ++ [K.x4])
  let gP12 := listGraph G (K.x1 :: K.M12 ++ [K.x2])
  let gP13 := listGraph G (K.x1 :: K.M13 ++ [K.x3])
  let gP14 := listGraph G (K.x1 :: K.M14 ++ [K.x4])
  let gP23 := listGraph G (K.x2 :: K.M23 ++ [K.x3])
  let gP24 := listGraph G (K.x2 :: K.M24 ++ [K.x4])
  let gP34 := listGraph G (K.x3 :: K.M34 ++ [K.x4])
  have hHQ1_disj : H ⊓ gQ1 = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro hH ⟨_, hq⟩; exact (adj_of_mem_listEdges hQ1.2.2 hq).2 hH
  have hHQ2_disj : H ⊓ gQ2 = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro hH ⟨_, hq⟩; exact (adj_of_mem_listEdges hQ2.2.2 hq).2 hH
  have hQ12_inf : gQ1 ⊓ gQ2 = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro ⟨_, h1⟩ ⟨_, h2⟩
    exact Finset.disjoint_left.mp hQ12_disj (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
  have hndK := K.hall_nodup
  have hnd_all := List.nodup_iff_count_le_one.mp hndK
  have hxs : K.x1 ≠ K.x2 ∧ K.x1 ≠ K.x3 ∧ K.x1 ≠ K.x4 ∧ K.x2 ≠ K.x3 ∧ K.x2 ≠ K.x4 ∧ K.x3 ≠ K.x4 := by
    have h1 := List.nodup_cons.mp hndK; have h2 := List.nodup_cons.mp h1.2; have h3 := List.nodup_cons.mp h2.2
    exact ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]),
           fun h => h2.1 (by simp [h]), fun h => h2.1 (by simp [h]), fun h => h3.1 (by simp [h])⟩
  rcases hxs with ⟨hx12, hx13, hx14, hx23, hx24, hx34⟩
  rcases k4Graph_path_nodups K with ⟨hnd12, hnd13, hnd14, hnd23, hnd24, hnd34⟩
  have hP12 : IsPathBetween G K.x1 K.x2 K.M12 := ⟨hx12, hnd12, K.p12⟩
  have hP13 : IsPathBetween G K.x1 K.x3 K.M13 := ⟨hx13, hnd13, K.p13⟩
  have hP14 : IsPathBetween G K.x1 K.x4 K.M14 := ⟨hx14, hnd14, K.p14⟩
  have hP23 : IsPathBetween G K.x2 K.x3 K.M23 := ⟨hx23, hnd23, K.p23⟩
  have hP24 : IsPathBetween G K.x2 K.x4 K.M24 := ⟨hx24, hnd24, K.p24⟩
  have hP34 : IsPathBetween G K.x3 K.x4 K.M34 := ⟨hx34, hnd34, K.p34⟩
  have hpair_Q1 : ∀ (P_M : List V), IsPathBetween G K.x1 K.x2 P_M →
      listGraph G (K.x1 :: P_M ++ [K.x2]) ≤ H →
      HasCycleDecomp (listGraph G (K.x1 :: P_M ++ [K.x2]) ⊔ gQ1) ((P_M.toFinset ∩ Q1.toFinset).card + 1) := by
    intro P_M hPM hleH
    have hedisj : Disjoint (listEdges (K.x1 :: P_M ++ [K.x2])).toFinset (listEdges (K.x1 :: Q1 ++ [K.x2])).toFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        have h1 : H.Adj u v := hleH ⟨adj_of_mem_listEdges hPM.2.2 (List.mem_toFinset.mp he1), List.mem_toFinset.mp he1⟩
        have h2 : gQ1.Adj u v := ⟨adj_of_mem_listEdges hQ1G.2.2 (List.mem_toFinset.mp he2), List.mem_toFinset.mp he2⟩
        have : (H ⊓ gQ1).Adj u v := ⟨h1, h2⟩
        rw [hHQ1_disj] at this; exact this
    exact two_paths_cycle_decomp _ hPM hQ1G hedisj le_rfl
  have hpair_Q2 : ∀ (P_M : List V), IsPathBetween G K.x3 K.x4 P_M →
      listGraph G (K.x3 :: P_M ++ [K.x4]) ≤ H →
      HasCycleDecomp (listGraph G (K.x3 :: P_M ++ [K.x4]) ⊔ gQ2) ((P_M.toFinset ∩ Q2.toFinset).card + 1) := by
    intro P_M hPM hleH
    have hedisj : Disjoint (listEdges (K.x3 :: P_M ++ [K.x4])).toFinset (listEdges (K.x3 :: Q2 ++ [K.x4])).toFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        have h1 : H.Adj u v := hleH ⟨adj_of_mem_listEdges hPM.2.2 (List.mem_toFinset.mp he1), List.mem_toFinset.mp he1⟩
        have h2 : gQ2.Adj u v := ⟨adj_of_mem_listEdges hQ2G.2.2 (List.mem_toFinset.mp he2), List.mem_toFinset.mp he2⟩
        have : (H ⊓ gQ2).Adj u v := ⟨h1, h2⟩
        rw [hHQ2_disj] at this; exact this
    exact two_paths_cycle_decomp _ hPM hQ2G hedisj le_rfl
  have hcard_inter_K : ∀ (L1 L2 : List V) (x : V) (Q : List V), x ∉ Q →
      ((L1 ++ x :: L2).toFinset ∩ Q.toFinset).card ≤ (L1.toFinset ∩ Q.toFinset).card + (L2.toFinset ∩ Q.toFinset).card := by
    intro L1 L2 x Q hxQ
    have hsub : (L1 ++ x :: L2).toFinset ∩ Q.toFinset ⊆ (L1.toFinset ∩ Q.toFinset) ∪ (L2.toFinset ∩ Q.toFinset) := by
      intro z hz
      simp only [Finset.mem_inter, List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_union] at hz ⊢
      rcases hz with ⟨h1 | rfl | h2, hq⟩
      · exact Or.inl ⟨h1, hq⟩
      · exact absurd hq hxQ
      · exact Or.inr ⟨h2, hq⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsup_inf : ∀ {A B C : SimpleGraph V}, A ⊓ C = ⊥ → B ⊓ C = ⊥ → (A ⊔ B) ⊓ C = ⊥ := fun h1 h2 => by
    rw [inf_sup_right, h1, h2, bot_sup_eq]
  have hsup_inf_r : ∀ {A B C : SimpleGraph V}, A ⊓ B = ⊥ → A ⊓ C = ⊥ → A ⊓ (B ⊔ C) = ⊥ := fun h1 h2 => by
    rw [inf_sup_left, h1, h2, bot_sup_eq]
  have hp_leH : gP12 ≤ H ∧ gP13 ≤ H ∧ gP14 ≤ H ∧ gP23 ≤ H ∧ gP24 ≤ H ∧ gP34 ≤ H := by
    dsimp only [H, k4Graph, gP12, gP13, gP14, gP23, gP24, gP34]
    exact ⟨le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))),
           le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))),
           le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)),
           le_sup_right.trans (le_sup_left.trans le_sup_left),
           le_sup_right.trans le_sup_left, le_sup_right⟩
  have hdisj_Q1 := fun {X : SimpleGraph V} (hle : X ≤ H) => le_bot_iff.mp ((inf_le_inf_right gQ1 hle).trans hHQ1_disj.le)
  have hdisj_Q2 := fun {X : SimpleGraph V} (hle : X ≤ H) => le_bot_iff.mp ((inf_le_inf_right gQ2 hle).trans hHQ2_disj.le)
  have q1_12 := hdisj_Q1 hp_leH.1; have q1_13 := hdisj_Q1 hp_leH.2.1; have q1_14 := hdisj_Q1 hp_leH.2.2.1
  have q1_23 := hdisj_Q1 hp_leH.2.2.2.1; have q1_24 := hdisj_Q1 hp_leH.2.2.2.2.1; have q1_34 := hdisj_Q1 hp_leH.2.2.2.2.2
  have q2_12 := hdisj_Q2 hp_leH.1; have q2_13 := hdisj_Q2 hp_leH.2.1; have q2_14 := hdisj_Q2 hp_leH.2.2.1
  have q2_23 := hdisj_Q2 hp_leH.2.2.2.1; have q2_24 := hdisj_Q2 hp_leH.2.2.2.2.1; have q2_34 := hdisj_Q2 hp_leH.2.2.2.2.2
  have hQ1_n3 : K.x3 ∉ Q1 := fun h => hQ1_av _ h (by simp)
  have hQ1_n4 : K.x4 ∉ Q1 := fun h => hQ1_av _ h (by simp)
  have hQ2_n1 : K.x1 ∉ Q2 := fun h => hQ2_av _ h (by simp)
  have hQ2_n2 : K.x2 ∉ Q2 := fun h => hQ2_av _ h (by simp)
  have hrev_cnt : ∀ (M Q : List V), (M.reverse.toFinset ∩ Q.toFinset).card = (M.toFinset ∩ Q.toFinset).card := by
    intro M Q; congr 1; ext z; simp
  have hnot_M : ∀ (L : List V) (x : V), (∀ z, (if x = z then 1 else 0) + L.count z ≤ 1) → x ∉ L := fun L x hc hx => by
    have h1 := hc x; have h2 := List.count_pos_iff.mpr hx; simp only [↓reduceIte] at h1; omega
  have hdisj_L : ∀ (L1 L2 : List V), (∀ z, L1.count z + L2.count z ≤ 1) → ∀ z ∈ L1, z ∉ L2 := fun L1 L2 hc z h1 h2 => by
    have := hc z; have := List.count_pos_iff.mpr h1; have := List.count_pos_iff.mpr h2; omega
  rcases k4Graph_paths_disj K with ⟨d01, d02, d12, d03, d13, d23, d04, d14, d24, d34, d05, d15, d25, d35, d45⟩
  have hD3 : HasCycleDecomp Hstar (3 + s12_1 + s23_2 + s24_2) := by
    have hd1 := hpair_Q1 _ hP12 hp_leH.1
    have h324 := concat2_path (isPathBetween_reverse hP23) hP24 hx34
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have hg2 : listGraph G (K.x3 :: (K.M23.reverse ++ K.x2 :: K.M24) ++ [K.x4]) = gP23 ⊔ gP24 := by rw [h324.2, listGraph_pathBetween_reverse]
    have hd2 := hpair_Q2 _ h324.1 (by rw [hg2]; exact sup_le hp_leH.2.2.2.1 hp_leH.2.2.2.2.1); rw [hg2] at hd2
    have htri := k4_tri_cycle hP13 hP34 (isPathBetween_reverse hP14) (by
      rw [List.nodup_iff_count_le_one]; intro z; have := hnd_all z
      simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    rw [listGraph_pathBetween_reverse] at htri
    have hinf12 : (gP12 ⊔ gQ1) ⊓ (gP23 ⊔ gP24 ⊔ gQ2) = ⊥ := by repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hinf123 : ((gP12 ⊔ gQ1) ⊔ (gP23 ⊔ gP24 ⊔ gQ2)) ⊓ (gP13 ⊔ gP34 ⊔ gP14) = ⊥ := by repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hu := hasCycleDecomp_union hinf123 (hasCycleDecomp_union hinf12 hd1 hd2) htri
    have hEq : ((gP12 ⊔ gQ1) ⊔ (gP23 ⊔ gP24 ⊔ gQ2)) ⊔ (gP13 ⊔ gP34 ⊔ gP14) = Hstar := by
      dsimp only [Hstar, H, k4Graph, gP12, gP13, gP14, gP23, gP24, gP34, gQ1, gQ2]; ac_rfl
    rw [hEq] at hu
    have hc2 := hcard_inter_K K.M23.reverse K.M24 K.x2 Q2 hQ2_n2; rw [hrev_cnt] at hc2
    exact hasCycleDecomp_mono_k hu (by dsimp only [s12_1, s23_2, s24_2]; omega)
  have hD4 : HasCycleDecomp Hstar (3 + s12_1 + s13_2 + s14_2) := by
    have hd1 := hpair_Q1 _ hP12 hp_leH.1
    have h314 := concat2_path (isPathBetween_reverse hP13) hP14 hx34
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have hg2 : listGraph G (K.x3 :: (K.M13.reverse ++ K.x1 :: K.M14) ++ [K.x4]) = gP13 ⊔ gP14 := by rw [h314.2, listGraph_pathBetween_reverse]
    have hd2 := hpair_Q2 _ h314.1 (by rw [hg2]; exact sup_le hp_leH.2.1 hp_leH.2.2.1); rw [hg2] at hd2
    have htri := k4_tri_cycle hP23 hP34 (isPathBetween_reverse hP24) (by
      rw [List.nodup_iff_count_le_one]; intro z; have := hnd_all z
      simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    rw [listGraph_pathBetween_reverse] at htri
    have hinf12 : (gP12 ⊔ gQ1) ⊓ (gP13 ⊔ gP14 ⊔ gQ2) = ⊥ := by repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hinf123 : ((gP12 ⊔ gQ1) ⊔ (gP13 ⊔ gP14 ⊔ gQ2)) ⊓ (gP23 ⊔ gP34 ⊔ gP24) = ⊥ := by repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hu := hasCycleDecomp_union hinf123 (hasCycleDecomp_union hinf12 hd1 hd2) htri
    have hEq : ((gP12 ⊔ gQ1) ⊔ (gP13 ⊔ gP14 ⊔ gQ2)) ⊔ (gP23 ⊔ gP34 ⊔ gP24) = Hstar := by
      dsimp only [Hstar, H, k4Graph, gP12, gP13, gP14, gP23, gP24, gP34, gQ1, gQ2]; ac_rfl
    rw [hEq] at hu
    have hc2 := hcard_inter_K K.M13.reverse K.M14 K.x1 Q2 hQ2_n1; rw [hrev_cnt] at hc2
    exact hasCycleDecomp_mono_k hu (by dsimp only [s12_1, s13_2, s14_2]; omega)
  have hD5 : HasCycleDecomp Hstar (3 + s13_1 + s23_1 + s34_2) := by
    have h132 := concat2_path hP13 (isPathBetween_reverse hP23) hx12
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have hg1 : listGraph G (K.x1 :: (K.M13 ++ K.x3 :: K.M23.reverse) ++ [K.x2]) = gP13 ⊔ gP23 := by rw [h132.2, listGraph_pathBetween_reverse]
    have hd1 := hpair_Q1 _ h132.1 (by rw [hg1]; exact sup_le hp_leH.2.1 hp_leH.2.2.2.1); rw [hg1] at hd1
    have hd2 := hpair_Q2 _ hP34 hp_leH.2.2.2.2.2
    have htri := k4_tri_cycle hP14 (isPathBetween_reverse hP24) (isPathBetween_reverse hP12) (by
      rw [List.nodup_iff_count_le_one]; intro z; have := hnd_all z
      simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    rw [listGraph_pathBetween_reverse, listGraph_pathBetween_reverse] at htri
    have hinf12 : (gP13 ⊔ gP23 ⊔ gQ1) ⊓ (gP34 ⊔ gQ2) = ⊥ := by repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hinf123 : ((gP13 ⊔ gP23 ⊔ gQ1) ⊔ (gP34 ⊔ gQ2)) ⊓ (gP14 ⊔ gP24 ⊔ gP12) = ⊥ := by repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hu := hasCycleDecomp_union hinf123 (hasCycleDecomp_union hinf12 hd1 hd2) htri
    have hEq : ((gP13 ⊔ gP23 ⊔ gQ1) ⊔ (gP34 ⊔ gQ2)) ⊔ (gP14 ⊔ gP24 ⊔ gP12) = Hstar := by
      dsimp only [Hstar, H, k4Graph, gP12, gP13, gP14, gP23, gP24, gP34, gQ1, gQ2]; ac_rfl
    rw [hEq] at hu
    have hc1 := hcard_inter_K K.M13 K.M23.reverse K.x3 Q1 hQ1_n3; rw [hrev_cnt] at hc1
    exact hasCycleDecomp_mono_k hu (by dsimp only [s13_1, s23_1, s34_2]; omega)
  have hD6 : HasCycleDecomp Hstar (3 + s14_1 + s24_1 + s34_2) := by
    have h142 := concat2_path hP14 (isPathBetween_reverse hP24) hx12
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
      (hnot_M _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, beq_iff_eq] at this ⊢; omega)
      (hdisj_L _ _ fun z => by have := hnd_all z; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    have hg1 : listGraph G (K.x1 :: (K.M14 ++ K.x4 :: K.M24.reverse) ++ [K.x2]) = gP14 ⊔ gP24 := by rw [h142.2, listGraph_pathBetween_reverse]
    have hd1 := hpair_Q1 _ h142.1 (by rw [hg1]; exact sup_le hp_leH.2.2.1 hp_leH.2.2.2.2.1); rw [hg1] at hd1
    have hd2 := hpair_Q2 _ hP34 hp_leH.2.2.2.2.2
    have htri := k4_tri_cycle hP13 (isPathBetween_reverse hP23) (isPathBetween_reverse hP12) (by
      rw [List.nodup_iff_count_le_one]; intro z; have := hnd_all z
      simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at this ⊢; omega)
    rw [listGraph_pathBetween_reverse, listGraph_pathBetween_reverse] at htri
    have hinf12 : (gP14 ⊔ gP24 ⊔ gQ1) ⊓ (gP34 ⊔ gQ2) = ⊥ := by repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hinf123 : ((gP14 ⊔ gP24 ⊔ gQ1) ⊔ (gP34 ⊔ gQ2)) ⊓ (gP13 ⊔ gP23 ⊔ gP12) = ⊥ := by repeat first | apply hsup_inf | apply hsup_inf_r | exact hQ12_inf | assumption | (rw [inf_comm]; assumption)
    have hu := hasCycleDecomp_union hinf123 (hasCycleDecomp_union hinf12 hd1 hd2) htri
    have hEq : ((gP14 ⊔ gP24 ⊔ gQ1) ⊔ (gP34 ⊔ gQ2)) ⊔ (gP13 ⊔ gP23 ⊔ gP12) = Hstar := by
      dsimp only [Hstar, H, k4Graph, gP12, gP13, gP14, gP23, gP24, gP34, gQ1, gQ2]; ac_rfl
    rw [hEq] at hu
    have hc1 := hcard_inter_K K.M14 K.M24.reverse K.x4 Q1 hQ1_n4; rw [hrev_cnt] at hc1
    exact hasCycleDecomp_mono_k hu (by dsimp only [s14_1, s24_1, s34_2]; omega)
  exact ⟨hD3, hD4, hD5, hD6⟩

/-- Count ≥ `5 + 2 * t1` isolated vertices in `G \ Hstar` in the ordered special subcase. -/
private lemma step4_ordered_iso [Fintype V] {G Hstar : SimpleGraph V}
    (hdeg : ∀ v, deg G v = 2 ∨ deg G v = 4)
    (hHstar_le : Hstar ≤ G)
    (v : V) (Kb : K4Subdiv G) (Qb1 Qb2 R1 R2 : List V)
    (hQb1 : IsPathBetween (G \ k4Graph Kb) Kb.x1 Kb.x2 Qb1)
    (hQb2 : IsPathBetween (G \ k4Graph Kb) Kb.x3 Kb.x4 Qb2)
    (hQb12 : Disjoint (listEdges (Kb.x1 :: Qb1 ++ [Kb.x2])).toFinset (listEdges (Kb.x3 :: Qb2 ++ [Kb.x4])).toFinset)
    (hQb1_av : ∀ z ∈ Qb1, z ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V))
    (hQb2_av : ∀ z ∈ Qb2, z ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V))
    (hQb1_eq : Qb1 = R1 ++ v :: R2) (hv34 : v ∈ Kb.M34)
    (hQb2_zero : ∀ z ∈ Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24 ++ Kb.M34, z ∉ Qb2)
    (ht12 : (R1.toFinset ∩ Qb2.toFinset).card ≤ (R2.toFinset ∩ Qb2.toFinset).card)
    (hHs_eq : k4Graph Kb ⊔ listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) ⊔ listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4]) = Hstar) :
    (noniso (G \ Hstar)).card + (5 + 2 * (R1.toFinset ∩ Qb2.toFinset).card) ≤ Fintype.card V := by
  let t1 := (R1.toFinset ∩ Qb2.toFinset).card
  let t2 := (R2.toFinset ∩ Qb2.toFinset).card
  have hQb1G : IsPathBetween G Kb.x1 Kb.x2 Qb1 := ⟨hQb1.1, hQb1.2.1, adjChain_mono sdiff_le hQb1.2.2⟩
  have hQb2G : IsPathBetween G Kb.x3 Kb.x4 Qb2 := ⟨hQb2.1, hQb2.2.1, adjChain_mono sdiff_le hQb2.2.2⟩
  have hndKb := Kb.hall_nodup
  have hxsb : Kb.x1 ≠ Kb.x2 ∧ Kb.x1 ≠ Kb.x3 ∧ Kb.x1 ≠ Kb.x4 ∧ Kb.x2 ≠ Kb.x3 ∧ Kb.x2 ≠ Kb.x4 ∧ Kb.x3 ≠ Kb.x4 := by
    have h1 := List.nodup_cons.mp hndKb; have h2 := List.nodup_cons.mp h1.2; have h3 := List.nodup_cons.mp h2.2
    exact ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]),
           fun h => h2.1 (by simp [h]), fun h => h2.1 (by simp [h]), fun h => h3.1 (by simp [h])⟩
  rcases hxsb with ⟨hb12, hb13, hb14, hb23, hb24, hb34⟩
  let B5 : Finset V := {Kb.x1, Kb.x2, Kb.x3, Kb.x4, v}
  let I1 := R1.toFinset ∩ Qb2.toFinset
  let I2 := R2.toFinset ∩ Qb2.toFinset
  have hv_not4 : v ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V) := hQb1_av v (by rw [hQb1_eq]; simp)
  have hv1 : Kb.x1 ≠ v := fun h => hv_not4 (by simp [h])
  have hv2 : Kb.x2 ≠ v := fun h => hv_not4 (by simp [h])
  have hv3 : Kb.x3 ≠ v := fun h => hv_not4 (by simp [h])
  have hv4 : Kb.x4 ≠ v := fun h => hv_not4 (by simp [h])
  have hB5_card : B5.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair hv4]
    · simp [hb34, hv3]
    · simp [hb23, hb24, hv2]
    · simp [hb12, hb13, hb14, hv1]
  have hI12_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have hndQ := hQb1G.2.1; rw [hQb1_eq] at hndQ
    have h1' : z ∈ R1 := List.mem_toFinset.mp (Finset.mem_inter.mp h1).1
    have h2' : z ∈ R2 := List.mem_toFinset.mp (Finset.mem_inter.mp h2).1
    have hc := List.nodup_iff_count_le_one.mp hndQ z
    have := List.count_pos_iff.mpr h1'; have := List.count_pos_iff.mpr h2'
    simp only [List.cons_append, List.count_cons, List.count_append] at hc; omega
  have hB5_I : Disjoint B5 (I1 ∪ I2) := by
    rw [Finset.disjoint_left]; intro z hB hI
    have hzQ2 : z ∈ Qb2 := by
      rcases Finset.mem_union.mp hI with h | h <;> exact List.mem_toFinset.mp (Finset.mem_inter.mp h).2
    simp only [B5, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | hzv
    · exact hQb2_av _ hzQ2 (by simp)
    · exact hQb2_av _ hzQ2 (by simp)
    · exact hQb2_av _ hzQ2 (by simp)
    · exact hQb2_av _ hzQ2 (by simp)
    · rw [hzv] at hzQ2; exact hQb2_zero v (by simp [hv34]) hzQ2
  have hdegHb := deg_k4Graph Kb
  have hHbQ1_disj : k4Graph Kb ⊓ listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) = ⊥ := by
    ext a b; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hH ⟨_, hq⟩; exact (adj_of_mem_listEdges hQb1.2.2 hq).2 hH
  have hHbQ2_disj : k4Graph Kb ⊓ listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4]) = ⊥ := by
    ext a b; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hH ⟨_, hq⟩; exact (adj_of_mem_listEdges hQb2.2.2 hq).2 hH
  have hQb12_inf : listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) ⊓ listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4]) = ⊥ := by
    ext a b; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro ⟨_, h1⟩ ⟨_, h2⟩; exact Finset.disjoint_left.mp hQb12 (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
  have hdegHs_b : ∀ z, deg Hstar z = deg (k4Graph Kb) z + deg (listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2])) z +
      deg (listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4])) z := fun z => by
    rw [← hHs_eq, deg_sup_of_disj (by rw [inf_sup_right, hHbQ2_disj, hQb12_inf, bot_sup_eq]) z,
        deg_sup_of_disj hHbQ1_disj z]
  have hdisj_ni : Disjoint (noniso (G \ Hstar)) (B5 ∪ (I1 ∪ I2)) := by
    rw [Finset.disjoint_left]; intro z hni hU
    have hpos : 0 < deg (G \ Hstar) z := (Finset.mem_filter.mp hni).2
    have hsum := deg_sdiff hHstar_le z; have hHs := hdegHs_b z
    have hd1 := deg_listGraph_path hQb1G.2.2 hQb1G.2.1 z
    have hd2 := deg_listGraph_path hQb2G.2.2 hQb2G.2.1 z
    rcases Finset.mem_union.mp hU with hB | hI
    · simp only [B5, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl | hzv
      · have h3 := hdegHb.1 Kb.x1 (by simp); rw [if_pos (Or.inl rfl)] at hd1; rcases hdeg Kb.x1 with h | h <;> omega
      · have h3 := hdegHb.1 Kb.x2 (by simp); rw [if_pos (Or.inr rfl)] at hd1; rcases hdeg Kb.x2 with h | h <;> omega
      · have h3 := hdegHb.1 Kb.x3 (by simp); rw [if_pos (Or.inl rfl)] at hd2; rcases hdeg Kb.x3 with h | h <;> omega
      · have h3 := hdegHb.1 Kb.x4 (by simp); rw [if_pos (Or.inr rfl)] at hd2; rcases hdeg Kb.x4 with h | h <;> omega
      · rw [hzv] at hpos hsum hHs hd1 hd2
        have h2 := hdegHb.2.1 v (by simp [hv34])
        have hvq1 : v ∈ Qb1 := by rw [hQb1_eq]; simp
        have hnot12 : ¬ (v = Kb.x1 ∨ v = Kb.x2) := by rintro (h | h); exact hv1 h.symm; exact hv2 h.symm
        rw [if_neg hnot12, if_pos hvq1] at hd1; rcases hdeg v with h | h <;> omega
    · have ⟨hz1, hz2⟩ : z ∈ Qb1 ∧ z ∈ Qb2 := by
        rcases Finset.mem_union.mp hI with h | h <;>
          (rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h; exact ⟨by rw [hQb1_eq]; simp [h.1], h.2⟩)
      have hav1 := hQb1_av z hz1; have hav2 := hQb2_av z hz2
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hav1 hav2
      rw [if_neg (by rintro (h | h); exact hav1.1 h; exact hav1.2.1 h), if_pos hz1] at hd1
      rw [if_neg (by rintro (h | h); exact hav2.2.2.1 h; exact hav2.2.2.2 h), if_pos hz2] at hd2
      rcases hdeg z with h | h <;> omega
  have hle := Finset.card_le_univ (noniso (G \ Hstar) ∪ (B5 ∪ (I1 ∪ I2)))
  rw [Finset.card_union_of_disjoint hdisj_ni, Finset.card_union_of_disjoint hB5_I,
      Finset.card_union_of_disjoint hI12_disj, hB5_card] at hle
  dsimp only [t1, t2, I1, I2] at ht12 hle ⊢; omega

/-- Build the 1-cycle `C` in the ordered special subcase. -/
private lemma step4_ordered_cycleC [Fintype V] {G : SimpleGraph V}
    (v : V) (Kb : K4Subdiv G) (Qb1 R1 R2 M34a M34b : List V)
    (hQb1 : IsPathBetween (G \ k4Graph Kb) Kb.x1 Kb.x2 Qb1)
    (hQb1_av : ∀ z ∈ Qb1, z ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V))
    (hQb1_eq : Qb1 = R1 ++ v :: R2) (hv34 : v ∈ Kb.M34)
    (hM34_eq : Kb.M34 = M34a ++ v :: M34b)
    (hv_uniq : ∀ z ∈ Kb.M34, z ∈ Qb1 → z = v)
    (hQb1_zero : ∀ z ∈ Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24, z ∉ Qb1) :
    HasCycleDecomp
      (listGraph G (Kb.x2 :: Kb.M23 ++ [Kb.x3]) ⊔ listGraph G (Kb.x1 :: Kb.M13 ++ [Kb.x3]) ⊔
       listGraph G (Kb.x1 :: Kb.M14 ++ [Kb.x4]) ⊔ listGraph G (v :: M34b ++ [Kb.x4]) ⊔
       listGraph G (v :: R2 ++ [Kb.x2])) 1 := by
  have hQb1G : IsPathBetween G Kb.x1 Kb.x2 Qb1 := ⟨hQb1.1, hQb1.2.1, adjChain_mono sdiff_le hQb1.2.2⟩
  have hQb1_sp := isPathBetween_split (hQb1_eq ▸ hQb1G)
  have hndKb := Kb.hall_nodup
  have hndKb_all := List.nodup_iff_count_le_one.mp hndKb
  have hxsb : Kb.x1 ≠ Kb.x2 ∧ Kb.x1 ≠ Kb.x3 ∧ Kb.x1 ≠ Kb.x4 ∧ Kb.x2 ≠ Kb.x3 ∧ Kb.x2 ≠ Kb.x4 ∧ Kb.x3 ≠ Kb.x4 := by
    have h1 := List.nodup_cons.mp hndKb; have h2 := List.nodup_cons.mp h1.2; have h3 := List.nodup_cons.mp h2.2
    exact ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]),
           fun h => h2.1 (by simp [h]), fun h => h2.1 (by simp [h]), fun h => h3.1 (by simp [h])⟩
  rcases hxsb with ⟨hb12, hb13, hb14, hb23, hb24, hb34⟩
  rcases k4Graph_path_nodups Kb with ⟨_, hnd13, hnd14, hnd23, _, hnd34⟩
  have hbP13 : IsPathBetween G Kb.x1 Kb.x3 Kb.M13 := ⟨hb13, hnd13, Kb.p13⟩
  have hbP14 : IsPathBetween G Kb.x1 Kb.x4 Kb.M14 := ⟨hb14, hnd14, Kb.p14⟩
  have hbP23 : IsPathBetween G Kb.x2 Kb.x3 Kb.M23 := ⟨hb23, hnd23, Kb.p23⟩
  have hbP34 : IsPathBetween G Kb.x3 Kb.x4 Kb.M34 := ⟨hb34, hnd34, Kb.p34⟩
  have hM34_sp := isPathBetween_split (hM34_eq ▸ hbP34)
  have hR2_disj_H : ∀ z ∈ R2, z ∉ Kb.x1 :: Kb.x2 :: Kb.x3 :: Kb.x4 ::
      (Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24 ++ Kb.M34) := by
    intro z hzR2 hmem
    have hzQ1 : z ∈ Qb1 := by rw [hQb1_eq]; simp [hzR2]
    have hzv : z ≠ v := by
      intro hEq; subst hEq; have hndQ := hQb1G.2.1; rw [hQb1_eq] at hndQ
      have hc := List.nodup_iff_count_le_one.mp hndQ z; have hp := List.count_pos_iff.mpr hzR2
      simp only [List.cons_append, List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega
    simp only [List.mem_cons, List.mem_append] at hmem
    rcases hmem with h1 | h2 | h3 | h4 | (h5 | h6)
    · exact hQb1_av z hzQ1 (by simp [h1])
    · exact hQb1_av z hzQ1 (by simp [h2])
    · exact hQb1_av z hzQ1 (by simp [h3])
    · exact hQb1_av z hzQ1 (by simp [h4])
    · exact hQb1_zero z (by simp only [List.mem_append]; exact h5) hzQ1
    · exact hzv (hv_uniq z h6 hzQ1)
  have hP231 := concat2_path hbP23 (isPathBetween_reverse hbP13) hb12.symm
    (fun h => by have hc := hndKb_all Kb.x2; have hp := List.count_pos_iff.mpr (List.mem_reverse.mp h); simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega)
    (fun h => by have hc := hndKb_all Kb.x1; have hp := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega)
    (fun w h1 h2 => by have hc := hndKb_all w; have hp1 := List.count_pos_iff.mpr h1; have hp2 := List.count_pos_iff.mpr (List.mem_reverse.mp h2); simp only [List.count_cons, List.count_append] at hc; omega)
  have hP2314 := concat2_path hP231.1 hbP14 hb24
    (fun h => by have hc := hndKb_all Kb.x2; have hp := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega)
    (fun h => by have hc := hndKb_all Kb.x4; have hp := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq, ↓reduceIte] at hc hp; omega)
    (fun w h1 h2 => by have hc := hndKb_all w; have hp1 := List.count_pos_iff.mpr h1; have hp2 := List.count_pos_iff.mpr h2; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at hc hp1; omega)
  have hP2314v := concat2_path hP2314.1 (isPathBetween_reverse hM34_sp.2.1) hQb1_sp.2.1.1.symm
    (fun h => by have hc := hndKb_all Kb.x2; have hp := List.count_pos_iff.mpr (show Kb.x2 ∈ Kb.M34 by rw [hM34_eq]; simp [List.mem_reverse.mp h]); simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega)
    (fun h => by have hc := hndKb_all v; have hp1 := List.count_pos_iff.mpr hv34; have hp2 := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at hc hp2; omega)
    (fun w h1 h2 => by have hc := hndKb_all w; have hp2 := List.count_pos_iff.mpr (show w ∈ Kb.M34 by rw [hM34_eq]; simp [List.mem_reverse.mp h2]); have hp1 := List.count_pos_iff.mpr h1; simp only [List.count_cons, List.count_append, List.count_reverse, beq_iff_eq] at hc hp1; omega)
  have hR2_rev := isPathBetween_reverse hQb1_sp.2.1
  have hC_hedisj : Disjoint (listEdges (Kb.x2 :: (((Kb.M23 ++ Kb.x3 :: Kb.M13.reverse) ++ Kb.x1 :: Kb.M14) ++ Kb.x4 :: M34b.reverse) ++ [v])).toFinset
      (listEdges (Kb.x2 :: R2.reverse ++ [v])).toFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      have h1' : (listGraph G (Kb.x2 :: (((Kb.M23 ++ Kb.x3 :: Kb.M13.reverse) ++ Kb.x1 :: Kb.M14) ++ Kb.x4 :: M34b.reverse) ++ [v])).Adj a b :=
        ⟨adj_of_mem_listEdges hP2314v.1.2.2 (List.mem_toFinset.mp h1), List.mem_toFinset.mp h1⟩
      have hH_ab : (k4Graph Kb).Adj a b := by
        rw [hP2314v.2, hP2314.2, hP231.2, listGraph_pathBetween_reverse, listGraph_pathBetween_reverse] at h1'
        rcases h1' with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inr ⟨h.1, by rw [hM34_eq, hM34_sp.2.2]; exact List.mem_append_right _ h.2⟩
      have hQ_ab : (G \ k4Graph Kb).Adj a b :=
        adj_of_mem_listEdges hQb1.2.2 (by rw [hQb1_eq, hQb1_sp.2.2]; exact List.mem_append_right _ ((listEdges_pathBetween_reverse _ _ _ _).mp (List.mem_toFinset.mp h2)))
      exact hQ_ab.2 hH_ab
  have hC_vdisj : Disjoint (((Kb.M23 ++ Kb.x3 :: Kb.M13.reverse) ++ Kb.x1 :: Kb.M14) ++ Kb.x4 :: M34b.reverse).toFinset R2.reverse.toFinset := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rw [List.mem_toFinset] at h1 h2; rw [List.mem_reverse] at h2
    apply hR2_disj_H z h2
    simp only [List.mem_append, List.mem_cons, List.mem_reverse] at h1 ⊢
    rcases h1 with ((h | rfl | h) | rfl | h) | rfl | h
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · right; right; right; right; right; rw [hM34_eq]; simp [h]
  have hdec_C := two_paths_disjoint_cycle hP2314v.1 hR2_rev hC_hedisj hC_vdisj
  rwa [hP2314v.2, hP2314.2, hP231.2, listGraph_pathBetween_reverse, listGraph_pathBetween_reverse,
       listGraph_pathBetween_reverse] at hdec_C

/-- Build the `(t1 + 1)`-cycle decomposition of `PathA ⊔ PathB` in the ordered special subcase. -/
private lemma step4_ordered_pathAB [Fintype V] {G : SimpleGraph V}
    (v : V) (Kb : K4Subdiv G) (Qb1 Qb2 R1 R2 M34a M34b : List V)
    (hQb1 : IsPathBetween (G \ k4Graph Kb) Kb.x1 Kb.x2 Qb1)
    (hQb2 : IsPathBetween (G \ k4Graph Kb) Kb.x3 Kb.x4 Qb2)
    (hQb12 : Disjoint (listEdges (Kb.x1 :: Qb1 ++ [Kb.x2])).toFinset (listEdges (Kb.x3 :: Qb2 ++ [Kb.x4])).toFinset)
    (hQb1_av : ∀ z ∈ Qb1, z ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V))
    (hQb2_av : ∀ z ∈ Qb2, z ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V))
    (hQb1_eq : Qb1 = R1 ++ v :: R2) (hv34 : v ∈ Kb.M34)
    (hM34_eq : Kb.M34 = M34a ++ v :: M34b)
    (hv_uniq : ∀ z ∈ Kb.M34, z ∈ Qb1 → z = v)
    (hQb1_zero : ∀ z ∈ Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24, z ∉ Qb1)
    (hQb2_zero : ∀ z ∈ Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24 ++ Kb.M34, z ∉ Qb2) :
    HasCycleDecomp
      ((listGraph G (Kb.x1 :: R1 ++ [v]) ⊔ listGraph G (Kb.x3 :: M34a ++ [v])) ⊔
       (listGraph G (Kb.x1 :: Kb.M12 ++ [Kb.x2]) ⊔ listGraph G (Kb.x2 :: Kb.M24 ++ [Kb.x4]) ⊔
        listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4])))
      ((R1.toFinset ∩ Qb2.toFinset).card + 1) := by
  let t1 := (R1.toFinset ∩ Qb2.toFinset).card
  have hQb1G : IsPathBetween G Kb.x1 Kb.x2 Qb1 := ⟨hQb1.1, hQb1.2.1, adjChain_mono sdiff_le hQb1.2.2⟩
  have hQb2G : IsPathBetween G Kb.x3 Kb.x4 Qb2 := ⟨hQb2.1, hQb2.2.1, adjChain_mono sdiff_le hQb2.2.2⟩
  have hQb1_sp := isPathBetween_split (hQb1_eq ▸ hQb1G)
  have hndKb := Kb.hall_nodup
  have hndKb_all := List.nodup_iff_count_le_one.mp hndKb
  have hxsb : Kb.x1 ≠ Kb.x2 ∧ Kb.x1 ≠ Kb.x3 ∧ Kb.x1 ≠ Kb.x4 ∧ Kb.x2 ≠ Kb.x3 ∧ Kb.x2 ≠ Kb.x4 ∧ Kb.x3 ≠ Kb.x4 := by
    have h1 := List.nodup_cons.mp hndKb; have h2 := List.nodup_cons.mp h1.2; have h3 := List.nodup_cons.mp h2.2
    exact ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]),
           fun h => h2.1 (by simp [h]), fun h => h2.1 (by simp [h]), fun h => h3.1 (by simp [h])⟩
  rcases hxsb with ⟨hb12, hb13, hb14, _, hb24, hb34⟩
  rcases k4Graph_path_nodups Kb with ⟨hnd12, _, _, _, hnd24, hnd34⟩
  have hbP12 : IsPathBetween G Kb.x1 Kb.x2 Kb.M12 := ⟨hb12, hnd12, Kb.p12⟩
  have hbP24 : IsPathBetween G Kb.x2 Kb.x4 Kb.M24 := ⟨hb24, hnd24, Kb.p24⟩
  have hbP34 : IsPathBetween G Kb.x3 Kb.x4 Kb.M34 := ⟨hb34, hnd34, Kb.p34⟩
  have hM34_sp := isPathBetween_split (hM34_eq ▸ hbP34)
  rcases k4Graph_paths_disj Kb with ⟨_, _, _, _, _, _, _, _, _, _, d05, _, _, _, d45⟩
  have hR1_disj_H : ∀ z ∈ R1, z ∉ Kb.x1 :: Kb.x2 :: Kb.x3 :: Kb.x4 ::
      (Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24 ++ Kb.M34) := by
    intro z hzR1 hmem
    have hzQ1 : z ∈ Qb1 := by rw [hQb1_eq]; simp [hzR1]
    have hzv : z ≠ v := by
      intro hEq; subst hEq; have hndQ := hQb1G.2.1; rw [hQb1_eq] at hndQ
      have hc := List.nodup_iff_count_le_one.mp hndQ z; have hp := List.count_pos_iff.mpr hzR1
      simp only [List.cons_append, List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega
    simp only [List.mem_cons, List.mem_append] at hmem
    rcases hmem with h1 | h2 | h3 | h4 | (h5 | h6)
    · exact hQb1_av z hzQ1 (by simp [h1])
    · exact hQb1_av z hzQ1 (by simp [h2])
    · exact hQb1_av z hzQ1 (by simp [h3])
    · exact hQb1_av z hzQ1 (by simp [h4])
    · exact hQb1_zero z (by simp only [List.mem_append]; exact h5) hzQ1
    · exact hzv (hv_uniq z h6 hzQ1)
  have hQ2_disj_H : ∀ z ∈ Qb2, z ∉ Kb.x1 :: Kb.x2 :: Kb.x3 :: Kb.x4 ::
      (Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24 ++ Kb.M34) := by
    intro z hzQ2 hmem
    simp only [List.mem_cons, List.mem_append] at hmem
    rcases hmem with h1 | h2 | h3 | h4 | h5
    · exact hQb2_av z hzQ2 (by simp [h1])
    · exact hQb2_av z hzQ2 (by simp [h2])
    · exact hQb2_av z hzQ2 (by simp [h3])
    · exact hQb2_av z hzQ2 (by simp [h4])
    · exact hQb2_zero z (by simp only [List.mem_append]; exact h5) hzQ2
  have hPathA := concat2_path hQb1_sp.1 (isPathBetween_reverse hM34_sp.1) hb13
    (fun h => by have hc := hndKb_all Kb.x1; have hp := List.count_pos_iff.mpr (show Kb.x1 ∈ Kb.M34 by rw [hM34_eq]; simp [List.mem_reverse.mp h]); simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega)
    (fun h => hR1_disj_H Kb.x3 h (by simp))
    (fun w h1 h2 => hR1_disj_H w h1 (by simp [hM34_eq, List.mem_reverse.mp h2]))
  have hP124 := concat2_path hbP12 hbP24 hb14
    (fun h => by have hc := hndKb_all Kb.x1; have hp := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega)
    (fun h => by have hc := hndKb_all Kb.x4; have hp := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc; omega)
    (fun w h1 h2 => by have hc := hndKb_all w; have hp1 := List.count_pos_iff.mpr h1; have hp2 := List.count_pos_iff.mpr h2; simp only [List.count_cons, List.count_append] at hc; omega)
  have hPathB := concat2_path hP124.1 (isPathBetween_reverse hQb2G) hb13
    (fun h => hQ2_disj_H Kb.x1 (List.mem_reverse.mp h) (by simp))
    (fun h => by have hc := hndKb_all Kb.x3; have hp := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append, beq_iff_eq, ↓reduceIte] at hc hp; omega)
    (fun w h1 h2 => hQ2_disj_H w (List.mem_reverse.mp h2) (by simp only [List.mem_append, List.mem_cons] at h1 ⊢; tauto))
  have hAB_hedisj : Disjoint (listEdges (Kb.x1 :: (R1 ++ v :: M34a.reverse) ++ [Kb.x3])).toFinset
      (listEdges (Kb.x1 :: ((Kb.M12 ++ Kb.x2 :: Kb.M24) ++ Kb.x4 :: Qb2.reverse) ++ [Kb.x3])).toFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' : e ∈ listEdges (Kb.x1 :: R1 ++ [v]) ∨ e ∈ listEdges (Kb.x3 :: M34a ++ [v]) := by
      have := (isPathBetween_split hPathA.1).2.2
      rw [List.mem_toFinset, this, List.mem_append, listEdges_pathBetween_reverse] at h1; exact h1
    have h2' : e ∈ listEdges (Kb.x1 :: Kb.M12 ++ [Kb.x2]) ∨ e ∈ listEdges (Kb.x2 :: Kb.M24 ++ [Kb.x4]) ∨
        e ∈ listEdges (Kb.x3 :: Qb2 ++ [Kb.x4]) := by
      have hs1 := (isPathBetween_split hPathB.1).2.2
      have hs2 := (isPathBetween_split hP124.1).2.2
      rw [List.mem_toFinset, hs1, List.mem_append, hs2, List.mem_append, listEdges_pathBetween_reverse] at h2; tauto
    induction e using Sym2.ind with
    | _ a b =>
      rcases h1' with hR1e | h34e <;> rcases h2' with h12e | h24e | hQ2e
      · exact (adj_of_mem_listEdges hQb1.2.2 (by rw [hQb1_eq, hQb1_sp.2.2]; exact List.mem_append_left _ hR1e)).2
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨adj_of_mem_listEdges Kb.p12 h12e, h12e⟩)))))
      · exact (adj_of_mem_listEdges hQb1.2.2 (by rw [hQb1_eq, hQb1_sp.2.2]; exact List.mem_append_left _ hR1e)).2
          (Or.inl (Or.inr ⟨adj_of_mem_listEdges Kb.p24 h24e, h24e⟩))
      · exact Finset.disjoint_left.mp hQb12
          (List.mem_toFinset.mpr (by rw [hQb1_eq, hQb1_sp.2.2]; exact List.mem_append_left _ hR1e))
          (List.mem_toFinset.mpr hQ2e)
      · have h34_full : s(a, b) ∈ listEdges (Kb.x3 :: Kb.M34 ++ [Kb.x4]) := by
          rw [hM34_eq, hM34_sp.2.2]; exact List.mem_append_left _ h34e
        have : (listGraph G (Kb.x1 :: Kb.M12 ++ [Kb.x2]) ⊓ listGraph G (Kb.x3 :: Kb.M34 ++ [Kb.x4])).Adj a b :=
          ⟨⟨adj_of_mem_listEdges Kb.p12 h12e, h12e⟩, ⟨adj_of_mem_listEdges Kb.p34 h34_full, h34_full⟩⟩
        rw [d05] at this; exact this
      · have h34_full : s(a, b) ∈ listEdges (Kb.x3 :: Kb.M34 ++ [Kb.x4]) := by
          rw [hM34_eq, hM34_sp.2.2]; exact List.mem_append_left _ h34e
        have : (listGraph G (Kb.x2 :: Kb.M24 ++ [Kb.x4]) ⊓ listGraph G (Kb.x3 :: Kb.M34 ++ [Kb.x4])).Adj a b :=
          ⟨⟨adj_of_mem_listEdges Kb.p24 h24e, h24e⟩, ⟨adj_of_mem_listEdges Kb.p34 h34_full, h34_full⟩⟩
        rw [d45] at this; exact this
      · have h34_full : s(a, b) ∈ listEdges (Kb.x3 :: Kb.M34 ++ [Kb.x4]) := by
          rw [hM34_eq, hM34_sp.2.2]; exact List.mem_append_left _ h34e
        exact (adj_of_mem_listEdges hQb2.2.2 hQ2e).2 (Or.inr ⟨adj_of_mem_listEdges Kb.p34 h34_full, h34_full⟩)
  have hAB_inter : ((R1 ++ v :: M34a.reverse).toFinset ∩ ((Kb.M12 ++ Kb.x2 :: Kb.M24) ++ Kb.x4 :: Qb2.reverse).toFinset).card ≤ t1 := by
    apply Finset.card_le_card; intro z hz
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_reverse] at hz ⊢
    rcases hz with ⟨hL, ((h12 | hz2 | h24) | hz4 | hQ2)⟩
    · rcases hL with hR1 | hzv | h34a
      · exact absurd (by simp [h12]) (hR1_disj_H z hR1)
      · have hc := hndKb_all z; have hp1 := List.count_pos_iff.mpr (hzv ▸ hv34); have hp2 := List.count_pos_iff.mpr h12; simp only [List.count_cons, List.count_append] at hc; omega
      · have hc := hndKb_all z; have hp1 := List.count_pos_iff.mpr (show z ∈ Kb.M34 by rw [hM34_eq]; simp [h34a]); have hp2 := List.count_pos_iff.mpr h12; simp only [List.count_cons, List.count_append] at hc; omega
    · rcases hL with hR1 | hzv | h34a
      · exact absurd (by simp [hz2]) (hR1_disj_H z hR1)
      · have hc := hndKb_all Kb.x2; have hp1 := List.count_pos_iff.mpr (show Kb.x2 ∈ Kb.M34 by rw [← hz2, hzv]; exact hv34); simp only [List.count_cons, List.count_append, beq_iff_eq, eq_self, ↓reduceIte] at hc; omega
      · have hc := hndKb_all Kb.x2; have hp1 := List.count_pos_iff.mpr (show Kb.x2 ∈ Kb.M34 by rw [hM34_eq, ← hz2]; simp [h34a]); simp only [List.count_cons, List.count_append, beq_iff_eq, eq_self, ↓reduceIte] at hc; omega
    · rcases hL with hR1 | hzv | h34a
      · exact absurd (by simp [h24]) (hR1_disj_H z hR1)
      · have hc := hndKb_all z; have hp1 := List.count_pos_iff.mpr (hzv ▸ hv34); have hp2 := List.count_pos_iff.mpr h24; simp only [List.count_cons, List.count_append] at hc; omega
      · have hc := hndKb_all z; have hp1 := List.count_pos_iff.mpr (show z ∈ Kb.M34 by rw [hM34_eq]; simp [h34a]); have hp2 := List.count_pos_iff.mpr h24; simp only [List.count_cons, List.count_append] at hc; omega
    · rcases hL with hR1 | hzv | h34a
      · exact absurd (by simp [hz4]) (hR1_disj_H z hR1)
      · have hc := hndKb_all Kb.x4; have hp1 := List.count_pos_iff.mpr (show Kb.x4 ∈ Kb.M34 by rw [← hz4, hzv]; exact hv34); simp only [List.count_cons, List.count_append, beq_iff_eq, eq_self, ↓reduceIte] at hc; omega
      · have hc := hndKb_all Kb.x4; have hp1 := List.count_pos_iff.mpr (show Kb.x4 ∈ Kb.M34 by rw [hM34_eq, ← hz4]; simp [h34a]); simp only [List.count_cons, List.count_append, beq_iff_eq, eq_self, ↓reduceIte] at hc; omega
    · rcases hL with hR1 | hzv | h34a
      · exact ⟨hR1, hQ2⟩
      · exact absurd hQ2 (hQb2_zero z (by rw [hzv]; simp [hv34]))
      · exact absurd hQ2 (hQb2_zero z (by simp [hM34_eq, h34a]))
  have hdec_AB := two_paths_cycle_decomp t1 hPathA.1 hPathB.1 hAB_hedisj hAB_inter
  rwa [hPathA.2, hPathB.2, hP124.2, listGraph_pathBetween_reverse, listGraph_pathBetween_reverse] at hdec_AB

/-- Decompose `Hstar` into `1 + (t1 + 1)` cycles in the ordered special subcase. -/
private lemma step4_ordered_decomp [Fintype V] {G Hstar : SimpleGraph V}
    (v : V) (Kb : K4Subdiv G) (Qb1 Qb2 R1 R2 : List V)
    (hQb1 : IsPathBetween (G \ k4Graph Kb) Kb.x1 Kb.x2 Qb1)
    (hQb2 : IsPathBetween (G \ k4Graph Kb) Kb.x3 Kb.x4 Qb2)
    (hQb12 : Disjoint (listEdges (Kb.x1 :: Qb1 ++ [Kb.x2])).toFinset (listEdges (Kb.x3 :: Qb2 ++ [Kb.x4])).toFinset)
    (hQb1_av : ∀ z ∈ Qb1, z ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V))
    (hQb2_av : ∀ z ∈ Qb2, z ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V))
    (hQb1_eq : Qb1 = R1 ++ v :: R2) (hv34 : v ∈ Kb.M34)
    (hv_uniq : ∀ z ∈ Kb.M34, z ∈ Qb1 → z = v)
    (hQb1_zero : ∀ z ∈ Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24, z ∉ Qb1)
    (hQb2_zero : ∀ z ∈ Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24 ++ Kb.M34, z ∉ Qb2)
    (hHs_eq : k4Graph Kb ⊔ listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) ⊔ listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4]) = Hstar) :
    HasCycleDecomp Hstar (1 + ((R1.toFinset ∩ Qb2.toFinset).card + 1)) := by
  have hQb1G : IsPathBetween G Kb.x1 Kb.x2 Qb1 := ⟨hQb1.1, hQb1.2.1, adjChain_mono sdiff_le hQb1.2.2⟩
  have hQb1_sp := isPathBetween_split (hQb1_eq ▸ hQb1G)
  rcases List.append_of_mem hv34 with ⟨M34a, M34b, hM34_eq⟩
  have hndKb := Kb.hall_nodup
  have hb34 : Kb.x3 ≠ Kb.x4 := by
    have h1 := List.nodup_cons.mp hndKb; have h2 := List.nodup_cons.mp h1.2; have h3 := List.nodup_cons.mp h2.2
    exact fun h => h3.1 (by simp [h])
  rcases k4Graph_path_nodups Kb with ⟨_, _, _, _, _, hnd34⟩
  have hbP34 : IsPathBetween G Kb.x3 Kb.x4 Kb.M34 := ⟨hb34, hnd34, Kb.p34⟩
  have hM34_sp := isPathBetween_split (hM34_eq ▸ hbP34)
  rcases k4Graph_paths_disj Kb with ⟨d01, d02, _, d03, _, _, _, d14, d24, d34, d05, d15, d25, d35, d45⟩
  have hdec_C := step4_ordered_cycleC v Kb Qb1 R1 R2 M34a M34b hQb1 hQb1_av hQb1_eq hv34 hM34_eq hv_uniq hQb1_zero
  have hdec_AB := step4_ordered_pathAB v Kb Qb1 Qb2 R1 R2 M34a M34b hQb1 hQb2 hQb12 hQb1_av hQb2_av hQb1_eq hv34 hM34_eq hv_uniq hQb1_zero hQb2_zero
  have hC_AB_disj :
      (listGraph G (Kb.x2 :: Kb.M23 ++ [Kb.x3]) ⊔ listGraph G (Kb.x1 :: Kb.M13 ++ [Kb.x3]) ⊔
       listGraph G (Kb.x1 :: Kb.M14 ++ [Kb.x4]) ⊔ listGraph G (v :: M34b ++ [Kb.x4]) ⊔
       listGraph G (v :: R2 ++ [Kb.x2])) ⊓
      ((listGraph G (Kb.x1 :: R1 ++ [v]) ⊔ listGraph G (Kb.x3 :: M34a ++ [v])) ⊔
       (listGraph G (Kb.x1 :: Kb.M12 ++ [Kb.x2]) ⊔ listGraph G (Kb.x2 :: Kb.M24 ++ [Kb.x4]) ⊔
        listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4]))) = ⊥ := by
    have hnd34_e := nodup_listEdges hbP34.2.1; rw [hM34_eq, hM34_sp.2.2, List.nodup_append] at hnd34_e
    have hndQ1_e := nodup_listEdges hQb1G.2.1; rw [hQb1_eq, hQb1_sp.2.2, List.nodup_append] at hndQ1_e
    have hM34a_le : listGraph G (Kb.x3 :: M34a ++ [v]) ≤ listGraph G (Kb.x3 :: Kb.M34 ++ [Kb.x4]) :=
      fun _ _ h => ⟨h.1, by rw [hM34_eq, hM34_sp.2.2]; exact List.mem_append_left _ h.2⟩
    have hM34b_le : listGraph G (v :: M34b ++ [Kb.x4]) ≤ listGraph G (Kb.x3 :: Kb.M34 ++ [Kb.x4]) :=
      fun _ _ h => ⟨h.1, by rw [hM34_eq, hM34_sp.2.2]; exact List.mem_append_right _ h.2⟩
    have hR1_le : listGraph G (Kb.x1 :: R1 ++ [v]) ≤ listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) :=
      fun _ _ h => ⟨h.1, by rw [hQb1_eq, hQb1_sp.2.2]; exact List.mem_append_left _ h.2⟩
    have hR2_le : listGraph G (v :: R2 ++ [Kb.x2]) ≤ listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) :=
      fun _ _ h => ⟨h.1, by rw [hQb1_eq, hQb1_sp.2.2]; exact List.mem_append_right _ h.2⟩
    have hM34ba : listGraph G (v :: M34b ++ [Kb.x4]) ⊓ listGraph G (Kb.x3 :: M34a ++ [v]) = ⊥ := by
      ext a b; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
      rintro ⟨_, hL⟩ ⟨_, hR⟩; exact hnd34_e.2.2 s(a, b) hR s(a, b) hL rfl
    have hR21 : listGraph G (v :: R2 ++ [Kb.x2]) ⊓ listGraph G (Kb.x1 :: R1 ++ [v]) = ⊥ := by
      ext a b; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
      rintro ⟨_, hL⟩ ⟨_, hR⟩; exact hndQ1_e.2.2 s(a, b) hR s(a, b) hL rfl
    have hKQ1 : k4Graph Kb ⊓ listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) = ⊥ := by
      ext a b; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro hH ⟨_, hq⟩; exact (adj_of_mem_listEdges hQb1.2.2 hq).2 hH
    have hKQ2 : k4Graph Kb ⊓ listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4]) = ⊥ := by
      ext a b; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro hH ⟨_, hq⟩; exact (adj_of_mem_listEdges hQb2.2.2 hq).2 hH
    have hQ12 : listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) ⊓ listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4]) = ⊥ := by
      ext a b; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
      rintro ⟨_, h1⟩ ⟨_, h2⟩; exact Finset.disjoint_left.mp hQb12 (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
    have hmono : ∀ {A B C D : SimpleGraph V}, A ≤ C → B ≤ D → C ⊓ D = ⊥ → A ⊓ B = ⊥ :=
      fun hAC hBD hbot => le_bot_iff.mp ((inf_le_inf hAC hBD).trans hbot.le)
    have hsup_l : ∀ {A B C : SimpleGraph V}, A ⊓ C = ⊥ → B ⊓ C = ⊥ → (A ⊔ B) ⊓ C = ⊥ :=
      fun h1 h2 => by rw [inf_sup_right, h1, h2, bot_sup_eq]
    have hsup_r : ∀ {A B C : SimpleGraph V}, A ⊓ B = ⊥ → A ⊓ C = ⊥ → A ⊓ (B ⊔ C) = ⊥ :=
      fun h1 h2 => by rw [inf_sup_left, h1, h2, bot_sup_eq]
    have h12K : listGraph G (Kb.x1 :: Kb.M12 ++ [Kb.x2]) ≤ k4Graph Kb :=
      le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    have h13K : listGraph G (Kb.x1 :: Kb.M13 ++ [Kb.x3]) ≤ k4Graph Kb :=
      le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    have h14K : listGraph G (Kb.x1 :: Kb.M14 ++ [Kb.x4]) ≤ k4Graph Kb :=
      le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
    have h23K : listGraph G (Kb.x2 :: Kb.M23 ++ [Kb.x3]) ≤ k4Graph Kb :=
      le_sup_right.trans (le_sup_left.trans le_sup_left)
    have h24K : listGraph G (Kb.x2 :: Kb.M24 ++ [Kb.x4]) ≤ k4Graph Kb := le_sup_right.trans le_sup_left
    have h34K : listGraph G (Kb.x3 :: Kb.M34 ++ [Kb.x4]) ≤ k4Graph Kb := le_sup_right
    have hQ1K : listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) ⊓ k4Graph Kb = ⊥ := by rw [inf_comm]; exact hKQ1
    refine hsup_l (hsup_l (hsup_l (hsup_l ?_ ?_) ?_) ?_) ?_
    · exact hsup_r (hsup_r (hmono h23K hR1_le hKQ1) (hmono le_rfl hM34a_le d35))
        (hsup_r (hsup_r (by rw [inf_comm]; exact d03) d34) (hmono h23K le_rfl hKQ2))
    · exact hsup_r (hsup_r (hmono h13K hR1_le hKQ1) (hmono le_rfl hM34a_le d15))
        (hsup_r (hsup_r (by rw [inf_comm]; exact d01) d14) (hmono h13K le_rfl hKQ2))
    · exact hsup_r (hsup_r (hmono h14K hR1_le hKQ1) (hmono le_rfl hM34a_le d25))
        (hsup_r (hsup_r (by rw [inf_comm]; exact d02) d24) (hmono h14K le_rfl hKQ2))
    · exact hsup_r (hsup_r (hmono (hM34b_le.trans h34K) hR1_le hKQ1) hM34ba)
        (hsup_r (hsup_r (hmono hM34b_le le_rfl (by rw [inf_comm]; exact d05)) (hmono hM34b_le le_rfl (by rw [inf_comm]; exact d45)))
          (hmono (hM34b_le.trans h34K) le_rfl hKQ2))
    · exact hsup_r (hsup_r hR21 (hmono hR2_le (hM34a_le.trans h34K) hQ1K))
        (hsup_r (hsup_r (hmono hR2_le h12K hQ1K) (hmono hR2_le h24K hQ1K))
          (hmono hR2_le le_rfl hQ12))
  have htot := hasCycleDecomp_union hC_AB_disj hdec_C hdec_AB
  have hEq_tot :
      (listGraph G (Kb.x2 :: Kb.M23 ++ [Kb.x3]) ⊔ listGraph G (Kb.x1 :: Kb.M13 ++ [Kb.x3]) ⊔
       listGraph G (Kb.x1 :: Kb.M14 ++ [Kb.x4]) ⊔ listGraph G (v :: M34b ++ [Kb.x4]) ⊔
       listGraph G (v :: R2 ++ [Kb.x2])) ⊔
      ((listGraph G (Kb.x1 :: R1 ++ [v]) ⊔ listGraph G (Kb.x3 :: M34a ++ [v])) ⊔
       (listGraph G (Kb.x1 :: Kb.M12 ++ [Kb.x2]) ⊔ listGraph G (Kb.x2 :: Kb.M24 ++ [Kb.x4]) ⊔
        listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4]))) = Hstar := by
    rw [← hHs_eq]
    have h34_u : listGraph G (Kb.x3 :: Kb.M34 ++ [Kb.x4]) =
        listGraph G (Kb.x3 :: M34a ++ [v]) ⊔ listGraph G (v :: M34b ++ [Kb.x4]) := by
      ext a b; simp only [SimpleGraph.sup_adj, listGraph]
      rw [hM34_eq, hM34_sp.2.2, List.mem_append]; tauto
    have hQ1_u : listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) =
        listGraph G (Kb.x1 :: R1 ++ [v]) ⊔ listGraph G (v :: R2 ++ [Kb.x2]) := by
      ext a b; simp only [SimpleGraph.sup_adj, listGraph]
      rw [hQb1_eq, hQb1_sp.2.2, List.mem_append]; tauto
    unfold k4Graph; rw [h34_u, hQ1_u]; ac_rfl
  rwa [hEq_tot] at htot

/-- Ordered special subcase (`|R1 ∩ Qb2| ≤ |R2 ∩ Qb2|`) when `S_tot = 1` with unique intersection `v ∈ M34 ∩ Qb1`. -/
private lemma step4_solve_ordered [Fintype V] {G Hstar : SimpleGraph V}
    (hdeg : ∀ v, deg G v = 2 ∨ deg G v = 4)
    (hHstar_le : Hstar ≤ G)
    (hcombine_IH : ∀ (k m : ℕ), HasCycleDecomp Hstar k →
      (noniso (G \ Hstar)).card + m ≤ Fintype.card V → 1 ≤ m → 2 * k ≤ m →
      HasCycleDecomp G ((Fintype.card V - 1) / 2))
    (v : V) (Kb : K4Subdiv G) (Qb1 Qb2 R1 R2 : List V)
    (hQb1 : IsPathBetween (G \ k4Graph Kb) Kb.x1 Kb.x2 Qb1)
    (hQb2 : IsPathBetween (G \ k4Graph Kb) Kb.x3 Kb.x4 Qb2)
    (hQb12 : Disjoint (listEdges (Kb.x1 :: Qb1 ++ [Kb.x2])).toFinset (listEdges (Kb.x3 :: Qb2 ++ [Kb.x4])).toFinset)
    (hQb1_av : ∀ z ∈ Qb1, z ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V))
    (hQb2_av : ∀ z ∈ Qb2, z ∉ ([Kb.x1, Kb.x2, Kb.x3, Kb.x4] : List V))
    (hQb1_eq : Qb1 = R1 ++ v :: R2) (hv34 : v ∈ Kb.M34)
    (hv_uniq : ∀ z ∈ Kb.M34, z ∈ Qb1 → z = v)
    (hQb1_zero : ∀ z ∈ Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24, z ∉ Qb1)
    (hQb2_zero : ∀ z ∈ Kb.M12 ++ Kb.M13 ++ Kb.M14 ++ Kb.M23 ++ Kb.M24 ++ Kb.M34, z ∉ Qb2)
    (ht12 : (R1.toFinset ∩ Qb2.toFinset).card ≤ (R2.toFinset ∩ Qb2.toFinset).card)
    (hHs_eq : k4Graph Kb ⊔ listGraph G (Kb.x1 :: Qb1 ++ [Kb.x2]) ⊔ listGraph G (Kb.x3 :: Qb2 ++ [Kb.x4]) = Hstar) :
    HasCycleDecomp G ((Fintype.card V - 1) / 2) :=
  hcombine_IH (1 + ((R1.toFinset ∩ Qb2.toFinset).card + 1)) (5 + 2 * (R1.toFinset ∩ Qb2.toFinset).card)
    (step4_ordered_decomp v Kb Qb1 Qb2 R1 R2 hQb1 hQb2 hQb12 hQb1_av hQb2_av hQb1_eq hv34 hv_uniq hQb1_zero hQb2_zero hHs_eq)
    (step4_ordered_iso hdeg hHstar_le v Kb Qb1 Qb2 R1 R2 hQb1 hQb2 hQb12 hQb1_av hQb2_av hQb1_eq hv34 hQb2_zero ht12 hHs_eq)
    (by omega) (by omega)

/-- Close the special subcase (`|M34 ∩ Qa1| = 1`, all other 11 intersections empty) by orienting `Qa1`. -/
private lemma step4_final_core [Fintype V] {G Hstar : SimpleGraph V}
    (hdeg : ∀ v, deg G v = 2 ∨ deg G v = 4)
    (hHstar_le : Hstar ≤ G)
    (hcombine_IH : ∀ (k m : ℕ), HasCycleDecomp Hstar k →
      (noniso (G \ Hstar)).card + m ≤ Fintype.card V → 1 ≤ m → 2 * k ≤ m →
      HasCycleDecomp G ((Fintype.card V - 1) / 2))
    (Ka : K4Subdiv G) (Qa1 Qa2 : List V)
    (hQa1 : IsPathBetween (G \ k4Graph Ka) Ka.x1 Ka.x2 Qa1)
    (hQa2 : IsPathBetween (G \ k4Graph Ka) Ka.x3 Ka.x4 Qa2)
    (hQa12 : Disjoint (listEdges (Ka.x1 :: Qa1 ++ [Ka.x2])).toFinset (listEdges (Ka.x3 :: Qa2 ++ [Ka.x4])).toFinset)
    (hQa1_av : ∀ z ∈ Qa1, z ∉ ([Ka.x1, Ka.x2, Ka.x3, Ka.x4] : List V))
    (hQa2_av : ∀ z ∈ Qa2, z ∉ ([Ka.x1, Ka.x2, Ka.x3, Ka.x4] : List V))
    (hs34_eq1 : (Ka.M34.toFinset ∩ Qa1.toFinset).card = 1)
    (hQa1_zero : ∀ z ∈ Ka.M12 ++ Ka.M13 ++ Ka.M14 ++ Ka.M23 ++ Ka.M24, z ∉ Qa1)
    (hQa2_zero : ∀ z ∈ Ka.M12 ++ Ka.M13 ++ Ka.M14 ++ Ka.M23 ++ Ka.M24 ++ Ka.M34, z ∉ Qa2)
    (hHstar_eq : k4Graph Ka ⊔ listGraph G (Ka.x1 :: Qa1 ++ [Ka.x2]) ⊔ listGraph G (Ka.x3 :: Qa2 ++ [Ka.x4]) = Hstar) :
    HasCycleDecomp G ((Fintype.card V - 1) / 2) := by
  have hrev_cnt : ∀ (M Q : List V), (M.reverse.toFinset ∩ Q.toFinset).card = (M.toFinset ∩ Q.toFinset).card := by
    intro M Q; congr 1; ext z; simp
  rcases Finset.card_eq_one.mp hs34_eq1 with ⟨v, hv_set⟩
  have hv_mem : v ∈ Ka.M34.toFinset ∩ Qa1.toFinset := by rw [hv_set]; simp
  rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hv_mem
  rcases List.append_of_mem hv_mem.2 with ⟨R1_0, R2_0, hQa1_split⟩
  have hsolve_ordered := step4_solve_ordered hdeg hHstar_le hcombine_IH v
  have hv_uniq : ∀ z ∈ Ka.M34, z ∈ Qa1 → z = v := fun z hz1 hz2 => by
    have : z ∈ Ka.M34.toFinset ∩ Qa1.toFinset := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz1, List.mem_toFinset.mpr hz2⟩
    rw [hv_set, Finset.mem_singleton] at this; exact this
  by_cases hord : (R1_0.toFinset ∩ Qa2.toFinset).card ≤ (R2_0.toFinset ∩ Qa2.toFinset).card
  · exact hsolve_ordered Ka Qa1 Qa2 R1_0 R2_0 hQa1 hQa2 hQa12 hQa1_av hQa2_av hQa1_split hv_mem.1 hv_uniq hQa1_zero hQa2_zero hord hHstar_eq
  · let Kb := k4Subdiv_swap12 Ka
    have hKb_eq : k4Graph Kb = k4Graph Ka := by
      dsimp only [k4Graph, Kb, k4Subdiv_swap12]
      rw [listGraph_pathBetween_reverse]; ac_rfl
    have hQa1_rev_eq : Qa1.reverse = R2_0.reverse ++ v :: R1_0.reverse := by rw [hQa1_split]; simp [List.reverse_append]
    apply hsolve_ordered Kb Qa1.reverse Qa2 R2_0.reverse R1_0.reverse
      (by rw [hKb_eq]; exact isPathBetween_reverse hQa1)
      (by rw [hKb_eq]; exact hQa2)
      (by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact Finset.disjoint_left.mp hQa12
          (List.mem_toFinset.mpr ((listEdges_pathBetween_reverse _ _ _ _).mp (List.mem_toFinset.mp h1))) h2)
      (fun z hz h => hQa1_av z (List.mem_reverse.mp hz) (by
        simp only [Kb, k4Subdiv_swap12, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))))
      (fun z hz h => hQa2_av z hz (by
        simp only [Kb, k4Subdiv_swap12, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))))
      hQa1_rev_eq hv_mem.1 (fun z hz1 hz2 => hv_uniq z hz1 (List.mem_reverse.mp hz2))
      (fun z hz h => hQa1_zero z (by
        simp only [Kb, k4Subdiv_swap12, List.mem_append, List.mem_reverse] at hz ⊢
        rcases hz with (((h12 | h23) | h24) | h13) | h14
        · exact Or.inl (Or.inl (Or.inl (Or.inl h12)))
        · exact Or.inl (Or.inr h23)
        · exact Or.inr h24
        · exact Or.inl (Or.inl (Or.inl (Or.inr h13)))
        · exact Or.inl (Or.inl (Or.inr h14))) (List.mem_reverse.mp h))
      (fun z hz h => hQa2_zero z (by
        simp only [Kb, k4Subdiv_swap12, List.mem_append, List.mem_reverse] at hz ⊢
        rcases hz with ((((h12 | h23) | h24) | h13) | h14) | h34
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h12))))
        · exact Or.inl (Or.inl (Or.inr h23))
        · exact Or.inl (Or.inr h24)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h13))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h14)))
        · exact Or.inr h34) h)
      (by rw [hrev_cnt, hrev_cnt]; omega)
      (by rw [hKb_eq, listGraph_pathBetween_reverse]; exact hHstar_eq)

/-- **Step 4 Closing Lemma (`step4_n_ge_9`):** Given `9 ≤ |V|`, all degrees in `{2, 4}`, a `K₄`-subdivision `K`,
and the IH that every strict subgraph `G*` with `(noniso G*).card < |V|` and degrees in `{0, 2, 4}` has
a cycle decomposition into `≤ ((noniso G*).card - 1) / 2` cycles, prove `HasCycleDecomp G ((|V| - 1) / 2)`! -/
private lemma step4_n_ge_9 [Fintype V] {G : SimpleGraph V}
    (hn9 : 9 ≤ Fintype.card V)
    (hdeg : ∀ v, deg G v = 2 ∨ deg G v = 4)
    (hIH : ∀ G' : SimpleGraph V, (efin G').Nonempty → (noniso G').card < Fintype.card V →
      (∀ v, deg G' v = 0 ∨ deg G' v = 2 ∨ deg G' v = 4) →
      HasCycleDecomp G' (((noniso G').card - 1) / 2))
    (K0 : K4Subdiv G) :
    HasCycleDecomp G ((Fintype.card V - 1) / 2) := by
  rcases extract_Q1_Q2 hdeg K0 with ⟨K, Q1, Q2, hQ1, hQ2, hQ12_disj, hQ1_av, hQ2_av⟩
  -- Abbreviations
  let H := k4Graph K
  have hH_le : H ≤ G := k4Graph_le K
  have hR_le : G \ H ≤ G := sdiff_le
  have hQ1G : IsPathBetween G K.x1 K.x2 Q1 := ⟨hQ1.1, hQ1.2.1, adjChain_mono hR_le hQ1.2.2⟩
  have hQ2G : IsPathBetween G K.x3 K.x4 Q2 := ⟨hQ2.1, hQ2.2.1, adjChain_mono hR_le hQ2.2.2⟩
  let gQ1 := listGraph G (K.x1 :: Q1 ++ [K.x2])
  let gQ2 := listGraph G (K.x3 :: Q2 ++ [K.x4])
  let gP12 := listGraph G (K.x1 :: K.M12 ++ [K.x2])
  let gP13 := listGraph G (K.x1 :: K.M13 ++ [K.x3])
  let gP14 := listGraph G (K.x1 :: K.M14 ++ [K.x4])
  let gP23 := listGraph G (K.x2 :: K.M23 ++ [K.x3])
  let gP24 := listGraph G (K.x2 :: K.M24 ++ [K.x4])
  let gP34 := listGraph G (K.x3 :: K.M34 ++ [K.x4])
  let Hstar := H ⊔ gQ1 ⊔ gQ2
  have hHstar_le : Hstar ≤ G := sup_le (sup_le hH_le (listGraph_le _)) (listGraph_le _)
  have hHQ1_disj : H ⊓ gQ1 = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hH ⟨_, hq⟩
    have hR := adj_of_mem_listEdges hQ1.2.2 hq
    exact hR.2 hH
  have hHQ2_disj : H ⊓ gQ2 = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hH ⟨_, hq⟩
    have hR := adj_of_mem_listEdges hQ2.2.2 hq
    exact hR.2 hH
  have hQ12_inf : gQ1 ⊓ gQ2 = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro ⟨_, h1⟩ ⟨_, h2⟩
    exact Finset.disjoint_left.mp hQ12_disj (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
  have hHQ1_Q2_disj : (H ⊔ gQ1) ⊓ gQ2 = ⊥ := by rw [inf_sup_right, hHQ2_disj, hQ12_inf, bot_sup_eq]
  -- Degree of Hstar at any vertex
  have hdegH := deg_k4Graph K
  have hdeg_Hstar : ∀ v, deg Hstar v = deg H v + deg gQ1 v + deg gQ2 v := fun v => by
    dsimp only [Hstar]
    rw [deg_sup_of_disj hHQ1_Q2_disj v, deg_sup_of_disj hHQ1_disj v]
  -- Extract distinctness & IsPathBetween for all 6 K-paths
  have hndK := K.hall_nodup
  have hxs : K.x1 ≠ K.x2 ∧ K.x1 ≠ K.x3 ∧ K.x1 ≠ K.x4 ∧ K.x2 ≠ K.x3 ∧ K.x2 ≠ K.x4 ∧ K.x3 ≠ K.x4 := by
    have h1 := List.nodup_cons.mp hndK; have h2 := List.nodup_cons.mp h1.2; have h3 := List.nodup_cons.mp h2.2
    exact ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]),
           fun h => h2.1 (by simp [h]), fun h => h2.1 (by simp [h]), fun h => h3.1 (by simp [h])⟩
  rcases hxs with ⟨hx12, hx13, hx14, hx23, hx24, hx34⟩
  -- Every vertex of Hstar has EVEN degree in Hstar, so G \ Hstar has all degrees in {0, 2, 4}!
  have hdeg_Gstar : ∀ v, deg (G \ Hstar) v = 0 ∨ deg (G \ Hstar) v = 2 ∨ deg (G \ Hstar) v = 4 := by
    intro v
    have hsum := deg_sdiff hHstar_le v
    have hHs := hdeg_Hstar v
    have hd1 : deg gQ1 v = if v = K.x1 ∨ v = K.x2 then 1 else if v ∈ Q1 then 2 else 0 :=
      deg_listGraph_path hQ1G.2.2 hQ1G.2.1 v
    have hd2 : deg gQ2 v = if v = K.x3 ∨ v = K.x4 then 1 else if v ∈ Q2 then 2 else 0 :=
      deg_listGraph_path hQ2G.2.2 hQ2G.2.1 v
    by_cases hbr : v ∈ ([K.x1, K.x2, K.x3, K.x4] : List V)
    · have hH3 : deg H v = 3 := hdegH.1 v hbr
      have hQ1not : v ∉ Q1 := fun h => hQ1_av v h hbr
      have hQ2not : v ∉ Q2 := fun h => hQ2_av v h hbr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl | rfl | rfl
      · rw [if_pos (Or.inl rfl)] at hd1; simp only [hx13, hx14, or_self, ↓reduceIte, hQ2not] at hd2; rcases hdeg K.x1 with h | h <;> omega
      · rw [if_pos (Or.inr rfl)] at hd1; simp only [hx23, hx24, or_self, ↓reduceIte, hQ2not] at hd2; rcases hdeg K.x2 with h | h <;> omega
      · simp only [hx13.symm, hx23.symm, or_self, ↓reduceIte, hQ1not] at hd1; rw [if_pos (Or.inl rfl)] at hd2; rcases hdeg K.x3 with h | h <;> omega
      · simp only [hx14.symm, hx24.symm, or_self, ↓reduceIte, hQ1not] at hd1; rw [if_pos (Or.inr rfl)] at hd2; rcases hdeg K.x4 with h | h <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hbr
      rcases hbr with ⟨h1, h2, h3, h4⟩
      simp only [h1, h2, h3, h4, or_self, ↓reduceIte] at hd1 hd2
      have hHev : deg H v = 0 ∨ deg H v = 2 := by
        by_cases hM : v ∈ K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34
        · exact Or.inr (hdegH.2.1 v hM)
        · exact Or.inl (hdegH.2.2 v (by simp only [List.mem_cons, not_or]; exact ⟨h1, h2, h3, h4, hM⟩))
      rcases hHev with hH0 | hH2 <;> rcases hdeg v with hg | hg <;> split_ifs at hd1 hd2 <;> omega
  -- Define the 12 intersection sets S_{ij}^k and Σ
  let S12_1 := K.M12.toFinset ∩ Q1.toFinset; let S12_2 := K.M12.toFinset ∩ Q2.toFinset
  let S13_1 := K.M13.toFinset ∩ Q1.toFinset; let S13_2 := K.M13.toFinset ∩ Q2.toFinset
  let S14_1 := K.M14.toFinset ∩ Q1.toFinset; let S14_2 := K.M14.toFinset ∩ Q2.toFinset
  let S23_1 := K.M23.toFinset ∩ Q1.toFinset; let S23_2 := K.M23.toFinset ∩ Q2.toFinset
  let S24_1 := K.M24.toFinset ∩ Q1.toFinset; let S24_2 := K.M24.toFinset ∩ Q2.toFinset
  let S34_1 := K.M34.toFinset ∩ Q1.toFinset; let S34_2 := K.M34.toFinset ∩ Q2.toFinset
  let s12_1 := S12_1.card; let s12_2 := S12_2.card
  let s13_1 := S13_1.card; let s13_2 := S13_2.card
  let s14_1 := S14_1.card; let s14_2 := S14_2.card
  let s23_1 := S23_1.card; let s23_2 := S23_2.card
  let s24_1 := S24_1.card; let s24_2 := S24_2.card
  let s34_1 := S34_1.card; let s34_2 := S34_2.card
  let S_tot := s12_1 + s13_1 + s14_1 + s23_1 + s24_1 + s34_1 + s12_2 + s13_2 + s14_2 + s23_2 + s24_2 + s34_2
  -- Every vertex in M_all ∩ Q_k has deg H = 2 and deg gQk = 2 ⇒ deg Hstar = 4 ⇒ isolated in G \ Hstar AND ∉ Q_{3-k}!
  let M_all := K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34
  have hQ_disj_on_M : ∀ z ∈ M_all, z ∈ Q1 → z ∉ Q2 := by
    intro z hz hq1 hq2
    have hH2 : deg H z = 2 := hdegH.2.1 z hz
    have h1 : deg gQ1 z = if z = K.x1 ∨ z = K.x2 then 1 else if z ∈ Q1 then 2 else 0 :=
      deg_listGraph_path hQ1G.2.2 hQ1G.2.1 z
    have h2 : deg gQ2 z = if z = K.x3 ∨ z = K.x4 then 1 else if z ∈ Q2 then 2 else 0 :=
      deg_listGraph_path hQ2G.2.2 hQ2G.2.1 z
    have hav1 := hQ1_av z hq1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hav1
    rw [if_neg (by rintro (h | h); exact hav1.1 h; exact hav1.2.1 h), if_pos hq1] at h1
    rw [if_neg (by rintro (h | h); exact hav1.2.2.1 h; exact hav1.2.2.2 h), if_pos hq2] at h2
    have hHs := hdeg_Hstar z
    have hle := deg_mono hHstar_le z
    rcases hdeg z with h | h <;> omega
  have hiso_all : ∀ z, (z ∈ ([K.x1, K.x2, K.x3, K.x4] : List V) ∨ (z ∈ M_all ∧ (z ∈ Q1 ∨ z ∈ Q2))) →
      z ∉ noniso (G \ Hstar) := by
    intro z hz hni
    have hpos : 0 < deg (G \ Hstar) z := (Finset.mem_filter.mp hni).2
    have hsum := deg_sdiff hHstar_le z
    have hHs := hdeg_Hstar z
    have hd1 : deg gQ1 z = if z = K.x1 ∨ z = K.x2 then 1 else if z ∈ Q1 then 2 else 0 :=
      deg_listGraph_path hQ1G.2.2 hQ1G.2.1 z
    have hd2 : deg gQ2 z = if z = K.x3 ∨ z = K.x4 then 1 else if z ∈ Q2 then 2 else 0 :=
      deg_listGraph_path hQ2G.2.2 hQ2G.2.1 z
    rcases hz with hbr | ⟨hM, hq1 | hq2⟩
    · have hH3 : deg H z = 3 := hdegH.1 z hbr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl | rfl | rfl
      · rw [if_pos (Or.inl rfl)] at hd1; rcases hdeg K.x1 with h | h <;> omega
      · rw [if_pos (Or.inr rfl)] at hd1; rcases hdeg K.x2 with h | h <;> omega
      · rw [if_pos (Or.inl rfl)] at hd2; rcases hdeg K.x3 with h | h <;> omega
      · rw [if_pos (Or.inr rfl)] at hd2; rcases hdeg K.x4 with h | h <;> omega
    · have hH2 : deg H z = 2 := hdegH.2.1 z hM; have hav := hQ1_av z hq1
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hav
      rw [if_neg (by rintro (h | h); exact hav.1 h; exact hav.2.1 h), if_pos hq1] at hd1
      rcases hdeg z with h | h <;> omega
    · have hH2 : deg H z = 2 := hdegH.2.1 z hM; have hav := hQ2_av z hq2
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hav
      rw [if_neg (by rintro (h | h); exact hav.2.2.1 h; exact hav.2.2.2 h), if_pos hq2] at hd2
      rcases hdeg z with h | h <;> omega
  -- Count ≥ 4 + S_tot isolated vertices in G \ Hstar!
  have hiso_4_Sigma : (noniso (G \ Hstar)).card + (4 + S_tot) ≤ Fintype.card V := by
    let B : Finset V := {K.x1, K.x2, K.x3, K.x4}
    let U1 : Finset V := M_all.toFinset ∩ Q1.toFinset
    let U2 : Finset V := M_all.toFinset ∩ Q2.toFinset
    have hB_card : B.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hx34]
      · simp [hx23, hx24]
      · simp [hx12, hx13, hx14]
    have hU1_card : U1.card = s12_1 + s13_1 + s14_1 + s23_1 + s24_1 + s34_1 := by
      have hdisj_M : ∀ (L1 L2 : List V), (∀ z ∈ L1, z ∉ L2) →
          Disjoint (L1.toFinset ∩ Q1.toFinset) (L2.toFinset ∩ Q1.toFinset) := fun L1 L2 hd => by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact hd z (List.mem_toFinset.mp (Finset.mem_inter.mp h1).1) (List.mem_toFinset.mp (Finset.mem_inter.mp h2).1)
      have hnd_M : M_all.Nodup :=
        (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hndK).2).2).2).2
      have h1 : ∀ {A B : List V}, (A ++ B).Nodup →
          ((A ++ B).toFinset ∩ Q1.toFinset).card = (A.toFinset ∩ Q1.toFinset).card + (B.toFinset ∩ Q1.toFinset).card := by
        intro A B hAB
        have hu : (A ++ B).toFinset ∩ Q1.toFinset = (A.toFinset ∩ Q1.toFinset) ∪ (B.toFinset ∩ Q1.toFinset) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union, List.mem_toFinset, List.mem_append]; exact or_and_right
        rw [hu, Finset.card_union_of_disjoint (hdisj_M A B fun z hz hb => (List.nodup_append.mp hAB).2.2 z hz z hb rfl)]
      dsimp only [U1, M_all, s12_1, s13_1, s14_1, s23_1, s24_1, s34_1, S12_1, S13_1, S14_1, S23_1, S24_1, S34_1]
      rw [h1 hnd_M, h1 (List.nodup_append.mp hnd_M).1,
          h1 (List.nodup_append.mp (List.nodup_append.mp hnd_M).1).1,
          h1 (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_M).1).1).1,
          h1 (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_M).1).1).1).1]
    have hU2_card : U2.card = s12_2 + s13_2 + s14_2 + s23_2 + s24_2 + s34_2 := by
      have hdisj_M : ∀ (L1 L2 : List V), (∀ z ∈ L1, z ∉ L2) →
          Disjoint (L1.toFinset ∩ Q2.toFinset) (L2.toFinset ∩ Q2.toFinset) := fun L1 L2 hd => by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact hd z (List.mem_toFinset.mp (Finset.mem_inter.mp h1).1) (List.mem_toFinset.mp (Finset.mem_inter.mp h2).1)
      have hnd_M : M_all.Nodup :=
        (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hndK).2).2).2).2
      have h1 : ∀ {A B : List V}, (A ++ B).Nodup →
          ((A ++ B).toFinset ∩ Q2.toFinset).card = (A.toFinset ∩ Q2.toFinset).card + (B.toFinset ∩ Q2.toFinset).card := by
        intro A B hAB
        have hu : (A ++ B).toFinset ∩ Q2.toFinset = (A.toFinset ∩ Q2.toFinset) ∪ (B.toFinset ∩ Q2.toFinset) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union, List.mem_toFinset, List.mem_append]; exact or_and_right
        rw [hu, Finset.card_union_of_disjoint (hdisj_M A B fun z hz hb => (List.nodup_append.mp hAB).2.2 z hz z hb rfl)]
      dsimp only [U2, M_all, s12_2, s13_2, s14_2, s23_2, s24_2, s34_2, S12_2, S13_2, S14_2, S23_2, S24_2, S34_2]
      rw [h1 hnd_M, h1 (List.nodup_append.mp hnd_M).1,
          h1 (List.nodup_append.mp (List.nodup_append.mp hnd_M).1).1,
          h1 (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_M).1).1).1,
          h1 (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_M).1).1).1).1]
    have hdisj_U12 : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h1 h2
      exact hQ_disj_on_M z h1.1 h1.2 h2.2
    have hdisj_BU : Disjoint B (U1 ∪ U2) := by
      rw [Finset.disjoint_left]; intro z hzB hzU
      have hz_br : z ∈ ([K.x1, K.x2, K.x3, K.x4] : List V) := by simpa [B] using hzB
      rcases Finset.mem_union.mp hzU with h1 | h2
      · exact hQ1_av z (List.mem_toFinset.mp (Finset.mem_inter.mp h1).2) hz_br
      · exact hQ2_av z (List.mem_toFinset.mp (Finset.mem_inter.mp h2).2) hz_br
    have hdisj_ni : Disjoint (noniso (G \ Hstar)) (B ∪ (U1 ∪ U2)) := by
      rw [Finset.disjoint_left]; intro z hni hBU
      apply hiso_all z _ hni
      rcases Finset.mem_union.mp hBU with hB | hU
      · exact Or.inl (by simpa [B] using hB)
      · rcases Finset.mem_union.mp hU with h1 | h2
        · rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h1; exact Or.inr ⟨h1.1, Or.inl h1.2⟩
        · rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h2; exact Or.inr ⟨h2.1, Or.inr h2.2⟩
    have hle := Finset.card_le_univ (noniso (G \ Hstar) ∪ (B ∪ (U1 ∪ U2)))
    rw [Finset.card_union_of_disjoint hdisj_ni, Finset.card_union_of_disjoint hdisj_BU,
        Finset.card_union_of_disjoint hdisj_U12, hB_card, hU1_card, hU2_card] at hle
    dsimp only [S_tot]; omega
  rcases step4_decomps_12 K Q1 Q2 hQ1 hQ2 hQ12_disj hQ1_av hQ2_av with ⟨hD1, hD2⟩
  rcases step4_decomps_3456 K Q1 Q2 hQ1 hQ2 hQ12_disj hQ1_av hQ2_av with ⟨hD3, hD4, hD5, hD6⟩
  -- Case 6a: G \ Hstar has NO edges (Hstar = G)!
  by_cases hGstar_empty : ¬ (efin (G \ Hstar)).Nonempty
  · have hbot : G \ Hstar = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]
      intro huv; exact hGstar_empty ⟨s(u, v), mem_efin.mpr huv⟩
    have hGeq : Hstar = G := by have := sdiff_sup_cancel hHstar_le; rw [hbot, bot_sup_eq] at this; exact this
    rw [← hGeq]
    have h4S : 4 + S_tot ≤ Fintype.card V := by omega
    by_cases h1 : 2 + s14_1 + s34_1 + s23_1 + s13_2 + s12_2 + s24_2 ≤ (Fintype.card V - 1) / 2
    · exact hasCycleDecomp_mono_k hD1 h1
    by_cases h2 : 2 + s13_1 + s34_1 + s24_1 + s23_2 + s12_2 + s14_2 ≤ (Fintype.card V - 1) / 2
    · exact hasCycleDecomp_mono_k hD2 h2
    by_cases h3 : 3 + s12_1 + s23_2 + s24_2 ≤ (Fintype.card V - 1) / 2
    · exact hasCycleDecomp_mono_k hD3 h3
    by_cases h4 : 3 + s12_1 + s13_2 + s14_2 ≤ (Fintype.card V - 1) / 2
    · exact hasCycleDecomp_mono_k hD4 h4
    by_cases h5 : 3 + s13_1 + s23_1 + s34_2 ≤ (Fintype.card V - 1) / 2
    · exact hasCycleDecomp_mono_k hD5 h5
    have h6 : 3 + s14_1 + s24_1 + s34_2 ≤ (Fintype.card V - 1) / 2 := by dsimp only [S_tot] at h4S; omega
    exact hasCycleDecomp_mono_k hD6 h6
  -- Case 6b: G \ Hstar has edges!
  push Not at hGstar_empty
  have hcombine_IH : ∀ (k m : ℕ), HasCycleDecomp Hstar k →
      (noniso (G \ Hstar)).card + m ≤ Fintype.card V → 1 ≤ m → 2 * k ≤ m →
      HasCycleDecomp G ((Fintype.card V - 1) / 2) := by
    intro k m hdecH hiso hm1 h2k
    have hlt : (noniso (G \ Hstar)).card < Fintype.card V := by omega
    have hdecR := hIH (G \ Hstar) hGstar_empty hlt hdeg_Gstar
    have hunion := hasCycleDecomp_union disjoint_sdiff_self_left.eq_bot hdecR hdecH
    rw [sdiff_sup_cancel hHstar_le] at hunion
    have hni3 : 1 ≤ (noniso (G \ Hstar)).card := Finset.card_pos.mpr (efin_nonempty_iff_noniso.mp hGstar_empty)
    exact hasCycleDecomp_mono_k hunion (by omega)
  -- Check if any D1..D6 satisfies 2 * r_i ≤ 4 + S_tot
  have h14S : 1 ≤ 4 + S_tot := Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_add_right 4 S_tot)
  by_cases h1 : 2 * (2 + s14_1 + s34_1 + s23_1 + s13_2 + s12_2 + s24_2) ≤ 4 + S_tot
  · exact hcombine_IH _ (4 + S_tot) hD1 hiso_4_Sigma h14S h1
  by_cases h2 : 2 * (2 + s13_1 + s34_1 + s24_1 + s23_2 + s12_2 + s14_2) ≤ 4 + S_tot
  · exact hcombine_IH _ (4 + S_tot) hD2 hiso_4_Sigma h14S h2
  by_cases h3 : 2 * (3 + s12_1 + s23_2 + s24_2) ≤ 4 + S_tot
  · exact hcombine_IH _ (4 + S_tot) hD3 hiso_4_Sigma h14S h3
  by_cases h4 : 2 * (3 + s12_1 + s13_2 + s14_2) ≤ 4 + S_tot
  · exact hcombine_IH _ (4 + S_tot) hD4 hiso_4_Sigma h14S h4
  by_cases h5 : 2 * (3 + s13_1 + s23_1 + s34_2) ≤ 4 + S_tot
  · exact hcombine_IH _ (4 + S_tot) hD5 hiso_4_Sigma h14S h5
  by_cases h6 : 2 * (3 + s14_1 + s24_1 + s34_2) ≤ 4 + S_tot
  · exact hcombine_IH _ (4 + S_tot) hD6 hiso_4_Sigma h14S h6
  -- By pigeonhole arithmetic, S_tot = 1 and (s34_1 = 1 ∨ s12_2 = 1)!
  have hspecial : (s34_1 = 1 ∧ S_tot = 1) ∨ (s12_2 = 1 ∧ S_tot = 1) := by
    have h1' : 4 + S_tot + 1 ≤ 2 * (2 + s14_1 + s34_1 + s23_1 + s13_2 + s12_2 + s24_2) := Nat.lt_of_not_ge h1
    have h2' : 4 + S_tot + 1 ≤ 2 * (2 + s13_1 + s34_1 + s24_1 + s23_2 + s12_2 + s14_2) := Nat.lt_of_not_ge h2
    have h3' : 4 + S_tot + 1 ≤ 2 * (3 + s12_1 + s23_2 + s24_2) := Nat.lt_of_not_ge h3
    have h4' : 4 + S_tot + 1 ≤ 2 * (3 + s12_1 + s13_2 + s14_2) := Nat.lt_of_not_ge h4
    have h5' : 4 + S_tot + 1 ≤ 2 * (3 + s13_1 + s23_1 + s34_2) := Nat.lt_of_not_ge h5
    have h6' : 4 + S_tot + 1 ≤ 2 * (3 + s14_1 + s24_1 + s34_2) := Nat.lt_of_not_ge h6
    have hsum12 := Nat.add_le_add h1' h2'
    have hsum3456 := Nat.add_le_add (Nat.add_le_add h3' h4') (Nat.add_le_add h5' h6')
    have hsum_all := Nat.add_le_add hsum12 hsum3456
    have hS_le1 : S_tot ≤ 1 := by
      clear h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6' hsum12 hsum3456
      dsimp only [S_tot] at hsum_all ⊢; omega
    have hge1 : 1 ≤ s34_1 + s12_2 := by
      clear h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6' hsum3456 hsum_all hS_le1
      dsimp only [S_tot] at hsum12; omega
    have hleS : s34_1 + s12_2 ≤ S_tot := by
      clear h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6' hsum12 hsum3456 hsum_all hS_le1 hge1
      dsimp only [S_tot]; omega
    omega
  clear h1 h2 h3 h4 h5 h6
  have hfinal_core := step4_final_core hdeg hHstar_le hcombine_IH
  rcases hspecial with ⟨hs34, hStot⟩ | ⟨hs12, hStot⟩
  · have hzero : ∀ (M Q : List V), (M.toFinset ∩ Q.toFinset).card = 0 → ∀ z ∈ M, z ∉ Q := by
      intro M Q h0 z hzM hzQ
      have : z ∈ M.toFinset ∩ Q.toFinset := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzM, List.mem_toFinset.mpr hzQ⟩
      rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty _ this
    exact hfinal_core K Q1 Q2 hQ1 hQ2 hQ12_disj hQ1_av hQ2_av hs34
      (fun z hz => by
        simp only [List.mem_append] at hz
        rcases hz with (((h | h) | h) | h) | h
        · exact hzero K.M12 Q1 (by change s12_1 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M13 Q1 (by change s13_1 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M14 Q1 (by change s14_1 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M23 Q1 (by change s23_1 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M24 Q1 (by change s24_1 = 0; dsimp only [S_tot] at hStot; omega) z h)
      (fun z hz => by
        simp only [List.mem_append] at hz
        rcases hz with ((((h | h) | h) | h) | h) | h
        · exact hzero K.M12 Q2 (by change s12_2 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M13 Q2 (by change s13_2 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M14 Q2 (by change s14_2 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M23 Q2 (by change s23_2 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M24 Q2 (by change s24_2 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M34 Q2 (by change s34_2 = 0; dsimp only [S_tot] at hStot; omega) z h)
      rfl
  · -- Symmetrical: swap (x1, x2, Q1) ↔ (x3, x4, Q2)!
    let Kswap : K4Subdiv G :=
      { x1 := K.x3, x2 := K.x4, x3 := K.x1, x4 := K.x2
        M12 := K.M34, M13 := K.M13.reverse, M14 := K.M23.reverse
        M23 := K.M14.reverse, M24 := K.M24.reverse, M34 := K.M12
        p12 := K.p34
        p13 := by have := adjChain_reverse K.p13; simpa [List.reverse_append] using this
        p14 := by have := adjChain_reverse K.p23; simpa [List.reverse_append] using this
        p23 := by have := adjChain_reverse K.p14; simpa [List.reverse_append] using this
        p24 := by have := adjChain_reverse K.p24; simpa [List.reverse_append] using this
        p34 := K.p12
        hall_nodup := by
          have hperm : (K.x3 :: K.x4 :: K.x1 :: K.x2 ::
              (K.M34 ++ K.M13.reverse ++ K.M23.reverse ++ K.M14.reverse ++ K.M24.reverse ++ K.M12)).Perm
              (K.x1 :: K.x2 :: K.x3 :: K.x4 ::
              (K.M12 ++ K.M13 ++ K.M14 ++ K.M23 ++ K.M24 ++ K.M34)) := by
            rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_append, List.count_reverse]; omega
          exact hperm.nodup_iff.mpr K.hall_nodup }
    have hKswap_eq : k4Graph Kswap = H := by
      dsimp only [k4Graph, Kswap, H]
      rw [listGraph_pathBetween_reverse, listGraph_pathBetween_reverse,
          listGraph_pathBetween_reverse, listGraph_pathBetween_reverse]; ac_rfl
    have hzero : ∀ (M Q : List V), (M.toFinset ∩ Q.toFinset).card = 0 → ∀ z ∈ M, z ∉ Q := by
      intro M Q h0 z hzM hzQ
      have : z ∈ M.toFinset ∩ Q.toFinset := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzM, List.mem_toFinset.mpr hzQ⟩
      rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty _ this
    exact hfinal_core Kswap Q2 Q1
      (by rw [hKswap_eq]; exact hQ2) (by rw [hKswap_eq]; exact hQ1) hQ12_disj.symm
      (fun z hz h => hQ2_av z hz (by
        simp only [Kswap, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)))
      (fun z hz h => hQ1_av z hz (by
        simp only [Kswap, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)))
      hs12
      (fun z hz => by
        simp only [Kswap, List.mem_append, List.mem_reverse] at hz
        rcases hz with (((h | h) | h) | h) | h
        · exact hzero K.M34 Q2 (by change s34_2 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M13 Q2 (by change s13_2 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M23 Q2 (by change s23_2 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M14 Q2 (by change s14_2 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M24 Q2 (by change s24_2 = 0; dsimp only [S_tot] at hStot; omega) z h)
      (fun z hz => by
        simp only [Kswap, List.mem_append, List.mem_reverse] at hz
        rcases hz with ((((h | h) | h) | h) | h) | h
        · exact hzero K.M34 Q1 (by change s34_1 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M13 Q1 (by change s13_1 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M23 Q1 (by change s23_1 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M14 Q1 (by change s14_1 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M24 Q1 (by change s24_1 = 0; dsimp only [S_tot] at hStot; omega) z h
        · exact hzero K.M12 Q1 (by change s12_1 = 0; dsimp only [S_tot] at hStot; omega) z h)
      (by rw [hKswap_eq]; dsimp only [Hstar, gQ1, gQ2, Kswap]; ac_rfl)

/-- Lift a `HasCycleDecomp` on an induced subgraph `G.induce S` back to a subgraph `H ≤ G`. -/
private lemma hasCycleDecomp_of_induce [Fintype V] {G H : SimpleGraph V} {S : Set V} {k : ℕ}
    [Fintype S]
    (heq : ∀ u v : V, H.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v)
    (hdec : HasCycleDecomp (G.induce S) k) : HasCycleDecomp H k := by
  rcases hdec with ⟨D, hC, hP, hSup, hk⟩
  let f : {u : V // u ∈ S} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ∀ u v : {u : V // u ∈ S}, (G.induce S).Adj u v → H.Adj u.1 v.1 := fun u v h =>
    (heq u.1 v.1).mpr ⟨u.2, v.2, h⟩
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  refine ⟨D.image (fun T => T.image (Sym2.map f)), ?_, ?_, ?_, (Finset.card_image_le).trans hk⟩
  · intro T hT; rcases Finset.mem_image.mp hT with ⟨T', hT', rfl⟩
    exact isCycleEdgeSet_map f hmap (hC T' hT')
  · intro T1 h1 T2 h2 hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h1) with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h2) with ⟨B, hB, rfl⟩
    have hAB : A ≠ B := fun h => hne (congrArg _ h)
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e1, he1', rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e2, he2', hEq⟩
    have := hinj hEq; subst this
    exact Finset.disjoint_left.mp (hP hA hB hAB) he1' he2'
  · intro e
    rw [mem_efin]
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · rintro ⟨T, hT, heT⟩
        rcases Finset.mem_image.mp hT with ⟨T', hT', rfl⟩
        rcases Finset.mem_image.mp heT with ⟨e', he', hEq⟩
        have hsub : T' ⊆ efin (G.induce S) := fun x hx => (hSup x).mp ⟨T', hT', hx⟩
        have hG' := mem_efin.mp (hsub he')
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [Sym2.map_mk] at hEq; rw [← hEq]; exact (heq u.1 w.1).mpr ⟨u.2, w.2, hG'⟩
      · intro hab
        rcases (heq a b).mp hab with ⟨ha, hb, hGab⟩
        have hin : ∃ T' ∈ D, s(⟨a, ha⟩, ⟨b, hb⟩) ∈ T' := (hSup _).mpr (mem_efin.mpr hGab)
        rcases hin with ⟨T', hT', hmem⟩
        exact ⟨T'.image (Sym2.map f), Finset.mem_image_of_mem _ hT',
          Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hmem, rfl⟩⟩

/-- **Main Strengthened Induction (`hajos_maxdeg4`):** Every finite simple graph with all degrees in `{0, 2, 4}`
and nonempty edge set decomposes into at most `((noniso G).card - 1) / 2` cycles. -/
private lemma hajos_maxdeg4 :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      (noniso G).card = n → (efin G).Nonempty →
      (∀ v, deg G v = 0 ∨ deg G v = 2 ∨ deg G v = 4) →
      HasCycleDecomp G ((n - 1) / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hncard hneE hdeg024
    -- First restrict to W := {v : V // v ∈ noniso G} so every vertex of G_W has degree 2 or 4!
    let S : Set V := (noniso G : Set V)
    let W := ↥S
    let Gw : SimpleGraph W := G.induce S
    have hWcard : Fintype.card W = n := by
      have : Fintype.card W = (noniso G).card := Fintype.card_coe (noniso G)
      omega
    have hG_eq_S : ∀ u v : V, G.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := fun u v =>
      ⟨fun h => ⟨mem_noniso.mpr ⟨v, h⟩, mem_noniso.mpr ⟨u, adj_symm h⟩, h⟩, fun h => h.2.2⟩
    suffices HasCycleDecomp Gw ((n - 1) / 2) from hasCycleDecomp_of_induce hG_eq_S this
    have hdegW : ∀ u : W, deg Gw u = 2 ∨ deg Gw u = 4 := by
      intro u
      have hbij : deg Gw u = deg G u.1 := by
        unfold deg
        refine Finset.card_bij (fun (w : W) _ => w.1) ?_ ?_ ?_
        · intro w hw; have h1 : Gw.Adj u w := mem_nbhd.mp hw; exact mem_nbhd.mpr h1
        · intro w1 _ w2 _ h; exact Subtype.ext h
        · intro z hz
          have huz : G.Adj u.1 z := mem_nbhd.mp hz
          exact ⟨⟨z, mem_noniso.mpr ⟨u.1, adj_symm huz⟩⟩, mem_nbhd.mpr huz, rfl⟩
      rw [hbij]
      have hpos : 0 < deg G u.1 := (Finset.mem_filter.mp u.2).2
      rcases hdeg024 u.1 with h | h | h <;> omega
    have hW_ne : (Finset.univ : Finset W).Nonempty := by
      rcases efin_nonempty_iff_noniso.mp hneE with ⟨v, hv⟩
      exact ⟨⟨v, hv⟩, Finset.mem_univ _⟩
    have hn3 : 3 ≤ n := by
      rcases hW_ne with ⟨u, _⟩
      have hu2 : 2 ≤ deg Gw u := by rcases hdegW u with h | h <;> omega
      have hsub : nbhd Gw u ⊆ Finset.univ.erase u := fun w hw =>
        Finset.mem_erase.mpr ⟨(adj_ne (mem_nbhd.mp hw)).symm, Finset.mem_univ w⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hWcard] at this
      unfold deg at hu2; omega
    -- Step 1.1: If Gw is disconnected, split into component C1 and W \ C1!
    by_cases hconn : Gw.Connected
    · -- Step 1.2: If Gw is NOT 2-connected, split at a cut-vertex v!
      by_cases h2c : Is2Conn Gw
      · -- Step 1.3: If ∃ u ≠ v both of deg 2, cycle through u and v drops noniso by ≥ 2!
        by_cases htwo2 : ∃ u v : W, u ≠ v ∧ deg Gw u = 2 ∧ deg Gw v = 2
        · rcases htwo2 with ⟨u, v, huv, hu2, hv2⟩
          rcases exists_cycle_through_two h2c u v huv with ⟨C, hC, huC, hvC⟩
          let K := listGraph Gw (cycleChain C)
          have hKle : K ≤ Gw := listGraph_le _
          have hrem_deg : ∀ w : W, deg (Gw \ K) w = 0 ∨ deg (Gw \ K) w = 2 ∨ deg (Gw \ K) w = 4 := by
            intro w; have hsum := deg_sdiff hKle w
            have hKd := deg_listGraph_cycle hC w
            change deg K w = _ at hKd
            rcases hdegW w with h | h <;> split_ifs at hKd <;> omega
          have hu_iso : u ∉ noniso (Gw \ K) := by
            intro h; have hpos := (Finset.mem_filter.mp h).2; have hsum := deg_sdiff hKle u
            have hKd : deg K u = 2 := by change deg (listGraph Gw (cycleChain C)) u = 2; rw [deg_listGraph_cycle hC u, if_pos huC]
            omega
          have hv_iso : v ∉ noniso (Gw \ K) := by
            intro h; have hpos := (Finset.mem_filter.mp h).2; have hsum := deg_sdiff hKle v
            have hKd : deg K v = 2 := by change deg (listGraph Gw (cycleChain C)) v = 2; rw [deg_listGraph_cycle hC v, if_pos hvC]
            omega
          have hni_le : (noniso (Gw \ K)).card ≤ n - 2 := by
            have hsub : noniso (Gw \ K) ⊆ (Finset.univ.erase u).erase v := fun w hw =>
              Finset.mem_erase.mpr ⟨fun h => hv_iso (h ▸ hw), Finset.mem_erase.mpr ⟨fun h => hu_iso (h ▸ hw), Finset.mem_univ w⟩⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hWcard] at this
            exact this
          by_cases hrem_ne : (efin (Gw \ K)).Nonempty
          · have hdec_rem := ih (noniso (Gw \ K)).card (by omega) W (Gw \ K) rfl hrem_ne hrem_deg
            have hunion := hasCycleDecomp_union disjoint_sdiff_self_left.eq_bot hdec_rem (hasCycleDecomp_single_cycle hC)
            rw [sdiff_sup_cancel hKle] at hunion
            exact hasCycleDecomp_mono_k hunion (by omega)
          · have hbot : Gw \ K = ⊥ := by
              ext a b; simp only [SimpleGraph.bot_adj, iff_false]; intro h; exact hrem_ne ⟨s(a, b), mem_efin.mpr h⟩
            have hKeq : K = Gw := by have := sdiff_sup_cancel hKle; rw [hbot, bot_sup_eq] at this; exact this
            rw [← hKeq]
            exact hasCycleDecomp_mono_k (hasCycleDecomp_single_cycle hC) (by omega)
        · -- At most ONE vertex of degree 2!
          have hatmost1 : ∀ u v : W, deg Gw u = 2 → deg Gw v = 2 → u = v := by
            intro u v hu hv; by_contra huv; exact htwo2 ⟨u, v, huv, hu, hv⟩
          -- Hence at least one vertex has degree 4 (since n ≥ 3), so n ≥ 5!
          have hn5 : 5 ≤ n := by
            have hex4 : ∃ u : W, deg Gw u = 4 := by
              rcases hW_ne with ⟨u0, _⟩
              rcases hdegW u0 with hu02 | hu04
              · have hne2 : (Finset.univ.erase u0 : Finset W).Nonempty := Finset.card_pos.mp (by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ, hWcard]; omega)
                rcases hne2 with ⟨u1, hu1⟩
                have h10 := (Finset.mem_erase.mp hu1).1
                exact ⟨u1, (hdegW u1).resolve_left fun h2 => h10 (hatmost1 u1 u0 h2 hu02)⟩
              · exact ⟨u0, hu04⟩
            rcases hex4 with ⟨u, hu4⟩
            have hsub : nbhd Gw u ⊆ Finset.univ.erase u := fun w hw =>
              Finset.mem_erase.mpr ⟨(adj_ne (mem_nbhd.mp hw)).symm, Finset.mem_univ w⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hWcard] at this
            unfold deg at hu4; omega
          by_cases hn8 : n ≤ 8
          · rw [← hWcard]; exact base_cases_le8 Gw (by omega) (by omega) hdegW hatmost1
          · -- n ≥ 9! Dirac's Theorem gives K_4-subdivision, then Step 4 closes!
            have hE_ge : 2 * n - 2 ≤ (efin Gw).card := by
              have hsum := sum_deg_eq_two_mul_efin Gw
              have hge : 4 * n - 2 ≤ ∑ v : W, deg Gw v := by
                by_cases hex2 : ∃ v0 : W, deg Gw v0 = 2
                · rcases hex2 with ⟨v0, hv0⟩
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0), hv0]
                  have hother : ∀ u ∈ (Finset.univ : Finset W).erase v0, deg Gw u = 4 := fun u hu =>
                    (hdegW u).resolve_left fun h2 => (Finset.mem_erase.mp hu).1 (hatmost1 u v0 h2 hv0)
                  rw [Finset.sum_congr rfl hother]; simp [Finset.card_erase_of_mem, hWcard]; omega
                · push Not at hex2
                  have h4 : ∀ u : W, deg Gw u = 4 := fun u => (hdegW u).resolve_left (hex2 u)
                  rw [Finset.sum_congr rfl (fun u _ => h4 u)]; simp [hWcard]; omega
              omega
            rcases exists_k4_subdiv n W Gw hWcard (by omega) hE_ge with ⟨K0⟩
            rw [← hWcard]
            exact step4_n_ge_9 (by omega) hdegW
              (fun G' hne' hlt' hdeg' => ih (noniso G').card (by omega) W G' rfl hne' hdeg') K0
      · -- Gw is connected (`n ≥ 3`) but NOT 2-connected ⇒ has a cut-vertex `v`!
        have hcut : ∃ v a b : W, ∃ (hav : a ≠ v) (hbv : b ≠ v),
            ¬ (Gw.induce {u : W | u ≠ v}).Reachable ⟨a, hav⟩ ⟨b, hbv⟩ := by
          unfold Is2Conn at h2c
          push Not at h2c
          rcases h2c (by omega) hconn with ⟨v, a, b, hav, hbv, hno⟩
          refine ⟨v, a, b, hav, hbv, fun hreach => ?_⟩
          rcases hreach with ⟨walk⟩
          rcases path_of_walk walk with ⟨L', hL', hL'hd, hL'lt, _⟩
          let L := L'.map Subtype.val
          have hLch : AdjChain Gw L := by
            have haux : ∀ Q : List {u // u ≠ v}, AdjChain (Gw.induce {u | u ≠ v}) Q → AdjChain Gw (Q.map Subtype.val) := by
              intro Q; induction Q with | nil => intro _; trivial | cons x t ihQ =>
                cases t with | nil => intro _; trivial | cons y t' => intro h; exact ⟨h.1, ihQ h.2⟩
            exact haux L' hL'.2.2
          have hLhd : L.head? = some a := by simp only [L, List.head?_map, hL'hd]; rfl
          have hLlt : L.getLast? = some b := by simp only [L, List.getLast?_map, hL'lt]; rfl
          have hLne : L ≠ [] := by simp only [L, ne_eq, List.map_eq_nil_iff]; exact hL'.1
          have hvL : v ∈ L := hno L ⟨hLne, hL'.2.1.map Subtype.val_injective, hLch⟩ hLhd hLlt
          rcases List.mem_map.mp hvL with ⟨u, _, hu⟩
          exact u.2 hu
        rcases hcut with ⟨v, a, b, hav, hbv, hnr⟩
        let Gdel := Gw.induce {u : W | u ≠ v}
        let A : Finset W := Finset.univ.filter (fun u => ∃ hu : u ≠ v, Gdel.Reachable ⟨a, hav⟩ ⟨u, hu⟩)
        let B : Finset W := (Finset.univ.erase v) \ A
        have hv_notA : v ∉ A := fun h => (Finset.mem_filter.mp h).2.1 rfl
        have hv_notB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, SimpleGraph.Reachable.refl _⟩
        have hbB : b ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbv, Finset.mem_univ _⟩,
          fun h => hnr (Finset.mem_filter.mp h).2.2⟩
        have hno_AB : ∀ x ∈ A, ∀ y ∈ B, ¬ Gw.Adj x y := by
          intro x hx y hy hxy
          have hxr := (Finset.mem_filter.mp hx).2
          have hyv := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
          exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv,
            hxr.2.trans (SimpleGraph.Adj.reachable (show Gdel.Adj ⟨x, hxr.1⟩ ⟨y, hyv⟩ from hxy))⟩)
        let G1 : SimpleGraph W :=
          { Adj := fun x y => Gw.Adj x y ∧ (x ∈ insert v A ∧ y ∈ insert v A)
            symm := ⟨fun _ _ h => ⟨adj_symm h.1, h.2.2, h.2.1⟩⟩
            loopless := ⟨fun _ h => adj_irrefl _ h.1⟩ }
        let G2 : SimpleGraph W :=
          { Adj := fun x y => Gw.Adj x y ∧ (x ∈ insert v B ∧ y ∈ insert v B)
            symm := ⟨fun _ _ h => ⟨adj_symm h.1, h.2.2, h.2.1⟩⟩
            loopless := ⟨fun _ h => adj_irrefl _ h.1⟩ }
        have hG12_disj : G1 ⊓ G2 = ⊥ := by
          ext x y; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
          rintro ⟨hxy, hx1, hy1⟩ ⟨_, hx2, hy2⟩
          have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
          simp only [Finset.mem_insert] at hx1 hy1 hx2 hy2
          rcases hx1 with rfl | hxA <;> rcases hy1 with rfl | hyA
          · exact adj_irrefl _ hxy
          · rcases hy2 with rfl | hyB; exact adj_irrefl _ hxy; exact Finset.disjoint_left.mp hAB_disj hyA hyB
          · rcases hx2 with rfl | hxB; exact adj_irrefl _ hxy; exact Finset.disjoint_left.mp hAB_disj hxA hxB
          · rcases hx2 with rfl | hxB; exact hv_notA hxA; exact Finset.disjoint_left.mp hAB_disj hxA hxB
        have hG12_sup : G1 ⊔ G2 = Gw := by
          ext x y; simp only [SimpleGraph.sup_adj, G1, G2]
          refine ⟨fun h => h.elim And.left And.left, fun hxy => ?_⟩
          by_cases hx : x = v
          · subst hx
            by_cases hyA : y ∈ A
            · exact Or.inl ⟨hxy, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hyA⟩
            · exact Or.inr ⟨hxy, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem
                (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(adj_ne hxy).symm, Finset.mem_univ _⟩, hyA⟩)⟩
          · by_cases hxA : x ∈ A
            · by_cases hy : y = v
              · subst hy; exact Or.inl ⟨hxy, Finset.mem_insert_of_mem hxA, Finset.mem_insert_self _ _⟩
              · by_cases hyA : y ∈ A
                · exact Or.inl ⟨hxy, Finset.mem_insert_of_mem hxA, Finset.mem_insert_of_mem hyA⟩
                · exfalso; exact hno_AB x hxA y (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, hyA⟩) hxy
            · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, hxA⟩
              by_cases hy : y = v
              · subst hy; exact Or.inr ⟨hxy, Finset.mem_insert_of_mem hxB, Finset.mem_insert_self _ _⟩
              · by_cases hyA : y ∈ A
                · exfalso; exact hno_AB y hyA x hxB (adj_symm hxy)
                · exact Or.inr ⟨hxy, Finset.mem_insert_of_mem hxB, Finset.mem_insert_of_mem
                    (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, hyA⟩)⟩
        -- Degrees in G1 and G2 are all even (in {0, 2, 4}) by Handshaking Lemma!
        have hdeg1_A : ∀ x ∈ A, deg G1 x = deg Gw x := fun x hx => by
          unfold deg; congr 1; ext y; simp only [mem_nbhd, G1, Finset.mem_insert]
          refine ⟨And.left, fun hxy => ⟨hxy, Or.inr hx, ?_⟩⟩
          by_cases hyv : y = v
          · exact Or.inl hyv
          · by_cases hyA : y ∈ A
            · exact Or.inr hyA
            · exfalso; exact hno_AB x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ _⟩, hyA⟩) hxy
        have hdeg1_out : ∀ x ∉ insert v A, deg G1 x = 0 := fun x hx => by
          rw [deg_eq_zero_iff]; intro y h; exact hx h.2.1
        have hdeg1_v_ev : Even (deg G1 v) := by
          have hsum_ev := even_sum_deg G1
          have hsplit : ∑ x : W, deg G1 x = deg G1 v + ∑ x ∈ A, deg G1 x := by
            have hsub : insert v A ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub (fun x _ hx => hdeg1_out x hx), Finset.sum_insert hv_notA]
          have hA_ev : Even (∑ x ∈ A, deg G1 x) := by
            rw [Finset.sum_congr rfl (fun x hx => hdeg1_A x hx)]
            induction A using Finset.induction_on with
            | empty => exact ⟨0, rfl⟩
            | insert x s hx ihs =>
              rw [Finset.sum_insert hx]
              exact Even.add (by rcases hdegW x with h | h <;> rw [h]; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩) ihs
          rw [hsplit] at hsum_ev
          rcases hsum_ev with ⟨r, hr⟩; rcases hA_ev with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        have hdeg1_024 : ∀ x : W, deg G1 x = 0 ∨ deg G1 x = 2 ∨ deg G1 x = 4 := by
          intro x
          by_cases hx : x = v
          · rw [hx]; have hle := deg_mono (by rw [← hG12_sup]; exact le_sup_left : G1 ≤ Gw) v
            rcases hdeg1_v_ev with ⟨r, hr⟩; rcases hdegW v with h | h <;> omega
          · by_cases hxA : x ∈ A
            · rw [hdeg1_A x hxA]; rcases hdegW x with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
            · exact Or.inl (hdeg1_out x (by simp [hx, hxA]))
        have hdeg2_024 : ∀ x : W, deg G2 x = 0 ∨ deg G2 x = 2 ∨ deg G2 x = 4 := by
          intro x
          have hsum : deg G1 x + deg G2 x = deg Gw x := by rw [← deg_sup_of_disj hG12_disj x, hG12_sup]
          rcases hdeg1_024 x with h1 | h1 | h1 <;> rcases hdegW x with hg | hg <;> omega
        have hni1_sub : noniso G1 ⊆ insert v A := fun x hx => by
          by_contra hnot; have := hdeg1_out x hnot; have := (Finset.mem_filter.mp hx).2; omega
        have hni2_sub : noniso G2 ⊆ insert v B := fun x hx => by
          by_contra hnot
          have h0 : deg G2 x = 0 := by rw [deg_eq_zero_iff]; intro y h; exact hnot h.2.1
          have := (Finset.mem_filter.mp hx).2; omega
        have hni1_card : (noniso G1).card ≤ A.card + 1 := (Finset.card_le_card hni1_sub).trans (by rw [Finset.card_insert_of_notMem hv_notA])
        have hni2_card : (noniso G2).card ≤ B.card + 1 := (Finset.card_le_card hni2_sub).trans (by rw [Finset.card_insert_of_notMem hv_notB])
        have hAB_sum : A.card + B.card = n - 1 := by
          have hsub : A ⊆ Finset.univ.erase v := fun x hx => Finset.mem_erase.mpr ⟨fun h => hv_notA (h ▸ hx), Finset.mem_univ _⟩
          have := Finset.card_sdiff_add_card_eq_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hWcard] at this
          dsimp only [B]; omega
        have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, haA⟩
        have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hbB⟩
        have hne1 : (efin G1).Nonempty := efin_nonempty_iff_noniso.mpr ⟨a, by
          rw [mem_noniso]; have hd := hdeg1_A a haA
          have hpos : 0 < deg G1 a := by rw [hd]; rcases hdegW a with h | h <;> omega
          rcases Finset.card_pos.mp hpos with ⟨y, hy⟩; exact ⟨y, mem_nbhd.mp hy⟩⟩
        have hne2 : (efin G2).Nonempty := efin_nonempty_iff_noniso.mpr ⟨b, by
          rw [mem_noniso]
          have h10 : deg G1 b = 0 := hdeg1_out b (by simp [hbv, (Finset.mem_sdiff.mp hbB).2])
          have hsum : deg G1 b + deg G2 b = deg Gw b := by rw [← deg_sup_of_disj hG12_disj b, hG12_sup]
          have hpos : 0 < deg G2 b := by rcases hdegW b with h | h <;> omega
          rcases Finset.card_pos.mp hpos with ⟨y, hy⟩; exact ⟨y, mem_nbhd.mp hy⟩⟩
        have hdec1 := ih (noniso G1).card (by omega) W G1 rfl hne1 hdeg1_024
        have hdec2 := ih (noniso G2).card (by omega) W G2 rfl hne2 hdeg2_024
        have hunion := hasCycleDecomp_union hG12_disj hdec1 hdec2
        rw [hG12_sup] at hunion
        exact hasCycleDecomp_mono_k hunion (by omega)
    · -- Gw is disconnected! Pick component of u0 and its complement
      rcases hW_ne with ⟨u0, _⟩
      have hex_unreach : ∃ v0 : W, ¬ Gw.Reachable u0 v0 := by
        by_contra h; push Not at h
        exact hconn { preconnected := fun x y => (h x).symm.trans (h y), nonempty := ⟨u0⟩ }
      rcases hex_unreach with ⟨v0, hv0⟩
      let C1 : Finset W := Finset.univ.filter (fun u => Gw.Reachable u0 u)
      let C2 : Finset W := Finset.univ \ C1
      let G1 : SimpleGraph W :=
        { Adj := fun x y => Gw.Adj x y ∧ x ∈ C1 ∧ y ∈ C1
          symm := ⟨fun _ _ h => ⟨adj_symm h.1, h.2.2, h.2.1⟩⟩
          loopless := ⟨fun _ h => adj_irrefl _ h.1⟩ }
      let G2 : SimpleGraph W :=
        { Adj := fun x y => Gw.Adj x y ∧ x ∈ C2 ∧ y ∈ C2
          symm := ⟨fun _ _ h => ⟨adj_symm h.1, h.2.2, h.2.1⟩⟩
          loopless := ⟨fun _ h => adj_irrefl _ h.1⟩ }
      have hG12_disj : G1 ⊓ G2 = ⊥ := by
        ext x y; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
        rintro ⟨_, hx1, _⟩ ⟨_, hx2, _⟩; exact (Finset.mem_sdiff.mp hx2).2 hx1
      have hG12_sup : G1 ⊔ G2 = Gw := by
        ext x y; simp only [SimpleGraph.sup_adj, G1, G2]
        refine ⟨fun h => h.elim And.left And.left, fun hxy => ?_⟩
        by_cases hx : x ∈ C1
        · exact Or.inl ⟨hxy, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans (SimpleGraph.Adj.reachable hxy)⟩⟩
        · have hy : y ∉ C1 := fun hy1 => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy1).2.trans (SimpleGraph.Adj.reachable (adj_symm hxy))⟩)
          exact Or.inr ⟨hxy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩
      have hdeg1 : ∀ x : W, deg G1 x = if x ∈ C1 then deg Gw x else 0 := fun x => by
        by_cases hx : x ∈ C1
        · rw [if_pos hx]; unfold deg; congr 1; ext y; simp only [mem_nbhd, G1]
          exact ⟨And.left, fun hxy => ⟨hxy, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans (SimpleGraph.Adj.reachable hxy)⟩⟩⟩
        · rw [if_neg hx, deg_eq_zero_iff]; intro y h; exact hx h.2.1
      have hdeg2 : ∀ x : W, deg G2 x = if x ∈ C2 then deg Gw x else 0 := fun x => by
        by_cases hx : x ∈ C2
        · rw [if_pos hx]; unfold deg; congr 1; ext y; simp only [mem_nbhd, G2]
          exact ⟨And.left, fun hxy => ⟨hxy, hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hy1 => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy1).2.trans (SimpleGraph.Adj.reachable (adj_symm hxy))⟩)⟩⟩⟩
        · rw [if_neg hx, deg_eq_zero_iff]; intro y h; exact hx h.2.1
      have hni1_eq : noniso G1 = C1 := by
        ext x; simp only [noniso, Finset.mem_filter, Finset.mem_univ, true_and, hdeg1]
        by_cases hx : x ∈ C1
        · rw [if_pos hx]; simp [hx]; rcases hdegW x with h | h <;> omega
        · rw [if_neg hx]; simp [hx]
      have hni2_eq : noniso G2 = C2 := by
        ext x; simp only [noniso, Finset.mem_filter, Finset.mem_univ, true_and, hdeg2]
        by_cases hx : x ∈ C2
        · rw [if_pos hx]; simp [hx]; rcases hdegW x with h | h <;> omega
        · rw [if_neg hx]; simp [hx]
      have hC1_pos : 1 ≤ C1.card := Finset.card_pos.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
      have hC2_pos : 1 ≤ C2.card := Finset.card_pos.mpr ⟨v0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hv0 (Finset.mem_filter.mp h).2⟩⟩
      have hC_sum : C1.card + C2.card = n := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C1); rw [Finset.card_univ, hWcard] at this; dsimp only [C2]; omega
      have hdec1 := ih (noniso G1).card (by rw [hni1_eq]; omega) W G1 rfl
        (efin_nonempty_iff_noniso.mpr (by rw [hni1_eq]; exact Finset.card_pos.mp (by omega)))
        (fun x => by rw [hdeg1]; split_ifs; exact (hdegW x).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)); exact Or.inl rfl)
      have hdec2 := ih (noniso G2).card (by rw [hni2_eq]; omega) W G2 rfl
        (efin_nonempty_iff_noniso.mpr (by rw [hni2_eq]; exact Finset.card_pos.mp (by omega)))
        (fun x => by rw [hdeg2]; split_ifs; exact (hdegW x).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)); exact Or.inl rfl)
      have hunion := hasCycleDecomp_union hG12_disj hdec1 hdec2
      rw [hG12_sup] at hunion
      exact hasCycleDecomp_mono_k hunion (by rw [hni1_eq, hni2_eq]; omega)

private theorem solve_H1 : OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1.H1 := by
  intro V _ _ G _ hconn heven hmax1 hmax4
  have : Nonempty V := hconn.nonempty
  have hdeg024 : ∀ v : V, deg G v = 0 ∨ deg G v = 2 ∨ deg G v = 4 := by
    intro v
    have hle : deg G v ≤ 4 := by rw [deg_eq_degree G v]; exact (G.degree_le_maxDegree v).trans hmax4
    have hev : Even (deg G v) := by rw [deg_eq_degree G v]; exact heven v
    rcases hev with ⟨r, hr⟩; omega
  have hneE : (efin G).Nonempty := by
    rcases G.exists_maximal_degree_vertex with ⟨v0, hv0⟩
    have hpos : 0 < G.degree v0 := by rw [← hv0]; omega
    rcases (G.degree_pos_iff_exists_adj v0).mp hpos with ⟨u0, hu0⟩
    exact ⟨s(v0, u0), mem_efin.mpr hu0⟩
  rcases hajos_maxdeg4 (noniso G).card V G rfl hneE hdeg024 with ⟨D, hC, hP, hSup, hk⟩
  have hni_le : (noniso G).card ≤ Fintype.card V := by
    have := Finset.card_le_univ (noniso G); simpa using this
  have hC' : ∀ S ∈ D, IsCycleEdgeSet G S := by
    intro S hS
    rcases hC S hS with ⟨v, c, hc, hce⟩
    refine ⟨v, c, hc, ?_⟩
    ext e; rw [← hce]; simp only [List.mem_toFinset]
  refine ⟨D, hC', hP, ?_, by omega⟩
  ext e; simp [← efin_eq_edgeFinset G, hSup]

end Step4AndMain

end HajosMaxDeg4

theorem OMA.solution : OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1.H1 :=
  HajosMaxDeg4.solve_H1
