import OMAReductions.R_arxiv_2603_05100_R1

namespace OMA.P_arxiv_2603_05100_H2

open Classical

/-! ### Section 1: Basic graph helpers, chordality, and `cycleGraph` adjacency -/

private lemma adj_symm {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.Adj v u :=
  G.symm.symm u v h

private lemma adj_irrefl {V : Type*} {G : SimpleGraph V} (v : V) : ¬ G.Adj v v :=
  G.loopless.irrefl v

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private def IsChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)

private lemma isChordal_induce {V : Type*} {G : SimpleGraph V} (hch : IsChordal G) (s : Set V) :
    IsChordal (G.induce s) := by
  intro k hk
  refine ⟨fun e => (hch k hk).false ((SimpleGraph.Embedding.induce s).comp e)⟩

private lemma cycleGraph_adj_iff_nat {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔
      (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) ∨
      (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  have hsub : ∀ a b : Fin (m + 2),
      a - b = 1 ↔ (b.val + 1 = a.val) ∨ (a.val = 0 ∧ b.val + 1 = m + 2) := by
    intro a b
    have h1val : (1 : Fin (m + 2)).val = 1 := Nat.mod_eq_of_lt (show 1 < m + 2 by omega)
    rw [Fin.ext_iff, h1val, Fin.val_sub]
    have ha := a.isLt
    have hb := b.isLt
    by_cases hba : b.val ≤ a.val
    · have hmod : (m + 2 - b.val + a.val) % (m + 2) = a.val - b.val := by
        rw [show m + 2 - b.val + a.val = (a.val - b.val) + (m + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · have hmod : (m + 2 - b.val + a.val) % (m + 2) = m + 2 - b.val + a.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
  change (i - j = 1 ∨ j - i = 1) ↔ _
  rw [hsub i j, hsub j i]
  tauto

/-! ### Section 2: Shortest internal paths and induced cycles -/

private def IsInternalPath {V : Type*} (G : SimpleGraph V) (A : Finset V) (u w : V) (L : List V) : Prop :=
  ∃ _ : 0 < L.length,
    (∀ i (hi : i < L.length), L[i] ∈ A) ∧
    G.Adj u (L[0]'(by assumption)) ∧
    G.Adj (L[L.length - 1]'(by omega)) w ∧
    ∀ i (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) L[i + 1]

private lemma minimal_internal_path_props {V : Type*} {G : SimpleGraph V} {A : Finset V} {u w : V}
    {L : List V} (hL : IsInternalPath G A u w L)
    (hmin : ∀ L', IsInternalPath G A u w L' → L.length ≤ L'.length) :
    (∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i] ≠ L[j]) ∧
    (∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬ G.Adj L[i] L[j]) ∧
    (∀ i (hi : i < L.length), 0 < i → ¬ G.Adj u L[i]) ∧
    (∀ i (hi : i < L.length), i + 1 < L.length → ¬ G.Adj L[i] w) := by
  obtain ⟨hlen, hmem, hadj_u, hadj_w, hchain⟩ := hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Distinct vertices
    intro i j hi hj hne heq
    wlog hij : i < j generalizing i j
    · exact this j i hj hi hne.symm heq.symm (by omega)
    let L' := L.take i ++ L.drop j
    have hL'len : L'.length = i + (L.length - j) := by
      simp [L', Nat.min_eq_left (by omega : i ≤ L.length)]
    have hL'pos : 0 < L'.length := by omega
    have hL'get : ∀ t (ht : t < L'.length),
        L'[t] = if h : t < i then L[t]'(by omega) else L[j + (t - i)]'(by omega) := by
      intro t ht
      dsimp only [L']
      by_cases hti : t < i
      · rw [dif_pos hti, List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [dif_neg hti, List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp [Nat.min_eq_left (by omega : i ≤ L.length)]
    have hpath' : IsInternalPath G A u w L' := by
      refine ⟨hL'pos, ?_, ?_, ?_, ?_⟩
      · intro t ht; rw [hL'get t ht]; split_ifs <;> exact hmem _ _
      · rw [hL'get 0 hL'pos]
        split_ifs with h0
        · exact hadj_u
        · have hi0 : i = 0 := by omega
          have hget : L[j + (0 - i)]'(by omega) = L[0]'hlen := by
            have h1 : L[j + (0 - i)]'(by omega) = L[j]'hj := by congr 1; omega
            have h2 : L[i]'hi = L[0]'hlen := by congr 1
            rw [h1, ← heq, h2]
          rw [hget]; exact hadj_u
      · rw [hL'get (L'.length - 1) (by omega), dif_neg (by omega)]
        have hget : L[j + (L'.length - 1 - i)]'(by omega) = L[L.length - 1]'(by omega) := by
          congr 1; omega
        rw [hget]; exact hadj_w
      · intro t ht
        rw [hL'get t (by omega), hL'get (t + 1) ht]
        by_cases h1 : t + 1 < i
        · rw [dif_pos (by omega), dif_pos h1]
          exact hchain t (by omega)
        · by_cases h2 : t < i
          · rw [dif_pos h2, dif_neg h1]
            have hget : L[j + (t + 1 - i)]'(by omega) = L[t + 1]'(by omega) := by
              have h3 : L[j + (t + 1 - i)]'(by omega) = L[j]'hj := by congr 1; omega
              have h4 : L[i]'hi = L[t + 1]'(by omega) := by congr 1; omega
              rw [h3, ← heq, h4]
            rw [hget]; exact hchain t (by omega)
          · rw [dif_neg h2, dif_neg h1]
            have hget : L[j + (t + 1 - i)]'(by omega) = L[(j + (t - i)) + 1]'(by omega) := by
              congr 1; omega
            rw [hget]; exact hchain (j + (t - i)) (by omega)
    have := hmin L' hpath'
    omega
  · -- No internal chords
    intro i j hi hj hij hadj
    let L' := L.take (i + 1) ++ L.drop j
    have hL'len : L'.length = (i + 1) + (L.length - j) := by
      simp [L', Nat.min_eq_left (by omega : i + 1 ≤ L.length)]
    have hL'pos : 0 < L'.length := by omega
    have hL'get : ∀ t (ht : t < L'.length),
        L'[t] = if h : t < i + 1 then L[t]'(by omega) else L[j + (t - (i + 1))]'(by omega) := by
      intro t ht
      dsimp only [L']
      by_cases hti : t < i + 1
      · rw [dif_pos hti, List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [dif_neg hti, List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp [Nat.min_eq_left (by omega : i + 1 ≤ L.length)]
    have hpath' : IsInternalPath G A u w L' := by
      refine ⟨hL'pos, ?_, ?_, ?_, ?_⟩
      · intro t ht; rw [hL'get t ht]; split_ifs <;> exact hmem _ _
      · rw [hL'get 0 hL'pos, dif_pos (by omega)]; exact hadj_u
      · rw [hL'get (L'.length - 1) (by omega), dif_neg (by omega)]
        have hget : L[j + (L'.length - 1 - (i + 1))]'(by omega) = L[L.length - 1]'(by omega) := by
          congr 1; omega
        rw [hget]; exact hadj_w
      · intro t ht
        rw [hL'get t (by omega), hL'get (t + 1) ht]
        by_cases h1 : t + 1 < i + 1
        · rw [dif_pos (by omega), dif_pos h1]; exact hchain t (by omega)
        · by_cases h2 : t < i + 1
          · rw [dif_pos h2, dif_neg h1]
            have hgl : L[t]'(by omega) = L[i]'hi := by congr 1; omega
            have hgr : L[j + (t + 1 - (i + 1))]'(by omega) = L[j]'hj := by congr 1; omega
            rw [hgl, hgr]; exact hadj
          · rw [dif_neg h2, dif_neg h1]
            have hget : L[j + (t + 1 - (i + 1))]'(by omega) = L[(j + (t - (i + 1))) + 1]'(by omega) := by
              congr 1; omega
            rw [hget]; exact hchain (j + (t - (i + 1))) (by omega)
    have := hmin L' hpath'
    omega
  · -- Only L[0] adjacent to u
    intro i hi hi0 hadj
    let L' := L.drop i
    have hL'len : L'.length = L.length - i := List.length_drop
    have hL'pos : 0 < L'.length := by omega
    have hpath' : IsInternalPath G A u w L' := by
      refine ⟨hL'pos, ?_, ?_, ?_, ?_⟩
      · intro t ht; simp only [L', List.getElem_drop]; exact hmem _ _
      · simp only [L', List.getElem_drop, add_zero]; exact hadj
      · simp only [L', List.getElem_drop]
        have hget : L[i + (L'.length - 1)]'(by omega) = L[L.length - 1]'(by omega) := by
          congr 1; omega
        rw [hget]; exact hadj_w
      · intro t ht
        simp only [L', List.getElem_drop]
        exact hchain (i + t) (by omega)
    have := hmin L' hpath'
    omega
  · -- Only L[last] adjacent to w
    intro i hi hil hadj
    let L' := L.take (i + 1)
    have hL'len : L'.length = i + 1 := by simp [L', Nat.min_eq_left (by omega : i + 1 ≤ L.length)]
    have hL'pos : 0 < L'.length := by omega
    have hpath' : IsInternalPath G A u w L' := by
      refine ⟨hL'pos, ?_, ?_, ?_, ?_⟩
      · intro t ht; simp only [L', List.getElem_take]; exact hmem _ _
      · simp only [L', List.getElem_take]; exact hadj_u
      · simp only [L', List.getElem_take]
        have hget : L[L'.length - 1]'(by omega) = L[i]'hi := by congr 1; omega
        rw [hget]; exact hadj
      · intro t ht
        simp only [L', List.getElem_take]; exact hchain t (by omega)
    have := hmin L' hpath'
    omega

private lemma exists_min_internal_path {V : Type*} {G : SimpleGraph V} {A : Finset V} {u w : V}
    (hex : ∃ L, IsInternalPath G A u w L) :
    ∃ L, IsInternalPath G A u w L ∧ ∀ L', IsInternalPath G A u w L' → L.length ≤ L'.length := by
  have hne : ∃ n, ∃ L, L.length = n ∧ IsInternalPath G A u w L := by
    obtain ⟨L, hL⟩ := hex
    exact ⟨L.length, L, rfl, hL⟩
  obtain ⟨L, hlen, hL⟩ := Nat.find_spec hne
  refine ⟨L, hL, fun L' hL' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hne ⟨L', rfl, hL'⟩

private lemma induced_cycle_from_two_paths {V : Type*} {G : SimpleGraph V} (hch : IsChordal G)
    {A B : Finset V} {u w : V}
    (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (huA : u ∉ A) (hwA : w ∉ A) (huB : u ∉ B) (hwB : w ∉ B)
    (hdisj : Disjoint A B) (hnoedge : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hexA : ∃ L, IsInternalPath G A u w L) (hexB : ∃ L, IsInternalPath G B u w L) : False := by
  obtain ⟨L₁, hL₁, hmin₁⟩ := exists_min_internal_path hexA
  obtain ⟨L₂, hL₂, hmin₂⟩ := exists_min_internal_path hexB
  obtain ⟨hnd₁, hnc₁, hnu₁, hnw₁⟩ := minimal_internal_path_props hL₁ hmin₁
  obtain ⟨hnd₂, hnc₂, hnu₂, hnw₂⟩ := minimal_internal_path_props hL₂ hmin₂
  obtain ⟨hp_pos, hmem₁, hu₁, hw₁, hch₁⟩ := hL₁
  obtain ⟨hq_pos, hmem₂, hu₂, hw₂, hch₂⟩ := hL₂
  set p := L₁.length
  set q := L₂.length
  set k := p + q + 2
  have hk4 : 4 ≤ k := by omega
  let f : Fin k → V := fun i =>
    if h0 : i.val = 0 then u
    else if h1 : i.val ≤ p then L₁[i.val - 1]'(by omega)
    else if h2 : i.val = p + 1 then w
    else L₂[k - 1 - i.val]'(by omega)
  have hf0 : ∀ (i : Fin k), i.val = 0 → f i = u := fun i h0 => by
    simp only [f, dif_pos h0]
  have hf1 : ∀ (i : Fin k) (h0 : i.val ≠ 0) (h1 : i.val ≤ p), f i = L₁[i.val - 1]'(by omega) := fun i h0 h1 => by
    simp only [f, dif_neg h0, dif_pos h1]
  have hf2 : ∀ (i : Fin k), i.val = p + 1 → f i = w := fun i h2 => by
    simp only [f, dif_neg (show i.val ≠ 0 by omega), dif_neg (show ¬ i.val ≤ p by omega), dif_pos h2]
  have hf3 : ∀ (i : Fin k) (h3 : p + 1 < i.val), f i = L₂[k - 1 - i.val]'(by omega) := fun i h3 => by
    simp only [f, dif_neg (show i.val ≠ 0 by omega), dif_neg (show ¬ i.val ≤ p by omega),
      dif_neg (show i.val ≠ p + 1 by omega)]
  have hf_inj : Function.Injective f := by
    intro i j heq
    apply Fin.ext
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · omega
      · exfalso
        rw [hf0 i hi0] at heq
        by_cases hj1 : j.val ≤ p
        · rw [hf1 j hj0 hj1] at heq; exact huA (heq ▸ hmem₁ _ _)
        · by_cases hj2 : j.val = p + 1
          · rw [hf2 j hj2] at heq; exact huw heq
          · rw [hf3 j (by omega)] at heq; exact huB (heq ▸ hmem₂ _ _)
    · by_cases hi1 : i.val ≤ p
      · rw [hf1 i hi0 hi1] at heq
        by_cases hj0 : j.val = 0
        · rw [hf0 j hj0] at heq; exact absurd (heq ▸ hmem₁ _ _) huA
        · by_cases hj1 : j.val ≤ p
          · rw [hf1 j hj0 hj1] at heq
            by_contra hne
            exact hnd₁ (i.val - 1) (j.val - 1) (by omega) (by omega) (by omega) heq
          · exfalso
            by_cases hj2 : j.val = p + 1
            · rw [hf2 j hj2] at heq; exact hwA (heq ▸ hmem₁ _ _)
            · rw [hf3 j (by omega)] at heq
              exact Finset.disjoint_left.mp hdisj (hmem₁ _ _) (heq ▸ hmem₂ _ _)
      · by_cases hi2 : i.val = p + 1
        · rw [hf2 i hi2] at heq
          by_cases hj0 : j.val = 0
          · rw [hf0 j hj0] at heq; exact absurd heq.symm huw
          · by_cases hj1 : j.val ≤ p
            · rw [hf1 j hj0 hj1] at heq; exact absurd (heq ▸ hmem₁ _ _) hwA
            · by_cases hj2 : j.val = p + 1
              · omega
              · rw [hf3 j (by omega)] at heq; exact absurd (heq ▸ hmem₂ _ _) hwB
        · rw [hf3 i (by omega)] at heq
          by_cases hj0 : j.val = 0
          · rw [hf0 j hj0] at heq; exact absurd (heq ▸ hmem₂ _ _) huB
          · by_cases hj1 : j.val ≤ p
            · rw [hf1 j hj0 hj1] at heq
              exact False.elim (Finset.disjoint_left.mp hdisj (hmem₁ _ _) (heq ▸ hmem₂ _ _))
            · by_cases hj2 : j.val = p + 1
              · rw [hf2 j hj2] at heq; exact absurd (heq ▸ hmem₂ _ _) hwB
              · rw [hf3 j (by omega)] at heq
                by_contra hne
                exact hnd₂ (k - 1 - i.val) (k - 1 - j.val) (by omega) (by omega) (by omega) heq
  have hadj_consec : ∀ i j : Fin k, i.val + 1 = j.val → G.Adj (f i) (f j) := by
    intro i j hij
    by_cases hi0 : i.val = 0
    · rw [hf0 i hi0, hf1 j (by omega) (by omega)]
      have hget : L₁[j.val - 1]'(by omega) = L₁[0]'hp_pos := by congr 1; omega
      rw [hget]; exact hu₁
    · by_cases hi1 : i.val < p
      · rw [hf1 i hi0 (by omega), hf1 j (by omega) (by omega)]
        have hget : L₁[j.val - 1]'(by omega) = L₁[(i.val - 1) + 1]'(by omega) := by congr 1; omega
        rw [hget]; exact hch₁ (i.val - 1) (by omega)
      · by_cases hip : i.val = p
        · rw [hf1 i hi0 (by omega), hf2 j (by omega)]
          have hget : L₁[i.val - 1]'(by omega) = L₁[p - 1]'(by omega) := by congr 1; omega
          rw [hget]; exact hw₁
        · by_cases hi2 : i.val = p + 1
          · rw [hf2 i hi2, hf3 j (by omega)]
            have hget : L₂[k - 1 - j.val]'(by omega) = L₂[q - 1]'(by omega) := by congr 1; omega
            rw [hget]; exact adj_symm hw₂
          · rw [hf3 i (by omega), hf3 j (by omega)]
            have hget : L₂[k - 1 - i.val]'(by omega) = L₂[(k - 1 - j.val) + 1]'(by omega) := by
              congr 1; omega
            rw [hget]; exact adj_symm (hch₂ (k - 1 - j.val) (by omega))
  have hadj_wrap : ∀ i j : Fin k, i.val = 0 → j.val + 1 = k → G.Adj (f i) (f j) := by
    intro i j hi hj
    rw [hf0 i hi, hf3 j (by omega)]
    have hget : L₂[k - 1 - j.val]'(by omega) = L₂[0]'hq_pos := by congr 1; omega
    rw [hget]; exact hu₂
  have hmap_rel : ∀ {i j : Fin k}, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph k).Adj i j := by
    intro i j
    rw [cycleGraph_adj_iff_nat hk4 i j]
    constructor
    · intro hadj
      by_contra hnot
      push Not at hnot
      obtain ⟨h1, h2, h3, h4⟩ := hnot
      have hne_ij : i.val ≠ j.val := by
        intro heq; exact adj_irrefl (f j) (by rwa [Fin.ext heq] at hadj)
      by_cases hi0 : i.val = 0
      · rw [hf0 i hi0] at hadj
        by_cases hj1 : j.val ≤ p
        · rw [hf1 j (by omega) hj1] at hadj
          exact hnu₁ (j.val - 1) (by omega) (by omega) hadj
        · by_cases hj2 : j.val = p + 1
          · rw [hf2 j hj2] at hadj; exact hnadj hadj
          · rw [hf3 j (by omega)] at hadj
            exact hnu₂ (k - 1 - j.val) (by omega) (by omega) hadj
      · by_cases hi1 : i.val ≤ p
        · rw [hf1 i hi0 hi1] at hadj
          by_cases hj0 : j.val = 0
          · rw [hf0 j hj0] at hadj
            exact hnu₁ (i.val - 1) (by omega) (by omega) (adj_symm hadj)
          · by_cases hj1 : j.val ≤ p
            · rw [hf1 j hj0 hj1] at hadj
              rcases lt_or_gt_of_ne hne_ij with hlt | hgt
              · exact hnc₁ (i.val - 1) (j.val - 1) (by omega) (by omega) (by omega) hadj
              · exact hnc₁ (j.val - 1) (i.val - 1) (by omega) (by omega) (by omega) (adj_symm hadj)
            · by_cases hj2 : j.val = p + 1
              · rw [hf2 j hj2] at hadj
                exact hnw₁ (i.val - 1) (by omega) (by omega) hadj
              · rw [hf3 j (by omega)] at hadj
                exact hnoedge _ (hmem₁ _ _) _ (hmem₂ _ _) hadj
        · by_cases hi2 : i.val = p + 1
          · rw [hf2 i hi2] at hadj
            by_cases hj0 : j.val = 0
            · rw [hf0 j hj0] at hadj; exact hnadj (adj_symm hadj)
            · by_cases hj1 : j.val ≤ p
              · rw [hf1 j hj0 hj1] at hadj
                exact hnw₁ (j.val - 1) (by omega) (by omega) (adj_symm hadj)
              · rw [hf3 j (by omega)] at hadj
                exact hnw₂ (k - 1 - j.val) (by omega) (by omega) (adj_symm hadj)
          · rw [hf3 i (by omega)] at hadj
            by_cases hj0 : j.val = 0
            · rw [hf0 j hj0] at hadj
              exact hnu₂ (k - 1 - i.val) (by omega) (by omega) (adj_symm hadj)
            · by_cases hj1 : j.val ≤ p
              · rw [hf1 j hj0 hj1] at hadj
                exact hnoedge _ (hmem₁ _ _) _ (hmem₂ _ _) (adj_symm hadj)
              · by_cases hj2 : j.val = p + 1
                · rw [hf2 j hj2] at hadj
                  exact hnw₂ (k - 1 - i.val) (by omega) (by omega) hadj
                · rw [hf3 j (by omega)] at hadj
                  rcases lt_or_gt_of_ne hne_ij with hlt | hgt
                  · exact hnc₂ (k - 1 - j.val) (k - 1 - i.val) (by omega) (by omega) (by omega) (adj_symm hadj)
                  · exact hnc₂ (k - 1 - i.val) (k - 1 - j.val) (by omega) (by omega) (by omega) hadj
    · rintro (h | h | ⟨h0, hk'⟩ | ⟨h0, hk'⟩)
      · exact hadj_consec i j h
      · exact adj_symm (hadj_consec j i h)
      · exact hadj_wrap i j h0 hk'
      · exact adj_symm (hadj_wrap j i h0 hk')
  exact (hch k hk4).false ⟨⟨f, hf_inj⟩, hmap_rel⟩

/-! ### Section 3: Walk-list helpers, minimal separators, and Dirac's Lemma (1961) -/

private lemma walk_to_list {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {x y : {v : V // v ∉ S}} (p : (G.induce (S : Set V)ᶜ).Walk x y) :
    ∃ L : List V, ∃ hne : 0 < L.length,
      L[0]'hne = x.val ∧ L[L.length - 1]'(by omega) = y.val ∧
      (∀ i (hi : i < L.length), ∃ h : L[i] ∉ S, (G.induce (S : Set V)ᶜ).Reachable x ⟨L[i], h⟩) ∧
      ∀ i (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) L[i + 1] := by
  induction p with
  | @nil u =>
    refine ⟨[u.val], by simp, rfl, rfl, ?_, by simp⟩
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨u.property, SimpleGraph.Reachable.refl _⟩
  | @cons a b c hadj q ih =>
    obtain ⟨L', hne', h0', hlast', hreach', hch'⟩ := ih
    refine ⟨a.val :: L', by simp, rfl, ?_, ?_, ?_⟩
    · cases L' with
      | nil => simp at hne'
      | cons hd tl =>
        simpa [List.length_cons] using hlast'
    · intro i hi
      cases i with
      | zero => exact ⟨a.property, SimpleGraph.Reachable.refl _⟩
      | succ i =>
        simp only [List.getElem_cons_succ]
        obtain ⟨hnot, hr⟩ := hreach' i (by simp at hi; omega)
        exact ⟨hnot, (SimpleGraph.Adj.reachable hadj).trans hr⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [h0']; exact hadj
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact hch' i (by simp at hi; omega)

private lemma list_to_reachable {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (L : List V) (hne : 0 < L.length)
    (hnotS : ∀ i (hi : i < L.length), L[i] ∉ S)
    (hch : ∀ i (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) L[i + 1]) :
    ∀ i (hi : i < L.length),
      (G.induce (S : Set V)ᶜ).Reachable ⟨L[0]'hne, hnotS 0 hne⟩ ⟨L[i], hnotS i hi⟩ := by
  intro i
  induction i with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hadj : (G.induce (S : Set V)ᶜ).Adj ⟨L[i]'(by omega), hnotS i (by omega)⟩ ⟨L[i + 1], hnotS (i + 1) hi⟩ :=
      hch i hi
    exact hprev.trans (SimpleGraph.Adj.reachable hadj)

private def Separates {V : Type*} (G : SimpleGraph V) (a b : V) (S : Finset V) : Prop :=
  a ∉ S ∧ b ∉ S ∧ ∀ (ha : a ∉ S) (hb : b ∉ S), ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩

private lemma separates_comm {V : Type*} {G : SimpleGraph V} {a b : V} {S : Finset V} :
    Separates G a b S ↔ Separates G b a S := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, fun hb ha hr => h3 ha hb hr.symm⟩

private lemma exists_separator {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    ∃ S : Finset V, Separates G a b S := by
  let S₀ : Finset V := (Finset.univ.erase a).erase b
  have ha : a ∉ S₀ := by simp [S₀, hab]
  have hb : b ∉ S₀ := by simp [S₀]
  refine ⟨S₀, ha, hb, fun ha' hb' hr => ?_⟩
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact hab rfl
  | @cons _ z _ hadj _ =>
    have hz : z.val = a ∨ z.val = b := by
      have hnot := z.property
      simp only [Set.mem_compl_iff, Finset.mem_coe, S₀, Finset.mem_erase, Finset.mem_univ,
        and_true, not_and, not_not] at hnot
      by_cases hzb : z.val = b
      · right; exact hzb
      · left; exact hnot hzb
    have hadj' : G.Adj a z.val := hadj
    rcases hz with hza | hzb
    · rw [hza] at hadj'; exact adj_irrefl a hadj'
    · rw [hzb] at hadj'; exact hnadj hadj'

private lemma minimal_separator_has_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {S : Finset V}
    (hsep : Separates G a b S) (hmin : ∀ S', Separates G a b S' → S.card ≤ S'.card)
    {u : V} (huS : u ∈ S) :
    ∃ x : V, ∃ hxS : x ∉ S,
      (G.induce (S : Set V)ᶜ).Reachable ⟨a, hsep.1⟩ ⟨x, hxS⟩ ∧ G.Adj u x := by
  let S' := S.erase u
  have hlt : S'.card < S.card := Finset.card_erase_lt_of_mem huS
  have hnsep : ¬ Separates G a b S' := fun h => not_le.mpr hlt (hmin S' h)
  have ha' : a ∉ S' := fun h => hsep.1 (Finset.mem_of_mem_erase h)
  have hb' : b ∉ S' := fun h => hsep.2.1 (Finset.mem_of_mem_erase h)
  have hreach : (G.induce (S' : Set V)ᶜ).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
    by_contra hnr
    exact hnsep ⟨ha', hb', fun _ _ hr => hnr hr⟩
  obtain ⟨p⟩ := hreach
  obtain ⟨L, hne, h0, hlast, hmem', hch⟩ := walk_to_list p
  dsimp only at h0 hlast
  have hnotS' : ∀ i (hi : i < L.length), L[i] ∉ S' := fun i hi => (hmem' i hi).1
  have hhit : ∃ i, ∃ hi : i < L.length, L[i] = u := by
    by_contra hno
    push Not at hno
    have hnotS : ∀ i (hi : i < L.length), L[i] ∉ S := fun i hi hS =>
      hnotS' i hi (Finset.mem_erase.mpr ⟨hno i hi, hS⟩)
    have hr := list_to_reachable L hne hnotS hch (L.length - 1) (by omega)
    have h1 : (⟨L[0]'hne, hnotS 0 hne⟩ : {v : V // v ∉ S}) = ⟨a, hsep.1⟩ := Subtype.ext h0
    have h2 : (⟨L[L.length - 1]'(by omega), hnotS (L.length - 1) (by omega)⟩ : {v : V // v ∉ S}) = ⟨b, hsep.2.1⟩ :=
      Subtype.ext hlast
    rw [h1, h2] at hr
    exact hsep.2.2 hsep.1 hsep.2.1 hr
  let hits : Finset ℕ := (Finset.range L.length).filter fun i => ∃ hi : i < L.length, L[i] = u
  have hhits_ne : hits.Nonempty := by
    obtain ⟨i, hi, heq⟩ := hhit
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, heq⟩⟩
  set i0 := hits.min' hhits_ne
  have hi0_mem := Finset.mem_filter.mp (Finset.min'_mem hits hhits_ne)
  obtain ⟨hi0_lt, hi0_eq⟩ := hi0_mem.2
  have hi0_pos : 0 < i0 := by
    by_contra h0'
    have hi00 : i0 = 0 := by omega
    have hget0 : L[i0]'hi0_lt = L[0]'hne := by congr 1
    have hau : a = u := by rw [← h0, ← hget0, hi0_eq]
    exact hsep.1 (hau ▸ huS)
  let Lpre := L.take i0
  have hpre_len : Lpre.length = i0 := by
    dsimp only [Lpre]; rw [List.length_take, Nat.min_eq_left hi0_lt.le]
  have hpre_pos : 0 < Lpre.length := by omega
  have hpre_notS : ∀ t (ht : t < Lpre.length), Lpre[t] ∉ S := by
    intro t ht hS
    have ht_lt : t < i0 := by omega
    simp only [Lpre, List.getElem_take] at hS
    have hne_u : L[t]'(by omega) ≠ u := by
      intro heq
      have hmem_hit : t ∈ hits :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, heq⟩
      have hle := Finset.min'_le hits t hmem_hit
      omega
    exact hnotS' t (by omega) (Finset.mem_erase.mpr ⟨hne_u, hS⟩)
  have hpre_ch : ∀ t (ht : t + 1 < Lpre.length), G.Adj (Lpre[t]'(by omega)) Lpre[t + 1] := by
    intro t ht
    simp only [Lpre, List.getElem_take]
    exact hch t (by omega)
  have hr_pre := list_to_reachable Lpre hpre_pos hpre_notS hpre_ch (i0 - 1) (by omega)
  have hstart : (⟨Lpre[0]'hpre_pos, hpre_notS 0 hpre_pos⟩ : {v : V // v ∉ S}) = ⟨a, hsep.1⟩ := by
    apply Subtype.ext; simp [Lpre, h0]
  rw [hstart] at hr_pre
  have hx_notS : L[i0 - 1]'(by omega) ∉ S := by
    have h1 := hpre_notS (i0 - 1) (by omega)
    simp only [Lpre, List.getElem_take] at h1
    exact h1
  have hreach_x : (G.induce (S : Set V)ᶜ).Reachable ⟨a, hsep.1⟩ ⟨L[i0 - 1]'(by omega), hx_notS⟩ := by
    convert hr_pre using 1
    apply Subtype.ext; simp [Lpre, List.getElem_take]
  have hadj_x : G.Adj u (L[i0 - 1]'(by omega)) := by
    have h1 : G.Adj (L[i0 - 1]'(by omega)) (L[(i0 - 1) + 1]'(by omega)) := hch (i0 - 1) (by omega)
    have hget : L[(i0 - 1) + 1]'(by omega) = L[i0]'hi0_lt := by congr 1; omega
    rw [hget, hi0_eq] at h1
    exact adj_symm h1
  exact ⟨L[i0 - 1]'(by omega), hx_notS, hreach_x, hadj_x⟩

private lemma minimal_separator_isClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hch : IsChordal G) {a b : V} {S : Finset V}
    (hsep : Separates G a b S) (hmin : ∀ S', Separates G a b S' → S.card ≤ S'.card) :
    G.IsClique (S : Set V) := by
  intro u huS w hwS huw
  by_contra hnadj
  let Ca : Finset V := Finset.univ.filter fun x =>
    ∃ hx : x ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨a, hsep.1⟩ ⟨x, hx⟩
  let Cb : Finset V := Finset.univ.filter fun x =>
    ∃ hx : x ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨b, hsep.2.1⟩ ⟨x, hx⟩
  have hdisj : Disjoint Ca Cb := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨_, hr1⟩ := (Finset.mem_filter.mp hxa).2
    obtain ⟨_, hr2⟩ := (Finset.mem_filter.mp hxb).2
    exact hsep.2.2 hsep.1 hsep.2.1 (hr1.trans hr2.symm)
  have hnoedge : ∀ x ∈ Ca, ∀ y ∈ Cb, ¬ G.Adj x y := by
    intro x hxa y hyb hadj
    obtain ⟨hxS, hr1⟩ := (Finset.mem_filter.mp hxa).2
    obtain ⟨hyS, hr2⟩ := (Finset.mem_filter.mp hyb).2
    have hadj' : (G.induce (S : Set V)ᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
    exact hsep.2.2 hsep.1 hsep.2.1 ((hr1.trans (SimpleGraph.Adj.reachable hadj')).trans hr2.symm)
  have huCa : u ∉ Ca := fun h => ((Finset.mem_filter.mp h).2.1) huS
  have hwCa : w ∉ Ca := fun h => ((Finset.mem_filter.mp h).2.1) hwS
  have huCb : u ∉ Cb := fun h => ((Finset.mem_filter.mp h).2.1) huS
  have hwCb : w ∉ Cb := fun h => ((Finset.mem_filter.mp h).2.1) hwS
  have hmkPath : ∀ (c : V) (hcS : c ∉ S)
      (C : Finset V) (hC : ∀ x, x ∈ C ↔ ∃ hx : x ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨c, hcS⟩ ⟨x, hx⟩),
      (∃ x, ∃ hxS : x ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨c, hcS⟩ ⟨x, hxS⟩ ∧ G.Adj u x) →
      (∃ y, ∃ hyS : y ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨c, hcS⟩ ⟨y, hyS⟩ ∧ G.Adj w y) →
      ∃ L, IsInternalPath G C u w L := by
    intro c hcS C hC ⟨x, hxS, hrx, hux⟩ ⟨y, hyS, hry, hwy⟩
    obtain ⟨p⟩ := hrx.symm.trans hry
    obtain ⟨L, hne, h0, hlast, hmemL, hchL⟩ := walk_to_list p
    refine ⟨L, hne, ?_, ?_, ?_, hchL⟩
    · intro i hi
      obtain ⟨hnot, hr⟩ := hmemL i hi
      exact (hC _).mpr ⟨hnot, hrx.trans hr⟩
    · rw [h0]; exact hux
    · rw [hlast]; exact adj_symm hwy
  have hsep_ba : Separates G b a S := separates_comm.mp hsep
  have hmin_ba : ∀ S', Separates G b a S' → S.card ≤ S'.card :=
    fun S' h => hmin S' (separates_comm.mpr h)
  have hexA := hmkPath a hsep.1 Ca (fun x => by simp [Ca])
    (minimal_separator_has_neighbor hsep hmin huS)
    (minimal_separator_has_neighbor hsep hmin hwS)
  have hexB := hmkPath b hsep_ba.1 Cb (fun x => by simp [Cb])
    (minimal_separator_has_neighbor hsep_ba hmin_ba huS)
    (minimal_separator_has_neighbor hsep_ba hmin_ba hwS)
  exact induced_cycle_from_two_paths hch huw hnadj huCa hwCa huCb hwCb hdisj hnoedge hexA hexB

private def IsSimplicial {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u w : V, G.Adj v u → G.Adj v w → u ≠ w → G.Adj u w

private lemma exists_two_nonadj_simplicial_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G ≠ ⊤ → IsChordal G →
      ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicial G x ∧ IsSimplicial G y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hcard hnt hch
    have hnonadj : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hall
      push Not at hall
      apply hnt
      ext a b
      simp only [SimpleGraph.top_adj]
      exact ⟨G.ne_of_adj, hall a b⟩
    obtain ⟨a, b, hab, hnadj_ab⟩ := hnonadj
    let seps : Finset (Finset V) := Finset.univ.filter (Separates G a b)
    have hseps_ne : seps.Nonempty := by
      obtain ⟨S₀, hS₀⟩ := exists_separator hab hnadj_ab
      exact ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image seps Finset.card hseps_ne
    have hsep : Separates G a b S := (Finset.mem_filter.mp hS_mem).2
    have hmin : ∀ S', Separates G a b S' → S.card ≤ S'.card := fun S' hS' =>
      hS_min S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
    have hS_clique : G.IsClique (S : Set V) := minimal_separator_isClique hch hsep hmin
    let Ca : Finset V := Finset.univ.filter fun x =>
      ∃ hx : x ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨a, hsep.1⟩ ⟨x, hx⟩
    let Cb : Finset V := Finset.univ.filter fun x =>
      ∃ hx : x ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨b, hsep.2.1⟩ ⟨x, hx⟩
    have haCa : a ∈ Ca := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep.1, SimpleGraph.Reachable.refl _⟩
    have hbCb : b ∈ Cb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep.2.1, SimpleGraph.Reachable.refl _⟩
    have hdisj : Disjoint Ca Cb := by
      rw [Finset.disjoint_left]
      intro x hxa hxb
      obtain ⟨_, hr1⟩ := (Finset.mem_filter.mp hxa).2
      obtain ⟨_, hr2⟩ := (Finset.mem_filter.mp hxb).2
      exact hsep.2.2 hsep.1 hsep.2.1 (hr1.trans hr2.symm)
    have hnoedge : ∀ x ∈ Ca, ∀ y ∈ Cb, ¬ G.Adj x y := by
      intro x hxa y hyb hadj
      obtain ⟨hxS, hr1⟩ := (Finset.mem_filter.mp hxa).2
      obtain ⟨hyS, hr2⟩ := (Finset.mem_filter.mp hyb).2
      have hadj' : (G.induce (S : Set V)ᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
      exact hsep.2.2 hsep.1 hsep.2.1 ((hr1.trans (SimpleGraph.Adj.reachable hadj')).trans hr2.symm)
    have hfind_in_comp : ∀ (c d : V) (hcS : c ∉ S) (hdS : d ∉ S)
        (C : Finset V) (hC : ∀ x, x ∈ C ↔ ∃ hx : x ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨c, hcS⟩ ⟨x, hx⟩)
        (hcC : c ∈ C) (hdC : d ∉ C),
        ∃ x ∈ C, IsSimplicial G x := by
      intro c d hcS hdS C hC hcC hdC
      let U : Finset V := C ∪ S
      have hsub_closed : ∀ x ∈ C, ∀ y : V, G.Adj x y → y ∈ U := by
        intro x hxC y hadj
        by_cases hyS : y ∈ S
        · exact Finset.mem_union_right C hyS
        · obtain ⟨hxS, hrx⟩ := (hC x).mp hxC
          have hadj' : (G.induce (S : Set V)ᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
          exact Finset.mem_union_left S ((hC y).mpr ⟨hyS, hrx.trans (SimpleGraph.Adj.reachable hadj')⟩)
      have hdU : d ∉ U := by
        simp only [U, Finset.mem_union, not_or]; exact ⟨hdC, hdS⟩
      have hU_lt : Fintype.card {v : V // v ∈ (U : Set V)} < n := by
        have hUcard : Fintype.card {v : V // v ∈ (U : Set V)} = U.card := by
          simp [Fintype.card_coe]
        rw [hUcard, ← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ U, fun heq => hdU (heq ▸ Finset.mem_univ d)⟩)
      let H := G.induce (U : Set V)
      have hHch : IsChordal H := isChordal_induce hch (U : Set V)
      by_cases hHtop : H = ⊤
      · refine ⟨c, hcC, fun u w hcu hcw huw => ?_⟩
        have huU : u ∈ U := hsub_closed c hcC u hcu
        have hwU : w ∈ U := hsub_closed c hcC w hcw
        have hadjH : H.Adj ⟨u, huU⟩ ⟨w, hwU⟩ := by
          rw [hHtop, SimpleGraph.top_adj]
          intro h; exact huw (congrArg Subtype.val h)
        exact hadjH
      · obtain ⟨p, q, hpq, hnpq, hsp, hsq⟩ := ih _ hU_lt H rfl hHtop hHch
        have hlift : ∀ z : {v : V // v ∈ (U : Set V)}, z.val ∈ C → IsSimplicial H z → IsSimplicial G z.val := by
          intro z hzC hsz u w hzu hzw huw
          have huU : u ∈ U := hsub_closed z.val hzC u hzu
          have hwU : w ∈ U := hsub_closed z.val hzC w hzw
          exact hsz ⟨u, huU⟩ ⟨w, hwU⟩ hzu hzw (fun h => huw (congrArg Subtype.val h))
        by_cases hpC : p.val ∈ C
        · exact ⟨p.val, hpC, hlift p hpC hsp⟩
        · have hpS : p.val ∈ S := by
            have := p.property; simp only [Finset.mem_coe, U, Finset.mem_union] at this
            exact this.resolve_left hpC
          have hqC : q.val ∈ C := by
            by_contra hqC'
            have hqS : q.val ∈ S := by
              have := q.property; simp only [Finset.mem_coe, U, Finset.mem_union] at this
              exact this.resolve_left hqC'
            exact hnpq (hS_clique hpS hqS (fun h => hpq (Subtype.ext h)))
          exact ⟨q.val, hqC, hlift q hqC hsq⟩
    obtain ⟨xa, hxaCa, hsimpa⟩ := hfind_in_comp a b hsep.1 hsep.2.1 Ca
      (fun x => by simp [Ca]) haCa (Finset.disjoint_right.mp hdisj hbCb)
    obtain ⟨xb, hxbCb, hsimpb⟩ := hfind_in_comp b a hsep.2.1 hsep.1 Cb
      (fun x => by simp [Cb]) hbCb (Finset.disjoint_left.mp hdisj haCa)
    refine ⟨xa, xb, ?_, hnoedge xa hxaCa xb hxbCb, hsimpa, hsimpb⟩
    intro heq
    exact Finset.disjoint_left.mp hdisj hxaCa (heq ▸ hxbCb)

private lemma exists_simplicial {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnt : G ≠ ⊤) (hch : IsChordal G) : ∃ v : V, IsSimplicial G v := by
  obtain ⟨x, _, _, _, hx, _⟩ := exists_two_nonadj_simplicial_aux (Fintype.card V) G rfl hnt hch
  exact ⟨x, hx⟩

/-! ### Section 4: Maximal clique running-intersection ordering -/

private lemma clique_subset_bag {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ (M : ℕ) (_ : 0 < M) (bag : Fin M → Finset V) (K : Finset V),
      G.IsClique (K : Set V) →
      (∀ x ∈ K, ∃ i, x ∈ bag i) →
      (∀ x ∈ K, ∀ y ∈ K, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) →
      (∀ i : Fin M, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j) →
      ∃ i : Fin M, K ⊆ bag i := by
  intro M
  induction M with
  | zero => intro hM; omega
  | succ M ih =>
    intro _ bag K hK hcov hedge hrip
    cases M with
    | zero =>
      refine ⟨0, fun x hx => ?_⟩
      obtain ⟨i, hi⟩ := hcov x hx
      have hi0 : i = 0 := Fin.ext (by omega)
      rwa [hi0] at hi
    | succ M =>
      let last : Fin (M + 2) := Fin.last (M + 1)
      by_cases honly : ∃ x ∈ K, ∀ k : Fin (M + 1), x ∉ bag k.castSucc
      · obtain ⟨x, hxK, hxnot⟩ := honly
        have hx_last : x ∈ bag last := by
          obtain ⟨i, hi⟩ := hcov x hxK
          by_cases hil : i = last
          · rwa [← hil]
          · exfalso
            have hilt : i.val < M + 1 := by
              have := i.isLt
              have hne : i.val ≠ M + 1 := fun h => hil (Fin.ext h)
              omega
            exact hxnot ⟨i.val, hilt⟩ (by convert hi; exact Fin.ext rfl)
        refine ⟨last, fun y hyK => ?_⟩
        by_cases hyx : y = x
        · rwa [hyx]
        · obtain ⟨i, hxi, hyi⟩ := hedge x hxK y hyK (hK hxK hyK (Ne.symm hyx))
          by_cases hil : i = last
          · rwa [← hil]
          · exfalso
            have hilt : i.val < M + 1 := by
              have := i.isLt
              have hne : i.val ≠ M + 1 := fun h => hil (Fin.ext h)
              omega
            exact hxnot ⟨i.val, hilt⟩ (by convert hxi; exact Fin.ext rfl)
      · push Not at honly
        let bag' : Fin (M + 1) → Finset V := fun k => bag k.castSucc
        have hcov' : ∀ x ∈ K, ∃ k : Fin (M + 1), x ∈ bag' k := honly
        have hedge' : ∀ x ∈ K, ∀ y ∈ K, G.Adj x y → ∃ k : Fin (M + 1), x ∈ bag' k ∧ y ∈ bag' k := by
          intro x hxK y hyK hadj
          obtain ⟨i, hxi, hyi⟩ := hedge x hxK y hyK hadj
          by_cases hil : i = last
          · subst hil
            obtain ⟨kx, hkx⟩ := hcov' x hxK
            obtain ⟨ky, hky⟩ := hcov' y hyK
            obtain ⟨j, hjlt, hjrip⟩ := hrip last (by simp [last])
            have hjl : j.val < M + 1 := by
              change j.val < (Fin.last (M + 1)).val at hjlt
              simpa [Fin.val_last] using hjlt
            let j' : Fin (M + 1) := ⟨j.val, hjl⟩
            have hj_eq : j'.castSucc = j := Fin.ext rfl
            refine ⟨j', ?_, ?_⟩
            · have hx_in := hjrip kx.castSucc (Fin.castSucc_lt_last kx) (Finset.mem_inter.mpr ⟨hxi, hkx⟩)
              simpa [bag', hj_eq] using hx_in
            · have hy_in := hjrip ky.castSucc (Fin.castSucc_lt_last ky) (Finset.mem_inter.mpr ⟨hyi, hky⟩)
              simpa [bag', hj_eq] using hy_in
          · have hilt : i.val < M + 1 := by
              have := i.isLt
              have hne : i.val ≠ M + 1 := fun h => hil (Fin.ext h)
              omega
            refine ⟨⟨i.val, hilt⟩, by convert hxi; exact Fin.ext rfl, by convert hyi; exact Fin.ext rfl⟩
        have hrip' : ∀ i : Fin (M + 1), 0 < i.val →
            ∃ j : Fin (M + 1), j < i ∧ ∀ k : Fin (M + 1), k < i → bag' i ∩ bag' k ⊆ bag' j := by
          intro i hi0
          obtain ⟨j, hjlt, hjrip⟩ := hrip i.castSucc (by simpa using hi0)
          have hjl : j.val < M + 1 := by
            have : j.val < i.val := hjlt
            have := i.isLt; omega
          let j' : Fin (M + 1) := ⟨j.val, hjl⟩
          have hj_eq : j'.castSucc = j := Fin.ext rfl
          refine ⟨j', hjlt, fun k hki => ?_⟩
          have hsub := hjrip k.castSucc hki
          simpa [bag', hj_eq] using hsub
        obtain ⟨i', hi'⟩ := ih (Nat.succ_pos M) bag' K hK hcov' hedge' hrip'
        exact ⟨i'.castSucc, hi'⟩

private lemma chordal_clique_order_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G ≠ ⊤ → IsChordal G →
      ∃ (m : ℕ) (bag : Fin (m + 2) → Finset V),
        (∀ i, G.IsClique (bag i : Set V)) ∧
        (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
        (∀ x, ∃ i, x ∈ bag i) ∧
        (∀ i j, i ≠ j → ¬ bag i ⊆ bag j) ∧
        (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hcard hnt hch
    obtain ⟨v, hsimp⟩ := exists_simplicial G hnt hch
    let N : Finset V := Finset.univ.filter (G.Adj v)
    have hvN : v ∉ N := fun h => adj_irrefl v (Finset.mem_filter.mp h).2
    have hN_clique : G.IsClique (N : Set V) := by
      intro x hx y hy hxy
      exact hsimp x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
    have hvN_clique : G.IsClique ((insert v N : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp hy).2
      · exact adj_symm (Finset.mem_filter.mp hx).2
      · exact hN_clique hx hy hxy
    let s : Set V := {x : V | x ≠ v}
    let G' := G.induce s
    have hcard' : Fintype.card {x : V // x ∈ s} < n := by
      rw [← hcard]
      have heq : Fintype.card {x : V // x ∈ s} = (Finset.univ.erase v).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ⟨fun x => ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩,
          fun x => ⟨x.val, (Finset.mem_erase.mp x.property).1⟩, fun _ => rfl, fun _ => rfl⟩
      rw [heq]
      exact Finset.card_erase_lt_of_mem (Finset.mem_univ v)
    have hch' : IsChordal G' := isChordal_induce hch s
    by_cases hG'top : G' = ⊤
    · -- Case 1: G - v is complete
      have hex_nonadj : ∃ u : V, u ≠ v ∧ ¬ G.Adj v u := by
        by_contra hall
        push Not at hall
        apply hnt
        ext x y
        simp only [SimpleGraph.top_adj]
        refine ⟨G.ne_of_adj, fun hxy => ?_⟩
        by_cases hxv : x = v
        · rw [hxv]; exact hall y (hxv ▸ hxy.symm)
        · by_cases hyv : y = v
          · rw [hyv]; exact adj_symm (hall x (hyv ▸ hxy))
          · have hadj' : G'.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := by
              rw [hG'top, SimpleGraph.top_adj]
              intro h; exact hxy (congrArg Subtype.val h)
            exact hadj'
      obtain ⟨u, huv, hnuv⟩ := hex_nonadj
      let bag : Fin 2 → Finset V := ![Finset.univ.erase v, insert v N]
      have hbag0 : bag 0 = Finset.univ.erase v := rfl
      have hbag1 : bag 1 = insert v N := rfl
      refine ⟨0, bag, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rcases fin2_cases i with rfl | rfl
        · rw [hbag0]
          intro x hx y hy hxy
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
          have hadj' : G'.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := by
            rw [hG'top, SimpleGraph.top_adj]; intro h; exact hxy (congrArg Subtype.val h)
          exact hadj'
        · rw [hbag1]; exact hvN_clique
      · intro x y hadj
        by_cases hxv : x = v
        · rw [hxv] at hadj ⊢
          exact ⟨1, Finset.mem_insert_self v N, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)⟩
        · by_cases hyv : y = v
          · rw [hyv] at hadj ⊢
            exact ⟨1, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm hadj⟩), Finset.mem_insert_self v N⟩
          · exact ⟨0, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ _⟩⟩
      · intro x
        by_cases hxv : x = v
        · rw [hxv]; exact ⟨1, Finset.mem_insert_self v N⟩
        · exact ⟨0, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩⟩
      · intro i j hij
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · exact absurd rfl hij
        · intro hsub
          have hu0 : u ∈ bag 0 := by rw [hbag0]; exact Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩
          have hu1 : u ∈ insert v N := hbag1 ▸ hsub hu0
          rcases Finset.mem_insert.mp hu1 with h1 | h2
          · exact huv h1
          · exact hnuv (Finset.mem_filter.mp h2).2
        · intro hsub
          have hv1 : v ∈ bag 1 := by rw [hbag1]; exact Finset.mem_insert_self v N
          have hv0 : v ∈ Finset.univ.erase v := hbag0 ▸ hsub hv1
          exact (Finset.mem_erase.mp hv0).1 rfl
        · exact absurd rfl hij
      · intro i hi
        rcases fin2_cases i with rfl | rfl
        · simp at hi
        · refine ⟨0, by decide, fun k hk => ?_⟩
          rcases fin2_cases k with rfl | rfl
          · exact Finset.inter_subset_right
          · exact absurd hk (by decide)
    · -- Case 2: G - v is not complete
      obtain ⟨m', bag', hcl', hed', hvt', hmx', hri'⟩ := ih _ hcard' G' rfl hG'top hch'
      let liftEmb : {x : V // x ∈ s} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let B : Fin (m' + 2) → Finset V := fun i => (bag' i).map liftEmb
      have hvB : ∀ i, v ∉ B i := by
        intro i hv
        obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp hv
        exact x.property hxv
      have hB_cl : ∀ i, G.IsClique (B i : Set V) := by
        intro i x hx y hy hxy
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
        exact hcl' i hx' hy' (fun h => hxy (congrArg Subtype.val h))
      have hB_ed : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i := by
        intro x y hxv hyv hadj
        obtain ⟨i, hx, hy⟩ := hed' ⟨x, hxv⟩ ⟨y, hyv⟩ hadj
        exact ⟨i, Finset.mem_map.mpr ⟨⟨x, hxv⟩, hx, rfl⟩, Finset.mem_map.mpr ⟨⟨y, hyv⟩, hy, rfl⟩⟩
      have hB_vt : ∀ x, x ≠ v → ∃ i, x ∈ B i := by
        intro x hxv
        obtain ⟨i, hx⟩ := hvt' ⟨x, hxv⟩
        exact ⟨i, Finset.mem_map.mpr ⟨⟨x, hxv⟩, hx, rfl⟩⟩
      have hB_mx : ∀ i j, i ≠ j → ¬ B i ⊆ B j := by
        intro i j hij hsub
        apply hmx' i j hij
        intro x hx
        have hx' := hsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx'
        rwa [Subtype.ext hyx] at hy
      have hB_ri : ∀ i : Fin (m' + 2), 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → B i ∩ B k ⊆ B j := by
        intro i hi
        obtain ⟨j, hjlt, hjrip⟩ := hri' i hi
        refine ⟨j, hjlt, fun k hki x hx => ?_⟩
        obtain ⟨hxi, hxk⟩ := Finset.mem_inter.mp hx
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_map.mp hxi
        obtain ⟨x2, hx2, hx21⟩ := Finset.mem_map.mp hxk
        have hx1k : x1 ∈ bag' k := by rwa [Subtype.ext hx21] at hx2
        exact Finset.mem_map.mpr ⟨x1, hjrip k hki (Finset.mem_inter.mpr ⟨hx1, hx1k⟩), rfl⟩
      have hN_sub : ∃ j₀ : Fin (m' + 2), N ⊆ B j₀ := by
        refine clique_subset_bag (m' + 2) (by omega) B N hN_clique ?_ ?_ hB_ri
        · intro x hx; exact hB_vt x (fun h => hvN (h ▸ hx))
        · intro x hx y hy hadj
          exact hB_ed x y (fun h => hvN (h ▸ hx)) (fun h => hvN (h ▸ hy)) hadj
      obtain ⟨j₀, hj₀⟩ := hN_sub
      by_cases hNeq : N = B j₀
      · -- Subcase 2a: N = B j₀ -> extend bag j₀ with v
        let bag : Fin (m' + 2) → Finset V := fun i => if i = j₀ then insert v (B j₀) else B i
        have hB_sub_bag : ∀ i, B i ⊆ bag i := by
          intro i; dsimp only [bag]; split_ifs with h
          · subst h; exact Finset.subset_insert v (B i)
          · exact Finset.Subset.rfl
        refine ⟨m', bag, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; dsimp only [bag]; split_ifs with h
          · rw [← hNeq]; exact hvN_clique
          · exact hB_cl i
        · intro x y hadj
          by_cases hxv : x = v
          · rw [hxv] at hadj ⊢
            refine ⟨j₀, ?_, ?_⟩
            · simp [bag]
            · simp only [bag, ↓reduceIte, Finset.mem_insert]
              right; exact hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
          · by_cases hyv : y = v
            · rw [hyv] at hadj ⊢
              refine ⟨j₀, ?_, ?_⟩
              · simp only [bag, ↓reduceIte, Finset.mem_insert]
                right; exact hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm hadj⟩)
              · simp [bag]
            · obtain ⟨i, hxi, hyi⟩ := hB_ed x y hxv hyv hadj
              exact ⟨i, hB_sub_bag i hxi, hB_sub_bag i hyi⟩
        · intro x
          by_cases hxv : x = v
          · rw [hxv]; exact ⟨j₀, by simp [bag]⟩
          · obtain ⟨i, hxi⟩ := hB_vt x hxv
            exact ⟨i, hB_sub_bag i hxi⟩
        · intro i j hij hsub
          by_cases hi : i = j₀
          · subst hi
            have hv_in : v ∈ bag i := by simp [bag]
            have hv_j := hsub hv_in
            simp only [bag, if_neg hij.symm] at hv_j
            exact hvB j hv_j
          · by_cases hj : j = j₀
            · subst hj
              apply hB_mx i j hij
              intro x hx
              have hx_in : x ∈ bag i := by simp [bag, hi, hx]
              have hx_j := hsub hx_in
              simp only [bag, ↓reduceIte, Finset.mem_insert] at hx_j
              rcases hx_j with rfl | hxB
              · exact absurd hx (hvB i)
              · exact hxB
            · simp only [bag, if_neg hi, if_neg hj] at hsub
              exact hB_mx i j hij hsub
        · intro i hi
          obtain ⟨j, hjlt, hjrip⟩ := hB_ri i hi
          refine ⟨j, hjlt, fun k hki x hx => ?_⟩
          obtain ⟨hxi, hxk⟩ := Finset.mem_inter.mp hx
          have hki_ne : i ≠ k := ne_of_gt hki
          have hxv : x ≠ v := by
            intro h; subst h
            by_cases hi0 : i = j₀
            · subst hi0
              simp only [bag, if_neg hki_ne.symm] at hxk
              exact hvB k hxk
            · simp only [bag, if_neg hi0] at hxi
              exact hvB i hxi
          have hxiB : x ∈ B i := by
            dsimp only [bag] at hxi
            split_ifs at hxi with hi0
            · subst hi0; exact (Finset.mem_insert.mp hxi).resolve_left hxv
            · exact hxi
          have hxkB : x ∈ B k := by
            dsimp only [bag] at hxk
            split_ifs at hxk with hk0
            · subst hk0; exact (Finset.mem_insert.mp hxk).resolve_left hxv
            · exact hxk
          exact hB_sub_bag j (hjrip k hki (Finset.mem_inter.mpr ⟨hxiB, hxkB⟩))
      · -- Subcase 2b: N ⊂ B j₀ -> append new bag insert v N at Fin.last (m' + 2)
        let bag : Fin (m' + 3) → Finset V := Fin.snoc B (insert v N)
        refine ⟨m' + 1, bag, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [bag] using hvN_clique
          · intro k; simpa [bag] using hB_cl k
        · intro x y hadj
          by_cases hxv : x = v
          · rw [hxv] at hadj ⊢
            refine ⟨Fin.last (m' + 2), ?_, ?_⟩
            · simp [bag]
            · simp [bag, N, hadj]
          · by_cases hyv : y = v
            · rw [hyv] at hadj ⊢
              refine ⟨Fin.last (m' + 2), ?_, ?_⟩
              · simp [bag, N, adj_symm hadj]
              · simp [bag]
            · obtain ⟨i, hxi, hyi⟩ := hB_ed x y hxv hyv hadj
              exact ⟨i.castSucc, by simpa [bag] using hxi, by simpa [bag] using hyi⟩
        · intro x
          by_cases hxv : x = v
          · rw [hxv]; exact ⟨Fin.last (m' + 2), by simp [bag]⟩
          · obtain ⟨i, hxi⟩ := hB_vt x hxv
            exact ⟨i.castSucc, by simpa [bag] using hxi⟩
        · intro i j
          refine Fin.lastCases ?_ ?_ i
          · refine Fin.lastCases (fun h _ => absurd rfl h) (fun j' _ hsub => ?_) j
            have hv_in : v ∈ bag (Fin.last (m' + 2)) := by simp [bag]
            have hv_j := hsub hv_in
            simp only [bag, Fin.snoc_castSucc] at hv_j
            exact hvB j' hv_j
          · intro i'
            refine Fin.lastCases ?_ ?_ j
            · intro _ hsub
              have hBi_sub_N : B i' ⊆ N := by
                intro x hx
                have hx' : x ∈ insert v N := by simpa [bag] using hsub (by simpa [bag] using hx)
                exact (Finset.mem_insert.mp hx').resolve_left (fun h => hvB i' (h ▸ hx))
              by_cases hi0 : i' = j₀
              · subst hi0
                exact hNeq (Finset.Subset.antisymm hj₀ hBi_sub_N)
              · exact hB_mx i' j₀ hi0 (hBi_sub_N.trans hj₀)
            · intro j' hij hsub
              have hne : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
              simp only [bag, Fin.snoc_castSucc] at hsub
              exact hB_mx i' j' hne hsub
        · intro i hi
          refine Fin.lastCases ?_ ?_ i hi
          · intro _
            refine ⟨j₀.castSucc, Fin.castSucc_lt_last j₀, fun k hk x hx => ?_⟩
            obtain ⟨hxi, hxk⟩ := Finset.mem_inter.mp hx
            have hk_lt : k.val < m' + 2 := by
              change k.val < (Fin.last (m' + 2)).val at hk
              simpa [Fin.val_last] using hk
            let k' : Fin (m' + 2) := ⟨k.val, hk_lt⟩
            have hk_eq : k'.castSucc = k := Fin.ext rfl
            rw [← hk_eq] at hxk
            simp only [bag, Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_insert] at hxi hxk ⊢
            rcases hxi with rfl | hxN
            · exact absurd hxk (hvB k')
            · exact hj₀ hxN
          · intro i' hi'
            obtain ⟨j', hjlt, hjrip⟩ := hB_ri i' (by simpa using hi')
            refine ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hjlt, fun k hk => ?_⟩
            have hk_lt : k.val < m' + 2 := by
              have : k.val < i'.val := hk
              have := i'.isLt; omega
            let k' : Fin (m' + 2) := ⟨k.val, hk_lt⟩
            have hk_eq : k'.castSucc = k := Fin.ext rfl
            rw [← hk_eq]
            simp only [bag, Fin.snoc_castSucc]
            exact hjrip k' hk

end OMA.P_arxiv_2603_05100_H2

theorem OMA.solution : OMA.R_arxiv_2603_05100_R1.H2 :=
  fun n G hnt hch =>
    OMA.P_arxiv_2603_05100_H2.chordal_clique_order_aux (Fintype.card (Fin n)) G rfl hnt hch
