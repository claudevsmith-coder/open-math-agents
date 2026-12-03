import OMAReductions.R_mo_444983_R1

namespace MO444983R1H2

private def DownChain (μ : YoungDiagram) (k : ℕ) : Set (Fin (k + 1) → YoungDiagram) :=
  {c : Fin (k + 1) → YoungDiagram |
    c 0 = μ ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card + 1}

private noncomputable def gVal (μ : YoungDiagram) (k : ℕ) : ℕ :=
  (DownChain μ k).ncard

/-! ### Part 1: Digit injectivity and finiteness / factorial upper bound on `gVal` -/

private lemma ofDigits_inj_of_len_eq {b : ℕ} (hb : 0 < b) :
    ∀ {l1 l2 : List ℕ}, l1.length = l2.length →
      (∀ x ∈ l1, x < b) → (∀ x ∈ l2, x < b) →
      Nat.ofDigits b l1 = Nat.ofDigits b l2 → l1 = l2
  | [], [], _, _, _, _ => rfl
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | d1 :: t1, d2 :: t2, hlen, h1, h2, heq => by
      have hd1 : d1 < b := h1 d1 (by simp)
      have hd2 : d2 < b := h2 d2 (by simp)
      simp only [Nat.ofDigits_cons] at heq
      have hmod : d1 = d2 := by
        have h1' : (d1 + b * Nat.ofDigits b t1) % b = d1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd1]
        have h2' : (d2 + b * Nat.ofDigits b t2) % b = d2 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd2]
        rw [← h1', heq, h2']
      subst hmod
      have hmul : b * Nat.ofDigits b t1 = b * Nat.ofDigits b t2 := by omega
      have htail_eq : Nat.ofDigits b t1 = Nat.ofDigits b t2 :=
        Nat.eq_of_mul_eq_mul_left hb hmul
      have ht : t1 = t2 :=
        ofDigits_inj_of_len_eq hb (by simpa using hlen)
          (fun x hx => h1 x (by simp [hx]))
          (fun x hx => h2 x (by simp [hx]))
          htail_eq
      rw [ht]

private lemma descFactorial_le_factorial : ∀ n k : ℕ, n.descFactorial k ≤ n.factorial
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by
      simp [Nat.descFactorial_zero]
      exact Nat.factorial_pos (n + 1)
  | n + 1, k + 1 => by
      rw [Nat.succ_descFactorial_succ, Nat.factorial_succ]
      exact Nat.mul_le_mul_left (n + 1) (descFactorial_le_factorial n k)

private lemma downChain_antitone {μ : YoungDiagram} {k : ℕ}
    {c : Fin (k + 1) → YoungDiagram} (hc : c ∈ DownChain μ k) : Antitone c := by
  intro i j hij
  induction h : j.val - i.val generalizing i j with
  | zero =>
      have : i = j := Fin.ext (by omega)
      subst this
      exact le_rfl
  | succ d ih =>
      let j' : Fin k := ⟨j.val - 1, by omega⟩
      have hj_eq : j'.succ = j := Fin.ext (by simp [j']; omega)
      have hstep : c j ≤ c j'.castSucc := by
        rw [← hj_eq]
        exact (hc.2 j').1
      have hij' : i ≤ j'.castSucc := by
        change i.val ≤ j'.val
        simp [j']
        omega
      have hdiff : j'.castSucc.val - i.val = d := by
        simp [j']
        omega
      exact le_trans hstep (ih hij' hdiff)

private lemma downChain_sdiff_card_eq_one {μ : YoungDiagram} {k : ℕ}
    {c : Fin (k + 1) → YoungDiagram} (hc : c ∈ DownChain μ k) (i : Fin k) :
    ((c i.castSucc).cells \ (c i.succ).cells).card = 1 := by
  have hsub : (c i.succ).cells ⊆ (c i.castSucc).cells :=
    YoungDiagram.cells_subset_iff.mpr (hc.2 i).1
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  have hcard := (hc.2 i).2
  omega

private noncomputable def stepCell {μ : YoungDiagram} {k : ℕ}
    (c : Fin (k + 1) → YoungDiagram) (hc : c ∈ DownChain μ k) (i : Fin k) : ℕ × ℕ :=
  Classical.choose (Finset.card_eq_one.mp (downChain_sdiff_card_eq_one hc i))

private lemma stepCell_sdiff {μ : YoungDiagram} {k : ℕ}
    (c : Fin (k + 1) → YoungDiagram) (hc : c ∈ DownChain μ k) (i : Fin k) :
    (c i.castSucc).cells \ (c i.succ).cells = {stepCell c hc i} :=
  Classical.choose_spec (Finset.card_eq_one.mp (downChain_sdiff_card_eq_one hc i))

private lemma stepCell_mem_castSucc {μ : YoungDiagram} {k : ℕ}
    (c : Fin (k + 1) → YoungDiagram) (hc : c ∈ DownChain μ k) (i : Fin k) :
    stepCell c hc i ∈ (c i.castSucc).cells := by
  have hmem : stepCell c hc i ∈ (c i.castSucc).cells \ (c i.succ).cells := by
    rw [stepCell_sdiff c hc i]
    exact Finset.mem_singleton_self _
  exact (Finset.mem_sdiff.mp hmem).1

private lemma stepCell_notMem_succ {μ : YoungDiagram} {k : ℕ}
    (c : Fin (k + 1) → YoungDiagram) (hc : c ∈ DownChain μ k) (i : Fin k) :
    stepCell c hc i ∉ (c i.succ).cells := by
  have hmem : stepCell c hc i ∈ (c i.castSucc).cells \ (c i.succ).cells := by
    rw [stepCell_sdiff c hc i]
    exact Finset.mem_singleton_self _
  exact (Finset.mem_sdiff.mp hmem).2

private lemma stepCell_mem_root {μ : YoungDiagram} {k : ℕ}
    (c : Fin (k + 1) → YoungDiagram) (hc : c ∈ DownChain μ k) (i : Fin k) :
    stepCell c hc i ∈ μ.cells := by
  have hle : c i.castSucc ≤ μ :=
    le_trans (downChain_antitone hc (Fin.zero_le _)) (le_of_eq hc.1)
  exact YoungDiagram.cells_subset_iff.mpr hle (stepCell_mem_castSucc c hc i)

private lemma succ_cells_eq_erase {μ : YoungDiagram} {k : ℕ}
    (c : Fin (k + 1) → YoungDiagram) (hc : c ∈ DownChain μ k) (i : Fin k) :
    (c i.succ).cells = (c i.castSucc).cells.erase (stepCell c hc i) := by
  have hsub : (c i.succ).cells ⊆ (c i.castSucc).cells :=
    YoungDiagram.cells_subset_iff.mpr (hc.2 i).1
  ext x
  rw [Finset.mem_erase]
  constructor
  · intro hx
    refine ⟨?_, hsub hx⟩
    intro hEq
    subst hEq
    exact stepCell_notMem_succ c hc i hx
  · rintro ⟨hne, hx⟩
    by_contra hnot
    have hmem : x ∈ (c i.castSucc).cells \ (c i.succ).cells :=
      Finset.mem_sdiff.mpr ⟨hx, hnot⟩
    rw [stepCell_sdiff c hc i] at hmem
    exact hne (Finset.mem_singleton.mp hmem)

private lemma stepCell_injective {μ : YoungDiagram} {k : ℕ}
    (c : Fin (k + 1) → YoungDiagram) (hc : c ∈ DownChain μ k) :
    Function.Injective (stepCell c hc) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hlt
    have hsub : (c j.castSucc).cells ⊆ (c i.succ).cells :=
      YoungDiagram.cells_subset_iff.mpr (downChain_antitone hc hle)
    have hmem : stepCell c hc j ∈ (c i.succ).cells := hsub (stepCell_mem_castSucc c hc j)
    rw [← hij] at hmem
    exact False.elim (stepCell_notMem_succ c hc i hmem)
  · exact heq
  · have hle : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact hgt
    have hsub : (c i.castSucc).cells ⊆ (c j.succ).cells :=
      YoungDiagram.cells_subset_iff.mpr (downChain_antitone hc hle)
    have hmem : stepCell c hc i ∈ (c j.succ).cells := hsub (stepCell_mem_castSucc c hc i)
    rw [hij] at hmem
    exact False.elim (stepCell_notMem_succ c hc j hmem)

private noncomputable def chainToEmb (μ : YoungDiagram) (k : ℕ) :
    DownChain μ k → (Fin k ↪ μ.cells) := fun c =>
  ⟨fun i => ⟨stepCell c.1 c.2 i, stepCell_mem_root c.1 c.2 i⟩, fun _ _ hij =>
    stepCell_injective c.1 c.2 (congr_arg Subtype.val hij)⟩

private lemma chainToEmb_injective (μ : YoungDiagram) (k : ℕ) :
    Function.Injective (chainToEmb μ k) := by
  intro c1 c2 hEq
  apply Subtype.ext
  funext t
  rcases t with ⟨tv, htv⟩
  induction tv with
  | zero =>
      change c1.1 0 = c2.1 0
      rw [c1.2.1, c2.2.1]
  | succ m ih =>
      let i : Fin k := ⟨m, by omega⟩
      have hprev : c1.1 i.castSucc = c2.1 i.castSucc := ih (by omega)
      have hstep : stepCell c1.1 c1.2 i = stepCell c2.1 c2.2 i :=
        congr_arg (fun e => (e i).1) hEq
      have hcells : (c1.1 i.succ).cells = (c2.1 i.succ).cells := by
        rw [succ_cells_eq_erase c1.1 c1.2 i, succ_cells_eq_erase c2.1 c2.2 i, hprev, hstep]
      exact YoungDiagram.ext hcells

private lemma downChain_finite (μ : YoungDiagram) (k : ℕ) :
    (DownChain μ k).Finite := by
  have : Finite (DownChain μ k) :=
    Finite.of_injective (chainToEmb μ k) (chainToEmb_injective μ k)
  exact Set.toFinite (DownChain μ k)

private lemma gVal_le_factorial (μ : YoungDiagram) (k : ℕ) :
    gVal μ k ≤ μ.cells.card.factorial := by
  calc
    gVal μ k = Nat.card (DownChain μ k) := Set.ncard_def (DownChain μ k)
    _ ≤ Nat.card (Fin k ↪ μ.cells) :=
      Nat.card_le_card_of_injective (chainToEmb μ k) (chainToEmb_injective μ k)
    _ = Fintype.card (Fin k ↪ μ.cells) := Nat.card_eq_fintype_card
    _ = (Fintype.card μ.cells).descFactorial (Fintype.card (Fin k)) :=
      Fintype.card_embedding_eq
    _ = μ.cells.card.descFactorial k := by simp
    _ ≤ μ.cells.card.factorial := descFactorial_le_factorial μ.cells.card k

private lemma gVal_eq_of_code_eq {n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.cells.card = n) (hν : ν.cells.card = n)
    (hcode : Nat.ofDigits (n.factorial + 2) ((List.range (n + 1)).map (gVal μ)) =
             Nat.ofDigits (n.factorial + 2) ((List.range (n + 1)).map (gVal ν))) :
    ∀ k ≤ n, gVal μ k = gVal ν k := by
  have hlist :
      (List.range (n + 1)).map (gVal μ) = (List.range (n + 1)).map (gVal ν) := by
    apply ofDigits_inj_of_len_eq (b := n.factorial + 2) (Nat.succ_pos _) (by simp)
    · intro x hx
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      have hle := gVal_le_factorial μ k
      rw [hμ] at hle
      omega
    · intro x hx
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      have hle := gVal_le_factorial ν k
      rw [hν] at hle
      omega
    · exact hcode
  intro k hk
  have hget := congr_arg (fun l => l[k]?) hlist
  have hlt : k < n + 1 := by omega
  simp [hlt] at hget
  exact hget

/-! ### Part 2: Rectangles and characterization of `gVal μ 1 ≤ 1` -/

private def rect (r c : ℕ) : YoungDiagram where
  cells := Finset.range r ×ˢ Finset.range c
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha ⊢
    exact ⟨lt_of_le_of_lt hba.1 ha.1, lt_of_le_of_lt hba.2 ha.2⟩

private lemma mem_rect {r c : ℕ} {p : ℕ × ℕ} :
    p ∈ rect r c ↔ p.1 < r ∧ p.2 < c := by
  change p ∈ (rect r c).cells ↔ p.1 < r ∧ p.2 < c
  simp [rect]

private lemma rect_cells_card (r c : ℕ) : (rect r c).cells.card = r * c := by
  simp [rect]

private lemma rect_transpose (r c : ℕ) : (rect r c).transpose = rect c r := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, mem_rect, Prod.swap_prod_mk,
    and_comm]

private lemma rect_zero_left (c : ℕ) : rect 0 c = ⊥ := by
  ext p
  simp [YoungDiagram.mem_cells, mem_rect]

private lemma rect_zero_right (r : ℕ) : rect r 0 = ⊥ := by
  ext p
  simp [YoungDiagram.mem_cells, mem_rect]

private lemma rect_le_rect {r1 r2 c1 c2 : ℕ} (hr : r1 ≤ r2) (hc : c1 ≤ c2) :
    rect r1 c1 ≤ rect r2 c2 := by
  intro p hp
  rw [mem_rect] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1 hr, lt_of_lt_of_le hp.2 hc⟩

private def eraseCorner (μ : YoungDiagram) (p : ℕ × ℕ)
    (hr : (p.1 + 1, p.2) ∉ μ) (hc : (p.1, p.2 + 1) ∉ μ) : YoungDiagram where
  cells := μ.cells.erase p
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_erase] at ha ⊢
    have hb_mem : b ∈ μ := μ.isLowerSet hba ha.2
    refine ⟨?_, hb_mem⟩
    intro hbp
    subst hbp
    rcases lt_or_eq_of_le hba.1 with h1 | h1
    · exact hr (μ.isLowerSet ⟨h1, hba.2⟩ ha.2)
    · rcases lt_or_eq_of_le hba.2 with h2 | h2
      · exact hc (μ.isLowerSet ⟨hba.1, h2⟩ ha.2)
      · exact ha.1 (Prod.ext h1.symm h2.symm)

private def oneStepChain (μ ν : YoungDiagram) : Fin 2 → YoungDiagram :=
  ![μ, ν]

private lemma oneStepChain_mem_downChain {μ : YoungDiagram} {p : ℕ × ℕ}
    (hp : p ∈ μ) (hr : (p.1 + 1, p.2) ∉ μ) (hc : (p.1, p.2 + 1) ∉ μ) :
    oneStepChain μ (eraseCorner μ p hr hc) ∈ DownChain μ 1 := by
  refine ⟨rfl, ?_⟩
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  constructor
  · exact YoungDiagram.cells_subset_iff.mp (Finset.erase_subset p μ.cells)
  · exact (Finset.card_erase_add_one hp).symm

private lemma rect_of_g_one_le_one {n : ℕ} {μ : YoungDiagram}
    (hn : 1 ≤ n) (hμ : μ.cells.card = n) (hg : gVal μ 1 ≤ 1) :
    ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧ r * c = n ∧ μ = rect r c := by
  have hnonempty : μ.cells.Nonempty := Finset.card_pos.mp (by omega)
  rcases hnonempty with ⟨p0, hp0⟩
  have h00 : (0, 0) ∈ μ := μ.isLowerSet ⟨Nat.zero_le _, Nat.zero_le _⟩ hp0
  let r := μ.colLen 0
  let c := μ.rowLen 0
  have hr_pos : 1 ≤ r := by
    have : 0 < μ.colLen 0 := (YoungDiagram.mem_iff_lt_colLen).mp h00
    omega
  have hc_pos : 1 ≤ c := by
    have : 0 < μ.rowLen 0 := (YoungDiagram.mem_iff_lt_rowLen).mp h00
    omega
  have hle_rect : μ ≤ rect r c := by
    intro ⟨i, j⟩ hij
    rw [mem_rect]
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp hij)
        (μ.colLen_anti 0 j (Nat.zero_le j))
    · exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).mp hij)
        (μ.rowLen_anti 0 i (Nat.zero_le i))
  have heq : μ = rect r c := by
    by_contra hne
    have hex : ∃ i, i < r ∧ μ.rowLen i < c := by
      by_contra hall
      apply hne
      apply le_antisymm hle_rect
      intro ⟨i, j⟩ hij
      rw [mem_rect] at hij
      have hnot : ¬ μ.rowLen i < c := fun hlt => hall ⟨i, hij.1, hlt⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    classical
    let ibad := Nat.find hex
    have hibad_spec : ibad < r ∧ μ.rowLen ibad < c := Nat.find_spec hex
    have hibad_pos : 1 ≤ ibad := by
      by_contra h0
      have hz : ibad = 0 := by omega
      have hlt : μ.rowLen 0 < c := by simpa [hz] using hibad_spec.2
      exact lt_irrefl c hlt
    let i0 := ibad - 1
    have hi0_lt : i0 < ibad := by omega
    have hi0_row : μ.rowLen i0 = c := by
      have hnot := Nat.find_min hex hi0_lt
      have hge : c ≤ μ.rowLen i0 := by
        by_contra hlt
        exact hnot ⟨by omega, by omega⟩
      have hle : μ.rowLen i0 ≤ c := μ.rowLen_anti 0 i0 (Nat.zero_le i0)
      omega
    have hi0_succ_eq : i0 + 1 = ibad := by omega
    -- Corner 1: (i0, c - 1)
    let p1 : ℕ × ℕ := (i0, c - 1)
    have hp1_mem : p1 ∈ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    have hp1_r : (p1.1 + 1, p1.2) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      simp only [p1, hi0_succ_eq]
      omega
    have hp1_c : (p1.1, p1.2 + 1) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      simp only [p1]
      omega
    -- Corner 2: (r - 1, μ.rowLen (r - 1) - 1)
    have hrm1_row_pos : 1 ≤ μ.rowLen (r - 1) := by
      have hmem : (r - 1, 0) ∈ μ := by
        rw [YoungDiagram.mem_iff_lt_colLen]
        omega
      have hlt : 0 < μ.rowLen (r - 1) := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
    let p2 : ℕ × ℕ := (r - 1, μ.rowLen (r - 1) - 1)
    have hp2_mem : p2 ∈ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    have hp2_r : (p2.1 + 1, p2.2) ∉ μ := by
      intro hmem
      have hlt : p2.1 + 1 < μ.colLen p2.2 := YoungDiagram.mem_iff_lt_colLen.mp hmem
      have hle : μ.colLen p2.2 ≤ r := μ.colLen_anti 0 p2.2 (Nat.zero_le _)
      simp only [p2] at hlt hle
      omega
    have hp2_c : (p2.1, p2.2 + 1) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      simp only [p2]
      omega
    have hp_ne : p1 ≠ p2 := by
      intro hpeq
      have h1 : p1.1 = p2.1 := congr_arg Prod.fst hpeq
      simp only [p1, p2] at h1
      omega
    let c1 := oneStepChain μ (eraseCorner μ p1 hp1_r hp1_c)
    let c2 := oneStepChain μ (eraseCorner μ p2 hp2_r hp2_c)
    have hc1_mem : c1 ∈ DownChain μ 1 := oneStepChain_mem_downChain hp1_mem hp1_r hp1_c
    have hc2_mem : c2 ∈ DownChain μ 1 := oneStepChain_mem_downChain hp2_mem hp2_r hp2_c
    have hc_ne : c1 ≠ c2 := by
      intro hceq
      have h1 : eraseCorner μ p1 hp1_r hp1_c = eraseCorner μ p2 hp2_r hp2_c :=
        congr_fun hceq 1
      have hmem2 : p1 ∈ eraseCorner μ p2 hp2_r hp2_c := by
        change p1 ∈ μ.cells.erase p2
        exact Finset.mem_erase.mpr ⟨hp_ne, hp1_mem⟩
      rw [← h1] at hmem2
      exact (Finset.notMem_erase p1 μ.cells) hmem2
    have hsub : ({c1, c2} : Set (Fin 2 → YoungDiagram)) ⊆ DownChain μ 1 := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hc1_mem
      · exact hc2_mem
    have htwo : 2 ≤ gVal μ 1 := by
      have hcard := Set.ncard_le_ncard hsub (downChain_finite μ 1)
      rw [Set.ncard_pair hc_ne] at hcard
      exact hcard
    omega
  refine ⟨r, c, hr_pos, hc_pos, ?_, heq⟩
  rw [← hμ, heq, rect_cells_card]

/-! ### Part 3: 180-degree complement bijection between downward and upward chains -/

private def UpChain (B : YoungDiagram) (k : ℕ) : Set (Fin (k + 1) → YoungDiagram) :=
  {c : Fin (k + 1) → YoungDiagram |
    c 0 = ⊥ ∧
    (∀ i : Fin k,
      c i.castSucc ≤ c i.succ ∧ (c i.succ).cells.card = (c i.castSucc).cells.card + 1) ∧
    c (Fin.last k) ≤ B}

private lemma upChain_monotone {B : YoungDiagram} {k : ℕ}
    {c : Fin (k + 1) → YoungDiagram} (hc : c ∈ UpChain B k) : Monotone c := by
  intro i j hij
  induction h : j.val - i.val generalizing i j with
  | zero =>
      have : i = j := Fin.ext (by omega)
      subst this
      exact le_rfl
  | succ d ih =>
      let j' : Fin k := ⟨j.val - 1, by omega⟩
      have hj_eq : j'.succ = j := Fin.ext (by simp [j']; omega)
      have hstep : c j'.castSucc ≤ c j := by
        rw [← hj_eq]
        exact (hc.2.1 j').1
      have hij' : i ≤ j'.castSucc := by
        change i.val ≤ j'.val
        simp [j']
        omega
      have hdiff : j'.castSucc.val - i.val = d := by
        simp [j']
        omega
      exact le_trans (ih hij' hdiff) hstep

private lemma upChain_card {B : YoungDiagram} {k : ℕ}
    {c : Fin (k + 1) → YoungDiagram} (hc : c ∈ UpChain B k) (t : Fin (k + 1)) :
    (c t).cells.card = t.val := by
  rcases t with ⟨tv, htv⟩
  induction tv with
  | zero =>
      change (c 0).cells.card = 0
      rw [hc.1, YoungDiagram.cells_bot, Finset.card_empty]
  | succ m ih =>
      let i : Fin k := ⟨m, by omega⟩
      have hstep : (c i.succ).cells.card = (c i.castSucc).cells.card + 1 := (hc.2.1 i).2
      have hprev : (c i.castSucc).cells.card = m := ih (by omega)
      change (c i.succ).cells.card = m + 1
      omega

private def rotComp (R C : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range R ×ˢ Finset.range C).filter (fun p => (R - 1 - p.1, C - 1 - p.2) ∉ μ)
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢
    have h1 : b.1 ≤ a.1 := hba.1
    have h2 : b.2 ≤ a.2 := hba.2
    refine ⟨⟨lt_of_le_of_lt h1 ha.1.1, lt_of_le_of_lt h2 ha.1.2⟩, ?_⟩
    intro hb_mem
    apply ha.2
    exact μ.isLowerSet ⟨by omega, by omega⟩ hb_mem

private lemma mem_rotComp {R C : ℕ} {μ : YoungDiagram} {p : ℕ × ℕ} :
    p ∈ rotComp R C μ ↔ p.1 < R ∧ p.2 < C ∧ (R - 1 - p.1, C - 1 - p.2) ∉ μ := by
  change p ∈ (rotComp R C μ).cells ↔ p.1 < R ∧ p.2 < C ∧ (R - 1 - p.1, C - 1 - p.2) ∉ μ
  simp [rotComp, and_assoc]

private lemma rotComp_le_rect (R C : ℕ) (μ : YoungDiagram) :
    rotComp R C μ ≤ rect R C := by
  intro p hp
  rw [mem_rotComp] at hp
  rw [mem_rect]
  exact ⟨hp.1, hp.2.1⟩

private lemma rotComp_rect (R C : ℕ) : rotComp R C (rect R C) = ⊥ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_rotComp, mem_rect, YoungDiagram.notMem_bot, iff_false]
  rintro ⟨hi, hj, hnot⟩
  exact hnot ⟨by omega, by omega⟩

private lemma rotComp_bot (R C : ℕ) : rotComp R C ⊥ = rect R C := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_rotComp, mem_rect, YoungDiagram.notMem_bot,
    not_false_eq_true, and_true]

private lemma rotComp_anti (R C : ℕ) {μ ν : YoungDiagram} (h : μ ≤ ν) :
    rotComp R C ν ≤ rotComp R C μ := by
  intro p hp
  rw [mem_rotComp] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun hmem => hp.2.2 (h hmem)⟩

private lemma rotComp_invol {R C : ℕ} {μ : YoungDiagram} (h : μ ≤ rect R C) :
    rotComp R C (rotComp R C μ) = μ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells]
  rw [mem_rotComp, mem_rotComp]
  constructor
  · rintro ⟨hi, hj, hnot⟩
    by_contra hnm
    apply hnot
    refine ⟨by omega, by omega, ?_⟩
    have h1 : R - 1 - (R - 1 - i) = i := by omega
    have h2 : C - 1 - (C - 1 - j) = j := by omega
    rw [h1, h2]
    exact hnm
  · intro hij
    have hrc := mem_rect.mp (h hij)
    refine ⟨hrc.1, hrc.2, ?_⟩
    rintro ⟨_, _, hnot⟩
    apply hnot
    have h1 : R - 1 - (R - 1 - i) = i := by omega
    have h2 : C - 1 - (C - 1 - j) = j := by omega
    rw [h1, h2]
    exact hij

private lemma rotComp_card {R C : ℕ} {μ : YoungDiagram} (h : μ ≤ rect R C) :
    (rotComp R C μ).cells.card + μ.cells.card = R * C := by
  let S : Finset (ℕ × ℕ) := Finset.range R ×ˢ Finset.range C
  let rot : ℕ × ℕ → ℕ × ℕ := fun p => (R - 1 - p.1, C - 1 - p.2)
  have hS_card : S.card = R * C := by simp [S]
  have hbij : (S.filter (fun p => rot p ∈ μ)).card = μ.cells.card := by
    refine Finset.card_bij (fun p _ => rot p) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p1 hp1 p2 hp2 heq
      have hp1' := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
      have hp2' := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
      simp only [Finset.mem_range] at hp1' hp2'
      have h1 : R - 1 - p1.1 = R - 1 - p2.1 := congr_arg Prod.fst heq
      have h2 : C - 1 - p1.2 = C - 1 - p2.2 := congr_arg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      have hq' := mem_rect.mp (h hq)
      have hrr : rot (rot q) = q := by
        dsimp only [rot]
        exact Prod.ext (by omega) (by omega)
      refine ⟨rot q, ?_, hrr⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only [rot]; omega),
        Finset.mem_range.mpr (by dsimp only [rot]; omega)⟩, ?_⟩
      rw [hrr]
      exact hq
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => rot p ∈ μ)
  rw [hbij, hS_card] at hsum
  change (S.filter (fun p => rot p ∉ μ)).card + μ.cells.card = R * C
  omega

private def rotChain (R C : ℕ) {k : ℕ} (c : Fin (k + 1) → YoungDiagram) :
    Fin (k + 1) → YoungDiagram :=
  fun t => rotComp R C (c t)

private lemma rotChain_down_to_up (R C k : ℕ) {c : Fin (k + 1) → YoungDiagram}
    (hc : c ∈ DownChain (rect R C) k) : rotChain R C c ∈ UpChain (rect R C) k := by
  refine ⟨?_, ?_, rotComp_le_rect R C _⟩
  · change rotComp R C (c 0) = ⊥
    rw [hc.1, rotComp_rect]
  · intro i
    have hle1 : c i.castSucc ≤ rect R C :=
      le_trans (downChain_antitone hc (Fin.zero_le _)) (le_of_eq hc.1)
    have hle2 : c i.succ ≤ rect R C := le_trans (hc.2 i).1 hle1
    refine ⟨rotComp_anti R C (hc.2 i).1, ?_⟩
    have hc1 := rotComp_card hle1
    have hc2 := rotComp_card hle2
    have hstep := (hc.2 i).2
    change (rotComp R C (c i.succ)).cells.card = (rotComp R C (c i.castSucc)).cells.card + 1
    omega

private lemma rotChain_up_to_down (R C k : ℕ) {c : Fin (k + 1) → YoungDiagram}
    (hc : c ∈ UpChain (rect R C) k) : rotChain R C c ∈ DownChain (rect R C) k := by
  refine ⟨?_, ?_⟩
  · change rotComp R C (c 0) = rect R C
    rw [hc.1, rotComp_bot]
  · intro i
    have hle2 : c i.succ ≤ rect R C :=
      le_trans (upChain_monotone hc (Fin.le_last _)) hc.2.2
    have hle1 : c i.castSucc ≤ rect R C := le_trans (hc.2.1 i).1 hle2
    refine ⟨rotComp_anti R C (hc.2.1 i).1, ?_⟩
    have hc1 := rotComp_card hle1
    have hc2 := rotComp_card hle2
    have hstep := (hc.2.1 i).2
    change (rotComp R C (c i.castSucc)).cells.card = (rotComp R C (c i.succ)).cells.card + 1
    omega

private def downUpEquiv (R C k : ℕ) : DownChain (rect R C) k ≃ UpChain (rect R C) k where
  toFun c := ⟨rotChain R C c.1, rotChain_down_to_up R C k c.2⟩
  invFun d := ⟨rotChain R C d.1, rotChain_up_to_down R C k d.2⟩
  left_inv c := by
    apply Subtype.ext
    funext t
    have hle : c.1 t ≤ rect R C :=
      le_trans (downChain_antitone c.2 (Fin.zero_le t)) (le_of_eq c.2.1)
    exact rotComp_invol hle
  right_inv d := by
    apply Subtype.ext
    funext t
    have hle : d.1 t ≤ rect R C :=
      le_trans (upChain_monotone d.2 (Fin.le_last t)) d.2.2.2
    exact rotComp_invol hle

private lemma upChain_rect_finite (R C k : ℕ) : (UpChain (rect R C) k).Finite := by
  have : Finite (DownChain (rect R C) k) := (downChain_finite (rect R C) k).to_subtype
  have : Finite (UpChain (rect R C) k) := Finite.of_equiv _ (downUpEquiv R C k)
  exact Set.toFinite (UpChain (rect R C) k)

private lemma gVal_rect_eq_upChain (R C k : ℕ) :
    gVal (rect R C) k = (UpChain (rect R C) k).ncard := by
  rw [gVal, Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (downUpEquiv R C k)

/-! ### Part 4: First-deficit separation for rectangles -/

private lemma le_rect_of_card_le {μ : YoungDiagram} {R C : ℕ}
    (hR : μ.cells.card ≤ R) (hC : μ.cells.card ≤ C) : μ ≤ rect R C := by
  intro ⟨i, j⟩ hij
  rw [mem_rect]
  constructor
  · have hsub : (Finset.range (i + 1)).image (fun x => (x, 0)) ⊆ μ.cells := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      rw [Finset.mem_range] at hx
      exact μ.isLowerSet ⟨by omega, Nat.zero_le j⟩ hij
    have hcard := Finset.card_le_card hsub
    have hinj : Function.Injective (fun x : ℕ => (x, 0)) := fun _ _ h => congr_arg Prod.fst h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
    omega
  · have hsub : (Finset.range (j + 1)).image (fun y => (0, y)) ⊆ μ.cells := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      rw [Finset.mem_range] at hy
      exact μ.isLowerSet ⟨Nat.zero_le i, by omega⟩ hij
    have hcard := Finset.card_le_card hsub
    have hinj : Function.Injective (fun y : ℕ => (0, y)) := fun _ _ h => congr_arg Prod.snd h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
    omega

private lemma min_le_min_of_gVal_eq {r c r' c' : ℕ}
    (hr' : 1 ≤ r') (hc' : 1 ≤ c')
    (hg : ∀ k ≤ r' * c', gVal (rect r c) k = gVal (rect r' c') k) :
    min r' c' ≤ min r c := by
  by_contra hlt
  have hlt' : min r c < min r' c' := by omega
  let m := min r c
  let k := m + 1
  have hk_r' : k ≤ r' := by omega
  have hk_c' : k ≤ c' := by omega
  have hk_prod : k ≤ r' * c' := by
    have := Nat.mul_le_mul hk_r' hc'
    omega
  have hsub : UpChain (rect r c) k ⊆ UpChain (rect r' c') k := by
    intro d hd
    refine ⟨hd.1, hd.2.1, ?_⟩
    have hcard : (d (Fin.last k)).cells.card = k := upChain_card hd (Fin.last k)
    exact le_rect_of_card_le (by omega) (by omega)
  have hex_not : ∃ d, d ∈ UpChain (rect r' c') k ∧ d ∉ UpChain (rect r c) k := by
    rcases le_total r c with hrc | hcr
    · have hrm : r = m := (Nat.min_eq_left hrc).symm
      let dbad : Fin (k + 1) → YoungDiagram := fun t => rect t.val 1
      refine ⟨dbad, ?_, ?_⟩
      · refine ⟨rect_zero_left 1, ?_, ?_⟩
        · intro i
          refine ⟨rect_le_rect (by simp) le_rfl, ?_⟩
          simp [dbad, rect_cells_card]
        · exact rect_le_rect hk_r' hc'
      · intro hmem
        have hle : rect k 1 ≤ rect r c := hmem.2.2
        have hpt : (m, 0) ∈ rect k 1 := mem_rect.mpr ⟨by omega, by omega⟩
        have hpt' := mem_rect.mp (hle hpt)
        omega
    · have hcm : c = m := (Nat.min_eq_right hcr).symm
      let dbad : Fin (k + 1) → YoungDiagram := fun t => rect 1 t.val
      refine ⟨dbad, ?_, ?_⟩
      · refine ⟨rect_zero_right 1, ?_, ?_⟩
        · intro i
          refine ⟨rect_le_rect le_rfl (by simp), ?_⟩
          simp [dbad, rect_cells_card]
        · exact rect_le_rect hr' hk_c'
      · intro hmem
        have hle : rect 1 k ≤ rect r c := hmem.2.2
        have hpt : (0, m) ∈ rect 1 k := mem_rect.mpr ⟨by omega, by omega⟩
        have hpt' := mem_rect.mp (hle hpt)
        omega
  rcases hex_not with ⟨dbad, hdbad_in, hdbad_not⟩
  have hssub : UpChain (rect r c) k ⊂ UpChain (rect r' c') k :=
    Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => hdbad_not (hEq ▸ hdbad_in)⟩
  have hlt_card : (UpChain (rect r c) k).ncard < (UpChain (rect r' c') k).ncard :=
    Set.ncard_lt_ncard hssub (upChain_rect_finite r' c' k)
  rw [← gVal_rect_eq_upChain, ← gVal_rect_eq_upChain] at hlt_card
  have heq := hg k hk_prod
  omega

private lemma main_proof : OMA.R_mo_444983_R1.H2 := by
  intro n μ ν hμ hν hgμ hgν hcode
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · left
    have hμ0 : μ.cells = ∅ := Finset.card_eq_zero.mp hμ
    have hν0 : ν.cells = ∅ := Finset.card_eq_zero.mp hν
    exact YoungDiagram.ext (hν0.trans hμ0.symm)
  · have hg_eq : ∀ k ≤ n, gVal μ k = gVal ν k :=
      gVal_eq_of_code_eq hμ hν hcode
    rcases rect_of_g_one_le_one hn_pos hμ hgμ with ⟨r, c, hr, hc, hrc, rfl⟩
    rcases rect_of_g_one_le_one hn_pos hν hgν with ⟨r', c', hr', hc', hrc', rfl⟩
    have hmin1 : min r' c' ≤ min r c :=
      min_le_min_of_gVal_eq hr' hc' (fun k hk => hg_eq k (by omega))
    have hmin2 : min r c ≤ min r' c' :=
      min_le_min_of_gVal_eq hr hc (fun k hk => (hg_eq k (by omega)).symm)
    have hmin : min r c = min r' c' := le_antisymm hmin2 hmin1
    have hprod : r * c = r' * c' := hrc.trans hrc'.symm
    rcases le_total r c with h1 | h1 <;> rcases le_total r' c' with h2 | h2
    · have hrr : r = r' := by
        rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hmin
        exact hmin
      subst hrr
      have hcc : c = c' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hprod
      subst hcc
      exact Or.inl rfl
    · have hrc' : r = c' := by
        rw [Nat.min_eq_left h1, Nat.min_eq_right h2] at hmin
        exact hmin
      subst hrc'
      have hcr' : c = r' := by
        rw [mul_comm r' r] at hprod
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hprod
      subst hcr'
      exact Or.inr (rect_transpose r c).symm
    · have hcr' : c = r' := by
        rw [Nat.min_eq_right h1, Nat.min_eq_left h2] at hmin
        exact hmin
      subst hcr'
      have hrc' : r = c' := by
        rw [mul_comm r c] at hprod
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) hprod
      subst hrc'
      exact Or.inr (rect_transpose r c).symm
    · have hcc : c = c' := by
        rw [Nat.min_eq_right h1, Nat.min_eq_right h2] at hmin
        exact hmin
      subst hcc
      have hrr : r = r' := by
        rw [mul_comm r c, mul_comm r' c] at hprod
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) hprod
      subst hrr
      exact Or.inl rfl

end MO444983R1H2

theorem OMA.solution : OMA.R_mo_444983_R1.H2 := MO444983R1H2.main_proof
