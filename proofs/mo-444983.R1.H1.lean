import OMAReductions.R_mo_444983_R1

/-!
Proof of `OMA.R_mo_444983_R1.H1` via Stanley's differential-poset commutation
`U D - D U = I` on Young's lattice:
1. Removable and addable corners give `Finset` neighbor sets `downN μ` and `upN μ`
   with `(upN μ).card = (downN μ).card + 1`.
2. Chain-head splitting gives `ext μ k = (U^[k] 1) μ` and `g μ k = (D^[k] 1) μ`,
   immediately yielding exact degree `μ.cells.card` for `g μ`.
3. Lattice meet/join (`μ ⊓ κ`, `μ ⊔ κ`) gives a bijection proving `U (D φ) μ = φ μ + D (U φ) μ`.
4. Induction on `m` gives `U (D^[m] 1) = D^[m+1] 1 + D^[m] 1 + m * D^[m-1] 1`,
   which yields the unitriangular expansion `ext μ k = g μ k + ∑ j < k, A k j * g μ j`.
-/

namespace MO444983H1

open Finset OMA.S_mo_444983

/-! ### 1. Cover relation and corner-indexed neighbor finsets -/

private def Covers (κ μ : YoungDiagram) : Prop :=
  κ ≤ μ ∧ μ.cells.card = κ.cells.card + 1

private def remRows (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range (μ.colLen 0)).filter (fun i => μ.rowLen (i + 1) < μ.rowLen i)

private def addRows (μ : YoungDiagram) : Finset ℕ :=
  insert 0 ((remRows μ).image (· + 1))

private lemma addRows_card (μ : YoungDiagram) : (addRows μ).card = (remRows μ).card + 1 := by
  unfold addRows
  have h0 : 0 ∉ (remRows μ).image (· + 1) := by simp
  rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ Nat.succ_injective]

private lemma rowLen_pos_of_lt_colLen0 {μ : YoungDiagram} {i : ℕ} (hi : i < μ.colLen 0) :
    0 < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)

private lemma lt_colLen0_of_rowLen_pos {μ : YoungDiagram} {i : ℕ} (h : 0 < μ.rowLen i) :
    i < μ.colLen 0 :=
  YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)

private def eraseRow (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : i ∈ remRows μ then
    { cells := μ.cells.erase (i, μ.rowLen i - 1)
      isLowerSet := by
        have hlt : i < μ.colLen 0 := Finset.mem_range.mp (Finset.mem_filter.mp h).1
        have hdrop : μ.rowLen (i + 1) < μ.rowLen i := (Finset.mem_filter.mp h).2
        have hpos : 0 < μ.rowLen i := rowLen_pos_of_lt_colLen0 hlt
        intro a b hab hb
        simp only [Finset.mem_coe, Finset.mem_erase, YoungDiagram.mem_cells] at hb ⊢
        refine ⟨?_, μ.up_left_mem hab.1 hab.2 hb.2⟩
        intro heq
        subst heq
        have hne := hb.1
        have hle1 : i ≤ a.1 := hab.1
        have hle2 : μ.rowLen i - 1 ≤ a.2 := hab.2
        have hlt_or : i + 1 ≤ a.1 ∨ μ.rowLen i ≤ a.2 := by
          by_cases h1 : a.1 = i
          · right
            have h2 : a.2 ≠ μ.rowLen i - 1 := fun h2 => hne (Prod.ext h1 h2)
            omega
          · left; omega
        rcases hlt_or with hi1 | hj1
        · have hmem : (i + 1, μ.rowLen i - 1) ∈ μ := μ.up_left_mem hi1 hle2 hb.2
          have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          omega
        · have hmem : (i, μ.rowLen i) ∈ μ := μ.up_left_mem hle1 hj1 hb.2
          have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          omega }
  else μ

private def addRow (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : i ∈ addRows μ then
    { cells := insert (i, μ.rowLen i) μ.cells
      isLowerSet := by
        intro a b hab hb
        simp only [Finset.mem_coe, Finset.mem_insert, YoungDiagram.mem_cells] at hb ⊢
        rcases hb with rfl | hb
        · by_cases heq : b = (i, μ.rowLen i)
          · exact Or.inl heq
          · right
            have hle1 : b.1 ≤ i := hab.1
            have hle2 : b.2 ≤ μ.rowLen i := hab.2
            by_cases hlt2 : b.2 < μ.rowLen i
            · exact YoungDiagram.mem_iff_lt_rowLen.mpr
                (lt_of_lt_of_le hlt2 (μ.rowLen_anti b.1 i hle1))
            · have hb2 : b.2 = μ.rowLen i := by omega
              have hlt1 : b.1 < i := by
                by_contra hge
                exact heq (Prod.ext (by omega) hb2)
              have hi_pos : 0 < i := by omega
              unfold addRows at h
              simp only [Finset.mem_insert, Finset.mem_image] at h
              rcases h with rfl | ⟨r, hr, hr_eq⟩
              · omega
              · have hdrop : μ.rowLen (r + 1) < μ.rowLen r := (Finset.mem_filter.mp hr).2
                have hle_r : b.1 ≤ r := by omega
                have hlt_r : μ.rowLen i < μ.rowLen r := by simpa [← hr_eq] using hdrop
                exact YoungDiagram.mem_iff_lt_rowLen.mpr
                  (by rw [hb2]; exact lt_of_lt_of_le hlt_r (μ.rowLen_anti b.1 r hle_r))
        · exact Or.inr (μ.up_left_mem hab.1 hab.2 hb) }
  else μ

private lemma eraseRow_cells {μ : YoungDiagram} {i : ℕ} (hi : i ∈ remRows μ) :
    (eraseRow μ i).cells = μ.cells.erase (i, μ.rowLen i - 1) := by
  simp [eraseRow, hi]

private lemma addRow_cells {μ : YoungDiagram} {i : ℕ} (hi : i ∈ addRows μ) :
    (addRow μ i).cells = insert (i, μ.rowLen i) μ.cells := by
  simp [addRow, hi]

private lemma eraseRow_covers {μ : YoungDiagram} {i : ℕ} (hi : i ∈ remRows μ) :
    Covers (eraseRow μ i) μ := by
  have hlt : i < μ.colLen 0 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hpos : 0 < μ.rowLen i := rowLen_pos_of_lt_colLen0 hlt
  have hmem : (i, μ.rowLen i - 1) ∈ μ.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    omega
  refine ⟨YoungDiagram.cells_subset_iff.mp ?_, ?_⟩
  · rw [eraseRow_cells hi]
    exact Finset.erase_subset _ _
  · rw [eraseRow_cells hi, Finset.card_erase_of_mem hmem]
    have hcard : 0 < μ.cells.card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega

private lemma addRow_covers {μ : YoungDiagram} {i : ℕ} (hi : i ∈ addRows μ) :
    Covers μ (addRow μ i) := by
  have hnot : (i, μ.rowLen i) ∉ μ.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    omega
  refine ⟨YoungDiagram.cells_subset_iff.mp ?_, ?_⟩
  · rw [addRow_cells hi]
    exact Finset.subset_insert _ _
  · rw [addRow_cells hi, Finset.card_insert_of_notMem hnot]

private lemma covers_exists_cell {κ μ : YoungDiagram} (h : Covers κ μ) :
    ∃ p : ℕ × ℕ, p ∈ μ.cells ∧ p ∉ κ.cells ∧
      μ.cells = insert p κ.cells ∧ κ.cells = μ.cells.erase p := by
  have hsub : κ.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr h.1
  have hdiff : (μ.cells \ κ.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, h.2]
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hdiff
  have hp_mem : p ∈ μ.cells \ κ.cells := by rw [hp]; simp
  have hpμ : p ∈ μ.cells := (Finset.mem_sdiff.mp hp_mem).1
  have hpκ : p ∉ κ.cells := (Finset.mem_sdiff.mp hp_mem).2
  refine ⟨p, hpμ, hpκ, ?_, ?_⟩
  · ext q
    simp only [Finset.mem_insert]
    constructor
    · intro hq
      by_cases hqκ : q ∈ κ.cells
      · exact Or.inr hqκ
      · left
        have : q ∈ ({p} : Finset (ℕ × ℕ)) := by rw [← hp]; exact Finset.mem_sdiff.mpr ⟨hq, hqκ⟩
        exact Finset.mem_singleton.mp this
    · rintro (rfl | hq)
      · exact hpμ
      · exact hsub hq
  · ext q
    simp only [Finset.mem_erase]
    constructor
    · intro hq
      exact ⟨fun heq => hpκ (heq ▸ hq), hsub hq⟩
    · rintro ⟨hne, hq⟩
      by_contra hqκ
      have : q ∈ ({p} : Finset (ℕ × ℕ)) := by rw [← hp]; exact Finset.mem_sdiff.mpr ⟨hq, hqκ⟩
      exact hne (Finset.mem_singleton.mp this)

private lemma downN_exists_row {κ μ : YoungDiagram} (h : Covers κ μ) :
    ∃ i ∈ remRows μ, eraseRow μ i = κ := by
  obtain ⟨⟨i, j⟩, hmem, hnot, _, herase⟩ := covers_exists_cell h
  have hlt_j : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hmem)
  have hnot_right : (i, j + 1) ∉ μ := by
    intro hr
    have hrκ : (i, j + 1) ∈ κ := by
      rw [← YoungDiagram.mem_cells, herase, Finset.mem_erase]
      exact ⟨by simp, (YoungDiagram.mem_cells _).mpr hr⟩
    have hjκ : (i, j) ∈ κ := κ.up_left_mem le_rfl (Nat.le_succ j) hrκ
    exact hnot ((YoungDiagram.mem_cells _).mpr hjκ)
  have hnot_down : (i + 1, j) ∉ μ := by
    intro hd
    have hdκ : (i + 1, j) ∈ κ := by
      rw [← YoungDiagram.mem_cells, herase, Finset.mem_erase]
      exact ⟨by simp, (YoungDiagram.mem_cells _).mpr hd⟩
    have hjκ : (i, j) ∈ κ := κ.up_left_mem (Nat.le_succ i) le_rfl hdκ
    exact hnot ((YoungDiagram.mem_cells _).mpr hjκ)
  rw [YoungDiagram.mem_iff_lt_rowLen] at hnot_right hnot_down
  have hj_eq : j = μ.rowLen i - 1 := by omega
  have hi_rem : i ∈ remRows μ := by
    unfold remRows
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_colLen0_of_rowLen_pos (by omega), by omega⟩
  refine ⟨i, hi_rem, ?_⟩
  apply YoungDiagram.ext
  rw [eraseRow_cells hi_rem, ← hj_eq, herase]

private lemma upN_exists_row {μ ν : YoungDiagram} (h : Covers μ ν) :
    ∃ i ∈ addRows μ, addRow μ i = ν := by
  obtain ⟨⟨i, j⟩, hmem, hnot, hins, _⟩ := covers_exists_cell h
  have hge_j : μ.rowLen i ≤ j := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hnot
    omega
  have hj_eq : j = μ.rowLen i := by
    by_cases hj0 : j = 0
    · omega
    · have hprev_ν : (i, j - 1) ∈ ν :=
        ν.up_left_mem le_rfl (Nat.sub_le j 1) ((YoungDiagram.mem_cells _).mp hmem)
      have hprev_μ : (i, j - 1) ∈ μ := by
        rw [← YoungDiagram.mem_cells, hins, Finset.mem_insert] at hprev_ν
        rcases hprev_ν with heq | h'
        · have : j - 1 = j := congrArg Prod.snd heq
          omega
        · exact (YoungDiagram.mem_cells _).mp h'
      have := YoungDiagram.mem_iff_lt_rowLen.mp hprev_μ
      omega
  have hi_add : i ∈ addRows μ := by
    unfold addRows
    simp only [Finset.mem_insert, Finset.mem_image]
    cases i with
    | zero => exact Or.inl rfl
    | succ r =>
      right
      have hup_ν : (r, j) ∈ ν :=
        ν.up_left_mem (Nat.le_succ r) le_rfl ((YoungDiagram.mem_cells _).mp hmem)
      have hup_μ : (r, j) ∈ μ := by
        rw [← YoungDiagram.mem_cells, hins, Finset.mem_insert] at hup_ν
        rcases hup_ν with heq | h'
        · have : r = r + 1 := congrArg Prod.fst heq
          omega
        · exact (YoungDiagram.mem_cells _).mp h'
      have hlt_r : μ.rowLen (r + 1) < μ.rowLen r := by
        have := YoungDiagram.mem_iff_lt_rowLen.mp hup_μ
        omega
      refine ⟨r, ?_, rfl⟩
      unfold remRows
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_colLen0_of_rowLen_pos (by omega), hlt_r⟩
  refine ⟨i, hi_add, ?_⟩
  apply YoungDiagram.ext
  rw [addRow_cells hi_add, ← hj_eq, hins]

private lemma eraseRow_injOn (μ : YoungDiagram) :
    Set.InjOn (eraseRow μ) (remRows μ : Set ℕ) := by
  intro i hi j hj heq
  have hi' : i ∈ remRows μ := hi
  have hj' : j ∈ remRows μ := hj
  have hpi : (i, μ.rowLen i - 1) ∈ μ.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    have := rowLen_pos_of_lt_colLen0 (Finset.mem_range.mp (Finset.mem_filter.mp hi').1)
    omega
  have hcells := congrArg YoungDiagram.cells heq
  rw [eraseRow_cells hi', eraseRow_cells hj'] at hcells
  have hnot_i : (i, μ.rowLen i - 1) ∉ μ.cells.erase (j, μ.rowLen j - 1) := by
    rw [← hcells]
    exact Finset.notMem_erase _ _
  rw [Finset.mem_erase] at hnot_i
  by_contra hne_ij
  have hne_p : (i, μ.rowLen i - 1) ≠ (j, μ.rowLen j - 1) := fun h => hne_ij (congrArg Prod.fst h)
  exact hnot_i ⟨hne_p, hpi⟩

private lemma addRow_injOn (μ : YoungDiagram) :
    Set.InjOn (addRow μ) (addRows μ : Set ℕ) := by
  intro i hi j hj heq
  have hi' : i ∈ addRows μ := hi
  have hj' : j ∈ addRows μ := hj
  have hnot_i : (i, μ.rowLen i) ∉ μ.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    omega
  have hcells := congrArg YoungDiagram.cells heq
  rw [addRow_cells hi', addRow_cells hj'] at hcells
  have hmem_i : (i, μ.rowLen i) ∈ insert (j, μ.rowLen j) μ.cells := by
    rw [← hcells]
    exact Finset.mem_insert_self _ _
  rw [Finset.mem_insert] at hmem_i
  rcases hmem_i with heq_p | hmem_μ
  · exact congrArg Prod.fst heq_p
  · exact absurd hmem_μ hnot_i

private noncomputable def downN (μ : YoungDiagram) : Finset YoungDiagram := by
  classical
  exact (remRows μ).image (eraseRow μ)

private noncomputable def upN (μ : YoungDiagram) : Finset YoungDiagram := by
  classical
  exact (addRows μ).image (addRow μ)

private lemma mem_downN {μ κ : YoungDiagram} : κ ∈ downN μ ↔ Covers κ μ := by
  classical
  unfold downN
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact eraseRow_covers hi
  · exact downN_exists_row

private lemma mem_upN {μ ν : YoungDiagram} : ν ∈ upN μ ↔ Covers μ ν := by
  classical
  unfold upN
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact addRow_covers hi
  · exact upN_exists_row

private lemma card_upN_eq_card_downN_add_one (μ : YoungDiagram) :
    (upN μ).card = (downN μ).card + 1 := by
  classical
  unfold upN downN
  rw [Finset.card_image_of_injOn (addRow_injOn μ),
      Finset.card_image_of_injOn (eraseRow_injOn μ),
      addRows_card]

/-! ### 2. Linear operators `U`, `D` and chain counting recurrences -/

private noncomputable def U (φ : YoungDiagram → ℕ) (μ : YoungDiagram) : ℕ :=
  ∑ ν ∈ upN μ, φ ν

private noncomputable def D (φ : YoungDiagram → ℕ) (μ : YoungDiagram) : ℕ :=
  ∑ κ ∈ downN μ, φ κ

private def const1 : YoungDiagram → ℕ := fun _ => 1

private def chainSet (R : YoungDiagram → YoungDiagram → Prop) (μ : YoungDiagram) (k : ℕ) :
    Set (Fin (k + 1) → YoungDiagram) :=
  {c | c 0 = μ ∧ ∀ i : Fin k, R (c i.castSucc) (c i.succ)}

private lemma chainSet_zero (R : YoungDiagram → YoungDiagram → Prop) (μ : YoungDiagram) :
    (chainSet R μ 0).Finite ∧ (chainSet R μ 0).ncard = 1 := by
  have hset : chainSet R μ 0 = {fun _ => μ} := by
    ext c
    simp only [chainSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hc
      funext i
      fin_cases i
      exact hc.1
    · rintro rfl
      exact ⟨rfl, fun i => Fin.elim0 i⟩
  rw [hset]
  exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩

private def prependYD {n : ℕ} (μ : YoungDiagram) (d : Fin n → YoungDiagram) :
    Fin (n + 1) → YoungDiagram :=
  Fin.cons (α := fun _ => YoungDiagram) μ d

private lemma prependYD_zero {n : ℕ} (μ : YoungDiagram) (d : Fin n → YoungDiagram) :
    prependYD μ d 0 = μ := rfl

private lemma prependYD_succ {n : ℕ} (μ : YoungDiagram) (d : Fin n → YoungDiagram) (i : Fin n) :
    prependYD μ d i.succ = d i := rfl

private lemma prependYD_injective {n : ℕ} (μ : YoungDiagram) :
    Function.Injective (prependYD μ : (Fin n → YoungDiagram) → Fin (n + 1) → YoungDiagram) := by
  intro f g h
  funext i
  exact congrFun h i.succ

private lemma chainSet_succ_eq_biUnion {R : YoungDiagram → YoungDiagram → Prop}
    {N : YoungDiagram → Finset YoungDiagram}
    (hN : ∀ μ ν, ν ∈ N μ ↔ R μ ν) (μ : YoungDiagram) (k : ℕ) :
    chainSet R μ (k + 1) =
      ⋃ ν ∈ (N μ : Set YoungDiagram), (prependYD μ) '' chainSet R ν k := by
  ext c
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, hN]
  constructor
  · intro hc
    refine ⟨c 1, ?_, fun i => c i.succ, ?_, ?_⟩
    · have h0 := hc.2 0
      simpa [hc.1] using h0
    · refine ⟨rfl, fun i => ?_⟩
      have hi := hc.2 i.succ
      rw [← Fin.succ_castSucc] at hi
      exact hi
    · funext j
      refine Fin.cases ?_ (fun i => rfl) j
      exact hc.1.symm
  · rintro ⟨ν, hμν, d, hd, rfl⟩
    refine ⟨rfl, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · change R (prependYD μ d 0) (prependYD μ d (0 : Fin (k + 1)).succ)
      rw [prependYD_zero, prependYD_succ, hd.1]
      exact hμν
    · have hj := hd.2 j
      change R (prependYD μ d j.succ.castSucc) (prependYD μ d j.succ.succ)
      rw [← Fin.succ_castSucc, prependYD_succ, prependYD_succ]
      exact hj

private lemma chainSet_finite_and_ncard {R : YoungDiagram → YoungDiagram → Prop}
    {N : YoungDiagram → Finset YoungDiagram}
    (hN : ∀ μ ν, ν ∈ N μ ↔ R μ ν) :
    ∀ (k : ℕ) (μ : YoungDiagram),
      (chainSet R μ k).Finite ∧
      (chainSet R μ k).ncard = ((fun φ x => ∑ ν ∈ N x, φ ν)^[k] const1) μ := by
  intro k
  induction k with
  | zero =>
    intro μ
    simpa [const1] using chainSet_zero R μ
  | succ k ih =>
    intro μ
    have heq := chainSet_succ_eq_biUnion hN μ k
    have hfin_each : ∀ ν ∈ N μ, ((prependYD μ) '' chainSet R ν k).Finite :=
      fun ν _ => (ih ν).1.image _
    have hfin : (chainSet R μ (k + 1)).Finite := by
      rw [heq]
      exact (N μ).finite_toSet.biUnion hfin_each
    have hdisj : Set.PairwiseDisjoint (N μ : Set YoungDiagram)
        (fun ν => (prependYD μ) '' chainSet R ν k) := by
      intro ν₁ _ ν₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro c ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, hcd⟩
      have h1 := congrFun hcd (0 : Fin (k + 1)).succ
      rw [prependYD_succ, prependYD_succ] at h1
      exact hne (hd₁.1.symm.trans (h1.symm.trans hd₂.1))
    have hncard : (chainSet R μ (k + 1)).ncard = ∑ ν ∈ N μ, (chainSet R ν k).ncard := by
      classical
      rw [heq]
      have hstep : ∀ (s : Finset YoungDiagram),
          (∀ ν ∈ s, ((prependYD μ) '' chainSet R ν k).Finite) →
          Set.PairwiseDisjoint (s : Set YoungDiagram) (fun ν => (prependYD μ) '' chainSet R ν k) →
          (⋃ ν ∈ (s : Set YoungDiagram), (prependYD μ) '' chainSet R ν k).ncard =
            ∑ ν ∈ s, ((prependYD μ) '' chainSet R ν k).ncard := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          intro hfs hds
          rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
          have hfa : ((prependYD μ) '' chainSet R a k).Finite := hfs a (Finset.mem_insert_self _ _)
          have hfs' : ∀ ν ∈ s, ((prependYD μ) '' chainSet R ν k).Finite :=
            fun ν hν => hfs ν (Finset.mem_insert_of_mem hν)
          have hfu : (⋃ ν ∈ (s : Set YoungDiagram), (prependYD μ) '' chainSet R ν k).Finite :=
            s.finite_toSet.biUnion hfs'
          have hda : Disjoint ((prependYD μ) '' chainSet R a k)
              (⋃ ν ∈ (s : Set YoungDiagram), (prependYD μ) '' chainSet R ν k) := by
            rw [Set.disjoint_iUnion₂_right]
            intro ν hν
            exact hds (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hν)
              (fun heq' => ha (heq' ▸ hν))
          rw [Set.ncard_union_eq hda hfa hfu, ihs hfs' (hds.subset (by simp))]
      rw [hstep (N μ) hfin_each hdisj]
      apply Finset.sum_congr rfl
      intro ν _
      exact Set.ncard_image_of_injective _ (prependYD_injective μ)
    refine ⟨hfin, ?_⟩
    rw [hncard, Function.iterate_succ_apply']
    apply Finset.sum_congr rfl
    intro ν _
    exact (ih ν).2

private noncomputable def g (μ : YoungDiagram) (k : ℕ) : ℕ :=
  {c : Fin (k + 1) → YoungDiagram | c 0 = μ ∧ ∀ i : Fin k,
    c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card + 1}.ncard

private lemma ext_eq_U_iter (μ : YoungDiagram) (k : ℕ) :
    ext μ k = (U^[k] const1) μ := by
  have hU : U = fun φ x => ∑ ν ∈ upN x, φ ν := rfl
  have hex : ext μ k = (chainSet Covers μ k).ncard := rfl
  rw [hex, hU]
  exact (chainSet_finite_and_ncard (fun _ _ => mem_upN) k μ).2

private lemma g_eq_D_iter (μ : YoungDiagram) (k : ℕ) :
    g μ k = (D^[k] const1) μ := by
  have hD : D = fun φ x => ∑ κ ∈ downN x, φ κ := rfl
  have hg : g μ k = (chainSet (fun a b => Covers b a) μ k).ncard := rfl
  rw [hg, hD]
  exact (chainSet_finite_and_ncard (fun _ _ => mem_downN) k μ).2

/-! ### 3. Part 1: Exact support of `g μ` -/

private lemma g_zero (μ : YoungDiagram) : g μ 0 = 1 := by
  rw [g_eq_D_iter]; rfl

private lemma g_succ (μ : YoungDiagram) (k : ℕ) : g μ (k + 1) = ∑ κ ∈ downN μ, g κ k := by
  rw [g_eq_D_iter, Function.iterate_succ_apply']
  unfold D
  apply Finset.sum_congr rfl
  intro κ _
  exact (g_eq_D_iter κ k).symm

private lemma g_eq_zero_of_lt {k : ℕ} :
    ∀ {μ : YoungDiagram}, μ.cells.card < k → g μ k = 0 := by
  induction k with
  | zero => intro μ h; omega
  | succ k ih =>
    intro μ h
    rw [g_succ]
    apply Finset.sum_eq_zero
    intro κ hκ
    have hcov := (mem_downN.mp hκ).2
    exact ih (by omega)

private lemma g_pos_card : ∀ (n : ℕ) (μ : YoungDiagram), μ.cells.card = n → 0 < g μ n := by
  intro n
  induction n with
  | zero =>
    intro μ _
    rw [g_zero]
    exact Nat.zero_lt_one
  | succ n ih =>
    intro μ hcard
    rw [g_succ]
    have hne : μ.cells.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨i₀, j₀⟩, hmem₀⟩ := hne
    have h00 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le i₀) (Nat.zero_le j₀)
      ((YoungDiagram.mem_cells _).mp hmem₀)
    have hcol : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h00
    let r := μ.colLen 0 - 1
    have hr_lt : r < μ.colLen 0 := by omega
    have hr_pos : 0 < μ.rowLen r := rowLen_pos_of_lt_colLen0 hr_lt
    have hr_next : μ.rowLen (r + 1) = 0 := by
      by_contra hnz
      have hlt' : r + 1 < μ.colLen 0 := lt_colLen0_of_rowLen_pos (Nat.pos_of_ne_zero hnz)
      omega
    have hr_mem : r ∈ remRows μ := by
      unfold remRows
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hr_lt, by omega⟩
    let κ := eraseRow μ r
    have hκ_mem : κ ∈ downN μ := mem_downN.mpr (eraseRow_covers hr_mem)
    have hκ_card : κ.cells.card = n := by
      have hcov : μ.cells.card = κ.cells.card + 1 := (eraseRow_covers hr_mem).2
      omega
    have hpos_κ : 0 < g κ n := ih κ hκ_card
    have hle : g κ n ≤ ∑ ν ∈ downN μ, g ν n :=
      Finset.single_le_sum (f := fun ν => g ν n) (fun _ _ => Nat.zero_le _) hκ_mem
    omega

/-! ### 4. Commutation identity `U (D φ) μ = φ μ + D (U φ) μ` -/

private lemma U_D_comm (φ : YoungDiagram → ℕ) (μ : YoungDiagram) :
    U (D φ) μ = φ μ + D (U φ) μ := by
  classical
  unfold U D
  have hL : ∑ ν ∈ upN μ, ∑ κ ∈ downN ν, φ κ =
      (upN μ).card * φ μ + ∑ ν ∈ upN μ, ∑ κ ∈ (downN ν).erase μ, φ κ := by
    have h1 : ∀ ν ∈ upN μ, ∑ κ ∈ downN ν, φ κ = φ μ + ∑ κ ∈ (downN ν).erase μ, φ κ := by
      intro ν hν
      have hμ : μ ∈ downN ν := mem_downN.mpr (mem_upN.mp hν)
      exact (Finset.add_sum_erase (downN ν) φ hμ).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hR : ∑ κ' ∈ downN μ, ∑ κ ∈ upN κ', φ κ =
      (downN μ).card * φ μ + ∑ κ' ∈ downN μ, ∑ κ ∈ (upN κ').erase μ, φ κ := by
    have h1 : ∀ κ' ∈ downN μ, ∑ κ ∈ upN κ', φ κ = φ μ + ∑ κ ∈ (upN κ').erase μ, φ κ := by
      intro κ' hκ'
      have hμ : μ ∈ upN κ' := mem_upN.mpr (mem_downN.mp hκ')
      exact (Finset.add_sum_erase (upN κ') φ hμ).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hbij : ∑ ν ∈ upN μ, ∑ κ ∈ (downN ν).erase μ, φ κ =
      ∑ κ' ∈ downN μ, ∑ κ ∈ (upN κ').erase μ, φ κ := by
    have hsig1 : ∑ ν ∈ upN μ, ∑ κ ∈ (downN ν).erase μ, φ κ =
        ∑ x ∈ (upN μ).sigma (fun ν => (downN ν).erase μ), φ x.2 :=
      (Finset.sum_sigma (upN μ) (fun ν => (downN ν).erase μ) (fun x => φ x.2)).symm
    have hsig2 : ∑ κ' ∈ downN μ, ∑ κ ∈ (upN κ').erase μ, φ κ =
        ∑ y ∈ (downN μ).sigma (fun κ' => (upN κ').erase μ), φ y.2 :=
      (Finset.sum_sigma (downN μ) (fun κ' => (upN κ').erase μ) (fun y => φ y.2)).symm
    rw [hsig1, hsig2]
    refine Finset.sum_nbij' (fun x => ⟨μ ⊓ x.2, x.2⟩) (fun y => ⟨μ ⊔ y.2, y.2⟩)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨ν, κ⟩ hx
      rw [Finset.mem_sigma] at hx ⊢
      dsimp only at hx ⊢
      obtain ⟨hν, hκ⟩ := hx
      have hμν : Covers μ ν := mem_upN.mp hν
      have hne : κ ≠ μ := (Finset.mem_erase.mp hκ).1
      have hκν : Covers κ ν := mem_downN.mp (Finset.mem_erase.mp hκ).2
      have h1 := hμν.2
      have h2 := hκν.2
      have hsub : μ.cells ∪ κ.cells ⊆ ν.cells :=
        Finset.union_subset (YoungDiagram.cells_subset_iff.mpr hμν.1)
          (YoungDiagram.cells_subset_iff.mpr hκν.1)
      have hcard_eq : κ.cells.card = μ.cells.card := by omega
      have hssub : μ.cells ⊂ μ.cells ∪ κ.cells := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun heq => hne ?_⟩
        have hsub' : κ.cells ⊆ μ.cells := by
          rw [heq]; exact Finset.subset_union_right
        exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub' (le_of_eq hcard_eq.symm))
      have hlt_u : μ.cells.card < (μ.cells ∪ κ.cells).card := Finset.card_lt_card hssub
      have hle_u : (μ.cells ∪ κ.cells).card ≤ ν.cells.card := Finset.card_le_card hsub
      have hu_card : (μ.cells ∪ κ.cells).card = μ.cells.card + 1 := by omega
      have hi_add := Finset.card_union_add_card_inter μ.cells κ.cells
      have hi_card : (μ ⊓ κ).cells.card + 1 = μ.cells.card := by
        rw [YoungDiagram.cells_inf]; omega
      refine ⟨mem_downN.mpr ⟨inf_le_left, hi_card.symm⟩,
        Finset.mem_erase.mpr ⟨hne, mem_upN.mpr ⟨inf_le_right, ?_⟩⟩⟩
      omega
    · rintro ⟨κ', κ⟩ hy
      rw [Finset.mem_sigma] at hy ⊢
      dsimp only at hy ⊢
      obtain ⟨hκ', hκ⟩ := hy
      have hκ'μ : Covers κ' μ := mem_downN.mp hκ'
      have hne : κ ≠ μ := (Finset.mem_erase.mp hκ).1
      have hκ'κ : Covers κ' κ := mem_upN.mp (Finset.mem_erase.mp hκ).2
      have h1 := hκ'μ.2
      have h2 := hκ'κ.2
      have hsub : κ'.cells ⊆ μ.cells ∩ κ.cells :=
        Finset.subset_inter (YoungDiagram.cells_subset_iff.mpr hκ'μ.1)
          (YoungDiagram.cells_subset_iff.mpr hκ'κ.1)
      have hcard_eq : κ.cells.card = μ.cells.card := by omega
      have hssub : μ.cells ∩ κ.cells ⊂ μ.cells := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, fun heq => hne ?_⟩
        have hsub' : μ.cells ⊆ κ.cells := by
          rw [← heq]; exact Finset.inter_subset_right
        exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub' (le_of_eq hcard_eq)).symm
      have hlt_i : (μ.cells ∩ κ.cells).card < μ.cells.card := Finset.card_lt_card hssub
      have hle_i : κ'.cells.card ≤ (μ.cells ∩ κ.cells).card := Finset.card_le_card hsub
      have hi_card : (μ.cells ∩ κ.cells).card = κ'.cells.card := by omega
      have hi_add := Finset.card_union_add_card_inter μ.cells κ.cells
      have hu_card : (μ ⊔ κ).cells.card = μ.cells.card + 1 := by
        rw [YoungDiagram.cells_sup]; omega
      refine ⟨mem_upN.mpr ⟨le_sup_left, hu_card⟩,
        Finset.mem_erase.mpr ⟨hne, mem_downN.mpr ⟨le_sup_right, ?_⟩⟩⟩
      omega
    · rintro ⟨ν, κ⟩ hx
      rw [Finset.mem_sigma] at hx
      dsimp only at hx
      obtain ⟨hν, hκ⟩ := hx
      have hμν : Covers μ ν := mem_upN.mp hν
      have hne : κ ≠ μ := (Finset.mem_erase.mp hκ).1
      have hκν : Covers κ ν := mem_downN.mp (Finset.mem_erase.mp hκ).2
      have h1 := hμν.2
      have h2 := hκν.2
      have hsub : μ.cells ∪ κ.cells ⊆ ν.cells :=
        Finset.union_subset (YoungDiagram.cells_subset_iff.mpr hμν.1)
          (YoungDiagram.cells_subset_iff.mpr hκν.1)
      have hcard_eq : κ.cells.card = μ.cells.card := by omega
      have hssub : μ.cells ⊂ μ.cells ∪ κ.cells := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun heq => hne ?_⟩
        have hsub' : κ.cells ⊆ μ.cells := by rw [heq]; exact Finset.subset_union_right
        exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub' (le_of_eq hcard_eq.symm))
      have hlt_u : μ.cells.card < (μ.cells ∪ κ.cells).card := Finset.card_lt_card hssub
      have hsup : μ ⊔ κ = ν := by
        apply YoungDiagram.ext
        rw [YoungDiagram.cells_sup]
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      simp [hsup]
    · rintro ⟨κ', κ⟩ hy
      rw [Finset.mem_sigma] at hy
      dsimp only at hy
      obtain ⟨hκ', hκ⟩ := hy
      have hκ'μ : Covers κ' μ := mem_downN.mp hκ'
      have hne : κ ≠ μ := (Finset.mem_erase.mp hκ).1
      have hκ'κ : Covers κ' κ := mem_upN.mp (Finset.mem_erase.mp hκ).2
      have h1 := hκ'μ.2
      have h2 := hκ'κ.2
      have hsub : κ'.cells ⊆ μ.cells ∩ κ.cells :=
        Finset.subset_inter (YoungDiagram.cells_subset_iff.mpr hκ'μ.1)
          (YoungDiagram.cells_subset_iff.mpr hκ'κ.1)
      have hcard_eq : κ.cells.card = μ.cells.card := by omega
      have hssub : μ.cells ∩ κ.cells ⊂ μ.cells := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, fun heq => hne ?_⟩
        have hsub' : μ.cells ⊆ κ.cells := by rw [← heq]; exact Finset.inter_subset_right
        exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub' (le_of_eq hcard_eq)).symm
      have hlt_i : (μ.cells ∩ κ.cells).card < μ.cells.card := Finset.card_lt_card hssub
      have hinf : μ ⊓ κ = κ' := by
        apply YoungDiagram.ext
        rw [YoungDiagram.cells_inf]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      simp [hinf]
  rw [hL, hR, hbij, card_upN_eq_card_downN_add_one]
  ring

/-! ### 5. Unitriangular expansion `ext μ k = g μ k + ∑ j < k, A k j * g μ j` -/

private lemma U_add (φ ψ : YoungDiagram → ℕ) (μ : YoungDiagram) :
    U (fun ν => φ ν + ψ ν) μ = U φ μ + U ψ μ := by
  unfold U; exact Finset.sum_add_distrib

private lemma U_mul (c : ℕ) (φ : YoungDiagram → ℕ) (μ : YoungDiagram) :
    U (fun ν => c * φ ν) μ = c * U φ μ := by
  unfold U; rw [Finset.mul_sum]

private lemma U_sum {ι : Type*} (s : Finset ι) (f : ι → YoungDiagram → ℕ) (μ : YoungDiagram) :
    U (fun ν => ∑ j ∈ s, f j ν) μ = ∑ j ∈ s, U (f j) μ := by
  unfold U; exact Finset.sum_comm

private lemma D_add (φ ψ : YoungDiagram → ℕ) (μ : YoungDiagram) :
    D (fun ν => φ ν + ψ ν) μ = D φ μ + D ψ μ := by
  unfold D; exact Finset.sum_add_distrib

private lemma D_mul (c : ℕ) (φ : YoungDiagram → ℕ) (μ : YoungDiagram) :
    D (fun ν => c * φ ν) μ = c * D φ μ := by
  unfold D; rw [Finset.mul_sum]

private lemma U_D_zero (μ : YoungDiagram) :
    U (D^[0] const1) μ = D^[1] const1 μ + D^[0] const1 μ := by
  change U const1 μ = D const1 μ + 1
  unfold U D const1
  simp [card_upN_eq_card_downN_add_one]

private lemma U_D_succ : ∀ (m : ℕ) (μ : YoungDiagram),
    U (D^[m + 1] const1) μ = D^[m + 2] const1 μ + D^[m + 1] const1 μ + (m + 1) * D^[m] const1 μ := by
  intro m
  induction m with
  | zero =>
    intro μ
    change U (D (D^[0] const1)) μ = _
    rw [U_D_comm]
    have h : D (U (D^[0] const1)) μ = D (fun ν => D^[1] const1 ν + D^[0] const1 ν) μ := by
      unfold D
      apply Finset.sum_congr rfl
      intro κ _
      exact U_D_zero κ
    rw [h, D_add]
    change D^[0] const1 μ + (D^[2] const1 μ + D^[1] const1 μ) =
      D^[2] const1 μ + D^[1] const1 μ + 1 * D^[0] const1 μ
    ring
  | succ m ih =>
    intro μ
    rw [Function.iterate_succ_apply' D (m + 1) const1, U_D_comm]
    have h : D (U (D^[m + 1] const1)) μ =
        D (fun ν => (D^[m + 2] const1 ν + D^[m + 1] const1 ν) + (m + 1) * D^[m] const1 ν) μ := by
      unfold D
      apply Finset.sum_congr rfl
      intro κ _
      exact ih κ
    rw [h, D_add, D_add, D_mul]
    rw [← Function.iterate_succ_apply' D (m + 2) const1,
        ← Function.iterate_succ_apply' D (m + 1) const1,
        ← Function.iterate_succ_apply' D m const1]
    ring

private def stepCoeff (m r : ℕ) : ℕ :=
  if r = m then 1 else if m = r + 1 then m else 0

private lemma U_D_iter_sum {m K : ℕ} (hK : m < K) (μ : YoungDiagram) :
    U (D^[m] const1) μ = D^[m + 1] const1 μ + ∑ r ∈ range K, stepCoeff m r * D^[r] const1 μ := by
  cases m with
  | zero =>
    rw [U_D_zero]
    congr 1
    have h0 : 0 ∈ range K := Finset.mem_range.mpr hK
    rw [← Finset.add_sum_erase _ _ h0]
    have hrest : ∑ r ∈ (range K).erase 0, stepCoeff 0 r * D^[r] const1 μ = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hne : r ≠ 0 := (Finset.mem_erase.mp hr).1
      simp [stepCoeff, hne]
    rw [hrest, add_zero]
    simp [stepCoeff]
  | succ m =>
    rw [U_D_succ]
    have h1 : m + 1 ∈ range K := Finset.mem_range.mpr hK
    have h2 : m ∈ (range K).erase (m + 1) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
    have hrest : ∑ r ∈ ((range K).erase (m + 1)).erase m,
        stepCoeff (m + 1) r * D^[r] const1 μ = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hne1 : r ≠ m := (Finset.mem_erase.mp hr).1
      have hne2 : r ≠ m + 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [stepCoeff, hne2, hne1.symm]
    have hs1 : stepCoeff (m + 1) (m + 1) = 1 := by simp [stepCoeff]
    have hs2 : stepCoeff (m + 1) m = m + 1 := by simp [stepCoeff]
    rw [hs1, hs2, hrest]
    ring

private lemma U_D_iter_lower {j k : ℕ} (hjk : j < k) (μ : YoungDiagram) :
    U (D^[j] const1) μ =
      ∑ r ∈ range (k + 1), ((if r = j + 1 then 1 else 0) + stepCoeff j r) * D^[r] const1 μ := by
  have hmem : j + 1 ∈ range (k + 1) := Finset.mem_range.mpr (by omega)
  have hsplit : ∀ r ∈ range (k + 1),
      ((if r = j + 1 then 1 else 0) + stepCoeff j r) * D^[r] const1 μ =
      (if r = j + 1 then D^[r] const1 μ else 0) + stepCoeff j r * D^[r] const1 μ := by
    intro r _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (range (k + 1))]
  simp only [hmem, ↓reduceIte]
  exact U_D_iter_sum (by omega) μ

private lemma exists_row : ∀ k : ℕ,
    ∃ a : ℕ → ℕ, ∀ μ : YoungDiagram,
      (U^[k] const1) μ = (D^[k] const1) μ + ∑ j ∈ range k, a j * (D^[j] const1) μ := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ => 0, fun _ => by simp⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨fun r => stepCoeff k r +
      ∑ j ∈ range k, a j * ((if r = j + 1 then 1 else 0) + stepCoeff j r), ?_⟩
    intro μ
    rw [Function.iterate_succ_apply']
    have hfun : U (U^[k] const1) μ =
        U (fun ν => (D^[k] const1) ν + ∑ j ∈ range k, a j * (D^[j] const1) ν) μ := by
      unfold U
      apply Finset.sum_congr rfl
      intro ν _
      exact ha ν
    rw [hfun, U_add, U_sum]
    rw [U_D_iter_sum (Nat.lt_succ_self k) μ]
    have hterm : ∑ j ∈ range k, U (fun ν => a j * (D^[j] const1) ν) μ =
        ∑ r ∈ range (k + 1),
          (∑ j ∈ range k, a j * ((if r = j + 1 then 1 else 0) + stepCoeff j r)) *
            (D^[r] const1) μ := by
      calc ∑ j ∈ range k, U (fun ν => a j * (D^[j] const1) ν) μ
          = ∑ j ∈ range k, a j * U (D^[j] const1) μ := by
            apply Finset.sum_congr rfl; intro j _; exact U_mul _ _ _
        _ = ∑ j ∈ range k, a j * ∑ r ∈ range (k + 1),
              ((if r = j + 1 then 1 else 0) + stepCoeff j r) * (D^[r] const1) μ := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [U_D_iter_lower (Finset.mem_range.mp hj) μ]
        _ = ∑ j ∈ range k, ∑ r ∈ range (k + 1),
              a j * ((if r = j + 1 then 1 else 0) + stepCoeff j r) * (D^[r] const1) μ := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            ring
        _ = ∑ r ∈ range (k + 1), ∑ j ∈ range k,
              a j * ((if r = j + 1 then 1 else 0) + stepCoeff j r) * (D^[r] const1) μ :=
            Finset.sum_comm
        _ = ∑ r ∈ range (k + 1),
              (∑ j ∈ range k, a j * ((if r = j + 1 then 1 else 0) + stepCoeff j r)) *
                (D^[r] const1) μ := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_mul]
    rw [hterm, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring

/-! ### 6. Main theorem assembly -/

private theorem h1_proved : OMA.R_mo_444983_R1.H1 := by
  change (∀ μ, 0 < g μ μ.cells.card ∧ ∀ k, μ.cells.card < k → g μ k = 0) ∧
    ∃ A : ℕ → ℕ → ℕ, ∀ μ k, ext μ k = g μ k + ∑ j ∈ range k, A k j * g μ j
  refine ⟨fun μ => ⟨g_pos_card μ.cells.card μ rfl, fun k hk => g_eq_zero_of_lt hk⟩, ?_⟩
  refine ⟨fun k => Classical.choose (exists_row k), fun μ k => ?_⟩
  rw [ext_eq_U_iter, g_eq_D_iter]
  have h := Classical.choose_spec (exists_row k) μ
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [g_eq_D_iter]

end MO444983H1

theorem OMA.solution : OMA.R_mo_444983_R1.H1 :=
  MO444983H1.h1_proved
