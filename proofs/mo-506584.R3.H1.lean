import OMAReductions.R_mo_506584_R3

namespace MO506584R3H1

open scoped BigOperators
open OMA.S_mo_506584 (row)

/-! ### Section 1: Covers on vectors and lists -/

private def IsVecCover {m : ℕ} (f : Fin m → ℕ) (r : ℕ)
    (mark : Fin m → Option (Fin r)) : Prop :=
  ∀ (i j : Fin m) (t : Fin r),
    i < j → mark i = some t → mark j = some t → f i ≤ f j

private def coveredCard {m r : ℕ} (mark : Fin m → Option (Fin r)) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => (mark i).isSome = true)).card

private def listVec (L : List ℕ) : Fin L.length → ℕ :=
  fun i => L[i.val]

private def IsListCover (L : List ℕ) (r : ℕ)
    (mark : Fin L.length → Option (Fin r)) : Prop :=
  IsVecCover (listVec L) r mark

private def CoverBound (L : List ℕ) (r B : ℕ) : Prop :=
  (∀ mark, IsListCover L r mark → coveredCard mark ≤ B) ∧
  ∃ mark, IsListCover L r mark ∧ coveredCard mark = B

private def SameCovers (L1 L2 : List ℕ) : Prop :=
  ∀ (r k : ℕ),
    (∃ mark, IsListCover L1 r mark ∧ coveredCard mark = k) ↔
    (∃ mark, IsListCover L2 r mark ∧ coveredCard mark = k)

private lemma coverBound_of_sameCovers {L1 L2 : List ℕ} {r B : ℕ}
    (hs : SameCovers L1 L2) (hb : CoverBound L2 r B) : CoverBound L1 r B := by
  constructor
  · intro mark hmark
    rcases (hs r (coveredCard mark)).mp ⟨mark, hmark, rfl⟩ with ⟨mark2, hmark2, hcard⟩
    rw [← hcard]
    exact hb.1 mark2 hmark2
  · rcases hb.2 with ⟨mark2, hmark2, hcard⟩
    exact (hs r B).mpr ⟨mark2, hmark2, hcard⟩

private lemma coveredCard_eq_of_equiv {m r : ℕ}
    {mark1 mark2 : Fin m → Option (Fin r)} (σ : Fin m ≃ Fin m)
    (h : ∀ i, (mark2 (σ i)).isSome = (mark1 i).isSome) :
    coveredCard mark2 = coveredCard mark1 := by
  unfold coveredCard
  symm
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [h i, hi]
  · intro i1 _ i2 _ heq
    exact σ.injective heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj' := h (σ.symm j)
    rw [σ.apply_symm_apply] at hj'
    rw [← hj', hj]

private lemma coveredCard_eq_of_cast {m1 m2 r : ℕ} (h : m1 = m2)
    (mark : Fin m1 → Option (Fin r)) :
    coveredCard (fun i : Fin m2 => mark (i.cast h.symm)) = coveredCard mark := by
  subst h
  rfl

private def swapColor {r : ℕ} (t s : Fin r) : Option (Fin r) → Option (Fin r)
  | none => none
  | some c => if c = t then some s else if c = s then some t else some c

private lemma swapColor_isSome {r : ℕ} (t s : Fin r) (o : Option (Fin r)) :
    (swapColor t s o).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some c =>
      dsimp [swapColor]
      split_ifs <;> rfl

private lemma swapColor_eq_some_iff {r : ℕ} {t s : Fin r} (hts : s ≠ t)
    {o : Option (Fin r)} {q : Fin r} :
    swapColor t s o = some q ↔
      (q = t ∧ o = some s) ∨ (q = s ∧ o = some t) ∨ (q ≠ t ∧ q ≠ s ∧ o = some q) := by
  cases o with
  | none =>
      simp [swapColor]
  | some c =>
      dsimp only [swapColor]
      by_cases hct : c = t
      · subst hct
        rw [if_pos rfl]
        constructor
        · intro h
          have hsq : s = q := Option.some.inj h
          subst hsq
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rintro (⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨hne, _, h⟩)
          · exact False.elim (hts (Option.some.inj h).symm)
          · rfl
          · exact False.elim (hne (Option.some.inj h).symm)
      · rw [if_neg hct]
        by_cases hcs : c = s
        · subst hcs
          rw [if_pos rfl]
          constructor
          · intro h
            have htq : t = q := Option.some.inj h
            subst htq
            exact Or.inl ⟨rfl, rfl⟩
          · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨_, hne, h⟩)
            · rfl
            · exact False.elim (hts (Option.some.inj h))
            · exact False.elim (hne (Option.some.inj h).symm)
        · rw [if_neg hcs]
          constructor
          · intro h
            have hcq : c = q := Option.some.inj h
            subst hcq
            exact Or.inr (Or.inr ⟨hct, hcs, rfl⟩)
          · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, _, h⟩)
            · exact False.elim (hcs (Option.some.inj h))
            · exact False.elim (hct (Option.some.inj h))
            · exact h

/-! ### Section 2: Elementary Knuth steps preserve covers -/

private inductive KnuthEquiv : List ℕ → List ℕ → Prop
  | refl (L : List ℕ) : KnuthEquiv L L
  | symm {L1 L2 : List ℕ} : KnuthEquiv L1 L2 → KnuthEquiv L2 L1
  | trans {L1 L2 L3 : List ℕ} : KnuthEquiv L1 L2 → KnuthEquiv L2 L3 → KnuthEquiv L1 L3
  | k1 (u v : List ℕ) {x y z : ℕ} (hxy : x ≤ y) (hyz : y < z) :
      KnuthEquiv (u ++ [x, z, y] ++ v) (u ++ [z, x, y] ++ v)
  | k2 (u v : List ℕ) {x y z : ℕ} (hxy : x < y) (hyz : y ≤ z) :
      KnuthEquiv (u ++ [y, x, z] ++ v) (u ++ [y, z, x] ++ v)

private lemma knuthEquiv_append (u v : List ℕ) {L1 L2 : List ℕ} (h : KnuthEquiv L1 L2) :
    KnuthEquiv (u ++ L1 ++ v) (u ++ L2 ++ v) := by
  induction h with
  | refl _ => exact KnuthEquiv.refl _
  | symm _ ih => exact KnuthEquiv.symm ih
  | trans _ _ ih1 ih2 => exact KnuthEquiv.trans ih1 ih2
  | @k1 u' v' x y z hxy hyz =>
      have h1 : u ++ (u' ++ [x, z, y] ++ v') ++ v = (u ++ u') ++ [x, z, y] ++ (v' ++ v) := by
        simp [List.append_assoc]
      have h2 : u ++ (u' ++ [z, x, y] ++ v') ++ v = (u ++ u') ++ [z, x, y] ++ (v' ++ v) := by
        simp [List.append_assoc]
      rw [h1, h2]
      exact KnuthEquiv.k1 (u ++ u') (v' ++ v) hxy hyz
  | @k2 u' v' x y z hxy hyz =>
      have h1 : u ++ (u' ++ [y, x, z] ++ v') ++ v = (u ++ u') ++ [y, x, z] ++ (v' ++ v) := by
        simp [List.append_assoc]
      have h2 : u ++ (u' ++ [y, z, x] ++ v') ++ v = (u ++ u') ++ [y, z, x] ++ (v' ++ v) := by
        simp [List.append_assoc]
      rw [h1, h2]
      exact KnuthEquiv.k2 (u ++ u') (v' ++ v) hxy hyz

private lemma knuthEquiv_append_left (u : List ℕ) {L1 L2 : List ℕ} (h : KnuthEquiv L1 L2) :
    KnuthEquiv (u ++ L1) (u ++ L2) := by
  simpa using knuthEquiv_append u [] h

private lemma knuthEquiv_append_right (v : List ℕ) {L1 L2 : List ℕ} (h : KnuthEquiv L1 L2) :
    KnuthEquiv (L1 ++ v) (L2 ++ v) := by
  simpa using knuthEquiv_append [] v h

private lemma getElem_triple_0 (u v : List ℕ) (a b c : ℕ) :
    (u ++ [a, b, c] ++ v)[u.length]'(by simp) = a := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
  simp

private lemma getElem_triple_1 (u v : List ℕ) (a b c : ℕ) :
    (u ++ [a, b, c] ++ v)[u.length + 1]'(by simp) = b := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
  simp

private lemma getElem_triple_2 (u v : List ℕ) (a b c : ℕ) :
    (u ++ [a, b, c] ++ v)[u.length + 2]'(by simp) = c := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
  simp

private lemma getElem_triple_eq_outside (u v : List ℕ) (a1 b1 c1 a2 b2 c2 : ℕ)
    {i : ℕ} (hi1 : i < (u ++ [a1, b1, c1] ++ v).length)
    (hi2 : i < (u ++ [a2, b2, c2] ++ v).length)
    (hout : i < u.length ∨ u.length + 2 < i) :
    (u ++ [a1, b1, c1] ++ v)[i]'hi1 = (u ++ [a2, b2, c2] ++ v)[i]'hi2 := by
  rcases hout with hlt | hgt
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
        List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    congr 1
    simp

private lemma coverLift_swap_adj {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {pos : ℕ} (hpos : pos + 1 < m)
    (hf0 : f2 ⟨pos, by omega⟩ = f1 ⟨pos + 1, hpos⟩)
    (hf1 : f2 ⟨pos + 1, hpos⟩ = f1 ⟨pos, by omega⟩)
    (hfout : ∀ i : Fin m, i.val ≠ pos → i.val ≠ pos + 1 → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1)
    (hnot : ∀ t : Fin r,
      ¬ (mark1 ⟨pos, by omega⟩ = some t ∧ mark1 ⟨pos + 1, hpos⟩ = some t)) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  let p0 : Fin m := ⟨pos, by omega⟩
  let p1 : Fin m := ⟨pos + 1, hpos⟩
  have hp0v : p0.val = pos := rfl
  have hp1v : p1.val = pos + 1 := rfl
  let σ : Fin m ≃ Fin m := Equiv.swap p0 p1
  let mark2 : Fin m → Option (Fin r) := fun i => mark1 (σ i)
  have hf_eq : ∀ i : Fin m, f2 i = f1 (σ i) := by
    intro i
    by_cases h0 : i = p0
    · subst h0
      simp only [σ, Equiv.swap_apply_left]
      exact hf0
    · by_cases h1 : i = p1
      · subst h1
        simp only [σ, Equiv.swap_apply_right]
        exact hf1
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
        exact hfout i (fun hv => h0 (Fin.ext hv)) (fun hv => h1 (Fin.ext hv))
  refine ⟨mark2, ?_, ?_⟩
  · intro i j t hij hi hj
    rw [hf_eq i, hf_eq j]
    by_cases hp : i = p0 ∧ j = p1
    · rcases hp with ⟨rfl, rfl⟩
      simp only [mark2, σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hi hj
      exact False.elim (hnot t ⟨hj, hi⟩)
    · have hσlt : σ i < σ j := by
        have hijv : i.val < j.val := hij
        change (σ i).val < (σ j).val
        by_cases hi0 : i = p0
        · subst hi0
          have hj1 : j ≠ p1 := fun h => hp ⟨rfl, h⟩
          have hj0 : j ≠ p0 := ne_of_gt hij
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          have : j.val ≠ pos + 1 := fun hv => hj1 (Fin.ext hv)
          change pos + 1 < j.val
          omega
        · by_cases hi1 : i = p1
          · subst hi1
            have hj0 : j ≠ p0 := fun h => by subst h; omega
            have hj1 : j ≠ p1 := ne_of_gt hij
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
            change pos < j.val
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
            by_cases hj0 : j = p0
            · subst hj0
              rw [Equiv.swap_apply_left]
              change i.val < pos + 1
              omega
            · by_cases hj1 : j = p1
              · subst hj1
                rw [Equiv.swap_apply_right]
                have : i.val ≠ pos := fun hv => hi0 (Fin.ext hv)
                change i.val < pos
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
                exact hijv
      exact hcov (σ i) (σ j) t hσlt hi hj
  · refine coveredCard_eq_of_equiv σ (fun i => ?_)
    simp [mark2, σ]

private lemma coverLift_k1_fwd {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {p x y z : ℕ} (hp : p + 2 < m) (hxy : x ≤ y) (hyz : y < z)
    (h10 : f1 ⟨p, by omega⟩ = x) (h11 : f1 ⟨p + 1, by omega⟩ = z)
    (h12 : f1 ⟨p + 2, hp⟩ = y)
    (h20 : f2 ⟨p, by omega⟩ = z) (h21 : f2 ⟨p + 1, by omega⟩ = x)
    (h22 : f2 ⟨p + 2, hp⟩ = y)
    (hout : ∀ i : Fin m, i.val < p ∨ p + 2 < i.val → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  let p0 : Fin m := ⟨p, by omega⟩
  let p1 : Fin m := ⟨p + 1, by omega⟩
  let p2 : Fin m := ⟨p + 2, hp⟩
  have hp0v : p0.val = p := rfl
  have hp1v : p1.val = p + 1 := rfl
  have hp2v : p2.val = p + 2 := rfl
  have hp01 : p0 ≠ p1 := fun h => by have := congr_arg Fin.val h; omega
  have hp02 : p0 ≠ p2 := fun h => by have := congr_arg Fin.val h; omega
  have hp12 : p1 ≠ p2 := fun h => by have := congr_arg Fin.val h; omega
  by_cases hsame : ∃ t : Fin r, mark1 p0 = some t ∧ mark1 p1 = some t
  · rcases hsame with ⟨t, ht0, ht1⟩
    have hc_ne_t : mark1 p2 ≠ some t := by
      intro ht2
      have hle := hcov p1 p2 t (by change p + 1 < p + 2; omega) ht1 ht2
      rw [h11, h12] at hle
      omega
    cases hmp2 : mark1 p2 with
    | none =>
        let mark2 : Fin m → Option (Fin r) := fun i =>
          if i = p0 then none
          else if i = p1 then some t
          else if i = p2 then some t
          else mark1 i
        refine ⟨mark2, ?_, ?_⟩
        · intro i j q hij hi hj
          by_cases hqt : q = t
          · subst hqt
            have hbnd_lt : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ x := by
              intro k hkp hk
              have hk0 : k ≠ p0 := fun h => by subst h; omega
              have hk1 : k ≠ p1 := fun h => by subst h; omega
              have hk2 : k ≠ p2 := fun h => by subst h; omega
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              rw [hout k (Or.inl hkp), ← h10]
              exact hcov k p0 q hkp hk ht0
            have hbnd_gt : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → z ≤ f2 k := by
              intro k hkp hk
              have hk0 : k ≠ p0 := fun h => by subst h; omega
              have hk1 : k ≠ p1 := fun h => by subst h; omega
              have hk2 : k ≠ p2 := fun h => by subst h; omega
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              rw [hout k (Or.inr hkp), ← h11]
              exact hcov p1 k q (by change p + 1 < k.val; omega) ht1 hk
            have hi0 : i ≠ p0 := by
              intro h; subst h; simp [mark2] at hi
            have hj0 : j ≠ p0 := by
              intro h; subst h; simp [mark2] at hj
            by_cases hip : i.val < p
            · have hix := hbnd_lt i hip hi
              by_cases hjp : j.val < p
              · have hj1 : j ≠ p1 := fun h => by subst h; omega
                have hj2 : j ≠ p2 := fun h => by subst h; omega
                have hi1 : i ≠ p1 := fun h => by subst h; omega
                have hi2 : i ≠ p2 := fun h => by subst h; omega
                simp only [mark2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at hi hj
                rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                exact hcov i j q hij hi hj
              · by_cases hj1 : j = p1
                · subst hj1; rw [h21]; exact hix
                · by_cases hj2 : j = p2
                  · subst hj2; rw [h22]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjz := hbnd_gt j hjgt hj
                    omega
            · by_cases hi1 : i = p1
              · subst hi1
                rw [h21]
                by_cases hj2 : j = p2
                · subst hj2; rw [h22]; exact hxy
                · have hjgt : p + 2 < j.val := by
                    have : j.val > p + 1 := hij
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  have hjz := hbnd_gt j hjgt hj
                  omega
              · by_cases hi2 : i = p2
                · subst hi2
                  rw [h22]
                  have hjgt : p + 2 < j.val := hij
                  have hjz := hbnd_gt j hjgt hj
                  omega
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  have hj1 : j ≠ p1 := fun h => by subst h; omega
                  have hj2 : j ≠ p2 := fun h => by subst h; omega
                  simp only [mark2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at hi hj
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j q hij hi hj
          · have hnot_triple : ∀ k : Fin m, mark2 k = some q →
                (k.val < p ∨ p + 2 < k.val) ∧ mark1 k = some q := by
              intro k hk
              have hk0 : k ≠ p0 := fun h => by subst h; simp [mark2] at hk
              have hk1 : k ≠ p1 := fun h => by subst h; simp [mark2, show p1 ≠ p0 by intro h; have := congr_arg Fin.val h; simp [p0, p1] at this] at hk; exact hqt hk.symm
              have hk2 : k ≠ p2 := fun h => by
                subst h
                have h20' : p2 ≠ p0 := by intro h; have := congr_arg Fin.val h; simp [p0, p2] at this
                have h21' : p2 ≠ p1 := by intro h; have := congr_arg Fin.val h; simp [p1, p2] at this
                simp [mark2, h20', h21'] at hk
                exact hqt hk.symm
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              refine ⟨?_, hk⟩
              have : k.val ≠ p := fun hv => hk0 (Fin.ext hv)
              have : k.val ≠ p + 1 := fun hv => hk1 (Fin.ext hv)
              have : k.val ≠ p + 2 := fun hv => hk2 (Fin.ext hv)
              omega
            rcases hnot_triple i hi with ⟨hiout, hi1⟩
            rcases hnot_triple j hj with ⟨hjout, hj1⟩
            rw [hout i hiout, hout j hjout]
            exact hcov i j q hij hi1 hj1
        · refine coveredCard_eq_of_equiv (Equiv.swap p0 p2) (fun i => ?_)
          by_cases hi0 : i = p0
          · subst hi0
            simp [mark2, hp02.symm, hp12.symm, ht0]
          · by_cases hi2 : i = p2
            · subst hi2
              simp [mark2, hmp2]
            · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi2]
              by_cases hi1 : i = p1
              · subst hi1
                simp [mark2, hp01.symm, ht1]
              · simp [mark2, hi0, hi1, hi2]
    | some s =>
        have hst : s ≠ t := fun h => hc_ne_t (h ▸ hmp2)
        let mark2 : Fin m → Option (Fin r) := fun i =>
          if i.val < p then mark1 i
          else if i = p0 then some s
          else if i = p1 then some t
          else if i = p2 then some t
          else swapColor t s (mark1 i)
        refine ⟨mark2, ?_, ?_⟩
        · intro i j q hij hi hj
          have hbef : ∀ k : Fin m, k.val < p → mark2 k = mark1 k := fun k hk => by
            simp [mark2, hk]
          have haft : ∀ k : Fin m, p + 2 < k.val → mark2 k = swapColor t s (mark1 k) := by
            intro k hk
            have hklt : ¬ k.val < p := by omega
            have hk0 : k ≠ p0 := fun h => by subst h; omega
            have hk1 : k ≠ p1 := fun h => by subst h; omega
            have hk2 : k ≠ p2 := fun h => by subst h; omega
            simp [mark2, hklt, hk0, hk1, hk2]
          have hm0 : mark2 p0 = some s := by simp [mark2, p0]
          have hm1 : mark2 p1 = some t := by
            have h1lt : ¬ p1.val < p := by simp [p1]
            simp [mark2, h1lt, hp01.symm]
          have hm2 : mark2 p2 = some t := by
            have h2lt : ¬ p2.val < p := by simp [p2]
            simp [mark2, h2lt, hp02.symm, hp12.symm]
          by_cases hqt : q = t
          · subst hqt
            have hi0 : i ≠ p0 := fun h => by subst h; rw [hm0] at hi; exact hst (Option.some.inj hi)
            have hj0 : j ≠ p0 := fun h => by subst h; rw [hm0] at hj; exact hst (Option.some.inj hj)
            have hlt_x : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ x := by
              intro k hk hmk
              rw [hbef k hk] at hmk
              rw [hout k (Or.inl hk), ← h10]
              exact hcov k p0 q hk hmk ht0
            have hgt_y : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → y ≤ f2 k ∧ mark1 k = some s := by
              intro k hk hmk
              rw [haft k hk, swapColor_eq_some_iff hst] at hmk
              rcases hmk with ⟨_, hms⟩ | ⟨heq, _⟩ | ⟨hne, _, _⟩
              · refine ⟨?_, hms⟩
                rw [hout k (Or.inr hk), ← h12]
                exact hcov p2 k s hk hmp2 hms
              · exact False.elim (hst heq.symm)
              · exact False.elim (hne rfl)
            by_cases hip : i.val < p
            · have hix := hlt_x i hip hi
              by_cases hjp : j.val < p
              · rw [hbef i hip] at hi
                rw [hbef j hjp] at hj
                rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                exact hcov i j q hij hi hj
              · by_cases hj1 : j = p1
                · subst hj1; rw [h21]; exact hix
                · by_cases hj2 : j = p2
                  · subst hj2; rw [h22]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjy := (hgt_y j hjgt hj).1
                    omega
            · by_cases hi1 : i = p1
              · subst hi1; rw [h21]
                by_cases hj2 : j = p2
                · subst hj2; rw [h22]; exact hxy
                · have hjgt : p + 2 < j.val := by
                    have : j.val > p + 1 := hij
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  have hjy := (hgt_y j hjgt hj).1
                  omega
              · by_cases hi2 : i = p2
                · subst hi2; rw [h22]
                  have hjgt : p + 2 < j.val := hij
                  exact (hgt_y j hjgt hj).1
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j s hij (hgt_y i higt hi).2 (hgt_y j hjgt hj).2
          · by_cases hqs : q = s
            · subst hqs
              have hi1 : i ≠ p1 := fun h => by subst h; rw [hm1] at hi; exact hqt (Option.some.inj hi).symm
              have hi2 : i ≠ p2 := fun h => by subst h; rw [hm2] at hi; exact hqt (Option.some.inj hi).symm
              have hj1 : j ≠ p1 := fun h => by subst h; rw [hm1] at hj; exact hqt (Option.some.inj hj).symm
              have hj2 : j ≠ p2 := fun h => by subst h; rw [hm2] at hj; exact hqt (Option.some.inj hj).symm
              have hlt_y : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ y := by
                intro k hk hmk
                rw [hbef k hk] at hmk
                rw [hout k (Or.inl hk), ← h12]
                exact hcov k p2 q (by change k.val < p + 2; omega) hmk hmp2
              have hgt_z : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → z ≤ f2 k ∧ mark1 k = some t := by
                intro k hk hmk
                rw [haft k hk, swapColor_eq_some_iff hst] at hmk
                rcases hmk with ⟨heq, _⟩ | ⟨_, hmt⟩ | ⟨_, hne, _⟩
                · exact False.elim (hst heq)
                · refine ⟨?_, hmt⟩
                  rw [hout k (Or.inr hk), ← h11]
                  exact hcov p1 k t (by change p + 1 < k.val; omega) ht1 hmt
                · exact False.elim (hne rfl)
              by_cases hip : i.val < p
              · have hiy := hlt_y i hip hi
                by_cases hjp : j.val < p
                · rw [hbef i hip] at hi
                  rw [hbef j hjp] at hj
                  rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                  exact hcov i j q hij hi hj
                · by_cases hj0 : j = p0
                  · subst hj0; rw [h20]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjz := (hgt_z j hjgt hj).1
                    omega
              · by_cases hi0 : i = p0
                · subst hi0; rw [h20]
                  have hjgt : p + 2 < j.val := by
                    have : j.val > p := hij
                    have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  exact (hgt_z j hjgt hj).1
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j t hij (hgt_z i higt hi).2 (hgt_z j hjgt hj).2
            · have hother : ∀ k : Fin m, mark2 k = some q →
                  (k.val < p ∨ p + 2 < k.val) ∧ mark1 k = some q := by
                intro k hk
                by_cases hkp : k.val < p
                · rw [hbef k hkp] at hk
                  exact ⟨Or.inl hkp, hk⟩
                · have hk0 : k ≠ p0 := fun h => by subst h; rw [hm0] at hk; exact hqs (Option.some.inj hk).symm
                  have hk1 : k ≠ p1 := fun h => by subst h; rw [hm1] at hk; exact hqt (Option.some.inj hk).symm
                  have hk2 : k ≠ p2 := fun h => by subst h; rw [hm2] at hk; exact hqt (Option.some.inj hk).symm
                  have hkgt : p + 2 < k.val := by
                    have : k.val ≠ p := fun hv => hk0 (Fin.ext hv)
                    have : k.val ≠ p + 1 := fun hv => hk1 (Fin.ext hv)
                    have : k.val ≠ p + 2 := fun hv => hk2 (Fin.ext hv)
                    omega
                  rw [haft k hkgt, swapColor_eq_some_iff hst] at hk
                  rcases hk with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, hmq⟩
                  · exact False.elim (hqt heq)
                  · exact False.elim (hqs heq)
                  · exact ⟨Or.inr hkgt, hmq⟩
              rcases hother i hi with ⟨hiout, hi1⟩
              rcases hother j hj with ⟨hjout, hj1⟩
              rw [hout i hiout, hout j hjout]
              exact hcov i j q hij hi1 hj1
        · refine coveredCard_eq_of_equiv (Equiv.refl (Fin m)) (fun i => ?_)
          simp only [Equiv.refl_apply]
          by_cases hip : i.val < p
          · simp [mark2, hip]
          · by_cases hi0 : i = p0
            · subst hi0; simp [mark2, p0, ht0]
            · by_cases hi1 : i = p1
              · subst hi1; simp [mark2, hip, hp01.symm, ht1]
              · by_cases hi2 : i = p2
                · subst hi2; simp [mark2, hip, hp02.symm, hp12.symm, hmp2]
                · simp [mark2, hip, hi0, hi1, hi2, swapColor_isSome]
  · refine coverLift_swap_adj (pos := p) (by omega) ?_ ?_ ?_ hcov (fun t h => hsame ⟨t, h⟩)
    · rw [h20, h11]
    · rw [h21, h10]
    · intro i hi0 hi1
      by_cases hi2 : i = p2
      · subst hi2; rw [h22, h12]
      · have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
        exact hout i (by omega)

private lemma coverLift_k1_bwd {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {p x y z : ℕ} (hp : p + 2 < m) (hxy : x ≤ y) (hyz : y < z)
    (h10 : f1 ⟨p, by omega⟩ = z) (h11 : f1 ⟨p + 1, by omega⟩ = x)
    (h12 : f1 ⟨p + 2, hp⟩ = y)
    (h20 : f2 ⟨p, by omega⟩ = x) (h21 : f2 ⟨p + 1, by omega⟩ = z)
    (h22 : f2 ⟨p + 2, hp⟩ = y)
    (hout : ∀ i : Fin m, i.val < p ∨ p + 2 < i.val → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  refine coverLift_swap_adj (pos := p) (by omega) ?_ ?_ ?_ hcov ?_
  · rw [h20, h11]
  · rw [h21, h10]
  · intro i hi0 hi1
    by_cases hi2 : i = ⟨p + 2, hp⟩
    · subst hi2; rw [h22, h12]
    · have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
      exact hout i (by omega)
  · intro t ⟨h0, h1⟩
    have hle := hcov ⟨p, by omega⟩ ⟨p + 1, by omega⟩ t (by change p < p + 1; omega) h0 h1
    rw [h10, h11] at hle
    omega

private lemma coverLift_k2_fwd {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {p x y z : ℕ} (hp : p + 2 < m) (hxy : x < y) (hyz : y ≤ z)
    (h10 : f1 ⟨p, by omega⟩ = y) (h11 : f1 ⟨p + 1, by omega⟩ = x)
    (h12 : f1 ⟨p + 2, hp⟩ = z)
    (h20 : f2 ⟨p, by omega⟩ = y) (h21 : f2 ⟨p + 1, by omega⟩ = z)
    (h22 : f2 ⟨p + 2, hp⟩ = x)
    (hout : ∀ i : Fin m, i.val < p ∨ p + 2 < i.val → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  let p0 : Fin m := ⟨p, by omega⟩
  let p1 : Fin m := ⟨p + 1, by omega⟩
  let p2 : Fin m := ⟨p + 2, hp⟩
  have hp0v : p0.val = p := rfl
  have hp1v : p1.val = p + 1 := rfl
  have hp2v : p2.val = p + 2 := rfl
  have hp01 : p0 ≠ p1 := fun h => by have := congr_arg Fin.val h; omega
  have hp02 : p0 ≠ p2 := fun h => by have := congr_arg Fin.val h; omega
  have hp12 : p1 ≠ p2 := fun h => by have := congr_arg Fin.val h; omega
  by_cases hsame : ∃ t : Fin r, mark1 p1 = some t ∧ mark1 p2 = some t
  · rcases hsame with ⟨t, ht1, ht2⟩
    have ha_ne_t : mark1 p0 ≠ some t := by
      intro ht0
      have hle := hcov p0 p1 t (by change p < p + 1; omega) ht0 ht1
      rw [h10, h11] at hle
      omega
    cases hmp0 : mark1 p0 with
    | none =>
        let mark2 : Fin m → Option (Fin r) := fun i =>
          if i = p0 then some t
          else if i = p1 then some t
          else if i = p2 then none
          else mark1 i
        refine ⟨mark2, ?_, ?_⟩
        · intro i j q hij hi hj
          by_cases hqt : q = t
          · subst hqt
            have hbnd_lt : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ x := by
              intro k hkp hk
              have hk0 : k ≠ p0 := fun h => by subst h; omega
              have hk1 : k ≠ p1 := fun h => by subst h; omega
              have hk2 : k ≠ p2 := fun h => by subst h; omega
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              rw [hout k (Or.inl hkp), ← h11]
              exact hcov k p1 q (by change k.val < p + 1; omega) hk ht1
            have hbnd_gt : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → z ≤ f2 k := by
              intro k hkp hk
              have hk0 : k ≠ p0 := fun h => by subst h; omega
              have hk1 : k ≠ p1 := fun h => by subst h; omega
              have hk2 : k ≠ p2 := fun h => by subst h; omega
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              rw [hout k (Or.inr hkp), ← h12]
              exact hcov p2 k q hkp ht2 hk
            have hi2 : i ≠ p2 := by
              intro h; subst h; simp [mark2, hp02.symm, hp12.symm] at hi
            have hj2 : j ≠ p2 := by
              intro h; subst h; simp [mark2, hp02.symm, hp12.symm] at hj
            by_cases hip : i.val < p
            · have hix := hbnd_lt i hip hi
              by_cases hjp : j.val < p
              · have hj0 : j ≠ p0 := fun h => by subst h; omega
                have hj1 : j ≠ p1 := fun h => by subst h; omega
                have hi0 : i ≠ p0 := fun h => by subst h; omega
                have hi1 : i ≠ p1 := fun h => by subst h; omega
                simp only [mark2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at hi hj
                rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                exact hcov i j q hij hi hj
              · by_cases hj0 : j = p0
                · subst hj0; rw [h20]; omega
                · by_cases hj1 : j = p1
                  · subst hj1; rw [h21]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjz := hbnd_gt j hjgt hj
                    omega
            · by_cases hi0 : i = p0
              · subst hi0; rw [h20]
                by_cases hj1 : j = p1
                · subst hj1; rw [h21]; exact hyz
                · have hjgt : p + 2 < j.val := by
                    have : j.val > p := hij
                    have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  have hjz := hbnd_gt j hjgt hj
                  omega
              · by_cases hi1 : i = p1
                · subst hi1; rw [h21]
                  have hjgt : p + 2 < j.val := by
                    have : j.val > p + 1 := hij
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  exact hbnd_gt j hjgt hj
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  have hj0 : j ≠ p0 := fun h => by subst h; omega
                  have hj1 : j ≠ p1 := fun h => by subst h; omega
                  simp only [mark2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at hi hj
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j q hij hi hj
          · have hnot_triple : ∀ k : Fin m, mark2 k = some q →
                (k.val < p ∨ p + 2 < k.val) ∧ mark1 k = some q := by
              intro k hk
              have hk0 : k ≠ p0 := fun h => by subst h; simp [mark2] at hk; exact hqt hk.symm
              have hk1 : k ≠ p1 := fun h => by subst h; simp [mark2, hp01.symm] at hk; exact hqt hk.symm
              have hk2 : k ≠ p2 := fun h => by subst h; simp [mark2, hp02.symm, hp12.symm] at hk
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              refine ⟨?_, hk⟩
              have : k.val ≠ p := fun hv => hk0 (Fin.ext hv)
              have : k.val ≠ p + 1 := fun hv => hk1 (Fin.ext hv)
              have : k.val ≠ p + 2 := fun hv => hk2 (Fin.ext hv)
              omega
            rcases hnot_triple i hi with ⟨hiout, hi1⟩
            rcases hnot_triple j hj with ⟨hjout, hj1⟩
            rw [hout i hiout, hout j hjout]
            exact hcov i j q hij hi1 hj1
        · refine coveredCard_eq_of_equiv (Equiv.swap p0 p2) (fun i => ?_)
          by_cases hi0 : i = p0
          · subst hi0; simp [mark2, hp02.symm, hp12.symm, hmp0]
          · by_cases hi2 : i = p2
            · subst hi2; simp [mark2, ht2]
            · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi2]
              by_cases hi1 : i = p1
              · subst hi1; simp [mark2, hp01.symm, ht1]
              · simp [mark2, hi0, hi1, hi2]
    | some s =>
        have hst : s ≠ t := fun h => ha_ne_t (h ▸ hmp0)
        let mark2 : Fin m → Option (Fin r) := fun i =>
          if i.val < p then swapColor t s (mark1 i)
          else if i = p0 then some t
          else if i = p1 then some t
          else if i = p2 then some s
          else mark1 i
        refine ⟨mark2, ?_, ?_⟩
        · intro i j q hij hi hj
          have hbef : ∀ k : Fin m, k.val < p → mark2 k = swapColor t s (mark1 k) := fun k hk => by
            simp [mark2, hk]
          have haft : ∀ k : Fin m, p + 2 < k.val → mark2 k = mark1 k := by
            intro k hk
            have hklt : ¬ k.val < p := by omega
            have hk0 : k ≠ p0 := fun h => by subst h; omega
            have hk1 : k ≠ p1 := fun h => by subst h; omega
            have hk2 : k ≠ p2 := fun h => by subst h; omega
            simp [mark2, hklt, hk0, hk1, hk2]
          have hm0 : mark2 p0 = some t := by simp [mark2, p0]
          have hm1 : mark2 p1 = some t := by
            have h1lt : ¬ p1.val < p := by simp [p1]
            simp [mark2, h1lt, hp01.symm]
          have hm2 : mark2 p2 = some s := by
            have h2lt : ¬ p2.val < p := by simp [p2]
            simp [mark2, h2lt, hp02.symm, hp12.symm]
          by_cases hqt : q = t
          · subst hqt
            have hi2 : i ≠ p2 := fun h => by subst h; rw [hm2] at hi; exact hst (Option.some.inj hi)
            have hj2 : j ≠ p2 := fun h => by subst h; rw [hm2] at hj; exact hst (Option.some.inj hj)
            have hlt_y : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ y ∧ mark1 k = some s := by
              intro k hk hmk
              rw [hbef k hk, swapColor_eq_some_iff hst] at hmk
              rcases hmk with ⟨_, hms⟩ | ⟨heq, _⟩ | ⟨hne, _, _⟩
              · refine ⟨?_, hms⟩
                rw [hout k (Or.inl hk), ← h10]
                exact hcov k p0 s hk hms hmp0
              · exact False.elim (hst heq.symm)
              · exact False.elim (hne rfl)
            have hgt_z : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → z ≤ f2 k := by
              intro k hk hmk
              rw [haft k hk] at hmk
              rw [hout k (Or.inr hk), ← h12]
              exact hcov p2 k q hk ht2 hmk
            by_cases hip : i.val < p
            · have hiy := hlt_y i hip hi
              by_cases hjp : j.val < p
              · have hjy := hlt_y j hjp hj
                rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                exact hcov i j s hij hiy.2 hjy.2
              · by_cases hj0 : j = p0
                · subst hj0; rw [h20]; exact hiy.1
                · by_cases hj1 : j = p1
                  · subst hj1; rw [h21]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjz := hgt_z j hjgt hj
                    omega
            · by_cases hi0 : i = p0
              · subst hi0; rw [h20]
                by_cases hj1 : j = p1
                · subst hj1; rw [h21]; exact hyz
                · have hjgt : p + 2 < j.val := by
                    have : j.val > p := hij
                    have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  have hjz := hgt_z j hjgt hj
                  omega
              · by_cases hi1 : i = p1
                · subst hi1; rw [h21]
                  have hjgt : p + 2 < j.val := by
                    have : j.val > p + 1 := hij
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  exact hgt_z j hjgt hj
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  rw [haft i higt] at hi
                  rw [haft j hjgt] at hj
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j q hij hi hj
          · by_cases hqs : q = s
            · subst hqs
              have hi0 : i ≠ p0 := fun h => by subst h; rw [hm0] at hi; exact hqt (Option.some.inj hi).symm
              have hi1 : i ≠ p1 := fun h => by subst h; rw [hm1] at hi; exact hqt (Option.some.inj hi).symm
              have hj0 : j ≠ p0 := fun h => by subst h; rw [hm0] at hj; exact hqt (Option.some.inj hj).symm
              have hj1 : j ≠ p1 := fun h => by subst h; rw [hm1] at hj; exact hqt (Option.some.inj hj).symm
              have hlt_x : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ x ∧ mark1 k = some t := by
                intro k hk hmk
                rw [hbef k hk, swapColor_eq_some_iff hst] at hmk
                rcases hmk with ⟨heq, _⟩ | ⟨_, hmt⟩ | ⟨_, hne, _⟩
                · exact False.elim (hst heq)
                · refine ⟨?_, hmt⟩
                  rw [hout k (Or.inl hk), ← h11]
                  exact hcov k p1 t (by change k.val < p + 1; omega) hmt ht1
                · exact False.elim (hne rfl)
              have hgt_y : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → y ≤ f2 k := by
                intro k hk hmk
                rw [haft k hk] at hmk
                rw [hout k (Or.inr hk), ← h10]
                exact hcov p0 k q (by change p < k.val; omega) hmp0 hmk
              by_cases hip : i.val < p
              · have hix := hlt_x i hip hi
                by_cases hjp : j.val < p
                · have hjx := hlt_x j hjp hj
                  rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                  exact hcov i j t hij hix.2 hjx.2
                · by_cases hj2 : j = p2
                  · subst hj2; rw [h22]; exact hix.1
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjy := hgt_y j hjgt hj
                    omega
              · by_cases hi2 : i = p2
                · subst hi2; rw [h22]
                  have hjgt : p + 2 < j.val := hij
                  have hjy := hgt_y j hjgt hj
                  omega
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  rw [haft i higt] at hi
                  rw [haft j hjgt] at hj
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j q hij hi hj
            · have hother : ∀ k : Fin m, mark2 k = some q →
                  (k.val < p ∨ p + 2 < k.val) ∧ mark1 k = some q := by
                intro k hk
                by_cases hkp : k.val < p
                · rw [hbef k hkp, swapColor_eq_some_iff hst] at hk
                  rcases hk with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, hmq⟩
                  · exact False.elim (hqt heq)
                  · exact False.elim (hqs heq)
                  · exact ⟨Or.inl hkp, hmq⟩
                · have hk0 : k ≠ p0 := fun h => by subst h; rw [hm0] at hk; exact hqt (Option.some.inj hk).symm
                  have hk1 : k ≠ p1 := fun h => by subst h; rw [hm1] at hk; exact hqt (Option.some.inj hk).symm
                  have hk2 : k ≠ p2 := fun h => by subst h; rw [hm2] at hk; exact hqs (Option.some.inj hk).symm
                  have hkgt : p + 2 < k.val := by
                    have : k.val ≠ p := fun hv => hk0 (Fin.ext hv)
                    have : k.val ≠ p + 1 := fun hv => hk1 (Fin.ext hv)
                    have : k.val ≠ p + 2 := fun hv => hk2 (Fin.ext hv)
                    omega
                  rw [haft k hkgt] at hk
                  exact ⟨Or.inr hkgt, hk⟩
              rcases hother i hi with ⟨hiout, hi1⟩
              rcases hother j hj with ⟨hjout, hj1⟩
              rw [hout i hiout, hout j hjout]
              exact hcov i j q hij hi1 hj1
        · refine coveredCard_eq_of_equiv (Equiv.refl (Fin m)) (fun i => ?_)
          simp only [Equiv.refl_apply]
          by_cases hip : i.val < p
          · simp [mark2, hip, swapColor_isSome]
          · by_cases hi0 : i = p0
            · subst hi0; simp [mark2, p0, hmp0]
            · by_cases hi1 : i = p1
              · subst hi1; simp [mark2, hip, hp01.symm, ht1]
              · by_cases hi2 : i = p2
                · subst hi2; simp [mark2, hip, hp02.symm, hp12.symm, ht2]
                · simp [mark2, hip, hi0, hi1, hi2]
  · refine coverLift_swap_adj (pos := p + 1) hp ?_ ?_ ?_ hcov (fun t h => hsame ⟨t, h⟩)
    · rw [h21, h12]
    · rw [h22, h11]
    · intro i hi1 hi2
      by_cases hi0 : i = p0
      · subst hi0; rw [h20, h10]
      · have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
        exact hout i (by omega)

private lemma coverLift_k2_bwd {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {p x y z : ℕ} (hp : p + 2 < m) (hxy : x < y) (hyz : y ≤ z)
    (h10 : f1 ⟨p, by omega⟩ = y) (h11 : f1 ⟨p + 1, by omega⟩ = z)
    (h12 : f1 ⟨p + 2, hp⟩ = x)
    (h20 : f2 ⟨p, by omega⟩ = y) (h21 : f2 ⟨p + 1, by omega⟩ = x)
    (h22 : f2 ⟨p + 2, hp⟩ = z)
    (hout : ∀ i : Fin m, i.val < p ∨ p + 2 < i.val → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  refine coverLift_swap_adj (pos := p + 1) hp ?_ ?_ ?_ hcov ?_
  · rw [h21, h12]
  · rw [h22, h11]
  · intro i hi1 hi2
    by_cases hi0 : i = ⟨p, by omega⟩
    · subst hi0; rw [h20, h10]
    · have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
      exact hout i (by omega)
  · intro t ⟨h1, h2⟩
    have hle := hcov ⟨p + 1, by omega⟩ ⟨p + 2, hp⟩ t (by change p + 1 < p + 2; omega) h1 h2
    rw [h11, h12] at hle
    omega

private lemma sameCovers_of_vecLift {L1 L2 : List ℕ} (hlen : L1.length = L2.length)
    (hfwd : ∀ (r : ℕ) (mark1 : Fin L1.length → Option (Fin r)),
      IsVecCover (listVec L1) r mark1 →
      ∃ mark2 : Fin L1.length → Option (Fin r),
        IsVecCover (fun i => L2[i.val]'(hlen ▸ i.isLt)) r mark2 ∧
        coveredCard mark2 = coveredCard mark1)
    (hbwd : ∀ (r : ℕ) (mark1 : Fin L2.length → Option (Fin r)),
      IsVecCover (listVec L2) r mark1 →
      ∃ mark2 : Fin L2.length → Option (Fin r),
        IsVecCover (fun i => L1[i.val]'(hlen.symm ▸ i.isLt)) r mark2 ∧
        coveredCard mark2 = coveredCard mark1) :
    SameCovers L1 L2 := by
  intro r k
  constructor
  · rintro ⟨mark1, hmark1, hcard⟩
    rcases hfwd r mark1 hmark1 with ⟨mark2, hmark2, hcard2⟩
    refine ⟨fun i => mark2 (i.cast hlen.symm), ?_, ?_⟩
    · intro i j t hij hi hj
      exact hmark2 (i.cast hlen.symm) (j.cast hlen.symm) t hij hi hj
    · rw [coveredCard_eq_of_cast hlen mark2, hcard2, hcard]
  · rintro ⟨mark1, hmark1, hcard⟩
    rcases hbwd r mark1 hmark1 with ⟨mark2, hmark2, hcard2⟩
    refine ⟨fun i => mark2 (i.cast hlen), ?_, ?_⟩
    · intro i j t hij hi hj
      exact hmark2 (i.cast hlen) (j.cast hlen) t hij hi hj
    · rw [coveredCard_eq_of_cast hlen.symm mark2, hcard2, hcard]

private lemma sameCovers_of_knuthEquiv {L1 L2 : List ℕ} (h : KnuthEquiv L1 L2) :
    SameCovers L1 L2 := by
  induction h with
  | refl _ =>
      intro r k; exact Iff.rfl
  | symm _ ih =>
      intro r k; exact (ih r k).symm
  | trans _ _ ih1 ih2 =>
      intro r k; exact (ih1 r k).trans (ih2 r k)
  | @k1 u v x y z hxy hyz =>
      have hlen : (u ++ [x, z, y] ++ v).length = (u ++ [z, x, y] ++ v).length := by simp
      refine sameCovers_of_vecLift hlen ?_ ?_
      · intro r mark1 hmark1
        exact coverLift_k1_fwd (p := u.length) (by simp) hxy hyz
          (getElem_triple_0 u v x z y) (getElem_triple_1 u v x z y) (getElem_triple_2 u v x z y)
          (getElem_triple_0 u v z x y) (getElem_triple_1 u v z x y) (getElem_triple_2 u v z x y)
          (fun i hi => getElem_triple_eq_outside u v z x y x z y _ _ hi) hmark1
      · intro r mark1 hmark1
        exact coverLift_k1_bwd (p := u.length) (by simp) hxy hyz
          (getElem_triple_0 u v z x y) (getElem_triple_1 u v z x y) (getElem_triple_2 u v z x y)
          (getElem_triple_0 u v x z y) (getElem_triple_1 u v x z y) (getElem_triple_2 u v x z y)
          (fun i hi => getElem_triple_eq_outside u v x z y z x y _ _ hi) hmark1
  | @k2 u v x y z hxy hyz =>
      have hlen : (u ++ [y, x, z] ++ v).length = (u ++ [y, z, x] ++ v).length := by simp
      refine sameCovers_of_vecLift hlen ?_ ?_
      · intro r mark1 hmark1
        exact coverLift_k2_fwd (p := u.length) (by simp) hxy hyz
          (getElem_triple_0 u v y x z) (getElem_triple_1 u v y x z) (getElem_triple_2 u v y x z)
          (getElem_triple_0 u v y z x) (getElem_triple_1 u v y z x) (getElem_triple_2 u v y z x)
          (fun i hi => getElem_triple_eq_outside u v y z x y x z _ _ hi) hmark1
      · intro r mark1 hmark1
        exact coverLift_k2_bwd (p := u.length) (by simp) hxy hyz
          (getElem_triple_0 u v y z x) (getElem_triple_1 u v y z x) (getElem_triple_2 u v y z x)
          (getElem_triple_0 u v y x z) (getElem_triple_1 u v y x z) (getElem_triple_2 u v y x z)
          (fun i hi => getElem_triple_eq_outside u v y x z y z x _ _ hi) hmark1

/-! ### Section 3: Schensted row insertion, `IsSSYT`, and Knuth equivalence -/

private def bumpRow : List ℕ → ℕ → List ℕ × Option ℕ
  | [], x => ([x], none)
  | a :: rest, x =>
      if x < a then
        (x :: rest, some a)
      else
        let res := bumpRow rest x
        (a :: res.1, res.2)

private lemma bumpRow_none_spec :
    ∀ (r : List ℕ) (x : ℕ) (r' : List ℕ),
      bumpRow r x = (r', none) → r' = r ++ [x] ∧ ∀ a ∈ r, a ≤ x
  | [], x, r', h => by
      simp [bumpRow] at h
      exact ⟨h.symm, by simp⟩
  | a :: rest, x, r', h => by
      unfold bumpRow at h
      split_ifs at h with hlt
      · simp at h
      · have h1 : (bumpRow rest x).2 = none := by
          have := congr_arg Prod.snd h
          exact this
        have heq : bumpRow rest x = ((bumpRow rest x).1, none) := Prod.ext rfl h1
        rcases bumpRow_none_spec rest x (bumpRow rest x).1 heq with ⟨hr', hall⟩
        have hr'_eq : a :: (bumpRow rest x).1 = r' := congr_arg Prod.fst h
        refine ⟨?_, ?_⟩
        · rw [← hr'_eq, hr']
          rfl
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · exact hall b hb'

private lemma bumpRow_some_spec :
    ∀ (r : List ℕ) (x : ℕ) (r' : List ℕ) (y : ℕ),
      bumpRow r x = (r', some y) →
      ∃ (hlen : r'.length = r.length), x < y ∧
      ∃ j0 : ℕ, ∃ hj0 : j0 < r.length,
        r[j0]'hj0 = y ∧
        r'[j0]'(hlen ▸ hj0) = x ∧
        (∀ j (hj : j < j0), r[j]'(lt_trans hj hj0) ≤ x) ∧
        (∀ j (hj : j < r.length), j ≠ j0 → r'[j]'(hlen ▸ hj) = r[j]'hj)
  | [], x, r', y, h => by simp [bumpRow] at h
  | a :: rest, x, r', y, h => by
      unfold bumpRow at h
      split_ifs at h with hlt
      · rcases Prod.mk.inj h with ⟨hr', hy⟩
        subst hr'
        have hay : a = y := Option.some.inj hy
        subst hay
        refine ⟨by simp, hlt, 0, by simp, rfl, rfl, fun j hj => by omega, ?_⟩
        intro j hj hne
        cases j with
        | zero => exact False.elim (hne rfl)
        | succ m => rfl
      · rcases Prod.mk.inj h with ⟨hr', hy⟩
        have hrec : bumpRow rest x = ((bumpRow rest x).1, some y) := Prod.ext rfl hy
        rcases bumpRow_some_spec rest x (bumpRow rest x).1 y hrec with
          ⟨hlen, hxy, j0, hj0, hget_r, hget_r', hlt_j0, hne_j0⟩
        subst hr'
        refine ⟨by simp [hlen], hxy, j0 + 1, by simp; omega, hget_r, hget_r', ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => simp; omega
          | succ m => exact hlt_j0 m (by omega)
        · intro j hj hne
          cases j with
          | zero => rfl
          | succ m => exact hne_j0 m (by simp at hj; omega) (by omega)

private lemma bumpRow_pairwise {r : List ℕ} (hr : r.Pairwise (· ≤ ·)) (x : ℕ) :
    (bumpRow r x).1.Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [bumpRow]
  | cons a rest ih =>
      rcases List.pairwise_cons.mp hr with ⟨ha, hrest⟩
      unfold bumpRow
      split_ifs with hlt
      · exact List.pairwise_cons.mpr ⟨fun b hb => le_trans (le_of_lt hlt) (ha b hb), hrest⟩
      · refine List.pairwise_cons.mpr ⟨?_, ih hrest⟩
        intro b hb
        cases hres : bumpRow rest x with
        | mk r' ob =>
            rw [hres] at hb
            cases ob with
            | none =>
                rcases bumpRow_none_spec rest x r' hres with ⟨rfl, _⟩
                rcases List.mem_append.mp hb with hb1 | hb2
                · exact ha b hb1
                · simp at hb2; subst hb2; omega
            | some y =>
                rcases bumpRow_some_spec rest x r' y hres with
                  ⟨hlen, _, j0, hj0, _, hget_r', _, hne_j0⟩
                dsimp only at hb
                rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
                by_cases hjj0 : j = j0
                · subst hjj0; rw [hget_r']; omega
                · rw [hne_j0 j (by omega) hjj0]
                  exact ha _ (List.getElem_mem _)

private lemma pairwise_le_getElem {r : List ℕ} (hr : r.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < r.length) :
    r[i]'(lt_of_le_of_lt hij hj) ≤ r[j]'hj := by
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact List.pairwise_iff_getElem.mp hr i j (lt_trans hlt hj) hj hlt
  · exact le_rfl

private lemma slide_left_lt :
    ∀ (a x : ℕ) (rest : List ℕ), (a :: rest).Pairwise (· ≤ ·) → x < a →
      KnuthEquiv (a :: rest ++ [x]) (a :: x :: rest)
  | a, x, [], _, _ => KnuthEquiv.refl [a, x]
  | a, x, b :: t, hp, hxa => by
      rcases List.pairwise_cons.mp hp with ⟨ha, hbt⟩
      have hab : a ≤ b := ha b (by simp)
      have hxb : x < b := lt_of_lt_of_le hxa hab
      have hih : KnuthEquiv (b :: t ++ [x]) (b :: x :: t) := slide_left_lt b x t hbt hxb
      have h1 : KnuthEquiv (a :: (b :: t ++ [x])) (a :: b :: x :: t) :=
        knuthEquiv_append_left [a] hih
      have h2 : KnuthEquiv (a :: b :: x :: t) (a :: x :: b :: t) :=
        KnuthEquiv.symm (KnuthEquiv.k2 [] t hxa hab)
      exact KnuthEquiv.trans h1 h2

private lemma bumpRow_some_head :
    ∀ (r : List ℕ) (x : ℕ) (r' : List ℕ) (y : ℕ),
      bumpRow r x = (r', some y) →
      ∃ c t, r' = c :: t ∧ c ≤ x ∧ (c = x ∨ c ∈ r)
  | [], _, _, _, h => by simp [bumpRow] at h
  | a :: rest, x, r', y, h => by
      unfold bumpRow at h
      split_ifs at h with hlt
      · rcases Prod.mk.inj h with ⟨hr', _⟩
        subst hr'
        exact ⟨x, rest, rfl, le_rfl, Or.inl rfl⟩
      · rcases Prod.mk.inj h with ⟨hr', _⟩
        subst hr'
        exact ⟨a, (bumpRow rest x).1, rfl, by omega, Or.inr (by simp)⟩

private lemma bumpRow_knuth :
    ∀ (r : List ℕ) (x : ℕ) (r' : List ℕ) (y : ℕ),
      r.Pairwise (· ≤ ·) → bumpRow r x = (r', some y) →
      KnuthEquiv (r ++ [x]) (y :: r')
  | [], _, _, _, _, h => by simp [bumpRow] at h
  | a :: rest, x, r', y, hp, h => by
      unfold bumpRow at h
      split_ifs at h with hlt
      · rcases Prod.mk.inj h with ⟨hr', hy⟩
        subst hr'
        have hay : a = y := Option.some.inj hy
        subst hay
        exact slide_left_lt a x rest hp hlt
      · rcases Prod.mk.inj h with ⟨hr', hy⟩
        subst hr'
        rcases List.pairwise_cons.mp hp with ⟨ha, hrest⟩
        have hrec : bumpRow rest x = ((bumpRow rest x).1, some y) := Prod.ext rfl hy
        have hih := bumpRow_knuth rest x (bumpRow rest x).1 y hrest hrec
        have h1 : KnuthEquiv (a :: rest ++ [x]) (a :: y :: (bumpRow rest x).1) :=
          knuthEquiv_append_left [a] hih
        rcases bumpRow_some_head rest x (bumpRow rest x).1 y hrec with ⟨c, t, ht, hcx, hc_cases⟩
        rcases bumpRow_some_spec rest x (bumpRow rest x).1 y hrec with ⟨_, hxy, _⟩
        have hac : a ≤ c := by
          rcases hc_cases with rfl | hcmem
          · omega
          · exact ha c hcmem
        have hcy : c < y := lt_of_le_of_lt hcx hxy
        rw [ht] at h1 ⊢
        have h2 : KnuthEquiv (a :: y :: c :: t) (y :: a :: c :: t) :=
          KnuthEquiv.k1 [] t hac hcy
        exact KnuthEquiv.trans h1 h2

private def insertT : List (List ℕ) → ℕ → List (List ℕ)
  | [], x => [[x]]
  | r :: rest, x =>
      match bumpRow r x with
      | (r', none) => r' :: rest
      | (r', some y) => r' :: insertT rest y

private structure IsSSYT (T : List (List ℕ)) : Prop where
  nonempty : ∀ r ∈ T, r ≠ []
  rows_sorted : ∀ r ∈ T, r.Pairwise (· ≤ ·)
  lens_anti : ∀ i (hi : i + 1 < T.length), T[i + 1].length ≤ T[i].length
  cols_strict : ∀ i (hi : i + 1 < T.length) (j : ℕ) (hj1 : j < T[i].length)
    (hj2 : j < T[i + 1].length), T[i][j]'hj1 < T[i + 1][j]'hj2

private lemma isSSYT_nil : IsSSYT [] where
  nonempty := by simp
  rows_sorted := by simp
  lens_anti := fun _ hi => by simp at hi
  cols_strict := fun _ hi => by simp at hi

private lemma isSSYT_tail {r : List ℕ} {rest : List (List ℕ)} (h : IsSSYT (r :: rest)) :
    IsSSYT rest where
  nonempty := fun s hs => h.nonempty s (List.mem_cons_of_mem r hs)
  rows_sorted := fun s hs => h.rows_sorted s (List.mem_cons_of_mem r hs)
  lens_anti := fun i hi => h.lens_anti (i + 1) (by simp; omega)
  cols_strict := fun i hi j hj1 hj2 => h.cols_strict (i + 1) (by simp; omega) j hj1 hj2

private lemma isSSYT_cons {r : List ℕ} {rest : List (List ℕ)}
    (hne : r ≠ []) (hsorted : r.Pairwise (· ≤ ·)) (hrest : IsSSYT rest)
    (hhead : ∀ s rest2, rest = s :: rest2 →
      s.length ≤ r.length ∧
      ∀ j (hj1 : j < r.length) (hj2 : j < s.length), r[j]'hj1 < s[j]'hj2) :
    IsSSYT (r :: rest) where
  nonempty := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hne
    · exact hrest.nonempty s hs'
  rows_sorted := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hsorted
    · exact hrest.rows_sorted s hs'
  lens_anti := by
    intro i hi
    cases i with
    | zero =>
        cases rest with
        | nil => simp at hi
        | cons s rest2 =>
            exact (hhead s rest2 rfl).1
    | succ m =>
        exact hrest.lens_anti m (by simp at hi; omega)
  cols_strict := by
    intro i hi j hj1 hj2
    cases i with
    | zero =>
        cases rest with
        | nil => simp at hi
        | cons s rest2 =>
            exact (hhead s rest2 rfl).2 j hj1 hj2
    | succ m =>
        exact hrest.cols_strict m (by simp at hi; omega) j hj1 hj2

private lemma isSSYT_lens_anti_all {T : List (List ℕ)} (hT : IsSSYT T) :
    ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < T.length),
      T[b].length ≤ (T[a]'(lt_of_le_of_lt hab hb)).length := by
  intro a b hab hb
  induction h : b - a generalizing a b with
  | zero =>
      have : a = b := by omega
      subst this
      exact le_rfl
  | succ d ih =>
      have ha1 : a + 1 ≤ b := by omega
      have h1 : T[b].length ≤ (T[a + 1]'(lt_of_le_of_lt ha1 hb)).length :=
        ih ha1 hb (by omega)
      have h2 : (T[a + 1]'(lt_of_le_of_lt ha1 hb)).length ≤ (T[a]'(by omega)).length :=
        hT.lens_anti a (by omega)
      exact le_trans h1 h2

private lemma isSSYT_cols_strict_all {T : List (List ℕ)} (hT : IsSSYT T) :
    ∀ {a b : ℕ} (hab : a < b) (hb : b < T.length) (j : ℕ)
      (hja : j < (T[a]'(lt_trans hab hb)).length) (hjb : j < T[b].length),
      T[a][j]'hja < T[b][j]'hjb := by
  intro a b hab hb j hja hjb
  induction h : b - a - 1 generalizing a b with
  | zero =>
      have hba : b = a + 1 := by omega
      subst hba
      exact hT.cols_strict a hb j hja hjb
  | succ d ih =>
      have ha1 : a + 1 < b := by omega
      have hlen : T[b].length ≤ (T[a + 1]'(lt_trans ha1 hb)).length :=
        isSSYT_lens_anti_all hT (le_of_lt ha1) hb
      have hja1 : j < (T[a + 1]'(lt_trans ha1 hb)).length := lt_of_lt_of_le hjb hlen
      have h1 : T[a][j]'hja < T[a + 1][j]'hja1 := hT.cols_strict a (lt_trans ha1 hb) j hja hja1
      have h2 : T[a + 1][j]'hja1 < T[b][j]'hjb := ih ha1 hb hja1 hjb (by omega)
      exact lt_trans h1 h2

private lemma insertT_head :
    ∀ (T : List (List ℕ)) (x : ℕ) (s : List ℕ) (rest2 : List (List ℕ)),
      insertT T x = s :: rest2 →
      (T = [] ∧ s = [x] ∧ rest2 = []) ∨
      ∃ r rest, T = r :: rest ∧ s = (bumpRow r x).1
  | [], x, s, rest2, h => by
      simp [insertT] at h
      exact Or.inl ⟨rfl, h.1.symm, h.2⟩
  | r :: rest, x, s, rest2, h => by
      simp only [insertT] at h
      cases hres : bumpRow r x with
      | mk r' ob =>
          rw [hres] at h
          cases ob with
          | none =>
              rcases List.cons.inj h with ⟨rfl, _⟩
              exact Or.inr ⟨r, rest, rfl, by rw [hres]⟩
          | some y =>
              rcases List.cons.inj h with ⟨rfl, _⟩
              exact Or.inr ⟨r, rest, rfl, by rw [hres]⟩

private lemma isSSYT_insertT : ∀ (T : List (List ℕ)) (x : ℕ), IsSSYT T → IsSSYT (insertT T x)
  | [], x, _ => by
      refine isSSYT_cons (by simp) (by simp) isSSYT_nil ?_
      intro s rest2 h; simp at h
  | r :: rest, x, hT => by
      have hr_ne : r ≠ [] := hT.nonempty r (by simp)
      have hr_sorted : r.Pairwise (· ≤ ·) := hT.rows_sorted r (by simp)
      have hrest : IsSSYT rest := isSSYT_tail hT
      simp only [insertT]
      cases hres : bumpRow r x with
      | mk r' ob =>
          have hr'_sorted : r'.Pairwise (· ≤ ·) := by
            have := bumpRow_pairwise hr_sorted x
            rw [hres] at this
            exact this
          cases ob with
          | none =>
              rcases bumpRow_none_spec r x r' hres with ⟨rfl, _⟩
              refine isSSYT_cons (by simp) hr'_sorted hrest ?_
              intro s rest2 hreq
              subst hreq
              have hlen_sr : s.length ≤ r.length := hT.lens_anti 0 (by simp)
              refine ⟨by simp; omega, ?_⟩
              intro j hj1 hj2
              have hjr : j < r.length := lt_of_lt_of_le hj2 hlen_sr
              rw [List.getElem_append_left hjr]
              exact hT.cols_strict 0 (by simp) j hjr hj2
          | some y =>
              rcases bumpRow_some_spec r x r' y hres with
                ⟨hlen_r', hxy, j0, hj0, hget_r, hget_r', hlt_j0, hne_j0⟩
              have hr'_ne : r' ≠ [] := by
                intro hemp
                have : r.length = 0 := by rw [← hlen_r', hemp]; rfl
                exact hr_ne (List.eq_nil_of_length_eq_zero this)
              have hrest' : IsSSYT (insertT rest y) := isSSYT_insertT rest y hrest
              have hr'_le_r : ∀ j (hj : j < r.length), r'[j]'(by omega) ≤ r[j]'hj := by
                intro j hj
                by_cases hjj0 : j = j0
                · subst hjj0; rw [hget_r', hget_r]; exact le_of_lt hxy
                · rw [hne_j0 j hj hjj0]
              refine isSSYT_cons hr'_ne hr'_sorted hrest' ?_
              intro s' rest2' hreq'
              rcases insertT_head rest y s' rest2' hreq' with
                ⟨rfl, rfl, _⟩ | ⟨s, rest2, rfl, hs'_eq⟩
              · refine ⟨by simp; omega, ?_⟩
                intro j hj1 hj2
                have hjz : j = 0 := by simp at hj2; omega
                subst hjz
                have h0le : r'[0]'hj1 ≤ r'[j0]'(by omega) :=
                  pairwise_le_getElem hr'_sorted (Nat.zero_le j0) (by omega)
                simp only [List.getElem_cons_zero]
                rw [hget_r'] at h0le
                exact lt_of_le_of_lt h0le hxy
              · have hlen_sr : s.length ≤ r.length := hT.lens_anti 0 (by simp)
                have hcol_rs : ∀ j (hj1 : j < r.length) (hj2 : j < s.length),
                    r[j]'hj1 < s[j]'hj2 := fun j hj1 hj2 => hT.cols_strict 0 (by simp) j hj1 hj2
                cases hsres : bumpRow s y with
                | mk s_new sob =>
                    have hs'_is : s' = s_new := by rw [hs'_eq, hsres]
                    subst hs'_is
                    cases sob with
                    | none =>
                        rcases bumpRow_none_spec s y s' hsres with ⟨rfl, hs_le_y⟩
                        have hslen_le_j0 : s.length ≤ j0 := by
                          by_contra hlt
                          have hj0_s : j0 < s.length := by omega
                          have h1 : y < s[j0]'hj0_s := by
                            rw [← hget_r]
                            exact hcol_rs j0 hj0 hj0_s
                          have h2 : s[j0]'hj0_s ≤ y := hs_le_y _ (List.getElem_mem hj0_s)
                          omega
                        refine ⟨by simp; omega, ?_⟩
                        intro j hj1 hj2
                        by_cases hjs : j < s.length
                        · rw [List.getElem_append_left hjs]
                          have hjr : j < r.length := lt_of_lt_of_le hjs hlen_sr
                          exact lt_of_le_of_lt (hr'_le_r j hjr) (hcol_rs j hjr hjs)
                        · have hjeq : j = s.length := by simp at hj2; omega
                          subst hjeq
                          rw [List.getElem_append_right le_rfl]
                          simp only [Nat.sub_self, List.getElem_cons_zero]
                          have hle_j0 : r'[s.length]'hj1 ≤ r'[j0]'(by omega) :=
                            pairwise_le_getElem hr'_sorted hslen_le_j0 (by omega)
                          rw [hget_r'] at hle_j0
                          exact lt_of_le_of_lt hle_j0 hxy
                    | some z =>
                        rcases bumpRow_some_spec s y s' z hsres with
                          ⟨hlen_s', hyz, k0, hk0, hget_s, hget_s', hlt_k0, hne_k0⟩
                        have hk0_le_j0 : k0 ≤ j0 := by
                          by_contra hlt
                          have hj0_k0 : j0 < k0 := by omega
                          have hj0_s : j0 < s.length := lt_trans hj0_k0 hk0
                          have h1 : y < s[j0]'hj0_s := by
                            rw [← hget_r]
                            exact hcol_rs j0 hj0 hj0_s
                          have h2 : s[j0]'hj0_s ≤ y := hlt_k0 j0 hj0_k0
                          omega
                        refine ⟨by omega, ?_⟩
                        intro j hj1 hj2
                        have hjs : j < s.length := by omega
                        by_cases hjk0 : j = k0
                        · subst hjk0
                          rw [hget_s']
                          have hle_j0 : r'[j]'hj1 ≤ r'[j0]'(by omega) :=
                            pairwise_le_getElem hr'_sorted hk0_le_j0 (by omega)
                          rw [hget_r'] at hle_j0
                          exact lt_of_le_of_lt hle_j0 hxy
                        · rw [hne_k0 j hjs hjk0]
                          have hjr : j < r.length := lt_of_lt_of_le hjs hlen_sr
                          exact lt_of_le_of_lt (hr'_le_r j hjr) (hcol_rs j hjr hjs)

private lemma insertT_sum_length :
    ∀ (T : List (List ℕ)) (x : ℕ),
      ((insertT T x).map List.length).sum = (T.map List.length).sum + 1
  | [], x => by simp [insertT]
  | r :: rest, x => by
      simp only [insertT]
      cases hres : bumpRow r x with
      | mk r' ob =>
          cases ob with
          | none =>
              rcases bumpRow_none_spec r x r' hres with ⟨rfl, _⟩
              simp only [List.map_cons, List.sum_cons, List.length_append, List.length_singleton]
              omega
          | some y =>
              rcases bumpRow_some_spec r x r' y hres with ⟨hlen, _⟩
              have hih := insertT_sum_length rest y
              simp [hlen, hih, Nat.add_assoc]

private def readWord (T : List (List ℕ)) : List ℕ :=
  T.reverse.flatten

private lemma readWord_nil : readWord [] = [] := rfl

private lemma readWord_cons (r : List ℕ) (rest : List (List ℕ)) :
    readWord (r :: rest) = readWord rest ++ r := by
  simp [readWord]

private lemma insertT_knuth :
    ∀ (T : List (List ℕ)) (x : ℕ), (∀ r ∈ T, r.Pairwise (· ≤ ·)) →
      KnuthEquiv (readWord T ++ [x]) (readWord (insertT T x))
  | [], x, _ => KnuthEquiv.refl [x]
  | r :: rest, x, hsorted => by
      have hr : r.Pairwise (· ≤ ·) := hsorted r (by simp)
      have hrest : ∀ s ∈ rest, s.Pairwise (· ≤ ·) :=
        fun s hs => hsorted s (List.mem_cons_of_mem r hs)
      rw [readWord_cons, List.append_assoc]
      simp only [insertT]
      cases hres : bumpRow r x with
      | mk r' ob =>
          cases ob with
          | none =>
              rcases bumpRow_none_spec r x r' hres with ⟨rfl, _⟩
              rw [readWord_cons]
              exact KnuthEquiv.refl _
          | some y =>
              have hrow : KnuthEquiv (r ++ [x]) (y :: r') := bumpRow_knuth r x r' y hr hres
              have h1 : KnuthEquiv (readWord rest ++ (r ++ [x])) (readWord rest ++ (y :: r')) :=
                knuthEquiv_append_left (readWord rest) hrow
              have hreassoc : readWord rest ++ (y :: r') = (readWord rest ++ [y]) ++ r' := by
                simp [List.append_assoc]
              rw [hreassoc] at h1
              have hih := insertT_knuth rest y hrest
              have h2 : KnuthEquiv ((readWord rest ++ [y]) ++ r')
                  (readWord (insertT rest y) ++ r') :=
                knuthEquiv_append_right r' hih
              rw [readWord_cons]
              exact KnuthEquiv.trans h1 h2

private def rskP (L : List ℕ) : List (List ℕ) :=
  L.foldl insertT []

private lemma foldl_insertT_props :
    ∀ (L : List ℕ) (T : List (List ℕ)), IsSSYT T →
      IsSSYT (L.foldl insertT T) ∧
      ((L.foldl insertT T).map List.length).sum = (T.map List.length).sum + L.length ∧
      KnuthEquiv (readWord T ++ L) (readWord (L.foldl insertT T))
  | [], T, hT => by
      refine ⟨hT, by simp, ?_⟩
      simpa using KnuthEquiv.refl (readWord T)
  | x :: xs, T, hT => by
      have hT1 : IsSSYT (insertT T x) := isSSYT_insertT T x hT
      rcases foldl_insertT_props xs (insertT T x) hT1 with ⟨hssyt, hsum, hknuth⟩
      refine ⟨hssyt, ?_, ?_⟩
      · rw [List.foldl_cons, hsum, insertT_sum_length T x]
        simp only [List.length_cons]
        omega
      · rw [List.foldl_cons]
        have hstep : KnuthEquiv (readWord T ++ [x]) (readWord (insertT T x)) :=
          insertT_knuth T x hT.rows_sorted
        have h1 : KnuthEquiv ((readWord T ++ [x]) ++ xs) (readWord (insertT T x) ++ xs) :=
          knuthEquiv_append_right xs hstep
        have hreassoc : readWord T ++ (x :: xs) = (readWord T ++ [x]) ++ xs := by
          simp [List.append_assoc]
        rw [hreassoc]
        exact KnuthEquiv.trans h1 hknuth

private lemma rskP_spec (L : List ℕ) :
    IsSSYT (rskP L) ∧
    ((rskP L).map List.length).sum = L.length ∧
    KnuthEquiv L (readWord (rskP L)) := by
  have h := foldl_insertT_props L [] isSSYT_nil
  simpa [rskP, readWord_nil] using h

/-! ### Section 4: Partition row formula and tableau cover bound -/

private def partitionOfSSYT {n : ℕ} (T : List (List ℕ)) (hT : IsSSYT T)
    (hsum : (T.map List.length).sum = n) : Nat.Partition n where
  parts := Multiset.ofList (T.map List.length)
  parts_pos := by
    intro x hx
    rw [Multiset.mem_coe] at hx
    rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
    exact List.length_pos_iff.mpr (hT.nonempty r hr)
  parts_sum := by
    simpa using hsum

private lemma multiset_filter_card_eq_range (l : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Multiset.ofList l).filter p).card =
      ((Finset.range l.length).filter (fun k => p (l.getD k 0))).card := by
  refine List.reverseRecOn l ?_ ?_
  · simp
  · intro t a ih
    have hms : (Multiset.ofList (t ++ [a])).filter p =
        (Multiset.ofList t).filter p + (Multiset.ofList [a]).filter p := by
      rw [← Multiset.coe_add, Multiset.filter_add]
    rw [hms, Multiset.card_add, ih]
    have hcard_a : ((Multiset.ofList [a]).filter p).card = if p a then 1 else 0 := by
      change (Multiset.filter p ({a} : Multiset ℕ)).card = if p a then 1 else 0
      by_cases hpa : p a
      · simp [Multiset.filter_singleton, hpa]
      · simp [Multiset.filter_singleton, hpa]
    rw [hcard_a]
    have hlen : (t ++ [a]).length = t.length + 1 := by simp
    rw [hlen, Finset.range_add_one, Finset.filter_insert]
    have hget_last : (t ++ [a]).getD t.length 0 = a := by
      simp [List.getD]
    have hcongr : (Finset.range t.length).filter (fun k => p ((t ++ [a]).getD k 0)) =
        (Finset.range t.length).filter (fun k => p (t.getD k 0)) := by
      apply Finset.filter_congr
      intro k hk
      rw [Finset.mem_range] at hk
      rw [List.getD, List.getD, List.getElem?_append_left hk]
    rw [hcongr, hget_last]
    have hnotmem : t.length ∉ (Finset.range t.length).filter (fun k => p (t.getD k 0)) := by
      simp
    split_ifs with hpa
    · rw [Finset.card_insert_of_notMem hnotmem]
    · omega

private lemma getD_map_length (T : List (List ℕ)) (i : ℕ) :
    (T.map List.length).getD i 0 = (T.getD i []).length := by
  by_cases hi : i < T.length
  · simp [List.getD, hi]
  · simp [List.getD, hi]

private lemma rowLen_le_sum (T : List (List ℕ)) (i : ℕ) :
    (T.getD i []).length ≤ (T.map List.length).sum := by
  by_cases hi : i < T.length
  · have hmem : (T.getD i []).length ∈ T.map List.length := by
      rw [← getD_map_length]
      have hi' : i < (T.map List.length).length := by simp [hi]
      simp only [List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.getElem_mem hi'
    exact List.le_sum_of_mem hmem
  · simp [List.getD, hi]

private lemma rowLen_anti_getD {T : List (List ℕ)} (hT : IsSSYT T) {a b : ℕ} (hab : a ≤ b) :
    (T.getD b []).length ≤ (T.getD a []).length := by
  by_cases hb : b < T.length
  · have ha : a < T.length := lt_of_le_of_lt hab hb
    simp only [List.getD, List.getElem?_eq_getElem hb, List.getElem?_eq_getElem ha, Option.getD_some]
    exact isSSYT_lens_anti_all hT hab hb
  · simp [List.getD, hb]

private lemma row_partitionOfSSYT {n : ℕ} (T : List (List ℕ)) (hT : IsSSYT T)
    (hsum : (T.map List.length).sum = n) (i : ℕ) :
    row (partitionOfSSYT T hT hsum) i = (T.getD i []).length := by
  unfold row partitionOfSSYT
  dsimp only
  have hle_n : (T.getD i []).length ≤ n := hsum ▸ rowLen_le_sum T i
  have hset : (Finset.Icc 1 n).filter
      (fun j => i < ((Multiset.ofList (T.map List.length)).filter (fun x => j ≤ x)).card) =
      Finset.Icc 1 (T.getD i []).length := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [multiset_filter_card_eq_range]
    simp only [List.length_map, getD_map_length]
    constructor
    · rintro ⟨⟨h1j, _⟩, hlt⟩
      refine ⟨h1j, ?_⟩
      by_contra hgt
      have hsub : (Finset.range T.length).filter (fun k => j ≤ (T.getD k []).length) ⊆
          Finset.range i := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        by_contra hik
        have hanti := rowLen_anti_getD hT (show i ≤ k by omega)
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      omega
    · rintro ⟨h1j, hjle⟩
      refine ⟨⟨h1j, le_trans hjle hle_n⟩, ?_⟩
      have hi_lt : i < T.length := by
        by_contra hge
        have h0 : (T.getD i []).length = 0 := by simp [List.getD, hge]
        omega
      have hsub : Finset.range (i + 1) ⊆
          (Finset.range T.length).filter (fun k => j ≤ (T.getD k []).length) := by
        intro k hk
        rw [Finset.mem_range] at hk
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hanti := rowLen_anti_getD hT (show k ≤ i by omega)
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      omega
  rw [hset, Nat.card_Icc]
  omega

/-! Coordinate map for `readWord T = T.reverse.flatten` -/

private def rowCoords (i : ℕ) (r : List ℕ) : List (ℕ × ℕ) :=
  (List.range r.length).map (fun j => (i, j))

private def readCoords : List (List ℕ) → List (ℕ × ℕ)
  | [] => []
  | r :: rest =>
      (readCoords rest).map (fun p => (p.1 + 1, p.2)) ++ rowCoords 0 r

private lemma readCoords_length : ∀ T : List (List ℕ), (readCoords T).length = (readWord T).length
  | [] => rfl
  | r :: rest => by
      rw [readCoords, readWord_cons]
      simp [rowCoords, readCoords_length rest]

private lemma readCoords_getElem :
    ∀ (T : List (List ℕ)) (k : ℕ) (hk : k < (readWord T).length),
      let p := (readCoords T)[k]'(by rw [readCoords_length]; exact hk)
      ∃ (hi : p.1 < T.length) (hj : p.2 < (T[p.1]'hi).length),
        (readWord T)[k]'hk = (T[p.1]'hi)[p.2]'hj
  | [], k, hk => by simp [readWord_nil] at hk
  | r :: rest, k, hk => by
      have hk' : k < (readWord rest).length + r.length := by
        simpa [readWord_cons] using hk
      by_cases hlt : k < (readWord rest).length
      · have hih := readCoords_getElem rest k hlt
        dsimp only at hih
        rcases hih with ⟨hi, hj, hval⟩
        have hcoord : (readCoords (r :: rest))[k]'(by rw [readCoords_length]; exact hk) =
            (((readCoords rest)[k]'(by rw [readCoords_length]; exact hlt)).1 + 1,
             ((readCoords rest)[k]'(by rw [readCoords_length]; exact hlt)).2) := by
          simp only [readCoords]
          rw [List.getElem_append_left (by simp [readCoords_length]; exact hlt)]
          simp
        dsimp only
        rw [hcoord]
        refine ⟨by simp; omega, hj, ?_⟩
        simp only [readWord_cons]
        rw [List.getElem_append_left hlt]
        exact hval
      · have hcoord : (readCoords (r :: rest))[k]'(by rw [readCoords_length]; exact hk) =
            (0, k - (readWord rest).length) := by
          simp only [readCoords]
          rw [List.getElem_append_right (by simp [readCoords_length]; omega)]
          simp [rowCoords, readCoords_length]
        dsimp only
        rw [hcoord]
        refine ⟨by simp, by simp; omega, ?_⟩
        simp only [readWord_cons]
        rw [List.getElem_append_right (by omega)]
        rfl

private lemma readCoords_nodup : ∀ T : List (List ℕ), (readCoords T).Nodup
  | [] => List.nodup_nil
  | r :: rest => by
      simp only [readCoords]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · refine (readCoords_nodup rest).map (fun a b h => ?_)
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (by omega) h2
      · exact List.nodup_range.map (fun _ _ h => congr_arg Prod.snd h)
      · intro a ha b hb hab
        subst hab
        rcases List.mem_map.mp ha with ⟨p, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨j, _, heq⟩
        have := congr_arg Prod.fst heq
        omega

private lemma mem_readCoords :
    ∀ (T : List (List ℕ)) (i j : ℕ),
      (i, j) ∈ readCoords T ↔ ∃ hi : i < T.length, j < (T[i]'hi).length
  | [], i, j => by simp [readCoords]
  | r :: rest, i, j => by
      simp only [readCoords, List.mem_append, List.mem_map, rowCoords, List.mem_range]
      cases i with
      | zero =>
          constructor
          · rintro (⟨p, _, hp⟩ | ⟨j', hj', heq⟩)
            · have := congr_arg Prod.fst hp; omega
            · have := congr_arg Prod.snd heq; subst this
              exact ⟨by simp, hj'⟩
          · rintro ⟨_, hj⟩
            exact Or.inr ⟨j, hj, rfl⟩
      | succ m =>
          constructor
          · rintro (⟨⟨a, b⟩, hp, heq⟩ | ⟨j', _, heq⟩)
            · have h1 : a = m := by have := congr_arg Prod.fst heq; omega
              have h2 : b = j := congr_arg Prod.snd heq
              subst h1; subst h2
              rcases (mem_readCoords rest a b).mp hp with ⟨hi, hj⟩
              exact ⟨by simp; omega, hj⟩
            · have := congr_arg Prod.fst heq; omega
          · rintro ⟨hi, hj⟩
            refine Or.inl ⟨(m, j), (mem_readCoords rest m j).mpr ⟨by simp at hi; omega, hj⟩, rfl⟩

private lemma readCoords_order :
    ∀ (T : List (List ℕ)) {k1 k2 : ℕ} (h12 : k1 < k2) (hk2 : k2 < (readCoords T).length),
      let p1 := (readCoords T)[k1]'(lt_trans h12 hk2)
      let p2 := (readCoords T)[k2]'hk2
      p2.1 ≤ p1.1 ∧ (p1.1 = p2.1 → p1.2 < p2.2)
  | [], _, _, _, hk2 => by simp [readCoords] at hk2
  | r :: rest, k1, k2, h12, hk2 => by
      let m := (readCoords rest).length
      have hm_eq : ((readCoords rest).map (fun p => (p.1 + 1, p.2))).length = m := by simp [m]
      by_cases hk2m : k2 < m
      · have hk1m : k1 < m := lt_trans h12 hk2m
        have hp1 : (readCoords (r :: rest))[k1]'(lt_trans h12 hk2) =
            (((readCoords rest)[k1]'hk1m).1 + 1, ((readCoords rest)[k1]'hk1m).2) := by
          simp only [readCoords]
          rw [List.getElem_append_left (by rw [hm_eq]; exact hk1m)]
          simp
        have hp2 : (readCoords (r :: rest))[k2]'hk2 =
            (((readCoords rest)[k2]'hk2m).1 + 1, ((readCoords rest)[k2]'hk2m).2) := by
          simp only [readCoords]
          rw [List.getElem_append_left (by rw [hm_eq]; exact hk2m)]
          simp
        dsimp only
        rw [hp1, hp2]
        have hih := readCoords_order rest h12 hk2m
        exact ⟨by omega, fun heq => hih.2 (by omega)⟩
      · have hp2 : (readCoords (r :: rest))[k2]'hk2 = (0, k2 - m) := by
          simp only [readCoords]
          rw [List.getElem_append_right (by rw [hm_eq]; omega)]
          simp [rowCoords, hm_eq]
        by_cases hk1m : k1 < m
        · have hp1 : (readCoords (r :: rest))[k1]'(lt_trans h12 hk2) =
              (((readCoords rest)[k1]'hk1m).1 + 1, ((readCoords rest)[k1]'hk1m).2) := by
            simp only [readCoords]
            rw [List.getElem_append_left (by rw [hm_eq]; exact hk1m)]
            simp
          dsimp only
          rw [hp1, hp2]
          exact ⟨Nat.zero_le _, fun heq => by omega⟩
        · have hp1 : (readCoords (r :: rest))[k1]'(lt_trans h12 hk2) = (0, k1 - m) := by
            simp only [readCoords]
            rw [List.getElem_append_right (by rw [hm_eq]; omega)]
            simp [rowCoords, hm_eq]
          dsimp only
          rw [hp1, hp2]
          exact ⟨le_rfl, fun _ => by omega⟩

private lemma coverBound_readWord_lower (T : List (List ℕ)) (hT : IsSSYT T) (r : ℕ) :
    ∃ mark : Fin (readWord T).length → Option (Fin r),
      IsListCover (readWord T) r mark ∧
      coveredCard mark = ∑ i ∈ Finset.range r, (T.getD i []).length := by
  let coord : Fin (readWord T).length → ℕ × ℕ :=
    fun k => (readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)
  let mark : Fin (readWord T).length → Option (Fin r) := fun k =>
    if h : (coord k).1 < r then some ⟨(coord k).1, h⟩ else none
  refine ⟨mark, ?_, ?_⟩
  · intro k1 k2 t h12 hm1 hm2
    have h1 : (coord k1).1 = t.val := by
      dsimp only [mark] at hm1
      split_ifs at hm1 with hlt
      exact congr_arg Fin.val (Option.some.inj hm1)
    have h2 : (coord k2).1 = t.val := by
      dsimp only [mark] at hm2
      split_ifs at hm2 with hlt
      exact congr_arg Fin.val (Option.some.inj hm2)
    have hord := readCoords_order T h12 (by rw [readCoords_length]; exact k2.isLt)
    have hjlt : (coord k1).2 < (coord k2).2 := hord.2 (h1.trans h2.symm)
    rcases readCoords_getElem T k1.val k1.isLt with ⟨hi1, hj1, hval1⟩
    rcases readCoords_getElem T k2.val k2.isLt with ⟨hi2, hj2, hval2⟩
    change (readWord T)[k1.val]'k1.isLt ≤ (readWord T)[k2.val]'k2.isLt
    rw [hval1, hval2]
    dsimp only [coord] at h1 h2 hjlt
    have hi1' : t.val < T.length := h1 ▸ hi1
    have hrow_sorted : (T[t.val]'hi1').Pairwise (· ≤ ·) :=
      hT.rows_sorted _ (List.getElem_mem hi1')
    have hj1' : ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2 <
        (T[t.val]'hi1').length := by
      have hlen_eq : (T[(readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt) |>.1]'hi1).length =
          (T[t.val]'hi1').length := by simp [h1]
      omega
    have hj2' : ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2 <
        (T[t.val]'hi1').length := by
      have hlen_eq : (T[(readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt) |>.1]'hi2).length =
          (T[t.val]'hi1').length := by simp [h2]
      omega
    have hrow_get1 :
        (T[(readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt) |>.1]'hi1)[
          ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2]'hj1 =
        (T[t.val]'hi1')[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2]'hj1' := by
      simp [h1]
    have hrow_get2 :
        (T[(readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt) |>.1]'hi2)[
          ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2]'hj2 =
        (T[t.val]'hi1')[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2]'hj2' := by
      simp [h2]
    rw [hrow_get1, hrow_get2]
    exact pairwise_le_getElem hrow_sorted (le_of_lt hjlt) hj2'
  · unfold coveredCard
    let target : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range r).sigma (fun i => Finset.range (T.getD i []).length)
    have htarget_card : target.card = ∑ i ∈ Finset.range r, (T.getD i []).length := by
      simp [target, Finset.card_sigma]
    rw [← htarget_card]
    refine Finset.card_bij (fun k _ => (⟨(coord k).1, (coord k).2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hlt_r : (coord k).1 < r := by
        dsimp only [mark] at hk
        split_ifs at hk with h
        · exact h
        · simp at hk
      rcases readCoords_getElem T k.val k.isLt with ⟨hi, hj, _⟩
      simp only [target, Finset.mem_sigma, Finset.mem_range]
      refine ⟨hlt_r, ?_⟩
      dsimp only [coord]
      simpa [List.getD, hi] using hj
    · intro k1 _ k2 _ heq
      have hfst : (coord k1).1 = (coord k2).1 := congr_arg Sigma.fst heq
      have hsnd : (coord k1).2 = (coord k2).2 := by
        have := congr_arg (fun p : Σ _ : ℕ, ℕ => p.2) heq
        exact this
      have hpair : coord k1 = coord k2 := Prod.ext hfst hsnd
      have hnodup := List.nodup_iff_injective_getElem.mp (readCoords_nodup T)
      have hfin : (⟨k1.val, by rw [readCoords_length]; exact k1.isLt⟩ : Fin (readCoords T).length) =
          ⟨k2.val, by rw [readCoords_length]; exact k2.isLt⟩ := hnodup hpair
      exact Fin.ext (Fin.mk.inj hfin)
    · intro ⟨i, j⟩ hij
      simp only [target, Finset.mem_sigma, Finset.mem_range] at hij
      rcases hij with ⟨hir, hjlen⟩
      have hiT : i < T.length := by
        by_contra hge
        simp [List.getD, hge] at hjlen
      have hjT : j < (T[i]'hiT).length := by simpa [List.getD, hiT] using hjlen
      have hmem : (i, j) ∈ readCoords T := (mem_readCoords T i j).mpr ⟨hiT, hjT⟩
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
      have hk' : k < (readWord T).length := by rw [← readCoords_length]; exact hk
      refine ⟨⟨k, hk'⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mark, coord, hget, hir,
          ↓reduceDIte, Option.isSome_some]
      · simp [coord, hget]

private lemma min_colLen_eq_filter_range {T : List (List ℕ)} (hT : IsSSYT T) (r j : ℕ) :
    min r ((Finset.range T.length).filter (fun i => j < (T.getD i []).length)).card =
      ((Finset.range r).filter (fun i => j < (T.getD i []).length)).card := by
  let colSet := (Finset.range T.length).filter (fun i => j < (T.getD i []).length)
  by_cases hrc : r ≤ colSet.card
  · rw [Nat.min_eq_left hrc]
    have hall : (Finset.range r).filter (fun i => j < (T.getD i []).length) = Finset.range r := by
      apply Finset.filter_true_of_mem
      intro i hi
      rw [Finset.mem_range] at hi
      by_contra hle
      have hsub : colSet ⊆ Finset.range i := by
        intro k hk
        simp only [colSet, Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_range]
        by_contra hik
        have hanti := rowLen_anti_getD hT (show i ≤ k by omega)
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      omega
    rw [hall, Finset.card_range]
  · rw [Nat.min_eq_right (le_of_not_ge hrc)]
    have heq : colSet = (Finset.range r).filter (fun i => j < (T.getD i []).length) := by
      ext i
      simp only [colSet, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hiT, hjlt⟩
        refine ⟨?_, hjlt⟩
        by_contra hge
        have hsub : Finset.range r ⊆ colSet := by
          intro k hk
          rw [Finset.mem_range] at hk
          simp only [colSet, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have hanti := rowLen_anti_getD hT (show k ≤ i by omega)
          omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        omega
      · rintro ⟨_, hjlt⟩
        refine ⟨?_, hjlt⟩
        by_contra hge
        simp [List.getD, hge] at hjlt
    rw [heq]

private lemma coverBound_readWord_upper (T : List (List ℕ)) (hT : IsSSYT T) (r : ℕ)
    (mark : Fin (readWord T).length → Option (Fin r))
    (hcov : IsListCover (readWord T) r mark) :
    coveredCard mark ≤ ∑ i ∈ Finset.range r, (T.getD i []).length := by
  let coord : Fin (readWord T).length → ℕ × ℕ :=
    fun k => (readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)
  let S : Finset (Fin (readWord T).length) :=
    Finset.univ.filter (fun k => (mark k).isSome = true)
  let C := (T.getD 0 []).length
  have hmaps : ∀ k ∈ S, (coord k).2 ∈ Finset.range C := by
    intro k _
    rcases readCoords_getElem T k.val k.isLt with ⟨hi, hj, _⟩
    rw [Finset.mem_range]
    dsimp only [coord]
    have hanti := rowLen_anti_getD hT
      (Nat.zero_le ((readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)).1)
    have hget : (T.getD ((readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)).1 []).length =
        (T[((readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)).1]'hi).length := by
      simp [List.getD, hi]
    omega
  have hfiber := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range C)
    (f := fun k => (coord k).2) hmaps
  have hcol_bound : ∀ j ∈ Finset.range C,
      (S.filter (fun k => (coord k).2 = j)).card ≤
        ((Finset.range r).filter (fun i => j < (T.getD i []).length)).card := by
    intro j _
    rw [← min_colLen_eq_filter_range hT r j]
    apply le_min
    · -- Bound by `r`: no two cells in column `j` share the same color
      have hinj : Set.InjOn (fun k : Fin (readWord T).length =>
          match mark k with | some t => t.val | none => 0)
          (S.filter (fun k => (coord k).2 = j) : Set _) := by
        intro k1 hk1 k2 hk2 hcol
        simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_univ, true_and] at hk1 hk2
        rcases Option.isSome_iff_exists.mp hk1.1 with ⟨t1, ht1⟩
        rcases Option.isSome_iff_exists.mp hk2.1 with ⟨t2, ht2⟩
        simp only [ht1, ht2] at hcol
        have ht_eq : t1 = t2 := Fin.ext hcol
        subst ht_eq
        have hk1c : ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2 = j := hk1.2
        have hk2c : ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2 = j := hk2.2
        rcases lt_trichotomy k1 k2 with hlt | heq | hgt
        · have hord := readCoords_order T hlt (by rw [readCoords_length]; exact k2.isLt)
          dsimp only at hord
          have hi_lt : ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1 <
              ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1 := by
            by_contra hge
            have heqi : ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1 =
                ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1 := by omega
            have hjlt := hord.2 heqi
            omega
          rcases readCoords_getElem T k1.val k1.isLt with ⟨hi1, hj1, hval1⟩
          rcases readCoords_getElem T k2.val k2.isLt with ⟨hi2, hj2, hval2⟩
          have hle := hcov k1 k2 t1 hlt ht1 ht2
          change (readWord T)[k1.val]'k1.isLt ≤ (readWord T)[k2.val]'k2.isLt at hle
          rw [hval1, hval2] at hle
          have hj1' : j < (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1).length :=
            hk1c ▸ hj1
          have hj2' : j < (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2).length :=
            hk2c ▸ hj2
          have hstrict := isSSYT_cols_strict_all hT hi_lt hi1 j hj2' hj1'
          have h1eq : (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1)[
              ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2]'hj1 =
              (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1)[j]'hj1' := by
            congr 1
          have h2eq : (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2)[
              ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2]'hj2 =
              (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2)[j]'hj2' := by
            congr 1
          rw [h1eq, h2eq] at hle
          omega
        · exact heq
        · have hord := readCoords_order T hgt (by rw [readCoords_length]; exact k1.isLt)
          dsimp only at hord
          have hi_lt : ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1 <
              ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1 := by
            by_contra hge
            have heqi : ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1 =
                ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1 := by omega
            have hjlt := hord.2 heqi
            omega
          rcases readCoords_getElem T k1.val k1.isLt with ⟨hi1, hj1, hval1⟩
          rcases readCoords_getElem T k2.val k2.isLt with ⟨hi2, hj2, hval2⟩
          have hle := hcov k2 k1 t1 hgt ht2 ht1
          change (readWord T)[k2.val]'k2.isLt ≤ (readWord T)[k1.val]'k1.isLt at hle
          rw [hval1, hval2] at hle
          have hj1' : j < (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1).length :=
            hk1c ▸ hj1
          have hj2' : j < (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2).length :=
            hk2c ▸ hj2
          have hstrict := isSSYT_cols_strict_all hT hi_lt hi2 j hj1' hj2'
          have h1eq : (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1)[
              ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2]'hj1 =
              (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1)[j]'hj1' := by
            congr 1
          have h2eq : (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2)[
              ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2]'hj2 =
              (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2)[j]'hj2' := by
            congr 1
          rw [h1eq, h2eq] at hle
          omega
      have hmaps_r : Set.MapsTo (fun k : Fin (readWord T).length =>
          match mark k with | some t => t.val | none => 0)
          (S.filter (fun k => (coord k).2 = j) : Set _) (Finset.range r : Set ℕ) := by
        intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_univ, true_and] at hk
        rcases Option.isSome_iff_exists.mp hk.1 with ⟨t, ht⟩
        simp [ht, t.isLt]
      have hle_r := Finset.card_le_card_of_injOn _ hmaps_r hinj
      simpa using hle_r
    · -- Bound by column length: `k ↦ (coord k).1` is injective on column `j`
      have hinj : Set.InjOn (fun k => (coord k).1)
          (S.filter (fun k => (coord k).2 = j) : Set _) := by
        intro k1 hk1 k2 hk2 hfst
        simp only [Finset.mem_coe, Finset.mem_filter] at hk1 hk2
        have hpair : coord k1 = coord k2 := Prod.ext hfst (hk1.2.trans hk2.2.symm)
        have hnodup := List.nodup_iff_injective_getElem.mp (readCoords_nodup T)
        have hfin : (⟨k1.val, by rw [readCoords_length]; exact k1.isLt⟩ : Fin (readCoords T).length) =
            ⟨k2.val, by rw [readCoords_length]; exact k2.isLt⟩ := hnodup hpair
        exact Fin.ext (Fin.mk.inj hfin)
      have hmaps_c : Set.MapsTo (fun k => (coord k).1)
          (S.filter (fun k => (coord k).2 = j) : Set _)
          (((Finset.range T.length).filter (fun i => j < (T.getD i []).length)) : Set ℕ) := by
        intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter] at hk ⊢
        rcases readCoords_getElem T k.val k.isLt with ⟨hi, hj, _⟩
        rw [Finset.mem_range]
        refine ⟨hi, ?_⟩
        rw [← hk.2]
        dsimp only [coord]
        simpa [List.getD, hi] using hj
      exact Finset.card_le_card_of_injOn _ hmaps_c hinj
  have hsum_eq :
      ∑ j ∈ Finset.range C, ((Finset.range r).filter (fun i => j < (T.getD i []).length)).card =
      ∑ i ∈ Finset.range r, (T.getD i []).length := by
    calc
      ∑ j ∈ Finset.range C, ((Finset.range r).filter (fun i => j < (T.getD i []).length)).card
        = ∑ j ∈ Finset.range C, ∑ i ∈ Finset.range r,
            if j < (T.getD i []).length then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.card_filter]
      _ = ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range C,
            if j < (T.getD i []).length then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.range r, ((Finset.range C).filter (fun j => j < (T.getD i []).length)).card := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_filter]
      _ = ∑ i ∈ Finset.range r, (T.getD i []).length := by
          apply Finset.sum_congr rfl
          intro i _
          have hleC : (T.getD i []).length ≤ C := rowLen_anti_getD hT (Nat.zero_le i)
          have hfilt : (Finset.range C).filter (fun j => j < (T.getD i []).length) =
              Finset.range (T.getD i []).length := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt, Finset.card_range]
  change S.card ≤ ∑ i ∈ Finset.range r, (T.getD i []).length
  rw [hfiber, ← hsum_eq]
  exact Finset.sum_le_sum hcol_bound

private lemma coverBound_readWord (T : List (List ℕ)) (hT : IsSSYT T) (r : ℕ) :
    CoverBound (readWord T) r (∑ i ∈ Finset.range r, (T.getD i []).length) :=
  ⟨coverBound_readWord_upper T hT r, coverBound_readWord_lower T hT r⟩

/-! ### Section 5: Main theorem (`OMA.R_mo_506584_R3.H1`) -/

private lemma main_proof : OMA.R_mo_506584_R3.H1 := by
  intro n w
  let L : List ℕ := List.ofFn (fun i : Fin n => (w i).val)
  have hLlen : L.length = n := List.length_ofFn
  rcases rskP_spec L with ⟨hT, hsum, hknuth⟩
  have hsum_n : ((rskP L).map List.length).sum = n := hsum.trans hLlen
  let μ : Nat.Partition n := partitionOfSSYT (rskP L) hT hsum_n
  refine ⟨μ, ?_⟩
  intro r _
  have hrow_sum : ∑ i ∈ Finset.range r, row μ i =
      ∑ i ∈ Finset.range r, ((rskP L).getD i []).length := by
    apply Finset.sum_congr rfl
    intro i _
    exact row_partitionOfSSYT (rskP L) hT hsum_n i
  have hcb : CoverBound L r (∑ i ∈ Finset.range r, row μ i) := by
    rw [hrow_sum]
    exact coverBound_of_sameCovers (sameCovers_of_knuthEquiv hknuth)
      (coverBound_readWord (rskP L) hT r)
  have hget : ∀ i : Fin L.length, L[i.val] = (w (i.cast hLlen)).val := by
    intro i
    simp [L, List.getElem_ofFn]
    rfl
  constructor
  · intro mark hmark
    dsimp only
    let markL : Fin L.length → Option (Fin r) := fun i => mark (i.cast hLlen)
    have hmarkL : IsListCover L r markL := by
      intro i j t hij hi hj
      change L[i.val] ≤ L[j.val]
      rw [hget i, hget j]
      exact hmark (i.cast hLlen) (j.cast hLlen) t hij hi hj
    have hcard_eq : coveredCard markL =
        (Finset.univ.filter fun i : Fin n => (mark i).isSome = true).card :=
      coveredCard_eq_of_cast hLlen.symm mark
    rw [← hcard_eq]
    exact hcb.1 markL hmarkL
  · rcases hcb.2 with ⟨markL, hmarkL, hcardL⟩
    let mark : Fin n → Option (Fin r) := fun i => markL (i.cast hLlen.symm)
    refine ⟨mark, ?_, ?_⟩
    · intro i j t hij hi hj
      have hle : L[(i.cast hLlen.symm).val] ≤ L[(j.cast hLlen.symm).val] :=
        hmarkL (i.cast hLlen.symm) (j.cast hLlen.symm) t hij hi hj
      rw [hget (i.cast hLlen.symm), hget (j.cast hLlen.symm)] at hle
      simpa using hle
    · dsimp only
      have hcard_eq : (Finset.univ.filter fun i : Fin n => (mark i).isSome = true).card =
          coveredCard markL :=
        coveredCard_eq_of_cast hLlen markL
      rw [hcard_eq, hcardL]

end MO506584R3H1

theorem OMA.solution : OMA.R_mo_506584_R3.H1 := MO506584R3H1.main_proof

