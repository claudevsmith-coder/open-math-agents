import OMAReductions.R_arxiv_2611_03096_R1

namespace Arxiv261103096H1

open OMA.S_arxiv_2611_03096

/-! ### Part 1: Explicit Replacement Word `rep c` and Block-Locality -/

private def repAt (c : ℕ) : ℕ → Crossing
  | 0 => ⟨0, c⟩
  | 1 => ⟨c, 2⟩
  | 2 => ⟨c - 1, 2⟩
  | 3 => ⟨c, 2⟩
  | 4 => ⟨c + 1, 2⟩
  | 5 => ⟨c, 2⟩
  | i =>
    if i < 3 * c + 3 then ⟨c - 2 - (i - 6) / 3 + (i - 6) % 3, 2⟩
    else ⟨0, 2⟩

private lemma repAt_ge6 {c i : ℕ} (h6 : 6 ≤ i) (hlt : i < 3 * c + 3) :
    repAt c i = ⟨c - 2 - (i - 6) / 3 + (i - 6) % 3, 2⟩ := by
  match i, h6 with
  | n + 6, _ => simp only [repAt, hlt, ↓reduceIte]

private lemma repAt_last {c : ℕ} (hc : 2 ≤ c) :
    repAt c (3 * c + 3) = ⟨0, 2⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, 3 * c + 3 = k + 6 := ⟨3 * c - 3, by omega⟩
  rw [hk]; simp only [repAt, show ¬ (k + 6 < 3 * c + 3) by omega, ↓reduceIte]

private def rep (c : ℕ) : List Crossing :=
  List.ofFn (fun i : Fin (3 * c + 4) => repAt c i.val)

private def shiftCrossing (s : ℕ) (cr : Crossing) : Crossing :=
  ⟨s + cr.startSlot, cr.width⟩

private def shiftWord (s : ℕ) (L : List Crossing) : List Crossing :=
  L.map (shiftCrossing s)

private lemma rep_length (c : ℕ) : (rep c).length = 3 * c + 4 := by
  simp [rep]

private lemma rep_getElem (c i : ℕ) (hi : i < (rep c).length) :
    (rep c)[i] = repAt c i := by
  simp only [rep, List.getElem_ofFn]

private lemma shiftWord_length (s : ℕ) (L : List Crossing) :
    (shiftWord s L).length = L.length := by
  simp [shiftWord]

private lemma shiftWord_getElem (s : ℕ) (L : List Crossing) (i : ℕ)
    (hi : i < (shiftWord s L).length) :
    (shiftWord s L)[i] = shiftCrossing s (L[i]'(by simpa [shiftWord] using hi)) := by
  simp [shiftWord]

private lemma repAt_bounds {c i : ℕ} (hc : 2 ≤ c) (hi : i < 3 * c + 4) :
    2 ≤ (repAt c i).width ∧ (repAt c i).startSlot + (repAt c i).width ≤ c + 3 := by
  match i with
  | 0 => simp [repAt]; omega
  | 1 | 3 | 4 | 5 => simp [repAt]
  | 2 => simp [repAt]; omega
  | n + 6 =>
      by_cases hlt : n + 6 < 3 * c + 3
      · rw [repAt_ge6 (by omega) hlt]; simp; omega
      · have heq : n + 6 = 3 * c + 3 := by omega
        rw [heq, repAt_last hc]; simp

private lemma reverseBlock_length (order : List ℕ) (cr : Crossing) :
    (reverseBlock order cr).length = order.length := by
  unfold reverseBlock
  simp only [List.length_append, List.length_take, List.length_reverse, List.length_drop]
  omega

private lemma foldl_reverseBlock_length (word : List Crossing) (order : List ℕ) :
    (word.foldl reverseBlock order).length = order.length := by
  induction word generalizing order with
  | nil => rfl
  | cons cr ws ih =>
      simp only [List.foldl_cons, ih, reverseBlock_length]

private lemma reverseBlock_block (pre mid suf : List ℕ) (cr : Crossing)
    (hbound : cr.startSlot + cr.width ≤ mid.length) :
    reverseBlock (pre ++ mid ++ suf) (shiftCrossing pre.length cr) =
      pre ++ reverseBlock mid cr ++ suf := by
  unfold reverseBlock shiftCrossing
  dsimp only
  have h1 : (pre ++ mid ++ suf).take (pre.length + cr.startSlot) = pre ++ mid.take cr.startSlot := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
    congr 1
    rw [Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega)]
  have h2 : ((pre ++ mid ++ suf).drop (pre.length + cr.startSlot)).take cr.width =
      (mid.drop cr.startSlot).take cr.width := by
    rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
  have h3 : (pre ++ mid ++ suf).drop (pre.length + cr.startSlot + cr.width) =
      mid.drop (cr.startSlot + cr.width) ++ suf := by
    rw [List.append_assoc, Nat.add_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append, Nat.add_sub_cancel_left, List.drop_append_of_le_length (by omega)]
  rw [h1, h2, h3]
  simp only [List.append_assoc]

private lemma foldl_shiftWord_block (pre mid suf : List ℕ) (L : List Crossing)
    (hbounds : ∀ cr ∈ L, cr.startSlot + cr.width ≤ mid.length) :
    (shiftWord pre.length L).foldl reverseBlock (pre ++ mid ++ suf) =
      pre ++ L.foldl reverseBlock mid ++ suf := by
  induction L generalizing mid with
  | nil => simp [shiftWord]
  | cons cr rest ih =>
      have hcr : cr.startSlot + cr.width ≤ mid.length := hbounds cr List.mem_cons_self
      have hrest : ∀ cr' ∈ rest, cr'.startSlot + cr'.width ≤ (reverseBlock mid cr).length := by
        intro cr' hmem
        rw [reverseBlock_length]
        exact hbounds cr' (List.mem_cons_of_mem _ hmem)
      simp only [shiftWord, List.map_cons, List.foldl_cons]
      rw [reverseBlock_block pre mid suf cr hcr]
      exact ih (reverseBlock mid cr) hrest

private lemma reverseBlock_two (A B : List ℕ) (p q : ℕ) :
    reverseBlock (A ++ [p, q] ++ B) ⟨A.length, 2⟩ = A ++ [q, p] ++ B := by
  unfold reverseBlock
  dsimp only
  have h1 : (A ++ [p, q] ++ B).take A.length = A := by
    rw [List.append_assoc, List.take_left]
  have h2 : ((A ++ [p, q] ++ B).drop A.length).take 2 = [p, q] := by
    rw [List.append_assoc, List.drop_left]
    rfl
  have h3 : (A ++ [p, q] ++ B).drop (A.length + 2) = B := by
    rw [show A.length + 2 = (A ++ [p, q]).length by simp, List.drop_left]
  rw [h1, h2, h3]
  rfl

private lemma reverseBlock_prefix (xs B : List ℕ) :
    reverseBlock (xs ++ B) ⟨0, xs.length⟩ = xs.reverse ++ B := by
  unfold reverseBlock
  dsimp only
  simp

/-! ### Part 2: Exact Symbolic Trace of `rep c` -/

private def stateAfter (c : ℕ) (xs : List ℕ) (y z u : ℕ) (t : ℕ) : List ℕ :=
  if t = 0 then xs ++ [y, z, u]
  else if t = 1 then xs.reverse ++ [y, z, u]
  else if t = 2 then xs.reverse ++ [z, y, u]
  else if t = 3 then xs.reverse.take (c - 1) ++ [z, xs.getD 0 0, y, u]
  else if t = 4 then xs.reverse.take (c - 1) ++ [z, y, xs.getD 0 0, u]
  else if t = 5 then xs.reverse.take (c - 1) ++ [z, y, u, xs.getD 0 0]
  else if t < 3 * c + 4 then
    let m := (t - 6) / 3
    let r := (t - 6) % 3
    let k := c - 1 - m
    if r = 0 then xs.reverse.take k ++ [z, u, y] ++ xs.reverse.drop k
    else if r = 1 then xs.reverse.take (k - 1) ++ [z, xs.reverse.getD (k - 1) 0, u, y] ++ xs.reverse.drop k
    else xs.reverse.take (k - 1) ++ [z, u, xs.reverse.getD (k - 1) 0, y] ++ xs.reverse.drop k
  else [u, z, y] ++ xs.reverse

private lemma take_append_getD_drop (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    L.take i ++ [L.getD i 0] ++ L.drop (i + 1) = L := by
  have hget : L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hget]
  simp

private lemma take_split_last (L : List ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
    L.take k = L.take (k - 1) ++ [L.getD (k - 1) 0] := by
  have hlt : k - 1 < L.length := by omega
  have hget : L.getD (k - 1) 0 = L[k - 1] := by simp [List.getD_eq_getElem?_getD, hlt]
  rw [hget]
  conv_lhs => rw [show k = (k - 1) + 1 by omega]
  exact List.take_succ_eq_append_getElem hlt

private lemma drop_split_head (L : List ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
    L.drop (k - 1) = L.getD (k - 1) 0 :: L.drop k := by
  have hlt : k - 1 < L.length := by omega
  have hget : L.getD (k - 1) 0 = L[k - 1] := by simp [List.getD_eq_getElem?_getD, hlt]
  rw [hget, ← List.cons_getElem_drop_succ (h := hlt), show k - 1 + 1 = k by omega]

private lemma rev_getD_eq (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    xs.reverse.getD i 0 = xs.getD (xs.length - 1 - i) 0 := by
  have hlt1 : i < xs.reverse.length := by simp [hi]
  have hlt2 : xs.length - 1 - i < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
  simp only [Option.getD_some, List.getElem_reverse]

private lemma getD_append_two (A B : List ℕ) (p q : ℕ) :
    (A ++ [p, q] ++ B).getD A.length 0 = p ∧
    (A ++ [p, q] ++ B).getD (A.length + 1) 0 = q := by
  have h1 : A.length < (A ++ [p, q] ++ B).length := by simp
  have h2 : A.length + 1 < (A ++ [p, q] ++ B).length := by simp
  constructor
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    simp only [Option.getD_some, List.append_assoc]
    rw [List.getElem_append_right (by omega)]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp only [Option.getD_some, List.append_assoc]
    rw [List.getElem_append_right (by omega)]; simp

private lemma stateAfter_step {c : ℕ} (hc : 2 ≤ c) {xs : List ℕ} (hxs : xs.length = c)
    {y z u : ℕ}
    (hinc_xs : ∀ a b : ℕ, a < b → b < c → xs.getD a 0 < xs.getD b 0)
    (hxs_y : ∀ a : ℕ, a < c → xs.getD a 0 < y)
    (hyz : y < z) (hzu : z < u)
    {t : ℕ} (ht : t < 3 * c + 4) :
    reverseBlock (stateAfter c xs y z u t) (repAt c t) = stateAfter c xs y z u (t + 1) ∧
    (∀ a b : ℕ, (repAt c t).startSlot ≤ a → a < b → b < (repAt c t).startSlot + (repAt c t).width →
      (stateAfter c xs y z u t).getD a 0 < (stateAfter c xs y z u t).getD b 0) := by
  have hrev_len : xs.reverse.length = c := by simp [hxs]
  have hrev_last : xs.reverse = xs.reverse.take (c - 1) ++ [xs.getD 0 0] := by
    have h1 := take_split_last xs.reverse c (by omega) (by omega)
    rw [List.take_of_length_le (by omega)] at h1
    have h2 : xs.reverse.getD (c - 1) 0 = xs.getD 0 0 := by
      rw [rev_getD_eq xs (by omega), hxs, Nat.sub_self]
    rw [h2] at h1
    exact h1
  have hrev_drop : xs.reverse.drop (c - 1) = [xs.getD 0 0] := by
    have h1 := drop_split_head xs.reverse c (by omega) (by omega)
    have hnil : xs.reverse.drop c = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at h1
    have h2 : xs.reverse.getD (c - 1) 0 = xs.getD 0 0 := by
      rw [rev_getD_eq xs (by omega), hxs, Nat.sub_self]
    rw [h2] at h1
    exact h1
  have htake_len : (xs.reverse.take (c - 1)).length = c - 1 := by simp [hrev_len]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [stateAfter, repAt, ↓reduceIte, one_ne_zero, Nat.zero_add]
    constructor
    · rw [← hxs]; exact reverseBlock_prefix xs [y, z, u]
    · intro a b _ hab hb
      have ha' : a < xs.length := by omega
      have hb' : b < xs.length := by omega
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left ha', List.getElem?_append_left hb']
      simpa [List.getD_eq_getElem?_getD] using hinc_xs a b hab hb
  · by_cases ht1 : t = 1
    · subst ht1
      simp only [stateAfter, repAt, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
      constructor
      · have h := reverseBlock_two xs.reverse [u] y z
        simpa [hrev_len, List.append_assoc] using h
      · intro a b ha hab hb
        have ha' : a = xs.reverse.length := by omega
        have hb' : b = xs.reverse.length + 1 := by omega
        rw [ha', hb']
        have heq : xs.reverse ++ [y, z, u] = xs.reverse ++ [y, z] ++ [u] := by simp [List.append_assoc]
        have hgd := getD_append_two xs.reverse [u] y z
        rw [heq, hgd.1, hgd.2]; exact hyz
    · by_cases ht2 : t = 2
      · subst ht2
        simp only [stateAfter, repAt, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
        constructor
        · have h := reverseBlock_two (xs.reverse.take (c - 1)) [y, u] (xs.getD 0 0) z
          rw [htake_len] at h
          have heq : xs.reverse ++ [z, y, u] = xs.reverse.take (c - 1) ++ [xs.getD 0 0, z] ++ [y, u] := by
            conv_lhs => rw [hrev_last]
            simp [List.append_assoc]
          rw [heq]; simpa [List.append_assoc] using h
        · intro a b ha hab hb
          have ha' : a = (xs.reverse.take (c - 1)).length := by omega
          have hb' : b = (xs.reverse.take (c - 1)).length + 1 := by omega
          have heq : xs.reverse ++ [z, y, u] = xs.reverse.take (c - 1) ++ [xs.getD 0 0, z] ++ [y, u] := by
            conv_lhs => rw [hrev_last]
            simp [List.append_assoc]
          rw [heq, ha', hb']
          have hgd := getD_append_two (xs.reverse.take (c - 1)) [y, u] (xs.getD 0 0) z
          rw [hgd.1, hgd.2]
          exact (hxs_y 0 (by omega)).trans hyz
      · by_cases ht3 : t = 3
        · subst ht3
          simp only [stateAfter, repAt, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
          constructor
          · have h := reverseBlock_two (xs.reverse.take (c - 1) ++ [z]) [u] (xs.getD 0 0) y
            have hlen : (xs.reverse.take (c - 1) ++ [z]).length = c := by simp [htake_len]; omega
            rw [hlen] at h
            simpa [List.append_assoc] using h
          · intro a b ha hab hb
            have hlen : (xs.reverse.take (c - 1) ++ [z]).length = c := by simp [htake_len]; omega
            have ha' : a = (xs.reverse.take (c - 1) ++ [z]).length := by omega
            have hb' : b = (xs.reverse.take (c - 1) ++ [z]).length + 1 := by omega
            have heq : xs.reverse.take (c - 1) ++ [z, xs.getD 0 0, y, u] =
                (xs.reverse.take (c - 1) ++ [z]) ++ [xs.getD 0 0, y] ++ [u] := by simp [List.append_assoc]
            rw [heq, ha', hb']
            have hgd := getD_append_two (xs.reverse.take (c - 1) ++ [z]) [u] (xs.getD 0 0) y
            rw [hgd.1, hgd.2]
            exact hxs_y 0 (by omega)
        · by_cases ht4 : t = 4
          · subst ht4
            simp only [stateAfter, repAt, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
            constructor
            · have h := reverseBlock_two (xs.reverse.take (c - 1) ++ [z, y]) [] (xs.getD 0 0) u
              have hlen : (xs.reverse.take (c - 1) ++ [z, y]).length = c + 1 := by simp [htake_len]; omega
              rw [hlen] at h
              simpa [List.append_assoc] using h
            · intro a b ha hab hb
              have hlen : (xs.reverse.take (c - 1) ++ [z, y]).length = c + 1 := by simp [htake_len]; omega
              have ha' : a = (xs.reverse.take (c - 1) ++ [z, y]).length := by omega
              have hb' : b = (xs.reverse.take (c - 1) ++ [z, y]).length + 1 := by omega
              have heq : xs.reverse.take (c - 1) ++ [z, y, xs.getD 0 0, u] =
                  (xs.reverse.take (c - 1) ++ [z, y]) ++ [xs.getD 0 0, u] ++ [] := by simp [List.append_assoc]
              rw [heq, ha', hb']
              have hgd := getD_append_two (xs.reverse.take (c - 1) ++ [z, y]) [] (xs.getD 0 0) u
              rw [hgd.1, hgd.2]
              exact ((hxs_y 0 (by omega)).trans hyz).trans hzu
          · by_cases ht5 : t = 5
            · subst ht5
              simp only [stateAfter, repAt, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd,
                show (6 : ℕ) < 3 * c + 4 by omega, Nat.sub_self, Nat.zero_div, Nat.zero_mod,
                Nat.sub_zero, hrev_drop]
              constructor
              · have h := reverseBlock_two (xs.reverse.take (c - 1) ++ [z]) [xs.getD 0 0] y u
                have hlen : (xs.reverse.take (c - 1) ++ [z]).length = c := by simp [htake_len]; omega
                rw [hlen] at h
                simpa [List.append_assoc] using h
              · intro a b ha hab hb
                have hlen : (xs.reverse.take (c - 1) ++ [z]).length = c := by simp [htake_len]; omega
                have ha' : a = (xs.reverse.take (c - 1) ++ [z]).length := by omega
                have hb' : b = (xs.reverse.take (c - 1) ++ [z]).length + 1 := by omega
                have heq : xs.reverse.take (c - 1) ++ [z, y, u, xs.getD 0 0] =
                    (xs.reverse.take (c - 1) ++ [z]) ++ [y, u] ++ [xs.getD 0 0] := by simp [List.append_assoc]
                rw [heq, ha', hb']
                have hgd := getD_append_two (xs.reverse.take (c - 1) ++ [z]) [xs.getD 0 0] y u
                rw [hgd.1, hgd.2]
                exact hyz.trans hzu
            · by_cases ht_last : t = 3 * c + 3
              · subst ht_last
                have hdiv : (3 * c + 3 - 6) / 3 = c - 1 := by omega
                have hmod : (3 * c + 3 - 6) % 3 = 0 := by omega
                have hk0 : c - 1 - (c - 1) = 0 := Nat.sub_self _
                rw [repAt_last hc]
                have hne : ¬ (3 * c + 3 = 0) ∧ ¬ (3 * c + 3 = 1) ∧ ¬ (3 * c + 3 = 2) ∧
                    ¬ (3 * c + 3 = 3) ∧ ¬ (3 * c + 3 = 4) ∧ ¬ (3 * c + 3 = 5) := by omega
                simp only [stateAfter, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
                  hne.2.2.2.2.2, show 3 * c + 3 < 3 * c + 4 by omega, hdiv, hmod, hk0,
                  ↓reduceIte, List.take_zero, List.drop_zero, List.nil_append,
                  show ¬ (3 * c + 3 + 1 = 0) by omega, show ¬ (3 * c + 3 + 1 = 1) by omega,
                  show ¬ (3 * c + 3 + 1 = 2) by omega, show ¬ (3 * c + 3 + 1 = 3) by omega,
                  show ¬ (3 * c + 3 + 1 = 4) by omega, show ¬ (3 * c + 3 + 1 = 5) by omega,
                  show ¬ (3 * c + 3 + 1 < 3 * c + 4) by omega]
                constructor
                · have h := reverseBlock_two [] (y :: xs.reverse) z u
                  simpa [List.append_assoc] using h
                · intro a b ha hab hb
                  have ha' : a = ([] : List ℕ).length := by simp; omega
                  have hb' : b = ([] : List ℕ).length + 1 := by simp; omega
                  have heq : [z, u, y] ++ xs.reverse = [] ++ [z, u] ++ (y :: xs.reverse) := rfl
                  rw [heq, ha', hb']
                  have hgd := getD_append_two [] (y :: xs.reverse) z u
                  rw [hgd.1, hgd.2]; exact hzu
              · -- Loop body: 6 ≤ t < 3 * c + 3
                have ht_ge6 : 6 ≤ t := by omega
                have ht_lt : t < 3 * c + 3 := by omega
                set m := (t - 6) / 3 with hm_def
                set r := (t - 6) % 3 with hr_def
                set k := c - 1 - m with hk_def
                have hm_lt : m < c - 1 := by omega
                have hk_ge1 : 1 ≤ k := by omega
                have hk_le : k ≤ xs.reverse.length := by omega
                have ha_lt_y : xs.reverse.getD (k - 1) 0 < y := by
                  rw [rev_getD_eq xs (by omega)]
                  exact hxs_y _ (by omega)
                have hne_t : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 5 := by omega
                have hne_t1 : t + 1 ≠ 0 ∧ t + 1 ≠ 1 ∧ t + 1 ≠ 2 ∧ t + 1 ≠ 3 ∧ t + 1 ≠ 4 ∧ t + 1 ≠ 5 := by omega
                have hlt_t1 : t + 1 < 3 * c + 4 := by omega
                have htk_len : (xs.reverse.take (k - 1)).length = k - 1 := by simp [hrev_len]; omega
                rw [repAt_ge6 ht_ge6 ht_lt]
                have hmod3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                rcases hmod3 with hr0 | hr1 | hr2
                · -- r = 0 -> r = 1 (same m)
                  have hm1 : (t + 1 - 6) / 3 = m := by omega
                  have hr1' : (t + 1 - 6) % 3 = 1 := by omega
                  simp only [stateAfter, hne_t.1, hne_t.2.1, hne_t.2.2.1, hne_t.2.2.2.1,
                    hne_t.2.2.2.2.1, hne_t.2.2.2.2.2, hne_t1.1, hne_t1.2.1, hne_t1.2.2.1,
                    hne_t1.2.2.2.1, hne_t1.2.2.2.2.1, hne_t1.2.2.2.2.2, ht, hlt_t1,
                    ← hm_def, ← hr_def, ← hk_def, hr0, hm1, hr1', ↓reduceIte, one_ne_zero]
                  have heq_st : xs.reverse.take k ++ [z, u, y] ++ xs.reverse.drop k =
                      xs.reverse.take (k - 1) ++ [xs.reverse.getD (k - 1) 0, z] ++ ([u, y] ++ xs.reverse.drop k) := by
                    rw [take_split_last xs.reverse k hk_ge1 hk_le]
                    simp [List.append_assoc]
                  have hslot : c - 2 - m + 0 = (xs.reverse.take (k - 1)).length := by omega
                  constructor
                  · rw [heq_st, hslot, reverseBlock_two]; simp [List.append_assoc]
                  · intro a b ha hab hb
                    have ha' : a = (xs.reverse.take (k - 1)).length := by omega
                    have hb' : b = (xs.reverse.take (k - 1)).length + 1 := by omega
                    rw [heq_st, ha', hb']
                    have hgd := getD_append_two (xs.reverse.take (k - 1)) ([u, y] ++ xs.reverse.drop k)
                      (xs.reverse.getD (k - 1) 0) z
                    rw [hgd.1, hgd.2]; exact ha_lt_y.trans hyz
                · -- r = 1 -> r = 2 (same m)
                  have hm1 : (t + 1 - 6) / 3 = m := by omega
                  have hr2' : (t + 1 - 6) % 3 = 2 := by omega
                  simp only [stateAfter, hne_t.1, hne_t.2.1, hne_t.2.2.1, hne_t.2.2.2.1,
                    hne_t.2.2.2.2.1, hne_t.2.2.2.2.2, hne_t1.1, hne_t1.2.1, hne_t1.2.2.1,
                    hne_t1.2.2.2.1, hne_t1.2.2.2.2.1, hne_t1.2.2.2.2.2, ht, hlt_t1,
                    ← hm_def, ← hr_def, ← hk_def, hr1, hm1, hr2', ↓reduceIte, Nat.reduceEqDiff]
                  have heq_st : xs.reverse.take (k - 1) ++ [z, xs.reverse.getD (k - 1) 0, u, y] ++ xs.reverse.drop k =
                      (xs.reverse.take (k - 1) ++ [z]) ++ [xs.reverse.getD (k - 1) 0, u] ++ ([y] ++ xs.reverse.drop k) := by
                    simp [List.append_assoc]
                  have hslot : c - 2 - m + 1 = (xs.reverse.take (k - 1) ++ [z]).length := by simp [htk_len]; omega
                  constructor
                  · rw [heq_st, hslot, reverseBlock_two]; simp [List.append_assoc]
                  · intro a b ha hab hb
                    have ha' : a = (xs.reverse.take (k - 1) ++ [z]).length := by omega
                    have hb' : b = (xs.reverse.take (k - 1) ++ [z]).length + 1 := by omega
                    rw [heq_st, ha', hb']
                    have hgd := getD_append_two (xs.reverse.take (k - 1) ++ [z]) ([y] ++ xs.reverse.drop k)
                      (xs.reverse.getD (k - 1) 0) u
                    rw [hgd.1, hgd.2]; exact (ha_lt_y.trans hyz).trans hzu
                · -- r = 2 -> m + 1, r = 0
                  have hm1 : (t + 1 - 6) / 3 = m + 1 := by omega
                  have hr0' : (t + 1 - 6) % 3 = 0 := by omega
                  have hk1 : c - 1 - (m + 1) = k - 1 := by omega
                  simp only [stateAfter, hne_t.1, hne_t.2.1, hne_t.2.2.1, hne_t.2.2.2.1,
                    hne_t.2.2.2.2.1, hne_t.2.2.2.2.2, hne_t1.1, hne_t1.2.1, hne_t1.2.2.1,
                    hne_t1.2.2.2.1, hne_t1.2.2.2.2.1, hne_t1.2.2.2.2.2, ht, hlt_t1,
                    ← hm_def, ← hr_def, ← hk_def, hr2, hm1, hr0', hk1, ↓reduceIte, Nat.reduceEqDiff]
                  have heq_st : xs.reverse.take (k - 1) ++ [z, u, xs.reverse.getD (k - 1) 0, y] ++ xs.reverse.drop k =
                      (xs.reverse.take (k - 1) ++ [z, u]) ++ [xs.reverse.getD (k - 1) 0, y] ++ xs.reverse.drop k := by
                    simp [List.append_assoc]
                  have hslot : c - 2 - m + 2 = (xs.reverse.take (k - 1) ++ [z, u]).length := by simp [htk_len]; omega
                  constructor
                  · rw [heq_st, hslot, reverseBlock_two, drop_split_head xs.reverse k hk_ge1 hk_le]
                    simp [List.append_assoc]
                  · intro a b ha hab hb
                    have ha' : a = (xs.reverse.take (k - 1) ++ [z, u]).length := by omega
                    have hb' : b = (xs.reverse.take (k - 1) ++ [z, u]).length + 1 := by omega
                    rw [heq_st, ha', hb']
                    have hgd := getD_append_two (xs.reverse.take (k - 1) ++ [z, u]) (xs.reverse.drop k)
                      (xs.reverse.getD (k - 1) 0) y
                    rw [hgd.1, hgd.2]; exact ha_lt_y

private lemma foldl_rep_take {c : ℕ} (hc : 2 ≤ c) {xs : List ℕ} (hxs : xs.length = c)
    {y z u : ℕ}
    (hinc_xs : ∀ a b : ℕ, a < b → b < c → xs.getD a 0 < xs.getD b 0)
    (hxs_y : ∀ a : ℕ, a < c → xs.getD a 0 < y)
    (hyz : y < z) (hzu : z < u) :
    ∀ t : ℕ, t ≤ 3 * c + 4 →
      ((rep c).take t).foldl reverseBlock (xs ++ [y, z, u]) = stateAfter c xs y z u t := by
  intro t
  induction t with
  | zero =>
      intro _; simp [stateAfter]
  | succ t ih =>
      intro ht
      have hlt : t < (rep c).length := by rw [rep_length]; omega
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, ih (by omega),
          List.foldl_cons, List.foldl_nil, rep_getElem c t hlt]
      exact (stateAfter_step hc hxs hinc_xs hxs_y hyz hzu (by omega)).1

private lemma foldl_rep_eq_reverse {c : ℕ} (hc : 2 ≤ c) {mid : List ℕ} (hmid : mid.length = c + 3)
    (hinc : ∀ a b : ℕ, a < b → b < c + 3 → mid.getD a 0 < mid.getD b 0) :
    (rep c).foldl reverseBlock mid = mid.reverse ∧
    ∀ t : ℕ, (ht : t < 3 * c + 4) →
      ∀ a b : ℕ, (repAt c t).startSlot ≤ a → a < b → b < (repAt c t).startSlot + (repAt c t).width →
        (((rep c).take t).foldl reverseBlock mid).getD a 0 <
          (((rep c).take t).foldl reverseBlock mid).getD b 0 := by
  let xs := mid.take c
  let y := mid.getD c 0
  let z := mid.getD (c + 1) 0
  let u := mid.getD (c + 2) 0
  have hxs : xs.length = c := by simp [xs, hmid]
  have hmid_eq : mid = xs ++ [y, z, u] := by
    refine List.ext_getElem (by simp [hmid, hxs]) fun i h1 h2 => ?_
    have hi : i < c + 3 := by omega
    by_cases hlt : i < c
    · rw [List.getElem_append_left (by omega)]
      simp [xs]
    · rw [List.getElem_append_right (by omega)]
      have hc0 : c < mid.length := by omega
      have hc1 : c + 1 < mid.length := by omega
      have hc2 : c + 2 < mid.length := by omega
      have hcases : i = c ∨ i = c + 1 ∨ i = c + 2 := by omega
      rcases hcases with rfl | rfl | rfl <;>
        simp [hxs, y, z, u, List.getD_eq_getElem?_getD, hc0, hc1, hc2]
  have hxs_getD : ∀ a : ℕ, a < c → xs.getD a 0 = mid.getD a 0 := fun a ha => by
    simp [xs, List.getD_eq_getElem?_getD, ha, show a < mid.length by omega]
  have hinc_xs : ∀ a b : ℕ, a < b → b < c → xs.getD a 0 < xs.getD b 0 := fun a b hab hb => by
    rw [hxs_getD a (by omega), hxs_getD b hb]; exact hinc a b hab (by omega)
  have hxs_y : ∀ a : ℕ, a < c → xs.getD a 0 < y := fun a ha => by
    rw [hxs_getD a ha]; exact hinc a c ha (by omega)
  have hyz : y < z := hinc c (c + 1) (by omega) (by omega)
  have hzu : z < u := hinc (c + 1) (c + 2) (by omega) (by omega)
  constructor
  · rw [hmid_eq]
    have hfull := foldl_rep_take hc hxs hinc_xs hxs_y hyz hzu (3 * c + 4) (le_refl _)
    rw [List.take_of_length_le (by rw [rep_length])] at hfull
    rw [hfull]
    unfold stateAfter
    have hne : 3 * c + 4 ≠ 0 ∧ 3 * c + 4 ≠ 1 ∧ 3 * c + 4 ≠ 2 ∧ 3 * c + 4 ≠ 3 ∧
        3 * c + 4 ≠ 4 ∧ 3 * c + 4 ≠ 5 := by omega
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
      lt_irrefl, ↓reduceIte, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
  · intro t ht a b ha hab hb
    rw [hmid_eq, foldl_rep_take hc hxs hinc_xs hxs_y hyz hzu t (by omega)]
    exact (stateAfter_step hc hxs hinc_xs hxs_y hyz hzu ht).2 a b ha hab hb

/-! ### Part 3: Completeness of `word'` -/

private lemma complete_replace {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (j : Fin word.length) (hw : 5 ≤ (word.get j).width) :
    let s := (word.get j).startSlot
    let c := (word.get j).width - 3
    let word' := word.take j.val ++ shiftWord s (rep c) ++ word.drop (j.val + 1)
    Complete n word' := by
  intro s c word'
  have hj_prop := hC.1 j
  dsimp only at hj_prop
  obtain ⟨_, hsw_le, hinc_j⟩ := hj_prop
  have hc : 2 ≤ c := by omega
  have hw_eq : (word.get j).width = c + 3 := by omega
  have hsc3 : s + (c + 3) ≤ n := by omega
  let ord_j := (word.take j.val).foldl reverseBlock (List.range n)
  have hord_len : ord_j.length = n := by
    rw [foldl_reverseBlock_length, List.length_range]
  let pre := ord_j.take s
  let mid := (ord_j.drop s).take (c + 3)
  let suf := ord_j.drop (s + (c + 3))
  have hpre_len : pre.length = s := by simp [pre, hord_len]; omega
  have hmid_len : mid.length = c + 3 := by simp [mid, hord_len]; omega
  have hord_eq : ord_j = pre ++ mid ++ suf := by
    dsimp [pre, mid, suf]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hmid_getD : ∀ a : ℕ, a < c + 3 → mid.getD a 0 = ord_j.getD (s + a) 0 := by
    intro a ha
    have h1 : a < mid.length := by omega
    have h2 : s + a < ord_j.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some, mid, List.getElem_take, List.getElem_drop]
  have hmid_inc : ∀ a b : ℕ, a < b → b < c + 3 → mid.getD a 0 < mid.getD b 0 := by
    intro a b hab hb
    rw [hmid_getD a (by omega), hmid_getD b hb]
    exact hinc_j (s + a) (s + b) (by omega) (by omega) (by omega)
  obtain ⟨hrep_rev, hrep_inc⟩ := foldl_rep_eq_reverse hc hmid_len hmid_inc
  have hrep_bounds : ∀ cr ∈ rep c, cr.startSlot + cr.width ≤ mid.length := by
    intro cr hcr
    rw [hmid_len]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcr
    rw [rep_getElem c i hi]
    exact (repAt_bounds hc (by rw [rep_length] at hi; exact hi)).2
  have hfold_shift_full :
      (shiftWord s (rep c)).foldl reverseBlock ord_j = reverseBlock ord_j (word.get j) := by
    rw [hord_eq, ← hpre_len, foldl_shiftWord_block pre mid suf (rep c) hrep_bounds, hrep_rev]
    rw [← hord_eq]
    unfold reverseBlock
    rw [hw_eq]
  have hword_decomp : word = word.take j.val ++ [word.get j] ++ word.drop (j.val + 1) := by
    have hget : word.get j = word[j.val] := List.get_eq_getElem
    rw [hget]
    simp
  have htake_len : (word.take j.val).length = j.val := by simp [j.isLt.le]
  have hshift_len : (shiftWord s (rep c)).length = 3 * c + 4 := by
    rw [shiftWord_length, rep_length]
  have hword'_len : word'.length = word.length + (3 * c + 3) := by
    dsimp [word']
    simp only [List.length_append, List.length_take, shiftWord_length, rep_length, List.length_drop]
    have := j.isLt
    omega
  constructor
  · intro i
    dsimp only
    by_cases hi1 : i.val < j.val
    · -- Before j: identical prefix and crossing
      have htake_eq : word'.take i.val = word.take i.val := by
        have hgen : ∀ k ≤ j.val, word'.take k = word.take k := fun k hk => by
          dsimp [word']
          rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_take,
              min_eq_left hk]
        exact hgen i.val hi1.le
      have hget_eq : word'.get i = word.get ⟨i.val, by omega⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        have hgen : ∀ (k : ℕ) (hk1 : k < word'.length) (hk2 : k < word.length),
            k < j.val → word'[k]'hk1 = word[k]'hk2 := fun k hk1 hk2 hkj => by
          dsimp [word']
          rw [List.getElem_append_left (by simp [htake_len, hshift_len]; omega),
              List.getElem_append_left (by omega), List.getElem_take]
        exact hgen i.val i.isLt (by omega) hi1
      rw [htake_eq, hget_eq]
      exact hC.1 ⟨i.val, by omega⟩
    · by_cases hi2 : i.val < j.val + (3 * c + 4)
      · -- Inside shiftWord s (rep c)
        set t := i.val - j.val with ht_def
        have ht_lt : t < 3 * c + 4 := by omega
        have hget_eq : word'.get i = shiftCrossing s (repAt c t) := by
          rw [List.get_eq_getElem]
          have hgen : ∀ (k : ℕ) (hk1 : k < word'.length),
              j.val ≤ k → k < j.val + (3 * c + 4) →
              word'[k]'hk1 = shiftCrossing s (repAt c (k - j.val)) := fun k hk1 h1 h2 => by
            dsimp [word']
            rw [List.getElem_append_left (by simp [htake_len, hshift_len]; omega),
                List.getElem_append_right (by omega)]
            simp only [htake_len, shiftWord_getElem, rep_getElem]
          exact hgen i.val i.isLt (by omega) hi2
        have htake_eq : word'.take i.val = word.take j.val ++ shiftWord s ((rep c).take t) := by
          have hgen : ∀ k : ℕ, j.val ≤ k → k < j.val + (3 * c + 4) →
              word'.take k = word.take j.val ++ shiftWord s ((rep c).take (k - j.val)) := fun k h1 h2 => by
            dsimp [word']
            rw [List.take_append_of_le_length (by simp [htake_len, hshift_len]; omega),
                List.take_append, List.take_of_length_le (by omega), htake_len]
            congr 1
            simp [shiftWord, List.map_take]
          exact hgen i.val (by omega) hi2
        have hbounds_t : ∀ cr ∈ (rep c).take t, cr.startSlot + cr.width ≤ mid.length :=
          fun cr hcr => hrep_bounds cr (List.mem_of_mem_take hcr)
        have hord_i : (word'.take i.val).foldl reverseBlock (List.range n) =
            pre ++ (((rep c).take t).foldl reverseBlock mid) ++ suf := by
          rw [htake_eq, List.foldl_append]
          change (shiftWord s ((rep c).take t)).foldl reverseBlock ord_j = _
          rw [hord_eq, ← hpre_len]
          exact foldl_shiftWord_block pre mid suf ((rep c).take t) hbounds_t
        have hmid_t_len : (((rep c).take t).foldl reverseBlock mid).length = c + 3 := by
          rw [foldl_reverseBlock_length, hmid_len]
        obtain ⟨hw_ge, hsw_t⟩ := repAt_bounds hc ht_lt
        rw [hget_eq, hord_i]
        refine ⟨hw_ge, by simp [shiftCrossing]; omega, ?_⟩
        intro a b ha hab hb
        simp only [shiftCrossing] at ha hb
        have ha' : a - s < (((rep c).take t).foldl reverseBlock mid).length := by omega
        have hb' : b - s < (((rep c).take t).foldl reverseBlock mid).length := by omega
        have hgetD_mid : ∀ x : ℕ, s ≤ x → x - s < (((rep c).take t).foldl reverseBlock mid).length →
            (pre ++ (((rep c).take t).foldl reverseBlock mid) ++ suf).getD x 0 =
              (((rep c).take t).foldl reverseBlock mid).getD (x - s) 0 := by
          intro x hxs hxlt
          have hxl : x < (pre ++ (((rep c).take t).foldl reverseBlock mid) ++ suf).length := by
            simp [hpre_len]; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hxl, List.getElem?_eq_getElem hxlt]
          simp only [Option.getD_some, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          simp [hpre_len]
        rw [hgetD_mid a (by omega) ha', hgetD_mid b (by omega) hb']
        exact hrep_inc t ht_lt (a - s) (b - s) (by omega) (by omega) (by omega)
      · -- After shiftWord s (rep c): identical state and crossing to word[i - (3c + 3)]!
        set i0 := i.val - (3 * c + 3) with hi0_def
        have hi0_lt : i0 < word.length := by omega
        have hi0_gt : j.val < i0 := by omega
        have hget_eq : word'.get i = word.get ⟨i0, hi0_lt⟩ := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          have hgen : ∀ (k : ℕ) (hk1 : k < word'.length) (hk2 : k - (3 * c + 3) < word.length),
              j.val + (3 * c + 4) ≤ k → word'[k]'hk1 = word[k - (3 * c + 3)]'hk2 := fun k hk1 hk2 hkj => by
            dsimp [word']
            rw [List.getElem_append_right (by simp [htake_len, hshift_len]; omega),
                List.getElem_drop]
            congr 1
            simp only [List.length_append, htake_len, hshift_len]
            omega
          exact hgen i.val i.isLt hi0_lt (by omega)
        have htake_word' : word'.take i.val =
            word.take j.val ++ shiftWord s (rep c) ++ (word.drop (j.val + 1)).take (i0 - (j.val + 1)) := by
          have hgen : ∀ k : ℕ, j.val + (3 * c + 4) ≤ k →
              word'.take k = word.take j.val ++ shiftWord s (rep c) ++
                (word.drop (j.val + 1)).take (k - (3 * c + 3) - (j.val + 1)) := fun k hk => by
            dsimp [word']
            rw [List.take_append, List.take_of_length_le (by simp [htake_len, hshift_len]; omega)]
            congr 1
            simp only [List.length_append, htake_len, hshift_len]
            congr 1; omega
          exact hgen i.val (by omega)
        have htake_word : word.take i0 =
            word.take j.val ++ [word.get j] ++ (word.drop (j.val + 1)).take (i0 - (j.val + 1)) := by
          conv_lhs => rw [hword_decomp]
          rw [List.take_append, List.take_of_length_le (by simp; omega)]
          congr 1
          simp
        have hord_eq_after : (word'.take i.val).foldl reverseBlock (List.range n) =
            (word.take i0).foldl reverseBlock (List.range n) := by
          rw [htake_word', htake_word, List.foldl_append, List.foldl_append,
              List.foldl_append, List.foldl_append]
          congr 1
        rw [hget_eq, hord_eq_after]
        exact hC.1 ⟨i0, hi0_lt⟩
  · -- Final order equals (List.range n).reverse
    have hfold_eq : word'.foldl reverseBlock (List.range n) = word.foldl reverseBlock (List.range n) := by
      dsimp [word']
      conv_rhs => rw [hword_decomp]
      rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
      congr 1
    rw [hfold_eq]
    exact hC.2

/-! ### Part 4: Triangle Accounting (`triangleCount n word ≤ triangleCount n word'`) -/

private lemma repAt_no_close_outside {s c gap t : ℕ} (hc : 2 ≤ c) (ht : t < 3 * c + 4)
    (hnc : ¬ (s ≤ gap ∧ gap + 1 < s + (c + 3))) :
    ¬ ClosesFace (shiftCrossing s (repAt c t)) gap := by
  obtain ⟨hw, hsw⟩ := repAt_bounds hc ht
  unfold ClosesFace shiftCrossing
  dsimp only
  omega

private lemma repAt_no_touch_outside {s c gap t : ℕ} (hc : 2 ≤ c) (ht : t < 3 * c + 4)
    (hnc : ¬ (s ≤ gap ∧ gap + 1 < s + (c + 3)))
    (hnl : gap + 1 ≠ s) (hnr : gap + 1 ≠ s + (c + 3)) :
    ¬ TouchesFace (shiftCrossing s (repAt c t)) gap := by
  obtain ⟨hw, hsw⟩ := repAt_bounds hc ht
  unfold TouchesFace shiftCrossing
  dsimp only
  omega

private lemma repAt_touch_right_iff {s c gap t : ℕ} (hc : 2 ≤ c) (ht : t < 3 * c + 4)
    (hr : gap + 1 = s + (c + 3)) :
    TouchesFace (shiftCrossing s (repAt c t)) gap ↔ t = 4 := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => unfold TouchesFace shiftCrossing repAt; simp; omega
  | n + 6 =>
      by_cases hlt : n + 6 < 3 * c + 3
      · rw [repAt_ge6 (by omega) hlt]; unfold TouchesFace shiftCrossing; simp; omega
      · have heq : n + 6 = 3 * c + 3 := by omega
        rw [heq, repAt_last hc]; unfold TouchesFace shiftCrossing; simp; omega

private lemma repAt_internal_g {s c g t : ℕ} (hc : 2 ≤ c) (hg : g < c - 1)
    (ht0 : 0 < t) (htl : t < 6 + 3 * (c - 2 - g)) :
    ¬ ClosesFace (shiftCrossing s (repAt c t)) (s + g) ∧
    (TouchesFace (shiftCrossing s (repAt c t)) (s + g) ↔
      t = if g = c - 2 then 2 else 6 + 3 * (c - 3 - g)) := by
  match t with
  | 0 => omega
  | 1 => unfold ClosesFace TouchesFace shiftCrossing repAt; by_cases hgc : g = c - 2 <;> simp [hgc] <;> omega
  | 2 => unfold ClosesFace TouchesFace shiftCrossing repAt; by_cases hgc : g = c - 2 <;> simp [hgc] <;> omega
  | 3 => unfold ClosesFace TouchesFace shiftCrossing repAt; by_cases hgc : g = c - 2 <;> simp [hgc] <;> omega
  | 4 => unfold ClosesFace TouchesFace shiftCrossing repAt; by_cases hgc : g = c - 2 <;> simp [hgc] <;> omega
  | 5 => unfold ClosesFace TouchesFace shiftCrossing repAt; by_cases hgc : g = c - 2 <;> simp [hgc] <;> omega
  | n + 6 =>
      rw [repAt_ge6 (by omega) (by omega)]
      unfold ClosesFace TouchesFace shiftCrossing
      simp only
      split_ifs <;> omega

private lemma triangle_unique_straddling {word : List Crossing} {gap : ℕ} {j f1 l1 f2 l2 : Fin word.length}
    (ht1 : Triangle word gap f1 l1) (ht2 : Triangle word gap f2 l2)
    (h1 : f1 < j ∧ j < l1) (h2 : f2 < j ∧ j < l2) :
    f1 = f2 ∧ l1 = l2 := by
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ht1.2.2.2.1 f2 hlt (h2.1.trans h1.2) ht2.2.1
    · exact ht2.2.2.2.1 f1 hlt (h1.1.trans h2.2) ht1.2.1
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ht2.2.2.2.1 l1 (h2.1.trans h1.2) hlt ht1.2.2.1
    · exact ht1.2.2.2.1 l2 (h1.1.trans h2.2) hlt ht2.2.2.1

private lemma triangle_unique_of_last {word : List Crossing} {gap : ℕ} {f1 f2 l : Fin word.length}
    (ht1 : Triangle word gap f1 l) (ht2 : Triangle word gap f2 l) : f1 = f2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ht1.2.2.2.1 f2 hlt ht2.1 ht2.2.1
  · exact ht2.2.2.2.1 f1 hlt ht1.1 ht1.2.1

private lemma triangle_unique_of_first {word : List Crossing} {gap : ℕ} {f l1 l2 : Fin word.length}
    (ht1 : Triangle word gap f l1) (ht2 : Triangle word gap f l2) : l1 = l2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ht2.2.2.2.1 l1 ht1.1 hlt ht1.2.2.1
  · exact ht1.2.2.2.1 l2 ht2.1 hlt ht2.2.2.1

private lemma triangleCount_replace {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (j : Fin word.length) (hw : 5 ≤ (word.get j).width) :
    let s := (word.get j).startSlot
    let c := (word.get j).width - 3
    let word' := word.take j.val ++ shiftWord s (rep c) ++ word.drop (j.val + 1)
    triangleCount n word ≤ triangleCount n word' := by
  classical
  intro s c word'
  have hj_prop := hC.1 j
  dsimp only at hj_prop
  have hsw_le : s + (word.get j).width ≤ n := hj_prop.2.1
  have hc : 2 ≤ c := by omega
  have hw_eq : (word.get j).width = c + 3 := by omega
  have hsc3 : s + (c + 3) ≤ n := by omega
  have htake_len : (word.take j.val).length = j.val := by simp [j.isLt.le]
  have hshift_len : (shiftWord s (rep c)).length = 3 * c + 4 := by
    rw [shiftWord_length, rep_length]
  have hlen' : word'.length = word.length + (3 * c + 3) := by
    dsimp [word']
    simp only [List.length_append, List.length_take, shiftWord_length, rep_length, List.length_drop]
    have := j.isLt
    omega
  -- Element access lemmas for word'
  have hget_lt : ∀ (i : Fin word'.length) (hi : i.val < j.val),
      word'.get i = word.get ⟨i.val, by have := j.isLt; omega⟩ := by
    intro i hi
    rw [List.get_eq_getElem, List.get_eq_getElem]
    have hgen : ∀ (k : ℕ) (hk1 : k < word'.length) (hk2 : k < word.length),
        k < j.val → word'[k]'hk1 = word[k]'hk2 := fun k hk1 hk2 hkj => by
      dsimp [word']
      rw [List.getElem_append_left (by simp [htake_len, hshift_len]; omega),
          List.getElem_append_left (by omega), List.getElem_take]
    exact hgen i.val i.isLt (by have := j.isLt; omega) hi
  have hget_mid : ∀ (i : Fin word'.length), j.val ≤ i.val → i.val < j.val + (3 * c + 4) →
      word'.get i = shiftCrossing s (repAt c (i.val - j.val)) := by
    intro i h1 h2
    rw [List.get_eq_getElem]
    have hgen : ∀ (k : ℕ) (hk1 : k < word'.length),
        j.val ≤ k → k < j.val + (3 * c + 4) →
        word'[k]'hk1 = shiftCrossing s (repAt c (k - j.val)) := fun k hk1 ha hb => by
      dsimp [word']
      rw [List.getElem_append_left (by simp [htake_len, hshift_len]; omega),
          List.getElem_append_right (by omega)]
      simp only [htake_len, shiftWord_getElem, rep_getElem]
    exact hgen i.val i.isLt h1 h2
  have hget_gt : ∀ (i : Fin word'.length) (hi : j.val + (3 * c + 4) ≤ i.val),
      word'.get i = word.get ⟨i.val - (3 * c + 3), by have := i.isLt; omega⟩ := by
    intro i hi
    rw [List.get_eq_getElem, List.get_eq_getElem]
    have hgen : ∀ (k : ℕ) (hk1 : k < word'.length) (hk2 : k - (3 * c + 3) < word.length),
        j.val + (3 * c + 4) ≤ k → word'[k]'hk1 = word[k - (3 * c + 3)]'hk2 := fun k hk1 hk2 hkj => by
      dsimp [word']
      rw [List.getElem_append_right (by simp [htake_len, hshift_len]; omega),
          List.getElem_drop]
      congr 1; simp only [List.length_append, htake_len, hshift_len]; omega
    exact hgen i.val i.isLt (by have := i.isLt; omega) hi
  -- Helper index constructors into Fin word'.length
  let mkOff : ∀ t : ℕ, t < 3 * c + 4 → Fin word'.length := fun t ht =>
    ⟨j.val + t, by have := j.isLt; omega⟩
  have hget_off : ∀ (t : ℕ) (ht : t < 3 * c + 4),
      word'.get (mkOff t ht) = shiftCrossing s (repAt c t) := by
    intro t ht
    rw [hget_mid (mkOff t ht) (by simp [mkOff]) (by simp [mkOff]; omega)]
    simp [mkOff]
  let T_old : Set (Fin (n - 1) × Fin word.length × Fin word.length) :=
    {t | Triangle word t.1.val t.2.1 t.2.2}
  let T_new : Set (Fin (n - 1) × Fin word'.length × Fin word'.length) :=
    {t | Triangle word' t.1.val t.2.1 t.2.2}
  let isLost : Fin (n - 1) × Fin word.length × Fin word.length → Prop := fun t =>
    (t.2.1 < j ∧ j < t.2.2 ∧ t.1.val + 1 = s) ∨
    (t.2.2 = j ∧ (t.1.val = s + (c - 1) ∨ t.1.val = s + (c + 1))) ∨
    (t.2.1 = j ∧ s ≤ t.1.val ∧ t.1.val < s + (c + 2) ∧ t.1.val ≠ s ∧ t.1.val ≠ s + 2)
  let L_old := {t ∈ T_old | isLost t}
  let P_old := {t ∈ T_old | ¬ isLost t}
  -- 1. Lost triangles have ncard ≤ c + 3 via injective key into Fin (c + 3)
  let lostKey : Fin (n - 1) × Fin word.length × Fin word.length → ℕ := fun t =>
    if t.2.1 < j ∧ j < t.2.2 ∧ t.1.val + 1 = s then 0
    else if t.2.2 = j ∧ t.1.val = s + (c - 1) then 1
    else if t.2.2 = j ∧ t.1.val = s + (c + 1) then 2
    else if t.2.1 = j ∧ t.1.val = s + 1 then 3
    else t.1.val - s + 1
  have hL_case : ∀ (g : Fin (n - 1)) (f l : Fin word.length),
      f < l → isLost (g, f, l) →
      (f < j ∧ j < l ∧ g.val + 1 = s ∧ lostKey (g, f, l) = 0) ∨
      (l = j ∧ g.val = s + (c - 1) ∧ lostKey (g, f, l) = 1) ∨
      (l = j ∧ g.val = s + (c + 1) ∧ lostKey (g, f, l) = 2) ∨
      (f = j ∧ g.val = s + 1 ∧ lostKey (g, f, l) = 3) ∨
      (f = j ∧ s + 3 ≤ g.val ∧ g.val < s + (c + 2) ∧ lostKey (g, f, l) = g.val - s + 1 ∧ 4 ≤ lostKey (g, f, l)) := by
    intro g f l hfl hL
    dsimp only [isLost] at hL
    rcases hL with ⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3, h4, h5⟩
    · left; refine ⟨h1, h2, h3, ?_⟩; simp [lostKey, h1, h2, h3]
    · right; left; refine ⟨h1, h2, ?_⟩
      simp [lostKey, h1, h2]
    · right; right; left; refine ⟨h1, h2, ?_⟩
      simp [lostKey, h1, h2]; omega
    · have hne : ¬ l = j := by intro h; rw [h1, h] at hfl; exact lt_irrefl _ hfl
      by_cases hg1 : g.val = s + 1
      · right; right; right; left; refine ⟨h1, hg1, ?_⟩
        simp [lostKey, h1, hne, hg1]
      · right; right; right; right
        have hge3 : s + 3 ≤ g.val := by omega
        have hkv : lostKey (g, f, l) = g.val - s + 1 := by
          simp [lostKey, h1, hne, hg1]
        exact ⟨h1, hge3, h3, hkv, by omega⟩
  have hL_card : L_old.ncard ≤ c + 3 := by
    have hinj : Set.InjOn lostKey L_old := by
      intro t1 ht1 t2 ht2 hkey
      rcases t1 with ⟨g1, f1, l1⟩; rcases t2 with ⟨g2, f2, l2⟩
      obtain ⟨hT1, hL1⟩ := ht1; obtain ⟨hT2, hL2⟩ := ht2
      change Triangle word g1.val f1 l1 at hT1
      change Triangle word g2.val f2 l2 at hT2
      have c1 := hL_case g1 f1 l1 hT1.1 hL1
      have c2 := hL_case g2 f2 l2 hT2.1 hL2
      rcases c1 with ⟨a1, b1, d1, k1⟩ | ⟨a1, d1, k1⟩ | ⟨a1, d1, k1⟩ | ⟨a1, d1, k1⟩ | ⟨a1, d1, d1', k1, k1ge⟩ <;>
      rcases c2 with ⟨a2, b2, d2, k2⟩ | ⟨a2, d2, k2⟩ | ⟨a2, d2, k2⟩ | ⟨a2, d2, k2⟩ | ⟨a2, d2, d2', k2, k2ge⟩
      all_goals try omega
      · have hg : g1 = g2 := Fin.ext (by omega)
        subst hg
        have ⟨hf, hl⟩ := triangle_unique_straddling hT1 hT2 ⟨a1, b1⟩ ⟨a2, b2⟩
        rw [hf, hl]
      · have hg : g1 = g2 := Fin.ext (by omega)
        subst hg; rw [a1] at hT1; rw [a2] at hT2
        have hf := triangle_unique_of_last hT1 hT2
        rw [hf, a1, a2]
      · have hg : g1 = g2 := Fin.ext (by omega)
        subst hg; rw [a1] at hT1; rw [a2] at hT2
        have hf := triangle_unique_of_last hT1 hT2
        rw [hf, a1, a2]
      · have hg : g1 = g2 := Fin.ext (by omega)
        subst hg; rw [a1] at hT1; rw [a2] at hT2
        have hl := triangle_unique_of_first hT1 hT2
        rw [hl, a1, a2]
      · have hg : g1 = g2 := Fin.ext (by omega)
        subst hg; rw [a1] at hT1; rw [a2] at hT2
        have hl := triangle_unique_of_first hT1 hT2
        rw [hl, a1, a2]
    have hsub : lostKey '' L_old ⊆ (Finset.range (c + 3) : Set ℕ) := by
      rintro x ⟨⟨g, f, l⟩, ⟨hT, hL⟩, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      dsimp only [T_old] at hT
      rcases hL_case g f l hT.1 hL with ⟨_, _, _, k⟩ | ⟨_, _, k⟩ | ⟨_, _, k⟩ | ⟨_, _, k⟩ | ⟨_, _, _, k, _⟩ <;> omega
    calc L_old.ncard
        = (lostKey '' L_old).ncard := hinj.ncard_image.symm
      _ ≤ (Finset.range (c + 3) : Set ℕ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = c + 3 := by rw [Set.ncard_coe_finset, Finset.card_range]
  -- 2. Exactly c + 3 brand-new internal triangles inside shiftWord s (rep c)
  let newTri : Fin (c + 3) → Fin (n - 1) × Fin word'.length × Fin word'.length := fun idx =>
    if h1 : idx.val < c - 1 then
      (⟨s + idx.val, by omega⟩, mkOff 0 (by omega), mkOff (6 + 3 * (c - 2 - idx.val)) (by omega))
    else if idx.val = c - 1 then
      (⟨s, by omega⟩, mkOff (3 * c) (by omega), mkOff (3 * c + 3) (by omega))
    else if idx.val = c then
      (⟨s + c, by omega⟩, mkOff 1 (by omega), mkOff 3 (by omega))
    else if idx.val = c + 1 then
      (⟨s + c, by omega⟩, mkOff 3 (by omega), mkOff 5 (by omega))
    else
      (⟨s + c, by omega⟩, mkOff 5 (by omega), mkOff 8 (by omega))
  have hnew_spec : ∀ idx : Fin (c + 3),
      (idx.val < c - 1 ∧ (newTri idx).1.val = s + idx.val ∧ (newTri idx).2.1.val = j.val) ∨
      (idx.val = c - 1 ∧ (newTri idx).2.1.val = j.val + 3 * c) ∨
      (idx.val = c ∧ (newTri idx).2.1.val = j.val + 1) ∨
      (idx.val = c + 1 ∧ (newTri idx).2.1.val = j.val + 3) ∨
      (idx.val = c + 2 ∧ (newTri idx).2.1.val = j.val + 5) := by
    intro idx
    by_cases h1 : idx.val < c - 1
    · left; refine ⟨h1, ?_, ?_⟩ <;> simp [newTri, h1, mkOff]
    · by_cases h2 : idx.val = c - 1
      · right; left; refine ⟨h2, ?_⟩; simp only [newTri, h1, ↓reduceDIte]; simp [h2, mkOff]
      · by_cases h3 : idx.val = c
        · right; right; left; refine ⟨h3, ?_⟩
          simp only [newTri, h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; rfl
        · by_cases h4 : idx.val = c + 1
          · right; right; right; left; refine ⟨h4, ?_⟩
            simp only [newTri, h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; simp only [h4, ↓reduceIte]; rfl
          · right; right; right; right; refine ⟨by have := idx.isLt; omega, ?_⟩
            simp only [newTri, h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; simp only [h4, ↓reduceIte]; rfl
  have hnew_inj : Function.Injective newTri := by
    intro a b hab
    have h1 : (newTri a).1.val = (newTri b).1.val := congrArg (fun p => p.1.val) hab
    have h2 : (newTri a).2.1.val = (newTri b).2.1.val := congrArg (fun p => p.2.1.val) hab
    rcases hnew_spec a with ⟨_, ha1, ha2⟩ | ⟨ha, ha2⟩ | ⟨ha, ha2⟩ | ⟨ha, ha2⟩ | ⟨ha, ha2⟩ <;>
    rcases hnew_spec b with ⟨_, hb1, hb2⟩ | ⟨hb, hb2⟩ | ⟨hb, hb2⟩ | ⟨hb, hb2⟩ | ⟨hb, hb2⟩ <;>
      exact Fin.ext (by omega)
  have hnew_range_card : (Set.range newTri).ncard = c + 3 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hnew_inj, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
  have hnew_sub : Set.range newTri ⊆ T_new := by
    rintro _ ⟨idx, rfl⟩
    change Triangle word' (newTri idx).1.val (newTri idx).2.1 (newTri idx).2.2
    by_cases h1 : idx.val < c - 1
    · simp only [newTri, h1, ↓reduceDIte]
      set g := idx.val with hg_def
      have hlt : mkOff 0 (by omega) < mkOff (6 + 3 * (c - 2 - g)) (by omega) := by
        show j.val + 0 < j.val + (6 + 3 * (c - 2 - g)); omega
      have hcl1 : ClosesFace (word'.get (mkOff 0 (by omega))) (s + g) := by
        rw [hget_off 0 (by omega)]; unfold ClosesFace shiftCrossing repAt; simp; omega
      have hcl2 : ClosesFace (word'.get (mkOff (6 + 3 * (c - 2 - g)) (by omega))) (s + g) := by
        rw [hget_off (6 + 3 * (c - 2 - g)) (by omega), repAt_ge6 (by omega) (by omega)]
        unfold ClosesFace shiftCrossing; dsimp only; omega
      refine ⟨hlt, hcl1, hcl2, ?_, ?_⟩
      · intro k hk1 hk2
        have hk1' : j.val + 0 < k.val := hk1
        have hk2' : k.val < j.val + (6 + 3 * (c - 2 - g)) := hk2
        rw [hget_mid k (by omega) (by omega)]
        exact (repAt_internal_g hc h1 (by omega) (by omega)).1
      · let t0 := if g = c - 2 then 2 else 6 + 3 * (c - 3 - g)
        have ht0_lt : t0 < 3 * c + 4 := by dsimp [t0]; split_ifs <;> omega
        have ht0_pos : 0 < t0 := by dsimp [t0]; split_ifs <;> omega
        have ht0_hi : t0 < 6 + 3 * (c - 2 - g) := by dsimp [t0]; split_ifs <;> omega
        refine ⟨mkOff t0 ht0_lt, ⟨by show j.val + 0 < j.val + t0; omega,
            by show j.val + t0 < j.val + (6 + 3 * (c - 2 - g)); omega, ?_⟩, ?_⟩
        · rw [hget_off t0 ht0_lt]
          exact (repAt_internal_g hc h1 ht0_pos ht0_hi).2.mpr rfl
        · intro k ⟨hk1, hk2, htk⟩
          have hk1' : j.val + 0 < k.val := hk1
          have hk2' : k.val < j.val + (6 + 3 * (c - 2 - g)) := hk2
          rw [hget_mid k (by omega) (by omega)] at htk
          have heq := (repAt_internal_g hc h1 (by omega) (by omega)).2.mp htk
          exact Fin.ext (by dsimp [mkOff, t0] at heq ⊢; omega)
    · simp only [newTri, h1, ↓reduceDIte]
      by_cases h2 : idx.val = c - 1
      · simp only [h2, ↓reduceIte]
        refine ⟨by show j.val + 3 * c < j.val + (3 * c + 3); omega,
          by rw [hget_off (3 * c) (by omega), repAt_ge6 (by omega) (by omega)]; unfold ClosesFace shiftCrossing; dsimp; omega,
          by rw [hget_off (3 * c + 3) (by omega), repAt_last hc]; unfold ClosesFace shiftCrossing; dsimp; omega, ?_, ?_⟩
        · intro k hk1 hk2
          have hk1' : j.val + 3 * c < k.val := hk1
          have hk2' : k.val < j.val + (3 * c + 3) := hk2
          rw [hget_mid k (by omega) (by omega), repAt_ge6 (by omega) (by omega)]
          unfold ClosesFace shiftCrossing; dsimp only; omega
        · refine ⟨mkOff (3 * c + 1) (by omega), ⟨by show j.val + 3 * c < j.val + (3 * c + 1); omega,
            by show j.val + (3 * c + 1) < j.val + (3 * c + 3); omega,
            by rw [hget_off (3 * c + 1) (by omega), repAt_ge6 (by omega) (by omega)]; unfold TouchesFace shiftCrossing; dsimp; omega⟩, ?_⟩
          intro k ⟨hk1, hk2, htk⟩
          have hk1' : j.val + 3 * c < k.val := hk1
          have hk2' : k.val < j.val + (3 * c + 3) := hk2
          rw [hget_mid k (by omega) (by omega), repAt_ge6 (by omega) (by omega)] at htk
          unfold TouchesFace shiftCrossing at htk; dsimp only at htk
          exact Fin.ext (by dsimp [mkOff]; omega)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : idx.val = c
        · simp only [h3, ↓reduceIte]
          refine ⟨by show j.val + 1 < j.val + 3; omega,
            by rw [hget_off 1 (by omega)]; unfold ClosesFace shiftCrossing repAt; simp,
            by rw [hget_off 3 (by omega)]; unfold ClosesFace shiftCrossing repAt; simp, ?_, ?_⟩
          · intro k hk1 hk2
            have hk1' : j.val + 1 < k.val := hk1
            have hk2' : k.val < j.val + 3 := hk2
            have hk_eq : k.val - j.val = 2 := by omega
            rw [hget_mid k (by omega) (by omega), hk_eq]
            unfold ClosesFace shiftCrossing repAt; simp; omega
          · refine ⟨mkOff 2 (by omega), ⟨by show j.val + 1 < j.val + 2; omega,
              by show j.val + 2 < j.val + 3; omega,
              by rw [hget_off 2 (by omega)]; unfold TouchesFace shiftCrossing repAt; simp; omega⟩, ?_⟩
            intro k ⟨hk1, hk2, _⟩
            have hk1' : j.val + 1 < k.val := hk1
            have hk2' : k.val < j.val + 3 := hk2
            exact Fin.ext (by dsimp [mkOff]; omega)
        · simp only [h3, ↓reduceIte]
          by_cases h4 : idx.val = c + 1
          · simp only [h4, ↓reduceIte]
            refine ⟨by show j.val + 3 < j.val + 5; omega,
              by rw [hget_off 3 (by omega)]; unfold ClosesFace shiftCrossing repAt; simp,
              by rw [hget_off 5 (by omega)]; unfold ClosesFace shiftCrossing repAt; simp, ?_, ?_⟩
            · intro k hk1 hk2
              have hk1' : j.val + 3 < k.val := hk1
              have hk2' : k.val < j.val + 5 := hk2
              have hk_eq : k.val - j.val = 4 := by omega
              rw [hget_mid k (by omega) (by omega), hk_eq]
              unfold ClosesFace shiftCrossing repAt; simp
            · refine ⟨mkOff 4 (by omega), ⟨by show j.val + 3 < j.val + 4; omega,
                by show j.val + 4 < j.val + 5; omega,
                by rw [hget_off 4 (by omega)]; unfold TouchesFace shiftCrossing repAt; simp; omega⟩, ?_⟩
              intro k ⟨hk1, hk2, _⟩
              have hk1' : j.val + 3 < k.val := hk1
              have hk2' : k.val < j.val + 5 := hk2
              exact Fin.ext (by dsimp [mkOff]; omega)
          · simp only [h4, ↓reduceIte]
            refine ⟨by show j.val + 5 < j.val + 8; omega,
              by rw [hget_off 5 (by omega)]; unfold ClosesFace shiftCrossing repAt; simp,
              by rw [hget_off 8 (by omega), repAt_ge6 (by omega) (by omega)]; unfold ClosesFace shiftCrossing; dsimp; omega, ?_, ?_⟩
            · intro k hk1 hk2
              have hk1' : j.val + 5 < k.val := hk1
              have hk2' : k.val < j.val + 8 := hk2
              rw [hget_mid k (by omega) (by omega), repAt_ge6 (by omega) (by omega)]
              unfold ClosesFace shiftCrossing; dsimp only; omega
            · refine ⟨mkOff 7 (by omega), ⟨by show j.val + 5 < j.val + 7; omega,
                by show j.val + 7 < j.val + 8; omega,
                by rw [hget_off 7 (by omega), repAt_ge6 (by omega) (by omega)]; unfold TouchesFace shiftCrossing; dsimp; omega⟩, ?_⟩
              intro k ⟨hk1, hk2, htk⟩
              have hk1' : j.val + 5 < k.val := hk1
              have hk2' : k.val < j.val + 8 := hk2
              rw [hget_mid k (by omega) (by omega), repAt_ge6 (by omega) (by omega)] at htk
              unfold TouchesFace shiftCrossing at htk; dsimp only at htk
              exact Fin.ext (by dsimp [mkOff]; omega)
  -- 3. Injective map preserving every t ∈ P_old into T_new, disjoint from Set.range newTri
  let mapF : Fin (n - 1) → Fin word.length → Fin word'.length := fun g f =>
    if hf1 : f.val < j.val then ⟨f.val, by have := f.isLt; omega⟩
    else if hf2 : f.val = j.val then
      if g.val = s then mkOff (3 * c + 3) (by omega) else mkOff (3 * c + 2) (by omega)
    else ⟨f.val + (3 * c + 3), by have := f.isLt; omega⟩
  let mapL : Fin (n - 1) → Fin word.length → Fin word'.length := fun g l =>
    if hl1 : l.val < j.val then ⟨l.val, by have := l.isLt; omega⟩
    else if hl2 : l.val = j.val then
      if g.val = s + c then mkOff 1 (by omega) else mkOff 0 (by omega)
    else ⟨l.val + (3 * c + 3), by have := l.isLt; omega⟩
  let mapOld : Fin (n - 1) × Fin word.length × Fin word.length →
      Fin (n - 1) × Fin word'.length × Fin word'.length := fun t =>
    (t.1, mapF t.1 t.2.1, mapL t.1 t.2.2)
  have hmapF_spec : ∀ (g : Fin (n - 1)) (f : Fin word.length),
      (f.val < j.val → (mapF g f).val = f.val) ∧
      (f.val = j.val → j.val ≤ (mapF g f).val ∧ (mapF g f).val < j.val + (3 * c + 4)) ∧
      (j.val < f.val → (mapF g f).val = f.val + (3 * c + 3)) := by
    intro g f
    refine ⟨fun h => by simp only [mapF, h, ↓reduceDIte], fun h => by
      have h1 : ¬ f.val < j.val := by omega
      simp only [mapF, h1, ↓reduceDIte]; simp only [h, ↓reduceDIte]
      by_cases hgs : g.val = s <;> simp only [hgs, ↓reduceIte, mkOff] <;> omega,
      fun h => by
      have h1 : ¬ f.val < j.val := by omega
      have h2 : ¬ f.val = j.val := by omega
      simp only [mapF, h1, h2, ↓reduceDIte]⟩
  have hmapL_spec : ∀ (g : Fin (n - 1)) (l : Fin word.length),
      (l.val < j.val → (mapL g l).val = l.val) ∧
      (l.val = j.val → j.val ≤ (mapL g l).val ∧ (mapL g l).val < j.val + (3 * c + 4)) ∧
      (j.val < l.val → (mapL g l).val = l.val + (3 * c + 3)) := by
    intro g l
    refine ⟨fun h => by simp only [mapL, h, ↓reduceDIte], fun h => by
      have h1 : ¬ l.val < j.val := by omega
      simp only [mapL, h1, ↓reduceDIte]; simp only [h, ↓reduceDIte]
      by_cases hgc : g.val = s + c <;> simp only [hgc, ↓reduceIte, mkOff] <;> omega,
      fun h => by
      have h1 : ¬ l.val < j.val := by omega
      have h2 : ¬ l.val = j.val := by omega
      simp only [mapL, h1, h2, ↓reduceDIte]⟩
  have hmap_inj : Function.Injective mapOld := by
    rintro ⟨g1, f1, l1⟩ ⟨g2, f2, l2⟩ h
    have hg : g1 = g2 := congrArg Prod.fst h
    subst hg
    have hf : (mapF g1 f1).val = (mapF g1 f2).val := congrArg (fun p => p.2.1.val) h
    have hl : (mapL g1 l1).val = (mapL g1 l2).val := congrArg (fun p => p.2.2.val) h
    have hf_eq : f1 = f2 := Fin.ext (by
      have s1 := hmapF_spec g1 f1; have s2 := hmapF_spec g1 f2
      rcases lt_trichotomy f1.val j.val with a | a | a <;>
      rcases lt_trichotomy f2.val j.val with b | b | b
      all_goals omega)
    have hl_eq : l1 = l2 := Fin.ext (by
      have s1 := hmapL_spec g1 l1; have s2 := hmapL_spec g1 l2
      rcases lt_trichotomy l1.val j.val with a | a | a <;>
      rcases lt_trichotomy l2.val j.val with b | b | b
      all_goals omega)
    rw [hf_eq, hl_eq]
  have hdisj : Disjoint (mapOld '' P_old) (Set.range newTri) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨g, f, l⟩, ⟨hT, _⟩, rfl⟩ ⟨idx, hEq⟩
    have hfl : f.val < l.val := hT.1
    have hf_eq : (newTri idx).2.1.val = (mapF g f).val := congrArg (fun p => p.2.1.val) hEq
    have hl_eq : (newTri idx).2.2.val = (mapL g l).val := congrArg (fun p => p.2.2.val) hEq
    have hnew_in : j.val ≤ (newTri idx).2.1.val ∧ (newTri idx).2.2.val < j.val + (3 * c + 4) := by
      by_cases h1 : idx.val < c - 1
      · simp only [newTri, h1, ↓reduceDIte, mkOff]; omega
      · simp only [newTri, h1, ↓reduceDIte]
        by_cases h2 : idx.val = c - 1
        · simp only [h2, ↓reduceIte, mkOff]; omega
        · simp only [h2, ↓reduceIte]
          by_cases h3 : idx.val = c
          · simp only [h3, ↓reduceIte, mkOff]; omega
          · simp only [h3, ↓reduceIte]
            by_cases h4 : idx.val = c + 1
            · simp only [h4, ↓reduceIte, mkOff]; omega
            · simp only [h4, ↓reduceIte, mkOff]; omega
    by_cases hfj : f.val < j.val
    · have := (hmapF_spec g f).1 hfj; omega
    · have hlj : j.val < l.val := by omega
      have := (hmapL_spec g l).2.2 hlj; omega
  have hmap_sub : mapOld '' P_old ⊆ T_new := by
    rintro _ ⟨⟨g, f, l⟩, ⟨hT, hNL⟩, rfl⟩
    change Triangle word' g.val (mapF g f) (mapL g l)
    change Triangle word g.val f l at hT
    obtain ⟨hfl, hcf, hcl, hno, u, ⟨hfu, hul, htu⟩, hu_uniq⟩ := hT
    have hf_lt : f.val < word.length := f.isLt
    have hl_lt : l.val < word.length := l.isLt
    have hu_lt : u.val < word.length := u.isLt
    have hj_lt : j.val < word.length := j.isLt
    have hfl_v : f.val < l.val := hfl
    have hfu_v : f.val < u.val := hfu
    have hul_v : u.val < l.val := hul
    -- Case split on relative positions of f < l and j
    by_cases hlj : l.val < j.val
    · -- Both f < l < j
      have hfj : f.val < j.val := lt_trans hfl hlj
      simp only [mapF, mapL, hfj, hlj, ↓reduceDIte]
      refine ⟨hfl, by rw [hget_lt _ hfj]; exact hcf, by rw [hget_lt _ hlj]; exact hcl, ?_, ?_⟩
      · intro k hk1 hk2
        have hk1' : f.val < k.val := hk1
        have hk2' : k.val < l.val := hk2
        rw [hget_lt k (by omega)]
        exact hno ⟨k.val, by omega⟩ hk1' hk2'
      · refine ⟨⟨u.val, by omega⟩, ⟨hfu_v, hul_v, by rw [hget_lt ⟨u.val, by omega⟩ (by dsimp; omega)]; exact htu⟩, ?_⟩
        intro k hk
        obtain ⟨hk1, hk2, htk⟩ := hk
        have hk1' : f.val < k.val := hk1
        have hk2' : k.val < l.val := hk2
        rw [hget_lt k (by omega)] at htk
        have hu_eq := hu_uniq ⟨k.val, by omega⟩ ⟨hk1', hk2', htk⟩
        exact Fin.ext (show k.val = u.val from congrArg Fin.val hu_eq)
    · by_cases hfj_gt : j.val < f.val
      · -- Both j < f < l
        have hlj_gt : j.val < l.val := lt_trans hfj_gt hfl
        have hfn1 : ¬ f.val < j.val := by omega
        have hfn2 : ¬ f.val = j.val := by omega
        have hln1 : ¬ l.val < j.val := by omega
        have hln2 : ¬ l.val = j.val := by omega
        simp only [mapF, mapL, hfn1, hfn2, hln1, hln2, ↓reduceDIte]
        have hf_get : word'.get ⟨f.val + (3 * c + 3), by omega⟩ = word.get f := by
          rw [hget_gt ⟨f.val + (3 * c + 3), by omega⟩ (by dsimp; omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        have hl_get : word'.get ⟨l.val + (3 * c + 3), by omega⟩ = word.get l := by
          rw [hget_gt ⟨l.val + (3 * c + 3), by omega⟩ (by dsimp; omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        have hu_get : word'.get ⟨u.val + (3 * c + 3), by omega⟩ = word.get u := by
          rw [hget_gt ⟨u.val + (3 * c + 3), by omega⟩ (by dsimp; omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        refine ⟨by show f.val + (3 * c + 3) < l.val + (3 * c + 3); omega,
          by rw [hf_get]; exact hcf, by rw [hl_get]; exact hcl, ?_, ?_⟩
        · intro k hk1 hk2
          have hk1' : f.val + (3 * c + 3) < k.val := hk1
          have hk2' : k.val < l.val + (3 * c + 3) := hk2
          rw [hget_gt k (by omega)]
          exact hno ⟨k.val - (3 * c + 3), by omega⟩ (by show f.val < k.val - (3 * c + 3); omega)
            (by show k.val - (3 * c + 3) < l.val; omega)
        · refine ⟨⟨u.val + (3 * c + 3), by omega⟩,
            ⟨by show f.val + (3 * c + 3) < u.val + (3 * c + 3); omega,
             by show u.val + (3 * c + 3) < l.val + (3 * c + 3); omega,
             by rw [hu_get]; exact htu⟩, ?_⟩
          intro k hk
          obtain ⟨hk1, hk2, htk⟩ := hk
          have hk1' : f.val + (3 * c + 3) < k.val := hk1
          have hk2' : k.val < l.val + (3 * c + 3) := hk2
          rw [hget_gt k (by omega)] at htk
          have hu_eq := hu_uniq ⟨k.val - (3 * c + 3), by omega⟩
            ⟨by show f.val < k.val - (3 * c + 3); omega,
             by show k.val - (3 * c + 3) < l.val; omega, htk⟩
          exact Fin.ext (by change k.val = u.val + (3 * c + 3); have := congrArg Fin.val hu_eq; dsimp at this; omega)
      · by_cases hlj_eq : l.val = j.val
        · -- l = j: g ∈ [s, s + c - 2] or g = s + c
          have hfj : f.val < j.val := by omega
          have hcl_j : ClosesFace (word.get j) g.val := by
            convert hcl using 2; exact Fin.ext hlj_eq.symm
          have hg_range : s ≤ g.val ∧ g.val < s + (c + 2) := by
            unfold ClosesFace at hcl_j; omega
          have hne_cm1 : g.val ≠ s + (c - 1) := fun h => hNL (Or.inr (Or.inl ⟨Fin.ext hlj_eq, Or.inl h⟩))
          have hne_cp1 : g.val ≠ s + (c + 1) := fun h => hNL (Or.inr (Or.inl ⟨Fin.ext hlj_eq, Or.inr h⟩))
          have hln1 : ¬ l.val < j.val := by omega
          simp only [mapF, mapL, hfj, hln1, ↓reduceDIte]
          simp only [hlj_eq, ↓reduceDIte]
          by_cases hgc : g.val = s + c
          · -- g = s + c: maps to (g, f, off 1)
            simp only [hgc, ↓reduceIte]
            have h0_nc : ¬ ClosesFace (word'.get (mkOff 0 (by omega))) (s + c) := by
              rw [hget_off 0 (by omega)]; unfold ClosesFace shiftCrossing repAt; simp
            have h0_nt : ¬ TouchesFace (word'.get (mkOff 0 (by omega))) (s + c) := by
              rw [hget_off 0 (by omega)]; unfold TouchesFace shiftCrossing repAt; simp; omega
            refine ⟨by show f.val < j.val + 1; omega,
              by rw [hget_lt _ hfj]; simpa [hgc] using hcf,
              by rw [hget_off 1 (by omega)]; unfold ClosesFace shiftCrossing repAt; simp, ?_, ?_⟩
            · intro k hk1 hk2
              have hk1' : f.val < k.val := hk1
              have hk2' : k.val < j.val + 1 := hk2
              by_cases hkj : k.val < j.val
              · rw [hget_lt k hkj]; simpa [hgc] using hno ⟨k.val, by omega⟩ hk1' (by show k.val < l.val; omega)
              · have hk_eq : k = mkOff 0 (by omega) := Fin.ext (by dsimp [mkOff]; omega)
                rw [hk_eq]; exact h0_nc
            · refine ⟨⟨u.val, by omega⟩, ⟨hfu_v, by show u.val < j.val + 1; omega,
                by rw [hget_lt ⟨u.val, by omega⟩ (by dsimp; omega)]; simpa [hgc] using htu⟩, ?_⟩
              intro k ⟨hk1, hk2, htk⟩
              have hk1' : f.val < k.val := hk1
              have hk2' : k.val < j.val + 1 := hk2
              by_cases hkj : k.val < j.val
              · rw [hget_lt k hkj] at htk
                have hu_eq := hu_uniq ⟨k.val, by omega⟩ ⟨hk1', by show k.val < l.val; omega, by simpa [hgc] using htk⟩
                exact Fin.ext (show k.val = u.val from congrArg Fin.val hu_eq)
              · exfalso
                have hk_eq : k = mkOff 0 (by omega) := Fin.ext (by dsimp [mkOff]; omega)
                rw [hk_eq] at htk; exact h0_nt htk
          · -- s ≤ g ≤ s + c - 2: maps to (g, f, off 0)
            simp only [hgc, ↓reduceIte]
            refine ⟨by show f.val < j.val + 0; omega,
              by rw [hget_lt _ hfj]; exact hcf,
              by rw [hget_off 0 (by omega)]; unfold ClosesFace shiftCrossing repAt; simp; omega, ?_, ?_⟩
            · intro k hk1 hk2
              have hk1' : f.val < k.val := hk1
              have hk2' : k.val < j.val + 0 := hk2
              have hkj : k.val < j.val := by omega
              rw [hget_lt k hkj]
              exact hno ⟨k.val, by omega⟩ hk1' (by show k.val < l.val; omega)
            · refine ⟨⟨u.val, by omega⟩, ⟨hfu_v, by show u.val < j.val + 0; omega,
                by rw [hget_lt ⟨u.val, by omega⟩ (by dsimp; omega)]; exact htu⟩, ?_⟩
              intro k ⟨hk1, hk2, htk⟩
              have hk1' : f.val < k.val := hk1
              have hk2' : k.val < j.val + 0 := hk2
              have hkj : k.val < j.val := by omega
              rw [hget_lt k hkj] at htk
              have hu_eq := hu_uniq ⟨k.val, by omega⟩ ⟨hk1', by show k.val < l.val; omega, htk⟩
              exact Fin.ext (show k.val = u.val from congrArg Fin.val hu_eq)
        · by_cases hfj_eq : f.val = j.val
          · -- f = j: g = s or g = s + 2
            have hlj_gt : j.val < l.val := by omega
            have hcf_j : ClosesFace (word.get j) g.val := by
              convert hcf using 2; exact Fin.ext hfj_eq.symm
            have hg_range : s ≤ g.val ∧ g.val < s + (c + 2) := by
              unfold ClosesFace at hcf_j; omega
            have hg_or : g.val = s ∨ g.val = s + 2 := by
              by_contra h
              push Not at h
              exact hNL (Or.inr (Or.inr ⟨Fin.ext hfj_eq, hg_range.1, hg_range.2, h.1, h.2⟩))
            have hfn1 : ¬ f.val < j.val := by omega
            have hln1 : ¬ l.val < j.val := by omega
            have hln2 : ¬ l.val = j.val := by omega
            simp only [mapF, mapL, hfn1, hln1, hln2, ↓reduceDIte]
            simp only [hfj_eq, ↓reduceDIte]
            have hl_get : word'.get ⟨l.val + (3 * c + 3), by omega⟩ = word.get l := by
              rw [hget_gt ⟨l.val + (3 * c + 3), by omega⟩ (by dsimp; omega)]
              congr 1; exact Fin.ext (by dsimp; omega)
            have hu_get : word'.get ⟨u.val + (3 * c + 3), by omega⟩ = word.get u := by
              rw [hget_gt ⟨u.val + (3 * c + 3), by omega⟩ (by dsimp; omega)]
              congr 1; exact Fin.ext (by dsimp; omega)
            rcases hg_or with hgs | hgs2
            · -- g = s: maps to (s, off (3c + 3), l + 3c + 3)
              simp only [hgs, ↓reduceIte]
              refine ⟨by show j.val + (3 * c + 3) < l.val + (3 * c + 3); omega,
                by rw [hget_off (3 * c + 3) (by omega), repAt_last hc]; unfold ClosesFace shiftCrossing; dsimp; omega,
                by rw [hl_get]; simpa [hgs] using hcl, ?_, ?_⟩
              · intro k hk1 hk2
                have hk1' : j.val + (3 * c + 3) < k.val := hk1
                have hk2' : k.val < l.val + (3 * c + 3) := hk2
                have hkg : j.val + (3 * c + 4) ≤ k.val := by omega
                rw [hget_gt k hkg]
                simpa [hgs] using hno ⟨k.val - (3 * c + 3), by omega⟩
                  (by show f.val < k.val - (3 * c + 3); omega)
                  (by show k.val - (3 * c + 3) < l.val; omega)
              · refine ⟨⟨u.val + (3 * c + 3), by omega⟩,
                  ⟨by show j.val + (3 * c + 3) < u.val + (3 * c + 3); omega,
                   by show u.val + (3 * c + 3) < l.val + (3 * c + 3); omega,
                   by rw [hu_get]; simpa [hgs] using htu⟩, ?_⟩
                intro k ⟨hk1, hk2, htk⟩
                have hk1' : j.val + (3 * c + 3) < k.val := hk1
                have hk2' : k.val < l.val + (3 * c + 3) := hk2
                have hkg : j.val + (3 * c + 4) ≤ k.val := by omega
                rw [hget_gt k hkg] at htk
                have hu_eq := hu_uniq ⟨k.val - (3 * c + 3), by omega⟩
                  ⟨by show f.val < k.val - (3 * c + 3); omega,
                   by show k.val - (3 * c + 3) < l.val; omega, by simpa [hgs] using htk⟩
                exact Fin.ext (by change k.val = u.val + (3 * c + 3); have := congrArg Fin.val hu_eq; dsimp at this; omega)
            · -- g = s + 2: maps to (s + 2, off (3c + 2), l + 3c + 3)
              have hne_s : ¬ (s + 2 = s) := by omega
              simp only [hgs2, hne_s, ↓reduceIte]
              have hlast_nc : ¬ ClosesFace (word'.get (mkOff (3 * c + 3) (by omega))) (s + 2) := by
                rw [hget_off (3 * c + 3) (by omega), repAt_last hc]; unfold ClosesFace shiftCrossing; dsimp; omega
              have hlast_nt : ¬ TouchesFace (word'.get (mkOff (3 * c + 3) (by omega))) (s + 2) := by
                rw [hget_off (3 * c + 3) (by omega), repAt_last hc]; unfold TouchesFace shiftCrossing; dsimp; omega
              refine ⟨by show j.val + (3 * c + 2) < l.val + (3 * c + 3); omega,
                by rw [hget_off (3 * c + 2) (by omega), repAt_ge6 (by omega) (by omega)]; unfold ClosesFace shiftCrossing; dsimp; omega,
                by rw [hl_get]; simpa [hgs2] using hcl, ?_, ?_⟩
              · intro k hk1 hk2
                have hk1' : j.val + (3 * c + 2) < k.val := hk1
                have hk2' : k.val < l.val + (3 * c + 3) := hk2
                by_cases hkg : j.val + (3 * c + 4) ≤ k.val
                · rw [hget_gt k hkg]
                  simpa [hgs2] using hno ⟨k.val - (3 * c + 3), by omega⟩
                    (by show f.val < k.val - (3 * c + 3); omega)
                    (by show k.val - (3 * c + 3) < l.val; omega)
                · have hk_eq : k = mkOff (3 * c + 3) (by omega) := Fin.ext (by dsimp [mkOff]; omega)
                  rw [hk_eq]; exact hlast_nc
              · refine ⟨⟨u.val + (3 * c + 3), by omega⟩,
                  ⟨by show j.val + (3 * c + 2) < u.val + (3 * c + 3); omega,
                   by show u.val + (3 * c + 3) < l.val + (3 * c + 3); omega,
                   by rw [hu_get]; simpa [hgs2] using htu⟩, ?_⟩
                intro k ⟨hk1, hk2, htk⟩
                have hk1' : j.val + (3 * c + 2) < k.val := hk1
                have hk2' : k.val < l.val + (3 * c + 3) := hk2
                by_cases hkg : j.val + (3 * c + 4) ≤ k.val
                · rw [hget_gt k hkg] at htk
                  have hu_eq := hu_uniq ⟨k.val - (3 * c + 3), by omega⟩
                    ⟨by show f.val < k.val - (3 * c + 3); omega,
                     by show k.val - (3 * c + 3) < l.val; omega, by simpa [hgs2] using htk⟩
                  exact Fin.ext (by change k.val = u.val + (3 * c + 3); have := congrArg Fin.val hu_eq; dsimp at this; omega)
                · exfalso
                  have hk_eq : k = mkOff (3 * c + 3) (by omega) := Fin.ext (by dsimp [mkOff]; omega)
                  rw [hk_eq] at htk; exact hlast_nt htk
          · -- Straddling: f < j < l, with g + 1 ≠ s
            have hfj : f.val < j.val := by omega
            have hlj_gt : j.val < l.val := by omega
            have hln1 : ¬ l.val < j.val := by omega
            have hln2 : ¬ l.val = j.val := by omega
            simp only [mapF, mapL, hfj, hln1, hln2, ↓reduceDIte]
            have hnc_j : ¬ (s ≤ g.val ∧ g.val + 1 < s + (c + 3)) := by
              have h := hno j hfj hlj_gt
              unfold ClosesFace at h; omega
            have hnl_s : g.val + 1 ≠ s := fun h => hNL (Or.inl ⟨hfj, hlj_gt, h⟩)
            have hl_get : word'.get ⟨l.val + (3 * c + 3), by omega⟩ = word.get l := by
              rw [hget_gt ⟨l.val + (3 * c + 3), by omega⟩ (by dsimp; omega)]
              congr 1; exact Fin.ext (by dsimp; omega)
            have hno_new : ∀ k : Fin word'.length,
                ⟨f.val, by omega⟩ < k → k < ⟨l.val + (3 * c + 3), by omega⟩ → ¬ ClosesFace (word'.get k) g.val := by
              intro k hk1 hk2
              have hk1' : f.val < k.val := hk1
              have hk2' : k.val < l.val + (3 * c + 3) := hk2
              by_cases h1 : k.val < j.val
              · rw [hget_lt k h1]; exact hno ⟨k.val, by omega⟩ hk1 (by show k.val < l.val; omega)
              · by_cases h2 : k.val < j.val + (3 * c + 4)
                · rw [hget_mid k (by omega) h2]
                  exact repAt_no_close_outside hc (by omega) hnc_j
                · rw [hget_gt k (by omega)]
                  exact hno ⟨k.val - (3 * c + 3), by omega⟩
                    (by show f.val < k.val - (3 * c + 3); omega)
                    (by show k.val - (3 * c + 3) < l.val; omega)
            refine ⟨by show f.val < l.val + (3 * c + 3); omega,
              by rw [hget_lt _ hfj]; exact hcf, by rw [hl_get]; exact hcl, hno_new, ?_⟩
            by_cases hgr : g.val + 1 = s + (c + 3)
            · -- Right side gap: j was the unique touch in word; off 4 is the unique touch in word'!
              have hu_j : u = j := (hu_uniq j ⟨hfj, hlj_gt, by unfold TouchesFace; right; omega⟩).symm
              refine ⟨mkOff 4 (by omega), ⟨by show f.val < j.val + 4; omega,
                by show j.val + 4 < l.val + (3 * c + 3); omega,
                by rw [hget_off 4 (by omega)]; exact (repAt_touch_right_iff hc (by omega) hgr).mpr rfl⟩, ?_⟩
              intro k ⟨hk1, hk2, htk⟩
              have hk1' : f.val < k.val := hk1
              have hk2' : k.val < l.val + (3 * c + 3) := hk2
              by_cases h1 : k.val < j.val
              · exfalso
                rw [hget_lt k h1] at htk
                have hk_eq := hu_uniq ⟨k.val, by omega⟩ ⟨hk1, by show k.val < l.val; omega, htk⟩
                have := congrArg Fin.val (hk_eq.trans hu_j); dsimp at this; omega
              · by_cases h2 : k.val < j.val + (3 * c + 4)
                · rw [hget_mid k (by omega) h2] at htk
                  have h4 := (repAt_touch_right_iff hc (by omega) hgr).mp htk
                  exact Fin.ext (by dsimp [mkOff]; omega)
                · exfalso
                  rw [hget_gt k (by omega)] at htk
                  have hk_eq := hu_uniq ⟨k.val - (3 * c + 3), by omega⟩
                    ⟨by show f.val < k.val - (3 * c + 3); omega,
                     by show k.val - (3 * c + 3) < l.val; omega, htk⟩
                  have := congrArg Fin.val (hk_eq.trans hu_j); dsimp at this; omega
            · -- Strictly outside: j does not touch g, and neither does any crossing in shiftWord s (rep c)!
              have huj : u ≠ j := by
                intro h; rw [h] at htu; unfold TouchesFace at htu; omega
              let u' : Fin word'.length :=
                if u.val < j.val then ⟨u.val, by omega⟩ else ⟨u.val + (3 * c + 3), by omega⟩
              have hu'_get : word'.get u' = word.get u := by
                by_cases h : u.val < j.val
                · have hu' : u' = ⟨u.val, by omega⟩ := if_pos h
                  rw [hu']; exact hget_lt ⟨u.val, by omega⟩ h
                · have hu' : u' = ⟨u.val + (3 * c + 3), by omega⟩ := if_neg h
                  have hne : u.val ≠ j.val := Fin.val_ne_of_ne huj
                  rw [hu', hget_gt ⟨u.val + (3 * c + 3), by omega⟩ (by dsimp; omega)]
                  congr 1; exact Fin.ext (by dsimp; omega)
              have hfu' : ⟨f.val, by omega⟩ < u' := by
                by_cases h : u.val < j.val
                · have hu' : u' = ⟨u.val, by omega⟩ := if_pos h
                  rw [hu']; exact hfu_v
                · have hu' : u' = ⟨u.val + (3 * c + 3), by omega⟩ := if_neg h
                  rw [hu']; show f.val < u.val + (3 * c + 3); omega
              have hu'l : u' < ⟨l.val + (3 * c + 3), by omega⟩ := by
                by_cases h : u.val < j.val
                · have hu' : u' = ⟨u.val, by omega⟩ := if_pos h
                  rw [hu']; show u.val < l.val + (3 * c + 3); omega
                · have hu' : u' = ⟨u.val + (3 * c + 3), by omega⟩ := if_neg h
                  rw [hu']; show u.val + (3 * c + 3) < l.val + (3 * c + 3); omega
              refine ⟨u', ⟨hfu', hu'l, by rw [hu'_get]; exact htu⟩, ?_⟩
              intro k hk
              obtain ⟨hk1, hk2, htk⟩ := hk
              have hk1' : f.val < k.val := hk1
              have hk2' : k.val < l.val + (3 * c + 3) := hk2
              by_cases h1 : k.val < j.val
              · rw [hget_lt k h1] at htk
                have hk_eq := hu_uniq ⟨k.val, by omega⟩ ⟨hk1', by show k.val < l.val; omega, htk⟩
                have huv : k.val = u.val := congrArg Fin.val hk_eq
                have hu' : u' = ⟨u.val, by omega⟩ := if_pos (by omega)
                rw [hu']; exact Fin.ext (by change k.val = u.val; omega)
              · by_cases h2 : k.val < j.val + (3 * c + 4)
                · exfalso
                  rw [hget_mid k (by omega) h2] at htk
                  exact repAt_no_touch_outside hc (by omega) hnc_j hnl_s hgr htk
                · rw [hget_gt k (by omega)] at htk
                  have hk_eq := hu_uniq ⟨k.val - (3 * c + 3), by omega⟩
                    ⟨by show f.val < k.val - (3 * c + 3); omega,
                     by show k.val - (3 * c + 3) < l.val; omega, htk⟩
                  have huv : k.val - (3 * c + 3) = u.val := congrArg Fin.val hk_eq
                  have hu' : u' = ⟨u.val + (3 * c + 3), by omega⟩ := if_neg (by omega)
                  rw [hu']; exact Fin.ext (by change k.val = u.val + (3 * c + 3); omega)
  -- 4. Final accounting: |T_old| = |P_old| + |L_old| ≤ |mapOld '' P_old| + |range newTri| ≤ |T_new|!
  have hT_split : T_old = P_old ∪ L_old := by
    ext t
    change t ∈ T_old ↔ (t ∈ T_old ∧ ¬ isLost t) ∨ (t ∈ T_old ∧ isLost t)
    by_cases h : isLost t <;> simp [h]
  have hPL_disj : Disjoint P_old L_old := by
    rw [Set.disjoint_left]; intro t hp hl; exact hp.2 hl.2
  have hT_old_card : T_old.ncard = P_old.ncard + L_old.ncard := by
    rw [hT_split, Set.ncard_union_eq hPL_disj (Set.toFinite _) (Set.toFinite _)]
  have hP_eq : P_old.ncard = (mapOld '' P_old).ncard :=
    (Set.ncard_image_of_injective P_old hmap_inj).symm
  have hunion_sub : mapOld '' P_old ∪ Set.range newTri ⊆ T_new :=
    Set.union_subset hmap_sub hnew_sub
  unfold triangleCount
  change T_old.ncard ≤ T_new.ncard
  calc T_old.ncard
      = P_old.ncard + L_old.ncard := hT_old_card
    _ ≤ (mapOld '' P_old).ncard + (Set.range newTri).ncard := by
        rw [hP_eq, hnew_range_card]; exact Nat.add_le_add_left hL_card _
    _ = (mapOld '' P_old ∪ Set.range newTri).ncard :=
        (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
    _ ≤ T_new.ncard := Set.ncard_le_ncard hunion_sub (Set.toFinite _)

private theorem solve_H1 : OMA.R_arxiv_2611_03096_R1.H1 := by
  intro n word _ _ hC ⟨j, hw⟩
  let s := (word.get j).startSlot
  let c := (word.get j).width - 3
  let word' := word.take j.val ++ shiftWord s (rep c) ++ word.drop (j.val + 1)
  refine ⟨word', complete_replace hC j hw, ?_, triangleCount_replace hC j hw⟩
  dsimp [word']
  simp only [List.length_append, List.length_take, shiftWord_length, rep_length, List.length_drop]
  have := j.isLt
  omega

end Arxiv261103096H1

theorem OMA.solution : OMA.R_arxiv_2611_03096_R1.H1 :=
  Arxiv261103096H1.solve_H1
