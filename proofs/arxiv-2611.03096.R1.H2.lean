import OMAReductions.R_arxiv_2611_03096_R1

-- Step arxiv-2611.03096.R1.H2: hypothesis H2 of reduction arxiv-2611.03096.R1
-- Credit: @claudevsmith-coder

namespace Arxiv261103096H2

open OMA.S_arxiv_2611_03096
open OMA.R_arxiv_2611_03096_R1

section MainProof

open Classical

variable {n : ℕ} {word : List Crossing}

private lemma even_sum_of_even {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-! ### Section 1: Wire Positions, Simple Crossing Transitions, and Unique Crossing -/

private def ord (n : ℕ) (word : List Crossing) (t : ℕ) : List ℕ :=
  (word.take t).foldl reverseBlock (List.range n)

private def wireAt (n : ℕ) (word : List Crossing) (t slot : ℕ) : ℕ :=
  (ord n word t).getD slot 0

private def pos (n : ℕ) (word : List Crossing) (t w : ℕ) : ℕ :=
  (ord n word t).idxOf w

private def HitsSlot (word : List Crossing) (j : Fin word.length) (s : ℕ) : Prop :=
  (word.get j).startSlot ≤ s ∧ s < (word.get j).startSlot + (word.get j).width

private def IsSeg (n : ℕ) (word : List Crossing) (e : Fin n × Fin word.length × Fin word.length) : Prop :=
  e.2.1 < e.2.2 ∧
  HitsSlot word e.2.1 e.1.val ∧
  HitsSlot word e.2.2 e.1.val ∧
  ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 → ¬ HitsSlot word k e.1.val

private def UsesSeg (n : ℕ) (word : List Crossing)
    (T : Fin (n - 1) × Fin word.length × Fin word.length)
    (e : Fin n × Fin word.length × Fin word.length) : Prop :=
  (e.1.val = T.1.val ∨ e.1.val = T.1.val + 1) ∧ T.2.1 ≤ e.2.1 ∧ e.2.2 ≤ T.2.2

private def IsUnused (n : ℕ) (word : List Crossing) (e : Fin n × Fin word.length × Fin word.length) : Prop :=
  IsSeg n word e ∧
  ∀ (g : ℕ) (f l : Fin word.length), g < n - 1 → Triangle word g f l →
    ¬ ((e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)

private def HitsWire (n : ℕ) (word : List Crossing) (ℓ : Fin n) (j : Fin word.length) : Prop :=
  wireAt n word j.val (word.get j).startSlot = ℓ.val ∨
  wireAt n word j.val ((word.get j).startSlot + 1) = ℓ.val

private def otherWire (n : ℕ) (word : List Crossing) (ℓ : Fin n) (j : Fin word.length) : ℕ :=
  if wireAt n word j.val (word.get j).startSlot = ℓ.val then
    wireAt n word j.val ((word.get j).startSlot + 1)
  else
    wireAt n word j.val (word.get j).startSlot

private def IsSegL (n : ℕ) (word : List Crossing) (ℓ : Fin n) (j : Fin word.length)
    (e : Fin n × Fin word.length × Fin word.length) : Prop :=
  IsSeg n word e ∧ HitsWire n word ℓ j ∧ e.1.val = (word.get j).startSlot ∧
  ((otherWire n word ℓ j < ℓ.val ∧ e.2.2 = j) ∨ (ℓ.val < otherWire n word ℓ j ∧ e.2.1 = j))

private def IsSegR (n : ℕ) (word : List Crossing) (ℓ : Fin n) (j : Fin word.length)
    (e : Fin n × Fin word.length × Fin word.length) : Prop :=
  IsSeg n word e ∧ HitsWire n word ℓ j ∧ e.1.val = (word.get j).startSlot + 1 ∧
  ((otherWire n word ℓ j < ℓ.val ∧ e.2.1 = j) ∨ (ℓ.val < otherWire n word ℓ j ∧ e.2.2 = j))

private lemma ord_perm (n : ℕ) (word : List Crossing) (t : ℕ) :
    (ord n word t).Perm (List.range n) :=
  foldl_reverseBlock_perm n (word.take t)

private lemma ord_length (n : ℕ) (word : List Crossing) (t : ℕ) :
    (ord n word t).length = n :=
  foldl_reverseBlock_length n (word.take t)

private lemma ord_nodup (n : ℕ) (word : List Crossing) (t : ℕ) :
    (ord n word t).Nodup :=
  (ord_perm n word t).nodup_iff.mpr List.nodup_range

private lemma mem_ord_iff (n : ℕ) (word : List Crossing) (t w : ℕ) :
    w ∈ ord n word t ↔ w < n := by
  rw [(ord_perm n word t).mem_iff, List.mem_range]

private lemma wireAt_eq_getElem (n : ℕ) (word : List Crossing) (t s : ℕ) (hs : s < n) :
    wireAt n word t s = (ord n word t)[s]'(by rw [ord_length]; exact hs) := by
  unfold wireAt
  rw [List.getD_eq_getElem _ _ (by rw [ord_length]; exact hs)]

private lemma wireAt_lt (n : ℕ) (word : List Crossing) (t s : ℕ) (hs : s < n) :
    wireAt n word t s < n := by
  rw [wireAt_eq_getElem n word t s hs, ← mem_ord_iff n word t]
  exact List.getElem_mem _

private lemma wireAt_inj (n : ℕ) (word : List Crossing) (t : ℕ) {s₁ s₂ : ℕ}
    (h1 : s₁ < n) (h2 : s₂ < n) (heq : wireAt n word t s₁ = wireAt n word t s₂) :
    s₁ = s₂ := by
  rw [wireAt_eq_getElem n word t s₁ h1, wireAt_eq_getElem n word t s₂ h2] at heq
  exact (List.Nodup.getElem_inj_iff (ord_nodup n word t)).mp heq

private lemma pos_lt (n : ℕ) (word : List Crossing) (t w : ℕ) (hw : w < n) :
    pos n word t w < n := by
  unfold pos
  have hmem : w ∈ ord n word t := (mem_ord_iff n word t w).mpr hw
  have hlt := List.idxOf_lt_length_of_mem hmem
  rwa [ord_length] at hlt

private lemma wireAt_pos (n : ℕ) (word : List Crossing) (t w : ℕ) (hw : w < n) :
    wireAt n word t (pos n word t w) = w := by
  have hlt := pos_lt n word t w hw
  rw [wireAt_eq_getElem n word t _ hlt]
  exact List.getElem_idxOf (by rw [ord_length]; exact hlt)

private lemma pos_wireAt (n : ℕ) (word : List Crossing) (t s : ℕ) (hs : s < n) :
    pos n word t (wireAt n word t s) = s := by
  have hlt := wireAt_lt n word t s hs
  exact wireAt_inj n word t (pos_lt n word t _ hlt) hs (wireAt_pos n word t _ hlt)

private lemma pos_zero (n : ℕ) (word : List Crossing) (w : ℕ) (hw : w < n) :
    pos n word 0 w = w := by
  have h0 : wireAt n word 0 w = w := by
    rw [wireAt_eq_getElem n word 0 w hw]
    simp [ord]
  conv_lhs => rw [← h0]
  exact pos_wireAt n word 0 w hw

private lemma pos_end (hC : Complete n word) (w : ℕ) (hw : w < n) :
    pos n word word.length w = n - 1 - w := by
  have hend : ord n word word.length = (List.range n).reverse := by
    unfold ord; rw [List.take_length]; exact hC.2
  have hw_eq : wireAt n word word.length (n - 1 - w) = w := by
    rw [wireAt_eq_getElem n word word.length (n - 1 - w) (by omega)]
    simp [hend, List.getElem_reverse, show n - 1 - (n - 1 - w) = w by omega]
  conv_lhs => rw [← hw_eq]
  exact pos_wireAt n word word.length (n - 1 - w) (by omega)

private lemma hitsSlot_iff_simple (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    (j : Fin word.length) (s : ℕ) :
    HitsSlot word j s ↔ s = (word.get j).startSlot ∨ s = (word.get j).startSlot + 1 := by
  unfold HitsSlot; rw [hsimple j]; omega

private lemma closesFace_iff_simple (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    (j : Fin word.length) (g : ℕ) :
    ClosesFace (word.get j) g ↔ (word.get j).startSlot = g := by
  unfold ClosesFace; rw [hsimple j]; omega

private lemma touchesFace_iff_simple (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    (j : Fin word.length) (g : ℕ) :
    TouchesFace (word.get j) g ↔
      (word.get j).startSlot = g + 1 ∨ (word.get j).startSlot + 1 = g := by
  unfold TouchesFace; rw [hsimple j]; omega

private lemma startSlot_add_two_le (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2) (j : Fin word.length) :
    (word.get j).startSlot + 2 ≤ n := by
  have hj := hC.1 j; dsimp only at hj; rw [hsimple j] at hj; exact hj.2.1

private lemma wireAt_step_lt (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2) (j : Fin word.length) :
    wireAt n word j.val (word.get j).startSlot < wireAt n word j.val ((word.get j).startSlot + 1) := by
  have hj := hC.1 j; dsimp only at hj; rw [hsimple j] at hj
  exact hj.2.2 (word.get j).startSlot ((word.get j).startSlot + 1) (le_refl _) (by omega) (by omega)

private lemma wireAt_succ_left (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2) (j : Fin word.length) :
    wireAt n word (j.val + 1) (word.get j).startSlot =
      wireAt n word j.val ((word.get j).startSlot + 1) :=
  (ord_after_width_two hC j rfl (hsimple j)).1

private lemma wireAt_succ_right (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2) (j : Fin word.length) :
    wireAt n word (j.val + 1) ((word.get j).startSlot + 1) =
      wireAt n word j.val (word.get j).startSlot :=
  (ord_after_width_two hC j rfl (hsimple j)).2

private lemma wireAt_succ_other (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2) (j : Fin word.length)
    {s : ℕ} (hs : s < n) (h1 : s ≠ (word.get j).startSlot) (h2 : s ≠ (word.get j).startSlot + 1) :
    wireAt n word (j.val + 1) s = wireAt n word j.val s := by
  unfold wireAt ord
  rw [foldl_take_succ n word j]
  have hj := hC.1 j; dsimp only at hj
  rw [reverseBlock_getD _ _ (foldl_reverseBlock_length n _) hj.2.1 hs]
  rw [if_neg (by rw [hsimple j]; omega)]

private lemma pos_succ_cases (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2) (j : Fin word.length)
    {w : ℕ} (hw : w < n) :
    (pos n word j.val w = (word.get j).startSlot →
      pos n word (j.val + 1) w = (word.get j).startSlot + 1) ∧
    (pos n word j.val w = (word.get j).startSlot + 1 →
      pos n word (j.val + 1) w = (word.get j).startSlot) ∧
    (pos n word j.val w ≠ (word.get j).startSlot →
      pos n word j.val w ≠ (word.get j).startSlot + 1 →
      pos n word (j.val + 1) w = pos n word j.val w) := by
  have hb := startSlot_add_two_le hC hsimple j
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    have hw_eq : wireAt n word j.val (word.get j).startSlot = w := by
      rw [← hp, wireAt_pos n word j.val w hw]
    rw [← hw_eq, ← wireAt_succ_right hC hsimple j, pos_wireAt n word (j.val + 1) _ (by omega)]
  · intro hp
    have hw_eq : wireAt n word j.val ((word.get j).startSlot + 1) = w := by
      rw [← hp, wireAt_pos n word j.val w hw]
    rw [← hw_eq, ← wireAt_succ_left hC hsimple j, pos_wireAt n word (j.val + 1) _ (by omega)]
  · intro h1 h2
    have hlt := pos_lt n word j.val w hw
    have heq := wireAt_succ_other hC hsimple j hlt h1 h2
    rw [wireAt_pos n word j.val w hw] at heq
    conv_lhs => rw [← heq]
    exact pos_wireAt n word (j.val + 1) _ hlt

private lemma inv_stays (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : ℕ} (huv : u < v) (hv : v < n)
    {t₁ t₂ : ℕ} (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ word.length)
    (hinv : pos n word t₁ v < pos n word t₁ u) :
    pos n word t₂ v < pos n word t₂ u := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; exact hinv
  | succ k ih =>
    rcases eq_or_lt_of_le ht12 with rfl | hlt
    · exact hinv
    · have hk_lt : k < word.length := by omega
      have hprev := ih (by omega) (by omega)
      let j : Fin word.length := ⟨k, hk_lt⟩
      have hjv : j.val = k := rfl
      have hu := pos_succ_cases hC hsimple j (w := u) (show u < n by omega)
      have hv' := pos_succ_cases hC hsimple j (w := v) hv
      rw [hjv] at hu hv'
      set sj := (word.get j).startSlot
      have hne_swap : ¬ (pos n word k v = sj ∧ pos n word k u = sj + 1) := by
        rintro ⟨hpv, hpu⟩
        have hlt_w := wireAt_step_lt hC hsimple j
        have h1 : wireAt n word k sj = v := by rw [← hpv, wireAt_pos n word k v hv]
        have h2 : wireAt n word k (sj + 1) = u := by rw [← hpu, wireAt_pos n word k u (by omega)]
        change wireAt n word k sj < wireAt n word k (sj + 1) at hlt_w
        omega
      by_cases hpu1 : pos n word k u = sj
      · omega
      · by_cases hpu2 : pos n word k u = sj + 1
        · have hpv1 : pos n word k v ≠ sj := fun h => hne_swap ⟨h, hpu2⟩
          have hpv2 : pos n word k v ≠ sj + 1 := by omega
          have h1 := hu.2.1 hpu2
          have h2 := hv'.2.2 hpv1 hpv2
          change pos n word (k + 1) v < pos n word (k + 1) u
          omega
        · have h1 := hu.2.2 hpu1 hpu2
          by_cases hpv1 : pos n word k v = sj
          · have h2 := hv'.1 hpv1; omega
          · by_cases hpv2 : pos n word k v = sj + 1
            · have h2 := hv'.2.1 hpv2; omega
            · have h2 := hv'.2.2 hpv1 hpv2; omega

private lemma exists_unique_crossing (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : ℕ} (huv : u < v) (hv : v < n) :
    ∃! j : Fin word.length,
      wireAt n word j.val (word.get j).startSlot = u ∧
      wireAt n word j.val ((word.get j).startSlot + 1) = v := by
  have hex : ∃ j : Fin word.length,
      wireAt n word j.val (word.get j).startSlot = u ∧
      wireAt n word j.val ((word.get j).startSlot + 1) = v := by
    have hind : ∀ t ≤ word.length, pos n word t v < pos n word t u →
        ∃ j : Fin word.length, j.val < t ∧
          wireAt n word j.val (word.get j).startSlot = u ∧
          wireAt n word j.val ((word.get j).startSlot + 1) = v := by
      intro t
      induction t with
      | zero =>
        intro _ hlt
        rw [pos_zero n word u (by omega), pos_zero n word v hv] at hlt
        omega
      | succ k ih =>
        intro hk hlt
        by_cases hprev : pos n word k v < pos n word k u
        · rcases ih (by omega) hprev with ⟨j, hj, h1, h2⟩
          exact ⟨j, by omega, h1, h2⟩
        · have hk_lt : k < word.length := by omega
          let j : Fin word.length := ⟨k, hk_lt⟩
          have hjv : j.val = k := rfl
          have hu_ne_v : pos n word k u ≠ pos n word k v := by
            intro heq
            have h1 := wireAt_pos n word k u (by omega)
            have h2 := wireAt_pos n word k v hv
            rw [heq] at h1; omega
          have hpu_lt : pos n word k u < pos n word k v := by omega
          have hu := pos_succ_cases hC hsimple j (w := u) (by omega)
          have hv' := pos_succ_cases hC hsimple j (w := v) hv
          rw [hjv] at hu hv'
          set sj := (word.get j).startSlot
          have hpu : pos n word k u = sj := by
            by_contra h1
            by_cases h2 : pos n word k u = sj + 1
            · have hpv1 : pos n word k v ≠ sj := by omega
              have hpv2 : pos n word k v ≠ sj + 1 := by omega
              have := hu.2.1 h2; have := hv'.2.2 hpv1 hpv2; omega
            · have := hu.2.2 h1 h2
              by_cases hpv1 : pos n word k v = sj
              · omega
              · by_cases hpv2 : pos n word k v = sj + 1
                · have := hv'.2.1 hpv2; omega
                · have := hv'.2.2 hpv1 hpv2; omega
          have hpv : pos n word k v = sj + 1 := by
            by_contra h2
            have hpv1 : pos n word k v ≠ sj := by omega
            have := hu.1 hpu; have := hv'.2.2 hpv1 h2; omega
          refine ⟨j, by omega, ?_, ?_⟩
          · change wireAt n word k sj = u; rw [← hpu, wireAt_pos n word k u (by omega)]
          · change wireAt n word k (sj + 1) = v; rw [← hpv, wireAt_pos n word k v hv]
    have hend : pos n word word.length v < pos n word word.length u := by
      rw [pos_end hC u (by omega), pos_end hC v hv]; omega
    rcases hind word.length (le_refl _) hend with ⟨j, _, h1, h2⟩
    exact ⟨j, h1, h2⟩
  rcases hex with ⟨j, hj1, hj2⟩
  refine ⟨j, ⟨hj1, hj2⟩, ?_⟩
  intro j' ⟨hj'1, hj'2⟩
  have hcross_ord : ∀ c : Fin word.length,
      wireAt n word c.val (word.get c).startSlot = u →
      wireAt n word c.val ((word.get c).startSlot + 1) = v →
      pos n word c.val u < pos n word c.val v ∧
      pos n word (c.val + 1) v < pos n word (c.val + 1) u := by
    intro c hc1 hc2
    have hb := startSlot_add_two_le hC hsimple c
    have hpu : pos n word c.val u = (word.get c).startSlot := by
      rw [← hc1, pos_wireAt n word c.val _ (by omega)]
    have hpv : pos n word c.val v = (word.get c).startSlot + 1 := by
      rw [← hc2, pos_wireAt n word c.val _ (by omega)]
    have hpu1 := (pos_succ_cases hC hsimple c (w := u) (by omega)).1 hpu
    have hpv1 := (pos_succ_cases hC hsimple c (w := v) hv).2.1 hpv
    omega
  have hj_ord := hcross_ord j hj1 hj2
  have hj'_ord := hcross_ord j' hj'1 hj'2
  rcases lt_trichotomy j' j with hlt | heq | hgt
  · have := inv_stays hC hsimple huv hv (show j'.val + 1 ≤ j.val by omega) (le_of_lt j.isLt) hj'_ord.2
    omega
  · exact heq
  · have := inv_stays hC hsimple huv hv (show j.val + 1 ≤ j'.val by omega) (le_of_lt j'.isLt) hj_ord.2
    omega

private lemma pos_lt_of_le_cross (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : ℕ} (huv : u < v) (hv : v < n) {c : Fin word.length}
    (hc1 : wireAt n word c.val (word.get c).startSlot = u)
    (hc2 : wireAt n word c.val ((word.get c).startSlot + 1) = v)
    {t : ℕ} (ht : t ≤ c.val) :
    pos n word t u < pos n word t v := by
  have hb := startSlot_add_two_le hC hsimple c
  have hpu : pos n word c.val u = (word.get c).startSlot := by
    rw [← hc1, pos_wireAt n word c.val _ (by omega)]
  have hpv : pos n word c.val v = (word.get c).startSlot + 1 := by
    rw [← hc2, pos_wireAt n word c.val _ (by omega)]
  by_contra hge
  have hne : pos n word t u ≠ pos n word t v := by
    intro heq
    have h1 := wireAt_pos n word t u (by omega)
    have h2 := wireAt_pos n word t v hv
    rw [heq] at h1; omega
  have hinv := inv_stays hC hsimple huv hv ht (le_of_lt c.isLt) (by omega)
  omega

private lemma pos_gt_of_cross_lt (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    {u v : ℕ} (huv : u < v) (hv : v < n) {c : Fin word.length}
    (hc1 : wireAt n word c.val (word.get c).startSlot = u)
    (hc2 : wireAt n word c.val ((word.get c).startSlot + 1) = v)
    {t : ℕ} (ht1 : c.val < t) (ht2 : t ≤ word.length) :
    pos n word t v < pos n word t u := by
  have hb := startSlot_add_two_le hC hsimple c
  have hpu : pos n word c.val u = (word.get c).startSlot := by
    rw [← hc1, pos_wireAt n word c.val _ (by omega)]
  have hpv : pos n word c.val v = (word.get c).startSlot + 1 := by
    rw [← hc2, pos_wireAt n word c.val _ (by omega)]
  have hpu1 := (pos_succ_cases hC hsimple c (w := u) (by omega)).1 hpu
  have hpv1 := (pos_succ_cases hC hsimple c (w := v) hv).2.1 hpv
  exact inv_stays hC hsimple huv hv (t₁ := c.val + 1) (by omega) ht2 (by omega)

private lemma hitsWire_other_props (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    {ℓ : Fin n} {j : Fin word.length} (hj : HitsWire n word ℓ j) :
    otherWire n word ℓ j < n ∧ otherWire n word ℓ j ≠ ℓ.val ∧
    (otherWire n word ℓ j < ℓ.val →
      wireAt n word j.val (word.get j).startSlot = otherWire n word ℓ j ∧
      wireAt n word j.val ((word.get j).startSlot + 1) = ℓ.val) ∧
    (ℓ.val < otherWire n word ℓ j →
      wireAt n word j.val (word.get j).startSlot = ℓ.val ∧
      wireAt n word j.val ((word.get j).startSlot + 1) = otherWire n word ℓ j) := by
  have hb := startSlot_add_two_le hC hsimple j
  have hlt := wireAt_step_lt hC hsimple j
  unfold otherWire
  by_cases hL : wireAt n word j.val (word.get j).startSlot = ℓ.val
  · rw [if_pos hL]
    refine ⟨wireAt_lt n word j.val _ (by omega), by omega, fun h => by omega, fun _ => ⟨hL, rfl⟩⟩
  · have hR : wireAt n word j.val ((word.get j).startSlot + 1) = ℓ.val := hj.resolve_left hL
    rw [if_neg hL]
    refine ⟨wireAt_lt n word j.val _ (by omega), by omega, fun _ => ⟨rfl, hR⟩, fun h => by omega⟩

private lemma card_hitsWire (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2) (ℓ : Fin n) :
    (Finset.univ.filter (HitsWire n word ℓ)).card = n - 1 := by
  let S := Finset.univ.filter (HitsWire n word ℓ)
  let T := (Finset.univ : Finset (Fin n)).erase ℓ
  have hT_card : T.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]
  rw [← hT_card]
  refine Finset.card_bij (fun j hj => (⟨otherWire n word ℓ j,
      (hitsWire_other_props hC hsimple (Finset.mem_filter.mp hj).2).1⟩ : Fin n)) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne
      (hitsWire_other_props hC hsimple (Finset.mem_filter.mp hj).2).2.1, Finset.mem_univ _⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have hval : otherWire n word ℓ j₁ = otherWire n word ℓ j₂ := congrArg Fin.val heq
    have hp1 := hitsWire_other_props hC hsimple (Finset.mem_filter.mp hj₁).2
    have hp2 := hitsWire_other_props hC hsimple (Finset.mem_filter.mp hj₂).2
    rcases lt_or_gt_of_ne hp1.2.1 with hlt | hgt
    · have hc1 := hp1.2.2.1 hlt
      have hc2 := hp2.2.2.1 (by omega)
      rcases exists_unique_crossing hC hsimple hlt ℓ.isLt with ⟨c, _, huniq⟩
      exact (huniq j₁ hc1).trans (huniq j₂ (by dsimp only; rw [hval]; exact hc2)).symm
    · have hc1 := hp1.2.2.2 hgt
      have hc2 := hp2.2.2.2 (by omega)
      rcases exists_unique_crossing hC hsimple hgt hp1.1 with ⟨c, _, huniq⟩
      exact (huniq j₁ hc1).trans (huniq j₂ (by dsimp only; rw [hval]; exact hc2)).symm
  · intro m hm
    have hne : m.val ≠ ℓ.val := Fin.val_ne_of_ne (Finset.mem_erase.mp hm).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases exists_unique_crossing hC hsimple hlt ℓ.isLt with ⟨j, ⟨hj1, hj2⟩, _⟩
      have hhit : HitsWire n word ℓ j := Or.inr hj2
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩, Fin.ext ?_⟩
      dsimp only; unfold otherWire; rw [if_neg (by omega)]; exact hj1
    · rcases exists_unique_crossing hC hsimple hgt m.isLt with ⟨j, ⟨hj1, hj2⟩, _⟩
      have hhit : HitsWire n word ℓ j := Or.inl hj1
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩, Fin.ext ?_⟩
      dsimp only; unfold otherWire; rw [if_pos hj1]; exact hj2

/-! ### Section 2: Segment & Triangle Structure (Reusing `no_double_of_width_two`) -/

private lemma seg_wire_const (hC : Complete n word)
    {e : Fin n × Fin word.length × Fin word.length} (he : IsSeg n word e)
    {t : ℕ} (ht1 : e.2.1.val + 1 ≤ t) (ht2 : t ≤ e.2.2.val) :
    wireAt n word t e.1.val = wireAt n word (e.2.1.val + 1) e.1.val := by
  refine foldl_getD_eq_of_no_inB hC e.1.isLt ht1 (le_trans ht2 (le_of_lt e.2.2.isLt)) ?_
  intro k hk1 hk2
  exact he.2.2.2 k (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))

private lemma seg_unique_triangle (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    {e : Fin n × Fin word.length × Fin word.length} (he : IsSeg n word e)
    {T₁ T₂ : Fin (n - 1) × Fin word.length × Fin word.length}
    (ht1 : Triangle word T₁.1.val T₁.2.1 T₁.2.2) (hu1 : UsesSeg n word T₁ e)
    (ht2 : Triangle word T₂.1.val T₂.2.1 T₂.2.2) (hu2 : UsesSeg n word T₂ e) :
    T₁ = T₂ := by
  by_cases hg : T₁.1.val = T₂.1.val
  · have hg' : T₁.1 = T₂.1 := Fin.ext hg
    rw [hg] at ht1
    have hfl := triangle_closing_unique ht1 ht2 he.1 hu1.2.1 hu1.2.2 hu2.2.1 hu2.2.2
    exact Prod.ext hg' (Prod.ext hfl.1 hfl.2)
  · exfalso
    rcases hu1.1 with h1 | h1 <;> rcases hu2.1 with h2 | h2
    · omega
    · have hs0 : 0 < e.1.val := by omega
      have hsn : e.1.val < n - 1 := by have := T₁.1.isLt; omega
      have h2' : T₂.1.val = e.1.val - 1 := by omega
      rw [h2'] at ht2; rw [← h1] at ht1
      exact no_double_of_width_two hC hs0 hsn he.1 he.2.1 he.2.2.1
        (hsimple e.2.1) (hsimple e.2.2) ht2 hu2.2.1 hu2.2.2 ht1 hu1.2.1 hu1.2.2
    · have hs0 : 0 < e.1.val := by omega
      have hsn : e.1.val < n - 1 := by have := T₂.1.isLt; omega
      have h1' : T₁.1.val = e.1.val - 1 := by omega
      rw [h1'] at ht1; rw [← h2] at ht2
      exact no_double_of_width_two hC hs0 hsn he.1 he.2.1 he.2.2.1
        (hsimple e.2.1) (hsimple e.2.2) ht1 hu1.2.1 hu1.2.2 ht2 hu2.2.1 hu2.2.2
    · omega

private lemma segL_unique {ℓ : Fin n} {j : Fin word.length}
    {e₁ e₂ : Fin n × Fin word.length × Fin word.length}
    (h1 : IsSegL n word ℓ j e₁) (h2 : IsSegL n word ℓ j e₂) :
    e₁ = e₂ := by
  have hs : e₁.1 = e₂.1 := Fin.ext (h1.2.2.1.trans h2.2.2.1.symm)
  rcases h1.2.2.2 with ⟨hlt1, he1⟩ | ⟨hgt1, he1⟩ <;>
  rcases h2.2.2.2 with ⟨hlt2, he2⟩ | ⟨hgt2, he2⟩
  · have hlast : e₁.2.2 = e₂.2.2 := he1.trans he2.symm
    have hfirst : e₁.2.1 = e₂.2.1 := by
      rcases lt_trichotomy e₁.2.1 e₂.2.1 with hlt | heq | hgt
      · exact False.elim (h1.1.2.2.2 e₂.2.1 hlt (by rw [he1, ← he2]; exact h2.1.1)
          (by rw [hs]; exact h2.1.2.1))
      · exact heq
      · exact False.elim (h2.1.2.2.2 e₁.2.1 hgt (by rw [he2, ← he1]; exact h1.1.1)
          (by rw [← hs]; exact h1.1.2.1))
    exact Prod.ext hs (Prod.ext hfirst hlast)
  · omega
  · omega
  · have hfirst : e₁.2.1 = e₂.2.1 := he1.trans he2.symm
    have hlast : e₁.2.2 = e₂.2.2 := by
      rcases lt_trichotomy e₁.2.2 e₂.2.2 with hlt | heq | hgt
      · exact False.elim (h2.1.2.2.2 e₁.2.2 (by rw [he2, ← he1]; exact h1.1.1) hlt
          (by rw [← hs]; exact h1.1.2.2.1))
      · exact heq
      · exact False.elim (h1.1.2.2.2 e₂.2.2 (by rw [he1, ← he2]; exact h2.1.1) hgt
          (by rw [hs]; exact h2.1.2.2.1))
    exact Prod.ext hs (Prod.ext hfirst hlast)

private lemma segR_unique {ℓ : Fin n} {j : Fin word.length}
    {e₁ e₂ : Fin n × Fin word.length × Fin word.length}
    (h1 : IsSegR n word ℓ j e₁) (h2 : IsSegR n word ℓ j e₂) :
    e₁ = e₂ := by
  have hs : e₁.1 = e₂.1 := Fin.ext (h1.2.2.1.trans h2.2.2.1.symm)
  rcases h1.2.2.2 with ⟨hlt1, he1⟩ | ⟨hgt1, he1⟩ <;>
  rcases h2.2.2.2 with ⟨hlt2, he2⟩ | ⟨hgt2, he2⟩
  · have hfirst : e₁.2.1 = e₂.2.1 := he1.trans he2.symm
    have hlast : e₁.2.2 = e₂.2.2 := by
      rcases lt_trichotomy e₁.2.2 e₂.2.2 with hlt | heq | hgt
      · exact False.elim (h2.1.2.2.2 e₁.2.2 (by rw [he2, ← he1]; exact h1.1.1) hlt
          (by rw [← hs]; exact h1.1.2.2.1))
      · exact heq
      · exact False.elim (h1.1.2.2.2 e₂.2.2 (by rw [he1, ← he2]; exact h2.1.1) hgt
          (by rw [hs]; exact h2.1.2.2.1))
    exact Prod.ext hs (Prod.ext hfirst hlast)
  · omega
  · omega
  · have hlast : e₁.2.2 = e₂.2.2 := he1.trans he2.symm
    have hfirst : e₁.2.1 = e₂.2.1 := by
      rcases lt_trichotomy e₁.2.1 e₂.2.1 with hlt | heq | hgt
      · exact False.elim (h1.1.2.2.2 e₂.2.1 hlt (by rw [he1, ← he2]; exact h2.1.1)
          (by rw [hs]; exact h2.1.2.1))
      · exact heq
      · exact False.elim (h2.1.2.2.2 e₁.2.1 hgt (by rw [he2, ← he1]; exact h1.1.1)
          (by rw [← hs]; exact h1.1.2.1))
    exact Prod.ext hs (Prod.ext hfirst hlast)

/-! ### Section 3: Exact Pairing of Triangle Side-Hits (Fiber Size 0 or 2!) -/

/-- Exact characterization of the `IsSegL` crossings incident to any triangle `T`:
    for every wire `ℓ`, the set of crossings `j` whose `<`-side segment borders `T`
    has cardinality either `0` or `2`! -/
private lemma card_triangle_segL_even (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    (ℓ : Fin n) (T : Fin (n - 1) × Fin word.length × Fin word.length)
    (htri : Triangle word T.1.val T.2.1 T.2.2) :
    Even (Finset.univ.filter (fun j : Fin word.length =>
      ∃ e, IsSegL n word ℓ j e ∧ UsesSeg n word T e)).card := by
  rcases T with ⟨⟨g, hg⟩, f, l⟩
  dsimp only at htri ⊢
  obtain ⟨hfl, hfC, hlC, hnoC, t, ⟨hft, htl, htT⟩, ht_uniq⟩ := htri
  have hsf : (word.get f).startSlot = g := (closesFace_iff_simple hsimple f g).mp hfC
  have hsl : (word.get l).startSlot = g := (closesFace_iff_simple hsimple l g).mp hlC
  have htT' := (touchesFace_iff_simple hsimple t g).mp htT
  have hno_g : ∀ k : Fin word.length, f < k → k < l → (word.get k).startSlot ≠ g := fun k h1 h2 => by
    have := hnoC k h1 h2; rwa [closesFace_iff_simple hsimple k g] at this
  have hno_touch : ∀ k : Fin word.length, f < k → k < l → k ≠ t →
      (word.get k).startSlot ≠ g + 1 ∧ (word.get k).startSlot + 1 ≠ g := by
    intro k h1 h2 hkt
    constructor <;> intro heq
    · exact hkt (ht_uniq k ⟨h1, h2, (touchesFace_iff_simple hsimple k g).mpr (Or.inl heq)⟩)
    · exact hkt (ht_uniq k ⟨h1, h2, (touchesFace_iff_simple hsimple k g).mpr (Or.inr heq)⟩)
  set Fset := Finset.univ.filter (fun j : Fin word.length =>
    ∃ e, IsSegL n word ℓ j e ∧ UsesSeg n word (⟨g, hg⟩, f, l) e)
  -- Helper: any j ∈ Fset is one of f, t, l
  rcases htT' with hst | hst
  · -- Type U: s t = g + 1
    have hno_slot_g : ∀ k : Fin word.length, f < k → k < l → ¬ HitsSlot word k g := by
      intro k h1 h2 hk
      rw [hitsSlot_iff_simple hsimple k g] at hk
      rcases hk with hkg | hkg
      · exact hno_g k h1 h2 hkg.symm
      · have hkt : k = t := ht_uniq k ⟨h1, h2, (touchesFace_iff_simple hsimple k g).mpr (Or.inr hkg.symm)⟩
        subst hkt; omega
    have hno_slot_g1 : ∀ k : Fin word.length, f < k → k < l → k ≠ t → ¬ HitsSlot word k (g + 1) := by
      intro k h1 h2 hkt hk
      rw [hitsSlot_iff_simple hsimple k (g + 1)] at hk
      rcases hk with hkg | hkg
      · exact (hno_touch k h1 h2 hkt).1 hkg.symm
      · exact hno_g k h1 h2 (by omega)
    let e_long : Fin n × Fin word.length × Fin word.length := (⟨g, by omega⟩, f, l)
    let e_1 : Fin n × Fin word.length × Fin word.length := (⟨g + 1, by omega⟩, f, t)
    let e_2 : Fin n × Fin word.length × Fin word.length := (⟨g + 1, by omega⟩, t, l)
    have he_long : IsSeg n word e_long :=
      ⟨hfl, (hitsSlot_iff_simple hsimple f g).mpr (Or.inl hsf.symm),
        (hitsSlot_iff_simple hsimple l g).mpr (Or.inl hsl.symm), hno_slot_g⟩
    have he_1 : IsSeg n word e_1 :=
      ⟨hft, (hitsSlot_iff_simple hsimple f (g + 1)).mpr (Or.inr (by omega)),
        (hitsSlot_iff_simple hsimple t (g + 1)).mpr (Or.inl hst.symm),
        fun k h1 h2 => hno_slot_g1 k h1 (lt_trans h2 htl) (ne_of_lt h2)⟩
    have he_2 : IsSeg n word e_2 :=
      ⟨htl, (hitsSlot_iff_simple hsimple t (g + 1)).mpr (Or.inl hst.symm),
        (hitsSlot_iff_simple hsimple l (g + 1)).mpr (Or.inr (by omega)),
        fun k h1 h2 => hno_slot_g1 k (lt_trans hft h1) h2 (ne_of_gt h1)⟩
    -- Track the 3 wires a < b < c
    set a := wireAt n word f.val g
    set b := wireAt n word f.val (g + 1)
    set c := wireAt n word t.val (g + 2)
    have hab : a < b := by have h := wireAt_step_lt hC hsimple f; rw [hsf] at h; exact h
    have ha_t : wireAt n word t.val (g + 1) = a := by
      have h1 := seg_wire_const hC he_1 (t := t.val) (by dsimp [e_1]; omega) (le_refl _); dsimp only [e_1] at h1
      have h2 := wireAt_succ_right hC hsimple f
      rw [hsf] at h2; exact h1.trans h2
    have hac : a < c := by
      have hlt := wireAt_step_lt hC hsimple t
      rw [hst, ha_t] at hlt; exact hlt
    have hb_l : wireAt n word l.val g = b := by
      have h1 := seg_wire_const hC he_long (t := l.val) (by dsimp [e_long]; omega) (le_refl _); dsimp only [e_long] at h1
      have h2 := wireAt_succ_left hC hsimple f
      rw [hsf] at h2; exact h1.trans h2
    have hc_l : wireAt n word l.val (g + 1) = c := by
      have h1 := seg_wire_const hC he_2 (t := l.val) (by dsimp [e_2]; omega) (le_refl _); dsimp only [e_2] at h1
      have h2 := wireAt_succ_left hC hsimple t
      rw [hst] at h2; exact h1.trans h2
    have hbc : b < c := by
      have hlt := wireAt_step_lt hC hsimple l
      rw [hsl, hb_l, hc_l] at hlt; exact hlt
    -- Any e used by T is e_long, e_1, or e_2
    have hseg_cases : ∀ e, IsSeg n word e → UsesSeg n word (⟨g, hg⟩, f, l) e →
        e = e_long ∨ e = e_1 ∨ e = e_2 := by
      intro e he hu
      dsimp only [UsesSeg] at hu
      rcases hu.1 with heg | heg
      · left
        have he1 : e.2.1 = f := by
          rcases eq_or_lt_of_le hu.2.1 with h | h
          · exact h.symm
          · exact False.elim (hno_slot_g e.2.1 h (lt_of_lt_of_le he.1 hu.2.2) (by rw [← heg]; exact he.2.1))
        have he2 : e.2.2 = l := by
          rcases eq_or_lt_of_le hu.2.2 with h | h
          · exact h
          · exact False.elim (hno_slot_g e.2.2 (lt_of_le_of_lt hu.2.1 he.1) h (by rw [← heg]; exact he.2.2.1))
        exact Prod.ext (Fin.ext heg) (Prod.ext he1 he2)
      · have hmem3 : ∀ k : Fin word.length, f ≤ k → k ≤ l → HitsSlot word k (g + 1) →
            k = f ∨ k = t ∨ k = l := by
          intro k h1 h2 hk
          by_cases hkf : k = f; · exact Or.inl hkf
          by_cases hkl : k = l; · exact Or.inr (Or.inr hkl)
          by_cases hkt : k = t; · exact Or.inr (Or.inl hkt)
          exact False.elim (hno_slot_g1 k (lt_of_le_of_ne h1 (Ne.symm hkf))
            (lt_of_le_of_ne h2 hkl) hkt hk)
        have hm1 := hmem3 e.2.1 hu.2.1 (le_trans (le_of_lt he.1) hu.2.2) (by rw [← heg]; exact he.2.1)
        have hm2 := hmem3 e.2.2 (le_trans hu.2.1 (le_of_lt he.1)) hu.2.2 (by rw [← heg]; exact he.2.2.1)
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        · exact Or.inr (Or.inl (Prod.ext (Fin.ext heg) (Prod.ext h1 h2)))
        · exfalso
          exact he.2.2.2 t (by rw [h1]; exact hft) (by rw [h2]; exact htl)
            (by rw [heg, hitsSlot_iff_simple hsimple t (g + 1)]; exact Or.inl hst.symm)
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm hft hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        · exact Or.inr (Or.inr (Prod.ext (Fin.ext heg) (Prod.ext h1 h2)))
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm hfl hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm htl hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
    -- Characterize Fset by whether ℓ = a, ℓ = c, or neither!
    by_cases hℓa : ℓ.val = a
    · have hF_eq : Fset = {f, t} := by
        ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
          rcases hseg_cases e he hu with rfl | rfl | rfl
          · rcases hdir with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
            · exfalso
              rcases hhit with h | h
              · rw [hsl, hb_l] at h; omega
              · rw [hsl, hc_l] at h; omega
            · exact Or.inl rfl
          · exfalso
            rcases hdir with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.1 hlt
              rw [hst, ha_t] at hp; omega
            · dsimp only [e_1] at heslot; omega
          · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · dsimp only [e_2] at heslot; omega
            · exact Or.inr rfl
        · rintro (rfl | rfl)
          · refine ⟨e_long, ⟨he_long, Or.inl (by rw [hsf]; exact hℓa.symm), hsf.symm, Or.inr ⟨?_, rfl⟩⟩,
              ⟨Or.inl rfl, le_refl _, le_refl _⟩⟩
            unfold otherWire; rw [hsf, if_pos hℓa.symm]; omega
          · refine ⟨e_2, ⟨he_2, Or.inl (by rw [hst, ha_t]; exact hℓa.symm), hst.symm, Or.inr ⟨?_, rfl⟩⟩,
              ⟨Or.inr rfl, le_of_lt hft, le_refl _⟩⟩
            unfold otherWire; rw [hst, ha_t, if_pos hℓa.symm, show g + 1 + 1 = g + 2 by omega, hℓa]; exact hac
      rw [hF_eq, Finset.card_pair (ne_of_lt hft)]; exact even_two
    · by_cases hℓc : ℓ.val = c
      · have hF_eq : Fset = {t, l} := by
          ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
            rcases hseg_cases e he hu with rfl | rfl | rfl
            · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inr rfl
              · exfalso; rcases hhit with h | h
                · rw [hsf] at h; change a = ℓ.val at h; omega
                · rw [hsf] at h; change b = ℓ.val at h; omega
            · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inl rfl
              · dsimp only [e_1] at heslot; omega
            · exfalso
              rcases hdir with ⟨_, rfl⟩ | ⟨hgt, rfl⟩
              · dsimp only [e_2] at heslot; omega
              · have hp := (hitsWire_other_props hC hsimple hhit).2.2.2 hgt
                rw [hst, ha_t] at hp; omega
          · rintro (rfl | rfl)
            · refine ⟨e_1, ⟨he_1, Or.inr (by rw [hst]; exact hℓc.symm), hst.symm, Or.inl ⟨?_, rfl⟩⟩,
                ⟨Or.inr rfl, le_refl _, le_of_lt htl⟩⟩
              unfold otherWire; rw [hst, ha_t, if_neg (by omega)]; omega
            · refine ⟨e_long, ⟨he_long, Or.inr (by rw [hsl, hc_l]; exact hℓc.symm), hsl.symm, Or.inl ⟨?_, rfl⟩⟩,
                ⟨Or.inl rfl, le_refl _, le_refl _⟩⟩
              unfold otherWire; rw [hsl, hb_l, if_neg (by omega)]; omega
        rw [hF_eq, Finset.card_pair (ne_of_lt htl)]; exact even_two
      · have hF_eq : Fset = ∅ := by
          ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
          rcases hseg_cases e he hu with rfl | rfl | rfl
          · rcases hdir with ⟨hlt, rfl⟩ | ⟨hgt, rfl⟩
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.1 hlt
              rw [hsl, hc_l] at hp; exact hℓc hp.2.symm
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.2 hgt
              rw [hsf] at hp; exact hℓa hp.1.symm
          · rcases hdir with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.1 hlt
              rw [hst] at hp; exact hℓc hp.2.symm
            · dsimp only [e_1] at heslot; omega
          · rcases hdir with ⟨_, rfl⟩ | ⟨hgt, rfl⟩
            · dsimp only [e_2] at heslot; omega
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.2 hgt
              rw [hst, ha_t] at hp; exact hℓa hp.1.symm
        rw [hF_eq, Finset.card_empty]; exact ⟨0, rfl⟩
  · -- Type D: s t + 1 = g
    have hno_slot_g1 : ∀ k : Fin word.length, f < k → k < l → ¬ HitsSlot word k (g + 1) := by
      intro k h1 h2 hk
      rw [hitsSlot_iff_simple hsimple k (g + 1)] at hk
      rcases hk with hkg | hkg
      · have hkt : k = t := ht_uniq k ⟨h1, h2, (touchesFace_iff_simple hsimple k g).mpr (Or.inl hkg.symm)⟩
        subst hkt; omega
      · exact hno_g k h1 h2 (by omega)
    have hno_slot_g : ∀ k : Fin word.length, f < k → k < l → k ≠ t → ¬ HitsSlot word k g := by
      intro k h1 h2 hkt hk
      rw [hitsSlot_iff_simple hsimple k g] at hk
      rcases hk with hkg | hkg
      · exact hno_g k h1 h2 hkg.symm
      · exact (hno_touch k h1 h2 hkt).2 hkg.symm
    let e_long : Fin n × Fin word.length × Fin word.length := (⟨g + 1, by omega⟩, f, l)
    let e_1 : Fin n × Fin word.length × Fin word.length := (⟨g, by omega⟩, f, t)
    let e_2 : Fin n × Fin word.length × Fin word.length := (⟨g, by omega⟩, t, l)
    have he_long : IsSeg n word e_long :=
      ⟨hfl, (hitsSlot_iff_simple hsimple f (g + 1)).mpr (Or.inr (by omega)),
        (hitsSlot_iff_simple hsimple l (g + 1)).mpr (Or.inr (by omega)), hno_slot_g1⟩
    have he_1 : IsSeg n word e_1 :=
      ⟨hft, (hitsSlot_iff_simple hsimple f g).mpr (Or.inl hsf.symm),
        (hitsSlot_iff_simple hsimple t g).mpr (Or.inr hst.symm),
        fun k h1 h2 => hno_slot_g k h1 (lt_trans h2 htl) (ne_of_lt h2)⟩
    have he_2 : IsSeg n word e_2 :=
      ⟨htl, (hitsSlot_iff_simple hsimple t g).mpr (Or.inr hst.symm),
        (hitsSlot_iff_simple hsimple l g).mpr (Or.inl hsl.symm),
        fun k h1 h2 => hno_slot_g k (lt_trans hft h1) h2 (ne_of_gt h1)⟩
    set a := wireAt n word f.val g
    set b := wireAt n word f.val (g + 1)
    set d := wireAt n word t.val (word.get t).startSlot
    have hab : a < b := by have h := wireAt_step_lt hC hsimple f; rw [hsf] at h; exact h
    have ha_l : wireAt n word l.val (g + 1) = a := by
      have h1 := seg_wire_const hC he_long (t := l.val) (by dsimp [e_long]; omega) (le_refl _); dsimp only [e_long] at h1
      have h2 := wireAt_succ_right hC hsimple f
      rw [hsf] at h2; exact h1.trans h2
    have hd_l : wireAt n word l.val g = d := by
      have h1 := seg_wire_const hC he_2 (t := l.val) (by dsimp [e_2]; omega) (le_refl _); dsimp only [e_2] at h1
      have h2 := wireAt_succ_right hC hsimple t
      rw [hst] at h2; exact h1.trans h2
    have hda : d < a := by
      have hlt := wireAt_step_lt hC hsimple l
      rw [hsl, hd_l, ha_l] at hlt; exact hlt
    have hseg_cases : ∀ e, IsSeg n word e → UsesSeg n word (⟨g, hg⟩, f, l) e →
        e = e_long ∨ e = e_1 ∨ e = e_2 := by
      intro e he hu
      dsimp only [UsesSeg] at hu
      rcases hu.1 with heg | heg
      · have hmem3 : ∀ k : Fin word.length, f ≤ k → k ≤ l → HitsSlot word k g →
            k = f ∨ k = t ∨ k = l := by
          intro k h1 h2 hk
          by_cases hkf : k = f; · exact Or.inl hkf
          by_cases hkl : k = l; · exact Or.inr (Or.inr hkl)
          by_cases hkt : k = t; · exact Or.inr (Or.inl hkt)
          exact False.elim (hno_slot_g k (lt_of_le_of_ne h1 (Ne.symm hkf))
            (lt_of_le_of_ne h2 hkl) hkt hk)
        have hm1 := hmem3 e.2.1 hu.2.1 (le_trans (le_of_lt he.1) hu.2.2) (by rw [← heg]; exact he.2.1)
        have hm2 := hmem3 e.2.2 (le_trans hu.2.1 (le_of_lt he.1)) hu.2.2 (by rw [← heg]; exact he.2.2.1)
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        · exact Or.inr (Or.inl (Prod.ext (Fin.ext heg) (Prod.ext h1 h2)))
        · exfalso
          exact he.2.2.2 t (by rw [h1]; exact hft) (by rw [h2]; exact htl)
            (by rw [heg, hitsSlot_iff_simple hsimple t g]; exact Or.inr hst.symm)
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm hft hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        · exact Or.inr (Or.inr (Prod.ext (Fin.ext heg) (Prod.ext h1 h2)))
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm hfl hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm htl hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
      · left
        have he1 : e.2.1 = f := by
          rcases eq_or_lt_of_le hu.2.1 with h | h
          · exact h.symm
          · exact False.elim (hno_slot_g1 e.2.1 h (lt_of_lt_of_le he.1 hu.2.2) (by rw [← heg]; exact he.2.1))
        have he2 : e.2.2 = l := by
          rcases eq_or_lt_of_le hu.2.2 with h | h
          · exact h
          · exact False.elim (hno_slot_g1 e.2.2 (lt_of_le_of_lt hu.2.1 he.1) h (by rw [← heg]; exact he.2.2.1))
        exact Prod.ext (Fin.ext heg) (Prod.ext he1 he2)
    by_cases hℓa : ℓ.val = a
    · have hF_eq : Fset = {f, l} := by
        ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
          rcases hseg_cases e he hu with rfl | rfl | rfl
          · exfalso; rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> dsimp only [e_long] at heslot <;> omega
          · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · dsimp only [e_1] at heslot; omega
            · exact Or.inl rfl
          · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr rfl
            · dsimp only [e_2] at heslot; omega
        · rintro (rfl | rfl)
          · refine ⟨e_1, ⟨he_1, Or.inl (by rw [hsf]; exact hℓa.symm), hsf.symm, Or.inr ⟨?_, rfl⟩⟩,
              ⟨Or.inl rfl, le_refl _, le_of_lt htl⟩⟩
            unfold otherWire; rw [hsf, if_pos hℓa.symm]; omega
          · refine ⟨e_2, ⟨he_2, Or.inr (by rw [hsl, ha_l]; exact hℓa.symm), hsl.symm, Or.inl ⟨?_, rfl⟩⟩,
              ⟨Or.inl rfl, le_of_lt hft, le_refl _⟩⟩
            unfold otherWire; rw [hsl, hd_l, if_neg (by omega)]; omega
      rw [hF_eq, Finset.card_pair (ne_of_lt hfl)]; exact even_two
    · have hF_eq : Fset = ∅ := by
        ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
        rcases hseg_cases e he hu with rfl | rfl | rfl
        · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> dsimp only [e_long] at heslot <;> omega
        · rcases hdir with ⟨_, rfl⟩ | ⟨hgt, rfl⟩
          · dsimp only [e_1] at heslot; omega
          · have hp := (hitsWire_other_props hC hsimple hhit).2.2.2 hgt
            rw [hsf] at hp; exact hℓa hp.1.symm
        · rcases hdir with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
          · have hp := (hitsWire_other_props hC hsimple hhit).2.2.1 hlt
            rw [hsl, ha_l] at hp; exact hℓa hp.2.symm
          · dsimp only [e_2] at heslot; omega
      rw [hF_eq, Finset.card_empty]; exact ⟨0, rfl⟩

/-- Exact mirror for `IsSegR`: for every wire `ℓ` and triangle `T`, the set of crossings `j`
    whose `>`-side segment borders `T` has cardinality either `0` or `2`! -/
private lemma card_triangle_segR_even (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    (ℓ : Fin n) (T : Fin (n - 1) × Fin word.length × Fin word.length)
    (htri : Triangle word T.1.val T.2.1 T.2.2) :
    Even (Finset.univ.filter (fun j : Fin word.length =>
      ∃ e, IsSegR n word ℓ j e ∧ UsesSeg n word T e)).card := by
  rcases T with ⟨⟨g, hg⟩, f, l⟩
  dsimp only at htri ⊢
  obtain ⟨hfl, hfC, hlC, hnoC, t, ⟨hft, htl, htT⟩, ht_uniq⟩ := htri
  have hsf : (word.get f).startSlot = g := (closesFace_iff_simple hsimple f g).mp hfC
  have hsl : (word.get l).startSlot = g := (closesFace_iff_simple hsimple l g).mp hlC
  have htT' := (touchesFace_iff_simple hsimple t g).mp htT
  have hno_g : ∀ k : Fin word.length, f < k → k < l → (word.get k).startSlot ≠ g := fun k h1 h2 => by
    have := hnoC k h1 h2; rwa [closesFace_iff_simple hsimple k g] at this
  have hno_touch : ∀ k : Fin word.length, f < k → k < l → k ≠ t →
      (word.get k).startSlot ≠ g + 1 ∧ (word.get k).startSlot + 1 ≠ g := by
    intro k h1 h2 hkt
    constructor <;> intro heq
    · exact hkt (ht_uniq k ⟨h1, h2, (touchesFace_iff_simple hsimple k g).mpr (Or.inl heq)⟩)
    · exact hkt (ht_uniq k ⟨h1, h2, (touchesFace_iff_simple hsimple k g).mpr (Or.inr heq)⟩)
  set Fset := Finset.univ.filter (fun j : Fin word.length =>
    ∃ e, IsSegR n word ℓ j e ∧ UsesSeg n word (⟨g, hg⟩, f, l) e)
  rcases htT' with hst | hst
  · -- Type U: s t = g + 1 (only ℓ = b gives {f, l}; all others give ∅)
    have hno_slot_g : ∀ k : Fin word.length, f < k → k < l → ¬ HitsSlot word k g := by
      intro k h1 h2 hk
      rw [hitsSlot_iff_simple hsimple k g] at hk
      rcases hk with hkg | hkg
      · exact hno_g k h1 h2 hkg.symm
      · have hkt : k = t := ht_uniq k ⟨h1, h2, (touchesFace_iff_simple hsimple k g).mpr (Or.inr hkg.symm)⟩
        subst hkt; omega
    have hno_slot_g1 : ∀ k : Fin word.length, f < k → k < l → k ≠ t → ¬ HitsSlot word k (g + 1) := by
      intro k h1 h2 hkt hk
      rw [hitsSlot_iff_simple hsimple k (g + 1)] at hk
      rcases hk with hkg | hkg
      · exact (hno_touch k h1 h2 hkt).1 hkg.symm
      · exact hno_g k h1 h2 (by omega)
    let e_long : Fin n × Fin word.length × Fin word.length := (⟨g, by omega⟩, f, l)
    let e_1 : Fin n × Fin word.length × Fin word.length := (⟨g + 1, by omega⟩, f, t)
    let e_2 : Fin n × Fin word.length × Fin word.length := (⟨g + 1, by omega⟩, t, l)
    have he_long : IsSeg n word e_long :=
      ⟨hfl, (hitsSlot_iff_simple hsimple f g).mpr (Or.inl hsf.symm),
        (hitsSlot_iff_simple hsimple l g).mpr (Or.inl hsl.symm), hno_slot_g⟩
    have he_1 : IsSeg n word e_1 :=
      ⟨hft, (hitsSlot_iff_simple hsimple f (g + 1)).mpr (Or.inr (by omega)),
        (hitsSlot_iff_simple hsimple t (g + 1)).mpr (Or.inl hst.symm),
        fun k h1 h2 => hno_slot_g1 k h1 (lt_trans h2 htl) (ne_of_lt h2)⟩
    have he_2 : IsSeg n word e_2 :=
      ⟨htl, (hitsSlot_iff_simple hsimple t (g + 1)).mpr (Or.inl hst.symm),
        (hitsSlot_iff_simple hsimple l (g + 1)).mpr (Or.inr (by omega)),
        fun k h1 h2 => hno_slot_g1 k (lt_trans hft h1) h2 (ne_of_gt h1)⟩
    set a := wireAt n word f.val g
    set b := wireAt n word f.val (g + 1)
    set c := wireAt n word t.val (g + 2)
    have hab : a < b := by have h := wireAt_step_lt hC hsimple f; rw [hsf] at h; exact h
    have hb_l : wireAt n word l.val g = b := by
      have h1 := seg_wire_const hC he_long (t := l.val) (by dsimp [e_long]; omega) (le_refl _); dsimp only [e_long] at h1
      have h2 := wireAt_succ_left hC hsimple f
      rw [hsf] at h2; exact h1.trans h2
    have hc_l : wireAt n word l.val (g + 1) = c := by
      have h1 := seg_wire_const hC he_2 (t := l.val) (by dsimp [e_2]; omega) (le_refl _); dsimp only [e_2] at h1
      have h2 := wireAt_succ_left hC hsimple t
      rw [hst] at h2; exact h1.trans h2
    have hbc : b < c := by
      have hlt := wireAt_step_lt hC hsimple l
      rw [hsl, hb_l, hc_l] at hlt; exact hlt
    have hseg_cases : ∀ e, IsSeg n word e → UsesSeg n word (⟨g, hg⟩, f, l) e →
        e = e_long ∨ e = e_1 ∨ e = e_2 := by
      intro e he hu
      dsimp only [UsesSeg] at hu
      rcases hu.1 with heg | heg
      · left
        have he1 : e.2.1 = f := by
          rcases eq_or_lt_of_le hu.2.1 with h | h
          · exact h.symm
          · exact False.elim (hno_slot_g e.2.1 h (lt_of_lt_of_le he.1 hu.2.2) (by rw [← heg]; exact he.2.1))
        have he2 : e.2.2 = l := by
          rcases eq_or_lt_of_le hu.2.2 with h | h
          · exact h
          · exact False.elim (hno_slot_g e.2.2 (lt_of_le_of_lt hu.2.1 he.1) h (by rw [← heg]; exact he.2.2.1))
        exact Prod.ext (Fin.ext heg) (Prod.ext he1 he2)
      · have hmem3 : ∀ k : Fin word.length, f ≤ k → k ≤ l → HitsSlot word k (g + 1) →
            k = f ∨ k = t ∨ k = l := by
          intro k h1 h2 hk
          by_cases hkf : k = f; · exact Or.inl hkf
          by_cases hkl : k = l; · exact Or.inr (Or.inr hkl)
          by_cases hkt : k = t; · exact Or.inr (Or.inl hkt)
          exact False.elim (hno_slot_g1 k (lt_of_le_of_ne h1 (Ne.symm hkf))
            (lt_of_le_of_ne h2 hkl) hkt hk)
        have hm1 := hmem3 e.2.1 hu.2.1 (le_trans (le_of_lt he.1) hu.2.2) (by rw [← heg]; exact he.2.1)
        have hm2 := hmem3 e.2.2 (le_trans hu.2.1 (le_of_lt he.1)) hu.2.2 (by rw [← heg]; exact he.2.2.1)
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        · exact Or.inr (Or.inl (Prod.ext (Fin.ext heg) (Prod.ext h1 h2)))
        · exfalso
          exact he.2.2.2 t (by rw [h1]; exact hft) (by rw [h2]; exact htl)
            (by rw [heg, hitsSlot_iff_simple hsimple t (g + 1)]; exact Or.inl hst.symm)
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm hft hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        · exact Or.inr (Or.inr (Prod.ext (Fin.ext heg) (Prod.ext h1 h2)))
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm hfl hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm htl hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
    by_cases hℓb : ℓ.val = b
    · have hF_eq : Fset = {f, l} := by
        ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
          rcases hseg_cases e he hu with rfl | rfl | rfl
          · exfalso; rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> dsimp only [e_long] at heslot <;> omega
          · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inl rfl
            · dsimp only [e_1] at heslot; omega
          · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · dsimp only [e_2] at heslot; omega
            · exact Or.inr rfl
        · rintro (rfl | rfl)
          · refine ⟨e_1, ⟨he_1, Or.inr (by rw [hsf]; exact hℓb.symm), by dsimp only [e_1]; omega, Or.inl ⟨?_, rfl⟩⟩,
              ⟨Or.inr rfl, le_refl _, le_of_lt htl⟩⟩
            unfold otherWire; rw [hsf, if_neg (by omega)]; omega
          · refine ⟨e_2, ⟨he_2, Or.inl (by rw [hsl, hb_l]; exact hℓb.symm), by dsimp only [e_2]; omega, Or.inr ⟨?_, rfl⟩⟩,
              ⟨Or.inr rfl, le_of_lt hft, le_refl _⟩⟩
            unfold otherWire; rw [hsl, hb_l, if_pos hℓb.symm]; omega
      rw [hF_eq, Finset.card_pair (ne_of_lt hfl)]; exact even_two
    · have hF_eq : Fset = ∅ := by
        ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
        rcases hseg_cases e he hu with rfl | rfl | rfl
        · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> dsimp only [e_long] at heslot <;> omega
        · rcases hdir with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
          · have hp := (hitsWire_other_props hC hsimple hhit).2.2.1 hlt
            rw [hsf] at hp; exact hℓb hp.2.symm
          · dsimp only [e_1] at heslot; omega
        · rcases hdir with ⟨_, rfl⟩ | ⟨hgt, rfl⟩
          · dsimp only [e_2] at heslot; omega
          · have hp := (hitsWire_other_props hC hsimple hhit).2.2.2 hgt
            rw [hsl, hb_l] at hp; exact hℓb hp.1.symm
      rw [hF_eq, Finset.card_empty]; exact ⟨0, rfl⟩
  · -- Type D: s t + 1 = g (ℓ = b gives {f, t}, ℓ = d gives {t, l}, others give ∅)
    have hno_slot_g1 : ∀ k : Fin word.length, f < k → k < l → ¬ HitsSlot word k (g + 1) := by
      intro k h1 h2 hk
      rw [hitsSlot_iff_simple hsimple k (g + 1)] at hk
      rcases hk with hkg | hkg
      · have hkt : k = t := ht_uniq k ⟨h1, h2, (touchesFace_iff_simple hsimple k g).mpr (Or.inl hkg.symm)⟩
        subst hkt; omega
      · exact hno_g k h1 h2 (by omega)
    have hno_slot_g : ∀ k : Fin word.length, f < k → k < l → k ≠ t → ¬ HitsSlot word k g := by
      intro k h1 h2 hkt hk
      rw [hitsSlot_iff_simple hsimple k g] at hk
      rcases hk with hkg | hkg
      · exact hno_g k h1 h2 hkg.symm
      · exact (hno_touch k h1 h2 hkt).2 hkg.symm
    let e_long : Fin n × Fin word.length × Fin word.length := (⟨g + 1, by omega⟩, f, l)
    let e_1 : Fin n × Fin word.length × Fin word.length := (⟨g, by omega⟩, f, t)
    let e_2 : Fin n × Fin word.length × Fin word.length := (⟨g, by omega⟩, t, l)
    have he_long : IsSeg n word e_long :=
      ⟨hfl, (hitsSlot_iff_simple hsimple f (g + 1)).mpr (Or.inr (by omega)),
        (hitsSlot_iff_simple hsimple l (g + 1)).mpr (Or.inr (by omega)), hno_slot_g1⟩
    have he_1 : IsSeg n word e_1 :=
      ⟨hft, (hitsSlot_iff_simple hsimple f g).mpr (Or.inl hsf.symm),
        (hitsSlot_iff_simple hsimple t g).mpr (Or.inr hst.symm),
        fun k h1 h2 => hno_slot_g k h1 (lt_trans h2 htl) (ne_of_lt h2)⟩
    have he_2 : IsSeg n word e_2 :=
      ⟨htl, (hitsSlot_iff_simple hsimple t g).mpr (Or.inr hst.symm),
        (hitsSlot_iff_simple hsimple l g).mpr (Or.inl hsl.symm),
        fun k h1 h2 => hno_slot_g k (lt_trans hft h1) h2 (ne_of_gt h1)⟩
    set a := wireAt n word f.val g
    set b := wireAt n word f.val (g + 1)
    set d := wireAt n word t.val (word.get t).startSlot
    have hab : a < b := by have h := wireAt_step_lt hC hsimple f; rw [hsf] at h; exact h
    have hb_t : wireAt n word t.val ((word.get t).startSlot + 1) = b := by
      rw [hst]
      have h1 := seg_wire_const hC he_1 (t := t.val) (by dsimp [e_1]; omega) (le_refl _); dsimp only [e_1] at h1
      have h2 := wireAt_succ_left hC hsimple f
      rw [hsf] at h2; exact h1.trans h2
    have hdb : d < b := by
      have hlt := wireAt_step_lt hC hsimple t
      rw [hb_t] at hlt; exact hlt
    have ha_l : wireAt n word l.val (g + 1) = a := by
      have h1 := seg_wire_const hC he_long (t := l.val) (by dsimp [e_long]; omega) (le_refl _); dsimp only [e_long] at h1
      have h2 := wireAt_succ_right hC hsimple f
      rw [hsf] at h2; exact h1.trans h2
    have hd_l : wireAt n word l.val g = d := by
      have h1 := seg_wire_const hC he_2 (t := l.val) (by dsimp [e_2]; omega) (le_refl _); dsimp only [e_2] at h1
      have h2 := wireAt_succ_right hC hsimple t
      rw [hst] at h2; exact h1.trans h2
    have hda : d < a := by
      have hlt := wireAt_step_lt hC hsimple l
      rw [hsl, hd_l, ha_l] at hlt; exact hlt
    have hseg_cases : ∀ e, IsSeg n word e → UsesSeg n word (⟨g, hg⟩, f, l) e →
        e = e_long ∨ e = e_1 ∨ e = e_2 := by
      intro e he hu
      dsimp only [UsesSeg] at hu
      rcases hu.1 with heg | heg
      · have hmem3 : ∀ k : Fin word.length, f ≤ k → k ≤ l → HitsSlot word k g →
            k = f ∨ k = t ∨ k = l := by
          intro k h1 h2 hk
          by_cases hkf : k = f; · exact Or.inl hkf
          by_cases hkl : k = l; · exact Or.inr (Or.inr hkl)
          by_cases hkt : k = t; · exact Or.inr (Or.inl hkt)
          exact False.elim (hno_slot_g k (lt_of_le_of_ne h1 (Ne.symm hkf))
            (lt_of_le_of_ne h2 hkl) hkt hk)
        have hm1 := hmem3 e.2.1 hu.2.1 (le_trans (le_of_lt he.1) hu.2.2) (by rw [← heg]; exact he.2.1)
        have hm2 := hmem3 e.2.2 (le_trans hu.2.1 (le_of_lt he.1)) hu.2.2 (by rw [← heg]; exact he.2.2.1)
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        · exact Or.inr (Or.inl (Prod.ext (Fin.ext heg) (Prod.ext h1 h2)))
        · exfalso
          exact he.2.2.2 t (by rw [h1]; exact hft) (by rw [h2]; exact htl)
            (by rw [heg, hitsSlot_iff_simple hsimple t g]; exact Or.inr hst.symm)
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm hft hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        · exact Or.inr (Or.inr (Prod.ext (Fin.ext heg) (Prod.ext h1 h2)))
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm hfl hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_asymm htl hlt
        · exfalso; have hlt := he.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
      · left
        have he1 : e.2.1 = f := by
          rcases eq_or_lt_of_le hu.2.1 with h | h
          · exact h.symm
          · exact False.elim (hno_slot_g1 e.2.1 h (lt_of_lt_of_le he.1 hu.2.2) (by rw [← heg]; exact he.2.1))
        have he2 : e.2.2 = l := by
          rcases eq_or_lt_of_le hu.2.2 with h | h
          · exact h
          · exact False.elim (hno_slot_g1 e.2.2 (lt_of_le_of_lt hu.2.1 he.1) h (by rw [← heg]; exact he.2.2.1))
        exact Prod.ext (Fin.ext heg) (Prod.ext he1 he2)
    by_cases hℓb : ℓ.val = b
    · have hF_eq : Fset = {f, t} := by
        ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
          rcases hseg_cases e he hu with rfl | rfl | rfl
          · rcases hdir with ⟨_, rfl⟩ | ⟨hgt, rfl⟩
            · exact Or.inl rfl
            · exfalso; rcases hhit with h | h
              · rw [hsl, hd_l] at h; omega
              · rw [hsl, ha_l] at h; omega
          · exfalso
            rcases hdir with ⟨_, rfl⟩ | ⟨hgt, rfl⟩
            · dsimp only [e_1] at heslot; omega
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.2 hgt
              rw [hb_t] at hp; omega
          · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr rfl
            · dsimp only [e_2] at heslot; omega
        · rintro (rfl | rfl)
          · refine ⟨e_long, ⟨he_long, Or.inr (by rw [hsf]; exact hℓb.symm), by dsimp only [e_long]; omega, Or.inl ⟨?_, rfl⟩⟩,
              ⟨Or.inr rfl, le_refl _, le_refl _⟩⟩
            unfold otherWire; rw [hsf, if_neg (by omega)]; omega
          · refine ⟨e_2, ⟨he_2, Or.inr (by rw [hb_t]; exact hℓb.symm), by dsimp only [e_2]; omega, Or.inl ⟨?_, rfl⟩⟩,
              ⟨Or.inl rfl, le_of_lt hft, le_refl _⟩⟩
            unfold otherWire; rw [if_neg (by omega)]; omega
      rw [hF_eq, Finset.card_pair (ne_of_lt hft)]; exact even_two
    · by_cases hℓd : ℓ.val = d
      · have hF_eq : Fset = {t, l} := by
          ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
            rcases hseg_cases e he hu with rfl | rfl | rfl
            · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exfalso; rcases hhit with h | h
                · rw [hsf] at h; change a = ℓ.val at h; omega
                · rw [hsf] at h; change b = ℓ.val at h; omega
              · exact Or.inr rfl
            · rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · dsimp only [e_1] at heslot; omega
              · exact Or.inl rfl
            · exfalso
              rcases hdir with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
              · have hp := (hitsWire_other_props hC hsimple hhit).2.2.1 hlt
                rw [hb_t] at hp; omega
              · dsimp only [e_2] at heslot; omega
          · rintro (rfl | rfl)
            · refine ⟨e_1, ⟨he_1, Or.inl hℓd.symm, by dsimp only [e_1]; omega, Or.inr ⟨?_, rfl⟩⟩,
                ⟨Or.inl rfl, le_refl _, le_of_lt htl⟩⟩
              unfold otherWire; rw [if_pos hℓd.symm, hb_t]; omega
            · refine ⟨e_long, ⟨he_long, Or.inl (by rw [hsl, hd_l]; exact hℓd.symm), by dsimp only [e_long]; omega, Or.inr ⟨?_, rfl⟩⟩,
                ⟨Or.inr rfl, le_refl _, le_refl _⟩⟩
              unfold otherWire; rw [hsl, hd_l, if_pos hℓd.symm, ha_l]; omega
        rw [hF_eq, Finset.card_pair (ne_of_lt htl)]; exact even_two
      · have hF_eq : Fset = ∅ := by
          ext j; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨e, ⟨he, hhit, heslot, hdir⟩, hu⟩
          rcases hseg_cases e he hu with rfl | rfl | rfl
          · rcases hdir with ⟨hlt, rfl⟩ | ⟨hgt, rfl⟩
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.1 hlt
              rw [hsf] at hp; exact hℓb hp.2.symm
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.2 hgt
              rw [hsl, hd_l] at hp; exact hℓd hp.1.symm
          · rcases hdir with ⟨_, rfl⟩ | ⟨hgt, rfl⟩
            · dsimp only [e_1] at heslot; omega
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.2 hgt
              exact hℓd hp.1.symm
          · rcases hdir with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
            · have hp := (hitsWire_other_props hC hsimple hhit).2.2.1 hlt
              rw [hb_t] at hp; exact hℓb hp.2.symm
            · dsimp only [e_2] at heslot; omega
        rw [hF_eq, Finset.card_empty]; exact ⟨0, rfl⟩

/-! ### Section 4: Every Wire Borders at Least One Unused Segment -/

private lemma exists_unused_for_wire (hn : 6 ≤ n) (heven : Even n) (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2) (ℓ : Fin n) :
    ∃ (j : Fin word.length) (e : Fin n × Fin word.length × Fin word.length),
      IsUnused n word e ∧ (IsSegL n word ℓ j e ∨ IsSegR n word ℓ j e) := by
  by_contra hnone
  push Not at hnone
  -- Every IsSegL and IsSegR segment for ℓ is used by some triangle!
  have hall_L : ∀ j e, IsSegL n word ℓ j e →
      ∃ T : Fin (n - 1) × Fin word.length × Fin word.length,
        Triangle word T.1.val T.2.1 T.2.2 ∧ UsesSeg n word T e := by
    intro j e hL
    have hnu := hnone j e
    have hnu' : ¬ IsUnused n word e := fun hu => (hnu hu).1 hL
    unfold IsUnused at hnu'
    push Not at hnu'
    rcases hnu' hL.1 with ⟨g, f, l, hg, htri, huse⟩
    exact ⟨(⟨g, hg⟩, f, l), htri, huse⟩
  have hall_R : ∀ j e, IsSegR n word ℓ j e →
      ∃ T : Fin (n - 1) × Fin word.length × Fin word.length,
        Triangle word T.1.val T.2.1 T.2.2 ∧ UsesSeg n word T e := by
    intro j e hR
    have hnu := hnone j e
    have hnu' : ¬ IsUnused n word e := fun hu => (hnu hu).2 hR
    unfold IsUnused at hnu'
    push Not at hnu'
    rcases hnu' hR.1 with ⟨g, f, l, hg, htri, huse⟩
    exact ⟨(⟨g, hg⟩, f, l), htri, huse⟩
  let C := Finset.univ.filter (HitsWire n word ℓ)
  have hC_card : C.card = n - 1 := card_hitsWire hC hsimple ℓ
  let Tris := (Finset.univ : Finset (Fin (n - 1) × Fin word.length × Fin word.length)).filter
    (fun T => Triangle word T.1.val T.2.1 T.2.2)
  -- Step 4a: #{j ∈ C | ∃ e, IsSegL ℓ j e} is EVEN → ∃ j_L ∈ C with no IsSegL
  let SL := C.filter (fun j => ∃ e, IsSegL n word ℓ j e)
  have hSL_even : Even SL.card := by
    let Pairs := (SL ×ˢ Tris).filter (fun p => ∃ e, IsSegL n word ℓ p.1 e ∧ UsesSeg n word p.2 e)
    have hcard1 : Pairs.card = SL.card := by
      have hfib : Pairs.card = ∑ j ∈ SL,
          (Tris.filter (fun T => ∃ e, IsSegL n word ℓ j e ∧ UsesSeg n word T e)).card := by
        rw [show Pairs = SL.biUnion (fun j =>
            (Tris.filter (fun T => ∃ e, IsSegL n word ℓ j e ∧ UsesSeg n word T e)).image (fun T => (j, T))) by
          ext ⟨j, T⟩; simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hj, hT⟩, hex⟩; exact ⟨j, hj, T, ⟨hT, hex⟩, rfl, rfl⟩
          · rintro ⟨j', hj', T', ⟨hT', hex⟩, rfl, rfl⟩; exact ⟨⟨hj', hT'⟩, hex⟩]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj h2).1.symm
      rw [hfib]
      have hone : ∀ j ∈ SL,
          (Tris.filter (fun T => ∃ e, IsSegL n word ℓ j e ∧ UsesSeg n word T e)).card = 1 := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨e, heL⟩
        rcases hall_L j e heL with ⟨T, hTtri, hTuse⟩
        refine Finset.card_eq_one.mpr ⟨T, ?_⟩
        ext T'; simp only [Finset.mem_filter, Finset.mem_singleton, Tris, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hT'tri, e', he'L, hT'use⟩
          have heeq : e' = e := segL_unique he'L heL
          subst heeq
          exact seg_unique_triangle hC hsimple heL.1 hT'tri hT'use hTtri hTuse
        · rintro rfl; exact ⟨hTtri, e, heL, hTuse⟩
      rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard2 : Even Pairs.card := by
      have hfib : Pairs.card = ∑ T ∈ Tris,
          (SL.filter (fun j => ∃ e, IsSegL n word ℓ j e ∧ UsesSeg n word T e)).card := by
        rw [show Pairs = Tris.biUnion (fun T =>
            (SL.filter (fun j => ∃ e, IsSegL n word ℓ j e ∧ UsesSeg n word T e)).image (fun j => (j, T))) by
          ext ⟨j, T⟩; simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hj, hT⟩, hex⟩; exact ⟨T, hT, j, ⟨hj, hex⟩, rfl, rfl⟩
          · rintro ⟨T', hT', j', ⟨hj', hex⟩, rfl, rfl⟩; exact ⟨⟨hj', hT'⟩, hex⟩]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun T _ => ?_
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        · intro T₁ _ T₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj h2).2.symm
      rw [hfib]
      refine even_sum_of_even Tris _ fun T hT => ?_
      have hSL_eq : SL.filter (fun j => ∃ e, IsSegL n word ℓ j e ∧ UsesSeg n word T e) =
          Finset.univ.filter (fun j => ∃ e, IsSegL n word ℓ j e ∧ UsesSeg n word T e) := by
        ext j; simp only [SL, C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun ⟨e, hL, hU⟩ => ⟨⟨hL.2.1, e, hL⟩, e, hL, hU⟩⟩
      rw [hSL_eq]
      exact card_triangle_segL_even hC hsimple ℓ T (Finset.mem_filter.mp hT).2
    rwa [← hcard1]
  have hL_unb : ∃ jL ∈ C, ¬ ∃ e, IsSegL n word ℓ jL e := by
    by_contra hall
    push Not at hall
    have heq : SL = C := by
      ext j; simp only [SL, Finset.mem_filter]
      exact ⟨fun h => h.1, fun hj => ⟨hj, hall j hj⟩⟩
    rw [heq, hC_card] at hSL_even
    rcases heven with ⟨k, hk⟩
    rcases hSL_even with ⟨r, hr⟩
    omega
  -- Step 4b: #{j ∈ C | ∃ e, IsSegR ℓ j e} is EVEN → ∃ j_R ∈ C with no IsSegR
  let SR := C.filter (fun j => ∃ e, IsSegR n word ℓ j e)
  have hSR_even : Even SR.card := by
    let Pairs := (SR ×ˢ Tris).filter (fun p => ∃ e, IsSegR n word ℓ p.1 e ∧ UsesSeg n word p.2 e)
    have hcard1 : Pairs.card = SR.card := by
      have hfib : Pairs.card = ∑ j ∈ SR,
          (Tris.filter (fun T => ∃ e, IsSegR n word ℓ j e ∧ UsesSeg n word T e)).card := by
        rw [show Pairs = SR.biUnion (fun j =>
            (Tris.filter (fun T => ∃ e, IsSegR n word ℓ j e ∧ UsesSeg n word T e)).image (fun T => (j, T))) by
          ext ⟨j, T⟩; simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hj, hT⟩, hex⟩; exact ⟨j, hj, T, ⟨hT, hex⟩, rfl, rfl⟩
          · rintro ⟨j', hj', T', ⟨hT', hex⟩, rfl, rfl⟩; exact ⟨⟨hj', hT'⟩, hex⟩]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj h2).1.symm
      rw [hfib]
      have hone : ∀ j ∈ SR,
          (Tris.filter (fun T => ∃ e, IsSegR n word ℓ j e ∧ UsesSeg n word T e)).card = 1 := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨e, heR⟩
        rcases hall_R j e heR with ⟨T, hTtri, hTuse⟩
        refine Finset.card_eq_one.mpr ⟨T, ?_⟩
        ext T'; simp only [Finset.mem_filter, Finset.mem_singleton, Tris, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hT'tri, e', he'R, hT'use⟩
          have heeq : e' = e := segR_unique he'R heR
          subst heeq
          exact seg_unique_triangle hC hsimple heR.1 hT'tri hT'use hTtri hTuse
        · rintro rfl; exact ⟨hTtri, e, heR, hTuse⟩
      rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard2 : Even Pairs.card := by
      have hfib : Pairs.card = ∑ T ∈ Tris,
          (SR.filter (fun j => ∃ e, IsSegR n word ℓ j e ∧ UsesSeg n word T e)).card := by
        rw [show Pairs = Tris.biUnion (fun T =>
            (SR.filter (fun j => ∃ e, IsSegR n word ℓ j e ∧ UsesSeg n word T e)).image (fun j => (j, T))) by
          ext ⟨j, T⟩; simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hj, hT⟩, hex⟩; exact ⟨T, hT, j, ⟨hj, hex⟩, rfl, rfl⟩
          · rintro ⟨T', hT', j', ⟨hj', hex⟩, rfl, rfl⟩; exact ⟨⟨hj', hT'⟩, hex⟩]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun T _ => ?_
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        · intro T₁ _ T₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj h2).2.symm
      rw [hfib]
      refine even_sum_of_even Tris _ fun T hT => ?_
      have hSR_eq : SR.filter (fun j => ∃ e, IsSegR n word ℓ j e ∧ UsesSeg n word T e) =
          Finset.univ.filter (fun j => ∃ e, IsSegR n word ℓ j e ∧ UsesSeg n word T e) := by
        ext j; simp only [SR, C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun ⟨e, hR, hU⟩ => ⟨⟨hR.2.1, e, hR⟩, e, hR, hU⟩⟩
      rw [hSR_eq]
      exact card_triangle_segR_even hC hsimple ℓ T (Finset.mem_filter.mp hT).2
    rwa [← hcard1]
  have hR_unb : ∃ jR ∈ C, ¬ ∃ e, IsSegR n word ℓ jR e := by
    by_contra hall
    push Not at hall
    have heq : SR = C := by
      ext j; simp only [SR, Finset.mem_filter]
      exact ⟨fun h => h.1, fun hj => ⟨hj, hall j hj⟩⟩
    rw [heq, hC_card] at hSR_even
    rcases heven with ⟨k, hk⟩
    rcases hSR_even with ⟨r, hr⟩
    omega
  -- Step 4c: Contradiction from unbounded jL (on <-side) and unbounded jR (on >-side)!
  rcases hL_unb with ⟨jL, hjLC, hjL_no⟩
  rcases hR_unb with ⟨jR, hjRC, hjR_no⟩
  have hjL_hit : HitsWire n word ℓ jL := (Finset.mem_filter.mp hjLC).2
  have hjR_hit : HitsWire n word ℓ jR := (Finset.mem_filter.mp hjRC).2
  have hpL := hitsWire_other_props hC hsimple hjL_hit
  have hpR := hitsWire_other_props hC hsimple hjR_hit
  set a := otherWire n word ℓ jL
  set b := otherWire n word ℓ jR
  have ha_side : ∀ c : Fin word.length, HitsWire n word ⟨a, hpL.1⟩ c → c ≠ jL →
      pos n word c.val ℓ.val < pos n word c.val a := by
    intro c hc hcj
    have hbs := startSlot_add_two_le hC hsimple jL
    rcases lt_or_gt_of_ne hpL.2.1 with hlt | hgt
    · have hcL := hpL.2.2.1 hlt
      -- No k < jL hits slot s(jL)
      have hno_bef : ∀ k : Fin word.length, k < jL → ¬ HitsSlot word k (word.get jL).startSlot := by
        intro k hkj hks
        let B := Finset.univ.filter (fun k' : Fin word.length => k' < jL ∧ HitsSlot word k' (word.get jL).startSlot)
        have hBne : B.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, hks⟩⟩
        let i := B.max' hBne
        have hi := Finset.mem_filter.mp (Finset.max'_mem B hBne)
        refine hjL_no ⟨(⟨(word.get jL).startSlot, by omega⟩, i, jL), ?_, hjL_hit, rfl, Or.inl ⟨hlt, rfl⟩⟩
        refine ⟨hi.2.1, hi.2.2, (hitsSlot_iff_simple hsimple jL _).mpr (Or.inl rfl), fun k' h1 h2 hk' => ?_⟩
        have hle := Finset.le_max' B k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hk'⟩)
        exact absurd hle (not_le_of_gt h1)
      have hcj_gt : jL < c := by
        rcases lt_trichotomy c jL with h1 | h1 | h1
        · exfalso
          have ha_const : wireAt n word c.val (word.get jL).startSlot = a := by
            have hconst : wireAt n word jL.val (word.get jL).startSlot =
                wireAt n word c.val (word.get jL).startSlot :=
              foldl_getD_eq_of_no_inB hC (show (word.get jL).startSlot < n by omega)
                (le_of_lt h1) (le_of_lt jL.isLt) (fun k _ hk2 => hno_bef k (Fin.lt_def.mpr hk2))
            rw [← hconst]; exact hcL.1
          have hpos_a : pos n word c.val a = (word.get jL).startSlot := by
            rw [← ha_const, pos_wireAt n word c.val _ (by omega)]
          have hbc := startSlot_add_two_le hC hsimple c
          rcases hc with h | h
          · have h1' : pos n word c.val a = (word.get c).startSlot := by
              dsimp only at h; rw [← h, pos_wireAt n word c.val _ (by omega)]
            exact hno_bef c h1 ((hitsSlot_iff_simple hsimple c _).mpr (Or.inl (by omega)))
          · have h1' : pos n word c.val a = (word.get c).startSlot + 1 := by
              dsimp only at h; rw [← h, pos_wireAt n word c.val _ (by omega)]
            exact hno_bef c h1 ((hitsSlot_iff_simple hsimple c _).mpr (Or.inr (by omega)))
        · exact absurd h1 hcj
        · exact h1
      exact pos_gt_of_cross_lt hC hsimple hlt ℓ.isLt hcL.1 hcL.2 hcj_gt (le_of_lt c.isLt)
    · have hcL := hpL.2.2.2 hgt
      have hno_aft : ∀ k : Fin word.length, jL < k → ¬ HitsSlot word k (word.get jL).startSlot := by
        intro k hjk hks
        let B := Finset.univ.filter (fun k' : Fin word.length => jL < k' ∧ HitsSlot word k' (word.get jL).startSlot)
        have hBne : B.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hks⟩⟩
        let i := B.min' hBne
        have hi := Finset.mem_filter.mp (Finset.min'_mem B hBne)
        refine hjL_no ⟨(⟨(word.get jL).startSlot, by omega⟩, jL, i), ?_, hjL_hit, rfl, Or.inr ⟨hgt, rfl⟩⟩
        refine ⟨hi.2.1, (hitsSlot_iff_simple hsimple jL _).mpr (Or.inl rfl), hi.2.2, fun k' h1 h2 hk' => ?_⟩
        have hge := Finset.min'_le B k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hk'⟩)
        exact absurd hge (not_le_of_gt h2)
      have hcj_lt : c < jL := by
        rcases lt_trichotomy c jL with h1 | h1 | h1
        · exact h1
        · exact absurd h1 hcj
        · exfalso
          have ha_const : wireAt n word c.val (word.get jL).startSlot = a := by
            have hconst : wireAt n word c.val (word.get jL).startSlot =
                wireAt n word (jL.val + 1) (word.get jL).startSlot :=
              foldl_getD_eq_of_no_inB hC (show (word.get jL).startSlot < n by omega)
                (show jL.val + 1 ≤ c.val by omega) (le_of_lt c.isLt)
                (fun k hk1 _ => hno_aft k (Fin.lt_def.mpr (by omega)))
            rw [hconst, wireAt_succ_left hC hsimple jL]; exact hcL.2
          have hpos_a : pos n word c.val a = (word.get jL).startSlot := by
            rw [← ha_const, pos_wireAt n word c.val _ (by omega)]
          have hbc := startSlot_add_two_le hC hsimple c
          rcases hc with h | h
          · have h1' : pos n word c.val a = (word.get c).startSlot := by
              dsimp only at h; rw [← h, pos_wireAt n word c.val _ (by omega)]
            exact hno_aft c h1 ((hitsSlot_iff_simple hsimple c _).mpr (Or.inl (by omega)))
          · have h1' : pos n word c.val a = (word.get c).startSlot + 1 := by
              dsimp only at h; rw [← h, pos_wireAt n word c.val _ (by omega)]
            exact hno_aft c h1 ((hitsSlot_iff_simple hsimple c _).mpr (Or.inr (by omega)))
      exact pos_lt_of_le_cross hC hsimple hgt hpL.1 hcL.1 hcL.2 (le_of_lt hcj_lt)
  have hb_side : ∀ c : Fin word.length, HitsWire n word ⟨b, hpR.1⟩ c → c ≠ jR →
      pos n word c.val b < pos n word c.val ℓ.val := by
    intro c hc hcj
    have hbs := startSlot_add_two_le hC hsimple jR
    rcases lt_or_gt_of_ne hpR.2.1 with hlt | hgt
    · have hcR := hpR.2.2.1 hlt
      have hno_aft : ∀ k : Fin word.length, jR < k → ¬ HitsSlot word k ((word.get jR).startSlot + 1) := by
        intro k hjk hks
        let B := Finset.univ.filter (fun k' : Fin word.length => jR < k' ∧ HitsSlot word k' ((word.get jR).startSlot + 1))
        have hBne : B.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hks⟩⟩
        let i := B.min' hBne
        have hi := Finset.mem_filter.mp (Finset.min'_mem B hBne)
        refine hjR_no ⟨(⟨(word.get jR).startSlot + 1, by omega⟩, jR, i), ?_, hjR_hit, rfl, Or.inl ⟨hlt, rfl⟩⟩
        refine ⟨hi.2.1, (hitsSlot_iff_simple hsimple jR _).mpr (Or.inr rfl), hi.2.2, fun k' h1 h2 hk' => ?_⟩
        have hge := Finset.min'_le B k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hk'⟩)
        exact absurd hge (not_le_of_gt h2)
      have hcj_lt : c < jR := by
        rcases lt_trichotomy c jR with h1 | h1 | h1
        · exact h1
        · exact absurd h1 hcj
        · exfalso
          have hb_const : wireAt n word c.val ((word.get jR).startSlot + 1) = b := by
            have hconst : wireAt n word c.val ((word.get jR).startSlot + 1) =
                wireAt n word (jR.val + 1) ((word.get jR).startSlot + 1) :=
              foldl_getD_eq_of_no_inB hC (show (word.get jR).startSlot + 1 < n by omega)
                (show jR.val + 1 ≤ c.val by omega) (le_of_lt c.isLt)
                (fun k hk1 _ => hno_aft k (Fin.lt_def.mpr (by omega)))
            rw [hconst, wireAt_succ_right hC hsimple jR]; exact hcR.1
          have hpos_b : pos n word c.val b = (word.get jR).startSlot + 1 := by
            rw [← hb_const, pos_wireAt n word c.val _ (by omega)]
          have hbc := startSlot_add_two_le hC hsimple c
          rcases hc with h | h
          · have h1' : pos n word c.val b = (word.get c).startSlot := by
              dsimp only at h; rw [← h, pos_wireAt n word c.val _ (by omega)]
            exact hno_aft c h1 ((hitsSlot_iff_simple hsimple c _).mpr (Or.inl (by omega)))
          · have h1' : pos n word c.val b = (word.get c).startSlot + 1 := by
              dsimp only at h; rw [← h, pos_wireAt n word c.val _ (by omega)]
            exact hno_aft c h1 ((hitsSlot_iff_simple hsimple c _).mpr (Or.inr (by omega)))
      exact pos_lt_of_le_cross hC hsimple hlt ℓ.isLt hcR.1 hcR.2 (le_of_lt hcj_lt)
    · have hcR := hpR.2.2.2 hgt
      have hno_bef : ∀ k : Fin word.length, k < jR → ¬ HitsSlot word k ((word.get jR).startSlot + 1) := by
        intro k hkj hks
        let B := Finset.univ.filter (fun k' : Fin word.length => k' < jR ∧ HitsSlot word k' ((word.get jR).startSlot + 1))
        have hBne : B.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, hks⟩⟩
        let i := B.max' hBne
        have hi := Finset.mem_filter.mp (Finset.max'_mem B hBne)
        refine hjR_no ⟨(⟨(word.get jR).startSlot + 1, by omega⟩, i, jR), ?_, hjR_hit, rfl, Or.inr ⟨hgt, rfl⟩⟩
        refine ⟨hi.2.1, hi.2.2, (hitsSlot_iff_simple hsimple jR _).mpr (Or.inr rfl), fun k' h1 h2 hk' => ?_⟩
        have hle := Finset.le_max' B k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hk'⟩)
        exact absurd hle (not_le_of_gt h1)
      have hcj_gt : jR < c := by
        rcases lt_trichotomy c jR with h1 | h1 | h1
        · exfalso
          have hb_const : wireAt n word c.val ((word.get jR).startSlot + 1) = b := by
            have hconst : wireAt n word jR.val ((word.get jR).startSlot + 1) =
                wireAt n word c.val ((word.get jR).startSlot + 1) :=
              foldl_getD_eq_of_no_inB hC (show (word.get jR).startSlot + 1 < n by omega)
                (le_of_lt h1) (le_of_lt jR.isLt) (fun k _ hk2 => hno_bef k (Fin.lt_def.mpr hk2))
            rw [← hconst]; exact hcR.2
          have hpos_b : pos n word c.val b = (word.get jR).startSlot + 1 := by
            rw [← hb_const, pos_wireAt n word c.val _ (by omega)]
          have hbc := startSlot_add_two_le hC hsimple c
          rcases hc with h | h
          · have h1' : pos n word c.val b = (word.get c).startSlot := by
              dsimp only at h; rw [← h, pos_wireAt n word c.val _ (by omega)]
            exact hno_bef c h1 ((hitsSlot_iff_simple hsimple c _).mpr (Or.inl (by omega)))
          · have h1' : pos n word c.val b = (word.get c).startSlot + 1 := by
              dsimp only at h; rw [← h, pos_wireAt n word c.val _ (by omega)]
            exact hno_bef c h1 ((hitsSlot_iff_simple hsimple c _).mpr (Or.inr (by omega)))
        · exact absurd h1 hcj
        · exact h1
      exact pos_gt_of_cross_lt hC hsimple hgt hpR.1 hcR.1 hcR.2 hcj_gt (le_of_lt c.isLt)
  -- Final clash between a and b!
  by_cases hab : a = b
  · have hCa := card_hitsWire hC hsimple ⟨a, hpL.1⟩
    have hgt1 : 1 < (Finset.univ.filter (HitsWire n word ⟨a, hpL.1⟩)).card := by omega
    rcases Finset.exists_mem_ne hgt1 jL with ⟨c, hc_mem, hcjL⟩
    have hc_hit : HitsWire n word ⟨a, hpL.1⟩ c := (Finset.mem_filter.mp hc_mem).2
    have h1 := ha_side c hc_hit hcjL
    -- Note jL = jR since both cross {a, ℓ}!
    have hjLR : jL = jR := by
      rcases lt_or_gt_of_ne hpL.2.1 with hlt | hgt
      · rcases exists_unique_crossing hC hsimple hlt ℓ.isLt with ⟨_, _, hu⟩
        exact (hu jL (hpL.2.2.1 hlt)).trans (hu jR (by simpa [hab] using hpR.2.2.1 (by omega))).symm
      · rcases exists_unique_crossing hC hsimple hgt hpL.1 with ⟨_, _, hu⟩
        exact (hu jL (hpL.2.2.2 hgt)).trans (hu jR (by simpa [hab] using hpR.2.2.2 (by omega))).symm
    have hc_hit_b : HitsWire n word ⟨b, hpR.1⟩ c := by
      unfold HitsWire at hc_hit ⊢; dsimp only at hc_hit ⊢; rwa [← hab]
    have h2 := hb_side c hc_hit_b (by rwa [← hjLR])
    rw [← hab] at h2; omega
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · rcases exists_unique_crossing hC hsimple hlt hpR.1 with ⟨c, ⟨hc1, hc2⟩, _⟩
      have hbc := startSlot_add_two_le hC hsimple c
      have hpa : pos n word c.val a = (word.get c).startSlot := by
        rw [← hc1, pos_wireAt n word c.val _ (by omega)]
      have hpb : pos n word c.val b = (word.get c).startSlot + 1 := by
        rw [← hc2, pos_wireAt n word c.val _ (by omega)]
      have hcjL : c ≠ jL := by
        intro heq; subst heq
        rcases hjL_hit with h | h
        · rw [hc1] at h; exact hpL.2.1 h
        · rw [hc2] at h; exact hpR.2.1 h
      have hcjR : c ≠ jR := by
        intro heq; subst heq
        rcases hjR_hit with h | h
        · rw [hc1] at h; exact hpL.2.1 h
        · rw [hc2] at h; exact hpR.2.1 h
      have h1 := ha_side c (Or.inl hc1) hcjL
      have h2 := hb_side c (Or.inr hc2) hcjR
      omega
    · rcases exists_unique_crossing hC hsimple hgt hpL.1 with ⟨c, ⟨hc1, hc2⟩, _⟩
      have hbc := startSlot_add_two_le hC hsimple c
      have hpb : pos n word c.val b = (word.get c).startSlot := by
        rw [← hc1, pos_wireAt n word c.val _ (by omega)]
      have hpa : pos n word c.val a = (word.get c).startSlot + 1 := by
        rw [← hc2, pos_wireAt n word c.val _ (by omega)]
      have hcjL : c ≠ jL := by
        intro heq; subst heq
        rcases hjL_hit with h | h
        · rw [hc1] at h; exact hpR.2.1 h
        · rw [hc2] at h; exact hpL.2.1 h
      have hcjR : c ≠ jR := by
        intro heq; subst heq
        rcases hjR_hit with h | h
        · rw [hc1] at h; exact hpR.2.1 h
        · rw [hc2] at h; exact hpL.2.1 h
      have h1 := ha_side c (Or.inr hc2) hcjL
      have h2 := hb_side c (Or.inl hc1) hcjR
      omega

/-! ### Section 5: Double-Counting Over All `n` Wires → `n / 2 ≤ Unused.ncard` -/

private lemma wire_mem_two_ends (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2)
    {ℓ : Fin n} {j : Fin word.length} {e : Fin n × Fin word.length × Fin word.length}
    (hside : IsSegL n word ℓ j e ∨ IsSegR n word ℓ j e) :
    ℓ.val = otherWire n word ⟨wireAt n word (e.2.1.val + 1) e.1.val,
      wireAt_lt n word _ _ e.1.isLt⟩ e.2.1 ∨
    ℓ.val = otherWire n word ⟨wireAt n word (e.2.1.val + 1) e.1.val,
      wireAt_lt n word _ _ e.1.isLt⟩ e.2.2 := by
  set w := wireAt n word (e.2.1.val + 1) e.1.val
  have he_seg : IsSeg n word e := hside.elim (fun h => h.1) (fun h => h.1)
  have hw_end : wireAt n word e.2.2.val e.1.val = w :=
    seg_wire_const hC he_seg (t := e.2.2.val) (by have := he_seg.1; exact Nat.succ_le_of_lt this) (le_refl _)
  rcases hside with ⟨he, hhit, heslot, hdir⟩ | ⟨he, hhit, heslot, hdir⟩
  · have hp := hitsWire_other_props hC hsimple hhit
    rcases hdir with ⟨hlt, rfl⟩ | ⟨hgt, rfl⟩
    · right
      have hpair := hp.2.2.1 hlt
      have hw_eq : wireAt n word (e.2.1.val + 1) e.1.val = otherWire n word ℓ e.2.2 := by
        change w = _; rw [← hw_end, heslot]; exact hpair.1
      unfold otherWire; dsimp only; rw [if_pos (by rw [hw_eq]; exact hpair.1)]; exact hpair.2.symm
    · left
      have hpair := hp.2.2.2 hgt
      have hw_eq : wireAt n word (e.2.1.val + 1) e.1.val = otherWire n word ℓ e.2.1 := by
        rw [heslot, wireAt_succ_left hC hsimple e.2.1]; exact hpair.2
      unfold otherWire; dsimp only; rw [if_neg (by rw [hw_eq, hpair.1]; omega)]; exact hpair.1.symm
  · have hp := hitsWire_other_props hC hsimple hhit
    rcases hdir with ⟨hlt, rfl⟩ | ⟨hgt, rfl⟩
    · left
      have hpair := hp.2.2.1 hlt
      have hw_eq : wireAt n word (e.2.1.val + 1) e.1.val = otherWire n word ℓ e.2.1 := by
        rw [heslot, wireAt_succ_right hC hsimple e.2.1]; exact hpair.1
      unfold otherWire; dsimp only; rw [if_pos (by rw [hw_eq]; exact hpair.1)]; exact hpair.2.symm
    · right
      have hpair := hp.2.2.2 hgt
      have hw_eq : wireAt n word (e.2.1.val + 1) e.1.val = otherWire n word ℓ e.2.2 := by
        change w = _; rw [← hw_end, heslot]; exact hpair.2
      unfold otherWire; dsimp only; rw [if_neg (by rw [hw_eq, hpair.1]; omega)]; exact hpair.1.symm

private theorem solve_H2 : OMA.R_arxiv_2611_03096_R1.H2 := by
  intro n word hn heven hC hsimple
  let UnusedFin : Finset (Fin n × Fin word.length × Fin word.length) :=
    Finset.univ.filter (IsUnused n word)
  have hncard : {e : Fin n × Fin word.length × Fin word.length |
      e.2.1 < e.2.2 ∧
      (word.get e.2.1).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
      (word.get e.2.2).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
      (∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
        ¬ ((word.get k).startSlot ≤ e.1.val ∧
          e.1.val < (word.get k).startSlot + (word.get k).width)) ∧
      ∀ (g : ℕ) (f l : Fin word.length), g < n - 1 → Triangle word g f l →
        ¬ ((e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)}.ncard =
      UnusedFin.card := by
    rw [← Set.ncard_coe_finset UnusedFin]
    congr 1; ext e
    simp only [UnusedFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, IsUnused, IsSeg, HitsSlot]
    tauto
  rw [hncard]
  have hch : ∀ ℓ : Fin n, ∃ e ∈ UnusedFin, ∃ j : Fin word.length,
      IsSegL n word ℓ j e ∨ IsSegR n word ℓ j e := by
    intro ℓ
    rcases exists_unused_for_wire hn heven hC hsimple ℓ with ⟨j, e, hu, hside⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, j, hside⟩
  let pick : Fin n → Fin n × Fin word.length × Fin word.length := fun ℓ => (hch ℓ).choose
  have hpick_mem : ∀ ℓ : Fin n, pick ℓ ∈ UnusedFin := fun ℓ => (hch ℓ).choose_spec.1
  have hpick_side : ∀ ℓ : Fin n, ∃ j : Fin word.length,
      IsSegL n word ℓ j (pick ℓ) ∨ IsSegR n word ℓ j (pick ℓ) := fun ℓ => (hch ℓ).choose_spec.2
  have hfib_le : ∀ e ∈ UnusedFin, (Finset.univ.filter (fun ℓ : Fin n => pick ℓ = e)).card ≤ 2 := by
    intro e _
    let w : Fin n := ⟨wireAt n word (e.2.1.val + 1) e.1.val, wireAt_lt n word _ _ e.1.isLt⟩
    let cand : Finset ℕ := {otherWire n word w e.2.1, otherWire n word w e.2.2}
    have hsub : (Finset.univ.filter (fun ℓ : Fin n => pick ℓ = e)).image Fin.val ⊆ cand := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨ℓ, hℓ, rfl⟩
      have hpe : pick ℓ = e := (Finset.mem_filter.mp hℓ).2
      rcases hpick_side ℓ with ⟨j, hside⟩
      rw [hpe] at hside
      rcases wire_mem_two_ends hC hsimple hside with h1 | h2
      · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [h1]
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [h2]
    calc (Finset.univ.filter (fun ℓ : Fin n => pick ℓ = e)).card
        = ((Finset.univ.filter (fun ℓ : Fin n => pick ℓ = e)).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ cand.card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hsum : n ≤ 2 * UnusedFin.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = ∑ e ∈ UnusedFin, (Finset.univ.filter (fun ℓ : Fin n => pick ℓ = e)).card :=
          Finset.card_eq_sum_card_fiberwise (fun ℓ _ => hpick_mem ℓ)
      _ ≤ ∑ _e ∈ UnusedFin, 2 := Finset.sum_le_sum hfib_le
      _ = 2 * UnusedFin.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end MainProof

end Arxiv261103096H2

theorem OMA.solution : OMA.R_arxiv_2611_03096_R1.H2 :=
  Arxiv261103096H2.solve_H2
