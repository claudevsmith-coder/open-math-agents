import OMAReductions.R_arxiv_2008_13232_R1

open OMA.S_arxiv_2008_13232

/-! ### Part 1: `PrescribedShift [k, 1, 1, 1, 1, 1, k] 0` -/

private abbrev α5 : List ℕ := [1, 1, 1, 1, 1]

private def revFin6 : Equiv.Perm (Vertex α5) where
  toFun x := ⟨5 - x.val, by have hx : x.val < 6 := x.isLt; change 5 - x.val < 6; omega⟩
  invFun x := ⟨5 - x.val, by have hx : x.val < 6 := x.isLt; change 5 - x.val < 6; omega⟩
  left_inv x := by ext; dsimp; have hx : x.val < 6 := x.isLt; omega
  right_inv x := by ext; dsimp; have hx : x.val < 6 := x.isLt; omega

private lemma revFin6_val (x : Vertex α5) : (revFin6 x).val = 5 - x.val := rfl

private lemma revFin6_invol (x : Vertex α5) : revFin6 (revFin6 x) = x :=
  revFin6.left_inv x

private def revSet (A : Finset (Vertex α5)) : Finset (Vertex α5) :=
  Finset.univ.filter fun x => revFin6 x ∉ A

private lemma revSet_card (A : Finset (Vertex α5)) : (revSet A).card = 6 - A.card := by
  have h : revSet A = (A.map revFin6.toEmbedding)ᶜ := by
    ext x
    simp only [revSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro hx ⟨a, ha, hax⟩
      have : a = revFin6 x := by
        calc a = revFin6 (revFin6 a) := (revFin6_invol a).symm
          _ = revFin6 x := congrArg revFin6 hax
      exact hx (this ▸ ha)
    · intro hx hmem
      exact hx ⟨revFin6 x, hmem, revFin6_invol x⟩
  rw [h, Finset.card_compl, Finset.card_map, Fintype.card_fin]
  rfl

private lemma revSet_involutive (A : Finset (Vertex α5)) : revSet (revSet A) = A := by
  ext x
  simp only [revSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not, revFin6_invol]

private lemma revSet_isFenceIdeal (A : Finset (Vertex α5))
    (hA : IsFenceIdeal α5 A) :
    IsFenceIdeal α5 (revSet A) := by
  have htake : ∀ t ≤ 5, (α5.take t).sum = t := by
    intro t ht
    interval_cases t <;> rfl
  have hget : ∀ i : Fin α5.length, α5.get i = 1 := by
    intro i
    fin_cases i <;> rfl
  intro j x y
  dsimp only
  intro hx1 hx2 hxy
  have hjlt : j.val < 5 := j.isLt
  have h1 := htake j.val (by omega)
  have h2 := hget j
  have hx1' : j.val ≤ x.val := by omega
  have hx2' : x.val < j.val + 1 := by omega
  let j' : Fin α5.length := ⟨4 - j.val, by change 4 - j.val < 5; omega⟩
  have h1' := htake j'.val (by dsimp only [j']; omega)
  have h2' := hget j'
  have hj' := hA j' (revFin6 y) (revFin6 x)
    (by rw [revFin6_val]; dsimp only [j'] at h1' ⊢; omega)
    (by rw [revFin6_val]; dsimp only [j'] at h1' h2' ⊢; omega)
    (by rw [revFin6_val, revFin6_val]; omega)
  have hpar : j'.val % 2 = j.val % 2 := by dsimp only [j']; omega
  rw [hpar] at hj'
  simp only [revSet, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs at hj' ⊢
  · exact mt hj'
  · exact mt hj'

private def revIdeal : FenceIdeal α5 ≃ FenceIdeal α5 where
  toFun A := ⟨revSet A.val, revSet_isFenceIdeal A.val A.property⟩
  invFun A := ⟨revSet A.val, revSet_isFenceIdeal A.val A.property⟩
  left_inv A := Subtype.ext (revSet_involutive A.val)
  right_inv A := Subtype.ext (revSet_involutive A.val)

private lemma symmetricRanks_five : SymmetricRanks α5 := by
  intro r hr
  have hr6 : r ≤ 6 := hr
  change {A : FenceIdeal α5 | A.val.card = r}.ncard =
    {A : FenceIdeal α5 | A.val.card = 6 - r}.ncard
  have himg : revIdeal '' {A : FenceIdeal α5 | A.val.card = r} =
      {A : FenceIdeal α5 | A.val.card = 6 - r} := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      show (revSet A.val).card = 6 - r
      rw [revSet_card, hA]
    · intro hB
      refine ⟨revIdeal B, ?_, revIdeal.right_inv B⟩
      show (revSet B.val).card = r
      rw [revSet_card, hB]
      omega
  rw [← himg, Set.ncard_image_of_injective _ revIdeal.injective]

private lemma prescribedShift_family (k : ℕ) : PrescribedShift [k, 1, 1, 1, 1, 1, k] 0 := by
  unfold PrescribedShift
  simp [symmetricRanks_five]

/-! ### Part 2: Coordinate Model for `FenceIdeal [k, 1, 1, 1, 1, 1, k]` -/

private abbrev αk (k : ℕ) : List ℕ := [k, 1, 1, 1, 1, 1, k]

private lemma sum_αk (k : ℕ) : (αk k).sum = 2 * k + 5 := by
  simp only [αk, List.sum_cons, List.sum_nil]
  omega

private def segStart (k : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => k | 2 => k + 1 | 3 => k + 2 | 4 => k + 3 | 5 => k + 4 | _ => k + 5

private def segLen (k : ℕ) : ℕ → ℕ
  | 0 => k | 6 => k | _ => 1

private lemma αk_take_sum (k : ℕ) (j : ℕ) (hj : j < 7) :
    ((αk k).take j).sum = segStart k j := by
  interval_cases j <;> simp [αk, segStart]

private lemma αk_get (k : ℕ) (j : Fin (αk k).length) :
    (αk k).get j = segLen k j.val := by
  rcases j with ⟨j, hj⟩
  have hj7 : j < 7 := hj
  interval_cases j <;> rfl

private structure Tup where
  a : ℕ
  b : ℕ
  m1 : Bool
  m2 : Bool
  m3 : Bool
  m4 : Bool
  deriving DecidableEq

private lemma Tup.mk_eq {x y : Tup} (h1 : x.a = y.a) (h2 : x.b = y.b)
    (h3 : x.m1 = y.m1) (h4 : x.m2 = y.m2) (h5 : x.m3 = y.m3) (h6 : x.m4 = y.m4) : x = y := by
  cases x; cases y; congr

private def Tup.rk (t : Tup) : ℕ :=
  t.a + t.b + t.m1.toNat + t.m2.toNat + t.m3.toNat + t.m4.toNat

private def Tup.le (x y : Tup) : Prop :=
  x.a ≤ y.a ∧ x.b ≤ y.b ∧
  (x.m1 = true → y.m1 = true) ∧ (x.m2 = true → y.m2 = true) ∧
  (x.m3 = true → y.m3 = true) ∧ (x.m4 = true → y.m4 = true)

private instance (x y : Tup) : Decidable (Tup.le x y) := by
  unfold Tup.le; infer_instance

private lemma Tup.le_refl (x : Tup) : Tup.le x x :=
  ⟨le_rfl, le_rfl, id, id, id, id⟩

private lemma Tup.le_trans {x y z : Tup} (h1 : Tup.le x y) (h2 : Tup.le y z) : Tup.le x z :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
   fun h => h2.2.2.1 (h1.2.2.1 h), fun h => h2.2.2.2.1 (h1.2.2.2.1 h),
   fun h => h2.2.2.2.2.1 (h1.2.2.2.2.1 h), fun h => h2.2.2.2.2.2 (h1.2.2.2.2.2 h)⟩

private def Valid (k : ℕ) (t : Tup) : Prop :=
  t.a ≤ k + 1 ∧ t.b ≤ k + 1 ∧
  (t.a = k + 1 → t.m1 = true) ∧
  (t.m4 = true → 1 ≤ t.b) ∧
  (t.m2 = true → t.m1 = true ∧ t.m3 = true) ∧
  (t.m4 = true → t.m3 = true)

private instance (k : ℕ) (t : Tup) : Decidable (Valid k t) := by
  unfold Valid; infer_instance

private def toFinset (k : ℕ) (t : Tup) : Finset (Vertex (αk k)) :=
  Finset.univ.filter fun x =>
    if x.val ≤ k then x.val < t.a
    else if x.val = k + 1 then t.m1 = true
    else if x.val = k + 2 then t.m2 = true
    else if x.val = k + 3 then t.m3 = true
    else if x.val = k + 4 then t.m4 = true
    else x.val - (k + 5) < t.b

private lemma mem_toFinset_le (k : ℕ) (t : Tup) {x : Vertex (αk k)} (hx : x.val ≤ k) :
    x ∈ toFinset k t ↔ x.val < t.a := by
  simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and, hx, ↓reduceIte]

private lemma mem_toFinset_k1 (k : ℕ) (t : Tup) {x : Vertex (αk k)} (hx : x.val = k + 1) :
    x ∈ toFinset k t ↔ t.m1 = true := by
  simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> first | rfl | omega

private lemma mem_toFinset_k2 (k : ℕ) (t : Tup) {x : Vertex (αk k)} (hx : x.val = k + 2) :
    x ∈ toFinset k t ↔ t.m2 = true := by
  simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> first | rfl | omega

private lemma mem_toFinset_k3 (k : ℕ) (t : Tup) {x : Vertex (αk k)} (hx : x.val = k + 3) :
    x ∈ toFinset k t ↔ t.m3 = true := by
  simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> first | rfl | omega

private lemma mem_toFinset_k4 (k : ℕ) (t : Tup) {x : Vertex (αk k)} (hx : x.val = k + 4) :
    x ∈ toFinset k t ↔ t.m4 = true := by
  simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> first | rfl | omega

private lemma mem_toFinset_ge (k : ℕ) (t : Tup) {x : Vertex (αk k)} (hx : k + 5 ≤ x.val) :
    x ∈ toFinset k t ↔ x.val - (k + 5) < t.b := by
  simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> first | rfl | omega

private lemma toFinset_isFenceIdeal (k : ℕ) (t : Tup) (ht : Valid k t) :
    IsFenceIdeal (αk k) (toFinset k t) := by
  rcases ht with ⟨ha, hb, ham1, hm4b, hm2, hm4⟩
  intro j x y
  dsimp only
  intro hx1 hx2 hxy
  rcases j with ⟨j, hj⟩
  have hj7 : j < 7 := hj
  have htake := αk_take_sum k j hj7
  have hget := αk_get k ⟨j, hj⟩
  dsimp only at hx1 hx2 hget ⊢
  rw [htake] at hx1 hx2
  rw [hget] at hx2
  interval_cases j
  · simp only [segStart, segLen, Nat.zero_mod, ↓reduceIte] at hx1 hx2 ⊢
    rw [mem_toFinset_le k t (by omega), mem_toFinset_le k t (by omega)]
    omega
  · simp only [segStart, segLen, Nat.one_mod, one_ne_zero, ↓reduceIte] at hx1 hx2 ⊢
    rw [mem_toFinset_le k t (by omega), mem_toFinset_k1 k t (by omega)]
    intro hx; exact ham1 (by omega)
  · simp only [segStart, segLen, Nat.mod_self, ↓reduceIte] at hx1 hx2 ⊢
    rw [mem_toFinset_k2 k t (by omega), mem_toFinset_k1 k t (by omega)]
    exact fun hy => (hm2 hy).1
  · simp only [segStart, segLen, show ¬ (3 % 2 = 0) by decide, ↓reduceIte] at hx1 hx2 ⊢
    rw [mem_toFinset_k2 k t (by omega), mem_toFinset_k3 k t (by omega)]
    exact fun hx => (hm2 hx).2
  · simp only [segStart, segLen, show (4 % 2 = 0) by decide, ↓reduceIte] at hx1 hx2 ⊢
    rw [mem_toFinset_k4 k t (by omega), mem_toFinset_k3 k t (by omega)]
    exact hm4
  · simp only [segStart, segLen, show ¬ (5 % 2 = 0) by decide, ↓reduceIte] at hx1 hx2 ⊢
    rw [mem_toFinset_k4 k t (by omega), mem_toFinset_ge k t (by omega)]
    intro hx; have := hm4b hx; omega
  · simp only [segStart, segLen, show (6 % 2 = 0) by decide, ↓reduceIte] at hx1 hx2 ⊢
    rw [mem_toFinset_ge k t (by omega), mem_toFinset_ge k t (by omega)]
    omega

private lemma toFinset_mono (k : ℕ) {x y : Tup} (h : Tup.le x y) :
    toFinset k x ⊆ toFinset k y := by
  rcases h with ⟨ha, hb, h1, h2, h3, h4⟩
  intro v hv
  simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  split_ifs at hv ⊢
  · omega
  · exact h1 hv
  · exact h2 hv
  · exact h3 hv
  · exact h4 hv
  · omega

private lemma toFinset_card (k : ℕ) {t : Tup} (ha : t.a ≤ k + 1) (hb : t.b ≤ k + 1) :
    (toFinset k t).card = t.rk := by
  rcases t with ⟨a, b, m1, m2, m3, m4⟩
  dsimp only at ha hb
  let L : Finset (Vertex (αk k)) :=
    (Finset.univ : Finset (Fin a)).image fun i => ⟨i.val, by have := i.isLt; rw [sum_αk]; omega⟩
  let R : Finset (Vertex (αk k)) :=
    (Finset.univ : Finset (Fin b)).image fun i => ⟨k + 5 + i.val, by have := i.isLt; rw [sum_αk]; omega⟩
  let M1 : Finset (Vertex (αk k)) :=
    if m1 = true then insert ⟨k + 1, by rw [sum_αk]; omega⟩ ∅ else ∅
  let M2 : Finset (Vertex (αk k)) :=
    if m2 = true then insert ⟨k + 2, by rw [sum_αk]; omega⟩ ∅ else ∅
  let M3 : Finset (Vertex (αk k)) :=
    if m3 = true then insert ⟨k + 3, by rw [sum_αk]; omega⟩ ∅ else ∅
  let M4 : Finset (Vertex (αk k)) :=
    if m4 = true then insert ⟨k + 4, by rw [sum_αk]; omega⟩ ∅ else ∅
  have hL : ∀ v, v ∈ L ↔ v.val < a := by
    intro v
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact i.isLt
    · intro hv; exact ⟨⟨v.val, hv⟩, rfl⟩
  have hR : ∀ v, v ∈ R ↔ k + 5 ≤ v.val ∧ v.val - (k + 5) < b := by
    intro v
    simp only [R, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; dsimp only; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨v.val - (k + 5), h2⟩, Fin.ext (by dsimp only; omega)⟩
  have hM1 : ∀ v, v ∈ M1 ↔ v.val = k + 1 ∧ m1 = true := by
    intro v; dsimp only [M1]; cases m1
    · simp
    · simp only [↓reduceIte, Finset.mem_insert, Finset.notMem_empty, or_false, Fin.ext_iff, and_true]
  have hM2 : ∀ v, v ∈ M2 ↔ v.val = k + 2 ∧ m2 = true := by
    intro v; dsimp only [M2]; cases m2
    · simp
    · simp only [↓reduceIte, Finset.mem_insert, Finset.notMem_empty, or_false, Fin.ext_iff, and_true]
  have hM3 : ∀ v, v ∈ M3 ↔ v.val = k + 3 ∧ m3 = true := by
    intro v; dsimp only [M3]; cases m3
    · simp
    · simp only [↓reduceIte, Finset.mem_insert, Finset.notMem_empty, or_false, Fin.ext_iff, and_true]
  have hM4 : ∀ v, v ∈ M4 ↔ v.val = k + 4 ∧ m4 = true := by
    intro v; dsimp only [M4]; cases m4
    · simp
    · simp only [↓reduceIte, Finset.mem_insert, Finset.notMem_empty, or_false, Fin.ext_iff, and_true]
  have heq : toFinset k ⟨a, b, m1, m2, m3, m4⟩ = L ∪ (M1 ∪ (M2 ∪ (M3 ∪ (M4 ∪ R)))) := by
    ext v
    simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      hL, hR, hM1, hM2, hM3, hM4]
    split_ifs with h0 h1 h2 h3 h4
    · constructor
      · intro hv; exact Or.inl hv
      · rintro (h | h | h | h | h | h) <;> omega
    · constructor
      · intro hv; exact Or.inr (Or.inl ⟨h1, hv⟩)
      · rintro (h | h | h | h | h | h)
        · omega
        · exact h.2
        · omega
        · omega
        · omega
        · omega
    · constructor
      · intro hv; exact Or.inr (Or.inr (Or.inl ⟨h2, hv⟩))
      · rintro (h | h | h | h | h | h)
        · omega
        · omega
        · exact h.2
        · omega
        · omega
        · omega
    · constructor
      · intro hv; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hv⟩)))
      · rintro (h | h | h | h | h | h)
        · omega
        · omega
        · omega
        · exact h.2
        · omega
        · omega
    · constructor
      · intro hv; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hv⟩))))
      · rintro (h | h | h | h | h | h)
        · omega
        · omega
        · omega
        · omega
        · exact h.2
        · omega
    · constructor
      · intro hv; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hv⟩))))
      · rintro (h | h | h | h | h | h) <;> omega
  have hcL : L.card = a := by
    rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hcR : R.card = b := by
    rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hcM1 : M1.card = m1.toNat := by
    dsimp only [M1]; cases m1
    · simp
    · simp only [↓reduceIte, Finset.card_insert_of_notMem (Finset.notMem_empty _),
        Finset.card_empty, Bool.toNat_true]
  have hcM2 : M2.card = m2.toNat := by
    dsimp only [M2]; cases m2
    · simp
    · simp only [↓reduceIte, Finset.card_insert_of_notMem (Finset.notMem_empty _),
        Finset.card_empty, Bool.toNat_true]
  have hcM3 : M3.card = m3.toNat := by
    dsimp only [M3]; cases m3
    · simp
    · simp only [↓reduceIte, Finset.card_insert_of_notMem (Finset.notMem_empty _),
        Finset.card_empty, Bool.toNat_true]
  have hcM4 : M4.card = m4.toNat := by
    dsimp only [M4]; cases m4
    · simp
    · simp only [↓reduceIte, Finset.card_insert_of_notMem (Finset.notMem_empty _),
        Finset.card_empty, Bool.toNat_true]
  have hd4R : Disjoint M4 R := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rw [hM4] at hv1; rw [hR] at hv2; omega
  have hd3 : Disjoint M3 (M4 ∪ R) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rw [hM3] at hv1; simp only [Finset.mem_union, hM4, hR] at hv2; omega
  have hd2 : Disjoint M2 (M3 ∪ (M4 ∪ R)) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rw [hM2] at hv1; simp only [Finset.mem_union, hM3, hM4, hR] at hv2; omega
  have hd1 : Disjoint M1 (M2 ∪ (M3 ∪ (M4 ∪ R))) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rw [hM1] at hv1; simp only [Finset.mem_union, hM2, hM3, hM4, hR] at hv2; omega
  have hdL : Disjoint L (M1 ∪ (M2 ∪ (M3 ∪ (M4 ∪ R)))) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rw [hL] at hv1; simp only [Finset.mem_union, hM1, hM2, hM3, hM4, hR] at hv2; omega
  rw [heq, Finset.card_union_of_disjoint hdL, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd4R, hcL, hcR, hcM1, hcM2, hcM3, hcM4]
  dsimp only [Tup.rk]
  omega

private lemma downward_closed_mem_iff {m : ℕ} (S : Finset (Fin m))
    (hdown : ∀ x y : Fin m, y.val = x.val + 1 → y ∈ S → x ∈ S) :
    ∀ x : Fin m, x ∈ S ↔ x.val < S.card := by
  have hle : ∀ x y : Fin m, x.val ≤ y.val → y ∈ S → x ∈ S := by
    intro x y hxy hy
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxy
    clear hxy
    induction d generalizing x with
    | zero =>
      have : x = y := Fin.ext (by omega)
      rwa [this]
    | succ d ih =>
      have hx1 : x.val + 1 < m := by omega
      exact hdown x ⟨x.val + 1, hx1⟩ rfl (ih ⟨x.val + 1, hx1⟩ (by dsimp only; omega))
  intro x
  constructor
  · intro hx
    have hsub : Finset.univ.filter (fun z : Fin m => z.val ≤ x.val) ⊆ S := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact hle z x hz hx
    have hcard : (Finset.univ.filter (fun z : Fin m => z.val ≤ x.val)).card = x.val + 1 := by
      have himg : Finset.univ.filter (fun z : Fin m => z.val ≤ x.val) =
          (Finset.univ : Finset (Fin (x.val + 1))).image
            (fun i : Fin (x.val + 1) => (⟨i.val, by omega⟩ : Fin m)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hz; exact ⟨⟨z.val, by omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩; dsimp only; omega
      rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hsub
    omega
  · intro hx
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun z : Fin m => z.val < x.val) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      exact hnot (hle x z (by omega) hz)
    have hcard : (Finset.univ.filter (fun z : Fin m => z.val < x.val)).card = x.val := by
      have himg : Finset.univ.filter (fun z : Fin m => z.val < x.val) =
          (Finset.univ : Finset (Fin x.val)).image
            (fun i : Fin x.val => (⟨i.val, by omega⟩ : Fin m)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hz; exact ⟨⟨z.val, hz⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hsub
    omega

private def leftSet (k : ℕ) (A : Finset (Vertex (αk k))) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i => (⟨i.val, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A

private def rightSet (k : ℕ) (A : Finset (Vertex (αk k))) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i => (⟨k + 5 + i.val, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A

private def ofIdeal (k : ℕ) (A : FenceIdeal (αk k)) : Tup :=
  { a := (leftSet k A.val).card
    b := (rightSet k A.val).card
    m1 := decide ((⟨k + 1, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A.val)
    m2 := decide ((⟨k + 2, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A.val)
    m3 := decide ((⟨k + 3, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A.val)
    m4 := decide ((⟨k + 4, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A.val) }

private lemma leftSet_mem_iff (k : ℕ) (A : FenceIdeal (αk k)) (i : Fin (k + 1)) :
    (⟨i.val, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A.val ↔ i.val < (leftSet k A.val).card := by
  have hdown : ∀ x y : Fin (k + 1), y.val = x.val + 1 → y ∈ leftSet k A.val → x ∈ leftSet k A.val := by
    intro x y hxy hy
    simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have h0 := A.property ⟨0, by simp [αk]⟩ ⟨x.val, by rw [sum_αk]; omega⟩ ⟨y.val, by rw [sum_αk]; omega⟩
      (by simp [αk]) (by simp [αk]; omega) (by dsimp only; omega)
    simp only [Nat.zero_mod, ↓reduceIte] at h0
    exact h0 hy
  simpa only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and] using
    downward_closed_mem_iff (leftSet k A.val) hdown i

private lemma rightSet_mem_iff (k : ℕ) (A : FenceIdeal (αk k)) (i : Fin (k + 1)) :
    (⟨k + 5 + i.val, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A.val ↔
      i.val < (rightSet k A.val).card := by
  have hdown : ∀ x y : Fin (k + 1), y.val = x.val + 1 → y ∈ rightSet k A.val → x ∈ rightSet k A.val := by
    intro x y hxy hy
    simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have h6 := A.property ⟨6, by simp [αk]⟩
      ⟨k + 5 + x.val, by rw [sum_αk]; omega⟩ ⟨k + 5 + y.val, by rw [sum_αk]; omega⟩
      (by simp [αk]) (by simp [αk]; omega) (by dsimp only; omega)
    simp only [show (6 % 2 = 0) by decide, ↓reduceIte] at h6
    exact h6 hy
  simpa only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and] using
    downward_closed_mem_iff (rightSet k A.val) hdown i

private lemma ofIdeal_valid (k : ℕ) (A : FenceIdeal (αk k)) : Valid k (ofIdeal k A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ofIdeal] using (Finset.card_le_univ (leftSet k A.val)).trans_eq (Fintype.card_fin _)
  · simpa [ofIdeal] using (Finset.card_le_univ (rightSet k A.val)).trans_eq (Fintype.card_fin _)
  · intro ha
    have hk : (⟨k, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A.val :=
      (leftSet_mem_iff k A ⟨k, by omega⟩).mpr (by dsimp only [ofIdeal] at ha; omega)
    have h1 := A.property ⟨1, by simp [αk]⟩ ⟨k, by rw [sum_αk]; omega⟩ ⟨k + 1, by rw [sum_αk]; omega⟩
      (by simp [αk]) (by simp [αk]) rfl
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte] at h1
    simp only [ofIdeal, decide_eq_true_eq]
    exact h1 hk
  · intro hm4
    simp only [ofIdeal, decide_eq_true_eq] at hm4
    have h5 := A.property ⟨5, by simp [αk]⟩ ⟨k + 4, by rw [sum_αk]; omega⟩ ⟨k + 5, by rw [sum_αk]; omega⟩
      (by simp [αk]) (by simp [αk]) rfl
    simp only [show ¬ (5 % 2 = 0) by decide, ↓reduceIte] at h5
    have hmem : (⟨k + 5 + 0, by rw [sum_αk]; omega⟩ : Vertex (αk k)) ∈ A.val := by
      have : (⟨k + 5 + 0, by rw [sum_αk]; omega⟩ : Vertex (αk k)) =
          ⟨k + 5, by rw [sum_αk]; omega⟩ := Fin.ext (by simp)
      rw [this]
      exact h5 hm4
    have := (rightSet_mem_iff k A ⟨0, by omega⟩).mp hmem
    dsimp only [ofIdeal]
    omega
  · intro hm2
    simp only [ofIdeal, decide_eq_true_eq] at hm2 ⊢
    have h2 := A.property ⟨2, by simp [αk]⟩ ⟨k + 1, by rw [sum_αk]; omega⟩ ⟨k + 2, by rw [sum_αk]; omega⟩
      (by simp [αk]) (by simp [αk]) rfl
    simp only [Nat.mod_self, ↓reduceIte] at h2
    have h3 := A.property ⟨3, by simp [αk]⟩ ⟨k + 2, by rw [sum_αk]; omega⟩ ⟨k + 3, by rw [sum_αk]; omega⟩
      (by simp [αk]) (by simp [αk]) rfl
    simp only [show ¬ (3 % 2 = 0) by decide, ↓reduceIte] at h3
    exact ⟨h2 hm2, h3 hm2⟩
  · intro hm4
    simp only [ofIdeal, decide_eq_true_eq] at hm4 ⊢
    have h4 := A.property ⟨4, by simp [αk]⟩ ⟨k + 3, by rw [sum_αk]; omega⟩ ⟨k + 4, by rw [sum_αk]; omega⟩
      (by simp [αk]) (by simp [αk]) rfl
    simp only [show (4 % 2 = 0) by decide, ↓reduceIte] at h4
    exact h4 hm4

private lemma toFinset_ofIdeal (k : ℕ) (A : FenceIdeal (αk k)) :
    toFinset k (ofIdeal k A) = A.val := by
  have hsum : (αk k).sum + 1 = 2 * k + 6 := by rw [sum_αk]
  ext v
  have hvlt : v.val < 2 * k + 6 := lt_of_lt_of_eq v.isLt hsum
  simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h0 h1 h2 h3 h4
  · exact (leftSet_mem_iff k A ⟨v.val, by omega⟩).symm
  · have hv : v = ⟨k + 1, lt_of_lt_of_eq (by omega) hsum.symm⟩ := Fin.ext h1
    simp only [ofIdeal, decide_eq_true_eq]
    exact hv ▸ Iff.rfl
  · have hv : v = ⟨k + 2, lt_of_lt_of_eq (by omega) hsum.symm⟩ := Fin.ext h2
    simp only [ofIdeal, decide_eq_true_eq]
    exact hv ▸ Iff.rfl
  · have hv : v = ⟨k + 3, lt_of_lt_of_eq (by omega) hsum.symm⟩ := Fin.ext h3
    simp only [ofIdeal, decide_eq_true_eq]
    exact hv ▸ Iff.rfl
  · have hv : v = ⟨k + 4, lt_of_lt_of_eq (by omega) hsum.symm⟩ := Fin.ext h4
    simp only [ofIdeal, decide_eq_true_eq]
    exact hv ▸ Iff.rfl
  · have hv : v = ⟨k + 5 + (v.val - (k + 5)), lt_of_lt_of_eq (by omega) hsum.symm⟩ :=
      Fin.ext (by dsimp only; omega)
    have hmem : v ∈ A.val ↔
        (⟨k + 5 + (v.val - (k + 5)), lt_of_lt_of_eq (by omega) hsum.symm⟩ : Vertex (αk k)) ∈ A.val :=
      hv ▸ Iff.rfl
    rw [hmem]
    exact (rightSet_mem_iff k A ⟨v.val - (k + 5), by omega⟩).symm

private lemma ofIdeal_toFinset (k : ℕ) (t : Tup) (ht : Valid k t) :
    ofIdeal k ⟨toFinset k t, toFinset_isFenceIdeal k t ht⟩ = t := by
  rcases t with ⟨a, b, m1, m2, m3, m4⟩
  rcases ht with ⟨ha, hb, _, _, _, _⟩
  dsimp only at ha hb
  have hL : leftSet k (toFinset k ⟨a, b, m1, m2, m3, m4⟩) =
      (Finset.univ : Finset (Fin a)).image fun i => ⟨i.val, by have := i.isLt; omega⟩ := by
    ext i
    have hiLt := i.isLt
    simp only [leftSet, toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      show i.val ≤ k by omega, ↓reduceIte, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  have hR : rightSet k (toFinset k ⟨a, b, m1, m2, m3, m4⟩) =
      (Finset.univ : Finset (Fin b)).image fun i => ⟨i.val, by have := i.isLt; omega⟩ := by
    ext i
    have hiLt := i.isLt
    simp only [rightSet, toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      show ¬ (k + 5 + i.val ≤ k) by omega, show ¬ (k + 5 + i.val = k + 1) by omega,
      show ¬ (k + 5 + i.val = k + 2) by omega, show ¬ (k + 5 + i.val = k + 3) by omega,
      show ¬ (k + 5 + i.val = k + 4) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  have hcL : (leftSet k (toFinset k ⟨a, b, m1, m2, m3, m4⟩)).card = a := by
    rw [hL, Finset.card_image_of_injective _ (fun i j h => Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hcR : (rightSet k (toFinset k ⟨a, b, m1, m2, m3, m4⟩)).card = b := by
    rw [hR, Finset.card_image_of_injective _ (fun i j h => Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  apply Tup.mk_eq
  · exact hcL
  · exact hcR
  · simp only [ofIdeal, toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> first | omega | simp
  · simp only [ofIdeal, toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> first | omega | simp
  · simp only [ofIdeal, toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> first | omega | simp
  · simp only [ofIdeal, toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> first | omega | simp

/-! ### Part 3: Symmetric Chain Decomposition on `Valid k` -/

private def HasCoordSCD (k : ℕ) : Prop :=
  ∃ (c : ℕ) (label : Tup → Fin c) (lo hi : Fin c → ℕ),
    (∀ x y : Tup, Valid k x → Valid k y → label x = label y → x.rk ≤ y.rk → Tup.le x y) ∧
    (∀ i : Fin c, lo i ≤ hi i ∧ lo i + hi i = 2 * k + 6 ∧
      ∀ r : ℕ, (lo i ≤ r ∧ r ≤ hi i) ↔ ∃ x : Tup, Valid k x ∧ label x = i ∧ x.rk = r)

private lemma chain_mono {f : ℕ → Tup} {lo hi : ℕ}
    (hstep : ∀ r, lo ≤ r → r + 1 ≤ hi → Tup.le (f r) (f (r + 1))) :
    ∀ {r1 r2}, lo ≤ r1 → r1 ≤ r2 → r2 ≤ hi → Tup.le (f r1) (f r2) := by
  intro r1 r2 hlo hle hhi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using Tup.le_refl (f r1)
  | succ d ih =>
    exact Tup.le_trans (ih (by omega) (by omega)) (hstep (r1 + d) (by omega) (by omega))

/-! #### Base case `k = 1` (11 explicit symmetric chains, 55 ideals) -/

private def baseLo (i : Fin 11) : ℕ :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2
  | 7 => 3 | 8 => 3 | 9 => 3 | _ => 4

private def baseHi (i : Fin 11) : ℕ := 8 - baseLo i

private def baseChainPt (i : Fin 11) (r : ℕ) : Tup :=
  match i.val, r with
  | 0, 0 => ⟨0, 0, false, false, false, false⟩
  | 0, 1 => ⟨0, 0, false, false, true, false⟩
  | 0, 2 => ⟨0, 0, true, false, true, false⟩
  | 0, 3 => ⟨0, 0, true, true, true, false⟩
  | 0, 4 => ⟨0, 1, true, true, true, false⟩
  | 0, 5 => ⟨0, 1, true, true, true, true⟩
  | 0, 6 => ⟨1, 1, true, true, true, true⟩
  | 0, 7 => ⟨2, 1, true, true, true, true⟩
  | 0, 8 => ⟨2, 2, true, true, true, true⟩
  | 1, 1 => ⟨0, 0, true, false, false, false⟩
  | 1, 2 => ⟨0, 1, true, false, false, false⟩
  | 1, 3 => ⟨0, 1, true, false, true, false⟩
  | 1, 4 => ⟨0, 1, true, false, true, true⟩
  | 1, 5 => ⟨0, 2, true, false, true, true⟩
  | 1, 6 => ⟨0, 2, true, true, true, true⟩
  | 1, 7 => ⟨1, 2, true, true, true, true⟩
  | 2, 1 => ⟨0, 1, false, false, false, false⟩
  | 2, 2 => ⟨0, 1, false, false, true, false⟩
  | 2, 3 => ⟨0, 1, false, false, true, true⟩
  | 2, 4 => ⟨0, 2, false, false, true, true⟩
  | 2, 5 => ⟨1, 2, false, false, true, true⟩
  | 2, 6 => ⟨1, 2, true, false, true, true⟩
  | 2, 7 => ⟨2, 2, true, false, true, true⟩
  | 3, 1 => ⟨1, 0, false, false, false, false⟩
  | 3, 2 => ⟨1, 0, false, false, true, false⟩
  | 3, 3 => ⟨1, 0, true, false, true, false⟩
  | 3, 4 => ⟨1, 0, true, true, true, false⟩
  | 3, 5 => ⟨1, 1, true, true, true, false⟩
  | 3, 6 => ⟨2, 1, true, true, true, false⟩
  | 3, 7 => ⟨2, 2, true, true, true, false⟩
  | 4, 2 => ⟨0, 2, false, false, false, false⟩
  | 4, 3 => ⟨0, 2, false, false, true, false⟩
  | 4, 4 => ⟨0, 2, true, false, true, false⟩
  | 4, 5 => ⟨0, 2, true, true, true, false⟩
  | 4, 6 => ⟨1, 2, true, true, true, false⟩
  | 5, 2 => ⟨1, 0, true, false, false, false⟩
  | 5, 3 => ⟨1, 1, true, false, false, false⟩
  | 5, 4 => ⟨1, 1, true, false, true, false⟩
  | 5, 5 => ⟨2, 1, true, false, true, false⟩
  | 5, 6 => ⟨2, 2, true, false, true, false⟩
  | 6, 2 => ⟨1, 1, false, false, false, false⟩
  | 6, 3 => ⟨1, 1, false, false, true, false⟩
  | 6, 4 => ⟨1, 1, false, false, true, true⟩
  | 6, 5 => ⟨1, 1, true, false, true, true⟩
  | 6, 6 => ⟨2, 1, true, false, true, true⟩
  | 7, 3 => ⟨0, 2, true, false, false, false⟩
  | 7, 4 => ⟨1, 2, true, false, false, false⟩
  | 7, 5 => ⟨2, 2, true, false, false, false⟩
  | 8, 3 => ⟨1, 2, false, false, false, false⟩
  | 8, 4 => ⟨1, 2, false, false, true, false⟩
  | 8, 5 => ⟨1, 2, true, false, true, false⟩
  | 9, 3 => ⟨2, 0, true, false, false, false⟩
  | 9, 4 => ⟨2, 0, true, false, true, false⟩
  | 9, 5 => ⟨2, 0, true, true, true, false⟩
  | 10, 4 => ⟨2, 1, true, false, false, false⟩
  | _, _ => ⟨0, 0, false, false, false, false⟩

private def baseLabel (t : Tup) : Fin 11 :=
  match t with
  | ⟨0, 0, false, false, false, false⟩ => 0
  | ⟨0, 0, false, false, true, false⟩ => 0
  | ⟨0, 0, true, false, true, false⟩ => 0
  | ⟨0, 0, true, true, true, false⟩ => 0
  | ⟨0, 1, true, true, true, false⟩ => 0
  | ⟨0, 1, true, true, true, true⟩ => 0
  | ⟨1, 1, true, true, true, true⟩ => 0
  | ⟨2, 1, true, true, true, true⟩ => 0
  | ⟨2, 2, true, true, true, true⟩ => 0
  | ⟨0, 0, true, false, false, false⟩ => 1
  | ⟨0, 1, true, false, false, false⟩ => 1
  | ⟨0, 1, true, false, true, false⟩ => 1
  | ⟨0, 1, true, false, true, true⟩ => 1
  | ⟨0, 2, true, false, true, true⟩ => 1
  | ⟨0, 2, true, true, true, true⟩ => 1
  | ⟨1, 2, true, true, true, true⟩ => 1
  | ⟨0, 1, false, false, false, false⟩ => 2
  | ⟨0, 1, false, false, true, false⟩ => 2
  | ⟨0, 1, false, false, true, true⟩ => 2
  | ⟨0, 2, false, false, true, true⟩ => 2
  | ⟨1, 2, false, false, true, true⟩ => 2
  | ⟨1, 2, true, false, true, true⟩ => 2
  | ⟨2, 2, true, false, true, true⟩ => 2
  | ⟨1, 0, false, false, false, false⟩ => 3
  | ⟨1, 0, false, false, true, false⟩ => 3
  | ⟨1, 0, true, false, true, false⟩ => 3
  | ⟨1, 0, true, true, true, false⟩ => 3
  | ⟨1, 1, true, true, true, false⟩ => 3
  | ⟨2, 1, true, true, true, false⟩ => 3
  | ⟨2, 2, true, true, true, false⟩ => 3
  | ⟨0, 2, false, false, false, false⟩ => 4
  | ⟨0, 2, false, false, true, false⟩ => 4
  | ⟨0, 2, true, false, true, false⟩ => 4
  | ⟨0, 2, true, true, true, false⟩ => 4
  | ⟨1, 2, true, true, true, false⟩ => 4
  | ⟨1, 0, true, false, false, false⟩ => 5
  | ⟨1, 1, true, false, false, false⟩ => 5
  | ⟨1, 1, true, false, true, false⟩ => 5
  | ⟨2, 1, true, false, true, false⟩ => 5
  | ⟨2, 2, true, false, true, false⟩ => 5
  | ⟨1, 1, false, false, false, false⟩ => 6
  | ⟨1, 1, false, false, true, false⟩ => 6
  | ⟨1, 1, false, false, true, true⟩ => 6
  | ⟨1, 1, true, false, true, true⟩ => 6
  | ⟨2, 1, true, false, true, true⟩ => 6
  | ⟨0, 2, true, false, false, false⟩ => 7
  | ⟨1, 2, true, false, false, false⟩ => 7
  | ⟨2, 2, true, false, false, false⟩ => 7
  | ⟨1, 2, false, false, false, false⟩ => 8
  | ⟨1, 2, false, false, true, false⟩ => 8
  | ⟨1, 2, true, false, true, false⟩ => 8
  | ⟨2, 0, true, false, false, false⟩ => 9
  | ⟨2, 0, true, false, true, false⟩ => 9
  | ⟨2, 0, true, true, true, false⟩ => 9
  | ⟨2, 1, true, false, false, false⟩ => 10
  | _ => 0

private lemma base_lo_hi : ∀ i : Fin 11, baseLo i ≤ baseHi i ∧ baseLo i + baseHi i = 8 := by
  decide

private lemma base_valid_inv :
    ∀ (a b : Fin 3) (m1 m2 m3 m4 : Bool),
      let t : Tup := ⟨a.val, b.val, m1, m2, m3, m4⟩
      Valid 1 t →
        baseLo (baseLabel t) ≤ t.rk ∧ t.rk ≤ baseHi (baseLabel t) ∧
        baseChainPt (baseLabel t) t.rk = t := by
  decide

private lemma base_chain_props :
    ∀ (i : Fin 11) (r : Fin 9),
      baseLo i ≤ r.val → r.val ≤ baseHi i →
        Valid 1 (baseChainPt i r.val) ∧
        baseLabel (baseChainPt i r.val) = i ∧
        (baseChainPt i r.val).rk = r.val := by
  decide

private lemma base_chain_step :
    ∀ (i : Fin 11) (r : Fin 8),
      baseLo i ≤ r.val → r.val + 1 ≤ baseHi i →
        Tup.le (baseChainPt i r.val) (baseChainPt i (r.val + 1)) := by
  decide

private lemma base_scd : HasCoordSCD 1 := by
  refine ⟨11, baseLabel, baseLo, baseHi, ?_, ?_⟩
  · intro x y hx hy hlab hrk
    have hx' := base_valid_inv ⟨x.a, by have := hx.1; omega⟩ ⟨x.b, by have := hx.2.1; omega⟩
      x.m1 x.m2 x.m3 x.m4 hx
    have hy' := base_valid_inv ⟨y.a, by have := hy.1; omega⟩ ⟨y.b, by have := hy.2.1; omega⟩
      y.m1 y.m2 y.m3 y.m4 hy
    have hstep : ∀ r, baseLo (baseLabel x) ≤ r → r + 1 ≤ baseHi (baseLabel x) →
        Tup.le (baseChainPt (baseLabel x) r) (baseChainPt (baseLabel x) (r + 1)) := by
      intro r h1 h2
      have hhi : baseHi (baseLabel x) ≤ 8 := Nat.sub_le _ _
      exact base_chain_step (baseLabel x) ⟨r, by omega⟩ h1 h2
    have hmono := chain_mono hstep hx'.1 hrk (by rw [hlab]; exact hy'.2.1)
    rw [hx'.2.2, hlab, hy'.2.2] at hmono
    exact hmono
  · intro i
    refine ⟨(base_lo_hi i).1, (base_lo_hi i).2, ?_⟩
    intro r
    constructor
    · rintro ⟨h1, h2⟩
      have hhi : baseHi i ≤ 8 := Nat.sub_le _ _
      have hp := base_chain_props i ⟨r, by omega⟩ h1 h2
      exact ⟨baseChainPt i r, hp.1, hp.2.1, hp.2.2⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      have hx' := base_valid_inv ⟨x.a, by have := hx.1; omega⟩ ⟨x.b, by have := hx.2.1; omega⟩
        x.m1 x.m2 x.m3 x.m4 hx
      exact ⟨hx'.1, hx'.2.1⟩

/-! #### Inductive Step `k → n = k + 1` (8 boundary chains on `a = 0 ∨ b = n + 1`) -/

private def pt (m1 m2 m3 m4 : Bool) (r n : ℕ) : Tup :=
  if r - (m1.toNat + m2.toNat + m3.toNat + m4.toNat) ≤ n + 1 then
    ⟨0, r - (m1.toNat + m2.toNat + m3.toNat + m4.toNat), m1, m2, m3, m4⟩
  else
    ⟨r - (m1.toNat + m2.toNat + m3.toNat + m4.toNat) - (n + 1), n + 1, m1, m2, m3, m4⟩

private lemma pt_of_diff (n : ℕ) (t : Tup) (hb : t.b ≤ n + 1) (hd : t.a = 0 ∨ t.b = n + 1) :
    pt t.m1 t.m2 t.m3 t.m4 t.rk n = t := by
  rcases t with ⟨a, b, m1, m2, m3, m4⟩
  dsimp only [pt, Tup.rk] at *
  rcases hd with rfl | rfl <;> split_ifs <;> (apply Tup.mk_eq <;> dsimp only <;> first | rfl | omega)

private lemma pt_le_pt {m1 m2 m3 m4 m1' m2' m3' m4' : Bool} {r1 r2 n : ℕ}
    (h1 : m1 = true → m1' = true) (h2 : m2 = true → m2' = true)
    (h3 : m3 = true → m3' = true) (h4 : m4 = true → m4' = true)
    (hrem : r1 - (m1.toNat + m2.toNat + m3.toNat + m4.toNat) ≤
            r2 - (m1'.toNat + m2'.toNat + m3'.toNat + m4'.toNat)) :
    Tup.le (pt m1 m2 m3 m4 r1 n) (pt m1' m2' m3' m4' r2 n) := by
  dsimp only [pt, Tup.le]
  generalize m1.toNat + m2.toNat + m3.toNat + m4.toNat = s1 at hrem ⊢
  generalize m1'.toNat + m2'.toNat + m3'.toNat + m4'.toNat = s2 at hrem ⊢
  split_ifs <;> (dsimp only; refine ⟨by omega, by omega, h1, h2, h3, h4⟩)

private lemma pt_rk (m1 m2 m3 m4 : Bool) (r n : ℕ)
    (hr : m1.toNat + m2.toNat + m3.toNat + m4.toNat ≤ r) :
    (pt m1 m2 m3 m4 r n).rk = r := by
  dsimp only [pt, Tup.rk]
  split_ifs <;> dsimp only <;> omega

private lemma pt_diff (m1 m2 m3 m4 : Bool) (r n : ℕ) :
    (pt m1 m2 m3 m4 r n).a = 0 ∨ (pt m1 m2 m3 m4 r n).b = n + 1 := by
  dsimp only [pt]
  split_ifs <;> simp

private lemma pt_valid (m1 m2 m3 m4 : Bool) (r n : ℕ)
    (hr_hi : r - (m1.toNat + m2.toNat + m3.toNat + m4.toNat) ≤ 2 * n + 2)
    (hm1 : r - (m1.toNat + m2.toNat + m3.toNat + m4.toNat) = 2 * n + 2 → m1 = true)
    (hm4b : m4 = true → 1 ≤ r - (m1.toNat + m2.toNat + m3.toNat + m4.toNat))
    (hm2 : m2 = true → m1 = true ∧ m3 = true)
    (hm4 : m4 = true → m3 = true) :
    Valid n (pt m1 m2 m3 m4 r n) := by
  dsimp only [pt, Valid]
  split_ifs with hle
  · refine ⟨by dsimp only; omega, by dsimp only; omega,
      False.elim,
      fun h => by dsimp only; exact hm4b h, hm2, hm4⟩
  · refine ⟨by dsimp only; omega, by dsimp only; omega, fun h => hm1 (by dsimp only at h; omega),
      fun _ => by dsimp only; omega, hm2, hm4⟩

private def diffLo : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | _ => 5

private def labelDiff (n : ℕ) (t : Tup) : ℕ :=
  let r := t.rk
  match t.m1, t.m2, t.m3, t.m4 with
  | false, false, false, false => 0
  | false, false, true,  false => if r = 2 * n + 2 then 0 else 1
  | true,  false, false, false => 2
  | true,  false, true,  false =>
      if r = 2 * n + 3 then 0 else if r = 2 * n + 2 then 1
      else if r = 2 * n + 4 then 2 else 3
  | true,  true,  true,  false =>
      if 2 * n + 4 ≤ r then 0 else if 2 * n + 2 ≤ r then 3 else 4
  | false, false, true,  true  => 5
  | true,  false, true,  true  =>
      if r = 2 * n + 5 then 2 else if 2 * n + 3 ≤ r then 1 else 6
  | true,  true,  true,  true  =>
      if r = 2 * n + 6 then 0 else if r = 2 * n + 5 then 1
      else if r = 2 * n + 4 then 3 else if 2 * n + 2 ≤ r then 4 else 7
  | _, _, _, _ => 0

private lemma labelDiff_lt (n : ℕ) (t : Tup) : labelDiff n t < 8 := by
  rcases t with ⟨a, b, m1, m2, m3, m4⟩
  cases m1 <;> cases m2 <;> cases m3 <;> cases m4
  all_goals
    simp only [labelDiff]
    try split_ifs
    all_goals omega

private lemma labelDiff_pt (m1 m2 m3 m4 : Bool) (r n : ℕ)
    (hr : m1.toNat + m2.toNat + m3.toNat + m4.toNat ≤ r) :
    labelDiff n (pt m1 m2 m3 m4 r n) =
      match m1, m2, m3, m4 with
      | false, false, false, false => 0
      | false, false, true,  false => if r = 2 * n + 2 then 0 else 1
      | true,  false, false, false => 2
      | true,  false, true,  false =>
          if r = 2 * n + 3 then 0 else if r = 2 * n + 2 then 1
          else if r = 2 * n + 4 then 2 else 3
      | true,  true,  true,  false =>
          if 2 * n + 4 ≤ r then 0 else if 2 * n + 2 ≤ r then 3 else 4
      | false, false, true,  true  => 5
      | true,  false, true,  true  =>
          if r = 2 * n + 5 then 2 else if 2 * n + 3 ≤ r then 1 else 6
      | true,  true,  true,  true  =>
          if r = 2 * n + 6 then 0 else if r = 2 * n + 5 then 1
          else if r = 2 * n + 4 then 3 else if 2 * n + 2 ≤ r then 4 else 7
      | _, _, _, _ => 0 := by
  have h1 : (pt m1 m2 m3 m4 r n).m1 = m1 := by dsimp only [pt]; split_ifs <;> rfl
  have h2 : (pt m1 m2 m3 m4 r n).m2 = m2 := by dsimp only [pt]; split_ifs <;> rfl
  have h3 : (pt m1 m2 m3 m4 r n).m3 = m3 := by dsimp only [pt]; split_ifs <;> rfl
  have h4 : (pt m1 m2 m3 m4 r n).m4 = m4 := by dsimp only [pt]; split_ifs <;> rfl
  unfold labelDiff
  rw [pt_rk m1 m2 m3 m4 r n hr, h1, h2, h3, h4]
  cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;> rfl

private def chainPt (n j r : ℕ) : Tup :=
  match j with
  | 0 =>
      if r ≤ 2 * n + 1 then pt false false false false r n
      else if r = 2 * n + 2 then pt false false true false r n
      else if r = 2 * n + 3 then pt true false true false r n
      else if r ≤ 2 * n + 5 then pt true true true false r n
      else pt true true true true r n
  | 1 =>
      if r ≤ 2 * n + 1 then pt false false true false r n
      else if r = 2 * n + 2 then pt true false true false r n
      else if r ≤ 2 * n + 4 then pt true false true true r n
      else pt true true true true r n
  | 2 =>
      if r ≤ 2 * n + 3 then pt true false false false r n
      else if r = 2 * n + 4 then pt true false true false r n
      else pt true false true true r n
  | 3 =>
      if r ≤ 2 * n + 1 then pt true false true false r n
      else if r ≤ 2 * n + 3 then pt true true true false r n
      else pt true true true true r n
  | 4 =>
      if r ≤ 2 * n + 1 then pt true true true false r n
      else pt true true true true r n
  | 5 => pt false false true true r n
  | 6 => pt true false true true r n
  | _ => pt true true true true r n

private lemma diff_lo_hi (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (hj : j < 8) :
    diffLo j ≤ 2 * n + 6 - diffLo j ∧ diffLo j + (2 * n + 6 - diffLo j) = 2 * n + 6 := by
  interval_cases j <;> simp only [diffLo] <;> omega

private lemma chainPt_props (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (hj : j < 8) (r : ℕ)
    (hlo : diffLo j ≤ r) (hhi : r ≤ 2 * n + 6 - diffLo j) :
    Valid n (chainPt n j r) ∧
    ((chainPt n j r).a = 0 ∨ (chainPt n j r).b = n + 1) ∧
    (chainPt n j r).rk = r ∧
    labelDiff n (chainPt n j r) = j := by
  interval_cases j <;> simp only [chainPt, diffLo] at hlo hhi ⊢
  all_goals
    try split_ifs
  all_goals
    refine ⟨pt_valid _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_, pt_diff _ _ _ _ _ _, pt_rk _ _ _ _ _ _ ?_, ?_⟩
    · dsimp only [Bool.toNat_false, Bool.toNat_true]; omega
    · intro h; dsimp only [Bool.toNat_false, Bool.toNat_true] at h; first | rfl | omega
    · intro h; cases h <;> (dsimp only [Bool.toNat_false, Bool.toNat_true]; omega)
    · intro h; cases h <;> exact ⟨rfl, rfl⟩
    · intro h; cases h <;> rfl
    · dsimp only [Bool.toNat_false, Bool.toNat_true]; omega
    · rw [labelDiff_pt _ _ _ _ _ _ (by dsimp only [Bool.toNat_false, Bool.toNat_true]; omega)]
      try (dsimp only; try split_ifs; all_goals first | rfl | omega)

private lemma diff_inv (n : ℕ) (hn : 2 ≤ n) (t : Tup) (ht : Valid n t)
    (hd : t.a = 0 ∨ t.b = n + 1) :
    diffLo (labelDiff n t) ≤ t.rk ∧
    t.rk ≤ 2 * n + 6 - diffLo (labelDiff n t) ∧
    chainPt n (labelDiff n t) t.rk = t := by
  have hpt := pt_of_diff n t ht.2.1 hd
  have ha_m1 : t.m1 = false → t.a ≤ n := fun hm => by
    by_contra h
    have := ht.2.2.1 (by have := ht.1; omega)
    rw [hm] at this
    exact Bool.noConfusion this
  rcases t with ⟨a, b, m1, m2, m3, m4⟩
  rcases ht with ⟨ha, hb, _, hm4b, hm2, hm4⟩
  dsimp only at ha hb hm4b hm2 hm4 ha_m1
  set r := ({ a, b, m1, m2, m3, m4 } : Tup).rk with hr_def
  have hr_eq : r = a + b + m1.toNat + m2.toNat + m3.toNat + m4.toNat := hr_def
  cases m1 <;> cases m2 <;> cases m3 <;> cases m4
  all_goals
    try (exfalso; first | exact Bool.noConfusion (hm2 rfl).1 | exact Bool.noConfusion (hm2 rfl).2 | exact Bool.noConfusion (hm4 rfl))
  all_goals
    try (have : a ≤ n := ha_m1 rfl)
    try (have : 1 ≤ b := hm4b rfl)
    simp only [Bool.toNat_false, Bool.toNat_true] at hr_eq
    unfold labelDiff
    rw [← hr_def]
    dsimp only
    try split_ifs
  all_goals
    simp only [diffLo, chainPt]
    refine ⟨by omega, by omega, ?_⟩
    try split_ifs
    all_goals first | exact hpt | omega

private lemma chainPt_step_le (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (hj : j < 8) (r : ℕ)
    (hlo : diffLo j ≤ r) (hhi : r + 1 ≤ 2 * n + 6 - diffLo j) :
    Tup.le (chainPt n j r) (chainPt n j (r + 1)) := by
  interval_cases j <;> simp only [chainPt, diffLo] at hlo hhi ⊢
  all_goals
    try split_ifs
  all_goals
    first
    | omega
    | (apply pt_le_pt <;> first | exact id | (intro h; cases h) | (simp only [Bool.toNat_false, Bool.toNat_true]; omega))

private lemma step_scd (k : ℕ) (hk : 1 ≤ k) (ih : HasCoordSCD k) : HasCoordSCD (k + 1) := by
  rcases ih with ⟨c, labelK, loK, hiK, hmonoK, hrangeK⟩
  let n := k + 1
  have hn : 2 ≤ n := by omega
  let shrink : Tup → Tup := fun t => { t with a := t.a - 1 }
  let grow : Tup → Tup := fun t => { t with a := t.a + 1 }
  let labelN : Tup → Fin (c + 8) := fun t =>
    if t.a = 0 ∨ t.b = n + 1 then ⟨c + labelDiff n t, by have := labelDiff_lt n t; omega⟩
    else ⟨(labelK (shrink t)).val, by have := (labelK (shrink t)).isLt; omega⟩
  let loN : Fin (c + 8) → ℕ := fun i =>
    if h : i.val < c then loK ⟨i.val, h⟩ + 1 else diffLo (i.val - c)
  let hiN : Fin (c + 8) → ℕ := fun i =>
    if h : i.val < c then hiK ⟨i.val, h⟩ + 1 else 2 * n + 6 - diffLo (i.val - c)
  have hshrink_valid : ∀ t, Valid n t → ¬ (t.a = 0 ∨ t.b = n + 1) → Valid k (shrink t) := by
    intro t ht hnd
    rcases ht with ⟨ha, hb, ham1, hm4b, hm2, hm4⟩
    refine ⟨by dsimp [shrink]; omega, by dsimp [shrink]; omega,
      fun h => ham1 (by dsimp [shrink] at h; omega), hm4b, hm2, hm4⟩
  have hgrow_valid : ∀ u, Valid k u → Valid n (grow u) ∧ ¬ ((grow u).a = 0 ∨ (grow u).b = n + 1) := by
    intro u hu
    rcases hu with ⟨ha, hb, ham1, hm4b, hm2, hm4⟩
    refine ⟨⟨by dsimp [grow]; omega, by dsimp [grow]; omega,
      fun h => ham1 (by dsimp [grow] at h; omega), hm4b, hm2, hm4⟩, by dsimp [grow]; omega⟩
  refine ⟨c + 8, labelN, loN, hiN, ?_, ?_⟩
  · intro x y hx hy hlab hrk
    by_cases hxd : x.a = 0 ∨ x.b = n + 1
    · by_cases hyd : y.a = 0 ∨ y.b = n + 1
      · have hjl : labelDiff n x = labelDiff n y := by
          have hv := congrArg Fin.val hlab
          simp only [labelN, hxd, hyd, ↓reduceIte] at hv
          omega
        have hxi := diff_inv n hn x hx hxd
        have hyi := diff_inv n hn y hy hyd
        have hmono := chain_mono (chainPt_step_le n hn (labelDiff n x) (labelDiff_lt n x))
          hxi.1 hrk (by rw [hjl]; exact hyi.2.1)
        rw [hxi.2.2, hjl, hyi.2.2] at hmono
        exact hmono
      · exfalso
        have hv := congrArg Fin.val hlab
        simp only [labelN, hxd, hyd, ↓reduceIte] at hv
        have := (labelK (shrink y)).isLt
        omega
    · by_cases hyd : y.a = 0 ∨ y.b = n + 1
      · exfalso
        have hv := congrArg Fin.val hlab
        simp only [labelN, hxd, hyd, ↓reduceIte] at hv
        have := (labelK (shrink x)).isLt
        omega
      · have hlk : labelK (shrink x) = labelK (shrink y) := by
          have hv := congrArg Fin.val hlab
          simp only [labelN, hxd, hyd, ↓reduceIte] at hv
          exact Fin.ext hv
        have hrk' : (shrink x).rk ≤ (shrink y).rk := by
          dsimp only [shrink, Tup.rk] at hrk ⊢; omega
        have hle := hmonoK (shrink x) (shrink y) (hshrink_valid x hx hxd)
          (hshrink_valid y hy hyd) hlk hrk'
        rcases hle with ⟨ha, hb, h1, h2, h3, h4⟩
        exact ⟨by dsimp [shrink] at ha; omega, hb, h1, h2, h3, h4⟩
  · intro i
    by_cases hi : i.val < c
    · have hj := hrangeK ⟨i.val, hi⟩
      refine ⟨by simp only [loN, hiN, hi, ↓reduceDIte]; exact Nat.add_le_add_right hj.1 1,
        by simp only [loN, hiN, hi, ↓reduceDIte]; have := hj.2.1; omega, ?_⟩
      intro r
      simp only [loN, hiN, hi, ↓reduceDIte]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : loK ⟨i.val, hi⟩ ≤ r - 1 := by omega
        have h2' : r - 1 ≤ hiK ⟨i.val, hi⟩ := by omega
        obtain ⟨u, hu, hlu, hru⟩ := (hj.2.2 (r - 1)).mp ⟨h1', h2'⟩
        have hgv := hgrow_valid u hu
        refine ⟨grow u, hgv.1, ?_, ?_⟩
        · apply Fin.ext
          simp only [labelN, hgv.2, ↓reduceIte]
          have hs : shrink (grow u) = u := by rcases u with ⟨a, b, m1, m2, m3, m4⟩; simp [shrink, grow]
          rw [hs, hlu]
        · dsimp only [grow, Tup.rk] at hru ⊢; omega
      · rintro ⟨x, hx, hlab, rfl⟩
        have hnd : ¬ (x.a = 0 ∨ x.b = n + 1) := by
          intro hxd
          have hv := congrArg Fin.val hlab
          simp only [labelN, hxd, ↓reduceIte] at hv
          omega
        have hlk : labelK (shrink x) = ⟨i.val, hi⟩ := by
          have hv := congrArg Fin.val hlab
          simp only [labelN, hnd, ↓reduceIte] at hv
          exact Fin.ext hv
        have hr := (hj.2.2 (shrink x).rk).mpr ⟨shrink x, hshrink_valid x hx hnd, hlk, rfl⟩
        dsimp only [shrink, Tup.rk] at hr ⊢
        omega
    · have hjlt : i.val - c < 8 := by have := i.isLt; omega
      have hdh := diff_lo_hi n hn (i.val - c) hjlt
      refine ⟨by simp only [loN, hiN, hi, ↓reduceDIte]; exact hdh.1,
        by simp only [loN, hiN, hi, ↓reduceDIte]; exact hdh.2, ?_⟩
      intro r
      simp only [loN, hiN, hi, ↓reduceDIte]
      constructor
      · rintro ⟨h1, h2⟩
        have hp := chainPt_props n hn (i.val - c) hjlt r h1 h2
        refine ⟨chainPt n (i.val - c) r, hp.1, ?_, hp.2.2.1⟩
        apply Fin.ext
        simp only [labelN, hp.2.1, ↓reduceIte, hp.2.2.2]
        omega
      · rintro ⟨x, hx, hlab, rfl⟩
        have hxd : x.a = 0 ∨ x.b = n + 1 := by
          by_contra hnd
          have hv := congrArg Fin.val hlab
          simp only [labelN, hnd, ↓reduceIte] at hv
          have := (labelK (shrink x)).isLt
          omega
        have hlj : labelDiff n x = i.val - c := by
          have hv := congrArg Fin.val hlab
          simp only [labelN, hxd, ↓reduceIte] at hv
          omega
        have hxi := diff_inv n hn x hx hxd
        rw [hlj] at hxi
        exact ⟨hxi.1, hxi.2.1⟩

private lemma coord_scd (k : ℕ) (hk : 1 ≤ k) : HasCoordSCD k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simpa using base_scd
  | succ m ih =>
    simpa [Nat.add_assoc] using step_scd (1 + m) (by omega) ih

theorem OMA.solution : OMA.R_arxiv_2008_13232_R1.H1 := by
  intro k hk
  obtain ⟨c, label, lo, hi, hmono, hrange⟩ := coord_scd k hk
  refine ⟨0, c, fun A => label (ofIdeal k A), lo, hi, prescribedShift_family k, ?_, ?_⟩
  · intro A B hlab hcard
    have hA := ofIdeal_valid k A
    have hB := ofIdeal_valid k B
    have hcA : A.val.card = (ofIdeal k A).rk := by
      rw [← toFinset_ofIdeal k A, toFinset_card k hA.1 hA.2.1]
    have hcB : B.val.card = (ofIdeal k B).rk := by
      rw [← toFinset_ofIdeal k B, toFinset_card k hB.1 hB.2.1]
    rw [← toFinset_ofIdeal k A, ← toFinset_ofIdeal k B]
    exact toFinset_mono k (hmono _ _ hA hB hlab (by omega))
  · intro i
    obtain ⟨h1, h2, h3⟩ := hrange i
    refine ⟨h1, Or.inl (by rw [sum_αk]; omega), ?_⟩
    intro r
    rw [h3 r]
    constructor
    · rintro ⟨x, hx, hlab, hrk⟩
      refine ⟨⟨toFinset k x, toFinset_isFenceIdeal k x hx⟩, ?_, ?_⟩
      · dsimp only; rw [ofIdeal_toFinset k x hx]; exact hlab
      · rw [toFinset_card k hx.1 hx.2.1]; exact hrk
    · rintro ⟨A, hlab, hcard⟩
      have hA := ofIdeal_valid k A
      refine ⟨ofIdeal k A, hA, hlab, ?_⟩
      rw [← toFinset_card k hA.1 hA.2.1, toFinset_ofIdeal k A]
      exact hcard
