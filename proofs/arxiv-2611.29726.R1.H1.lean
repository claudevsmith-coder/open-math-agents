import OMAReductions.R_arxiv_2611_29726_R1

namespace Arxiv261129726H1

open OMA.S_arxiv_2611_29726

/-! ### Section 1: Computable `balCount` and Pseudograph Primitives -/

private def updBal (a b : ℕ) (bal : ℕ → ℤ) : ℕ → ℤ :=
  fun v => bal v + (if v = a then 1 else 0) - (if v = b then 1 else 0)

private def balCount (V : Finset ℕ) : List (ℕ × ℕ) → (ℕ → ℤ) → ℕ
  | [], bal => if ∀ v ∈ V, bal v = 0 then 1 else 0
  | (a, b) :: es, bal =>
      balCount V es (updBal a b bal) + balCount V es (updBal b a bal)

private lemma updBal_self (a : ℕ) (bal : ℕ → ℤ) : updBal a a bal = bal := by
  funext v; unfold updBal; split_ifs <;> omega

private lemma updBal_comm (a b c d : ℕ) (bal : ℕ → ℤ) :
    updBal a b (updBal c d bal) = updBal c d (updBal a b bal) := by
  funext v; unfold updBal; split_ifs <;> omega

private lemma balCount_congr_bal {V : Finset ℕ} :
    ∀ (E : List (ℕ × ℕ)) {b₁ b₂ : ℕ → ℤ}, (∀ v ∈ V, b₁ v = b₂ v) →
      balCount V E b₁ = balCount V E b₂
  | [], b₁, b₂, h => by
      simp only [balCount]
      have hiff : (∀ v ∈ V, b₁ v = 0) ↔ (∀ v ∈ V, b₂ v = 0) :=
        ⟨fun h1 v hv => by rw [← h v hv]; exact h1 v hv,
         fun h2 v hv => by rw [h v hv]; exact h2 v hv⟩
      exact if_congr hiff rfl rfl
  | (a, b) :: es, b₁, b₂, h => by
      simp only [balCount]
      congr 1
      · exact balCount_congr_bal es fun v hv => by simp [updBal, h v hv]
      · exact balCount_congr_bal es fun v hv => by simp [updBal, h v hv]

private lemma balCount_flip (V : Finset ℕ) (a b : ℕ) (es : List (ℕ × ℕ)) (bal : ℕ → ℤ) :
    balCount V ((b, a) :: es) bal = balCount V ((a, b) :: es) bal := by
  simp only [balCount]; omega

private lemma balCount_loop (V : Finset ℕ) (a : ℕ) (es : List (ℕ × ℕ)) (bal : ℕ → ℤ) :
    balCount V ((a, a) :: es) bal = 2 * balCount V es bal := by
  simp only [balCount, updBal_self]; omega

private lemma balCount_perm {V : Finset ℕ} {E₁ E₂ : List (ℕ × ℕ)} (h : E₁.Perm E₂) :
    ∀ bal : ℕ → ℤ, balCount V E₁ bal = balCount V E₂ bal := by
  induction h with
  | nil => intro _; rfl
  | cons e _ ih =>
      intro bal
      rcases e with ⟨a, b⟩
      simp only [balCount, ih]
  | swap e₁ e₂ es =>
      intro bal
      rcases e₁ with ⟨a, b⟩
      rcases e₂ with ⟨c, d⟩
      simp only [balCount, updBal_comm]
      omega
  | trans _ _ ih1 ih2 =>
      intro bal
      exact (ih1 bal).trans (ih2 bal)

private lemma balCount_eq_zero_of_ne {V : Finset ℕ} {u : ℕ} (hu : u ∈ V) :
    ∀ (E : List (ℕ × ℕ)), (∀ e ∈ E, e.1 ≠ u ∧ e.2 ≠ u) →
      ∀ (bal : ℕ → ℤ), bal u ≠ 0 → balCount V E bal = 0
  | [], _, bal, hne => by
      simp only [balCount]
      rw [if_neg]
      intro hall
      exact hne (hall u hu)
  | (a, b) :: es, hnot, bal, hne => by
      have hab : a ≠ u ∧ b ≠ u := hnot (a, b) List.mem_cons_self
      have hes : ∀ e ∈ es, e.1 ≠ u ∧ e.2 ≠ u :=
        fun e he => hnot e (List.mem_cons_of_mem _ he)
      have hb1 : updBal a b bal u ≠ 0 := by
        unfold updBal; rw [if_neg hab.1.symm, if_neg hab.2.symm]; omega
      have hb2 : updBal b a bal u ≠ 0 := by
        unfold updBal; rw [if_neg hab.2.symm, if_neg hab.1.symm]; omega
      simp only [balCount, balCount_eq_zero_of_ne hu es hes _ hb1,
        balCount_eq_zero_of_ne hu es hes _ hb2, add_zero]

private lemma balCount_insert_of_not_mem {V : Finset ℕ} {u : ℕ} :
    ∀ (E : List (ℕ × ℕ)), (∀ e ∈ E, e.1 ≠ u ∧ e.2 ≠ u) →
      ∀ (bal : ℕ → ℤ), bal u = 0 → balCount (insert u V) E bal = balCount V E bal
  | [], _, bal, h0 => by
      simp only [balCount]
      have hiff : (∀ v ∈ insert u V, bal v = 0) ↔ (∀ v ∈ V, bal v = 0) := by
        constructor
        · intro h v hv; exact h v (Finset.mem_insert_of_mem hv)
        · intro h v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact h0
          · exact h v hv'
      exact if_congr hiff rfl rfl
  | (a, b) :: es, hnot, bal, h0 => by
      have hab : a ≠ u ∧ b ≠ u := hnot (a, b) List.mem_cons_self
      have hes : ∀ e ∈ es, e.1 ≠ u ∧ e.2 ≠ u :=
        fun e he => hnot e (List.mem_cons_of_mem _ he)
      have h1 : updBal a b bal u = 0 := by
        unfold updBal; rw [if_neg hab.1.symm, if_neg hab.2.symm]; omega
      have h2 : updBal b a bal u = 0 := by
        unfold updBal; rw [if_neg hab.2.symm, if_neg hab.1.symm]; omega
      simp only [balCount, balCount_insert_of_not_mem es hes _ h1,
        balCount_insert_of_not_mem es hes _ h2]

private lemma balCount_deg2 {V : Finset ℕ} {u a b : ℕ} (hau : a ≠ u) (hbu : b ≠ u)
    {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 ≠ u ∧ e.2 ≠ u)
    {bal : ℕ → ℤ} (hbalu : bal u = 0) :
    balCount (insert u V) ((u, a) :: (u, b) :: es) bal = balCount V ((a, b) :: es) bal := by
  simp only [balCount]
  have hu_mem : u ∈ insert u V := Finset.mem_insert_self u V
  have hz1 : updBal u b (updBal u a bal) u ≠ 0 := by
    unfold updBal; simp [hau.symm, hbu.symm, hbalu]
  have hz4 : updBal b u (updBal a u bal) u ≠ 0 := by
    unfold updBal; simp [hau.symm, hbu.symm, hbalu]
  have h0_2 : updBal b u (updBal u a bal) u = 0 := by
    unfold updBal; simp [hau.symm, hbu.symm, hbalu]
  have h0_3 : updBal u b (updBal a u bal) u = 0 := by
    unfold updBal; simp [hau.symm, hbu.symm, hbalu]
  have heq2 : updBal b u (updBal u a bal) = updBal b a bal := by
    funext v; unfold updBal; split_ifs <;> omega
  have heq3 : updBal u b (updBal a u bal) = updBal a b bal := by
    funext v; unfold updBal; split_ifs <;> omega
  rw [balCount_eq_zero_of_ne hu_mem es hes _ hz1,
      balCount_eq_zero_of_ne hu_mem es hes _ hz4,
      balCount_insert_of_not_mem es hes _ h0_2,
      balCount_insert_of_not_mem es hes _ h0_3,
      heq2, heq3]
  omega

private lemma balCount_double_deg2 {V : Finset ℕ} {u a : ℕ} (hau : a ≠ u)
    {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 ≠ u ∧ e.2 ≠ u)
    {bal : ℕ → ℤ} (hbalu : bal u = 0) :
    balCount (insert u V) ((u, a) :: (u, a) :: es) bal = 2 * balCount V es bal := by
  rw [balCount_deg2 hau hau hes hbalu, balCount_loop]

private lemma balCount_triple {V : Finset ℕ} {u v x y : ℕ}
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v)
    {bal : ℕ → ℤ} (hbu : bal u = 0) (hbv : bal v = 0) :
    balCount (insert u (insert v V)) ((u, x) :: (v, y) :: (u, v) :: (u, v) :: (u, v) :: es) bal =
      3 * balCount (insert u V) ((u, x) :: (u, y) :: es) bal := by
  have hes_u : ∀ e ∈ es, e.1 ≠ u ∧ e.2 ≠ u := fun e he => ⟨(hes e he).1, (hes e he).2.1⟩
  have hes_v : ∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v := fun e he => ⟨(hes e he).2.2.1, (hes e he).2.2.2⟩
  rw [balCount_deg2 hxu hyu hes_u hbu]
  have hu_mem : u ∈ insert u (insert v V) := Finset.mem_insert_self _ _
  have hv_mem : v ∈ insert u (insert v V) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hstep3 : ∀ b : ℕ → ℤ,
      balCount (insert u (insert v V)) ((u, v) :: (u, v) :: (u, v) :: es) b =
        balCount (insert u (insert v V)) es (updBal u v (updBal u v (updBal u v b))) +
        3 * balCount (insert u (insert v V)) es (updBal u v b) +
        3 * balCount (insert u (insert v V)) es (updBal v u b) +
        balCount (insert u (insert v V)) es (updBal v u (updBal v u (updBal v u b))) := by
    intro b
    simp only [balCount]
    have hc1 : updBal v u (updBal u v b) = b := by funext z; unfold updBal; split_ifs <;> omega
    have hc2 : updBal u v (updBal v u b) = b := by funext z; unfold updBal; split_ifs <;> omega
    have hc3 : updBal v u (updBal u v (updBal u v b)) = updBal u v b := by
      funext z; unfold updBal; split_ifs <;> omega
    have hc4 : updBal u v (updBal v u (updBal v u b)) = updBal v u b := by
      funext z; unfold updBal; split_ifs <;> omega
    rw [hc1, hc2, hc3, hc4]
    omega
  have h2 : ∀ b, balCount (insert u (insert v V)) ((v, y) :: (u, v) :: (u, v) :: (u, v) :: es) b =
      balCount (insert u (insert v V)) ((u, v) :: (u, v) :: (u, v) :: es) (updBal v y b) +
      balCount (insert u (insert v V)) ((u, v) :: (u, v) :: (u, v) :: es) (updBal y v b) :=
    fun _ => rfl
  rw [balCount, h2, h2, hstep3, hstep3, hstep3, hstep3, balCount]
  have hzero_u : ∀ b : ℕ → ℤ, b u ≠ 0 → balCount (insert u (insert v V)) es b = 0 :=
    fun b hb => balCount_eq_zero_of_ne hu_mem es hes_u b hb
  have hzero_v : ∀ b : ℕ → ℤ, b v ≠ 0 → balCount (insert u (insert v V)) es b = 0 :=
    fun b hb => balCount_eq_zero_of_ne hv_mem es hes_v b hb
  have hdrop : ∀ b : ℕ → ℤ, b u = 0 → b v = 0 →
      balCount (insert u (insert v V)) es b = balCount V es b := fun b h1 h2 => by
    rw [balCount_insert_of_not_mem es hes_u b h1, balCount_insert_of_not_mem es hes_v b h2]
  have heq_pos : updBal v u (updBal y v (updBal u x bal)) = updBal y x bal := by
    funext z; unfold updBal; split_ifs <;> omega
  have heq_neg : updBal u v (updBal v y (updBal x u bal)) = updBal x y bal := by
    funext z; unfold updBal; split_ifs <;> omega
  -- Evaluate all 16 terms: 14 vanish at u or v, 2 survive with factor 3!
  have t1 : balCount (insert u (insert v V)) es
      (updBal u v (updBal u v (updBal u v (updBal v y (updBal u x bal))))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t2 : balCount (insert u (insert v V)) es (updBal u v (updBal v y (updBal u x bal))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t3 : balCount (insert u (insert v V)) es (updBal v u (updBal v y (updBal u x bal))) = 0 :=
    hzero_v _ (by unfold updBal; simp [huv.symm, hxv.symm, hyv.symm, hbv])
  have t4 : balCount (insert u (insert v V)) es
      (updBal v u (updBal v u (updBal v u (updBal v y (updBal u x bal))))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t5 : balCount (insert u (insert v V)) es
      (updBal u v (updBal u v (updBal u v (updBal y v (updBal u x bal))))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t6 : balCount (insert u (insert v V)) es (updBal u v (updBal y v (updBal u x bal))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t7 : balCount (insert u (insert v V)) es (updBal v u (updBal y v (updBal u x bal))) =
      balCount V es (updBal y x bal) := by
    rw [hdrop _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
                (by unfold updBal; simp [huv.symm, hxv.symm, hyv.symm, hbv]), heq_pos]
  have t8 : balCount (insert u (insert v V)) es
      (updBal v u (updBal v u (updBal v u (updBal y v (updBal u x bal))))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t9 : balCount (insert u (insert v V)) es
      (updBal u v (updBal u v (updBal u v (updBal v y (updBal x u bal))))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t10 : balCount (insert u (insert v V)) es (updBal u v (updBal v y (updBal x u bal))) =
      balCount V es (updBal x y bal) := by
    rw [hdrop _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
                (by unfold updBal; simp [huv.symm, hxv.symm, hyv.symm, hbv]), heq_neg]
  have t11 : balCount (insert u (insert v V)) es (updBal v u (updBal v y (updBal x u bal))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t12 : balCount (insert u (insert v V)) es
      (updBal v u (updBal v u (updBal v u (updBal v y (updBal x u bal))))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t13 : balCount (insert u (insert v V)) es
      (updBal u v (updBal u v (updBal u v (updBal y v (updBal x u bal))))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t14 : balCount (insert u (insert v V)) es (updBal u v (updBal y v (updBal x u bal))) = 0 :=
    hzero_v _ (by unfold updBal; simp [huv.symm, hxv.symm, hyv.symm, hbv])
  have t15 : balCount (insert u (insert v V)) es (updBal v u (updBal y v (updBal x u bal))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  have t16 : balCount (insert u (insert v V)) es
      (updBal v u (updBal v u (updBal v u (updBal y v (updBal x u bal))))) = 0 :=
    hzero_u _ (by unfold updBal; simp [huv, hxu.symm, hyu.symm, hbu])
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16]
  omega

private lemma balCount_smooth4 {V : Finset ℕ} {u w1 w2 w3 w4 : ℕ}
    (h1 : w1 ≠ u) (h2 : w2 ≠ u) (h3 : w3 ≠ u) (h4 : w4 ≠ u)
    {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 ≠ u ∧ e.2 ≠ u)
    {bal : ℕ → ℤ} (hbu : bal u = 0) :
    2 * balCount (insert u V) ((u, w1) :: (u, w2) :: (u, w3) :: (u, w4) :: es) bal =
      balCount V ((w1, w2) :: (w3, w4) :: es) bal +
      balCount V ((w1, w3) :: (w2, w4) :: es) bal +
      balCount V ((w1, w4) :: (w2, w3) :: es) bal := by
  have hu_mem : u ∈ insert u V := Finset.mem_insert_self u V
  have hz : ∀ b : ℕ → ℤ, b u ≠ 0 → balCount (insert u V) es b = 0 :=
    fun b hb => balCount_eq_zero_of_ne hu_mem es hes b hb
  have hd : ∀ b : ℕ → ℤ, b u = 0 → balCount (insert u V) es b = balCount V es b :=
    fun b hb => balCount_insert_of_not_mem es hes b hb
  simp only [balCount]
  -- Simplify all 16 LHS terms: 10 vanish at u, 6 drop u and match the 6 balanced sign patterns
  have z1 : balCount (insert u V) es (updBal u w4 (updBal u w3 (updBal u w2 (updBal u w1 bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  have z2 : balCount (insert u V) es (updBal w4 u (updBal u w3 (updBal u w2 (updBal u w1 bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  have z3 : balCount (insert u V) es (updBal u w4 (updBal w3 u (updBal u w2 (updBal u w1 bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  have z5 : balCount (insert u V) es (updBal u w4 (updBal u w3 (updBal w2 u (updBal u w1 bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  have z8 : balCount (insert u V) es (updBal w4 u (updBal w3 u (updBal w2 u (updBal u w1 bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  have z9 : balCount (insert u V) es (updBal u w4 (updBal u w3 (updBal u w2 (updBal w1 u bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  have z12 : balCount (insert u V) es (updBal w4 u (updBal w3 u (updBal u w2 (updBal w1 u bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  have z14 : balCount (insert u V) es (updBal w4 u (updBal u w3 (updBal w2 u (updBal w1 u bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  have z15 : balCount (insert u V) es (updBal u w4 (updBal w3 u (updBal w2 u (updBal w1 u bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  have z16 : balCount (insert u V) es (updBal w4 u (updBal w3 u (updBal w2 u (updBal w1 u bal)))) = 0 :=
    hz _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])
  -- 6 surviving terms:
  have b4 : balCount (insert u V) es (updBal w4 u (updBal w3 u (updBal u w2 (updBal u w1 bal)))) =
      balCount V es (updBal w3 w1 (updBal w4 w2 bal)) := by
    rw [hd _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])]
    congr 1; funext z; unfold updBal; split_ifs <;> omega
  have b6 : balCount (insert u V) es (updBal w4 u (updBal u w3 (updBal w2 u (updBal u w1 bal)))) =
      balCount V es (updBal w2 w1 (updBal w4 w3 bal)) := by
    rw [hd _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])]
    congr 1; funext z; unfold updBal; split_ifs <;> omega
  have b7 : balCount (insert u V) es (updBal u w4 (updBal w3 u (updBal w2 u (updBal u w1 bal)))) =
      balCount V es (updBal w2 w1 (updBal w3 w4 bal)) := by
    rw [hd _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])]
    congr 1; funext z; unfold updBal; split_ifs <;> omega
  have b10 : balCount (insert u V) es (updBal w4 u (updBal u w3 (updBal u w2 (updBal w1 u bal)))) =
      balCount V es (updBal w1 w2 (updBal w4 w3 bal)) := by
    rw [hd _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])]
    congr 1; funext z; unfold updBal; split_ifs <;> omega
  have b11 : balCount (insert u V) es (updBal u w4 (updBal w3 u (updBal u w2 (updBal w1 u bal)))) =
      balCount V es (updBal w1 w2 (updBal w3 w4 bal)) := by
    rw [hd _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])]
    congr 1; funext z; unfold updBal; split_ifs <;> omega
  have b13 : balCount (insert u V) es (updBal u w4 (updBal u w3 (updBal w2 u (updBal w1 u bal)))) =
      balCount V es (updBal w1 w3 (updBal w2 w4 bal)) := by
    rw [hd _ (by unfold updBal; simp [h1.symm, h2.symm, h3.symm, h4.symm, hbu])]
    congr 1; funext z; unfold updBal; split_ifs <;> omega
  -- Identify the 12 RHS terms with the same 6 canonical forms!
  have r1 : updBal w3 w4 (updBal w1 w2 bal) = updBal w1 w2 (updBal w3 w4 bal) := updBal_comm _ _ _ _ _
  have r2 : updBal w4 w3 (updBal w1 w2 bal) = updBal w1 w2 (updBal w4 w3 bal) := updBal_comm _ _ _ _ _
  have r3 : updBal w3 w4 (updBal w2 w1 bal) = updBal w2 w1 (updBal w3 w4 bal) := updBal_comm _ _ _ _ _
  have r4 : updBal w4 w3 (updBal w2 w1 bal) = updBal w2 w1 (updBal w4 w3 bal) := updBal_comm _ _ _ _ _
  have r5 : updBal w2 w4 (updBal w1 w3 bal) = updBal w1 w3 (updBal w2 w4 bal) := updBal_comm _ _ _ _ _
  have r6 : updBal w4 w2 (updBal w1 w3 bal) = updBal w1 w2 (updBal w4 w3 bal) := by
    funext z; unfold updBal; split_ifs <;> omega
  have r7 : updBal w2 w4 (updBal w3 w1 bal) = updBal w2 w1 (updBal w3 w4 bal) := by
    funext z; unfold updBal; split_ifs <;> omega
  have r8 : updBal w4 w2 (updBal w3 w1 bal) = updBal w3 w1 (updBal w4 w2 bal) := updBal_comm _ _ _ _ _
  have r9 : updBal w2 w3 (updBal w1 w4 bal) = updBal w1 w3 (updBal w2 w4 bal) := by
    funext z; unfold updBal; split_ifs <;> omega
  have r10 : updBal w3 w2 (updBal w1 w4 bal) = updBal w1 w2 (updBal w3 w4 bal) := by
    funext z; unfold updBal; split_ifs <;> omega
  have r11 : updBal w2 w3 (updBal w4 w1 bal) = updBal w2 w1 (updBal w4 w3 bal) := by
    funext z; unfold updBal; split_ifs <;> omega
  have r12 : updBal w3 w2 (updBal w4 w1 bal) = updBal w3 w1 (updBal w4 w2 bal) := by
    funext z; unfold updBal; split_ifs <;> omega
  rw [z1, z2, z3, z5, z8, z9, z12, z14, z15, z16, b4, b6, b7, b10, b11, b13,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  omega

private lemma balCount_append {V1 V2 : Finset ℕ} (hdisj : Disjoint V1 V2) :
    ∀ (E1 E2 : List (ℕ × ℕ)),
      (∀ e ∈ E1, e.1 ∈ V1 ∧ e.2 ∈ V1) →
      (∀ e ∈ E2, e.1 ∈ V2 ∧ e.2 ∈ V2) →
      ∀ (bal : ℕ → ℤ), balCount (V1 ∪ V2) (E1 ++ E2) bal = balCount V1 E1 bal * balCount V2 E2 bal
  | [], E2, _, hE2, bal => by
      simp only [List.nil_append, balCount]
      by_cases h1 : ∀ v ∈ V1, bal v = 0
      · rw [if_pos h1, one_mul]
        have hstep : ∀ (E : List (ℕ × ℕ)), (∀ e ∈ E, e.1 ∈ V2 ∧ e.2 ∈ V2) →
            ∀ b : ℕ → ℤ, (∀ v ∈ V1, b v = 0) → balCount (V1 ∪ V2) E b = balCount V2 E b := by
          intro E
          induction E with
          | nil =>
              intro _ b hb
              simp only [balCount]
              have hiff : (∀ v ∈ V1 ∪ V2, b v = 0) ↔ (∀ v ∈ V2, b v = 0) := by
                constructor
                · intro h v hv; exact h v (Finset.mem_union_right V1 hv)
                · intro h v hv
                  rcases Finset.mem_union.mp hv with hv1 | hv2
                  · exact hb v hv1
                  · exact h v hv2
              exact if_congr hiff rfl rfl
          | cons e es ih =>
              intro hE b hb
              rcases e with ⟨a, c⟩
              have hac : a ∈ V2 ∧ c ∈ V2 := hE (a, c) List.mem_cons_self
              have hes : ∀ e ∈ es, e.1 ∈ V2 ∧ e.2 ∈ V2 := fun e he => hE e (List.mem_cons_of_mem _ he)
              have ha1 : a ∉ V1 := Finset.disjoint_right.mp hdisj hac.1
              have hc1 : c ∉ V1 := Finset.disjoint_right.mp hdisj hac.2
              have hb1 : ∀ v ∈ V1, updBal a c b v = 0 := fun v hv => by
                unfold updBal
                have hva : v ≠ a := fun h => ha1 (h ▸ hv)
                have hvc : v ≠ c := fun h => hc1 (h ▸ hv)
                rw [if_neg hva, if_neg hvc, hb v hv]; omega
              have hb2 : ∀ v ∈ V1, updBal c a b v = 0 := fun v hv => by
                unfold updBal
                have hva : v ≠ a := fun h => ha1 (h ▸ hv)
                have hvc : v ≠ c := fun h => hc1 (h ▸ hv)
                rw [if_neg hvc, if_neg hva, hb v hv]; omega
              simp only [balCount, ih hes _ hb1, ih hes _ hb2]
        exact hstep E2 hE2 bal h1
      · rw [if_neg h1, zero_mul]
        push Not at h1
        obtain ⟨u, hu1, hune⟩ := h1
        have hnot2 : ∀ e ∈ E2, e.1 ≠ u ∧ e.2 ≠ u := fun e he => by
          have ⟨h1', h2'⟩ := hE2 e he
          exact ⟨fun h => Finset.disjoint_left.mp hdisj hu1 (h ▸ h1'),
                 fun h => Finset.disjoint_left.mp hdisj hu1 (h ▸ h2')⟩
        exact balCount_eq_zero_of_ne (Finset.mem_union_left V2 hu1) E2 hnot2 bal hune
  | (a, b) :: es, E2, hE1, hE2, bal => by
      have hab : a ∈ V1 ∧ b ∈ V1 := hE1 (a, b) List.mem_cons_self
      have hes : ∀ e ∈ es, e.1 ∈ V1 ∧ e.2 ∈ V1 := fun e he => hE1 e (List.mem_cons_of_mem _ he)
      have ha2 : a ∉ V2 := Finset.disjoint_left.mp hdisj hab.1
      have hb2 : b ∉ V2 := Finset.disjoint_left.mp hdisj hab.2
      have hcongr1 : balCount V2 E2 (updBal a b bal) = balCount V2 E2 bal :=
        balCount_congr_bal E2 fun v hv => by
          unfold updBal
          have hva : v ≠ a := fun h => ha2 (h ▸ hv)
          have hvb : v ≠ b := fun h => hb2 (h ▸ hv)
          rw [if_neg hva, if_neg hvb]; omega
      have hcongr2 : balCount V2 E2 (updBal b a bal) = balCount V2 E2 bal :=
        balCount_congr_bal E2 fun v hv => by
          unfold updBal
          have hva : v ≠ a := fun h => ha2 (h ▸ hv)
          have hvb : v ≠ b := fun h => hb2 (h ▸ hv)
          rw [if_neg hvb, if_neg hva]; omega
      simp only [List.cons_append, balCount,
        balCount_append hdisj es E2 hes hE2, hcongr1, hcongr2, add_mul]

private lemma balCount_map {V : Finset ℕ} {φ : ℕ → ℕ} (hinj : Set.InjOn φ (V : Set ℕ)) :
    ∀ (E : List (ℕ × ℕ)), (∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) →
      ∀ (bal : ℕ → ℤ),
        balCount (V.image φ) (E.map (fun e => (φ e.1, φ e.2))) bal =
          balCount V E (fun v => bal (φ v))
  | [], _, bal => by
      simp only [List.map_nil, balCount]
      have hiff : (∀ w ∈ V.image φ, bal w = 0) ↔ (∀ v ∈ V, bal (φ v) = 0) := by
        simp only [Finset.mem_image]
        exact ⟨fun h v hv => h (φ v) ⟨v, hv, rfl⟩, fun h _ ⟨v, hv, hfv⟩ => hfv ▸ h v hv⟩
      exact if_congr hiff rfl rfl
  | (a, b) :: es, hE, bal => by
      have hab : a ∈ V ∧ b ∈ V := hE (a, b) List.mem_cons_self
      have hes : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V := fun e he => hE e (List.mem_cons_of_mem _ he)
      simp only [List.map_cons, balCount, balCount_map hinj es hes]
      congr 1
      · refine balCount_congr_bal es fun v hv => ?_
        unfold updBal
        have h1 : (φ v = φ a) ↔ (v = a) := ⟨fun h => hinj hv hab.1 h, congrArg φ⟩
        have h2 : (φ v = φ b) ↔ (v = b) := ⟨fun h => hinj hv hab.2 h, congrArg φ⟩
        rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
      · refine balCount_congr_bal es fun v hv => ?_
        unfold updBal
        have h1 : (φ v = φ a) ↔ (v = a) := ⟨fun h => hinj hv hab.1 h, congrArg φ⟩
        have h2 : (φ v = φ b) ↔ (v = b) := ⟨fun h => hinj hv hab.2 h, congrArg φ⟩
        rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]

-- Exact computable orientation counts for base graphs!
private lemma balCount_K2_4 :
    balCount {0, 1} [(0, 1), (0, 1), (0, 1), (0, 1)] (fun _ => 0) = 6 := by decide

private lemma balCount_K2_2 :
    balCount {0, 1} [(0, 1), (0, 1)] (fun _ => 0) = 2 := by decide

private lemma balCount_K3_2 :
    balCount {0, 1, 2} [(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)] (fun _ => 0) = 10 := by decide

private lemma balCount_B6 :
    balCount {0, 1, 2, 3}
      [(0, 1), (0, 1), (2, 3), (2, 3), (0, 2), (0, 3), (1, 2), (1, 3)] (fun _ => 0) = 16 := by decide

private lemma balCount_K3 :
    balCount {0, 1, 2} [(0, 1), (0, 2), (1, 2)] (fun _ => 0) = 2 := by decide

private lemma balCount_K5 :
    balCount {0, 1, 2, 3, 4}
      [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
      (fun _ => 0) = 24 := by decide

private lemma balCount_bowtie :
    balCount {0} [(0, 0), (0, 0)] (fun _ => 0) = 4 := by decide

/-! ### Pseudograph Parameters (`deg`, `mult`, `multiCount`, `deg2Count`, `totalLoops`, `PConnected`) -/

private def pdeg (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (E.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum

private def pmult (E : List (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  E.countP fun e => (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

private def ploops (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  E.countP fun e => e.1 = v ∧ e.2 = v

private def totalLoops (E : List (ℕ × ℕ)) : ℕ :=
  E.countP fun e => e.1 = e.2

private def pairSet (V : Finset ℕ) : Finset (ℕ × ℕ) :=
  (V ×ˢ V).filter fun p => p.1 < p.2

private def multiCount (V : Finset ℕ) (E : List (ℕ × ℕ)) (c : ℕ) : ℕ :=
  ((pairSet V).filter fun p => pmult E p.1 p.2 = c).card

private def deg2Count (V : Finset ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  (V.filter fun v => pdeg E v = 2).card

private def ValidP (V : Finset ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V

private def Loopless (E : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2

private def Deg24 (V : Finset ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ v ∈ V, pdeg E v = 2 ∨ pdeg E v = 4

private def PAdj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  ∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

private def PConnected (V : Finset ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (PAdj E) u v

private lemma pdeg_nil (v : ℕ) : pdeg [] v = 0 := rfl

private lemma pdeg_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (v : ℕ) :
    pdeg (e :: es) v = (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) + pdeg es v := by
  simp [pdeg]

private lemma pdeg_append (E1 E2 : List (ℕ × ℕ)) (v : ℕ) :
    pdeg (E1 ++ E2) v = pdeg E1 v + pdeg E2 v := by
  simp [pdeg]

private lemma pdeg_perm {E1 E2 : List (ℕ × ℕ)} (h : E1.Perm E2) (v : ℕ) :
    pdeg E1 v = pdeg E2 v :=
  (h.map _).sum_eq

private lemma pmult_nil (u v : ℕ) : pmult [] u v = 0 := rfl

private lemma pmult_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    pmult (e :: es) u v =
      pmult es u v + if (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) then 1 else 0 := by
  unfold pmult
  rw [List.countP_cons]
  split_ifs <;> simp_all

private lemma pmult_append (E1 E2 : List (ℕ × ℕ)) (u v : ℕ) :
    pmult (E1 ++ E2) u v = pmult E1 u v + pmult E2 u v := by
  unfold pmult; rw [List.countP_append]

private lemma pmult_perm {E1 E2 : List (ℕ × ℕ)} (h : E1.Perm E2) (u v : ℕ) :
    pmult E1 u v = pmult E2 u v :=
  h.countP_eq _

private lemma pmult_comm (E : List (ℕ × ℕ)) (u v : ℕ) : pmult E u v = pmult E v u := by
  unfold pmult
  refine List.countP_congr fun e _ => ?_
  simp only [decide_eq_true_eq]
  tauto

private lemma pmult_le_pdeg {E : List (ℕ × ℕ)} {u v : ℕ} (_huv : u ≠ v) :
    pmult E u v ≤ pdeg E u := by
  induction E with
  | nil => simp [pmult, pdeg]
  | cons e es ih =>
      rw [pmult_cons, pdeg_cons]
      rcases e with ⟨a, b⟩
      dsimp only
      split_ifs <;> omega

private lemma sum_pmult_add_two_ploops {V : Finset ℕ} {E : List (ℕ × ℕ)} (hV : ValidP V E)
    {u : ℕ} (hu : u ∈ V) :
    (∑ v ∈ V.erase u, pmult E u v) + 2 * ploops E u = pdeg E u := by
  induction E with
  | nil => simp [pmult, ploops, pdeg]
  | cons e es ih =>
      have he : e.1 ∈ V ∧ e.2 ∈ V := hV e List.mem_cons_self
      have hes : ValidP V es := fun e' he' => hV e' (List.mem_cons_of_mem _ he')
      have ih' := ih hes
      rcases e with ⟨a, b⟩
      rw [pdeg_cons]
      have hlp : ploops ((a, b) :: es) u = ploops es u + if a = u ∧ b = u then 1 else 0 := by
        unfold ploops; rw [List.countP_cons]; split_ifs <;> simp_all
      have hsm : ∑ v ∈ V.erase u, pmult ((a, b) :: es) u v =
          (∑ v ∈ V.erase u, pmult es u v) +
            ∑ v ∈ V.erase u, if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0 := by
        simp_rw [pmult_cons]; rw [Finset.sum_add_distrib]
      rw [hlp, hsm]
      by_cases hau : a = u <;> by_cases hbu : b = u
      · rw [hau, hbu]
        have hzero : ∑ v ∈ V.erase u, (if (u = u ∧ u = v) ∨ (u = v ∧ u = u) then (1 : ℕ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro v hv
          have hne : v ≠ u := (Finset.mem_erase.mp hv).1
          simp [hne.symm]
        rw [hzero]; simp; omega
      · subst hau
        have h1 : ∑ v ∈ V.erase a, (if (a = a ∧ b = v) ∨ (a = v ∧ b = a) then (1 : ℕ) else 0) = 1 := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro v _ hvb; simp [hvb.symm, hbu]
          · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hbu, he.2⟩) hnot
        rw [h1]; simp [hbu]; omega
      · subst hbu
        have h1 : ∑ v ∈ V.erase b, (if (a = b ∧ b = v) ∨ (a = v ∧ b = b) then (1 : ℕ) else 0) = 1 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro v _ hva; simp [hva.symm, hau]
          · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hau, he.1⟩) hnot
        rw [h1]; simp [hau]; omega
      · have hzero : ∑ v ∈ V.erase u, (if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then (1 : ℕ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro v _; simp [hau, hbu]
        rw [hzero]; simp [hau, hbu]; omega

private lemma multiCount_perm {V : Finset ℕ} {E1 E2 : List (ℕ × ℕ)} (h : E1.Perm E2) (c : ℕ) :
    multiCount V E1 c = multiCount V E2 c := by
  unfold multiCount
  congr 1
  ext p
  simp only [Finset.mem_filter, pmult_perm h]

private lemma deg2Count_perm {V : Finset ℕ} {E1 E2 : List (ℕ × ℕ)} (h : E1.Perm E2) :
    deg2Count V E1 = deg2Count V E2 := by
  unfold deg2Count
  congr 1
  ext v
  simp only [Finset.mem_filter, pdeg_perm h]

private lemma multiCount_cons_eq {V : Finset ℕ} {E : List (ℕ × ℕ)} {a b : ℕ}
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (c : ℕ) :
    multiCount V ((a, b) :: E) c + (if pmult E a b = c then 1 else 0) =
      multiCount V E c + (if pmult E a b + 1 = c then 1 else 0) := by
  let p0 : ℕ × ℕ := (min a b, max a b)
  have hp0 : p0 ∈ pairSet V := by
    unfold pairSet; simp only [Finset.mem_filter, Finset.mem_product, p0]
    rcases lt_or_gt_of_ne hab with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, ha, hb, h]
    · simp [min_eq_right h.le, max_eq_left h.le, ha, hb, h]
  have hm0 : pmult E p0.1 p0.2 = pmult E a b := by
    dsimp [p0]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
    · rw [min_eq_right h.le, max_eq_left h.le, pmult_comm]
  have hm0' : pmult ((a, b) :: E) p0.1 p0.2 = pmult E a b + 1 := by
    rw [pmult_cons, hm0]
    dsimp [p0]
    rcases lt_or_gt_of_ne hab with h | h
    · simp only [min_eq_left h.le, max_eq_right h.le, true_and, true_or, ↓reduceIte]
    · simp only [min_eq_right h.le, max_eq_left h.le, true_and, or_true, ↓reduceIte]
  have hother : ∀ p ∈ pairSet V, p ≠ p0 → pmult ((a, b) :: E) p.1 p.2 = pmult E p.1 p.2 := by
    intro p hp hne
    rw [pmult_cons]
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hnot : ¬ ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · apply hne; ext
        · dsimp [p0]; exact (min_eq_left hlt.le).symm
        · dsimp [p0]; exact (max_eq_right hlt.le).symm
      · apply hne; ext
        · dsimp [p0]; exact (min_eq_right hlt.le).symm
        · dsimp [p0]; exact (max_eq_left hlt.le).symm
    simp [hnot]
  unfold multiCount
  rw [Finset.card_filter, Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ hp0, ← Finset.add_sum_erase _ _ hp0]
  have hsum_eq : ∑ x ∈ (pairSet V).erase p0, (if pmult ((a, b) :: E) x.1 x.2 = c then 1 else 0) =
      ∑ x ∈ (pairSet V).erase p0, (if pmult E x.1 x.2 = c then 1 else 0) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hother p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)]
  rw [hsum_eq, hm0, hm0']
  omega

private lemma multiCount_cons_loop {V : Finset ℕ} {E : List (ℕ × ℕ)} {a : ℕ} (c : ℕ) :
    multiCount V ((a, a) :: E) c = multiCount V E c := by
  unfold multiCount
  congr 1; ext p
  simp only [Finset.mem_filter, pairSet, Finset.mem_product]
  constructor
  · rintro ⟨⟨hmem, hlt⟩, hm⟩
    rw [pmult_cons] at hm
    have hnot : ¬ ((a = p.1 ∧ a = p.2) ∨ (a = p.2 ∧ a = p.1)) := by omega
    simp only [hnot, ↓reduceIte, add_zero] at hm
    exact ⟨⟨hmem, hlt⟩, hm⟩
  · rintro ⟨⟨hmem, hlt⟩, hm⟩
    refine ⟨⟨hmem, hlt⟩, ?_⟩
    rw [pmult_cons]
    have hnot : ¬ ((a = p.1 ∧ a = p.2) ∨ (a = p.2 ∧ a = p.1)) := by omega
    simp [hnot, hm]

private lemma multiCount_erase_of_not_inc {V : Finset ℕ} {E : List (ℕ × ℕ)} {u : ℕ}
    (hnot : ∀ e ∈ E, e.1 ≠ u ∧ e.2 ≠ u) {c : ℕ} (hc : 1 ≤ c) :
    multiCount (V.erase u) E c = multiCount V E c := by
  have hm0 : ∀ w : ℕ, pmult E u w = 0 := by
    intro w
    unfold pmult
    rw [List.countP_eq_zero]
    intro e he
    have ⟨h1, h2⟩ := hnot e he
    simp [h1, h2]
  unfold multiCount
  congr 1; ext p
  simp only [Finset.mem_filter, pairSet, Finset.mem_product, Finset.mem_erase]
  constructor
  · rintro ⟨⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, hlt⟩, hm⟩
    exact ⟨⟨⟨h1, h2⟩, hlt⟩, hm⟩
  · rintro ⟨⟨⟨h1, h2⟩, hlt⟩, hm⟩
    have hp1 : p.1 ≠ u := by
      intro heq; rw [heq, hm0] at hm; omega
    have hp2 : p.2 ≠ u := by
      intro heq; rw [heq, pmult_comm, hm0] at hm; omega
    exact ⟨⟨⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩, hlt⟩, hm⟩

private lemma multiCount_disjoint_union {V1 V2 : Finset ℕ} (hdisj : Disjoint V1 V2)
    {E1 E2 : List (ℕ × ℕ)} (hE1 : ValidP V1 E1) (hE2 : ValidP V2 E2) {c : ℕ} (hc : 1 ≤ c) :
    multiCount (V1 ∪ V2) (E1 ++ E2) c = multiCount V1 E1 c + multiCount V2 E2 c := by
  have hm1_zero : ∀ p1 p2 : ℕ, (p1 ∉ V1 ∨ p2 ∉ V1) → pmult E1 p1 p2 = 0 := by
    intro p1 p2 hor
    unfold pmult; rw [List.countP_eq_zero]
    intro e he
    have ⟨ha, hb⟩ := hE1 e he
    simp only [decide_eq_true_eq, not_or, not_and]
    rcases hor with h | h <;> exact ⟨fun h1 h2 => h (by subst_vars; assumption), fun h1 h2 => h (by subst_vars; assumption)⟩
  have hm2_zero : ∀ p1 p2 : ℕ, (p1 ∉ V2 ∨ p2 ∉ V2) → pmult E2 p1 p2 = 0 := by
    intro p1 p2 hor
    unfold pmult; rw [List.countP_eq_zero]
    intro e he
    have ⟨ha, hb⟩ := hE2 e he
    simp only [decide_eq_true_eq, not_or, not_and]
    rcases hor with h | h <;> exact ⟨fun h1 h2 => h (by subst_vars; assumption), fun h1 h2 => h (by subst_vars; assumption)⟩
  unfold multiCount
  have hdisj_f : Disjoint ((pairSet V1).filter fun p => pmult E1 p.1 p.2 = c)
      ((pairSet V2).filter fun p => pmult E2 p.1 p.2 = c) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, pairSet, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.1.1.1 h2.1.1.1
  rw [← Finset.card_union_of_disjoint hdisj_f]
  congr 1; ext p
  simp only [Finset.mem_union, Finset.mem_filter, pairSet, Finset.mem_product, pmult_append]
  constructor
  · rintro ⟨⟨⟨h1 | h1, h2 | h2⟩, hlt⟩, hm⟩
    · left
      have h1' : p.1 ∉ V2 := Finset.disjoint_left.mp hdisj h1
      rw [hm2_zero p.1 p.2 (Or.inl h1'), add_zero] at hm
      exact ⟨⟨⟨h1, h2⟩, hlt⟩, hm⟩
    · exfalso
      have h1' : p.1 ∉ V2 := Finset.disjoint_left.mp hdisj h1
      have h2' : p.2 ∉ V1 := Finset.disjoint_right.mp hdisj h2
      rw [hm1_zero p.1 p.2 (Or.inr h2'), hm2_zero p.1 p.2 (Or.inl h1')] at hm
      omega
    · exfalso
      have h1' : p.1 ∉ V1 := Finset.disjoint_right.mp hdisj h1
      have h2' : p.2 ∉ V2 := Finset.disjoint_left.mp hdisj h2
      rw [hm1_zero p.1 p.2 (Or.inl h1'), hm2_zero p.1 p.2 (Or.inr h2')] at hm
      omega
    · right
      have h1' : p.1 ∉ V1 := Finset.disjoint_right.mp hdisj h1
      rw [hm1_zero p.1 p.2 (Or.inl h1'), zero_add] at hm
      exact ⟨⟨⟨h1, h2⟩, hlt⟩, hm⟩
  · rintro (⟨⟨⟨h1, h2⟩, hlt⟩, hm⟩ | ⟨⟨⟨h1, h2⟩, hlt⟩, hm⟩)
    · have h1' : p.1 ∉ V2 := Finset.disjoint_left.mp hdisj h1
      refine ⟨⟨⟨Or.inl h1, Or.inl h2⟩, hlt⟩, ?_⟩
      rw [hm2_zero p.1 p.2 (Or.inl h1'), add_zero]; exact hm
    · have h1' : p.1 ∉ V1 := Finset.disjoint_right.mp hdisj h1
      refine ⟨⟨⟨Or.inr h1, Or.inr h2⟩, hlt⟩, ?_⟩
      rw [hm1_zero p.1 p.2 (Or.inl h1'), zero_add]; exact hm

private lemma deg2Count_disjoint_union {V1 V2 : Finset ℕ} (hdisj : Disjoint V1 V2)
    {E1 E2 : List (ℕ × ℕ)} (hE1 : ValidP V1 E1) (hE2 : ValidP V2 E2) :
    deg2Count (V1 ∪ V2) (E1 ++ E2) = deg2Count V1 E1 + deg2Count V2 E2 := by
  have hd1 : ∀ v ∉ V1, pdeg E1 v = 0 := by
    intro v hv; unfold pdeg; rw [List.sum_eq_zero_iff]
    intro x hx; rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have ⟨h1, h2⟩ := hE1 e he
    simp [show e.1 ≠ v from fun h => hv (h ▸ h1), show e.2 ≠ v from fun h => hv (h ▸ h2)]
  have hd2 : ∀ v ∉ V2, pdeg E2 v = 0 := by
    intro v hv; unfold pdeg; rw [List.sum_eq_zero_iff]
    intro x hx; rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have ⟨h1, h2⟩ := hE2 e he
    simp [show e.1 ≠ v from fun h => hv (h ▸ h1), show e.2 ≠ v from fun h => hv (h ▸ h2)]
  unfold deg2Count
  have hdisj_f : Disjoint (V1.filter fun v => pdeg E1 v = 2) (V2.filter fun v => pdeg E2 v = 2) :=
    Finset.disjoint_filter_filter hdisj
  rw [← Finset.card_union_of_disjoint hdisj_f]
  congr 1; ext v
  simp only [Finset.mem_union, Finset.mem_filter, pdeg_append]
  constructor
  · rintro ⟨hv | hv, hd⟩
    · left; rw [hd2 v (Finset.disjoint_left.mp hdisj hv), add_zero] at hd; exact ⟨hv, hd⟩
    · right; rw [hd1 v (Finset.disjoint_right.mp hdisj hv), zero_add] at hd; exact ⟨hv, hd⟩
  · rintro (⟨hv, hd⟩ | ⟨hv, hd⟩)
    · exact ⟨Or.inl hv, by rw [hd2 v (Finset.disjoint_left.mp hdisj hv), add_zero]; exact hd⟩
    · exact ⟨Or.inr hv, by rw [hd1 v (Finset.disjoint_right.mp hdisj hv), zero_add]; exact hd⟩

/-! ### Section 2: Potential Function `pot` and All 23 Exact 30th-Power Witnesses -/

private noncomputable def pot (n m2 m3 m4 k : ℤ) : ℝ :=
  (24 : ℝ) ^ (((n : ℝ) - m2 - 2 * m3 - 2 * m4) / 5 - (k : ℝ) / 10) *
  (10 : ℝ) ^ ((m2 : ℝ) / 3 - (k : ℝ) / 6) *
  (2 : ℝ) ^ ((k : ℝ) / 2) *
  (5 : ℝ) ^ m3 *
  (6 : ℝ) ^ m4

private lemma pot_pos (n m2 m3 m4 k : ℤ) : 0 < pot n m2 m3 m4 k := by
  unfold pot; positivity

private lemma pot_zero : pot 0 0 0 0 0 = 1 := by
  unfold pot; norm_num

private lemma pot_add (n1 m21 m31 m41 k1 n2 m22 m32 m42 k2 : ℤ) :
    pot (n1 + n2) (m21 + m22) (m31 + m32) (m41 + m42) (k1 + k2) =
      pot n1 m21 m31 m41 k1 * pot n2 m22 m32 m42 k2 := by
  unfold pot
  have h24 : (24 : ℝ) ^ ((((n1 + n2 : ℤ) : ℝ) - (m21 + m22 : ℤ) - 2 * (m31 + m32 : ℤ) -
      2 * (m41 + m42 : ℤ)) / 5 - ((k1 + k2 : ℤ) : ℝ) / 10) =
      (24 : ℝ) ^ (((n1 : ℝ) - m21 - 2 * m31 - 2 * m41) / 5 - (k1 : ℝ) / 10) *
      (24 : ℝ) ^ (((n2 : ℝ) - m22 - 2 * m32 - 2 * m42) / 5 - (k2 : ℝ) / 10) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 24)]; congr 1; push_cast; ring
  have h10 : (10 : ℝ) ^ (((m21 + m22 : ℤ) : ℝ) / 3 - ((k1 + k2 : ℤ) : ℝ) / 6) =
      (10 : ℝ) ^ ((m21 : ℝ) / 3 - (k1 : ℝ) / 6) * (10 : ℝ) ^ ((m22 : ℝ) / 3 - (k2 : ℝ) / 6) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]; congr 1; push_cast; ring
  have h2 : (2 : ℝ) ^ (((k1 + k2 : ℤ) : ℝ) / 2) =
      (2 : ℝ) ^ ((k1 : ℝ) / 2) * (2 : ℝ) ^ ((k2 : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
  have h5 : (5 : ℝ) ^ (m31 + m32) = (5 : ℝ) ^ m31 * (5 : ℝ) ^ m32 :=
    zpow_add₀ (by norm_num : (5 : ℝ) ≠ 0) m31 m32
  have h6 : (6 : ℝ) ^ (m41 + m42) = (6 : ℝ) ^ m41 * (6 : ℝ) ^ m42 :=
    zpow_add₀ (by norm_num : (6 : ℝ) ≠ 0) m41 m42
  rw [h24, h10, h2, h5, h6]; ring

private lemma pot_pow30 (n m2 m3 m4 k : ℤ) :
    (pot n m2 m3 m4 k) ^ 30 =
      (24 : ℝ) ^ (6 * n - 6 * m2 - 12 * m3 - 12 * m4 - 3 * k) *
      (10 : ℝ) ^ (10 * m2 - 5 * k) *
      (2 : ℝ) ^ (15 * k) *
      (5 : ℝ) ^ (30 * m3) *
      (6 : ℝ) ^ (30 * m4) := by
  unfold pot
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  have h24 : ((24 : ℝ) ^ (((n : ℝ) - m2 - 2 * m3 - 2 * m4) / 5 - (k : ℝ) / 10)) ^ (30 : ℕ) =
      (24 : ℝ) ^ (6 * n - 6 * m2 - 12 * m3 - 12 * m4 - 3 * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24), ← Real.rpow_intCast]
    congr 1; push_cast; ring
  have h10 : ((10 : ℝ) ^ ((m2 : ℝ) / 3 - (k : ℝ) / 6)) ^ (30 : ℕ) =
      (10 : ℝ) ^ (10 * m2 - 5 * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), ← Real.rpow_intCast]
    congr 1; push_cast; ring
  have h2 : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ (30 : ℕ) = (2 : ℝ) ^ (15 * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
    congr 1; push_cast; ring
  have h5 : ((5 : ℝ) ^ m3) ^ (30 : ℕ) = (5 : ℝ) ^ (30 * m3) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have h6 : ((6 : ℝ) ^ m4) ^ (30 : ℕ) = (6 : ℝ) ^ (30 * m4) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  rw [h24, h10, h2, h5, h6]

private lemma le_of_pow30_le {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 30 ≤ y ^ 30) :
    x ≤ y := by
  by_contra hlt
  push Not at hlt
  have : y ^ 30 < x ^ 30 := pow_lt_pow_left₀ hlt hy (by norm_num)
  linarith

private lemma eq_of_pow30_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 30 = y ^ 30) :
    x = y :=
  le_antisymm (le_of_pow30_le hx hy h.le) (le_of_pow30_le hy hx h.symm.le)

-- All 23 exact 30th-power witnesses:
private lemma w_B1 : pot 5 0 0 0 0 = 24 :=
  eq_of_pow30_eq (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_B2 : pot 3 3 0 0 0 = 10 :=
  eq_of_pow30_eq (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_B3 : pot 2 0 0 1 0 = 6 :=
  eq_of_pow30_eq (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_B4 : pot 2 1 0 0 2 = 2 :=
  eq_of_pow30_eq (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_B6 : (16 : ℝ) ≤ pot 4 2 0 0 0 :=
  le_of_pow30_le (by norm_num) (pot_pos _ _ _ _ _).le (by rw [pot_pow30]; norm_num)

private lemma w_bowtie : (4 : ℝ) ≤ (24 : ℝ) ^ ((1 : ℝ) / 5) * (2 : ℝ) ^ ((4 : ℝ) / 3) := by
  refine le_of_pow30_le (by norm_num) (by positivity) ?_
  rw [mul_pow, ← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24),
      ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma w_triple_0 : 3 * pot (-1) 0 (-1) 0 1 ≤ 1 := by
  refine le_of_pow30_le (by have := pot_pos (-1) 0 (-1) 0 1; positivity) (by norm_num) ?_
  rw [mul_pow, pot_pow30]; norm_num

private lemma w_triple_1 : 3 * pot (-1) 1 (-1) 0 1 ≤ 1 := by
  refine le_of_pow30_le (by have := pot_pos (-1) 1 (-1) 0 1; positivity) (by norm_num) ?_
  rw [mul_pow, pot_pow30]; norm_num

private lemma w_deg2_dbl : 2 * pot (-1) (-1) 0 0 0 ≤ 1 := by
  refine le_of_pow30_le (by have := pot_pos (-1) (-1) 0 0 0; positivity) (by norm_num) ?_
  rw [mul_pow, pot_pow30]; norm_num

private lemma w_deg2_r0 : pot (-1) 0 0 0 (-1) ≤ 1 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_deg2_r1 : pot (-1) 1 0 0 (-1) ≤ 1 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_deg2_r2 : pot (-1) (-1) 1 0 (-1) ≤ 1 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_5a_exact : pot (-1) (-2) 0 0 2 = 1 / 5 :=
  eq_of_pow30_eq (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_5a_r0 : pot (-1) (-1) 0 0 0 ≤ 3 / 5 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_5a_r1 : pot (-1) (-2) 1 0 0 ≤ 3 / 5 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_5b_m0_0 : pot (-1) (-1) 0 0 1 ≤ 33 / 100 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_5b_m0_1 : pot (-1) 0 0 0 1 ≤ 38 / 100 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_5b_m0_2 : pot (-1) (-2) 1 0 1 ≤ 41 / 100 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_5b_m1_0 : pot (-1) (-1) 0 0 0 ≤ 47 / 100 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_5b_m1_1 : pot (-1) 0 0 0 0 ≤ 53 / 100 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_5b_m1_2 : pot (-1) 1 0 0 0 ≤ 61 / 100 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_simple_2 : pot (-1) 2 0 0 0 ≤ 69 / 100 :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_m2_ge_one : (1 : ℝ) ≤ pot 0 1 0 0 0 :=
  le_of_pow30_le (by norm_num) (pot_pos _ _ _ _ _).le (by rw [pot_pow30]; norm_num)

private lemma w_red_m2 : pot 0 1 0 0 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  refine le_of_pow30_le (pot_pos _ _ _ _ _).le (by positivity) ?_
  rw [pot_pow30, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma w_red_m3 : pot 0 0 1 0 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  refine le_of_pow30_le (pot_pos _ _ _ _ _).le (by positivity) ?_
  rw [pot_pow30, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma w_red_m4 : pot 0 0 0 1 0 ≤ (2 : ℝ) :=
  le_of_pow30_le (pot_pos _ _ _ _ _).le (by norm_num) (by rw [pot_pow30]; norm_num)

private lemma w_red_loop : 2 * pot 0 0 0 0 1 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  refine le_of_pow30_le (by have := pot_pos 0 0 0 0 1; positivity) (by positivity) ?_
  rw [mul_pow, pot_pow30, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-! ### `PEquiv` Toolkit (`canonEdge`, Edge Extraction, Component Splitting) -/

private def canonEdge (e : ℕ × ℕ) : ℕ × ℕ :=
  (min e.1 e.2, max e.1 e.2)

private def PEquiv (E1 E2 : List (ℕ × ℕ)) : Prop :=
  (E1.map canonEdge).Perm (E2.map canonEdge)

private lemma balCount_map_canon (V : Finset ℕ) :
    ∀ (E : List (ℕ × ℕ)) (bal : ℕ → ℤ), balCount V (E.map canonEdge) bal = balCount V E bal
  | [], _ => rfl
  | (a, b) :: es, bal => by
      simp only [List.map_cons, canonEdge]
      by_cases h : a ≤ b
      · rw [min_eq_left h, max_eq_right h]
        simp only [balCount, balCount_map_canon]
      · have h' : b ≤ a := by omega
        rw [min_eq_right h', max_eq_left h', balCount_flip]
        simp only [balCount, balCount_map_canon]

private lemma balCount_pequiv {V : Finset ℕ} {E1 E2 : List (ℕ × ℕ)} (h : PEquiv E1 E2)
    (bal : ℕ → ℤ) : balCount V E1 bal = balCount V E2 bal := by
  rw [← balCount_map_canon V E1 bal, ← balCount_map_canon V E2 bal]
  exact balCount_perm h bal

private lemma pdeg_map_canon (E : List (ℕ × ℕ)) (v : ℕ) : pdeg (E.map canonEdge) v = pdeg E v := by
  induction E with
  | nil => rfl
  | cons e es ih =>
      rcases e with ⟨a, b⟩
      simp only [List.map_cons, pdeg_cons, ih, canonEdge]
      by_cases h : a ≤ b
      · rw [min_eq_left h, max_eq_right h]
      · have h' : b ≤ a := by omega
        rw [min_eq_right h', max_eq_left h']; omega

private lemma pdeg_pequiv {E1 E2 : List (ℕ × ℕ)} (h : PEquiv E1 E2) (v : ℕ) :
    pdeg E1 v = pdeg E2 v := by
  rw [← pdeg_map_canon E1 v, ← pdeg_map_canon E2 v]
  exact pdeg_perm h v

private lemma pmult_map_canon (E : List (ℕ × ℕ)) (u v : ℕ) :
    pmult (E.map canonEdge) u v = pmult E u v := by
  induction E with
  | nil => rfl
  | cons e es ih =>
      rcases e with ⟨a, b⟩
      simp only [List.map_cons, pmult_cons, ih, canonEdge]
      by_cases h : a ≤ b
      · rw [min_eq_left h, max_eq_right h]
      · have h' : b ≤ a := by omega
        rw [min_eq_right h', max_eq_left h']
        congr 1; exact if_congr (by tauto) rfl rfl

private lemma pmult_pequiv {E1 E2 : List (ℕ × ℕ)} (h : PEquiv E1 E2) (u v : ℕ) :
    pmult E1 u v = pmult E2 u v := by
  rw [← pmult_map_canon E1 u v, ← pmult_map_canon E2 u v]
  exact pmult_perm h u v

private lemma multiCount_pequiv {V : Finset ℕ} {E1 E2 : List (ℕ × ℕ)} (h : PEquiv E1 E2) (c : ℕ) :
    multiCount V E1 c = multiCount V E2 c := by
  unfold multiCount; congr 1; ext p; simp only [Finset.mem_filter, pmult_pequiv h]

private lemma deg2Count_pequiv {V : Finset ℕ} {E1 E2 : List (ℕ × ℕ)} (h : PEquiv E1 E2) :
    deg2Count V E1 = deg2Count V E2 := by
  unfold deg2Count; congr 1; ext v; simp only [Finset.mem_filter, pdeg_pequiv h]

private lemma ploops_pequiv {E1 E2 : List (ℕ × ℕ)} (h : PEquiv E1 E2) (v : ℕ) :
    ploops E1 v = ploops E2 v := by
  have hm : ∀ E : List (ℕ × ℕ), ploops (E.map canonEdge) v = ploops E v := by
    intro E; induction E with
    | nil => rfl
    | cons e es ih =>
        rcases e with ⟨a, b⟩
        unfold ploops at ih ⊢
        simp only [List.map_cons, List.countP_cons, canonEdge, ih]
        congr 1
        by_cases h' : a ≤ b
        · rw [min_eq_left h', max_eq_right h']
        · have h'' : b ≤ a := by omega
          rw [min_eq_right h'', max_eq_left h'']
          by_cases h1 : a = v <;> by_cases h2 : b = v <;> simp [h1, h2]
  rw [← hm E1, ← hm E2]
  exact h.countP_eq _

private lemma totalLoops_pequiv {E1 E2 : List (ℕ × ℕ)} (h : PEquiv E1 E2) :
    totalLoops E1 = totalLoops E2 := by
  have hm : ∀ E : List (ℕ × ℕ), totalLoops (E.map canonEdge) = totalLoops E := by
    intro E; induction E with
    | nil => rfl
    | cons e es ih =>
        rcases e with ⟨a, b⟩
        unfold totalLoops at ih ⊢
        simp only [List.map_cons, List.countP_cons, canonEdge, ih]
        congr 1
        by_cases h' : a ≤ b
        · rw [min_eq_left h', max_eq_right h']
        · have h'' : b ≤ a := by omega
          rw [min_eq_right h'', max_eq_left h'']
          by_cases h1 : a = b <;> simp [h1, eq_comm]
  rw [← hm E1, ← hm E2]
  exact h.countP_eq _

private lemma count_map_canon_eq_pmult {E : List (ℕ × ℕ)} {a b : ℕ} (hab : a < b) :
    (E.map canonEdge).count (a, b) = pmult E a b := by
  induction E with
  | nil => simp [pmult]
  | cons e es ih =>
      rcases e with ⟨x, y⟩
      simp only [List.map_cons, List.count_cons, pmult_cons, ih, canonEdge]
      congr 1
      by_cases h : x ≤ y
      · rw [min_eq_left h, max_eq_right h]
        have hiff : ((x, y) == (a, b)) = true ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
          simp only [beq_iff_eq, Prod.mk.injEq]; omega
        by_cases hc : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · rw [if_pos hc, hiff.mpr hc]; rfl
        · rw [if_neg hc]
          have hbf : ((x, y) == (a, b)) = false := Bool.eq_false_iff.mpr fun ht => hc (hiff.mp ht)
          rw [hbf]; rfl
      · have h' : y ≤ x := by omega
        rw [min_eq_right h', max_eq_left h']
        have hiff : ((y, x) == (a, b)) = true ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
          simp only [beq_iff_eq, Prod.mk.injEq]; omega
        by_cases hc : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · rw [if_pos hc, hiff.mpr hc]; rfl
        · rw [if_neg hc]
          have hbf : ((y, x) == (a, b)) = false := Bool.eq_false_iff.mpr fun ht => hc (hiff.mp ht)
          rw [hbf]; rfl

private lemma pequiv_of_loopless_pmult {E1 E2 : List (ℕ × ℕ)}
    (hL1 : Loopless E1) (hL2 : Loopless E2)
    (hm : ∀ a b : ℕ, a < b → pmult E1 a b = pmult E2 a b) : PEquiv E1 E2 := by
  unfold PEquiv
  rw [List.perm_iff_count]
  intro ⟨a, b⟩
  by_cases hab : a < b
  · rw [count_map_canon_eq_pmult hab, count_map_canon_eq_pmult hab, hm a b hab]
  · have h0 : ∀ E : List (ℕ × ℕ), Loopless E → (E.map canonEdge).count (a, b) = 0 := by
      intro E hL
      rw [List.count_eq_zero]
      intro hmem
      rcases List.mem_map.mp hmem with ⟨e, he, hceq⟩
      have hne : e.1 ≠ e.2 := hL e he
      dsimp [canonEdge] at hceq
      have hlt : min e.1 e.2 < max e.1 e.2 := by omega
      have ha : min e.1 e.2 = a := congrArg Prod.fst hceq
      have hb : max e.1 e.2 = b := congrArg Prod.snd hceq
      omega
    rw [h0 E1 hL1, h0 E2 hL2]

private lemma extract_incident {V : Finset ℕ} {E : List (ℕ × ℕ)} (hV : ValidP V E)
    {u : ℕ} (hno : ploops E u = 0) :
    ∃ (ns : List ℕ) (E' : List (ℕ × ℕ)),
      PEquiv E (ns.map (fun w => (u, w)) ++ E') ∧
      ns.length = pdeg E u ∧
      (∀ w ∈ ns, w ∈ V.erase u) ∧
      (∀ e ∈ E', e.1 ≠ u ∧ e.2 ≠ u) ∧
      ValidP (V.erase u) E' ∧
      (Loopless E → Loopless E') := by
  induction E with
  | nil =>
      exact ⟨[], [], List.Perm.refl _, rfl, by simp, by simp, by simp [ValidP], fun _ => by simp [Loopless]⟩
  | cons e es ih =>
      rcases e with ⟨a, b⟩
      have hab : a ∈ V ∧ b ∈ V := hV (a, b) List.mem_cons_self
      have hes : ValidP V es := fun e' he' => hV e' (List.mem_cons_of_mem _ he')
      have hlp : ¬ (a = u ∧ b = u) ∧ ploops es u = 0 := by
        unfold ploops at hno ⊢
        rw [List.countP_cons] at hno
        by_cases ha : a = u <;> by_cases hb : b = u <;> simp [ha, hb] at hno ⊢ <;> exact hno
      obtain ⟨ns, E', hperm, hlen, hnsV, hnotu, hVE', hLE'⟩ := ih hes hlp.2
      by_cases hau : a = u
      · subst hau
        have hbu : b ≠ a := fun h => hlp.1 ⟨rfl, h⟩
        refine ⟨b :: ns, E', ?_, ?_, ?_, hnotu, hVE', fun hL => hLE' (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))⟩
        · unfold PEquiv at hperm ⊢
          simpa only [List.map_cons, List.cons_append] using hperm.cons (canonEdge (a, b))
        · simp [pdeg_cons, hbu, hlen]; omega
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
          · exact Finset.mem_erase.mpr ⟨hbu, hab.2⟩
          · exact hnsV w hw'
      · by_cases hbu : b = u
        · subst hbu
          refine ⟨a :: ns, E', ?_, ?_, ?_, hnotu, hVE', fun hL => hLE' (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))⟩
          · unfold PEquiv at hperm ⊢
            have hce : canonEdge (a, b) = canonEdge (b, a) := by
              unfold canonEdge; simp only [min_comm, max_comm]
            simpa only [List.map_cons, List.cons_append, hce] using hperm.cons (canonEdge (b, a))
          · simp [pdeg_cons, hau, hlen]; omega
          · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
            · exact Finset.mem_erase.mpr ⟨hau, hab.1⟩
            · exact hnsV w hw'
        · refine ⟨ns, (a, b) :: E', ?_, ?_, hnsV, ?_, ?_, ?_⟩
          · unfold PEquiv at hperm ⊢
            rw [List.map_append] at hperm
            simp only [List.map_append, List.map_cons]
            exact (hperm.cons (canonEdge (a, b))).trans (List.perm_middle.symm)
          · simp [pdeg_cons, hau, hbu, hlen]
          · intro e' he'; rcases List.mem_cons.mp he' with rfl | he''
            · exact ⟨hau, hbu⟩
            · exact hnotu e' he''
          · intro e' he'; rcases List.mem_cons.mp he' with rfl | he''
            · exact ⟨Finset.mem_erase.mpr ⟨hau, hab.1⟩, Finset.mem_erase.mpr ⟨hbu, hab.2⟩⟩
            · exact hVE' e' he''
          · intro hL e' he'; rcases List.mem_cons.mp he' with rfl | he''
            · exact hL (a, b) List.mem_cons_self
            · exact hLE' (fun x hx => hL x (List.mem_cons_of_mem _ hx)) e' he''

private lemma extract_component {V S : Finset ℕ} {E : List (ℕ × ℕ)} (_hS : S ⊆ V)
    (hV : ValidP V E) (hiso : ∀ e ∈ E, (e.1 ∈ S ∧ e.2 ∈ S) ∨ (e.1 ∉ S ∧ e.2 ∉ S)) :
    ∃ (ES ER : List (ℕ × ℕ)),
      PEquiv E (ES ++ ER) ∧ ValidP S ES ∧ ValidP (V \ S) ER ∧
      (Loopless E → Loopless ES ∧ Loopless ER) := by
  let ES := E.filter fun e => decide (e.1 ∈ S)
  let ER := E.filter fun e => !decide (e.1 ∈ S)
  have hperm : E.Perm (ES ++ ER) := by
    have hgen : ∀ L : List (ℕ × ℕ),
        L.Perm (L.filter (fun e => decide (e.1 ∈ S)) ++ L.filter (fun e => !decide (e.1 ∈ S))) := by
      intro L
      induction L with
      | nil => exact List.Perm.refl _
      | cons e es ih =>
          by_cases h : e.1 ∈ S
          · simp only [List.filter_cons, decide_eq_true_eq.mpr h, Bool.not_true]
            exact ih.cons e
          · simp only [List.filter_cons, decide_eq_false h, Bool.not_false]
            exact (ih.cons e).trans List.perm_middle.symm
    exact hgen E
  refine ⟨ES, ER, hperm.map canonEdge, ?_, ?_, ?_⟩
  · intro e he
    simp only [ES, List.mem_filter, decide_eq_true_eq] at he
    rcases hiso e he.1 with h | h
    · exact h
    · exact absurd he.2 h.1
  · intro e he
    simp only [ER, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
    have ⟨h1, h2⟩ := hV e he.1
    rcases hiso e he.1 with h | h
    · exact absurd h.1 he.2
    · exact ⟨Finset.mem_sdiff.mpr ⟨h1, h.1⟩, Finset.mem_sdiff.mpr ⟨h2, h.2⟩⟩
  · intro hL
    exact ⟨fun e he => hL e (List.mem_filter.mp he).1, fun e he => hL e (List.mem_filter.mp he).1⟩

-- Helper: if for every v ∈ S, ∑ w ∈ S.erase v, pmult E v w = pdeg E v, then S is isolated!
private lemma isolated_of_internal_deg {V S : Finset ℕ} {E : List (ℕ × ℕ)}
    (hS : S ⊆ V) (hV : ValidP V E) (hL : Loopless E)
    (hdeg : ∀ v ∈ S, ∑ w ∈ S.erase v, pmult E v w = pdeg E v) :
    ∀ e ∈ E, (e.1 ∈ S ∧ e.2 ∈ S) ∨ (e.1 ∉ S ∧ e.2 ∉ S) := by
  have hno_cross : ∀ v ∈ S, ∀ w ∈ V \ S, pmult E v w = 0 := by
    intro v hv w hw
    have hsum_all := sum_pmult_add_two_ploops hV (hS hv)
    have hlp0 : ploops E v = 0 := by
      unfold ploops; rw [List.countP_eq_zero]
      intro e he; simp only [decide_eq_true_eq, not_and]; intro h1 h2; exact hL e he (h1.trans h2.symm)
    rw [hlp0, mul_zero, add_zero] at hsum_all
    have hsub : S.erase v ⊆ V.erase v := Finset.erase_subset_erase v hS
    have hsplit := Finset.sum_sdiff hsub (f := fun u => pmult E v u)
    rw [hdeg v hv, hsum_all] at hsplit
    have hrest0 : ∑ u ∈ (V.erase v) \ (S.erase v), pmult E v u = 0 := by omega
    have hw_mem : w ∈ (V.erase v) \ (S.erase v) := by
      rw [Finset.mem_sdiff] at hw ⊢
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨⟨fun h => hw.2 (h ▸ hv), hw.1⟩, fun h => hw.2 h.2⟩
    exact Finset.sum_eq_zero_iff.mp hrest0 w hw_mem
  intro e he
  have ⟨h1, h2⟩ := hV e he
  by_cases h1S : e.1 ∈ S
  · left; refine ⟨h1S, ?_⟩
    by_contra h2S
    have h0 := hno_cross e.1 h1S e.2 (Finset.mem_sdiff.mpr ⟨h2, h2S⟩)
    have hpos : 0 < pmult E e.1 e.2 := by
      unfold pmult; rw [List.countP_pos_iff]
      exact ⟨e, he, by simp⟩
    omega
  · right; refine ⟨h1S, ?_⟩
    intro h2S
    have h0 := hno_cross e.2 h2S e.1 (Finset.mem_sdiff.mpr ⟨h1, h1S⟩)
    have hpos : 0 < pmult E e.2 e.1 := by
      unfold pmult; rw [List.countP_pos_iff]
      exact ⟨e, he, by simp⟩
    omega

-- Helper: peel off an isolated component S where balCount S ES 0 ≤ pot (S.card, m2_S, m3_S, m4_S, k_S)
private lemma peel_component {V S : Finset ℕ} {E : List (ℕ × ℕ)}
    (hS : S ⊆ V) (hV : ValidP V E) (hL : Loopless E) (hD : Deg24 V E)
    (hiso : ∀ e ∈ E, (e.1 ∈ S ∧ e.2 ∈ S) ∨ (e.1 ∉ S ∧ e.2 ∉ S))
    (hS_bound : ∀ ES : List (ℕ × ℕ), ValidP S ES → Loopless ES →
      (∀ u v, u ∈ S → v ∈ S → pmult ES u v = pmult E u v) →
      (∀ v ∈ S, pdeg ES v = pdeg E v) →
      (balCount S ES (fun _ => 0) : ℝ) ≤
        pot (S.card) (multiCount S ES 2) (multiCount S ES 3) (multiCount S ES 4) (deg2Count S ES))
    (hR_bound : ∀ ER : List (ℕ × ℕ), ValidP (V \ S) ER → Loopless ER → Deg24 (V \ S) ER →
      (balCount (V \ S) ER (fun _ => 0) : ℝ) ≤
        pot ((V \ S).card) (multiCount (V \ S) ER 2) (multiCount (V \ S) ER 3)
          (multiCount (V \ S) ER 4) (deg2Count (V \ S) ER)) :
    (balCount V E (fun _ => 0) : ℝ) ≤
      pot (V.card) (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
  obtain ⟨ES, ER, hpeq, hVS, hVR, hLL⟩ := extract_component hS hV hiso
  obtain ⟨hLS, hLR⟩ := hLL hL
  have hdisj : Disjoint S (V \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ (V \ S) = V := Finset.union_sdiff_of_subset hS
  have hbal : balCount V E (fun _ => 0) =
      balCount S ES (fun _ => 0) * balCount (V \ S) ER (fun _ => 0) := by
    rw [balCount_pequiv hpeq]
    conv_lhs => rw [← hunion]
    exact balCount_append hdisj ES ER hVS hVR (fun _ => 0)
  have hcard : (V.card : ℤ) = (S.card : ℤ) + ((V \ S).card : ℤ) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this; exact_mod_cast this
  have hm_eq : ∀ c : ℕ, 1 ≤ c →
      (multiCount V E c : ℤ) = (multiCount S ES c : ℤ) + (multiCount (V \ S) ER c : ℤ) := by
    intro c hc
    rw [multiCount_pequiv hpeq]
    conv_lhs => rw [← hunion]
    rw [multiCount_disjoint_union hdisj hVS hVR hc]
    push_cast; rfl
  have hk_eq : (deg2Count V E : ℤ) = (deg2Count S ES : ℤ) + (deg2Count (V \ S) ER : ℤ) := by
    rw [deg2Count_pequiv hpeq]
    conv_lhs => rw [← hunion]
    rw [deg2Count_disjoint_union hdisj hVS hVR]
    push_cast; rfl
  have hdegR : ∀ v ∈ V \ S, pdeg ER v = pdeg E v := by
    intro v hv
    rw [pdeg_pequiv hpeq, pdeg_append]
    have hS0 : pdeg ES v = 0 := by
      unfold pdeg; rw [List.sum_eq_zero_iff]
      intro x hx; rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      have ⟨h1, h2⟩ := hVS e he
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      simp [show e.1 ≠ v from fun h => hvS (h ▸ h1), show e.2 ≠ v from fun h => hvS (h ▸ h2)]
    omega
  have hdegS : ∀ v ∈ S, pdeg ES v = pdeg E v := by
    intro v hv
    rw [pdeg_pequiv hpeq, pdeg_append]
    have hR0 : pdeg ER v = 0 := by
      unfold pdeg; rw [List.sum_eq_zero_iff]
      intro x hx; rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      have ⟨h1, h2⟩ := hVR e he
      have hvR : v ∉ V \ S := Finset.disjoint_left.mp hdisj hv
      simp [show e.1 ≠ v from fun h => hvR (h ▸ h1), show e.2 ≠ v from fun h => hvR (h ▸ h2)]
    omega
  have hmultS : ∀ u v, u ∈ S → v ∈ S → pmult ES u v = pmult E u v := by
    intro u v hu _
    rw [pmult_pequiv hpeq, pmult_append]
    have hR0 : pmult ER u v = 0 := by
      unfold pmult; rw [List.countP_eq_zero]
      intro e he
      have ⟨h1, h2⟩ := hVR e he
      have huR : u ∉ V \ S := Finset.disjoint_left.mp hdisj hu
      simp only [decide_eq_true_eq, not_or, not_and]
      exact ⟨fun h _ => huR (h ▸ h1), fun _ h => huR (h ▸ h2)⟩
    omega
  have hDR : Deg24 (V \ S) ER := fun v hv => by
    rw [hdegR v hv]; exact hD v (Finset.mem_sdiff.mp hv).1
  have h1 := hS_bound ES hVS hLS hmultS hdegS
  have h2 := hR_bound ER hVR hLR hDR
  rw [hbal, Nat.cast_mul, hcard, hm_eq 2 (by omega), hm_eq 3 (by omega), hm_eq 4 (by omega),
    hk_eq, pot_add]
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (pot_pos _ _ _ _ _).le

/-! ### Base-Graph Evaluators & `deg2Count` / `pmult` Helpers -/

private lemma pmult_zero_of_not_mem {V : Finset ℕ} {E : List (ℕ × ℕ)} (hV : ValidP V E)
    {a b : ℕ} (h : a ∉ V ∨ b ∉ V) : pmult E a b = 0 := by
  unfold pmult; rw [List.countP_eq_zero]
  intro e he
  have ⟨h1, h2⟩ := hV e he
  simp only [decide_eq_true_eq, not_or, not_and]
  rcases h with ha | hb
  · exact ⟨fun h' _ => ha (h' ▸ h1), fun _ h' => ha (h' ▸ h2)⟩
  · exact ⟨fun _ h' => hb (h' ▸ h2), fun h' _ => hb (h' ▸ h1)⟩

private lemma eval_K2_4 {u v : ℕ} (huv : u ≠ v) {ES : List (ℕ × ℕ)}
    (hV : ValidP {u, v} ES) (hL : Loopless ES) (hm : pmult ES u v = 4) :
    balCount {u, v} ES (fun _ => 0) = 6 := by
  let φ : ℕ → ℕ := fun i => if i = 0 then u else v
  have hinj : Set.InjOn φ (({0, 1} : Finset ℕ) : Set ℕ) := by
    intro a ha b hb h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [φ, huv, huv.symm] at h ⊢
  have himg : ({0, 1} : Finset ℕ).image φ = {u, v} := by
    ext x; simp [φ]
  let E0 : List (ℕ × ℕ) := [(0, 1), (0, 1), (0, 1), (0, 1)]
  let Em := E0.map fun e => (φ e.1, φ e.2)
  have hpeq : PEquiv ES Em := by
    apply pequiv_of_loopless_pmult hL
    · intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨p, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [φ, huv]
    · intro a b hab
      by_cases ha : a ∈ ({u, v} : Finset ℕ)
      · by_cases hb : b ∈ ({u, v} : Finset ℕ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · omega
          · rw [hm]; simp [Em, E0, φ, pmult, huv]
          · rw [pmult_comm, hm]; simp [Em, E0, φ, pmult, huv.symm]
          · omega
        · rw [pmult_zero_of_not_mem hV (Or.inr hb)]
          have hVm : ValidP {u, v} Em := by
            intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with ⟨p, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [φ]
          rw [pmult_zero_of_not_mem hVm (Or.inr hb)]
      · rw [pmult_zero_of_not_mem hV (Or.inl ha)]
        have hVm : ValidP {u, v} Em := by
          intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with ⟨p, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [φ]
        rw [pmult_zero_of_not_mem hVm (Or.inl ha)]
  rw [balCount_pequiv hpeq, ← himg, balCount_map hinj E0 (by intro e he; simp [E0] at he; rcases he with rfl; simp)]
  exact balCount_K2_4

private lemma eval_K2_2 {u v : ℕ} (huv : u ≠ v) {ES : List (ℕ × ℕ)}
    (hV : ValidP {u, v} ES) (hL : Loopless ES) (hm : pmult ES u v = 2) :
    balCount {u, v} ES (fun _ => 0) = 2 := by
  let φ : ℕ → ℕ := fun i => if i = 0 then u else v
  have hinj : Set.InjOn φ (({0, 1} : Finset ℕ) : Set ℕ) := by
    intro a ha b hb h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [φ, huv, huv.symm] at h ⊢
  have himg : ({0, 1} : Finset ℕ).image φ = {u, v} := by ext x; simp [φ]
  let E0 : List (ℕ × ℕ) := [(0, 1), (0, 1)]
  let Em := E0.map fun e => (φ e.1, φ e.2)
  have hVm : ValidP {u, v} Em := by
    intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨p, rfl | rfl, rfl⟩ <;> simp [φ]
  have hpeq : PEquiv ES Em := by
    apply pequiv_of_loopless_pmult hL
    · intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨p, rfl | rfl, rfl⟩ <;> simp [φ, huv]
    · intro a b hab
      by_cases ha : a ∈ ({u, v} : Finset ℕ)
      · by_cases hb : b ∈ ({u, v} : Finset ℕ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · omega
          · rw [hm]; simp [Em, E0, φ, pmult, huv]
          · rw [pmult_comm, hm]; simp [Em, E0, φ, pmult, huv.symm]
          · omega
        · rw [pmult_zero_of_not_mem hV (Or.inr hb), pmult_zero_of_not_mem hVm (Or.inr hb)]
      · rw [pmult_zero_of_not_mem hV (Or.inl ha), pmult_zero_of_not_mem hVm (Or.inl ha)]
  rw [balCount_pequiv hpeq, ← himg, balCount_map hinj E0 (by intro e he; simp [E0] at he; rcases he with rfl; simp)]
  exact balCount_K2_2

private lemma eval_K3_2 {u v a : ℕ} (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a) {ES : List (ℕ × ℕ)}
    (hV : ValidP {u, v, a} ES) (hL : Loopless ES)
    (hm1 : pmult ES u v = 2) (hm2 : pmult ES v a = 2) (hm3 : pmult ES u a = 2) :
    balCount {u, v, a} ES (fun _ => 0) = 10 := by
  let φ : ℕ → ℕ := fun i => if i = 0 then u else if i = 1 then v else a
  have hinj : Set.InjOn φ (({0, 1, 2} : Finset ℕ) : Set ℕ) := by
    intro x hx y hy h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [φ, huv, huv.symm, hua, hua.symm, hva, hva.symm] at h ⊢
  have himg : ({0, 1, 2} : Finset ℕ).image φ = {u, v, a} := by ext x; simp [φ]
  let E0 : List (ℕ × ℕ) := [(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)]
  let Em := E0.map fun e => (φ e.1, φ e.2)
  have hVm : ValidP {u, v, a} Em := by
    intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp [φ]
  have hm1' : pmult ES v u = 2 := (pmult_comm ES v u).trans hm1
  have hm2' : pmult ES a v = 2 := (pmult_comm ES a v).trans hm2
  have hm3' : pmult ES a u = 2 := (pmult_comm ES a u).trans hm3
  have hpeq : PEquiv ES Em := by
    apply pequiv_of_loopless_pmult hL
    · intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
        simp [φ, huv, hva, hua.symm]
    · intro x y hxy
      by_cases hx : x ∈ ({u, v, a} : Finset ℕ)
      · by_cases hy : y ∈ ({u, v, a} : Finset ℕ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
          all_goals
            first
            | omega
            | (simp only [hm1, hm1', hm2, hm2', hm3, hm3']
               simp [Em, E0, φ, pmult, huv, huv.symm, hua, hua.symm, hva, hva.symm])
        · rw [pmult_zero_of_not_mem hV (Or.inr hy), pmult_zero_of_not_mem hVm (Or.inr hy)]
      · rw [pmult_zero_of_not_mem hV (Or.inl hx), pmult_zero_of_not_mem hVm (Or.inl hx)]
  rw [balCount_pequiv hpeq, ← himg, balCount_map hinj E0 (by intro e he; simp [E0] at he; rcases he with rfl | rfl | rfl <;> simp)]
  exact balCount_K3_2

private lemma eval_B6 {u v a b : ℕ}
    (huv : u ≠ v) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    {ES : List (ℕ × ℕ)} (hV : ValidP {u, v, a, b} ES) (hL : Loopless ES)
    (hm_uv : pmult ES u v = 2) (hm_ab : pmult ES a b = 2)
    (hm_ua : pmult ES u a = 1) (hm_ub : pmult ES u b = 1)
    (hm_va : pmult ES v a = 1) (hm_vb : pmult ES v b = 1) :
    balCount {u, v, a, b} ES (fun _ => 0) = 16 := by
  let φ : ℕ → ℕ := fun i => if i = 0 then u else if i = 1 then v else if i = 2 then a else b
  have hinj : Set.InjOn φ (({0, 1, 2, 3} : Finset ℕ) : Set ℕ) := by
    intro x hx y hy h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [φ, huv, huv.symm, hua, hua.symm, hub, hub.symm, hva, hva.symm, hvb, hvb.symm, hab, hab.symm] at h ⊢
  have himg : ({0, 1, 2, 3} : Finset ℕ).image φ = {u, v, a, b} := by
    ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [φ]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
  let E0 : List (ℕ × ℕ) := [(0, 1), (0, 1), (2, 3), (2, 3), (0, 2), (0, 3), (1, 2), (1, 3)]
  let Em := E0.map fun e => (φ e.1, φ e.2)
  have hVm : ValidP {u, v, a, b} Em := by
    intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp [φ]
  have hm_vu : pmult ES v u = 2 := (pmult_comm ES v u).trans hm_uv
  have hm_ba : pmult ES b a = 2 := (pmult_comm ES b a).trans hm_ab
  have hm_au : pmult ES a u = 1 := (pmult_comm ES a u).trans hm_ua
  have hm_bu : pmult ES b u = 1 := (pmult_comm ES b u).trans hm_ub
  have hm_av : pmult ES a v = 1 := (pmult_comm ES a v).trans hm_va
  have hm_bv : pmult ES b v = 1 := (pmult_comm ES b v).trans hm_vb
  have hpeq : PEquiv ES Em := by
    apply pequiv_of_loopless_pmult hL
    · intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
        simp [φ, huv, hab, hua, hub, hva, hvb]
    · intro x y hxy
      by_cases hx : x ∈ ({u, v, a, b} : Finset ℕ)
      · by_cases hy : y ∈ ({u, v, a, b} : Finset ℕ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
            rw [hx, hy] at hxy ⊢
          all_goals
            first
            | omega
            | (simp only [hm_uv, hm_vu, hm_ab, hm_ba, hm_ua, hm_au, hm_ub, hm_bu,
                hm_va, hm_av, hm_vb, hm_bv]
               simp [Em, E0, φ, pmult, huv, huv.symm, hua, hua.symm, hub, hub.symm,
                hva, hva.symm, hvb, hvb.symm, hab, hab.symm])
        · rw [pmult_zero_of_not_mem hV (Or.inr hy), pmult_zero_of_not_mem hVm (Or.inr hy)]
      · rw [pmult_zero_of_not_mem hV (Or.inl hx), pmult_zero_of_not_mem hVm (Or.inl hx)]
  rw [balCount_pequiv hpeq, ← himg, balCount_map hinj E0 (by
    intro e he; simp [E0] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
  exact balCount_B6

private lemma eval_K5 {v0 v1 v2 v3 v4 : ℕ}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    {ES : List (ℕ × ℕ)} (hV : ValidP {v0, v1, v2, v3, v4} ES) (hL : Loopless ES)
    (hall : ∀ x ∈ ({v0, v1, v2, v3, v4} : Finset ℕ), ∀ y ∈ ({v0, v1, v2, v3, v4} : Finset ℕ),
      x ≠ y → pmult ES x y = 1) :
    balCount {v0, v1, v2, v3, v4} ES (fun _ => 0) = 24 := by
  let φ : ℕ → ℕ := fun i =>
    if i = 0 then v0 else if i = 1 then v1 else if i = 2 then v2 else if i = 3 then v3 else v4
  have hinj : Set.InjOn φ (({0, 1, 2, 3, 4} : Finset ℕ) : Set ℕ) := by
    intro x hx y hy h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      simp [φ, h01, h01.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm,
        h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm, h34, h34.symm] at h ⊢
  have himg : ({0, 1, 2, 3, 4} : Finset ℕ).image φ = {v0, v1, v2, v3, v4} := by
    ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp [φ]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
  let E0 : List (ℕ × ℕ) :=
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  let Em := E0.map fun e => (φ e.1, φ e.2)
  have hVm : ValidP {v0, v1, v2, v3, v4} Em := by
    intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp [φ]
  have hpeq : PEquiv ES Em := by
    apply pequiv_of_loopless_pmult hL
    · intro e he; simp only [Em, E0, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
        simp [φ, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
    · intro x y hxy
      by_cases hx : x ∈ ({v0, v1, v2, v3, v4} : Finset ℕ)
      · by_cases hy : y ∈ ({v0, v1, v2, v3, v4} : Finset ℕ)
        · rw [hall x hx y hy (by omega)]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
          all_goals
            first
            | omega
            | simp [Em, E0, φ, pmult, h01, h01.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm,
                h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm, h34, h34.symm]
        · rw [pmult_zero_of_not_mem hV (Or.inr hy), pmult_zero_of_not_mem hVm (Or.inr hy)]
      · rw [pmult_zero_of_not_mem hV (Or.inl hx), pmult_zero_of_not_mem hVm (Or.inl hx)]
  rw [balCount_pequiv hpeq, ← himg, balCount_map hinj E0 (by
    intro e he; simp [E0] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
  exact balCount_K5

private lemma deg2Count_erase_same {V : Finset ℕ} {E E' : List (ℕ × ℕ)} {u : ℕ} (hu : u ∈ V)
    (hsame : ∀ v ∈ V.erase u, pdeg E' v = pdeg E v) :
    deg2Count V E = deg2Count (V.erase u) E' + (if pdeg E u = 2 then 1 else 0) := by
  unfold deg2Count
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ hu, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hsame v hv]

private lemma deg2Count_change_one {V : Finset ℕ} {E E' : List (ℕ × ℕ)} {a : ℕ} (ha : a ∈ V)
    (hsame : ∀ v ∈ V.erase a, pdeg E' v = pdeg E v) :
    deg2Count V E' + (if pdeg E a = 2 then 1 else 0) =
      deg2Count V E + (if pdeg E' a = 2 then 1 else 0) := by
  unfold deg2Count
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ ha,
      ← Finset.add_sum_erase _ _ ha]
  have hs : ∑ v ∈ V.erase a, (if pdeg E' v = 2 then 1 else 0) =
      ∑ v ∈ V.erase a, (if pdeg E v = 2 then 1 else 0) :=
    Finset.sum_congr rfl fun v hv => by rw [hsame v hv]
  rw [hs]; omega

private lemma pmult_le_of_multiCount_zero {V : Finset ℕ} {E : List (ℕ × ℕ)}
    {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hm3 : multiCount V E 3 = 0) (hm4 : multiCount V E 4 = 0) (hd : pdeg E u ≤ 4) :
    pmult E u v ≤ 2 := by
  have hle4 : pmult E u v ≤ 4 := (pmult_le_pdeg huv).trans hd
  have hne : ∀ c : ℕ, multiCount V E c = 0 → pmult E u v ≠ c := by
    intro c hc heq
    let p : ℕ × ℕ := (min u v, max u v)
    have hp : p ∈ (pairSet V).filter fun q => pmult E q.1 q.2 = c := by
      simp only [Finset.mem_filter, pairSet, Finset.mem_product, p]
      rcases lt_or_gt_of_ne huv with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, hu, hv, h, heq]
      · simp [min_eq_right h.le, max_eq_left h.le, hu, hv, h, pmult_comm, heq]
    have hpos : 0 < multiCount V E c := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  have h3 := hne 3 hm3
  have h4 := hne 4 hm4
  omega

private lemma pmult_le_one_of_multiCount_zero {V : Finset ℕ} {E : List (ℕ × ℕ)}
    {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hm2 : multiCount V E 2 = 0) (hm3 : multiCount V E 3 = 0) (hm4 : multiCount V E 4 = 0)
    (hd : pdeg E u ≤ 4) :
    pmult E u v ≤ 1 := by
  have hle2 := pmult_le_of_multiCount_zero hu hv huv hm3 hm4 hd
  have hne2 : pmult E u v ≠ 2 := by
    intro heq
    let p : ℕ × ℕ := (min u v, max u v)
    have hp : p ∈ (pairSet V).filter fun q => pmult E q.1 q.2 = 2 := by
      simp only [Finset.mem_filter, pairSet, Finset.mem_product, p]
      rcases lt_or_gt_of_ne huv with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, hu, hv, h, heq]
      · simp [min_eq_right h.le, max_eq_left h.le, hu, hv, h, pmult_comm, heq]
    have hpos : 0 < multiCount V E 2 := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  omega

private lemma ploops_zero_of_loopless {E : List (ℕ × ℕ)} (hL : Loopless E) (v : ℕ) :
    ploops E v = 0 := by
  unfold ploops; rw [List.countP_eq_zero]
  intro e he; simp only [decide_eq_true_eq, not_and]
  intro h1 h2; exact hL e he (h1.trans h2.symm)

/-! ### Section 3: Main Loopless Multigraph Theorem (`multigraph_bound`) -/

private lemma pmult_map_incident {u v : ℕ} (huv : u ≠ v) (ns : List ℕ)
    {E' : List (ℕ × ℕ)} (hnot : ∀ e ∈ E', e.1 ≠ u ∧ e.2 ≠ u) :
    pmult (ns.map (fun w => (u, w)) ++ E') u v = ns.count v := by
  rw [pmult_append]
  have hE' : pmult E' u v = 0 := by
    unfold pmult; rw [List.countP_eq_zero]
    intro e he; have ⟨h1, h2⟩ := hnot e he; simp [h1, h2]
  rw [hE', add_zero]
  induction ns with
  | nil => simp [pmult]
  | cons w ws ih =>
      simp only [List.map_cons, pmult_cons, List.count_cons, ih]
      by_cases hwv : w = v
      · simp [hwv, huv]
      · simp [hwv, huv]

private lemma list_perm_4_count_3 {ns : List ℕ} {v : ℕ} (hlen : ns.length = 4) (hc : ns.count v = 3) :
    ∃ x : ℕ, x ≠ v ∧ ns.Perm [v, v, v, x] := by
  match ns with
  | [a, b, c, d] =>
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at hc
      by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases hc' : c = v <;> by_cases hd : d = v
      all_goals
        simp only [ha, hb, hc', hd, ↓reduceIte] at hc
        try omega
      · rw [ha, hb, hc']; exact ⟨d, hd, List.Perm.refl _⟩
      · rw [ha, hb, hd]; exact ⟨c, hc', List.Perm.cons v (List.Perm.cons v (List.Perm.swap v c []))⟩
      · rw [ha, hc', hd]
        exact ⟨b, hb, List.Perm.cons v (List.Perm.trans (List.Perm.swap v b [v]) (List.Perm.cons v (List.Perm.swap v b [])))⟩
      · rw [hb, hc', hd]
        exact ⟨a, ha, List.Perm.trans (List.Perm.swap v a [v, v])
          (List.Perm.cons v (List.Perm.trans (List.Perm.swap v a [v])
            (List.Perm.cons v (List.Perm.swap v a []))))⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

private lemma list_perm_4_count_2 {ns : List ℕ} {v : ℕ} (hlen : ns.length = 4) (hc : ns.count v = 2) :
    ∃ a b : ℕ, a ≠ v ∧ b ≠ v ∧ ns.Perm [v, v, a, b] := by
  match ns with
  | [x1, x2, x3, x4] =>
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at hc
      by_cases h1 : x1 = v <;> by_cases h2 : x2 = v <;> by_cases h3 : x3 = v <;> by_cases h4 : x4 = v
      all_goals
        simp only [h1, h2, h3, h4, ↓reduceIte] at hc
        try omega
      · rw [h1, h2]; exact ⟨x3, x4, h3, h4, List.Perm.refl _⟩
      · rw [h1, h3]
        exact ⟨x2, x4, h2, h4, List.Perm.cons v (List.Perm.swap v x2 [x4])⟩
      · rw [h1, h4]
        exact ⟨x2, x3, h2, h3, List.Perm.cons v (List.Perm.trans
          (List.Perm.cons x2 (List.Perm.swap v x3 [])) (List.Perm.swap v x2 [x3]))⟩
      · rw [h2, h3]
        exact ⟨x1, x4, h1, h4, List.Perm.trans (List.Perm.swap v x1 [v, x4])
          (List.Perm.cons v (List.Perm.swap v x1 [x4]))⟩
      · rw [h2, h4]
        exact ⟨x1, x3, h1, h3, List.Perm.trans (List.Perm.swap v x1 [x3, v])
          (List.Perm.cons v (List.Perm.trans (List.Perm.cons x1 (List.Perm.swap v x3 []))
            (List.Perm.swap v x1 [x3])))⟩
      · rw [h3, h4]
        exact ⟨x1, x2, h1, h2, List.Perm.trans (List.Perm.cons x1 (List.Perm.swap v x2 [v]))
          (List.Perm.trans (List.Perm.swap v x1 [x2, v])
            (List.Perm.cons v (List.Perm.trans (List.Perm.cons x1 (List.Perm.swap v x2 []))
              (List.Perm.swap v x1 [x2]))))⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

private lemma multigraph_case_m4 {V : Finset ℕ} {E : List (ℕ × ℕ)}
    (hV : ValidP V E) (hL : Loopless E) (hD : Deg24 V E)
    (hm4 : 0 < multiCount V E 4)
    (ih : ∀ (V' : Finset ℕ) (E' : List (ℕ × ℕ)), V'.card < V.card →
      ValidP V' E' → Loopless E' → Deg24 V' E' →
      (balCount V' E' (fun _ => 0) : ℝ) ≤
        pot V'.card (multiCount V' E' 2) (multiCount V' E' 3) (multiCount V' E' 4) (deg2Count V' E')) :
    (balCount V E (fun _ => 0) : ℝ) ≤
      pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
  obtain ⟨⟨u, v⟩, hp⟩ := Finset.card_pos.mp hm4
  simp only [Finset.mem_filter, pairSet, Finset.mem_product] at hp
  obtain ⟨⟨⟨huV, hvV⟩, huv_lt⟩, hmuv⟩ := hp
  have huv : u ≠ v := by omega
  have hdu4 : pdeg E u = 4 := by
    have hle := pmult_le_pdeg (E := E) huv
    rcases hD u huV with h | h <;> omega
  have hdv4 : pdeg E v = 4 := by
    have hle := pmult_le_pdeg (E := E) huv.symm
    rw [pmult_comm] at hle
    rcases hD v hvV with h | h <;> omega
  let S : Finset ℕ := {u, v}
  have hS : S ⊆ V := by intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hiso := isolated_of_internal_deg hS hV hL (by
    intro w hw; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw <;> rw [hw]
    · have : S.erase u = {v} := by
        ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩; exact absurd rfl h1; rfl
        · rintro rfl; exact ⟨huv.symm, Or.inr rfl⟩
      rw [this, Finset.sum_singleton, hmuv, hdu4]
    · have : S.erase v = {u} := by
        ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩; rfl; exact absurd rfl h1
        · rintro rfl; exact ⟨huv, Or.inl rfl⟩
      rw [this, Finset.sum_singleton, pmult_comm, hmuv, hdv4])
  refine peel_component hS hV hL hD hiso ?_ ?_
  · intro ES hVS hLS hmultS hdegS
    have hmES : pmult ES u v = 4 := by rw [hmultS u v (by simp [S]) (by simp [S]), hmuv]
    have hbal6 : balCount S ES (fun _ => 0) = 6 := eval_K2_4 huv hVS hLS hmES
    have hcardS : S.card = 2 := by simp [S, huv]
    have hpairS : pairSet S = {(u, v)} := by
      ext ⟨a, b⟩; simp only [pairSet, Finset.mem_filter, Finset.mem_product, S,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hlt⟩
        · omega
        · exact ⟨rfl, rfl⟩
        · omega
        · omega
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, huv_lt⟩
    have hm2S : multiCount S ES 2 = 0 := by unfold multiCount; rw [hpairS]; simp [hmES]
    have hm3S : multiCount S ES 3 = 0 := by unfold multiCount; rw [hpairS]; simp [hmES]
    have hm4S : multiCount S ES 4 = 1 := by
      unfold multiCount; rw [hpairS, Finset.filter_singleton, if_pos hmES, Finset.card_singleton]
    have hkS : deg2Count S ES = 0 := by
      unfold deg2Count; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw <;> rw [hw]
      · rw [hdegS u (by simp [S]), hdu4]; omega
      · rw [hdegS v (by simp [S]), hdv4]; omega
    rw [hbal6, hcardS, hm2S, hm3S, hm4S, hkS]
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, w_B3, le_refl]
  · intro ER hVR hLR hDR
    have hlt : (V \ S).card < V.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hS
      have h2 : S.card = 2 := by simp [S, huv]
      omega
    exact ih (V \ S) ER hlt hVR hLR hDR

private lemma multigraph_case_m3 {V : Finset ℕ} {E : List (ℕ × ℕ)}
    (hV : ValidP V E) (hL : Loopless E) (hD : Deg24 V E)
    (hm4 : multiCount V E 4 = 0) (hm3 : 0 < multiCount V E 3)
    (ih : ∀ (V' : Finset ℕ) (E' : List (ℕ × ℕ)), V'.card < V.card →
      ValidP V' E' → Loopless E' → Deg24 V' E' →
      (balCount V' E' (fun _ => 0) : ℝ) ≤
        pot V'.card (multiCount V' E' 2) (multiCount V' E' 3) (multiCount V' E' 4) (deg2Count V' E')) :
    (balCount V E (fun _ => 0) : ℝ) ≤
      pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
  obtain ⟨⟨u, v⟩, hp⟩ := Finset.card_pos.mp hm3
  simp only [Finset.mem_filter, pairSet, Finset.mem_product] at hp
  obtain ⟨⟨⟨huV, hvV⟩, huv_lt⟩, hmuv⟩ := hp
  have huv : u ≠ v := by omega
  have hdu4 : pdeg E u = 4 := by
    have hle := pmult_le_pdeg (E := E) huv
    rcases hD u huV with h | h <;> omega
  have hdv4 : pdeg E v = 4 := by
    have hle := pmult_le_pdeg (E := E) huv.symm
    rw [pmult_comm] at hle
    rcases hD v hvV with h | h <;> omega
  obtain ⟨ns_u, E1, hpeq1, hlen1, hns1V, hnotu1, hVE1, hLE1⟩ :=
    extract_incident hV (ploops_zero_of_loopless hL u)
  have hLE1' := hLE1 hL
  have hcount_v : ns_u.count v = 3 := by
    rw [← pmult_map_incident huv ns_u hnotu1, ← pmult_pequiv hpeq1, hmuv]
  obtain ⟨x, hxv, hperm_u⟩ := list_perm_4_count_3 (by rw [hlen1, hdu4]) hcount_v
  have hxV : x ∈ V.erase u := hns1V x (hperm_u.mem_iff.mpr (by simp))
  have hxu : x ≠ u := (Finset.mem_erase.mp hxV).1
  have hpeq_u : PEquiv E ((u, x) :: (u, v) :: (u, v) :: (u, v) :: E1) := by
    unfold PEquiv at hpeq1 ⊢
    refine hpeq1.trans ?_
    have hp1 : (ns_u.map fun w => (u, w)).Perm [(u, v), (u, v), (u, v), (u, x)] :=
      hperm_u.map (fun w => (u, w))
    have hp2 : ([(u, v), (u, v), (u, v), (u, x)] : List (ℕ × ℕ)).Perm
        [(u, x), (u, v), (u, v), (u, v)] := by
      exact List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ [])))
        (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
    exact ((hp1.trans hp2).append_right E1).map canonEdge
  have hdv_E1 : pdeg E1 v = 1 := by
    have h1 := pdeg_pequiv hpeq_u v
    simp only [pdeg_cons, huv, hxv, ↓reduceIte] at h1
    omega
  obtain ⟨ns_v, E2, hpeq2, hlen2, hns2V, hnotv2, hVE2, hLE2⟩ :=
    extract_incident hVE1 (ploops_zero_of_loopless hLE1' v)
  have hLE2' := hLE2 hLE1'
  rw [hdv_E1] at hlen2
  match ns_v with
  | [y] =>
      have hyV : y ∈ (V.erase u).erase v := hns2V y List.mem_cons_self
      have hyv : y ≠ v := (Finset.mem_erase.mp hyV).1
      have hyu : y ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hyV).2).1
      have hnot_uv : ∀ e ∈ E2, e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ v := by
        intro e he
        have ⟨h1, h2⟩ := hVE2 e he
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1,
               (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1,
               (Finset.mem_erase.mp h1).1, (Finset.mem_erase.mp h2).1⟩
      have hpeq_full : PEquiv E ((u, x) :: (v, y) :: (u, v) :: (u, v) :: (u, v) :: E2) := by
        unfold PEquiv at hpeq_u hpeq2 ⊢
        refine hpeq_u.trans ?_
        simp only [List.map_cons]
        have hstep : ((u, x) :: (u, v) :: (u, v) :: (u, v) :: E1).map canonEdge |>.Perm
            (((u, x) :: (u, v) :: (u, v) :: (u, v) :: ((v, y) :: E2)).map canonEdge) := by
          simp only [List.map_cons]
          exact (((hpeq2.cons _).cons _).cons _).cons _
        refine hstep.trans ?_
        simp only [List.map_cons]
        exact List.Perm.cons _ (List.Perm.trans
          (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
          (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)))
      let V' : Finset ℕ := V.erase v
      let E' : List (ℕ × ℕ) := (u, x) :: (u, y) :: E2
      let V0 : Finset ℕ := (V.erase u).erase v
      have hV_ins : insert u (insert v V0) = V := by
        ext z; simp only [V0, Finset.mem_insert, Finset.mem_erase]
        by_cases hzu : z = u <;> by_cases hzv : z = v <;> simp [hzu, hzv, huV, hvV]
      have hV'_ins : insert u V0 = V' := by
        ext z; simp only [V0, V', Finset.mem_insert, Finset.mem_erase]
        by_cases hzu : z = u <;> by_cases hzv : z = v <;> simp [hzu, hzv, huV, huv, huv.symm]
      have hbal_eq : balCount V E (fun _ => 0) = 3 * balCount V' E' (fun _ => 0) := by
        rw [balCount_pequiv hpeq_full, ← hV_ins, ← hV'_ins]
        exact balCount_triple huv hxu hxv hyu hyv hnot_uv rfl rfl
      have hV'_valid : ValidP V' E' := by
        intro e he; rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨Finset.mem_erase.mpr ⟨huv, huV⟩, Finset.mem_erase.mpr ⟨hxv, (Finset.mem_erase.mp hxV).2⟩⟩
        · rcases List.mem_cons.mp he' with rfl | he''
          · exact ⟨Finset.mem_erase.mpr ⟨huv, huV⟩, Finset.mem_erase.mpr ⟨hyv, (Finset.mem_erase.mp (Finset.mem_erase.mp hyV).2).2⟩⟩
          · have ⟨h1, h2⟩ := hVE2 e he''
            exact ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h1).1, (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2⟩,
                   Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h2).1, (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2⟩⟩
      have hL' : Loopless E' := by
        intro e he; rcases List.mem_cons.mp he with rfl | he'
        · exact hxu.symm
        · rcases List.mem_cons.mp he' with rfl | he''
          · exact hyu.symm
          · exact hLE2' e he''
      have hdeg_E'_u : pdeg E' u = 2 := by
        have hE2u : pdeg E2 u = 0 := by
          unfold pdeg; rw [List.sum_eq_zero_iff]; intro z hz
          rcases List.mem_map.mp hz with ⟨e, he, rfl⟩
          have ⟨h1, h2, _, _⟩ := hnot_uv e he; simp [h1, h2]
        simp [E', pdeg_cons, hxu, hyu, hE2u]
      have hdeg_E'_other : ∀ z ∈ V'.erase u, pdeg E' z = pdeg E z := by
        intro z hz
        have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
        have hzv : z ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        rw [pdeg_pequiv hpeq_full]
        simp only [E', pdeg_cons, hzu.symm, hzv.symm, ↓reduceIte]
        omega
      have hD' : Deg24 V' E' := by
        intro z hz
        by_cases hzu : z = u
        · subst hzu; left; exact hdeg_E'_u
        · rw [hdeg_E'_other z (Finset.mem_erase.mpr ⟨hzu, hz⟩)]
          exact hD z (Finset.mem_erase.mp hz).2
      have hcard' : (V'.card : ℤ) = (V.card : ℤ) - 1 := by
        have h1 := Finset.card_erase_add_one hvV
        dsimp [V']; omega
      have huV' : u ∈ V' := Finset.mem_erase.mpr ⟨huv, huV⟩
      have hxV' : x ∈ V' := Finset.mem_erase.mpr ⟨hxv, (Finset.mem_erase.mp hxV).2⟩
      have hyV' : y ∈ V' := Finset.mem_erase.mpr ⟨hyv, (Finset.mem_erase.mp (Finset.mem_erase.mp hyV).2).2⟩
      have hk' : (deg2Count V' E' : ℤ) = (deg2Count V E : ℤ) + 1 := by
        have h1 := deg2Count_erase_same huV' (E := E') (E' := E') (fun _ _ => rfl)
        rw [hdeg_E'_u, if_pos rfl] at h1
        have h2 := deg2Count_erase_same hvV (E := E) (E' := E) (fun _ _ => rfl)
        rw [hdv4, if_neg (by omega), add_zero] at h2
        have h3 := deg2Count_erase_same huV' (E := E) (E' := E) (fun _ _ => rfl)
        rw [hdu4, if_neg (by omega), add_zero] at h3
        have h4 : deg2Count (V'.erase u) E' = deg2Count (V'.erase u) E := by
          unfold deg2Count; congr 1; ext z
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hz, h⟩ => ⟨hz, by rwa [← hdeg_E'_other z hz]⟩,
                 fun ⟨hz, h⟩ => ⟨hz, by rwa [hdeg_E'_other z hz]⟩⟩
        dsimp [V'] at h1 h2 h3 h4 ⊢; omega
      -- Compute multiCount changes via multiCount_cons_eq from E2
      have hE2_notv : ∀ e ∈ E2, e.1 ≠ v ∧ e.2 ≠ v := fun e he => ⟨(hnot_uv e he).2.2.1, (hnot_uv e he).2.2.2⟩
      have hmE2_0 : ∀ w : ℕ, pmult E2 u w = 0 ∧ pmult E2 v w = 0 := by
        intro w
        constructor
        · unfold pmult; rw [List.countP_eq_zero]; intro e he
          have ⟨a1, a2, _, _⟩ := hnot_uv e he; simp [a1, a2]
        · unfold pmult; rw [List.countP_eq_zero]; intro e he
          have ⟨_, _, b1, b2⟩ := hnot_uv e he; simp [b1, b2]
      have hm_E_E2 : ∀ c : ℕ, 2 ≤ c →
          multiCount V E c = multiCount V E2 c + (if c = 3 then 1 else 0) := by
        intro c hc
        rw [multiCount_pequiv hpeq_full]
        have s1 := multiCount_cons_eq huV hvV huv (E := E2) c
        have s2 := multiCount_cons_eq huV hvV huv (E := (u, v) :: E2) c
        have s3 := multiCount_cons_eq huV hvV huv (E := (u, v) :: (u, v) :: E2) c
        have s4 := multiCount_cons_eq hvV (Finset.mem_erase.mp (Finset.mem_erase.mp hyV).2).2 hyv.symm
          (E := (u, v) :: (u, v) :: (u, v) :: E2) c
        have s5 := multiCount_cons_eq huV (Finset.mem_erase.mp hxV).2 hxu.symm
          (E := (v, y) :: (u, v) :: (u, v) :: (u, v) :: E2) c
        have hm01 : pmult E2 u v = 0 := (hmE2_0 v).1
        have hm02 : pmult ((u, v) :: E2) u v = 1 := by simp [pmult_cons, hm01]
        have hm03 : pmult ((u, v) :: (u, v) :: E2) u v = 2 := by simp [pmult_cons, hm01]
        have hm04 : pmult ((u, v) :: (u, v) :: (u, v) :: E2) v y = 0 := by
          simp [pmult_cons, (hmE2_0 y).2, huv, hyv.symm, hyu.symm]
        have hm05 : pmult ((v, y) :: (u, v) :: (u, v) :: (u, v) :: E2) u x = 0 := by
          simp [pmult_cons, (hmE2_0 x).1, huv.symm, hxv.symm, hxu.symm]
        rw [hm01] at s1; rw [hm02] at s2; rw [hm03] at s3; rw [hm04] at s4; rw [hm05] at s5
        split_ifs at s1 s2 s3 s4 s5 ⊢ <;> omega
      have hm_E'_E2 : ∀ c : ℕ, 2 ≤ c →
          multiCount V' E' c = multiCount V E2 c + (if x = y ∧ c = 2 then 1 else 0) := by
        intro c hc
        dsimp [E']
        have t1 := multiCount_cons_eq huV' hyV' hyu.symm (E := E2) c
        have t2 := multiCount_cons_eq huV' hxV' hxu.symm (E := (u, y) :: E2) c
        have hdrop := multiCount_erase_of_not_inc (V := V) hE2_notv (c := c) (by omega)
        have h1 : pmult E2 u y = 0 := (hmE2_0 y).1
        have h2 : pmult ((u, y) :: E2) u x = if x = y then 1 else 0 := by
          rw [pmult_cons, (hmE2_0 x).1]
          by_cases hxy : x = y
          · simp [hxy, hyu, hyu.symm]
          · simp [hxy, Ne.symm hxy, hyu, hxu.symm]
        rw [h1] at t1; rw [h2] at t2
        dsimp [V'] at t1 t2 ⊢
        rw [hdrop] at t1
        by_cases hxy : x = y <;> simp [hxy] at t1 t2 ⊢ <;> split_ifs at t1 t2 ⊢ <;> omega
      have hV'_lt : V'.card < V.card := by
        have := Finset.card_erase_add_one hvV; dsimp [V']; omega
      have hIH := ih V' E' hV'_lt hV'_valid hL' hD'
      have hm2' : (multiCount V' E' 2 : ℤ) = (multiCount V E 2 : ℤ) + (if x = y then 1 else 0) := by
        have a1 := hm_E_E2 2 (by omega); have a2 := hm_E'_E2 2 (by omega)
        by_cases hxy : x = y <;> simp [hxy] at a1 a2 ⊢ <;> omega
      have hm3' : (multiCount V' E' 3 : ℤ) = (multiCount V E 3 : ℤ) - 1 := by
        have a1 := hm_E_E2 3 (by omega); have a2 := hm_E'_E2 3 (by omega)
        simp at a1 a2; omega
      have hm4' : (multiCount V' E' 4 : ℤ) = (multiCount V E 4 : ℤ) := by
        have a1 := hm_E_E2 4 (by omega); have a2 := hm_E'_E2 4 (by omega)
        simp at a1 a2; omega
      rw [hbal_eq, Nat.cast_mul, Nat.cast_ofNat]
      refine (mul_le_mul_of_nonneg_left hIH (by norm_num)).trans ?_
      rw [hcard', hm2', hm3', hm4', hk']
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
        have hsplit : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) + 1) ((multiCount V E 3 : ℤ) - 1)
            (multiCount V E 4) ((deg2Count V E : ℤ) + 1) =
            pot (-1) 1 (-1) 0 1 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
          rw [← pot_add]; congr 1 <;> ring
        rw [hsplit, ← mul_assoc]
        calc (3 * pot (-1) 1 (-1) 0 1) * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E)
            ≤ 1 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) :=
              mul_le_mul_of_nonneg_right w_triple_1 (pot_pos _ _ _ _ _).le
          _ = _ := one_mul _
      · simp only [hxy, ↓reduceIte, add_zero]
        have hsplit : pot ((V.card : ℤ) - 1) (multiCount V E 2) ((multiCount V E 3 : ℤ) - 1)
            (multiCount V E 4) ((deg2Count V E : ℤ) + 1) =
            pot (-1) 0 (-1) 0 1 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
          rw [← pot_add]; congr 1 <;> ring
        rw [hsplit, ← mul_assoc]
        calc (3 * pot (-1) 0 (-1) 0 1) * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E)
            ≤ 1 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) :=
              mul_le_mul_of_nonneg_right w_triple_0 (pot_pos _ _ _ _ _).le
          _ = _ := one_mul _
  | [] | _ :: _ :: _ => simp at hlen2

private lemma multigraph_case_k {V : Finset ℕ} {E : List (ℕ × ℕ)}
    (hV : ValidP V E) (hL : Loopless E) (hD : Deg24 V E)
    (hm4 : multiCount V E 4 = 0) (hm3 : multiCount V E 3 = 0) (hk : 0 < deg2Count V E)
    (ih : ∀ (V' : Finset ℕ) (E' : List (ℕ × ℕ)), V'.card < V.card →
      ValidP V' E' → Loopless E' → Deg24 V' E' →
      (balCount V' E' (fun _ => 0) : ℝ) ≤
        pot V'.card (multiCount V' E' 2) (multiCount V' E' 3) (multiCount V' E' 4) (deg2Count V' E')) :
    (balCount V E (fun _ => 0) : ℝ) ≤
      pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hk
  simp only [Finset.mem_filter] at hv
  obtain ⟨hvV, hdv2⟩ := hv
  obtain ⟨ns, E1, hpeq, hlen, hnsV, hnotv, hVE1, hLE1⟩ :=
    extract_incident hV (ploops_zero_of_loopless hL v)
  have hLE1' := hLE1 hL
  rw [hdv2] at hlen
  match ns with
  | [a, b] =>
      have haV : a ∈ V.erase v := hnsV a List.mem_cons_self
      have hbV : b ∈ V.erase v := hnsV b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hav : a ≠ v := (Finset.mem_erase.mp haV).1
      have hbv : b ≠ v := (Finset.mem_erase.mp hbV).1
      have haV' : a ∈ V := (Finset.mem_erase.mp haV).2
      have hbV' : b ∈ V := (Finset.mem_erase.mp hbV).2
      have hV_ins : insert v (V.erase v) = V := Finset.insert_erase hvV
      have hE1_m0 : ∀ w : ℕ, pmult E1 v w = 0 := by
        intro w; unfold pmult; rw [List.countP_eq_zero]
        intro e he; have ⟨h1, h2⟩ := hnotv e he; simp [h1, h2]
      by_cases hab : a = b
      · -- Subcase 4a: double edge (v, a), (v, a)
        subst hab
        have hmu : pmult E v a = 2 := by
          rw [pmult_pequiv hpeq]; simp [pmult_cons, hE1_m0, hav, hav.symm]
        rcases hD a haV' with hda2 | hda4
        · -- {v, a} is an isolated K_2^(2) component
          let S : Finset ℕ := {v, a}
          have hS : S ⊆ V := by
            intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hiso := isolated_of_internal_deg hS hV hL (by
            intro w hw; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw <;> rw [hw]
            · have : S.erase v = {a} := by
                ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨h1, rfl | rfl⟩; exact absurd rfl h1; rfl
                · rintro rfl; exact ⟨hav, Or.inr rfl⟩
              rw [this, Finset.sum_singleton, hmu, hdv2]
            · have : S.erase a = {v} := by
                ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨h1, rfl | rfl⟩; rfl; exact absurd rfl h1
                · rintro rfl; exact ⟨hav.symm, Or.inl rfl⟩
              rw [this, Finset.sum_singleton, pmult_comm, hmu, hda2])
          refine peel_component hS hV hL hD hiso ?_ ?_
          · intro ES hVS hLS hmultS hdegS
            have hmES : pmult ES v a = 2 := by rw [hmultS v a (by simp [S]) (by simp [S]), hmu]
            have hbal2 : balCount S ES (fun _ => 0) = 2 := eval_K2_2 hav.symm hVS hLS hmES
            have hcardS : S.card = 2 := by simp [S, hav.symm]
            have hpairS : pairSet S = {(min v a, max v a)} := by
              ext ⟨x, y⟩; simp only [pairSet, Finset.mem_filter, Finset.mem_product, S,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              rcases lt_or_gt_of_ne hav with h | h
              · rw [min_eq_right h.le, max_eq_left h.le]
                constructor
                · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hlt⟩
                  · omega
                  · omega
                  · exact ⟨rfl, rfl⟩
                  · omega
                · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, h⟩
              · rw [min_eq_left h.le, max_eq_right h.le]
                constructor
                · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hlt⟩
                  · omega
                  · exact ⟨rfl, rfl⟩
                  · omega
                  · omega
                · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, h⟩
            have hm_min : pmult ES (min v a) (max v a) = 2 := by
              rcases lt_or_gt_of_ne hav with h | h
              · rw [min_eq_right h.le, max_eq_left h.le, pmult_comm, hmES]
              · rw [min_eq_left h.le, max_eq_right h.le, hmES]
            have hm2S : multiCount S ES 2 = 1 := by
              unfold multiCount; rw [hpairS, Finset.filter_singleton, if_pos hm_min, Finset.card_singleton]
            have hm3S : multiCount S ES 3 = 0 := by unfold multiCount; rw [hpairS]; simp [hm_min]
            have hm4S : multiCount S ES 4 = 0 := by unfold multiCount; rw [hpairS]; simp [hm_min]
            have hkS : deg2Count S ES = 2 := by
              unfold deg2Count
              have : S.filter (fun w => pdeg ES w = 2) = S := by
                ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hw
                rw [hdegS w hw]; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption
              rw [this, hcardS]
            rw [hbal2, hcardS, hm2S, hm3S, hm4S, hkS]
            simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, w_B4, le_refl]
          · intro ER hVR hLR hDR
            have hlt : (V \ S).card < V.card := by
              have h1 := Finset.card_sdiff_add_card_eq_card hS
              have h2 : S.card = 2 := by simp [S, hav.symm]
              omega
            exact ih (V \ S) ER hlt hVR hLR hDR
        · -- deg a = 4: delete v and both copies of (v, a); a drops to deg 2!
          have hbal2 : balCount V E (fun _ => 0) = 2 * balCount (V.erase v) E1 (fun _ => 0) := by
            rw [balCount_pequiv hpeq]
            conv_lhs => rw [← hV_ins]
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
            exact balCount_double_deg2 hav hnotv (bal := fun _ => 0) rfl
          have hda_E1 : pdeg E1 a = 2 := by
            have h1 := pdeg_pequiv hpeq a
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              pdeg_cons, hav.symm, ↓reduceIte] at h1
            omega
          have hdeg_other : ∀ z ∈ (V.erase v).erase a, pdeg E1 z = pdeg E z := by
            intro z hz
            have hza : z ≠ a := (Finset.mem_erase.mp hz).1
            have hzv : z ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            rw [pdeg_pequiv hpeq]
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              pdeg_cons, hza.symm, hzv.symm, ↓reduceIte]
            omega
          have hD1 : Deg24 (V.erase v) E1 := by
            intro z hz
            by_cases hza : z = a
            · subst hza; left; exact hda_E1
            · rw [hdeg_other z (Finset.mem_erase.mpr ⟨hza, hz⟩)]
              exact hD z (Finset.mem_erase.mp hz).2
          have hcard1 : ((V.erase v).card : ℤ) = (V.card : ℤ) - 1 := by
            have := Finset.card_erase_add_one hvV; omega
          have hk1 : (deg2Count (V.erase v) E1 : ℤ) = (deg2Count V E : ℤ) := by
            have h1 := deg2Count_erase_same hvV (E := E) (E' := E) (fun _ _ => rfl)
            rw [hdv2, if_pos rfl] at h1
            have h2 := deg2Count_change_one haV (E := E) (E' := E1) hdeg_other
            rw [hda4, hda_E1, if_neg (by omega), if_pos rfl] at h2
            omega
          have hm_E_E1 : ∀ c : ℕ, 2 ≤ c →
              multiCount V E c = multiCount (V.erase v) E1 c + (if c = 2 then 1 else 0) := by
            intro c hc
            rw [multiCount_pequiv hpeq]
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
            have s1 := multiCount_cons_eq hvV haV' hav.symm (E := E1) c
            have s2 := multiCount_cons_eq hvV haV' hav.symm (E := (v, a) :: E1) c
            have h0 : pmult E1 v a = 0 := hE1_m0 a
            have h1 : pmult ((v, a) :: E1) v a = 1 := by simp [pmult_cons, h0]
            rw [h0] at s1; rw [h1] at s2
            rw [multiCount_erase_of_not_inc hnotv (by omega)]
            split_ifs at s1 s2 ⊢ <;> omega
          have hIH := ih (V.erase v) E1 (by have := Finset.card_erase_add_one hvV; omega) hVE1 hLE1' hD1
          have hm2' : (multiCount (V.erase v) E1 2 : ℤ) = (multiCount V E 2 : ℤ) - 1 := by
            have := hm_E_E1 2 (by omega); simp at this; omega
          have hm3' : (multiCount (V.erase v) E1 3 : ℤ) = (multiCount V E 3 : ℤ) := by
            have := hm_E_E1 3 (by omega); simp at this; omega
          have hm4' : (multiCount (V.erase v) E1 4 : ℤ) = (multiCount V E 4 : ℤ) := by
            have := hm_E_E1 4 (by omega); simp at this; omega
          rw [hbal2, Nat.cast_mul, Nat.cast_ofNat]
          refine (mul_le_mul_of_nonneg_left hIH (by norm_num)).trans ?_
          rw [hcard1, hm2', hm3', hm4', hk1]
          have hsplit : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) - 1) (multiCount V E 3)
              (multiCount V E 4) (deg2Count V E) =
              pot (-1) (-1) 0 0 0 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
            rw [← pot_add]; congr 1 <;> ring
          rw [hsplit, ← mul_assoc]
          calc (2 * pot (-1) (-1) 0 0 0) * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E)
              ≤ 1 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) :=
                mul_le_mul_of_nonneg_right w_deg2_dbl (pot_pos _ _ _ _ _).le
            _ = _ := one_mul _
      · -- Subcase 4b: a ≠ b, suppress v!
        let E' : List (ℕ × ℕ) := (a, b) :: E1
        have hbal_eq : balCount V E (fun _ => 0) = balCount (V.erase v) E' (fun _ => 0) := by
          rw [balCount_pequiv hpeq]
          conv_lhs => rw [← hV_ins]
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          exact balCount_deg2 hav hbv hnotv (bal := fun _ => 0) rfl
        have hVE' : ValidP (V.erase v) E' := by
          intro e he; rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨haV, hbV⟩
          · exact hVE1 e he'
        have hLE' : Loopless E' := by
          intro e he; rcases List.mem_cons.mp he with rfl | he'
          · exact hab
          · exact hLE1' e he'
        have hdeg_same : ∀ z ∈ V.erase v, pdeg E' z = pdeg E z := by
          intro z hz
          have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
          rw [pdeg_pequiv hpeq]
          simp only [E', List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            pdeg_cons, hzv.symm, ↓reduceIte]
          omega
        have hD' : Deg24 (V.erase v) E' := fun z hz => by
          rw [hdeg_same z hz]; exact hD z (Finset.mem_erase.mp hz).2
        have hcard' : ((V.erase v).card : ℤ) = (V.card : ℤ) - 1 := by
          have := Finset.card_erase_add_one hvV; omega
        have hk' : (deg2Count (V.erase v) E' : ℤ) = (deg2Count V E : ℤ) - 1 := by
          have h1 := deg2Count_erase_same hvV hdeg_same
          rw [hdv2, if_pos rfl] at h1; omega
        have hm_E_E1 : ∀ c : ℕ, 2 ≤ c → multiCount V E c = multiCount (V.erase v) E1 c := by
          intro c hc
          rw [multiCount_pequiv hpeq]
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          have s1 := multiCount_cons_eq hvV hbV' hbv.symm (E := E1) c
          have s2 := multiCount_cons_eq hvV haV' hav.symm (E := (v, b) :: E1) c
          have h0 : pmult E1 v b = 0 := hE1_m0 b
          have h1 : pmult ((v, b) :: E1) v a = 0 := by simp [pmult_cons, hE1_m0 a, Ne.symm hab, hbv]
          rw [h0] at s1; rw [h1] at s2
          rw [multiCount_erase_of_not_inc hnotv (by omega)]
          split_ifs at s1 s2 <;> omega
        have hr_eq : pmult E1 a b = pmult E a b := by
          rw [pmult_pequiv hpeq]
          simp [pmult_cons, hav.symm, hbv.symm]
        have hr_le : pmult E1 a b ≤ 2 := by
          rw [hr_eq]
          exact pmult_le_of_multiCount_zero haV' hbV' hab hm3 hm4
            (by rcases hD a haV' with h | h <;> omega)
        have hstep : ∀ c : ℕ, 2 ≤ c →
            multiCount (V.erase v) E' c + (if pmult E1 a b = c then 1 else 0) =
              multiCount V E c + (if pmult E1 a b + 1 = c then 1 else 0) := by
          intro c hc
          rw [hm_E_E1 c hc]
          exact multiCount_cons_eq haV hbV hab c
        have hIH := ih (V.erase v) E' (by have := Finset.card_erase_add_one hvV; omega) hVE' hLE' hD'
        rw [hbal_eq]
        refine hIH.trans ?_
        rw [hcard', hk']
        have h2 := hstep 2 (by omega); have h3 := hstep 3 (by omega); have h4 := hstep 4 (by omega)
        set r := pmult E1 a b
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_cases with hr0 | hr1 | hr2
        · simp only [hr0] at h2 h3 h4
          have e2 : (multiCount (V.erase v) E' 2 : ℤ) = multiCount V E 2 := by simp at h2; omega
          have e3 : (multiCount (V.erase v) E' 3 : ℤ) = multiCount V E 3 := by simp at h3; omega
          have e4 : (multiCount (V.erase v) E' 4 : ℤ) = multiCount V E 4 := by simp at h4; omega
          rw [e2, e3, e4]
          have hsp : pot ((V.card : ℤ) - 1) (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) ((deg2Count V E : ℤ) - 1) =
              pot (-1) 0 0 0 (-1) * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
            rw [← pot_add]; congr 1 <;> ring
          rw [hsp]
          exact (mul_le_mul_of_nonneg_right w_deg2_r0 (pot_pos _ _ _ _ _).le).trans (by rw [one_mul])
        · simp only [hr1] at h2 h3 h4
          have e2 : (multiCount (V.erase v) E' 2 : ℤ) = (multiCount V E 2 : ℤ) + 1 := by simp at h2; omega
          have e3 : (multiCount (V.erase v) E' 3 : ℤ) = multiCount V E 3 := by simp at h3; omega
          have e4 : (multiCount (V.erase v) E' 4 : ℤ) = multiCount V E 4 := by simp at h4; omega
          rw [e2, e3, e4]
          have hsp : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) + 1) (multiCount V E 3) (multiCount V E 4) ((deg2Count V E : ℤ) - 1) =
              pot (-1) 1 0 0 (-1) * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
            rw [← pot_add]; congr 1 <;> ring
          rw [hsp]
          exact (mul_le_mul_of_nonneg_right w_deg2_r1 (pot_pos _ _ _ _ _).le).trans (by rw [one_mul])
        · simp only [hr2] at h2 h3 h4
          have e2 : (multiCount (V.erase v) E' 2 : ℤ) = (multiCount V E 2 : ℤ) - 1 := by simp at h2; omega
          have e3 : (multiCount (V.erase v) E' 3 : ℤ) = (multiCount V E 3 : ℤ) + 1 := by simp at h3; omega
          have e4 : (multiCount (V.erase v) E' 4 : ℤ) = multiCount V E 4 := by simp at h4; omega
          rw [e2, e3, e4]
          have hsp : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) - 1) ((multiCount V E 3 : ℤ) + 1) (multiCount V E 4) ((deg2Count V E : ℤ) - 1) =
              pot (-1) (-1) 1 0 (-1) * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
            rw [← pot_add]; congr 1 <;> ring
          rw [hsp]
          exact (mul_le_mul_of_nonneg_right w_deg2_r2 (pot_pos _ _ _ _ _).le).trans (by rw [one_mul])
  | [] | [_] | _ :: _ :: _ :: _ => simp at hlen

private lemma multigraph_case_m2_5a {V : Finset ℕ} {E : List (ℕ × ℕ)}
    (hV : ValidP V E) (hL : Loopless E) (hD : Deg24 V E)
    (hm4 : multiCount V E 4 = 0) (hm3 : multiCount V E 3 = 0)
    (hk0 : deg2Count V E = 0) (hall4 : ∀ w ∈ V, pdeg E w = 4)
    (ih : ∀ (V' : Finset ℕ) (E' : List (ℕ × ℕ)), V'.card < V.card →
      ValidP V' E' → Loopless E' → Deg24 V' E' →
      (balCount V' E' (fun _ => 0) : ℝ) ≤
        pot V'.card (multiCount V' E' 2) (multiCount V' E' 3) (multiCount V' E' 4) (deg2Count V' E'))
    {u v a : ℕ} (huV : u ∈ V) (hvV : v ∈ V) (haV : a ∈ V)
    (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a) (hmuv : pmult E u v = 2) (hmua : pmult E u a = 2) :
    (balCount V E (fun _ => 0) : ℝ) ≤
      pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
  have hr_le : pmult E v a ≤ 2 :=
    pmult_le_of_multiCount_zero hvV haV hva hm3 hm4 (by rw [hall4 v hvV])
  by_cases hr2 : pmult E v a = 2
  · -- Isolated K_3^(2) component {u, v, a}
    let S : Finset ℕ := {u, v, a}
    have hS : S ⊆ V := by
      intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hiso := isolated_of_internal_deg hS hV hL (by
      intro w hw; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw <;> rw [hw]
      · have : ({u, v, a} : Finset ℕ).erase u = {v, a} := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, rfl | rfl | rfl⟩; exact absurd rfl h1; exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨huv.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hua.symm, Or.inr (Or.inr rfl)⟩
        rw [this, Finset.sum_pair hva, hmuv, hmua, hall4 u huV]
      · have : ({u, v, a} : Finset ℕ).erase v = {u, a} := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, rfl | rfl | rfl⟩; exact Or.inl rfl; exact absurd rfl h1; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨huv, Or.inl rfl⟩; exact ⟨hva.symm, Or.inr (Or.inr rfl)⟩
        rw [this, Finset.sum_pair hua, pmult_comm, hmuv, hr2, hall4 v hvV]
      · have : ({u, v, a} : Finset ℕ).erase a = {u, v} := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl h1
          · rintro (rfl | rfl); exact ⟨hua, Or.inl rfl⟩; exact ⟨hva, Or.inr (Or.inl rfl)⟩
        rw [this, Finset.sum_pair huv, pmult_comm _ a u, hmua, pmult_comm _ a v, hr2, hall4 a haV])
    refine peel_component hS hV hL hD hiso ?_ ?_
    · intro ES hVS hLS hmultS hdegS
      have hm1 : pmult ES u v = 2 := by rw [hmultS u v (by simp [S]) (by simp [S]), hmuv]
      have hm2' : pmult ES v a = 2 := by rw [hmultS v a (by simp [S]) (by simp [S]), hr2]
      have hm3' : pmult ES u a = 2 := by rw [hmultS u a (by simp [S]) (by simp [S]), hmua]
      have hbal10 : balCount S ES (fun _ => 0) = 10 := eval_K3_2 huv hua hva hVS hLS hm1 hm2' hm3'
      have hcardS : S.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hva]
        · simp [huv, hua]
      have hmult_all2 : ∀ p ∈ pairSet S, pmult ES p.1 p.2 = 2 := by
        intro ⟨x, y⟩ hp
        simp only [pairSet, Finset.mem_filter, Finset.mem_product, S,
          Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ⟨⟨rfl | rfl | rfl, rfl | rfl | rfl⟩, hlt⟩
        · omega
        · exact hm1
        · exact hm3'
        · rw [pmult_comm]; exact hm1
        · omega
        · exact hm2'
        · rw [pmult_comm]; exact hm3'
        · rw [pmult_comm]; exact hm2'
        · omega
      have hcard_pairS : (pairSet S).card = 3 := by
        have h2 : 2 * (pairSet S).card = S.card * (S.card - 1) := by
          have hoff : (S ×ˢ S).filter (fun p => p.1 ≠ p.2) =
              pairSet S ∪ (pairSet S).image Prod.swap := by
            ext ⟨x, y⟩
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, pairSet,
              Finset.mem_image]
            constructor
            · rintro ⟨⟨hx, hy⟩, hne⟩
              rcases lt_or_gt_of_ne hne with h | h
              · exact Or.inl ⟨⟨hx, hy⟩, h⟩
              · exact Or.inr ⟨(y, x), ⟨⟨hy, hx⟩, h⟩, rfl⟩
            · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨⟨y', x'⟩, ⟨⟨hy, hx⟩, hlt⟩, rfl, rfl⟩)
              · exact ⟨⟨hx, hy⟩, by omega⟩
              · exact ⟨⟨hx, hy⟩, by omega⟩
          have hdisj : Disjoint (pairSet S) ((pairSet S).image Prod.swap) := by
            rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
            simp only [pairSet, Finset.mem_filter, Finset.mem_image] at h1 h2
            rcases h2 with ⟨⟨a', b'⟩, ⟨_, hlt2⟩, rfl, rfl⟩; omega
          have hcard_off : ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card = S.card * S.card - S.card := by
            have hpart := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p : ℕ × ℕ => p.1 ≠ p.2)
            have hdiag : ((S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2)).card = S.card := by
              have heq : (S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2) = S.image (fun x => (x, x)) := by
                ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image,
                  not_not, Prod.mk.injEq]
                exact ⟨fun ⟨⟨hx, _⟩, hxy⟩ => ⟨x, hx, rfl, hxy⟩, fun ⟨z, hz, h1, h2⟩ => ⟨⟨h1 ▸ hz, h2 ▸ hz⟩, h1.symm.trans h2⟩⟩
              rw [heq, Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
            rw [Finset.card_product] at hpart
            omega
          rw [hoff, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ Prod.swap_injective] at hcard_off
          rw [hcardS] at hcard_off ⊢; omega
        rw [hcardS] at h2; omega
      have hm2S : multiCount S ES 2 = 3 := by
        unfold multiCount
        rw [Finset.filter_true_of_mem hmult_all2, hcard_pairS]
      have hm3S : multiCount S ES 3 = 0 := by
        unfold multiCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp; rw [hmult_all2 p hp]; omega
      have hm4S : multiCount S ES 4 = 0 := by
        unfold multiCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp; rw [hmult_all2 p hp]; omega
      have hkS : deg2Count S ES = 0 := by
        unfold deg2Count; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw; rw [hdegS w hw, hall4 w (hS hw)]; omega
      rw [hbal10, hcardS, hm2S, hm3S, hm4S, hkS]
      simp only [Nat.cast_ofNat, Nat.cast_zero, w_B2, le_refl]
    · intro ER hVR hLR hDR
      have hlt : (V \ S).card < V.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hS
        have h2 : S.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hva]
          · simp [huv, hua]
        omega
      exact ih (V \ S) ER hlt hVR hLR hDR
  · -- r ∈ {0, 1}: apply balCount_smooth4 at u with (v, v, a, a)!
    obtain ⟨ns, E0, hpeq1, hlen1, hnsV, hnotu, hVE0, hLE0⟩ :=
      extract_incident hV (ploops_zero_of_loopless hL u)
    have hLE0' := hLE0 hL
    have hcnt_v : ns.count v = 2 := by
      rw [← pmult_map_incident huv ns hnotu, ← pmult_pequiv hpeq1, hmuv]
    obtain ⟨x1, x2, hx1v, hx2v, hperm1⟩ := list_perm_4_count_2 (by rw [hlen1, hall4 u huV]) hcnt_v
    have hcnt_a : ns.count a = 2 := by
      rw [← pmult_map_incident hua ns hnotu, ← pmult_pequiv hpeq1, hmua]
    have hcnt_a' : ([v, v, x1, x2] : List ℕ).count a = 2 := by
      rw [← hperm1.count_eq, hcnt_a]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, hva, ↓reduceIte, zero_add] at hcnt_a'
    have hx1a : x1 = a := by by_cases h : x1 = a <;> by_cases h' : x2 = a <;> (simp [h, h'] at hcnt_a'; try exact h)
    have hx2a : x2 = a := by by_cases h : x1 = a <;> by_cases h' : x2 = a <;> (simp [h, h'] at hcnt_a'; try exact h')
    rw [hx1a, hx2a] at hperm1
    have hpeq_u : PEquiv E ((u, v) :: (u, v) :: (u, a) :: (u, a) :: E0) := by
      unfold PEquiv at hpeq1 ⊢
      exact hpeq1.trans (((hperm1.map fun w => (u, w)).append_right E0).map canonEdge)
    let V' := V.erase u
    have hvV' : v ∈ V' := Finset.mem_erase.mpr ⟨huv.symm, hvV⟩
    have haV' : a ∈ V' := Finset.mem_erase.mpr ⟨hua.symm, haV⟩
    have hV_ins : insert u V' = V := Finset.insert_erase huV
    let E1 := (v, a) :: (v, a) :: E0
    have hsmooth : balCount V E (fun _ => 0) =
        2 * balCount V' E0 (fun _ => 0) + balCount V' E1 (fun _ => 0) := by
      have hs := balCount_smooth4 huv.symm huv.symm hua.symm hua.symm hnotu (V := V') (bal := fun _ => 0) rfl
      rw [hV_ins, ← balCount_pequiv hpeq_u] at hs
      rw [balCount_loop, balCount_loop] at hs
      dsimp only [E1]
      omega
    have hE0_m0 : ∀ w : ℕ, pmult E0 u w = 0 := by
      intro w; unfold pmult; rw [List.countP_eq_zero]; intro e he; have ⟨h1, h2⟩ := hnotu e he; simp [h1, h2]
    have hm_E_E0 : ∀ c : ℕ, 2 ≤ c →
        multiCount V E c = multiCount V' E0 c + (if c = 2 then 2 else 0) := by
      intro c hc
      rw [multiCount_pequiv hpeq_u]
      have s1 := multiCount_cons_eq huV haV hua (E := E0) c
      have s2 := multiCount_cons_eq huV haV hua (E := (u, a) :: E0) c
      have s3 := multiCount_cons_eq huV hvV huv (E := (u, a) :: (u, a) :: E0) c
      have s4 := multiCount_cons_eq huV hvV huv (E := (u, v) :: (u, a) :: (u, a) :: E0) c
      have m0 : pmult E0 u a = 0 := hE0_m0 a
      have m1 : pmult ((u, a) :: E0) u a = 1 := by simp [pmult_cons, m0]
      have m2 : pmult ((u, a) :: (u, a) :: E0) u v = 0 := by
        simp [pmult_cons, hE0_m0 v, hva.symm, huv]
      have m3 : pmult ((u, v) :: (u, a) :: (u, a) :: E0) u v = 1 := by
        simp [pmult_cons, m2]
      rw [m0] at s1; rw [m1] at s2; rw [m2] at s3; rw [m3] at s4
      rw [multiCount_erase_of_not_inc hnotu (by omega)]
      split_ifs at s1 s2 s3 s4 ⊢ <;> omega
    -- Verify E0 parameters: (n-1, m2-2, 0, 0, 2)
    have hdeg_E0 : ∀ z ∈ V', pdeg E0 z = if z = v ∨ z = a then 2 else 4 := by
      intro z hz
      have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
      have h1 := pdeg_pequiv hpeq_u z
      rw [hall4 z (Finset.mem_erase.mp hz).2] at h1
      simp only [pdeg_cons, hzu.symm, ↓reduceIte] at h1
      split_ifs at h1 ⊢ <;> omega
    have hD0 : Deg24 V' E0 := fun z hz => by rw [hdeg_E0 z hz]; split_ifs <;> [left; right] <;> rfl
    have hk0_E0 : deg2Count V' E0 = 2 := by
      unfold deg2Count
      have heq : V'.filter (fun z => pdeg E0 z = 2) = {v, a} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hd⟩; rw [hdeg_E0 z hz] at hd; split_ifs at hd with h; exact h; omega
        · rintro (hz | hz) <;> rw [hz]
          · exact ⟨hvV', by rw [hdeg_E0 v hvV']; simp⟩
          · exact ⟨haV', by rw [hdeg_E0 a haV']; simp⟩
      rw [heq, Finset.card_pair hva]
    -- Verify E1 parameters: 4-regular, loopless, (n-1, m2-1, 0, 0, 0) if r=0 else (n-1, m2-2, 1, 0, 0)
    have hVE1 : ValidP V' E1 := by
      intro e he; rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hvV', haV'⟩
      · rcases List.mem_cons.mp he' with rfl | he''
        · exact ⟨hvV', haV'⟩
        · exact hVE0 e he''
    have hLE1 : Loopless E1 := by
      intro e he; rcases List.mem_cons.mp he with rfl | he'
      · exact hva
      · rcases List.mem_cons.mp he' with rfl | he''
        · exact hva
        · exact hLE0' e he''
    have hdeg_E1 : ∀ z ∈ V', pdeg E1 z = 4 := by
      intro z hz
      simp only [E1, pdeg_cons, hdeg_E0 z hz]
      split_ifs <;> omega
    have hD1 : Deg24 V' E1 := fun z hz => Or.inr (hdeg_E1 z hz)
    have hk_E1 : deg2Count V' E1 = 0 := by
      unfold deg2Count; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz; rw [hdeg_E1 z hz]; omega
    have hV'_lt : V'.card < V.card := by have := Finset.card_erase_add_one huV; dsimp [V']; omega
    have hcard' : (V'.card : ℤ) = (V.card : ℤ) - 1 := by have := Finset.card_erase_add_one huV; dsimp [V']; omega
    have hIH0 := ih V' E0 hV'_lt hVE0 hLE0' hD0
    have hIH1 := ih V' E1 hV'_lt hVE1 hLE1 hD1
    have hE0_m2 : (multiCount V' E0 2 : ℤ) = (multiCount V E 2 : ℤ) - 2 := by
      have := hm_E_E0 2 (by omega); simp at this; omega
    have hE0_m3 : (multiCount V' E0 3 : ℤ) = (multiCount V E 3 : ℤ) := by
      have := hm_E_E0 3 (by omega); simp at this; omega
    have hE0_m4 : (multiCount V' E0 4 : ℤ) = (multiCount V E 4 : ℤ) := by
      have := hm_E_E0 4 (by omega); simp at this; omega
    have hr0_eq : pmult E0 v a = pmult E v a := by
      rw [pmult_pequiv hpeq_u]; simp [pmult_cons, huv, hua]
    have hE1_step : ∀ c : ℕ, 2 ≤ c →
        multiCount V' E1 c + (if pmult E0 v a = c then 1 else 0) + (if pmult E0 v a + 1 = c then 1 else 0) =
          multiCount V' E0 c + (if pmult E0 v a + 1 = c then 1 else 0) + (if pmult E0 v a + 2 = c then 1 else 0) := by
      intro c _
      dsimp [E1]
      have t1 := multiCount_cons_eq hvV' haV' hva (E := E0) c
      have t2 := multiCount_cons_eq hvV' haV' hva (E := (v, a) :: E0) c
      have hpm : pmult ((v, a) :: E0) v a = pmult E0 v a + 1 := by simp [pmult_cons]
      rw [hpm] at t2
      have h11 : pmult E0 v a + 1 + 1 = pmult E0 v a + 2 := by omega
      rw [h11] at t2
      omega
    have hbound0 : (balCount V' E0 (fun _ => 0) : ℝ) ≤
        (1 / 5 : ℝ) * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
      refine hIH0.trans ?_
      rw [hcard', hE0_m2, hE0_m3, hE0_m4, hk0_E0, hk0]
      simp only [Nat.cast_ofNat, Nat.cast_zero]
      have hsp : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) - 2) (multiCount V E 3) (multiCount V E 4) 2 =
          pot (-1) (-2) 0 0 2 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
        rw [← pot_add]; congr 1 <;> ring
      rw [hsp, w_5a_exact]
    have hbound1 : (balCount V' E1 (fun _ => 0) : ℝ) ≤
        (3 / 5 : ℝ) * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
      refine hIH1.trans ?_
      rw [hcard', hk_E1, hk0]
      simp only [Nat.cast_zero]
      have c2 := hE1_step 2 (by omega); have c3 := hE1_step 3 (by omega); have c4 := hE1_step 4 (by omega)
      have hrc : pmult E0 v a = 0 ∨ pmult E0 v a = 1 := by omega
      rcases hrc with hr0 | hr1
      · simp only [hr0] at c2 c3 c4
        have e2 : (multiCount V' E1 2 : ℤ) = (multiCount V E 2 : ℤ) - 1 := by simp at c2; omega
        have e3 : (multiCount V' E1 3 : ℤ) = multiCount V E 3 := by simp at c3; omega
        have e4 : (multiCount V' E1 4 : ℤ) = multiCount V E 4 := by simp at c4; omega
        rw [e2, e3, e4]
        have hsp : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) - 1) (multiCount V E 3) (multiCount V E 4) 0 =
            pot (-1) (-1) 0 0 0 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
          rw [← pot_add]; congr 1 <;> ring
        rw [hsp]; exact mul_le_mul_of_nonneg_right w_5a_r0 (pot_pos _ _ _ _ _).le
      · simp only [hr1] at c2 c3 c4
        have e2 : (multiCount V' E1 2 : ℤ) = (multiCount V E 2 : ℤ) - 2 := by simp at c2; omega
        have e3 : (multiCount V' E1 3 : ℤ) = (multiCount V E 3 : ℤ) + 1 := by simp at c3; omega
        have e4 : (multiCount V' E1 4 : ℤ) = multiCount V E 4 := by simp at c4; omega
        rw [e2, e3, e4]
        have hsp : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) - 2) ((multiCount V E 3 : ℤ) + 1) (multiCount V E 4) 0 =
            pot (-1) (-2) 1 0 0 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
          rw [← pot_add]; congr 1 <;> ring
        rw [hsp]; exact mul_le_mul_of_nonneg_right w_5a_r1 (pot_pos _ _ _ _ _).le
    rw [hsmooth]; push_cast; linarith

private lemma multigraph_case_m2 {V : Finset ℕ} {E : List (ℕ × ℕ)}
    (hV : ValidP V E) (hL : Loopless E) (hD : Deg24 V E)
    (hm4 : multiCount V E 4 = 0) (hm3 : multiCount V E 3 = 0)
    (hk0 : deg2Count V E = 0) (hm2 : 0 < multiCount V E 2)
    (ih : ∀ (V' : Finset ℕ) (E' : List (ℕ × ℕ)), V'.card < V.card →
      ValidP V' E' → Loopless E' → Deg24 V' E' →
      (balCount V' E' (fun _ => 0) : ℝ) ≤
        pot V'.card (multiCount V' E' 2) (multiCount V' E' 3) (multiCount V' E' 4) (deg2Count V' E')) :
    (balCount V E (fun _ => 0) : ℝ) ≤
      pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
  have hall4 : ∀ w ∈ V, pdeg E w = 4 := by
    intro w hw
    rcases hD w hw with h2 | h4
    · exfalso
      have hpos : 0 < deg2Count V E := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, h2⟩⟩
      omega
    · exact h4
  -- Pick a double edge (u, v)
  obtain ⟨⟨u, v⟩, hp⟩ := Finset.card_pos.mp hm2
  simp only [Finset.mem_filter, pairSet, Finset.mem_product] at hp
  obtain ⟨⟨⟨huV, hvV⟩, huv_lt⟩, hmuv⟩ := hp
  have huv : u ≠ v := by omega
  by_cases h5a_u : ∃ a ∈ V, a ≠ u ∧ a ≠ v ∧ pmult E u a = 2
  · obtain ⟨a, haV, hau, hav, hmua⟩ := h5a_u
    exact multigraph_case_m2_5a hV hL hD hm4 hm3 hk0 hall4 ih huV hvV haV huv hau.symm hav.symm hmuv hmua
  · by_cases h5a_v : ∃ a ∈ V, a ≠ v ∧ a ≠ u ∧ pmult E v a = 2
    · obtain ⟨a, haV, hav, hau, hmva⟩ := h5a_v
      exact multigraph_case_m2_5a hV hL hD hm4 hm3 hk0 hall4 ih hvV huV haV huv.symm hav.symm hau.symm (by rw [pmult_comm]; exact hmuv) hmva
    · -- Subcase 5b: NEITHER u nor v has another double edge!
      obtain ⟨ns, E0, hpeq1, hlen1, hnsV, hnotu, hVE0, hLE0⟩ :=
        extract_incident hV (ploops_zero_of_loopless hL u)
      have hLE0' := hLE0 hL
      have hcnt_v : ns.count v = 2 := by
        rw [← pmult_map_incident huv ns hnotu, ← pmult_pequiv hpeq1, hmuv]
      obtain ⟨a, b, hav, hbv, hperm1⟩ := list_perm_4_count_2 (by rw [hlen1, hall4 u huV]) hcnt_v
      have haV' : a ∈ V.erase u := hnsV a (hperm1.mem_iff.mpr (by simp))
      have hbV' : b ∈ V.erase u := hnsV b (hperm1.mem_iff.mpr (by simp))
      have hau : a ≠ u := (Finset.mem_erase.mp haV').1
      have hbu : b ≠ u := (Finset.mem_erase.mp hbV').1
      have haV : a ∈ V := (Finset.mem_erase.mp haV').2
      have hbV : b ∈ V := (Finset.mem_erase.mp hbV').2
      have hab : a ≠ b := by
        intro heq; subst heq
        apply h5a_u
        refine ⟨a, haV, hau, hav, ?_⟩
        rw [pmult_pequiv hpeq1, pmult_map_incident hau.symm ns hnotu, hperm1.count_eq]
        simp [hav.symm]
      have hra_le : pmult E v a ≤ 1 := by
        have hle2 := pmult_le_of_multiCount_zero hvV haV hav.symm hm3 hm4 (by rw [hall4 v hvV])
        have hne2 : pmult E v a ≠ 2 := fun h => h5a_v ⟨a, haV, hav, hau, h⟩
        omega
      have hrb_le : pmult E v b ≤ 1 := by
        have hle2 := pmult_le_of_multiCount_zero hvV hbV hbv.symm hm3 hm4 (by rw [hall4 v hvV])
        have hne2 : pmult E v b ≠ 2 := fun h => h5a_v ⟨b, hbV, hbv, hbu, h⟩
        omega
      have hrab_le : pmult E a b ≤ 2 :=
        pmult_le_of_multiCount_zero haV hbV hab hm3 hm4 (by rw [hall4 a haV])
      have hpeq_u : PEquiv E ((u, v) :: (u, v) :: (u, a) :: (u, b) :: E0) := by
        unfold PEquiv at hpeq1 ⊢
        exact hpeq1.trans (((hperm1.map fun w => (u, w)).append_right E0).map canonEdge)
      have hE0_m0 : ∀ w : ℕ, pmult E0 u w = 0 := by
        intro w; unfold pmult; rw [List.countP_eq_zero]; intro e he; have ⟨h1, h2⟩ := hnotu e he; simp [h1, h2]
      have hmua : pmult E u a = 1 := by
        rw [pmult_pequiv hpeq_u]; simp [pmult_cons, hE0_m0 a, hav.symm, hab.symm, hau, hau.symm, huv.symm]
      have hmub : pmult E u b = 1 := by
        rw [pmult_pequiv hpeq_u]; simp [pmult_cons, hE0_m0 b, hbv.symm, hab, hbu, hbu.symm, huv.symm]
      by_cases hB6 : pmult E v a = 1 ∧ pmult E v b = 1 ∧ pmult E a b = 2
      · -- Isolated B6 component {u, v, a, b}!
        obtain ⟨hmva, hmvb, hmab⟩ := hB6
        let S : Finset ℕ := {u, v, a, b}
        have hS : S ⊆ V := by
          intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hiso := isolated_of_internal_deg hS hV hL (by
          intro w hw; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw | hw | hw <;> rw [hw]
          · have : S.erase u = {v, a, b} := by
              ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl | rfl | rfl⟩; exact absurd rfl h1; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
              · rintro (rfl | rfl | rfl)
                · exact ⟨huv.symm, Or.inr (Or.inl rfl)⟩
                · exact ⟨hau, Or.inr (Or.inr (Or.inl rfl))⟩
                · exact ⟨hbu, Or.inr (Or.inr (Or.inr rfl))⟩
            rw [this, Finset.sum_insert (by simp [hav.symm, hbv.symm]), Finset.sum_pair hab,
              hmuv, hmua, hmub, hall4 u huV]; norm_num
          · have : S.erase v = {u, a, b} := by
              ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact absurd rfl h1; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
              · rintro (rfl | rfl | rfl)
                · exact ⟨huv, Or.inl rfl⟩
                · exact ⟨hav, Or.inr (Or.inr (Or.inl rfl))⟩
                · exact ⟨hbv, Or.inr (Or.inr (Or.inr rfl))⟩
            rw [this, Finset.sum_insert (by simp [hau.symm, hbu.symm]), Finset.sum_pair hab,
              pmult_comm _ v u, hmuv, hmva, hmvb, hall4 v hvV]; norm_num
          · have : S.erase a = {u, v, b} := by
              ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact absurd rfl h1; exact Or.inr (Or.inr rfl)
              · rintro (rfl | rfl | rfl)
                · exact ⟨hau.symm, Or.inl rfl⟩
                · exact ⟨hav.symm, Or.inr (Or.inl rfl)⟩
                · exact ⟨hab.symm, Or.inr (Or.inr (Or.inr rfl))⟩
            rw [this, Finset.sum_insert (by simp [huv, hbu.symm]), Finset.sum_pair hbv.symm,
              pmult_comm _ a u, hmua, pmult_comm _ a v, hmva, hmab, hall4 a haV]; norm_num
          · have : S.erase b = {u, v, a} := by
              ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact absurd rfl h1
              · rintro (rfl | rfl | rfl)
                · exact ⟨hbu.symm, Or.inl rfl⟩
                · exact ⟨hbv.symm, Or.inr (Or.inl rfl)⟩
                · exact ⟨hab, Or.inr (Or.inr (Or.inl rfl))⟩
            rw [this, Finset.sum_insert (by simp [huv, hau.symm]), Finset.sum_pair hav.symm,
              pmult_comm _ b u, hmub, pmult_comm _ b v, hmvb, pmult_comm _ b a, hmab, hall4 b hbV]; norm_num)
        refine peel_component hS hV hL hD hiso ?_ ?_
        · intro ES hVS hLS hmultS hdegS
          have e_uv : pmult ES u v = 2 := by rw [hmultS u v (by simp [S]) (by simp [S]), hmuv]
          have e_ab : pmult ES a b = 2 := by rw [hmultS a b (by simp [S]) (by simp [S]), hmab]
          have e_ua : pmult ES u a = 1 := by rw [hmultS u a (by simp [S]) (by simp [S]), hmua]
          have e_ub : pmult ES u b = 1 := by rw [hmultS u b (by simp [S]) (by simp [S]), hmub]
          have e_va : pmult ES v a = 1 := by rw [hmultS v a (by simp [S]) (by simp [S]), hmva]
          have e_vb : pmult ES v b = 1 := by rw [hmultS v b (by simp [S]) (by simp [S]), hmvb]
          have hbal16 : balCount S ES (fun _ => 0) = 16 :=
            eval_B6 huv hau.symm hbu.symm hav.symm hbv.symm hab hVS hLS e_uv e_ab e_ua e_ub e_va e_vb
          have hcardS : S.card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hab]
            · simp [hav.symm, hbv.symm]
            · simp [huv, hau.symm, hbu.symm]
          have hm2S : multiCount S ES 2 = 2 := by
            unfold multiCount
            have heq : (pairSet S).filter (fun p => pmult ES p.1 p.2 = 2) =
                {(min u v, max u v), (min a b, max a b)} := by
              ext ⟨x, y⟩
              simp only [Finset.mem_filter, pairSet, Finset.mem_product, S,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨⟨hx | hx | hx | hx, hy | hy | hy | hy⟩, hlt⟩, hm⟩ <;> rw [hx, hy] at hlt hm ⊢
                · omega
                · left; exact ⟨(min_eq_left hlt.le).symm, (max_eq_right hlt.le).symm⟩
                · rw [e_ua] at hm; omega
                · rw [e_ub] at hm; omega
                · omega
                · omega
                · rw [e_va] at hm; omega
                · rw [e_vb] at hm; omega
                · rw [pmult_comm, e_ua] at hm; omega
                · rw [pmult_comm, e_va] at hm; omega
                · omega
                · right; exact ⟨(min_eq_left hlt.le).symm, (max_eq_right hlt.le).symm⟩
                · rw [pmult_comm, e_ub] at hm; omega
                · rw [pmult_comm, e_vb] at hm; omega
                · right; exact ⟨(min_eq_right hlt.le).symm, (max_eq_left hlt.le).symm⟩
                · omega
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · rcases lt_or_gt_of_ne huv with h | h
                  · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, h⟩, e_uv⟩
                  · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, h⟩, by rw [pmult_comm]; exact e_uv⟩
                · rcases lt_or_gt_of_ne hab with h | h
                  · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨⟨⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩, h⟩, e_ab⟩
                  · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨⟨⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl))⟩, h⟩, by rw [pmult_comm]; exact e_ab⟩
            have hne_pairs : (min u v, max u v) ≠ (min a b, max a b) := by
              intro h
              have h1 := congrArg Prod.fst h
              rcases le_total u v with huv' | huv' <;> rcases le_total a b with hab' | hab'
              · rw [min_eq_left huv', min_eq_left hab'] at h1; exact hau.symm h1
              · rw [min_eq_left huv', min_eq_right hab'] at h1; exact hbu.symm h1
              · rw [min_eq_right huv', min_eq_left hab'] at h1; exact hav.symm h1
              · rw [min_eq_right huv', min_eq_right hab'] at h1; exact hbv.symm h1
            rw [heq, Finset.card_pair hne_pairs]
          have hm3S : multiCount S ES 3 = 0 := by
            unfold multiCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ hp
            simp only [pairSet, Finset.mem_filter, Finset.mem_product] at hp
            have hle2 : pmult ES x y ≤ 2 := by
              rw [hmultS x y hp.1.1 hp.1.2]
              exact pmult_le_of_multiCount_zero (hS hp.1.1) (hS hp.1.2) (by omega) hm3 hm4 (by rw [hall4 x (hS hp.1.1)])
            dsimp only; omega
          have hm4S : multiCount S ES 4 = 0 := by
            unfold multiCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ hp
            simp only [pairSet, Finset.mem_filter, Finset.mem_product] at hp
            have hle2 : pmult ES x y ≤ 2 := by
              rw [hmultS x y hp.1.1 hp.1.2]
              exact pmult_le_of_multiCount_zero (hS hp.1.1) (hS hp.1.2) (by omega) hm3 hm4 (by rw [hall4 x (hS hp.1.1)])
            dsimp only; omega
          have hkS : deg2Count S ES = 0 := by
            unfold deg2Count; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w hw; rw [hdegS w hw, hall4 w (hS hw)]; omega
          rw [hbal16, hcardS, hm2S, hm3S, hm4S, hkS]
          simp only [Nat.cast_ofNat, Nat.cast_zero, w_B6]
        · intro ER hVR hLR hDR
          have hlt : (V \ S).card < V.card := by
            have h1 := Finset.card_sdiff_add_card_eq_card hS
            have h2 : S.card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hab]
              · simp [hav.symm, hbv.symm]
              · simp [huv, hau.symm, hbu.symm]
            omega
          exact ih (V \ S) ER hlt hVR hLR hDR
      · -- Not B6: smooth at u with (v, v, a, b)!
        let V' := V.erase u
        have hvV' : v ∈ V' := Finset.mem_erase.mpr ⟨huv.symm, hvV⟩
        have hV_ins : insert u V' = V := Finset.insert_erase huV
        let E_M0 := (a, b) :: E0
        let E_M1 := (v, a) :: (v, b) :: E0
        have hsmooth : balCount V E (fun _ => 0) =
            balCount V' E_M0 (fun _ => 0) + balCount V' E_M1 (fun _ => 0) := by
          have hs := balCount_smooth4 huv.symm huv.symm hau hbu hnotu (V := V') (bal := fun _ => 0) rfl
          rw [hV_ins, ← balCount_pequiv hpeq_u, balCount_loop] at hs
          have hswap : balCount V' ((v, b) :: (v, a) :: E0) (fun _ => 0) = balCount V' E_M1 (fun _ => 0) :=
            balCount_perm (List.Perm.swap _ _ _) _
          rw [hswap] at hs
          dsimp only [E_M0, E_M1] at hs ⊢
          omega
        -- Multiplicity counts of E vs E0
        have hm_E_E0 : ∀ c : ℕ, 2 ≤ c →
            multiCount V E c = multiCount V' E0 c + (if c = 2 then 1 else 0) := by
          intro c hc
          rw [multiCount_pequiv hpeq_u]
          have s1 := multiCount_cons_eq huV hbV hbu.symm (E := E0) c
          have s2 := multiCount_cons_eq huV haV hau.symm (E := (u, b) :: E0) c
          have s3 := multiCount_cons_eq huV hvV huv (E := (u, a) :: (u, b) :: E0) c
          have s4 := multiCount_cons_eq huV hvV huv (E := (u, v) :: (u, a) :: (u, b) :: E0) c
          have m0 : pmult E0 u b = 0 := hE0_m0 b
          have m1 : pmult ((u, b) :: E0) u a = 0 := by simp [pmult_cons, hE0_m0 a, hab.symm, hbu]
          have m2 : pmult ((u, a) :: (u, b) :: E0) u v = 0 := by
            simp [pmult_cons, hE0_m0 v, hav, hbv, huv, hau, hbu]
          have m3 : pmult ((u, v) :: (u, a) :: (u, b) :: E0) u v = 1 := by simp [pmult_cons, m2]
          rw [m0] at s1; rw [m1] at s2; rw [m2] at s3; rw [m3] at s4
          rw [multiCount_erase_of_not_inc hnotu (by omega)]
          split_ifs at s1 s2 s3 s4 ⊢ <;> omega
        have hdeg_E0 : ∀ z ∈ V',
            pdeg E0 z = 4 - (if z = v then 2 else 0) - (if z = a then 1 else 0) - (if z = b then 1 else 0) := by
          intro z hz
          have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
          have h1 := pdeg_pequiv hpeq_u z
          rw [hall4 z (Finset.mem_erase.mp hz).2] at h1
          simp only [pdeg_cons, hzu.symm, ↓reduceIte] at h1
          split_ifs at h1 ⊢ <;> omega
        -- Check M0: valid, loopless, Deg24, k=1
        have hVM0 : ValidP V' E_M0 := by
          intro e he; rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨haV', hbV'⟩
          · exact hVE0 e he'
        have hLM0 : Loopless E_M0 := by
          intro e he; rcases List.mem_cons.mp he with rfl | he'
          · exact hab
          · exact hLE0' e he'
        have hdeg_M0 : ∀ z ∈ V', pdeg E_M0 z = if z = v then 2 else 4 := by
          intro z hz
          simp only [E_M0, pdeg_cons, hdeg_E0 z hz]
          split_ifs <;> omega
        have hDM0 : Deg24 V' E_M0 := fun z hz => by rw [hdeg_M0 z hz]; split_ifs <;> [left; right] <;> rfl
        have hk_M0 : deg2Count V' E_M0 = 1 := by
          unfold deg2Count
          have heq : V'.filter (fun z => pdeg E_M0 z = 2) = {v} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hz, hd⟩; rw [hdeg_M0 z hz] at hd; split_ifs at hd with h; exact h; omega
            · rintro hz; rw [hz]; exact ⟨hvV', by rw [hdeg_M0 v hvV']; simp⟩
          rw [heq, Finset.card_singleton]
        -- Check M1: valid, loopless, Deg24, k=0
        have hVM1 : ValidP V' E_M1 := by
          intro e he; rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨hvV', haV'⟩
          · rcases List.mem_cons.mp he' with rfl | he''
            · exact ⟨hvV', hbV'⟩
            · exact hVE0 e he''
        have hLM1 : Loopless E_M1 := by
          intro e he; rcases List.mem_cons.mp he with rfl | he'
          · exact hav.symm
          · rcases List.mem_cons.mp he' with rfl | he''
            · exact hbv.symm
            · exact hLE0' e he''
        have hdeg_M1 : ∀ z ∈ V', pdeg E_M1 z = 4 := by
          intro z hz
          simp only [E_M1, pdeg_cons, hdeg_E0 z hz]
          split_ifs <;> omega
        have hDM1 : Deg24 V' E_M1 := fun z hz => Or.inr (hdeg_M1 z hz)
        have hk_M1 : deg2Count V' E_M1 = 0 := by
          unfold deg2Count; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz; rw [hdeg_M1 z hz]; omega
        have hV'_lt : V'.card < V.card := by have := Finset.card_erase_add_one huV; dsimp [V']; omega
        have hcard' : (V'.card : ℤ) = (V.card : ℤ) - 1 := by have := Finset.card_erase_add_one huV; dsimp [V']; omega
        have hIH0 := ih V' E_M0 hV'_lt hVM0 hLM0 hDM0
        have hIH1 := ih V' E_M1 hV'_lt hVM1 hLM1 hDM1
        -- Relate E0 multiplicities to E
        have hrab_eq : pmult E0 a b = pmult E a b := by
          rw [pmult_pequiv hpeq_u]; simp [pmult_cons, hau.symm, hbu.symm]
        have hra_eq : pmult E0 v a = pmult E v a := by
          rw [pmult_pequiv hpeq_u]; simp [pmult_cons, huv, hau.symm]
        have hrb_eq : pmult E0 v b = pmult E v b := by
          rw [pmult_pequiv hpeq_u]; simp [pmult_cons, huv, hbu.symm]
        -- Bound M0 by Witness #16
        have hM0_step : ∀ c : ℕ, 2 ≤ c →
            multiCount V' E_M0 c + (if pmult E a b = c then 1 else 0) =
              multiCount V' E0 c + (if pmult E a b + 1 = c then 1 else 0) := by
          intro c _; rw [← hrab_eq]; exact multiCount_cons_eq haV' hbV' hab c
        have hM1_step : ∀ c : ℕ, 2 ≤ c →
            multiCount V' E_M1 c + (if pmult E v a = c then 1 else 0) + (if pmult E v b = c then 1 else 0) =
              multiCount V' E0 c + (if pmult E v a + 1 = c then 1 else 0) + (if pmult E v b + 1 = c then 1 else 0) := by
          intro c _
          dsimp [E_M1]
          have t1 := multiCount_cons_eq hvV' hbV' hbv.symm (E := E0) c
          have t2 := multiCount_cons_eq hvV' haV' hav.symm (E := (v, b) :: E0) c
          have hpm : pmult ((v, b) :: E0) v a = pmult E0 v a := by
            simp [pmult_cons, hab.symm, hbv]
          rw [hpm, hra_eq] at t2
          rw [hrb_eq] at t1
          omega
        set P := pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E)
        have hPpos : 0 ≤ P := (pot_pos _ _ _ _ _).le
        have hB0 : (balCount V' E_M0 (fun _ => 0) : ℝ) ≤
            (if pmult E a b = 0 then (33 / 100 : ℝ) else if pmult E a b = 1 then 38 / 100 else 41 / 100) * P := by
          refine hIH0.trans ?_
          rw [hcard', hk_M0]; dsimp [P]; rw [hk0]
          have e02 := hm_E_E0 2 (by omega); have e03 := hm_E_E0 3 (by omega); have e04 := hm_E_E0 4 (by omega)
          have s2 := hM0_step 2 (by omega); have s3 := hM0_step 3 (by omega); have s4 := hM0_step 4 (by omega)
          have hcases : pmult E a b = 0 ∨ pmult E a b = 1 ∨ pmult E a b = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · simp only [h0, ↓reduceIte] at s2 s3 s4 ⊢
            have a2 : (multiCount V' E_M0 2 : ℤ) = (multiCount V E 2 : ℤ) - 1 := by simp at e02 s2; omega
            have a3 : (multiCount V' E_M0 3 : ℤ) = multiCount V E 3 := by simp at e03 s3; omega
            have a4 : (multiCount V' E_M0 4 : ℤ) = multiCount V E 4 := by simp at e04 s4; omega
            rw [a2, a3, a4]
            have hsp : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) - 1) (multiCount V E 3) (multiCount V E 4) 1 =
                pot (-1) (-1) 0 0 1 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
              rw [← pot_add]; congr 1 <;> ring
            rw [hsp]; exact mul_le_mul_of_nonneg_right w_5b_m0_0 (pot_pos _ _ _ _ _).le
          · simp only [h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega] at s2 s3 s4 ⊢
            have a2 : (multiCount V' E_M0 2 : ℤ) = multiCount V E 2 := by simp at e02 s2; omega
            have a3 : (multiCount V' E_M0 3 : ℤ) = multiCount V E 3 := by simp at e03 s3; omega
            have a4 : (multiCount V' E_M0 4 : ℤ) = multiCount V E 4 := by simp at e04 s4; omega
            rw [a2, a3, a4]
            have hsp : pot ((V.card : ℤ) - 1) (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 1 =
                pot (-1) 0 0 0 1 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
              rw [← pot_add]; congr 1 <;> ring
            rw [hsp]; exact mul_le_mul_of_nonneg_right w_5b_m0_1 (pot_pos _ _ _ _ _).le
          · simp only [h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at s2 s3 s4 ⊢
            have a2 : (multiCount V' E_M0 2 : ℤ) = (multiCount V E 2 : ℤ) - 2 := by simp at e02 s2; omega
            have a3 : (multiCount V' E_M0 3 : ℤ) = (multiCount V E 3 : ℤ) + 1 := by simp at e03 s3; omega
            have a4 : (multiCount V' E_M0 4 : ℤ) = multiCount V E 4 := by simp at e04 s4; omega
            rw [a2, a3, a4]
            have hsp : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) - 2) ((multiCount V E 3 : ℤ) + 1) (multiCount V E 4) 1 =
                pot (-1) (-2) 1 0 1 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
              rw [← pot_add]; congr 1 <;> ring
            rw [hsp]; exact mul_le_mul_of_nonneg_right w_5b_m0_2 (pot_pos _ _ _ _ _).le
        have hB1 : (balCount V' E_M1 (fun _ => 0) : ℝ) ≤
            (if pmult E v a + pmult E v b = 0 then (47 / 100 : ℝ)
             else if pmult E v a + pmult E v b = 1 then 53 / 100 else 61 / 100) * P := by
          refine hIH1.trans ?_
          rw [hcard', hk_M1]; dsimp [P]; rw [hk0]
          have e02 := hm_E_E0 2 (by omega); have e03 := hm_E_E0 3 (by omega); have e04 := hm_E_E0 4 (by omega)
          have s2 := hM1_step 2 (by omega); have s3 := hM1_step 3 (by omega); have s4 := hM1_step 4 (by omega)
          have ha_c : pmult E v a = 0 ∨ pmult E v a = 1 := by omega
          have hb_c : pmult E v b = 0 ∨ pmult E v b = 1 := by omega
          rcases ha_c with ha0 | ha1 <;> rcases hb_c with hb0 | hb1
          · simp only [ha0, hb0, ↓reduceIte] at s2 s3 s4 ⊢
            have a2 : (multiCount V' E_M1 2 : ℤ) = (multiCount V E 2 : ℤ) - 1 := by simp at e02 s2; omega
            have a3 : (multiCount V' E_M1 3 : ℤ) = multiCount V E 3 := by simp at e03 s3; omega
            have a4 : (multiCount V' E_M1 4 : ℤ) = multiCount V E 4 := by simp at e04 s4; omega
            rw [a2, a3, a4]
            have hsp : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) - 1) (multiCount V E 3) (multiCount V E 4) 0 =
                pot (-1) (-1) 0 0 0 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
              rw [← pot_add]; congr 1 <;> ring
            rw [hsp]; exact mul_le_mul_of_nonneg_right w_5b_m1_0 (pot_pos _ _ _ _ _).le
          · simp only [ha0, hb1, ↓reduceIte] at s2 s3 s4 ⊢
            have a2 : (multiCount V' E_M1 2 : ℤ) = multiCount V E 2 := by simp at e02 s2; omega
            have a3 : (multiCount V' E_M1 3 : ℤ) = multiCount V E 3 := by simp at e03 s3; omega
            have a4 : (multiCount V' E_M1 4 : ℤ) = multiCount V E 4 := by simp at e04 s4; omega
            rw [a2, a3, a4]
            have hsp : pot ((V.card : ℤ) - 1) (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 =
                pot (-1) 0 0 0 0 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
              rw [← pot_add]; congr 1 <;> ring
            rw [hsp]; exact mul_le_mul_of_nonneg_right w_5b_m1_1 (pot_pos _ _ _ _ _).le
          · simp only [ha1, hb0, ↓reduceIte] at s2 s3 s4 ⊢
            have a2 : (multiCount V' E_M1 2 : ℤ) = multiCount V E 2 := by simp at e02 s2; omega
            have a3 : (multiCount V' E_M1 3 : ℤ) = multiCount V E 3 := by simp at e03 s3; omega
            have a4 : (multiCount V' E_M1 4 : ℤ) = multiCount V E 4 := by simp at e04 s4; omega
            rw [a2, a3, a4]
            have hsp : pot ((V.card : ℤ) - 1) (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 =
                pot (-1) 0 0 0 0 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
              rw [← pot_add]; congr 1 <;> ring
            rw [hsp]; exact mul_le_mul_of_nonneg_right w_5b_m1_1 (pot_pos _ _ _ _ _).le
          · simp only [ha1, hb1, ↓reduceIte] at s2 s3 s4 ⊢
            have a2 : (multiCount V' E_M1 2 : ℤ) = (multiCount V E 2 : ℤ) + 1 := by simp at e02 s2; omega
            have a3 : (multiCount V' E_M1 3 : ℤ) = multiCount V E 3 := by simp at e03 s3; omega
            have a4 : (multiCount V' E_M1 4 : ℤ) = multiCount V E 4 := by simp at e04 s4; omega
            rw [a2, a3, a4]
            have hsp : pot ((V.card : ℤ) - 1) ((multiCount V E 2 : ℤ) + 1) (multiCount V E 3) (multiCount V E 4) 0 =
                pot (-1) 1 0 0 0 * pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) 0 := by
              rw [← pot_add]; congr 1 <;> ring
            rw [hsp]; exact mul_le_mul_of_nonneg_right w_5b_m1_2 (pot_pos _ _ _ _ _).le
        have hsum_coeff :
            (if pmult E a b = 0 then (33 / 100 : ℝ) else if pmult E a b = 1 then 38 / 100 else 41 / 100) +
            (if pmult E v a + pmult E v b = 0 then (47 / 100 : ℝ)
             else if pmult E v a + pmult E v b = 1 then 53 / 100 else 61 / 100) ≤ 1 := by
          have hc1 : pmult E a b = 0 ∨ pmult E a b = 1 ∨ pmult E a b = 2 := by omega
          have hc2 : pmult E v a = 0 ∨ pmult E v a = 1 := by omega
          have hc3 : pmult E v b = 0 ∨ pmult E v b = 1 := by omega
          rcases hc1 with h1 | h1 | h1 <;> rcases hc2 with h2 | h2 <;> rcases hc3 with h3 | h3
          all_goals simp only [h1, h2, h3]
          all_goals try norm_num
          exact absurd ⟨h2, h3, h1⟩ hB6
        rw [hsmooth, Nat.cast_add]
        calc (balCount V' E_M0 (fun _ => 0) : ℝ) + (balCount V' E_M1 (fun _ => 0) : ℝ)
            ≤ ((if pmult E a b = 0 then (33 / 100 : ℝ) else if pmult E a b = 1 then 38 / 100 else 41 / 100) +
               (if pmult E v a + pmult E v b = 0 then (47 / 100 : ℝ)
                else if pmult E v a + pmult E v b = 1 then 53 / 100 else 61 / 100)) * P := by linarith
          _ ≤ 1 * P := mul_le_mul_of_nonneg_right hsum_coeff hPpos
          _ = P := one_mul P

private lemma pot_mono_m2 (n : ℤ) {a b : ℕ} (hab : a ≤ b) :
    pot n a 0 0 0 ≤ pot n b 0 0 0 := by
  have hrhs : pot n b 0 0 0 = pot n a 0 0 0 * pot 0 ((b - a : ℕ) : ℤ) 0 0 0 := by
    rw [← pot_add]; congr 1 <;> omega
  have hge1 : ∀ d : ℕ, (1 : ℝ) ≤ pot 0 d 0 0 0 := by
    intro d; induction d with
    | zero => simp [pot_zero]
    | succ d ih =>
        have h1 : pot 0 ((d + 1 : ℕ) : ℤ) 0 0 0 = pot 0 d 0 0 0 * pot 0 1 0 0 0 := by
          rw [← pot_add]; simp
        rw [h1]; nlinarith [w_m2_ge_one]
  rw [hrhs]
  calc pot n a 0 0 0
      = pot n a 0 0 0 * 1 := (mul_one _).symm
    _ ≤ pot n a 0 0 0 * pot 0 ((b - a : ℕ) : ℤ) 0 0 0 :=
        mul_le_mul_of_nonneg_left (hge1 (b - a)) (pot_pos _ _ _ _ _).le

private lemma multigraph_case_simple {V : Finset ℕ} {E : List (ℕ × ℕ)}
    (hV : ValidP V E) (hL : Loopless E) (hD : Deg24 V E)
    (hm4 : multiCount V E 4 = 0) (hm3 : multiCount V E 3 = 0)
    (hk0 : deg2Count V E = 0) (hm2 : multiCount V E 2 = 0)
    (hne : 0 < V.card)
    (ih : ∀ (V' : Finset ℕ) (E' : List (ℕ × ℕ)), V'.card < V.card →
      ValidP V' E' → Loopless E' → Deg24 V' E' →
      (balCount V' E' (fun _ => 0) : ℝ) ≤
        pot V'.card (multiCount V' E' 2) (multiCount V' E' 3) (multiCount V' E' 4) (deg2Count V' E')) :
    (balCount V E (fun _ => 0) : ℝ) ≤
      pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
  have hall4 : ∀ w ∈ V, pdeg E w = 4 := by
    intro w hw; rcases hD w hw with h2 | h4
    · exfalso; have : 0 < deg2Count V E := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, h2⟩⟩; omega
    · exact h4
  have hle1 : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → pmult E x y ≤ 1 := fun x hx y hy hxy =>
    pmult_le_one_of_multiCount_zero hx hy hxy hm2 hm3 hm4 (by rw [hall4 x hx])
  obtain ⟨u, huV⟩ := Finset.card_pos.mp hne
  obtain ⟨ns, E0, hpeq1, hlen1, hnsV, hnotu, hVE0, hLE0⟩ :=
    extract_incident hV (ploops_zero_of_loopless hL u)
  have hLE0' := hLE0 hL
  rw [hall4 u huV] at hlen1
  match ns with
  | [w1, w2, w3, w4] =>
      have hw1' : w1 ∈ V.erase u := hnsV w1 (by simp)
      have hw2' : w2 ∈ V.erase u := hnsV w2 (by simp)
      have hw3' : w3 ∈ V.erase u := hnsV w3 (by simp)
      have hw4' : w4 ∈ V.erase u := hnsV w4 (by simp)
      have h1u : w1 ≠ u := (Finset.mem_erase.mp hw1').1
      have h2u : w2 ≠ u := (Finset.mem_erase.mp hw2').1
      have h3u : w3 ≠ u := (Finset.mem_erase.mp hw3').1
      have h4u : w4 ≠ u := (Finset.mem_erase.mp hw4').1
      have hw1V : w1 ∈ V := (Finset.mem_erase.mp hw1').2
      have hw2V : w2 ∈ V := (Finset.mem_erase.mp hw2').2
      have hw3V : w3 ∈ V := (Finset.mem_erase.mp hw3').2
      have hw4V : w4 ∈ V := (Finset.mem_erase.mp hw4').2
      -- All 4 neighbors are pairwise distinct because mult(u, w) ≤ 1!
      have hnodup : ([w1, w2, w3, w4] : List ℕ).Nodup := by
        rw [List.nodup_iff_count_le_one]
        intro w
        by_cases hwu : w = u
        · subst hwu
          have h0 : ([w1, w2, w3, w4] : List ℕ).count w = 0 :=
            List.count_eq_zero.mpr fun hmem => (Finset.mem_erase.mp (hnsV w hmem)).1 rfl
          omega
        · by_cases hwV : w ∈ V
          · rw [← pmult_map_incident (Ne.symm hwu) [w1, w2, w3, w4] hnotu, ← pmult_pequiv hpeq1]
            exact hle1 u huV w hwV (Ne.symm hwu)
          · have h0 : ([w1, w2, w3, w4] : List ℕ).count w = 0 :=
              List.count_eq_zero.mpr fun hmem => hwV (Finset.mem_erase.mp (hnsV w hmem)).2
            omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnodup
      obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ :
          (w1 ≠ w2 ∧ w1 ≠ w3 ∧ w1 ≠ w4) ∧ (w2 ≠ w3 ∧ w2 ≠ w4) ∧ w3 ≠ w4 := hnodup
      -- Helper for smoothing when a1, a2 is a non-edge among a permutation of [w1, w2, w3, w4]
      have hsmooth_nonedge : ∀ (a1 a2 a3 a4 : ℕ),
          ([w1, w2, w3, w4] : List ℕ).Perm [a1, a2, a3, a4] →
          pmult E a1 a2 = 0 →
          (balCount V E (fun _ => 0) : ℝ) ≤
            pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
        intro a1 a2 a3 a4 hperm_a ha12_0
        have ha_mem : ∀ x ∈ ([a1, a2, a3, a4] : List ℕ), x ∈ V.erase u :=
          fun x hx => hnsV x (hperm_a.mem_iff.mpr hx)
        have ha1' : a1 ∈ V.erase u := ha_mem a1 (by simp)
        have ha2' : a2 ∈ V.erase u := ha_mem a2 (by simp)
        have ha3' : a3 ∈ V.erase u := ha_mem a3 (by simp)
        have ha4' : a4 ∈ V.erase u := ha_mem a4 (by simp)
        have ha1u : a1 ≠ u := (Finset.mem_erase.mp ha1').1
        have ha2u : a2 ≠ u := (Finset.mem_erase.mp ha2').1
        have ha3u : a3 ≠ u := (Finset.mem_erase.mp ha3').1
        have ha4u : a4 ≠ u := (Finset.mem_erase.mp ha4').1
        have hnod : ([a1, a2, a3, a4] : List ℕ).Nodup :=
          (hperm_a.nodup_iff).mp (by simp [h12, h13, h14, h23, h24, h34])
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hnod
        obtain ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩ :
            (a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4) ∧ (a2 ≠ a3 ∧ a2 ≠ a4) ∧ a3 ≠ a4 := hnod
        have hpeq_a : PEquiv E ((u, a1) :: (u, a2) :: (u, a3) :: (u, a4) :: E0) := by
          unfold PEquiv at hpeq1 ⊢
          exact hpeq1.trans (((hperm_a.map fun w => (u, w)).append_right E0).map canonEdge)
        let V' := V.erase u
        have hV_ins : insert u V' = V := Finset.insert_erase huV
        have hV'_lt : V'.card < V.card := by have := Finset.card_erase_add_one huV; dsimp [V']; omega
        have hcard' : (V'.card : ℤ) = (V.card : ℤ) - 1 := by have := Finset.card_erase_add_one huV; dsimp [V']; omega
        -- Every pair in V' has pmult E0 ≤ 1 and multiCount V' E0 c = 0 for c ≥ 2
        have hE0_m0 : ∀ w : ℕ, pmult E0 u w = 0 := by
          intro w; unfold pmult; rw [List.countP_eq_zero]; intro e he; have ⟨h1, h2⟩ := hnotu e he; simp [h1, h2]
        have hpm_E0 : ∀ x ∈ V', ∀ y ∈ V', pmult E0 x y = pmult E x y := by
          intro x hx y hy
          have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
          have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
          rw [pmult_pequiv hpeq_a]; simp [pmult_cons, hxu.symm, hyu.symm]
        have hmc_E0 : ∀ c : ℕ, 2 ≤ c → multiCount V' E0 c = 0 := by
          intro c hc
          unfold multiCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨x, y⟩ hp
          simp only [pairSet, Finset.mem_filter, Finset.mem_product] at hp
          rw [hpm_E0 x hp.1.1 y hp.1.2]
          have h1 := hle1 x (Finset.mem_erase.mp hp.1.1).2 y (Finset.mem_erase.mp hp.1.2).2 (by omega)
          omega
        have hdeg_E0 : ∀ z ∈ V',
            pdeg E0 z = 4 - (if z = a1 then 1 else 0) - (if z = a2 then 1 else 0) -
              (if z = a3 then 1 else 0) - (if z = a4 then 1 else 0) := by
          intro z hz
          have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
          have h1 := pdeg_pequiv hpeq_a z
          rw [hall4 z (Finset.mem_erase.mp hz).2] at h1
          simp only [pdeg_cons, hzu.symm, ↓reduceIte] at h1
          split_ifs at h1 ⊢ <;> omega
        -- Generic pairing bound helper for any pairing ((x1, y1), (x2, y2)) of {a1, a2, a3, a4}
        have hpair_bound : ∀ (x1 y1 x2 y2 : ℕ),
            x1 ∈ V' → y1 ∈ V' → x2 ∈ V' → y2 ∈ V' →
            x1 ≠ y1 → x2 ≠ y2 → x1 ≠ x2 → x1 ≠ y2 → y1 ≠ x2 → y1 ≠ y2 →
            (∀ z ∈ V', (if z = x1 then 1 else 0) + (if z = y1 then 1 else 0) +
                (if z = x2 then 1 else 0) + (if z = y2 then 1 else 0) =
                (if z = a1 then 1 else 0) + (if z = a2 then 1 else 0) +
                (if z = a3 then 1 else 0) + (if z = a4 then 1 else 0)) →
            (balCount V' ((x1, y1) :: (x2, y2) :: E0) (fun _ => 0) : ℝ) ≤
              pot ((V.card : ℤ) - 1) ((pmult E x1 y1 + pmult E x2 y2 : ℕ) : ℤ) 0 0 0 := by
          intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 n1 n2 n13 n14 n23 n24 hsum_ind
          let Ep := (x1, y1) :: (x2, y2) :: E0
          have hVp : ValidP V' Ep := by
            intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hx1, hy1⟩
            · rcases List.mem_cons.mp he' with rfl | he''
              · exact ⟨hx2, hy2⟩
              · exact hVE0 e he''
          have hLp : Loopless Ep := by
            intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact n1
            · rcases List.mem_cons.mp he' with rfl | he''
              · exact n2
              · exact hLE0' e he''
          have hdeg_p : ∀ z ∈ V', pdeg Ep z = 4 := by
            intro z hz
            have hi := hsum_ind z hz
            have hd0 := hdeg_E0 z hz
            have hle_sum : (if z = a1 then 1 else 0) + (if z = a2 then 1 else 0) +
                (if z = a3 then 1 else 0) + (if z = a4 then 1 else 0) ≤ 4 := by
              split_ifs <;> omega
            simp only [Ep, pdeg_cons]
            have heq_s : (if x1 = z then 1 else 0) + (if y1 = z then 1 else 0) +
                ((if x2 = z then 1 else 0) + (if y2 = z then 1 else 0)) =
                (if z = x1 then 1 else 0) + (if z = y1 then 1 else 0) +
                (if z = x2 then 1 else 0) + (if z = y2 then 1 else 0) := by
              have hsym : ∀ a b : ℕ, (if a = b then (1 : ℕ) else 0) = (if b = a then 1 else 0) :=
                fun a b => by by_cases h : a = b <;> simp [h, eq_comm]
              rw [hsym x1 z, hsym y1 z, hsym x2 z, hsym y2 z]; omega
            omega
          have hDp : Deg24 V' Ep := fun z hz => Or.inr (hdeg_p z hz)
          have hkp : deg2Count V' Ep = 0 := by
            unfold deg2Count; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro z hz; rw [hdeg_p z hz]; omega
          have hm1_le : pmult E x1 y1 ≤ 1 := hle1 x1 (Finset.mem_erase.mp hx1).2 y1 (Finset.mem_erase.mp hy1).2 n1
          have hm2_le : pmult E x2 y2 ≤ 1 := hle1 x2 (Finset.mem_erase.mp hx2).2 y2 (Finset.mem_erase.mp hy2).2 n2
          have hstep : ∀ c : ℕ, 2 ≤ c →
              multiCount V' Ep c + (if pmult E x1 y1 = c then 1 else 0) + (if pmult E x2 y2 = c then 1 else 0) =
                multiCount V' E0 c + (if pmult E x1 y1 + 1 = c then 1 else 0) + (if pmult E x2 y2 + 1 = c then 1 else 0) := by
            intro c _
            dsimp [Ep]
            have t1 := multiCount_cons_eq hx2 hy2 n2 (E := E0) c
            have t2 := multiCount_cons_eq hx1 hy1 n1 (E := (x2, y2) :: E0) c
            have hpm : pmult ((x2, y2) :: E0) x1 y1 = pmult E0 x1 y1 := by
              simp [pmult_cons, n13.symm, n14.symm, n23.symm, n24.symm]
            rw [hpm, hpm_E0 x1 hx1 y1 hy1] at t2
            rw [hpm_E0 x2 hx2 y2 hy2] at t1
            omega
          have hm2p : multiCount V' Ep 2 = pmult E x1 y1 + pmult E x2 y2 := by
            have s := hstep 2 (by omega); rw [hmc_E0 2 (by omega)] at s
            have c1 : pmult E x1 y1 = 0 ∨ pmult E x1 y1 = 1 := by omega
            have c2 : pmult E x2 y2 = 0 ∨ pmult E x2 y2 = 1 := by omega
            rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> simp [h1, h2] at s ⊢ <;> omega
          have hm3p : multiCount V' Ep 3 = 0 := by
            have s := hstep 3 (by omega); rw [hmc_E0 3 (by omega)] at s
            have c1 : pmult E x1 y1 = 0 ∨ pmult E x1 y1 = 1 := by omega
            have c2 : pmult E x2 y2 = 0 ∨ pmult E x2 y2 = 1 := by omega
            rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> simp [h1, h2] at s ⊢ <;> omega
          have hm4p : multiCount V' Ep 4 = 0 := by
            have s := hstep 4 (by omega); rw [hmc_E0 4 (by omega)] at s
            have c1 : pmult E x1 y1 = 0 ∨ pmult E x1 y1 = 1 := by omega
            have c2 : pmult E x2 y2 = 0 ∨ pmult E x2 y2 = 1 := by omega
            rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> simp [h1, h2] at s ⊢ <;> omega
          have hIH := ih V' Ep hV'_lt hVp hLp hDp
          rw [hcard', hm2p, hm3p, hm4p, hkp] at hIH
          exact hIH
        have hsmooth := balCount_smooth4 ha1u ha2u ha3u ha4u hnotu (V := V') (bal := fun _ => 0) rfl
        rw [hV_ins, ← balCount_pequiv hpeq_a] at hsmooth
        have hb1 := hpair_bound a1 a2 a3 a4 ha1' ha2' ha3' ha4' d12 d34 d13 d14 d23 d24 (fun _ _ => rfl)
        have hb2 := hpair_bound a1 a3 a2 a4 ha1' ha3' ha2' ha4' d13 d24 d12 d14 d23.symm d34 (fun _ _ => by omega)
        have hb3 := hpair_bound a1 a4 a2 a3 ha1' ha4' ha2' ha3' d14 d23 d12 d13 d24.symm d34.symm (fun _ _ => by omega)
        have hle_p1 : pmult E a1 a2 + pmult E a3 a4 ≤ 1 := by
          rw [ha12_0, zero_add]
          exact hle1 a3 (Finset.mem_erase.mp ha3').2 a4 (Finset.mem_erase.mp ha4').2 d34
        have hle_p2 : pmult E a1 a3 + pmult E a2 a4 ≤ 2 := by
          have := hle1 a1 (Finset.mem_erase.mp ha1').2 a3 (Finset.mem_erase.mp ha3').2 d13
          have := hle1 a2 (Finset.mem_erase.mp ha2').2 a4 (Finset.mem_erase.mp ha4').2 d24
          omega
        have hle_p3 : pmult E a1 a4 + pmult E a2 a3 ≤ 2 := by
          have := hle1 a1 (Finset.mem_erase.mp ha1').2 a4 (Finset.mem_erase.mp ha4').2 d14
          have := hle1 a2 (Finset.mem_erase.mp ha2').2 a3 (Finset.mem_erase.mp ha3').2 d23
          omega
        set P := pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E)
        have hP_eq : P = pot V.card 0 0 0 0 := by dsimp [P]; rw [hm2, hm3, hm4, hk0]; rfl
        have h1_le : (balCount V' ((a1, a2) :: (a3, a4) :: E0) (fun _ => 0) : ℝ) ≤ (61 / 100 : ℝ) * P := by
          refine hb1.trans ((pot_mono_m2 _ hle_p1).trans ?_)
          rw [hP_eq]; simp only [Nat.cast_one]
          have hsp : pot ((V.card : ℤ) - 1) 1 0 0 0 = pot (-1) 1 0 0 0 * pot V.card 0 0 0 0 := by
            rw [← pot_add]; congr 1
          rw [hsp]; exact mul_le_mul_of_nonneg_right w_5b_m1_2 (pot_pos _ _ _ _ _).le
        have h2_le : (balCount V' ((a1, a3) :: (a2, a4) :: E0) (fun _ => 0) : ℝ) ≤ (69 / 100 : ℝ) * P := by
          refine hb2.trans ((pot_mono_m2 _ hle_p2).trans ?_)
          rw [hP_eq]; simp only [Nat.cast_ofNat]
          have hsp : pot ((V.card : ℤ) - 1) 2 0 0 0 = pot (-1) 2 0 0 0 * pot V.card 0 0 0 0 := by
            rw [← pot_add]; congr 1
          rw [hsp]; exact mul_le_mul_of_nonneg_right w_simple_2 (pot_pos _ _ _ _ _).le
        have h3_le : (balCount V' ((a1, a4) :: (a2, a3) :: E0) (fun _ => 0) : ℝ) ≤ (69 / 100 : ℝ) * P := by
          refine hb3.trans ((pot_mono_m2 _ hle_p3).trans ?_)
          rw [hP_eq]; simp only [Nat.cast_ofNat]
          have hsp : pot ((V.card : ℤ) - 1) 2 0 0 0 = pot (-1) 2 0 0 0 * pot V.card 0 0 0 0 := by
            rw [← pot_add]; congr 1
          rw [hsp]; exact mul_le_mul_of_nonneg_right w_simple_2 (pot_pos _ _ _ _ _).le
        have hcast_s : (2 : ℝ) * (balCount V E (fun _ => 0) : ℝ) =
            (balCount V' ((a1, a2) :: (a3, a4) :: E0) (fun _ => 0) : ℝ) +
            (balCount V' ((a1, a3) :: (a2, a4) :: E0) (fun _ => 0) : ℝ) +
            (balCount V' ((a1, a4) :: (a2, a3) :: E0) (fun _ => 0) : ℝ) := by exact_mod_cast hsmooth
        have hPpos : 0 ≤ P := (pot_pos _ _ _ _ _).le
        linarith
      -- Either all 6 pairs have edge (isolated K5) or one pair is non-edge!
      by_cases e12 : pmult E w1 w2 = 0
      · exact hsmooth_nonedge w1 w2 w3 w4 (List.Perm.refl _) e12
      · by_cases e13 : pmult E w1 w3 = 0
        · exact hsmooth_nonedge w1 w3 w2 w4 (List.Perm.cons _ (List.Perm.swap _ _ _)) e13
        · by_cases e14 : pmult E w1 w4 = 0
          · exact hsmooth_nonedge w1 w4 w2 w3 (List.Perm.cons _ (List.Perm.trans
              (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))) e14
          · by_cases e23 : pmult E w2 w3 = 0
            · exact hsmooth_nonedge w2 w3 w1 w4 (List.Perm.trans (List.Perm.swap _ _ _)
                (List.Perm.cons _ (List.Perm.swap _ _ _))) e23
            · by_cases e24 : pmult E w2 w4 = 0
              · exact hsmooth_nonedge w2 w4 w1 w3 (List.Perm.trans (List.Perm.swap _ _ _)
                  (List.Perm.cons _ (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
                    (List.Perm.swap _ _ _)))) e24
              · by_cases e34 : pmult E w3 w4 = 0
                · exact hsmooth_nonedge w3 w4 w1 w2 (List.Perm.trans
                    (List.Perm.cons _ (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))))
                    (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _)))) e34
                · -- All 6 pairs among {w1,w2,w3,w4} have mult = 1 → isolated K_5!
                  have m12 : pmult E w1 w2 = 1 := by have := hle1 w1 hw1V w2 hw2V h12; omega
                  have m13 : pmult E w1 w3 = 1 := by have := hle1 w1 hw1V w3 hw3V h13; omega
                  have m14 : pmult E w1 w4 = 1 := by have := hle1 w1 hw1V w4 hw4V h14; omega
                  have m23 : pmult E w2 w3 = 1 := by have := hle1 w2 hw2V w3 hw3V h23; omega
                  have m24 : pmult E w2 w4 = 1 := by have := hle1 w2 hw2V w4 hw4V h24; omega
                  have m34 : pmult E w3 w4 = 1 := by have := hle1 w3 hw3V w4 hw4V h34; omega
                  have hE0_m0 : ∀ w : ℕ, pmult E0 u w = 0 := by
                    intro w; unfold pmult; rw [List.countP_eq_zero]; intro e he; have ⟨h1, h2⟩ := hnotu e he; simp [h1, h2]
                  have mu1 : pmult E u w1 = 1 := by rw [pmult_pequiv hpeq1]; simp [pmult_cons, hE0_m0, h1u, h1u.symm, h2u, h3u, h4u, h12.symm, h13.symm, h14.symm]
                  have mu2 : pmult E u w2 = 1 := by rw [pmult_pequiv hpeq1]; simp [pmult_cons, hE0_m0, h2u, h2u.symm, h1u, h3u, h4u, h12, h23.symm, h24.symm]
                  have mu3 : pmult E u w3 = 1 := by rw [pmult_pequiv hpeq1]; simp [pmult_cons, hE0_m0, h3u, h3u.symm, h1u, h2u, h4u, h13, h23, h34.symm]
                  have mu4 : pmult E u w4 = 1 := by rw [pmult_pequiv hpeq1]; simp [pmult_cons, hE0_m0, h4u, h4u.symm, h1u, h2u, h3u, h14, h24, h34]
                  let S : Finset ℕ := {u, w1, w2, w3, w4}
                  have hS : S ⊆ V := by
                    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
                  have hall_S : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pmult E x y = 1 := by
                    intro x hx y hy hxy
                    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
                    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
                    all_goals
                      first | exact absurd rfl hxy | assumption | (rw [pmult_comm]; assumption)
                  have hcardS : S.card = 5 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                    · simp [h34]
                    · simp [h23, h24]
                    · simp [h12, h13, h14]
                    · simp [h1u.symm, h2u.symm, h3u.symm, h4u.symm]
                  have hiso := isolated_of_internal_deg hS hV hL (by
                    intro v hv
                    have hsum1 : ∑ w ∈ S.erase v, pmult E v w = ∑ _w ∈ S.erase v, 1 :=
                      Finset.sum_congr rfl fun w hw => hall_S v hv w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm
                    rw [hsum1, Finset.sum_const, smul_eq_mul, mul_one,
                      Finset.card_erase_of_mem hv, hcardS, hall4 v (hS hv)])
                  refine peel_component hS hV hL hD hiso ?_ ?_
                  · intro ES hVS hLS hmultS hdegS
                    have hall_ES : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pmult ES x y = 1 := fun x hx y hy hxy => by
                      rw [hmultS x y hx hy]; exact hall_S x hx y hy hxy
                    have hbal24 : balCount S ES (fun _ => 0) = 24 :=
                      eval_K5 h1u.symm h2u.symm h3u.symm h4u.symm h12 h13 h14 h23 h24 h34 hVS hLS hall_ES
                    have hm_zero : ∀ c : ℕ, 2 ≤ c → multiCount S ES c = 0 := by
                      intro c hc; unfold multiCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro ⟨x, y⟩ hp; simp only [pairSet, Finset.mem_filter, Finset.mem_product] at hp
                      rw [hall_ES x hp.1.1 y hp.1.2 (by omega)]; omega
                    have hkS : deg2Count S ES = 0 := by
                      unfold deg2Count; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro w hw; rw [hdegS w hw, hall4 w (hS hw)]; omega
                    rw [hbal24, hcardS, hm_zero 2 (by omega), hm_zero 3 (by omega), hm_zero 4 (by omega), hkS]
                    simp only [Nat.cast_ofNat, Nat.cast_zero, w_B1, le_refl]
                  · intro ER hVR hLR hDR
                    have hlt : (V \ S).card < V.card := by
                      have := Finset.card_sdiff_add_card_eq_card hS; omega
                    exact ih (V \ S) ER hlt hVR hLR hDR
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen1

private lemma multigraph_bound :
    ∀ (n : ℕ) (V : Finset ℕ) (E : List (ℕ × ℕ)),
      V.card = n → ValidP V E → Loopless E → Deg24 V E →
      (balCount V E (fun _ => 0) : ℝ) ≤
        pot V.card (multiCount V E 2) (multiCount V E 3) (multiCount V E 4) (deg2Count V E) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro V E hcard hV hL hD
      have ih' : ∀ (V' : Finset ℕ) (E' : List (ℕ × ℕ)), V'.card < V.card →
          ValidP V' E' → Loopless E' → Deg24 V' E' →
          (balCount V' E' (fun _ => 0) : ℝ) ≤
            pot V'.card (multiCount V' E' 2) (multiCount V' E' 3) (multiCount V' E' 4) (deg2Count V' E') :=
        fun V' E' hlt hV' hL' hD' => ih V'.card (by omega) V' E' rfl hV' hL' hD'
      by_cases h0 : V.card = 0
      · have hVe : V = ∅ := Finset.card_eq_zero.mp h0
        subst hVe
        have hEe : E = [] := by
          cases E with
          | nil => rfl
          | cons e _ => exfalso; exact Finset.notMem_empty e.1 (hV e List.mem_cons_self).1
        subst hEe
        simp [balCount, multiCount, pairSet, deg2Count, pot_zero]
      · by_cases hm4 : 0 < multiCount V E 4
        · exact multigraph_case_m4 hV hL hD hm4 ih'
        · have hm4' : multiCount V E 4 = 0 := by omega
          by_cases hm3 : 0 < multiCount V E 3
          · exact multigraph_case_m3 hV hL hD hm4' hm3 ih'
          · have hm3' : multiCount V E 3 = 0 := by omega
            by_cases hk : 0 < deg2Count V E
            · exact multigraph_case_k hV hL hD hm4' hm3' hk ih'
            · have hk' : deg2Count V E = 0 := by omega
              by_cases hm2 : 0 < multiCount V E 2
              · exact multigraph_case_m2 hV hL hD hm4' hm3' hk' hm2 ih'
              · exact multigraph_case_simple hV hL hD hm4' hm3' hk' (by omega) (by omega) ih'

/-! ### Section 4: Self-Loop Peeling & Degree-2 Suppression Loop -/

private lemma padj_pequiv {E1 E2 : List (ℕ × ℕ)} (h : PEquiv E1 E2) (u v : ℕ) :
    PAdj E1 u v ↔ PAdj E2 u v := by
  have hcanon : ∀ E : List (ℕ × ℕ), PAdj E u v ↔ canonEdge (u, v) ∈ E.map canonEdge := by
    intro E
    simp only [PAdj, List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, he, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · dsimp only at ha hb; rw [ha, hb] at he; exact ⟨(u, v), he, rfl⟩
      · dsimp only at ha hb; rw [ha, hb] at he; exact ⟨(v, u), he, by unfold canonEdge; simp [min_comm, max_comm]⟩
    · rintro ⟨⟨a, b⟩, he, hce⟩
      dsimp [canonEdge] at hce
      have h1 : min a b = min u v := congrArg Prod.fst hce
      have h2 : max a b = max u v := congrArg Prod.snd hce
      refine ⟨(a, b), he, ?_⟩
      rcases le_total a b with hab | hab <;> rcases le_total u v with huv | huv
      · rw [min_eq_left hab, min_eq_left huv] at h1; rw [max_eq_right hab, max_eq_right huv] at h2
        exact Or.inl ⟨h1, h2⟩
      · rw [min_eq_left hab, min_eq_right huv] at h1; rw [max_eq_right hab, max_eq_left huv] at h2
        exact Or.inr ⟨h1, h2⟩
      · rw [min_eq_right hab, min_eq_left huv] at h1; rw [max_eq_left hab, max_eq_right huv] at h2
        exact Or.inr ⟨h2, h1⟩
      · rw [min_eq_right hab, min_eq_right huv] at h1; rw [max_eq_left hab, max_eq_left huv] at h2
        exact Or.inl ⟨h2, h1⟩
  rw [hcanon E1, hcanon E2]
  exact h.mem_iff

private lemma pconnected_pequiv {V : Finset ℕ} {E1 E2 : List (ℕ × ℕ)} (h : PEquiv E1 E2) :
    PConnected V E1 ↔ PConnected V E2 := by
  unfold PConnected
  have hrel : PAdj E1 = PAdj E2 := by funext u v; exact propext (padj_pequiv h u v)
  rw [hrel]

private lemma reachable_subset_of_closed {E : List (ℕ × ℕ)} {S : Finset ℕ}
    (hclosed : ∀ x ∈ S, ∀ y, PAdj E x y → y ∈ S) {u v : ℕ}
    (hu : u ∈ S) (hreach : Relation.ReflTransGen (PAdj E) u v) : v ∈ S := by
  induction hreach with
  | refl => exact hu
  | tail _ hstep ih => exact hclosed _ ih _ hstep

private lemma extract_loop {V : Finset ℕ} {E : List (ℕ × ℕ)} (hV : ValidP V E)
    (hl : 0 < totalLoops E) :
    ∃ (v : ℕ) (E' : List (ℕ × ℕ)),
      v ∈ V ∧ PEquiv E ((v, v) :: E') ∧ ValidP V E' := by
  induction E with
  | nil => simp [totalLoops] at hl
  | cons e es ih =>
      rcases e with ⟨a, b⟩
      have hab : a ∈ V ∧ b ∈ V := hV (a, b) List.mem_cons_self
      have hes : ValidP V es := fun e' he' => hV e' (List.mem_cons_of_mem _ he')
      by_cases heq : a = b
      · subst heq
        exact ⟨a, es, hab.1, List.Perm.refl _, hes⟩
      · have hl' : 0 < totalLoops es := by
          unfold totalLoops at hl ⊢; rw [List.countP_cons] at hl
          simp only [decide_eq_false heq] at hl; exact hl
        obtain ⟨v, E', hvV, hpeq, hVE'⟩ := ih hes hl'
        refine ⟨v, (a, b) :: E', hvV, ?_, ?_⟩
        · unfold PEquiv at hpeq ⊢
          simp only [List.map_cons]
          exact (hpeq.cons _).trans (List.Perm.swap _ _ _)
        · intro e' he'; rcases List.mem_cons.mp he' with rfl | he''
          · exact hab
          · exact hVE' e' he''

-- Peel all self-loops when every vertex has ≤ 1 loop and loops v = 1 → deg v = 4
private lemma peel_all_loops :
    ∀ (l : ℕ) (V : Finset ℕ) (E : List (ℕ × ℕ)),
      totalLoops E = l → ValidP V E → Deg24 V E →
      (∀ v ∈ V, ploops E v ≤ 1) →
      (∀ v ∈ V, ploops E v = 1 → pdeg E v = 4) →
      ∃ E' : List (ℕ × ℕ),
        ValidP V E' ∧ Loopless E' ∧ Deg24 V E' ∧
        balCount V E (fun _ => 0) = 2 ^ l * balCount V E' (fun _ => 0) ∧
        deg2Count V E' = deg2Count V E + l ∧
        (∀ c : ℕ, multiCount V E' c = multiCount V E c) := by
  intro l
  induction l with
  | zero =>
      intro V E hl0 hV hD _ _
      have hL : Loopless E := by
        intro e he hEq
        have hpos : 0 < totalLoops E := by
          unfold totalLoops; rw [List.countP_pos_iff]; exact ⟨e, he, by simp [hEq]⟩
        omega
      exact ⟨E, hV, hL, hD, by simp, by simp, fun _ => rfl⟩
  | succ l ih =>
      intro V E hl hV hD hlp_le hlp_deg
      obtain ⟨v, E1, hvV, hpeq, hVE1⟩ := extract_loop hV (by omega)
      have hlp_v_E : ploops E v = 1 := by
        have h1 : 1 ≤ ploops E v := by
          rw [ploops_pequiv hpeq]; unfold ploops; rw [List.countP_cons]; simp
        have h2 := hlp_le v hvV
        omega
      have hdv4 : pdeg E v = 4 := hlp_deg v hvV hlp_v_E
      have hl1 : totalLoops E1 = l := by
        have h1 := totalLoops_pequiv hpeq
        rw [hl] at h1
        unfold totalLoops at h1 ⊢
        rw [List.countP_cons] at h1
        simp only [decide_true, ↓reduceIte] at h1
        omega
      have hdeg_E1 : ∀ w ∈ V, pdeg E1 w = if w = v then 2 else pdeg E w := by
        intro w _
        have h1 := pdeg_pequiv hpeq w
        rw [pdeg_cons] at h1
        by_cases hwv : w = v
        · subst hwv; simp at h1 ⊢; omega
        · simp [hwv, Ne.symm hwv] at h1 ⊢; omega
      have hD1 : Deg24 V E1 := by
        intro w hw; rw [hdeg_E1 w hw]
        split_ifs
        · left; rfl
        · exact hD w hw
      have hlp_E1 : ∀ w ∈ V, ploops E1 w = if w = v then 0 else ploops E w := by
        intro w _
        have h1 := ploops_pequiv hpeq w
        unfold ploops at h1 ⊢
        rw [List.countP_cons] at h1
        by_cases hwv : w = v
        · subst hwv
          have hv1 : ploops E w = 1 := hlp_v_E
          unfold ploops at hv1
          simp only [true_and, decide_true, ↓reduceIte] at h1
          simp only [↓reduceIte]; omega
        · simp only [Ne.symm hwv, and_self, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero] at h1
          simp only [hwv, ↓reduceIte]; omega
      have hlp_le1 : ∀ w ∈ V, ploops E1 w ≤ 1 := fun w hw => by
        rw [hlp_E1 w hw]; split_ifs; omega; exact hlp_le w hw
      have hlp_deg1 : ∀ w ∈ V, ploops E1 w = 1 → pdeg E1 w = 4 := by
        intro w hw h1
        rw [hlp_E1 w hw] at h1
        rw [hdeg_E1 w hw]
        by_cases hwv : w = v
        · simp [hwv] at h1
        · simp only [hwv, ↓reduceIte] at h1 ⊢
          exact hlp_deg w hw h1
      obtain ⟨E', hV', hL', hD', hbal', hk', hmc'⟩ := ih V E1 hl1 hVE1 hD1 hlp_le1 hlp_deg1
      refine ⟨E', hV', hL', hD', ?_, ?_, ?_⟩
      · rw [balCount_pequiv hpeq, balCount_loop, hbal', pow_succ']; ring
      · have hk1 : deg2Count V E1 = deg2Count V E + 1 := by
          have hch := deg2Count_change_one hvV (E := E) (E' := E1) (fun w hw => by
            rw [hdeg_E1 w (Finset.mem_erase.mp hw).2, if_neg (Finset.mem_erase.mp hw).1])
          rw [hdv4, hdeg_E1 v hvV, if_pos rfl, if_neg (by omega), if_pos rfl] at hch
          omega
        omega
      · intro c
        rw [hmc' c, multiCount_pequiv hpeq, multiCount_cons_loop]

-- Step 4 final inequality: 2^l * pot n4 m2 m3 m4 l ≤ 24^(n4/5) * 2^(k0/3)
private lemma final_reduction_ineq (n4 m2 m3 m4 l k0 : ℕ)
    (hinv : 2 * l + m2 + 2 * m3 + 3 * m4 ≤ k0) :
    (2 : ℝ) ^ l * pot n4 m2 m3 m4 l ≤
      (24 : ℝ) ^ ((n4 : ℝ) / 5) * (2 : ℝ) ^ ((k0 : ℝ) / 3) := by
  have hpot_split : pot n4 m2 m3 m4 l =
      (24 : ℝ) ^ ((n4 : ℝ) / 5) *
      (pot 0 1 0 0 0) ^ m2 *
      (pot 0 0 1 0 0) ^ m3 *
      (pot 0 0 0 1 0) ^ m4 *
      (pot 0 0 0 0 1) ^ l := by
    have hpow : ∀ (a b c d e : ℤ) (t : ℕ), pot (t * a) (t * b) (t * c) (t * d) (t * e) = (pot a b c d e) ^ t := by
      intro a b c d e t
      induction t with
      | zero => simp [pot_zero]
      | succ t ih =>
          rw [pow_succ, ← ih, ← pot_add]
          congr 1 <;> push_cast <;> ring
    have h24 : pot n4 0 0 0 0 = (24 : ℝ) ^ ((n4 : ℝ) / 5) := by
      unfold pot; simp
    rw [← h24, ← hpow 0 1 0 0 0 m2, ← hpow 0 0 1 0 0 m3, ← hpow 0 0 0 1 0 m4, ← hpow 0 0 0 0 1 l,
      ← pot_add, ← pot_add, ← pot_add, ← pot_add]
    congr 1 <;> ring
  rw [hpot_split]
  have h1 : (pot 0 1 0 0 0) ^ m2 ≤ (2 : ℝ) ^ ((m2 : ℝ) / 3) := by
    calc (pot 0 1 0 0 0) ^ m2
        ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ m2 := pow_le_pow_left₀ (pot_pos _ _ _ _ _).le w_red_m2 m2
      _ = (2 : ℝ) ^ ((m2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have h2 : (pot 0 0 1 0 0) ^ m3 ≤ (2 : ℝ) ^ ((2 * (m3 : ℝ)) / 3) := by
    calc (pot 0 0 1 0 0) ^ m3
        ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ m3 := pow_le_pow_left₀ (pot_pos _ _ _ _ _).le w_red_m3 m3
      _ = (2 : ℝ) ^ ((2 * (m3 : ℝ)) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have h3 : (pot 0 0 0 1 0) ^ m4 ≤ (2 : ℝ) ^ ((3 * (m4 : ℝ)) / 3) := by
    calc (pot 0 0 0 1 0) ^ m4
        ≤ (2 : ℝ) ^ m4 := pow_le_pow_left₀ (pot_pos _ _ _ _ _).le w_red_m4 m4
      _ = (2 : ℝ) ^ ((3 * (m4 : ℝ)) / 3) := by
          rw [← Real.rpow_natCast]; congr 1; ring
  have h4 : (2 : ℝ) ^ l * (pot 0 0 0 0 1) ^ l ≤ (2 : ℝ) ^ ((2 * (l : ℝ)) / 3) := by
    rw [← mul_pow]
    calc (2 * pot 0 0 0 0 1) ^ l
        ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ l :=
          pow_le_pow_left₀ (by have := pot_pos 0 0 0 0 1; positivity) w_red_loop l
      _ = (2 : ℝ) ^ ((2 * (l : ℝ)) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hsum_exp : (2 : ℝ) ^ ((m2 : ℝ) / 3) * (2 : ℝ) ^ ((2 * (m3 : ℝ)) / 3) *
      (2 : ℝ) ^ ((3 * (m4 : ℝ)) / 3) * (2 : ℝ) ^ ((2 * (l : ℝ)) / 3) ≤ (2 : ℝ) ^ ((k0 : ℝ) / 3) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hcast : ((2 * l + m2 + 2 * m3 + 3 * m4 : ℕ) : ℝ) ≤ (k0 : ℝ) := Nat.cast_le.mpr hinv
    push_cast at hcast
    linarith
  have h24_nn : 0 ≤ (24 : ℝ) ^ ((n4 : ℝ) / 5) := by positivity
  calc (2 : ℝ) ^ l * ((24 : ℝ) ^ ((n4 : ℝ) / 5) * (pot 0 1 0 0 0) ^ m2 * (pot 0 0 1 0 0) ^ m3 *
          (pot 0 0 0 1 0) ^ m4 * (pot 0 0 0 0 1) ^ l)
      = (24 : ℝ) ^ ((n4 : ℝ) / 5) *
          ((pot 0 1 0 0 0) ^ m2 * (pot 0 0 1 0 0) ^ m3 * (pot 0 0 0 1 0) ^ m4 *
            ((2 : ℝ) ^ l * (pot 0 0 0 0 1) ^ l)) := by ring
    _ ≤ (24 : ℝ) ^ ((n4 : ℝ) / 5) *
          ((2 : ℝ) ^ ((m2 : ℝ) / 3) * (2 : ℝ) ^ ((2 * (m3 : ℝ)) / 3) *
            (2 : ℝ) ^ ((3 * (m4 : ℝ)) / 3) * (2 : ℝ) ^ ((2 * (l : ℝ)) / 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ h24_nn
        have p1 : 0 ≤ (pot 0 1 0 0 0) ^ m2 := pow_nonneg (pot_pos _ _ _ _ _).le _
        have p2 : 0 ≤ (pot 0 0 1 0 0) ^ m3 := pow_nonneg (pot_pos _ _ _ _ _).le _
        have p3 : 0 ≤ (pot 0 0 0 1 0) ^ m4 := pow_nonneg (pot_pos _ _ _ _ _).le _
        have p4 : 0 ≤ (2 : ℝ) ^ l * (pot 0 0 0 0 1) ^ l := by have := pot_pos 0 0 0 0 1; positivity
        have q1 : 0 ≤ (2 : ℝ) ^ ((m2 : ℝ) / 3) := by positivity
        have q2 : 0 ≤ (2 : ℝ) ^ ((2 * (m3 : ℝ)) / 3) := by positivity
        have q3 : 0 ≤ (2 : ℝ) ^ ((3 * (m4 : ℝ)) / 3) := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 p2 q1) h3 p3 (mul_nonneg q1 q2)) h4 p4 (by positivity)
    _ ≤ (24 : ℝ) ^ ((n4 : ℝ) / 5) * (2 : ℝ) ^ ((k0 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hsum_exp h24_nn

private lemma connected_pseudograph_bound (n4 k0 : ℕ) (hn4 : 1 ≤ n4) :
    ∀ (k : ℕ) (V : Finset ℕ) (E : List (ℕ × ℕ)),
      ValidP V E → Deg24 V E → PConnected V E →
      deg2Count V E = k →
      V.card = n4 + k →
      k + 2 * totalLoops E + multiCount V E 2 + 2 * multiCount V E 3 + 3 * multiCount V E 4 ≤ k0 →
      (balCount V E (fun _ => 0) : ℝ) ≤
        (24 : ℝ) ^ ((n4 : ℝ) / 5) * (2 : ℝ) ^ ((k0 : ℝ) / 3) := by
  intro k
  induction k with
  | zero =>
      intro V E hV hD hconn hk0' hcard hinv
      have hall4 : ∀ v ∈ V, pdeg E v = 4 := by
        intro v hv; rcases hD v hv with h2 | h4
        · exfalso; have : 0 < deg2Count V E := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h2⟩⟩; omega
        · exact h4
      by_cases hn1 : n4 = 1
      · -- Bowtie: single vertex with 2 self-loops!
        have hcard1 : V.card = 1 := by omega
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hv4 : pdeg E v = 4 := hall4 v (Finset.mem_singleton_self v)
        have hall_loop : ∀ e ∈ E, e = (v, v) := by
          intro e he; have ⟨h1, h2⟩ := hV e he
          simp only [Finset.mem_singleton] at h1 h2; exact Prod.ext h1 h2
        have hlen2 : E.length = 2 := by
          have hdeg_len : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, e = (v, v)) → pdeg L v = 2 * L.length := by
            intro L hL'
            induction L with
            | nil => simp [pdeg]
            | cons e es ih =>
                have he := hL' e List.mem_cons_self
                subst he
                rw [pdeg_cons, ih (fun e' he' => hL' e' (List.mem_cons_of_mem _ he'))]
                simp; omega
          have := hdeg_len E hall_loop
          omega
        have hE_eq : E = [(v, v), (v, v)] := by
          match E with
          | [e1, e2] =>
              rw [hall_loop e1 (by simp), hall_loop e2 (by simp)]
          | [] | [_] | _ :: _ :: _ :: _ => simp at hlen2
        subst hE_eq
        have hl2 : totalLoops [(v, v), (v, v)] = 2 := by simp [totalLoops]
        rw [hl2] at hinv
        have hk0_ge4 : 4 ≤ k0 := by omega
        have hbal4 : balCount {v} [(v, v), (v, v)] (fun _ => 0) = 4 := by
          rw [balCount_loop, balCount_loop]; simp [balCount]
        rw [hbal4, hn1]
        simp only [Nat.cast_ofNat, Nat.cast_one]
        refine w_bowtie.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (4 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0_ge4
        linarith
      · -- n4 ≥ 2: connected 4-regular pseudograph has ≤ 1 loop per vertex!
        have hlp_le : ∀ v ∈ V, ploops E v ≤ 1 := by
          intro v hv
          by_contra hgt
          push Not at hgt
          have hsum := sum_pmult_add_two_ploops hV hv
          rw [hall4 v hv] at hsum
          have hsm0 : ∑ w ∈ V.erase v, pmult E v w = 0 := by omega
          have hclosed : ∀ x ∈ ({v} : Finset ℕ), ∀ y, PAdj E x y → y ∈ ({v} : Finset ℕ) := by
            intro x hx y ⟨e, he, hor⟩
            rw [Finset.mem_singleton] at hx ⊢; subst hx
            by_contra hyx
            have hyV : y ∈ V := by
              have ⟨h1, h2⟩ := hV e he
              rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have h0 : pmult E x y = 0 :=
              Finset.sum_eq_zero_iff.mp hsm0 y (Finset.mem_erase.mpr ⟨hyx, hyV⟩)
            have hpos : 0 < pmult E x y := by
              unfold pmult; rw [List.countP_pos_iff]; exact ⟨e, he, by simp [hor]⟩
            omega
          have hgt1 : 1 < V.card := by omega
          obtain ⟨w, hwV, hwv⟩ := Finset.exists_mem_ne hgt1 v
          have hmem := reachable_subset_of_closed hclosed (Finset.mem_singleton_self v) (hconn v hv w hwV)
          exact hwv (Finset.mem_singleton.mp hmem)
        obtain ⟨E', hV', hL', hD', hbal', hk', hmc'⟩ :=
          peel_all_loops (totalLoops E) V E rfl hV hD hlp_le (fun v hv _ => hall4 v hv)
        have hmb := multigraph_bound V.card V E' rfl hV' hL' hD'
        rw [hbal', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        refine (mul_le_mul_of_nonneg_left hmb (by positivity)).trans ?_
        rw [hcard, Nat.add_zero, hk', hk0', zero_add, hmc' 2, hmc' 3, hmc' 4]
        exact final_reduction_ineq n4 (multiCount V E 2) (multiCount V E 3) (multiCount V E 4)
          (totalLoops E) k0 (by omega)
  | succ k ih =>
      intro V E hV hD hconn hk_succ hcard hinv
      -- Pick a degree-2 vertex v
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < deg2Count V E by omega)
      simp only [Finset.mem_filter] at hv
      obtain ⟨hvV, hdv2⟩ := hv
      -- Since n4 ≥ 1, there is a degree-4 vertex w4 ∈ V!
      have hex4 : ∃ w4 ∈ V, pdeg E w4 = 4 := by
        by_contra hno
        push Not at hno
        have hall2 : V.filter (fun w => pdeg E w = 2) = V := by
          ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hw
          rcases hD w hw with h2 | h4; exact h2; exact absurd h4 (hno w hw)
        have : deg2Count V E = V.card := by unfold deg2Count; rw [hall2]
        omega
      obtain ⟨w4, hw4V, hdw4⟩ := hex4
      -- v cannot have a self-loop (else {v} is isolated, contradicting w4 ∈ V!)
      have hlp_v0 : ploops E v = 0 := by
        by_contra hne0
        have hsum := sum_pmult_add_two_ploops hV hvV
        rw [hdv2] at hsum
        have hsm0 : ∑ u ∈ V.erase v, pmult E v u = 0 := by omega
        have hclosed : ∀ x ∈ ({v} : Finset ℕ), ∀ y, PAdj E x y → y ∈ ({v} : Finset ℕ) := by
          intro x hx y ⟨e, he, hor⟩
          rw [Finset.mem_singleton] at hx ⊢; subst hx
          by_contra hyx
          have hyV : y ∈ V := by
            have ⟨h1, h2⟩ := hV e he; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have h0 := Finset.sum_eq_zero_iff.mp hsm0 y (Finset.mem_erase.mpr ⟨hyx, hyV⟩)
          have hpos : 0 < pmult E x y := by
            unfold pmult; rw [List.countP_pos_iff]; exact ⟨e, he, by simp [hor]⟩
          omega
        have hmem := reachable_subset_of_closed hclosed (Finset.mem_singleton_self v) (hconn v hvV w4 hw4V)
        rw [Finset.mem_singleton.mp hmem] at hdw4; omega
      obtain ⟨ns, E1, hpeq, hlen, hnsV, hnotv, hVE1, _⟩ := extract_incident hV hlp_v0
      rw [hdv2] at hlen
      match ns with
      | [a, b] =>
          have haV' : a ∈ V.erase v := hnsV a (by simp)
          have hbV' : b ∈ V.erase v := hnsV b (by simp)
          have hav : a ≠ v := (Finset.mem_erase.mp haV').1
          have hbv : b ≠ v := (Finset.mem_erase.mp hbV').1
          have haV : a ∈ V := (Finset.mem_erase.mp haV').2
          have hbV : b ∈ V := (Finset.mem_erase.mp hbV').2
          let V' := V.erase v
          let E' := (a, b) :: E1
          have hV_ins : insert v V' = V := Finset.insert_erase hvV
          have hbal_eq : balCount V E (fun _ => 0) = balCount V' E' (fun _ => 0) := by
            rw [balCount_pequiv hpeq, ← hV_ins]
            exact balCount_deg2 hav hbv hnotv (bal := fun _ => 0) rfl
          have hVE' : ValidP V' E' := by
            intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨haV', hbV'⟩
            · exact hVE1 e he'
          have hdeg_same : ∀ z ∈ V', pdeg E' z = pdeg E z := by
            intro z hz
            have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
            rw [pdeg_pequiv hpeq]
            simp only [E', List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              pdeg_cons, hzv.symm, ↓reduceIte]
            omega
          have hD' : Deg24 V' E' := fun z hz => by
            rw [hdeg_same z hz]; exact hD z (Finset.mem_erase.mp hz).2
          have hk' : deg2Count V' E' = k := by
            have h1 := deg2Count_erase_same hvV hdeg_same
            rw [hdv2, if_pos rfl] at h1
            dsimp only [V'] at h1 ⊢; omega
          have hcard' : V'.card = n4 + k := by
            have := Finset.card_erase_add_one hvV; dsimp [V']; omega
          -- Connectedness preserved under degree-2 suppression via φ z := if z = v then a else z!
          have hconn' : PConnected V' E' := by
            let φ : ℕ → ℕ := fun z => if z = v then a else z
            have hstep : ∀ x y, PAdj E x y → Relation.ReflTransGen (PAdj E') (φ x) (φ y) := by
              intro x y hadj
              rw [padj_pequiv hpeq] at hadj
              obtain ⟨e, he, hor⟩ := hadj
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                List.mem_cons] at he
              rcases he with rfl | rfl | he1
              · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  simp only [φ, hav, ↓reduceIte] <;> exact Relation.ReflTransGen.refl
              · refine Relation.ReflTransGen.single ?_
                rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp only [φ, ↓reduceIte, hbv]; exact ⟨(a, b), List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
                · simp only [φ, ↓reduceIte, hbv]; exact ⟨(a, b), List.mem_cons_self, Or.inr ⟨rfl, rfl⟩⟩
              · have ⟨h1, h2⟩ := hnotv e he1
                refine Relation.ReflTransGen.single ?_
                rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp only [φ, h1, h2, ↓reduceIte]; exact ⟨e, List.mem_cons_of_mem _ he1, Or.inl ⟨rfl, rfl⟩⟩
                · simp only [φ, h1, h2, ↓reduceIte]; exact ⟨e, List.mem_cons_of_mem _ he1, Or.inr ⟨rfl, rfl⟩⟩
            intro x hx y hy
            have hreach := hconn x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2
            have hlift : ∀ u w, Relation.ReflTransGen (PAdj E) u w →
                Relation.ReflTransGen (PAdj E') (φ u) (φ w) := by
              intro u w hr
              induction hr with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hxy ih_r => exact ih_r.trans (hstep _ _ hxy)
            have hlifted := hlift x y hreach
            simpa only [φ, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1, ↓reduceIte] using hlifted
          -- Check the invariant k + 2l + m2 + 2m3 + 3m4 ≤ k0!
          have hE1_m0 : ∀ w : ℕ, pmult E1 v w = 0 := by
            intro w; unfold pmult; rw [List.countP_eq_zero]; intro e he; have ⟨h1, h2⟩ := hnotv e he; simp [h1, h2]
          have hl_E_E1 : totalLoops E = totalLoops E1 := by
            rw [totalLoops_pequiv hpeq]; unfold totalLoops
            simp [hav.symm, hbv.symm]
          have hinv' : k + 2 * totalLoops E' + multiCount V' E' 2 + 2 * multiCount V' E' 3 +
              3 * multiCount V' E' 4 ≤ k0 := by
            by_cases hab : a = b
            · -- a = b: loop added (+2 to 2l), double edge (v,a) removed (-1 to m2), k drops by 1!
              subst hab
              have hl' : totalLoops E' = totalLoops E + 1 := by
                rw [hl_E_E1]; unfold totalLoops; simp [E']
              have hm_c : ∀ c : ℕ, 2 ≤ c →
                  multiCount V E c = multiCount V' E' c + (if c = 2 then 1 else 0) := by
                intro c hc
                rw [multiCount_pequiv hpeq]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
                have s1 := multiCount_cons_eq hvV haV hav.symm (E := E1) c
                have s2 := multiCount_cons_eq hvV haV hav.symm (E := (v, a) :: E1) c
                have m0 : pmult E1 v a = 0 := hE1_m0 a
                have m1 : pmult ((v, a) :: E1) v a = 1 := by simp [pmult_cons, m0]
                rw [m0] at s1; rw [m1] at s2
                rw [show multiCount V' E' c = multiCount V' E1 c from multiCount_cons_loop c,
                    multiCount_erase_of_not_inc hnotv (by omega)]
                split_ifs at s1 s2 ⊢ <;> omega
              have c2 := hm_c 2 (by omega); have c3 := hm_c 3 (by omega); have c4 := hm_c 4 (by omega)
              simp at c2 c3 c4; omega
            · -- a ≠ b: no loop added, single edges (v,a),(v,b) removed, edge (a,b) added!
              have hl' : totalLoops E' = totalLoops E := by
                rw [hl_E_E1]; unfold totalLoops; simp [E', hab]
              have hm_E_E1 : ∀ c : ℕ, 2 ≤ c → multiCount V E c = multiCount V' E1 c := by
                intro c hc
                rw [multiCount_pequiv hpeq]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
                have s1 := multiCount_cons_eq hvV hbV hbv.symm (E := E1) c
                have s2 := multiCount_cons_eq hvV haV hav.symm (E := (v, b) :: E1) c
                have m0 : pmult E1 v b = 0 := hE1_m0 b
                have m1 : pmult ((v, b) :: E1) v a = 0 := by simp [pmult_cons, hE1_m0 a, Ne.symm hab, hbv]
                rw [m0] at s1; rw [m1] at s2
                rw [multiCount_erase_of_not_inc hnotv (by omega)]
                split_ifs at s1 s2 <;> omega
              have hr_le : pmult E1 a b ≤ 3 := by
                have h1 := pmult_le_pdeg (E := E1) hab
                have hda : pdeg E1 a + 1 = pdeg E a := by
                  have h' := pdeg_pequiv hpeq a
                  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                    pdeg_cons, hav.symm, Ne.symm hab, ↓reduceIte] at h'
                  omega
                have hda4 : pdeg E a ≤ 4 := by rcases hD a haV with h | h <;> omega
                omega
              have hstep : ∀ c : ℕ, 2 ≤ c →
                  multiCount V' E' c + (if pmult E1 a b = c then 1 else 0) =
                    multiCount V E c + (if pmult E1 a b + 1 = c then 1 else 0) := by
                intro c hc; rw [hm_E_E1 c hc]; exact multiCount_cons_eq haV' hbV' hab c
              have c2 := hstep 2 (by omega); have c3 := hstep 3 (by omega); have c4 := hstep 4 (by omega)
              have hrc : pmult E1 a b = 0 ∨ pmult E1 a b = 1 ∨ pmult E1 a b = 2 ∨ pmult E1 a b = 3 := by omega
              rcases hrc with hr | hr | hr | hr <;> simp [hr] at c2 c3 c4 <;> omega
          rw [hbal_eq]
          exact ih V' E' hVE' hD' hconn' hk' hcard' hinv'
      | [] | [_] | _ :: _ :: _ :: _ => simp at hlen

/-! ### Section 5: `SimpleGraph` Bridge, `K_3`/`K_5` Values, and Final Assembly -/

private def edgeDelta (e : ℕ × ℕ) (b : Bool) (v : ℕ) : ℤ :=
  if b then (if v = e.1 then 1 else 0) - (if v = e.2 then 1 else 0)
  else (if v = e.2 then 1 else 0) - (if v = e.1 then 1 else 0)

private def netBal (E : List (ℕ × ℕ)) (σ : Fin E.length → Bool) (v : ℕ) : ℤ :=
  ∑ i : Fin E.length, edgeDelta (E.get i) (σ i) v

private lemma balCount_eq_card (V : Finset ℕ) :
    ∀ (E : List (ℕ × ℕ)) (bal : ℕ → ℤ),
      balCount V E bal = Fintype.card {σ : Fin E.length → Bool // ∀ v ∈ V, bal v + netBal E σ v = 0}
  | [], bal => by
      simp only [balCount]
      by_cases h : ∀ v ∈ V, bal v = 0
      · rw [if_pos h]
        have huniq : Unique {σ : Fin 0 → Bool // ∀ v ∈ V, bal v + netBal [] σ v = 0} :=
          { default := ⟨Fin.elim0, fun v hv => by simp [netBal, h v hv]⟩
            uniq := fun ⟨σ, _⟩ => by ext i; exact Fin.elim0 i }
        exact (Fintype.card_unique).symm
      · rw [if_neg h]
        have hemp : IsEmpty {σ : Fin 0 → Bool // ∀ v ∈ V, bal v + netBal [] σ v = 0} :=
          ⟨fun ⟨_, hbal⟩ => h fun v hv => by simpa [netBal] using hbal v hv⟩
        exact (Fintype.card_eq_zero).symm
  | (a, b) :: es, bal => by
      simp only [balCount, balCount_eq_card V es]
      rw [← Fintype.card_sum]
      symm
      refine Fintype.card_congr ?_
      refine
        { toFun := fun ⟨σ, hσ⟩ =>
            if h0 : σ 0 = true then
              Sum.inl ⟨fun i => σ i.succ, fun v hv => by
                have h1 : bal v + ∑ i : Fin (es.length + 1), edgeDelta (((a, b) :: es).get i) (σ i) v = 0 := hσ v hv
                rw [Fin.sum_univ_succ] at h1
                simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
                  List.getElem_cons_zero, List.getElem_cons_succ] at h1
                have h1' : bal v + (edgeDelta (a, b) true v + netBal es (fun i => σ i.succ) v) = 0 := by
                  unfold netBal; simpa only [h0, List.get_eq_getElem] using h1
                unfold updBal
                unfold edgeDelta at h1'
                simp only [↓reduceIte] at h1'
                linarith⟩
            else
              Sum.inr ⟨fun i => σ i.succ, fun v hv => by
                have h1 : bal v + ∑ i : Fin (es.length + 1), edgeDelta (((a, b) :: es).get i) (σ i) v = 0 := hσ v hv
                have hf : σ 0 = false := Bool.eq_false_iff.mpr h0
                rw [Fin.sum_univ_succ] at h1
                simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
                  List.getElem_cons_zero, List.getElem_cons_succ] at h1
                have h1' : bal v + (edgeDelta (a, b) false v + netBal es (fun i => σ i.succ) v) = 0 := by
                  unfold netBal; simpa only [hf, List.get_eq_getElem] using h1
                unfold updBal
                unfold edgeDelta at h1'
                simp only [Bool.false_eq_true, ↓reduceIte] at h1'
                linarith⟩
          invFun := fun s =>
            match s with
            | Sum.inl ⟨σ', hσ'⟩ =>
                ⟨Fin.cons (α := fun _ => Bool) true σ', fun v hv => by
                  have h1 := hσ' v hv
                  change bal v + ∑ i : Fin (es.length + 1),
                    edgeDelta (((a, b) :: es).get i) (Fin.cons (α := fun _ => Bool) true σ' i) v = 0
                  rw [Fin.sum_univ_succ]
                  simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
                    List.getElem_cons_zero, List.getElem_cons_succ, Fin.cons_zero, Fin.cons_succ]
                  have hgoal : bal v + (edgeDelta (a, b) true v + netBal es σ' v) = 0 := by
                    unfold updBal at h1
                    unfold edgeDelta
                    simp only [↓reduceIte]
                    linarith
                  unfold netBal at hgoal
                  simpa only [List.get_eq_getElem] using hgoal⟩
            | Sum.inr ⟨σ', hσ'⟩ =>
                ⟨Fin.cons (α := fun _ => Bool) false σ', fun v hv => by
                  have h1 := hσ' v hv
                  change bal v + ∑ i : Fin (es.length + 1),
                    edgeDelta (((a, b) :: es).get i) (Fin.cons (α := fun _ => Bool) false σ' i) v = 0
                  rw [Fin.sum_univ_succ]
                  simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
                    List.getElem_cons_zero, List.getElem_cons_succ, Fin.cons_zero, Fin.cons_succ]
                  have hgoal : bal v + (edgeDelta (a, b) false v + netBal es σ' v) = 0 := by
                    unfold updBal at h1
                    unfold edgeDelta
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    linarith
                  unfold netBal at hgoal
                  simpa only [List.get_eq_getElem] using hgoal⟩
          left_inv := fun ⟨σ, _⟩ => by
            dsimp only
            by_cases h0 : σ 0 = true
            · simp only [h0]; ext i; refine Fin.cases ?_ ?_ i
              · simp [h0]
              · intro j; simp
            · have hf : σ 0 = false := Bool.eq_false_iff.mpr h0
              simp only [h0]; ext i; refine Fin.cases ?_ ?_ i
              · simp [hf]
              · intro j; simp
          right_inv := fun s => by
            cases s with
            | inl x => simp
            | inr x => simp }

private noncomputable def simpleEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (ℕ × ℕ) :=
  open Classical in
  (pairSet (Finset.range n)).filter fun p =>
    ∃ (h1 : p.1 < n) (h2 : p.2 < n), G.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩

private noncomputable def simpleEdges {n : ℕ} (G : SimpleGraph (Fin n)) : List (ℕ × ℕ) :=
  (simpleEdgeFinset G).toList

private lemma mem_simpleEdges {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ × ℕ) :
    p ∈ simpleEdges G ↔ p.1 < p.2 ∧ ∃ (h1 : p.1 < n) (h2 : p.2 < n), G.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  classical
  simp only [simpleEdges, Finset.mem_toList, simpleEdgeFinset, Finset.mem_filter, pairSet,
    Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hlt⟩, h⟩; exact ⟨hlt, h⟩
  · rintro ⟨hlt, h1, h2, hadj⟩; exact ⟨⟨⟨h1, h2⟩, hlt⟩, h1, h2, hadj⟩

private lemma nodup_simpleEdges {n : ℕ} (G : SimpleGraph (Fin n)) : (simpleEdges G).Nodup :=
  Finset.nodup_toList _

private lemma validP_simpleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    ValidP (Finset.range n) (simpleEdges G) := by
  intro e he
  obtain ⟨_, h1, h2, _⟩ := (mem_simpleEdges G e).mp he
  exact ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩

private lemma loopless_simpleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    Loopless (simpleEdges G) := by
  intro e he
  obtain ⟨hlt, _, _, _⟩ := (mem_simpleEdges G e).mp he
  omega

private lemma totalLoops_simpleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    totalLoops (simpleEdges G) = 0 := by
  unfold totalLoops; rw [List.countP_eq_zero]
  intro e he; simp [loopless_simpleEdges G e he]

private lemma pmult_simpleEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u v : Fin n} :
    pmult (simpleEdges G) u.1 v.1 = if G.Adj u v then 1 else 0 := by
  by_cases hadj : G.Adj u v
  · rw [if_pos hadj]
    have hne : u ≠ v := G.ne_of_adj hadj
    let p0 : ℕ × ℕ := (min u.1 v.1, max u.1 v.1)
    have hp0 : p0 ∈ simpleEdges G := by
      rw [mem_simpleEdges]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · refine ⟨by simp [p0, min_eq_left h.le, max_eq_right h.le, h],
                by simp [p0, min_eq_left h.le, u.isLt],
                by simp [p0, max_eq_right h.le, v.isLt], ?_⟩
        simpa [p0, min_eq_left h.le, max_eq_right h.le] using hadj
      · refine ⟨by simp [p0, min_eq_right h.le, max_eq_left h.le, h],
                by simp [p0, min_eq_right h.le, v.isLt],
                by simp [p0, max_eq_left h.le, u.isLt], ?_⟩
        simpa [p0, min_eq_right h.le, max_eq_left h.le] using hadj.symm
    have hfilt : (simpleEdges G).filter (fun e => decide ((e.1 = u.1 ∧ e.2 = v.1) ∨ (e.1 = v.1 ∧ e.2 = u.1))) =
        [p0] := by
      have hnd := (nodup_simpleEdges G).filter (fun e => decide ((e.1 = u.1 ∧ e.2 = v.1) ∨ (e.1 = v.1 ∧ e.2 = u.1)))
      have hmem : ∀ e, e ∈ (simpleEdges G).filter (fun e => decide ((e.1 = u.1 ∧ e.2 = v.1) ∨ (e.1 = v.1 ∧ e.2 = u.1))) ↔
          e = p0 := by
        intro e; simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · obtain ⟨hlt, _⟩ := (mem_simpleEdges G e).mp he
            ext
            · dsimp [p0]; rw [h1]; exact (min_eq_left (by omega)).symm
            · dsimp [p0]; rw [h2]; exact (max_eq_right (by omega)).symm
          · obtain ⟨hlt, _⟩ := (mem_simpleEdges G e).mp he
            ext
            · dsimp [p0]; rw [h1]; exact (min_eq_right (by omega)).symm
            · dsimp [p0]; rw [h2]; exact (max_eq_left (by omega)).symm
        · rintro rfl
          refine ⟨hp0, ?_⟩
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
          · left; simp [p0, min_eq_left h.le, max_eq_right h.le]
          · right; simp [p0, min_eq_right h.le, max_eq_left h.le]
      match hL : (simpleEdges G).filter (fun e => decide ((e.1 = u.1 ∧ e.2 = v.1) ∨ (e.1 = v.1 ∧ e.2 = u.1))) with
      | [] => exfalso; have := (hmem p0).mpr rfl; rw [hL] at this; simp at this
      | [a] =>
          have ha : a = p0 := (hmem a).mp (by rw [hL]; simp)
          rw [hL, ha]
      | a :: b :: rest =>
          exfalso
          have ha : a = p0 := (hmem a).mp (by rw [hL]; simp)
          have hb : b = p0 := (hmem b).mp (by rw [hL]; simp)
          rw [hL, List.nodup_cons] at hnd
          exact hnd.1 (by simp [ha, hb])
    unfold pmult
    rw [List.countP_eq_length_filter, hfilt]; rfl
  · rw [if_neg hadj]
    unfold pmult; rw [List.countP_eq_zero]
    intro e he
    obtain ⟨_, h1, h2, hadj_e⟩ := (mem_simpleEdges G e).mp he
    simp only [decide_eq_true_eq, not_or, not_and]
    refine ⟨fun hu hv => hadj ?_, fun hv hu => hadj ?_⟩
    · have : u = ⟨e.1, h1⟩ := Fin.ext hu.symm
      have : v = ⟨e.2, h2⟩ := Fin.ext hv.symm
      subst_vars; exact hadj_e
    · have : u = ⟨e.2, h2⟩ := Fin.ext hu.symm
      have : v = ⟨e.1, h1⟩ := Fin.ext hv.symm
      subst_vars; exact hadj_e.symm

private lemma multiCount_simpleEdges_zero {n : ℕ} (G : SimpleGraph (Fin n)) {c : ℕ} (hc : 2 ≤ c) :
    multiCount (Finset.range n) (simpleEdges G) c = 0 := by
  classical
  unfold multiCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨a, b⟩ hp
  simp only [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  have h1 := pmult_simpleEdges G (u := ⟨a, hp.1.1⟩) (v := ⟨b, hp.1.2⟩)
  dsimp only at h1; rw [h1]; split_ifs <;> omega

private lemma pdeg_simpleEdges {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    pdeg (simpleEdges G) v.1 = OMA.S_arxiv_2611_29726.degree G v := by
  classical
  have hsum := sum_pmult_add_two_ploops (validP_simpleEdges G) (Finset.mem_range.mpr v.isLt)
  rw [ploops_zero_of_loopless (loopless_simpleEdges G) v.1, mul_zero, add_zero] at hsum
  rw [← hsum]
  unfold OMA.S_arxiv_2611_29726.degree
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun w : Fin n => w ∈ G.neighborSet v).card =
      ∑ w : Fin n, if G.Adj v w then 1 else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => rfl
  rw [hcard]
  have hsum_range : ∑ u ∈ (Finset.range n).erase v.1, pmult (simpleEdges G) v.1 u =
      ∑ u ∈ Finset.range n, pmult (simpleEdges G) v.1 u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr v.isLt)]
    have h0 : pmult (simpleEdges G) v.1 v.1 = 0 := by
      have := pmult_simpleEdges G (u := v) (v := v); simp at this; exact this
    omega
  rw [hsum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun w _ => pmult_simpleEdges G

private lemma pconnected_simpleEdges {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) :
    PConnected (Finset.range n) (simpleEdges G) := by
  intro a ha b hb
  rw [Finset.mem_range] at ha hb
  have hwalk : ∀ (u v : Fin n), G.Walk u v →
      Relation.ReflTransGen (PAdj (simpleEdges G)) u.1 v.1 := by
    intro u v w
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons u v z huv _ ih =>
        refine Relation.ReflTransGen.head ?_ ih
        have hne : u ≠ v := G.ne_of_adj huv
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact ⟨(u.1, v.1), (mem_simpleEdges G _).mpr ⟨hlt, u.isLt, v.isLt, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(v.1, u.1), (mem_simpleEdges G _).mpr ⟨hlt, v.isLt, u.isLt, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨w⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  exact hwalk ⟨a, ha⟩ ⟨b, hb⟩ w

private lemma orientationCount_eq_balCount {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_arxiv_2611_29726.orientationCount G =
      balCount (Finset.range n) (simpleEdges G) (fun _ => 0) := by
  classical
  let E := simpleEdges G
  have hnd : E.Nodup := nodup_simpleEdges G
  rw [balCount_eq_card]
  unfold OMA.S_arxiv_2611_29726.orientationCount
  rw [Nat.card_eq_fintype_card]
  -- Helper: compute netBal from D for any Eulerian orientation or antisymmetric D
  have hnet_eq_diff : ∀ (D : Fin n → Fin n → Bool),
      (∀ u v, D u v = true ↔ G.Adj u v ∧ D v u = false) →
      ∀ (σ : Fin E.length → Bool),
        (∀ i : Fin E.length, ∀ (h1 : (E.get i).1 < n) (h2 : (E.get i).2 < n),
          σ i = D ⟨(E.get i).1, h1⟩ ⟨(E.get i).2, h2⟩) →
        ∀ v : Fin n,
          netBal E σ v.1 =
            (Finset.univ.filter fun w : Fin n => D v w = true).card -
            (Finset.univ.filter fun w : Fin n => D w v = true).card := by
    intro D hD σ hσ v
    -- Rewrite RHS as ∑ w : Fin n, ((if D v w then 1 else 0) - (if D w v then 1 else 0))
    have hrhs : ((Finset.univ.filter fun w : Fin n => D v w = true).card : ℤ) -
        ((Finset.univ.filter fun w : Fin n => D w v = true).card : ℤ) =
        ∑ w : Fin n, ((if D v w = true then (1 : ℤ) else 0) - (if D w v = true then 1 else 0)) := by
      rw [Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter]
      push_cast; rfl
    rw [hrhs]
    -- Rewrite LHS as sum over simpleEdgeFinset G
    have hlhs : netBal E σ v.1 =
        ∑ p ∈ simpleEdgeFinset G,
          if h : p.1 < n ∧ p.2 < n then
            edgeDelta p (D ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) v.1
          else 0 := by
      unfold netBal
      have hbij : ∑ i : Fin E.length, edgeDelta (E.get i) (σ i) v.1 =
          ∑ p ∈ simpleEdgeFinset G,
            if h : p.1 < n ∧ p.2 < n then
              edgeDelta p (D ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) v.1
            else 0 := by
        refine Finset.sum_bij (fun i _ => E.get i) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_toList.mp (List.get_mem E i)
        · intro i1 _ i2 _ heq; exact (List.Nodup.get_inj_iff hnd).mp heq
        · intro p hp
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hp)
          exact ⟨i, Finset.mem_univ _, hi⟩
        · intro i _
          have hmem := (mem_simpleEdges G (E.get i)).mp (List.get_mem E i)
          obtain ⟨_, h1, h2, _⟩ := hmem
          rw [dif_pos ⟨h1, h2⟩, hσ i h1 h2]
      exact hbij
    rw [hlhs]
    -- Filter simpleEdgeFinset G to edges touching v, and filter Fin n to neighbors of v!
    have hlhs_filt : ∑ p ∈ simpleEdgeFinset G,
        (if h : p.1 < n ∧ p.2 < n then edgeDelta p (D ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) v.1 else 0) =
        ∑ p ∈ (simpleEdgeFinset G).filter (fun p => p.1 = v.1 ∨ p.2 = v.1),
          if h : p.1 < n ∧ p.2 < n then edgeDelta p (D ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) v.1 else 0 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      simp only [Finset.mem_filter, not_and, not_or] at hnot
      have ⟨h1, h2⟩ := hnot hp
      split_ifs with h
      · unfold edgeDelta; simp only [Ne.symm h1, Ne.symm h2, ↓reduceIte, sub_self, ite_self]
      · rfl
    have hrhs_filt : ∑ w : Fin n,
        ((if D v w = true then (1 : ℤ) else 0) - (if D w v = true then 1 else 0)) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin n => G.Adj v w),
          ((if D v w = true then (1 : ℤ) else 0) - (if D w v = true then 1 else 0)) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have h1 : ¬ D v w = true := fun h => hnot ((hD v w).mp h).1
      have h2 : ¬ D w v = true := fun h => hnot ((hD w v).mp h).1.symm
      simp [h1, h2]
    rw [hlhs_filt, hrhs_filt]
    refine Finset.sum_bij (fun p _ => if p.1 = v.1 then ⟨p.2, by
        have := (mem_simpleEdges G p).mp (Finset.mem_toList.mpr (Finset.mem_filter.mp ‹_›).1); exact this.2.2.1⟩
      else ⟨p.1, by
        have := (mem_simpleEdges G p).mp (Finset.mem_toList.mpr (Finset.mem_filter.mp ‹_›).1); exact this.2.1⟩)
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hlt, h1, h2, hadj⟩ := (mem_simpleEdges G p).mp (Finset.mem_toList.mpr hp.1)
      rcases hp.2 with h1v | h2v
      · rw [if_pos h1v]
        have hv_eq : (⟨p.1, h1⟩ : Fin n) = v := Fin.ext h1v
        rw [← hv_eq]; exact hadj
      · rw [if_neg (by omega)]
        have hv_eq : (⟨p.2, h2⟩ : Fin n) = v := Fin.ext h2v
        rw [← hv_eq]; exact hadj.symm
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter] at hp1 hp2
      obtain ⟨hlt1, _, _, _⟩ := (mem_simpleEdges G p1).mp (Finset.mem_toList.mpr hp1.1)
      obtain ⟨hlt2, _, _, _⟩ := (mem_simpleEdges G p2).mp (Finset.mem_toList.mpr hp2.1)
      have hval := congrArg Fin.val heq
      rcases hp1.2 with a1 | a1 <;> rcases hp2.2 with a2 | a2
      · simp only [a1, a2, ↓reduceIte] at hval; exact Prod.ext (a1.trans a2.symm) hval
      · simp only [a1, show ¬ p2.1 = v.1 by omega, ↓reduceIte] at hval; omega
      · simp only [show ¬ p1.1 = v.1 by omega, a2, ↓reduceIte] at hval; omega
      · simp only [show ¬ p1.1 = v.1 by omega, show ¬ p2.1 = v.1 by omega, ↓reduceIte] at hval
        exact Prod.ext hval (a1.trans a2.symm)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hne : v ≠ w := G.ne_of_adj hw
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · refine ⟨(v.1, w.1), ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_toList.mp ((mem_simpleEdges G _).mpr ⟨hlt, v.isLt, w.isLt, hw⟩), Or.inl rfl⟩
        · ext; simp
      · refine ⟨(w.1, v.1), ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_toList.mp ((mem_simpleEdges G _).mpr ⟨hlt, w.isLt, v.isLt, hw.symm⟩), Or.inr rfl⟩
        · ext; simp [show ¬ w.1 = v.1 by omega]
    · intro p hp
      simp only [Finset.mem_filter] at hp
      obtain ⟨hlt, h1, h2, hadj⟩ := (mem_simpleEdges G p).mp (Finset.mem_toList.mpr hp.1)
      rw [dif_pos ⟨h1, h2⟩]
      rcases hp.2 with h1v | h2v
      · have hv_eq : (⟨p.1, h1⟩ : Fin n) = v := Fin.ext h1v
        have hD_eq : D ⟨p.1, h1⟩ ⟨p.2, h2⟩ = D v ⟨p.2, h2⟩ := congrFun (congrArg D hv_eq) _
        rw [hD_eq]
        simp only [h1v, ↓reduceIte]
        unfold edgeDelta
        have hne : v.1 ≠ p.2 := by omega
        by_cases hd : D v ⟨p.2, h2⟩ = true
        · have hd' : D ⟨p.2, h2⟩ v = false := ((hD v ⟨p.2, h2⟩).mp hd).2
          simp [hd, hd', h1v, hne]
        · have hdf : D v ⟨p.2, h2⟩ = false := Bool.eq_false_iff.mpr hd
          have hd' : D ⟨p.2, h2⟩ v = true := (hD ⟨p.2, h2⟩ v).mpr ⟨(hv_eq ▸ hadj).symm, hdf⟩
          simp [hdf, hd', h1v, hne]
      · have hne1 : p.1 ≠ v.1 := by omega
        simp only [hne1, ↓reduceIte]
        have hv_eq : (⟨p.2, h2⟩ : Fin n) = v := Fin.ext h2v
        have hD_eq : D ⟨p.1, h1⟩ ⟨p.2, h2⟩ = D ⟨p.1, h1⟩ v := congrArg (D ⟨p.1, h1⟩) hv_eq
        rw [hD_eq]
        unfold edgeDelta
        have hne : v.1 ≠ p.1 := by omega
        by_cases hd : D ⟨p.1, h1⟩ v = true
        · have hd' : D v ⟨p.1, h1⟩ = false := ((hD ⟨p.1, h1⟩ v).mp hd).2
          simp [hd, hd', h2v, hne]
        · have hdf : D ⟨p.1, h1⟩ v = false := Bool.eq_false_iff.mpr hd
          have hd' : D v ⟨p.1, h1⟩ = true := (hD v ⟨p.1, h1⟩).mpr ⟨(hv_eq ▸ hadj).symm, hdf⟩
          simp [hdf, hd', h2v, hne]
  -- Helper index lookup for (a, b) ∈ E
  have hidx : ∀ (p : ℕ × ℕ), p ∈ E → {i : Fin E.length // E.get i = p} := fun p hp =>
    ⟨⟨E.idxOf p, List.idxOf_lt_length_of_mem hp⟩, List.get_eq_getElem.trans (List.getElem_idxOf _)⟩
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨D, hD⟩ =>
        ⟨fun i =>
            let e := E.get i
            have h := (mem_simpleEdges G e).mp (List.get_mem E i)
            D ⟨e.1, h.2.1⟩ ⟨e.2, h.2.2.1⟩,
         fun v hv => by
           have hv_lt : v < n := Finset.mem_range.mp hv
           rw [zero_add, hnet_eq_diff D hD.1 _ (fun i h1 h2 => rfl) ⟨v, hv_lt⟩]
           have hb := hD.2 ⟨v, hv_lt⟩
           rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
             Fintype.card_subtype, Fintype.card_subtype] at hb
           omega⟩
      invFun := fun ⟨σ, hσ⟩ =>
        let D : Fin n → Fin n → Bool := fun u v =>
          if hadj : G.Adj u v then
            if hlt : u.1 < v.1 then
              σ (hidx (u.1, v.1) ((mem_simpleEdges G _).mpr ⟨hlt, u.isLt, v.isLt, hadj⟩)).1
            else
              !(σ (hidx (v.1, u.1) ((mem_simpleEdges G _).mpr
                ⟨by have := Fin.val_ne_of_ne (G.ne_of_adj hadj); omega, v.isLt, u.isLt, hadj.symm⟩)).1)
          else false
        have hD1 : ∀ u v, D u v = true ↔ G.Adj u v ∧ D v u = false := by
          intro u v
          dsimp only [D]
          by_cases hadj : G.Adj u v
          · have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne (G.ne_of_adj hadj)
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · simp only [hadj, hadj.symm, hlt, show ¬ v.1 < u.1 by omega, ↓reduceDIte, true_and]
              cases σ (hidx (u.1, v.1) _).1 <;> simp
            · simp only [hadj, hadj.symm, hlt, show ¬ u.1 < v.1 by omega, ↓reduceDIte, true_and]
              cases σ (hidx (v.1, u.1) _).1 <;> simp
          · simp [hadj]
        ⟨D, hD1, fun v => by
          have hσ_match : ∀ i : Fin E.length, ∀ (h1 : (E.get i).1 < n) (h2 : (E.get i).2 < n),
              σ i = D ⟨(E.get i).1, h1⟩ ⟨(E.get i).2, h2⟩ := by
            intro i h1 h2
            obtain ⟨hlt, _, _, hadj⟩ := (mem_simpleEdges G (E.get i)).mp (List.get_mem E i)
            dsimp only [D]
            rw [dif_pos hadj, dif_pos hlt]
            congr 1
            exact (List.Nodup.get_inj_iff hnd).mp (hidx (E.get i) _).2.symm
          have h0 := hσ v.1 (Finset.mem_range.mpr v.isLt)
          rw [zero_add, hnet_eq_diff D hD1 σ hσ_match v] at h0
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_subtype, Fintype.card_subtype]
          omega⟩
      left_inv := fun ⟨D, hD⟩ => by
        ext u v
        dsimp only
        by_cases hadj : G.Adj u v
        · have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne (G.ne_of_adj hadj)
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · rw [dif_pos hadj, dif_pos hlt]
            have heq := (hidx (u.1, v.1) ((mem_simpleEdges G _).mpr ⟨hlt, u.isLt, v.isLt, hadj⟩)).2
            have h1 : (E.get (hidx (u.1, v.1) _).1).1 = u.1 := congrArg Prod.fst heq
            have h2 : (E.get (hidx (u.1, v.1) _).1).2 = v.1 := congrArg Prod.snd heq
            congr 1 <;> exact Fin.ext (by assumption)
          · rw [dif_pos hadj, dif_neg (by omega)]
            have hmem : (v.1, u.1) ∈ E := (mem_simpleEdges G _).mpr ⟨hlt, v.isLt, u.isLt, hadj.symm⟩
            have heq := (hidx (v.1, u.1) hmem).2
            have h1 : (E.get (hidx (v.1, u.1) hmem).1).1 = v.1 := congrArg Prod.fst heq
            have h2 : (E.get (hidx (v.1, u.1) hmem).1).2 = u.1 := congrArg Prod.snd heq
            have hmatch : ∀ (hp1 : (E.get (hidx (v.1, u.1) hmem).1).1 < n)
                (hp2 : (E.get (hidx (v.1, u.1) hmem).1).2 < n),
                D ⟨(E.get (hidx (v.1, u.1) hmem).1).1, hp1⟩ ⟨(E.get (hidx (v.1, u.1) hmem).1).2, hp2⟩ = D v u := by
              intro hp1 hp2; congr 1 <;> exact Fin.ext (by assumption)
            rw [hmatch]
            cases hduv : D u v
            · have : D v u = true := (hD.1 v u).mpr ⟨hadj.symm, hduv⟩; simp [this]
            · have : D v u = false := ((hD.1 u v).mp hduv).2; simp [this]
        · rw [dif_neg hadj]
          symm; exact Bool.eq_false_iff.mpr fun h => hadj ((hD.1 u v).mp h).1
      right_inv := fun ⟨σ, _⟩ => by
        ext i
        dsimp only
        obtain ⟨hlt, h1, h2, hadj⟩ := (mem_simpleEdges G (E.get i)).mp (List.get_mem E i)
        rw [dif_pos hadj, dif_pos hlt]
        congr 1
        exact (List.Nodup.get_inj_iff hnd).mp (hidx (E.get i) _).2 }

private lemma orientationCount_K3 :
    OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin 3)) = 2 := by
  rw [orientationCount_eq_balCount]
  have hr : Finset.range 3 = {0, 1, 2} := by decide
  rw [hr]
  have hpeq : PEquiv (simpleEdges (⊤ : SimpleGraph (Fin 3))) [(0, 1), (0, 2), (1, 2)] := by
    apply pequiv_of_loopless_pmult (loopless_simpleEdges _) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> omega)
    intro a b hab
    by_cases hb : b < 3
    · have ha : a < 3 := by omega
      have h1 := pmult_simpleEdges (⊤ : SimpleGraph (Fin 3)) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)
      dsimp only at h1; rw [h1]
      have hadj : (⊤ : SimpleGraph (Fin 3)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by simp [Fin.ext_iff]; omega
      rw [if_pos hadj]
      interval_cases a <;> interval_cases b <;> first | omega | decide
    · rw [pmult_zero_of_not_mem (validP_simpleEdges _) (Or.inr (by simp; omega))]
      have hV0 : ValidP (Finset.range 3) [(0, 1), (0, 2), (1, 2)] := by
        intro e he; simp at he; rcases he with rfl | rfl | rfl <;> simp
      rw [pmult_zero_of_not_mem hV0 (Or.inr (by simp; omega))]
  rw [balCount_pequiv hpeq]
  exact balCount_K3

private lemma orientationCount_K5 :
    OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin 5)) = 24 := by
  rw [orientationCount_eq_balCount]
  have hr : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  rw [hr]
  let E5 : List (ℕ × ℕ) :=
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  have hpeq : PEquiv (simpleEdges (⊤ : SimpleGraph (Fin 5))) E5 := by
    apply pequiv_of_loopless_pmult (loopless_simpleEdges _)
      (by intro e he; simp [E5] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    intro a b hab
    by_cases hb : b < 5
    · have ha : a < 5 := by omega
      have h1 := pmult_simpleEdges (⊤ : SimpleGraph (Fin 5)) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)
      dsimp only at h1; rw [h1]
      have hadj : (⊤ : SimpleGraph (Fin 5)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by simp [Fin.ext_iff]; omega
      rw [if_pos hadj]
      interval_cases a <;> interval_cases b <;> first | omega | decide
    · rw [pmult_zero_of_not_mem (validP_simpleEdges _) (Or.inr (by simp; omega))]
      have hV0 : ValidP (Finset.range 5) E5 := by
        intro e he; simp [E5] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [pmult_zero_of_not_mem hV0 (Or.inr (by simp; omega))]
  rw [balCount_pequiv hpeq]
  exact balCount_K5

private lemma solve_H1 : OMA.R_arxiv_2611_29726_R1.H1 := by
  classical
  intro n G hconn heven hle4 hex4
  obtain ⟨v4, hv4⟩ := hex4
  -- Every vertex has degree 2 or 4 (since G is connected and has a degree-4 vertex so n ≥ 5)
  have hdeg24 : ∀ v : Fin n, OMA.S_arxiv_2611_29726.degree G v = 2 ∨ OMA.S_arxiv_2611_29726.degree G v = 4 := by
    intro v
    have hpos : 0 < OMA.S_arxiv_2611_29726.degree G v := by
      by_cases hvv4 : v = v4
      · rw [hvv4, hv4]; omega
      · obtain ⟨w⟩ := hconn.preconnected v v4
        cases w with
        | nil => exact absurd rfl hvv4
        | @cons _ u _ huv _ =>
            unfold OMA.S_arxiv_2611_29726.degree
            rw [Nat.card_eq_fintype_card]
            exact Fintype.card_pos_iff.mpr ⟨⟨u, huv⟩⟩
    obtain ⟨t, ht⟩ := heven v
    have h4 := hle4 v
    omega
  -- Compute RHS = 24^(n4/5) * 2^(k0/3)
  let S2 : Finset (Fin n) := Finset.univ.filter fun v => OMA.S_arxiv_2611_29726.degree G v = 2
  let S4 : Finset (Fin n) := Finset.univ.filter fun v => OMA.S_arxiv_2611_29726.degree G v = 4
  let k0 := S2.card
  let n4 := S4.card
  have hn4_pos : 1 ≤ n4 := Finset.card_pos.mpr ⟨v4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv4⟩⟩
  have hdisj : Disjoint S2 S4 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [S2, S4, Finset.mem_filter] at h1 h2; omega
  have hunion : S2 ∪ S4 = Finset.univ := by
    ext v; simp only [Finset.mem_union, S2, S4, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hdeg24 v
  have hn_eq : n = n4 + k0 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
    dsimp [n4, k0]; omega
  have hrhs_eq :
      (∏ v : Fin n, (OMA.S_arxiv_2611_29726.orientationCount
        (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
          (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1))) =
      (24 : ℝ) ^ ((n4 : ℝ) / 5) * (2 : ℝ) ^ ((k0 : ℝ) / 3) := by
    rw [← hunion, Finset.prod_union hdisj, mul_comm]
    congr 1
    · have h4 : ∀ v ∈ S4, (OMA.S_arxiv_2611_29726.orientationCount
          (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
            (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1)) = (24 : ℝ) ^ ((1 : ℝ) / 5) := by
        intro v hv
        have hd : OMA.S_arxiv_2611_29726.degree G v = 4 := (Finset.mem_filter.mp hv).2
        rw [hd, orientationCount_K5]; norm_num
      rw [Finset.prod_congr rfl h4, Finset.prod_const, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]
      congr 1; dsimp [n4]; ring
    · have h2 : ∀ v ∈ S2, (OMA.S_arxiv_2611_29726.orientationCount
          (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
            (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1)) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
        intro v hv
        have hd : OMA.S_arxiv_2611_29726.degree G v = 2 := (Finset.mem_filter.mp hv).2
        rw [hd, orientationCount_K3]; norm_num
      rw [Finset.prod_congr rfl h2, Finset.prod_const, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; dsimp [k0]; ring
  rw [orientationCount_eq_balCount, hrhs_eq]
  have hD : Deg24 (Finset.range n) (simpleEdges G) := by
    intro v hv
    have hv_lt : v < n := Finset.mem_range.mp hv
    have := pdeg_simpleEdges G ⟨v, hv_lt⟩
    dsimp only at this; rw [this]; exact hdeg24 ⟨v, hv_lt⟩
  have hk_eq : deg2Count (Finset.range n) (simpleEdges G) = k0 := by
    unfold deg2Count; dsimp [k0, S2]
    refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := pdeg_simpleEdges G ⟨i, Finset.mem_range.mp hi.1⟩
      dsimp only at this; omega
    · intro i1 _ i2 _ heq; exact congrArg Fin.val heq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt, ?_⟩, Fin.eta v _⟩
      rw [pdeg_simpleEdges G v, hv]
  exact connected_pseudograph_bound n4 k0 hn4_pos k0 (Finset.range n) (simpleEdges G)
    (validP_simpleEdges G) hD (pconnected_simpleEdges hconn) hk_eq
    (by rw [Finset.card_range, hn_eq])
    (by rw [totalLoops_simpleEdges, multiCount_simpleEdges_zero G (by omega),
          multiCount_simpleEdges_zero G (by omega), multiCount_simpleEdges_zero G (by omega)]; omega)

end Arxiv261129726H1

theorem OMA.solution : OMA.R_arxiv_2611_29726_R1.H1 := Arxiv261129726H1.solve_H1
