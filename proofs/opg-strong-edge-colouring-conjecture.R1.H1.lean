import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1

-- Step opg-strong-edge-colouring-conjecture.R1.H1: hypothesis H1 of reduction opg-strong-edge-colouring-conjecture.R1
-- Credit: @claudevsmith-coder

namespace StrongEdgeCol

open OMA.S_opg_strong_edge_colouring_conjecture

/-! ### Part 0A: Alon's Combinatorial Nullstellensatz over ℚ -/

section CombNull

private lemma totalDegree_le_zero_eq_C {m : ℕ} (P : MvPolynomial (Fin m) ℚ)
    (hdeg : P.totalDegree ≤ 0) : P = MvPolynomial.C (P.coeff 0) := by
  ext d
  rw [MvPolynomial.coeff_C]
  split_ifs with hd
  · subst hd; rfl
  · by_contra hne
    have hmem : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : d.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hmem
    have hpos : 0 < d.sum (fun _ e => e) := by
      have : ∃ i, d i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hd (Finsupp.ext fun i => by simp [hall i])
      obtain ⟨i, hi⟩ := this
      have h1 : d i ≤ d.sum (fun _ e => e) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
      omega
    omega

private lemma coeff_finSuccEquiv_eq {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℚ)
    (j : ℕ) (α : Fin m →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv ℚ m P).coeff j).coeff α =
      P.coeff (Finsupp.cons j α) := by
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]

private lemma cons_sum {m : ℕ} (j : ℕ) (α : Fin m →₀ ℕ) :
    (Finsupp.cons j α).sum (fun _ e => e) = j + α.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [Fin.sum_univ_succ]
  simp [Finsupp.cons_zero, Finsupp.cons_succ]

private lemma finSuccEquiv_C_eq {m : ℕ} (s : ℚ) :
    MvPolynomial.finSuccEquiv ℚ m (MvPolynomial.C s) = Polynomial.C (MvPolynomial.C s) := by
  have h := (MvPolynomial.finSuccEquiv ℚ m).commutes s
  simpa [MvPolynomial.algebraMap_eq] using h

private lemma finSuccEquiv_symm_X_sub_C {m : ℕ} (s : ℚ) :
    (MvPolynomial.finSuccEquiv ℚ m).symm
      (Polynomial.X - Polynomial.C (MvPolynomial.C s)) =
    MvPolynomial.X 0 - MvPolynomial.C s := by
  apply (MvPolynomial.finSuccEquiv ℚ m).injective
  simp [MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_C_eq]

private lemma finSuccEquiv_rename_succ {m : ℕ} (R : MvPolynomial (Fin m) ℚ) :
    MvPolynomial.finSuccEquiv ℚ m (MvPolynomial.rename Fin.succ R) = Polynomial.C R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, finSuccEquiv_C_eq]
  | add p q ihp ihq =>
    simp [ihp, ihq]
  | mul_X p i ihp =>
    simp [ihp, MvPolynomial.finSuccEquiv_X_succ]

private lemma finSuccEquiv_symm_C {m : ℕ} (R : MvPolynomial (Fin m) ℚ) :
    (MvPolynomial.finSuccEquiv ℚ m).symm (Polynomial.C R) =
      MvPolynomial.rename Fin.succ R := by
  apply (MvPolynomial.finSuccEquiv ℚ m).injective
  simp [finSuccEquiv_rename_succ]

private lemma comb_nullstellensatz_aux :
    ∀ (N : ℕ) {m : ℕ} (P : MvPolynomial (Fin m) ℚ) (k : Fin m → ℕ),
      ∑ i, k i = N →
      P.totalDegree ≤ N →
      P.coeff (Finsupp.equivFunOnFinite.symm k) ≠ 0 →
      ∀ (S : Fin m → Finset ℚ), (∀ i, k i < (S i).card) →
      ∃ a : Fin m → ℚ, (∀ i, a i ∈ S i) ∧ MvPolynomial.eval a P ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro m P k hsum hdeg hcoeff S hcard
    have hk0 : ∀ i, k i = 0 := by
      intro i
      have hle : k i ≤ ∑ j, k j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hkeq : Finsupp.equivFunOnFinite.symm k = 0 := by
      ext i; simp [hk0 i]
    have hne : ∀ i, (S i).Nonempty := fun i => Finset.card_pos.mp (by have := hcard i; omega)
    refine ⟨fun i => (hne i).choose, fun i => (hne i).choose_spec, ?_⟩
    rw [totalDegree_le_zero_eq_C P hdeg, MvPolynomial.eval_C]
    rwa [hkeq] at hcoeff
  | succ N ih =>
    intro m P k hsum hdeg hcoeff S hcard
    have hex : ∃ i₀ : Fin m, 0 < k i₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i, k i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hall i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    cases m with
    | zero => exact Fin.elim0 i₀
    | succ m =>
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
      let P₁ : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename σ P
      let k₁ : Fin (m + 1) → ℕ := k ∘ σ
      let S₁ : Fin (m + 1) → Finset ℚ := S ∘ σ
      have hsum₁ : ∑ i, k₁ i = N + 1 := by
        simpa [k₁] using (Equiv.sum_comp σ k).trans hsum
      have hdeg₁ : P₁.totalDegree ≤ N + 1 :=
        (MvPolynomial.totalDegree_rename_le σ P).trans hdeg
      have hcoeff₁ : P₁.coeff (Finsupp.equivFunOnFinite.symm k₁) ≠ 0 := by
        have hmap : Finsupp.mapDomain σ (Finsupp.equivFunOnFinite.symm k) =
            Finsupp.equivFunOnFinite.symm k₁ := by
          ext i
          rw [Finsupp.mapDomain_equiv_apply]
          simp [k₁, σ]
        rw [← hmap, MvPolynomial.coeff_rename_mapDomain σ σ.injective]
        exact hcoeff
      have hcard₁ : ∀ i, k₁ i < (S₁ i).card := fun i => hcard (σ i)
      have hk10 : 0 < k₁ 0 := by simpa [k₁, σ] using hi₀
      suffices h1 : ∃ a : Fin (m + 1) → ℚ, (∀ i, a i ∈ S₁ i) ∧ MvPolynomial.eval a P₁ ≠ 0 by
        obtain ⟨a, haS, haP⟩ := h1
        refine ⟨a ∘ σ, fun i => ?_, ?_⟩
        · simpa [S₁, σ] using haS (σ i)
        · rw [MvPolynomial.eval_rename] at haP
          exact haP
      by_contra hvanish
      push Not at hvanish
      have hS0 : (S₁ 0).Nonempty := Finset.card_pos.mp (by have := hcard₁ 0; omega)
      obtain ⟨s, hs⟩ := hS0
      let e := MvPolynomial.finSuccEquiv ℚ m
      let f : Polynomial (MvPolynomial (Fin m) ℚ) := e P₁
      let lin : Polynomial (MvPolynomial (Fin m) ℚ) := Polynomial.X - Polynomial.C (MvPolynomial.C s)
      let Q : Polynomial (MvPolynomial (Fin m) ℚ) := f /ₘ lin
      let R : MvPolynomial (Fin m) ℚ := f.eval (MvPolynomial.C s)
      have hdiv : f = lin * Q + Polynomial.C R := by
        have h1 := Polynomial.modByMonic_add_div f lin
        have h2 : f %ₘ lin = Polynomial.C R := Polynomial.modByMonic_X_sub_C_eq_C_eval f _
        rw [h2] at h1
        linear_combination h1.symm
      let P' : MvPolynomial (Fin (m + 1)) ℚ := e.symm Q
      have hP1eq : P₁ = (MvPolynomial.X 0 - MvPolynomial.C s) * P' + MvPolynomial.rename Fin.succ R := by
        have h := congrArg e.symm hdiv
        simp only [map_add, map_mul] at h
        have hsym : e.symm f = P₁ := e.symm_apply_apply P₁
        rw [hsym] at h
        have hlin : e.symm lin = MvPolynomial.X 0 - MvPolynomial.C s := finSuccEquiv_symm_X_sub_C s
        have hR : e.symm (Polynomial.C R) = MvPolynomial.rename Fin.succ R := finSuccEquiv_symm_C R
        rw [hlin, hR] at h
        exact h
      have hRvan : ∀ a' : Fin m → ℚ, (∀ j, a' j ∈ S₁ j.succ) → MvPolynomial.eval a' R = 0 := by
        intro a' ha'
        let a : Fin (m + 1) → ℚ := Fin.cons s a'
        have ha : ∀ i, a i ∈ S₁ i := Fin.cases hs ha'
        have h0 := hvanish a ha
        rw [hP1eq, map_add, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          MvPolynomial.eval_rename] at h0
        have ha0 : a 0 = s := by simp [a]
        have hasucc : a ∘ Fin.succ = a' := by ext j; simp [a]
        rw [ha0, sub_self, zero_mul, zero_add, hasucc] at h0
        exact h0
      have hrec : ∀ (j : ℕ) (α : Fin m →₀ ℕ),
          (f.coeff (j + 1)).coeff α = (Q.coeff j).coeff α - s * (Q.coeff (j + 1)).coeff α := by
        intro j α
        have hc : f.coeff (j + 1) = Q.coeff j - MvPolynomial.C s * Q.coeff (j + 1) := by
          conv_lhs => rw [hdiv]
          rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
          simp [lin, sub_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        rw [hc, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
      have hQzero : ∀ (t : ℕ) (j : ℕ) (α : Fin m →₀ ℕ),
          Q.natDegree + 1 - j ≤ t → N < j + α.sum (fun _ e => e) → (Q.coeff j).coeff α = 0 := by
        intro t
        induction t with
        | zero =>
          intro j α hle _
          have hgt : Q.natDegree < j := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, MvPolynomial.coeff_zero]
        | succ t iht =>
          intro j α hle hbig
          by_cases hgt : Q.natDegree < j
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, MvPolynomial.coeff_zero]
          · have hnext : (Q.coeff (j + 1)).coeff α = 0 :=
              iht (j + 1) α (by omega) (by omega)
            have hf0 : (f.coeff (j + 1)).coeff α = 0 := by
              rw [coeff_finSuccEquiv_eq]
              by_contra hne
              have hmem : Finsupp.cons (j + 1) α ∈ P₁.support :=
                MvPolynomial.mem_support_iff.mpr hne
              have hle' := (MvPolynomial.le_totalDegree hmem).trans hdeg₁
              rw [cons_sum] at hle'
              omega
            have hr := hrec j α
            rw [hf0, hnext, mul_zero, sub_zero] at hr
            exact hr.symm
      have hdeg' : P'.totalDegree ≤ N := by
        unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun d hd => ?_
        by_contra hgt
        have hne : P'.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have hcons : d = Finsupp.cons (d 0) (Finsupp.tail d) := (Finsupp.cons_tail d).symm
        have hsum_d : d 0 + (Finsupp.tail d).sum (fun _ e => e) = d.sum (fun _ e => e) := by
          rw [← cons_sum, ← hcons]
        have hcoeff_eq : P'.coeff d = (Q.coeff (d 0)).coeff (Finsupp.tail d) := by
          have := coeff_finSuccEquiv_eq P' (d 0) (Finsupp.tail d)
          simp only [P', e, AlgEquiv.apply_symm_apply, ← hcons] at this
          exact this.symm
        apply hne
        rw [hcoeff_eq]
        exact hQzero (Q.natDegree + 1 - d 0) (d 0) (Finsupp.tail d) le_rfl (by omega)
      let k' : Fin (m + 1) → ℕ := Function.update k₁ 0 (k₁ 0 - 1)
      let S' : Fin (m + 1) → Finset ℚ := Function.update S₁ 0 ((S₁ 0).erase s)
      have hsum' : ∑ i, k' i = N := by
        have h1 : ∑ i, k₁ i = k₁ 0 + ∑ j : Fin m, k₁ j.succ := Fin.sum_univ_succ k₁
        have h2 : ∑ i, k' i = k' 0 + ∑ j : Fin m, k' j.succ := Fin.sum_univ_succ k'
        have h3 : (∑ j : Fin m, k' j.succ) = ∑ j : Fin m, k₁ j.succ := by
          apply Finset.sum_congr rfl; intro j _; simp [k']
        have h4 : k' 0 = k₁ 0 - 1 := by simp [k']
        omega
      have hcard' : ∀ i, k' i < (S' i).card := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simp only [k', S', Function.update_self]
          rw [Finset.card_erase_of_mem hs]
          have := hcard₁ 0; omega
        · intro j
          simp only [k', S', Function.update_of_ne (Fin.succ_ne_zero j)]
          exact hcard₁ j.succ
      have hcoeff' : P'.coeff (Finsupp.equivFunOnFinite.symm k') ≠ 0 := by
        let α : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => k₁ j.succ)
        have hd1 : Finsupp.equivFunOnFinite.symm k₁ = Finsupp.cons (k₁ 0) α := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [α]
        have hd' : Finsupp.equivFunOnFinite.symm k' = Finsupp.cons (k₁ 0 - 1) α := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [k']
          · intro j; simp [k', α]
        have hαsum : k₁ 0 + α.sum (fun _ e => e) = N + 1 := by
          rw [← cons_sum, ← hd1, Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simpa using hsum₁
        have hnext : (Q.coeff (k₁ 0)).coeff α = 0 :=
          hQzero (Q.natDegree + 1 - k₁ 0) (k₁ 0) α le_rfl (by omega)
        have hr := hrec (k₁ 0 - 1) α
        have hk0eq : k₁ 0 - 1 + 1 = k₁ 0 := by omega
        rw [hk0eq, hnext, mul_zero, sub_zero] at hr
        have hLHS : (f.coeff (k₁ 0)).coeff α = P₁.coeff (Finsupp.equivFunOnFinite.symm k₁) := by
          rw [coeff_finSuccEquiv_eq, ← hd1]
        have hRHS : (Q.coeff (k₁ 0 - 1)).coeff α = P'.coeff (Finsupp.equivFunOnFinite.symm k') := by
          have := coeff_finSuccEquiv_eq P' (k₁ 0 - 1) α
          simp only [P', e, AlgEquiv.apply_symm_apply, ← hd'] at this
          exact this
        rw [← hRHS, ← hr, hLHS]
        exact hcoeff₁
      obtain ⟨a, haS', haP'⟩ := ih P' k' hsum' hdeg' hcoeff' S' hcard'
      have haS1 : ∀ i, a i ∈ S₁ i := by
        intro i; refine Fin.cases ?_ ?_ i
        · have := haS' 0; simp only [S', Function.update_self] at this
          exact Finset.mem_of_mem_erase this
        · intro j; have := haS' j.succ
          simp only [S', Function.update_of_ne (Fin.succ_ne_zero j)] at this
          exact this
      have hne_s : a 0 ≠ s := by
        have := haS' 0; simp only [S', Function.update_self] at this
        exact (Finset.mem_erase.mp this).1
      have h0 := hvanish a haS1
      rw [hP1eq, map_add, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        MvPolynomial.eval_rename] at h0
      have hR0 : MvPolynomial.eval (a ∘ Fin.succ) R = 0 := hRvan (a ∘ Fin.succ) fun j => haS1 j.succ
      rw [hR0, add_zero] at h0
      have hsub : a 0 - s ≠ 0 := sub_ne_zero.mpr hne_s
      exact haP' ((mul_eq_zero.mp h0).resolve_left hsub)

lemma comb_nullstellensatz {m : ℕ} (P : MvPolynomial (Fin m) ℚ) (k : Fin m → ℕ)
    (hdeg : P.totalDegree ≤ ∑ i, k i)
    (hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm k) ≠ 0)
    (S : Fin m → Finset ℚ) (hcard : ∀ i, k i < (S i).card) :
    ∃ a : Fin m → ℚ, (∀ i, a i ∈ S i) ∧ MvPolynomial.eval a P ≠ 0 :=
  comb_nullstellensatz_aux (∑ i, k i) P k rfl hdeg hcoeff S hcard

noncomputable def pairPoly {m : ℕ} (R : Type*) [CommRing R] (pairs : List (Fin m × Fin m)) :
    MvPolynomial (Fin m) R :=
  (pairs.map (fun p => MvPolynomial.X p.1 - MvPolynomial.X p.2)).prod

private lemma totalDegree_X_le_one {m : ℕ} (R : Type*) [CommRing R] (i : Fin m) :
    (MvPolynomial.X i : MvPolynomial (Fin m) R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)).trans ?_
  simp

lemma totalDegree_pairPoly_le {m : ℕ} (R : Type*) [CommRing R] (pairs : List (Fin m × Fin m)) :
    (pairPoly R pairs).totalDegree ≤ pairs.length := by
  induction pairs with
  | nil => simp [pairPoly]
  | cons p ps ih =>
    have hcons : pairPoly R (p :: ps) =
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) * pairPoly R ps := rfl
    rw [hcons, List.length_cons]
    have h1 : (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin m) R).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (totalDegree_X_le_one R p.1) (totalDegree_X_le_one R p.2))
    calc MvPolynomial.totalDegree ((MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin m) R) * pairPoly R ps)
        ≤ MvPolynomial.totalDegree (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin m) R) + (pairPoly R ps).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + ps.length := Nat.add_le_add h1 ih
      _ = ps.length + 1 := Nat.add_comm _ _

lemma map_pairPoly {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (pairs : List (Fin m × Fin m)) :
    MvPolynomial.map f (pairPoly R pairs) = pairPoly S pairs := by
  induction pairs with
  | nil => simp [pairPoly]
  | cons p ps ih =>
    have h1 : pairPoly R (p :: ps) = (MvPolynomial.X p.1 - MvPolynomial.X p.2) * pairPoly R ps := rfl
    have h2 : pairPoly S (p :: ps) = (MvPolynomial.X p.1 - MvPolynomial.X p.2) * pairPoly S ps := rfl
    rw [h1, h2, map_mul, map_sub, MvPolynomial.map_X, MvPolynomial.map_X, ih]

private lemma eval_pairPoly {m : ℕ} {R : Type*} [CommRing R] (a : Fin m → R)
    (pairs : List (Fin m × Fin m)) :
    MvPolynomial.eval a (pairPoly R pairs) = (pairs.map (fun q => a q.1 - a q.2)).prod := by
  induction pairs with
  | nil => simp [pairPoly]
  | cons q qs ih =>
    have h1 : pairPoly R (q :: qs) = (MvPolynomial.X q.1 - MvPolynomial.X q.2) * pairPoly R qs := rfl
    rw [h1, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, ih,
      List.map_cons, List.prod_cons]

lemma cn_coloring_from_poly {m c : ℕ} (pairs : List (Fin m × Fin m))
    (k : Fin m → ℕ) (hlen : pairs.length = ∑ i, k i)
    (hcoeff : (pairPoly ℚ pairs).coeff (Finsupp.equivFunOnFinite.symm k) ≠ 0)
    (S : Fin m → Finset (Fin c)) (hcard : ∀ i, k i < (S i).card) :
    ∃ a : Fin m → Fin c, (∀ i, a i ∈ S i) ∧ ∀ p ∈ pairs, a p.1 ≠ a p.2 := by
  let emb : Fin c ↪ ℚ := ⟨fun x => (x.val : ℚ), fun x y h => Fin.ext (Nat.cast_injective h)⟩
  let SQ : Fin m → Finset ℚ := fun i => (S i).map emb
  have hcardQ : ∀ i, k i < (SQ i).card := fun i => by simpa [SQ] using hcard i
  have hdeg : (pairPoly ℚ pairs).totalDegree ≤ ∑ i, k i :=
    (totalDegree_pairPoly_le ℚ pairs).trans (le_of_eq hlen)
  obtain ⟨aQ, haQ, hne⟩ := comb_nullstellensatz (pairPoly ℚ pairs) k hdeg hcoeff SQ hcardQ
  have hmem : ∀ i, ∃ x ∈ S i, (x.val : ℚ) = aQ i := fun i => Finset.mem_map.mp (haQ i)
  choose a haS haeq using hmem
  refine ⟨a, haS, fun p hp heq => ?_⟩
  apply hne
  rw [eval_pairPoly]
  apply List.prod_eq_zero
  rw [List.mem_map]
  refine ⟨p, hp, ?_⟩
  rw [← haeq p.1, ← haeq p.2, heq, sub_self]

lemma pairPoly_coeff_rat_ne_zero_of_zmod {m p : ℕ} (pairs : List (Fin m × Fin m))
    (k : Fin m →₀ ℕ)
    (h : (pairPoly (ZMod p) pairs).coeff k ≠ 0) :
    (pairPoly ℚ pairs).coeff k ≠ 0 := by
  intro hq
  apply h
  have h1 : (Int.castRingHom ℚ) ((pairPoly ℤ pairs).coeff k) = 0 := by
    rw [← MvPolynomial.coeff_map, map_pairPoly]
    exact hq
  have h2 : (pairPoly ℤ pairs).coeff k = 0 := by
    simpa using h1
  rw [← map_pairPoly (Int.castRingHom (ZMod p)), MvPolynomial.coeff_map, h2, map_zero]

end CombNull

/-! ### Part 0B: Fast Base-8 Packed Sparse Polynomial Evaluator & Soundness -/

section SparsePoly

def getExp (code i : ℕ) : ℕ := (code / 8 ^ i) % 8

noncomputable def decode (m : ℕ) (code : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => getExp code i.val)

private lemma decode_apply (m code : ℕ) (i : Fin m) : decode m code i = getExp code i.val := rfl

private lemma getExp_add_pow8 (code a j : ℕ) (hlt : getExp code a < 7) :
    getExp (code + 8 ^ a) j = if j = a then getExp code a + 1 else getExp code j := by
  unfold getExp at hlt ⊢
  have h8a : 0 < 8 ^ a := Nat.pos_of_ne_zero (by positivity)
  have h8j : 0 < 8 ^ j := Nat.pos_of_ne_zero (by positivity)
  by_cases hja : j = a
  · subst hja
    rw [if_pos rfl]
    rw [Nat.add_div_right _ h8a, Nat.add_mod]
    have h1 : (code / 8 ^ j % 8 + 1 % 8) < 8 := by omega
    rw [Nat.mod_eq_of_lt h1]
  · rw [if_neg hja]
    rcases Nat.lt_or_gt_of_ne hja with hltj | hgtj
    · have hmul : 8 ^ a = 8 ^ j * (8 * 8 ^ (a - j - 1)) := by
        have : a = j + 1 + (a - j - 1) := by omega
        conv_lhs => rw [this]
        rw [pow_add, pow_add, pow_one]; ring
      rw [hmul, Nat.add_mul_div_left _ _ h8j, Nat.add_mul_mod_self_left]
    · have hdiv_eq : (code + 8 ^ a) / 8 ^ (a + 1) = code / 8 ^ (a + 1) := by
        have h1 : code = 8 ^ (a + 1) * (code / 8 ^ (a + 1)) + code % 8 ^ (a + 1) :=
          (Nat.div_add_mod code (8 ^ (a + 1))).symm
        have hrem : code % 8 ^ (a + 1) + 8 ^ a < 8 ^ (a + 1) := by
          have h2 : code % 8 ^ (a + 1) = 8 ^ a * (code / 8 ^ a % 8) + code % 8 ^ a := by
            have := Nat.div_add_mod (code % 8 ^ (a + 1)) (8 ^ a)
            have h3 : (code % 8 ^ (a + 1)) / 8 ^ a = code / 8 ^ a % 8 := by
              rw [pow_succ, Nat.mod_mul_right_div_self]
            have h4 : (code % 8 ^ (a + 1)) % 8 ^ a = code % 8 ^ a :=
              Nat.mod_mod_of_dvd code (Nat.pow_dvd_pow 8 (Nat.le_succ a))
            rw [h3, h4] at this; exact this.symm
          have h5 : code % 8 ^ a < 8 ^ a := Nat.mod_lt _ h8a
          rw [h2, pow_succ]
          nlinarith
        conv_lhs => rw [h1, add_assoc]
        rw [Nat.mul_add_div (by positivity : 0 < 8 ^ (a + 1)), Nat.div_eq_of_lt hrem, add_zero]
      have hjpow : 8 ^ j = 8 ^ (a + 1) * 8 ^ (j - (a + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hjpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]

private lemma decode_add_pow8 {m : ℕ} (code : ℕ) (a : Fin m) (hlt : getExp code a.val < 7) :
    decode m (code + 8 ^ a.val) = decode m code + Finsupp.single a 1 := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.single_apply, decode_apply]
  rw [getExp_add_pow8 code a.val i.val hlt]
  by_cases h : i = a
  · subst h; simp
  · have hne : i.val ≠ a.val := fun hv => h (Fin.ext hv)
    have hne' : a ≠ i := Ne.symm h
    simp [hne, hne']

def mergeInsert (p k1 c1 : ℕ) (xs : List (ℕ × ℕ))
    (mergeXs : List (ℕ × ℕ) → List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => (k1, c1) :: xs
  | (k2, c2) :: ys =>
    if Nat.blt k1 k2 then (k1, c1) :: mergeXs ((k2, c2) :: ys)
    else if Nat.blt k2 k1 then (k2, c2) :: mergeInsert p k1 c1 xs mergeXs ys
    else
      let c := (c1 + c2) % p
      if Nat.beq c 0 then mergeXs ys
      else (k1, c) :: mergeXs ys

def mergeMod (p : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys
  | (k1, c1) :: xs, ys => mergeInsert p k1 c1 xs (mergeMod p xs) ys

noncomputable def toPoly (m p : ℕ) : List (ℕ × ℕ) → MvPolynomial (Fin m) (ZMod p)
  | [] => 0
  | (k, c) :: rest => MvPolynomial.monomial (decode m k) (c : ZMod p) + toPoly m p rest

private lemma toPoly_mergeInsert (m p k1 c1 : ℕ) (xs : List (ℕ × ℕ))
    (mergeXs : List (ℕ × ℕ) → List (ℕ × ℕ))
    (hmerge : ∀ zs, toPoly m p (mergeXs zs) = toPoly m p xs + toPoly m p zs)
    (ys : List (ℕ × ℕ)) :
    toPoly m p (mergeInsert p k1 c1 xs mergeXs ys) =
      MvPolynomial.monomial (decode m k1) (c1 : ZMod p) + toPoly m p xs + toPoly m p ys := by
  induction ys with
  | nil => simp [mergeInsert, toPoly]
  | cons y ys ih =>
    rcases y with ⟨k2, c2⟩
    simp only [mergeInsert]
    by_cases h1 : Nat.blt k1 k2 = true
    · rw [if_pos h1]
      simp only [toPoly, hmerge]
      ring
    · rw [if_neg h1]
      by_cases h2 : Nat.blt k2 k1 = true
      · rw [if_pos h2]
        simp only [toPoly, ih]
        ring
      · rw [if_neg h2]
        have hkeq : k1 = k2 := by
          have ha : ¬ k1 < k2 := by simpa [Nat.blt_eq] using h1
          have hb : ¬ k2 < k1 := by simpa [Nat.blt_eq] using h2
          omega
        subst hkeq
        by_cases h0 : Nat.beq ((c1 + c2) % p) 0 = true
        · rw [if_pos h0, hmerge]
          have hmod : (c1 + c2) % p = 0 := by simpa [Nat.beq_eq] using h0
          have hc0 : ((c1 : ZMod p) + (c2 : ZMod p)) = 0 := by
            have hcast : (((c1 + c2) % p : ℕ) : ZMod p) = ((c1 + c2 : ℕ) : ZMod p) :=
              ZMod.natCast_mod (c1 + c2) p
            rw [hmod, Nat.cast_zero] at hcast
            simpa using hcast.symm
          simp only [toPoly]
          calc toPoly m p xs + toPoly m p ys
              = MvPolynomial.monomial (decode m k1) ((c1 : ZMod p) + (c2 : ZMod p)) +
                  (toPoly m p xs + toPoly m p ys) := by rw [hc0, map_zero, zero_add]
            _ = MvPolynomial.monomial (decode m k1) (c1 : ZMod p) + toPoly m p xs +
                (MvPolynomial.monomial (decode m k1) (c2 : ZMod p) + toPoly m p ys) := by
                rw [map_add]; ring
        · rw [if_neg h0]
          simp only [toPoly, hmerge]
          have hcast : (((c1 + c2) % p : ℕ) : ZMod p) = (c1 : ZMod p) + (c2 : ZMod p) := by
            rw [ZMod.natCast_mod, Nat.cast_add]
          rw [hcast, map_add]
          ring

private lemma toPoly_mergeMod (m p : ℕ) (xs ys : List (ℕ × ℕ)) :
    toPoly m p (mergeMod p xs ys) = toPoly m p xs + toPoly m p ys := by
  induction xs generalizing ys with
  | nil => simp [mergeMod, toPoly]
  | cons x xs ih =>
    rcases x with ⟨k1, c1⟩
    simp only [mergeMod, toPoly]
    exact toPoly_mergeInsert m p k1 c1 xs (mergeMod p xs) ih ys

def remCount {m : ℕ} (fs : List (Fin m × Fin m)) (i : Fin m) : ℕ :=
  fs.foldl (fun acc f => if Nat.beq f.1.val i.val || Nat.beq f.2.val i.val then acc + 1 else acc) 0

def stepBranchA (a b : ℕ) (hia lob rcb : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (k, c) :: rest =>
    if Nat.blt (getExp k a) hia && Nat.ble lob (getExp k b + rcb) then
      (k + 8 ^ a, c) :: stepBranchA a b hia lob rcb rest
    else
      stepBranchA a b hia lob rcb rest

def stepBranchB (p a b : ℕ) (hib loa rca : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (k, c) :: rest =>
    if Nat.blt (getExp k b) hib && Nat.ble loa (getExp k a + rca) then
      let nc := (p - c % p) % p
      if Nat.beq nc 0 then stepBranchB p a b hib loa rca rest
      else (k + 8 ^ b, nc) :: stepBranchB p a b hib loa rca rest
    else
      stepBranchB p a b hib loa rca rest

def evalFactors {m : ℕ} (p : ℕ) (lo hi : Fin m → ℕ) :
    List (Fin m × Fin m) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], poly => poly
  | (a, b) :: rest, poly =>
    let rca := remCount rest a
    let rcb := remCount rest b
    let b1 := stepBranchA a.val b.val (hi a) (lo b) rcb poly
    let b2 := stepBranchB p a.val b.val (hi b) (lo a) rca poly
    evalFactors p lo hi rest (mergeMod p b1 b2)

private lemma monomial_mul_X_eq {m : ℕ} {R : Type*} [CommRing R] (s : Fin m →₀ ℕ) (c : R) (a : Fin m) :
    MvPolynomial.monomial s c * MvPolynomial.X a = MvPolynomial.monomial (s + Finsupp.single a 1) c := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]

private lemma coeff_stepBranchA {m p : ℕ} (a b : Fin m) (hab : a ≠ b)
    (hia lob rcb : ℕ) (hhia : hia ≤ 7) (L : List (ℕ × ℕ))
    (d : Fin m →₀ ℕ) (hda : d a ≤ hia) (hdb : lob ≤ d b + rcb) :
    (toPoly m p (stepBranchA a.val b.val hia lob rcb L)).coeff d =
      (toPoly m p L * MvPolynomial.X a).coeff d := by
  induction L with
  | nil => simp [stepBranchA, toPoly]
  | cons kc rest ih =>
    rcases kc with ⟨k, c⟩
    simp only [stepBranchA, toPoly, add_mul, MvPolynomial.coeff_add, ← ih]
    rw [monomial_mul_X_eq, MvPolynomial.coeff_monomial]
    by_cases hcond : (Nat.blt (getExp k a.val) hia && Nat.ble lob (getExp k b.val + rcb)) = true
    · rw [if_pos hcond]
      simp only [toPoly, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
      have hlt : getExp k a.val < 7 := by
        have := (Bool.and_eq_true _ _).mp hcond
        have h1 : getExp k a.val < hia := by simpa [Nat.blt_eq] using this.1
        omega
      rw [decode_add_pow8 k a hlt]
    · rw [if_neg hcond]
      have hneq : decode m k + Finsupp.single a 1 ≠ d := by
        intro heq
        apply hcond
        have ha_eq : getExp k a.val + 1 = d a := by
          have := congrArg (fun f : Fin m →₀ ℕ => f a) heq
          simpa [decode_apply] using this
        have hb_eq : getExp k b.val = d b := by
          have := congrArg (fun f : Fin m →₀ ℕ => f b) heq
          simpa [decode_apply, Finsupp.single_eq_of_ne hab.symm] using this
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
        omega
      rw [if_neg hneq, zero_add]

private lemma neg_cast_mod (p : ℕ) (hp : 0 < p) (c : ℕ) :
    (((p - c % p) % p : ℕ) : ZMod p) = -(c : ZMod p) := by
  cases p with
  | zero => omega
  | succ p =>
    have hlt : c % (p + 1) < p + 1 := Nat.mod_lt c (Nat.succ_pos p)
    have hadd : (p + 1 - c % (p + 1)) + c % (p + 1) = p + 1 := Nat.sub_add_cancel (le_of_lt hlt)
    rw [ZMod.natCast_mod]
    apply eq_neg_of_add_eq_zero_left
    have h1 : ((p + 1 - c % (p + 1) : ℕ) : ZMod (p + 1)) + ((c % (p + 1) : ℕ) : ZMod (p + 1)) = 0 := by
      rw [← Nat.cast_add, hadd, ZMod.natCast_self]
    rwa [ZMod.natCast_mod] at h1

private lemma coeff_stepBranchB {m p : ℕ} (hp : 0 < p) (a b : Fin m) (hab : a ≠ b)
    (hib loa rca : ℕ) (hhib : hib ≤ 7) (L : List (ℕ × ℕ))
    (d : Fin m →₀ ℕ) (hdb : d b ≤ hib) (hda : loa ≤ d a + rca) :
    (toPoly m p (stepBranchB p a.val b.val hib loa rca L)).coeff d =
      -(toPoly m p L * MvPolynomial.X b).coeff d := by
  induction L with
  | nil => simp [stepBranchB, toPoly]
  | cons kc rest ih =>
    rcases kc with ⟨k, c⟩
    simp only [stepBranchB, toPoly, add_mul, MvPolynomial.coeff_add, neg_add, ← ih]
    rw [monomial_mul_X_eq, MvPolynomial.coeff_monomial]
    by_cases hcond : (Nat.blt (getExp k b.val) hib && Nat.ble loa (getExp k a.val + rca)) = true
    · rw [if_pos hcond]
      have hlt : getExp k b.val < 7 := by
        have := (Bool.and_eq_true _ _).mp hcond
        have h1 : getExp k b.val < hib := by simpa [Nat.blt_eq] using this.1
        omega
      by_cases hnc : Nat.beq ((p - c % p) % p) 0 = true
      · rw [if_pos hnc]
        have hc0 : -(c : ZMod p) = 0 := by
          rw [← neg_cast_mod p hp c]
          have h0 : (p - c % p) % p = 0 := by simpa [Nat.beq_eq] using hnc
          rw [h0, Nat.cast_zero]
        have hite : -(if decode m k + Finsupp.single b 1 = d then (c : ZMod p) else 0) = 0 := by
          split_ifs <;> simp [hc0]
        rw [hite, zero_add]
      · rw [if_neg hnc]
        simp only [toPoly, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
          decode_add_pow8 k b hlt, neg_cast_mod p hp]
        split_ifs <;> simp
    · rw [if_neg hcond]
      have hneq : decode m k + Finsupp.single b 1 ≠ d := by
        intro heq
        apply hcond
        have hb_eq : getExp k b.val + 1 = d b := by
          have := congrArg (fun f : Fin m →₀ ℕ => f b) heq
          simpa [decode_apply] using this
        have ha_eq : getExp k a.val = d a := by
          have := congrArg (fun f : Fin m →₀ ℕ => f a) heq
          simpa [decode_apply, Finsupp.single_eq_of_ne hab] using this
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
        omega
      rw [if_neg hneq, neg_zero, zero_add]

private lemma remCount_cons {m : ℕ} (a b i : Fin m) (rest : List (Fin m × Fin m)) :
    remCount ((a, b) :: rest) i = (if a = i ∨ b = i then 1 else 0) + remCount rest i := by
  unfold remCount
  suffices ∀ (acc : ℕ) (L : List (Fin m × Fin m)),
      L.foldl (fun x f => if Nat.beq f.1.val i.val || Nat.beq f.2.val i.val then x + 1 else x) acc =
      acc + L.foldl (fun x f => if Nat.beq f.1.val i.val || Nat.beq f.2.val i.val then x + 1 else x) 0 by
    simp only [List.foldl_cons]
    rw [this _ rest]
    have hcond : (Nat.beq a.val i.val || Nat.beq b.val i.val) = true ↔ a = i ∨ b = i := by
      simp only [Bool.or_eq_true, Nat.beq_eq, Fin.ext_iff]
    by_cases h : a = i ∨ b = i
    · rw [if_pos (hcond.mpr h), if_pos h]
    · rw [if_neg (fun ht => h (hcond.mp ht)), if_neg h]
  intro acc L
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split_ifs
    · rw [ih, ih (acc := 1)]; omega
    · rw [ih]

private lemma coeff_evalFactors_aux {m p : ℕ} (hp : 0 < p) (lo hi : Fin m → ℕ) (hhi : ∀ i, hi i ≤ 7)
    (fs : List (Fin m × Fin m)) (hne : ∀ q ∈ fs, q.1 ≠ q.2)
    (L : List (ℕ × ℕ)) (Q : MvPolynomial (Fin m) (ZMod p))
    (hmatch : ∀ d : Fin m →₀ ℕ, (∀ i, d i ≤ hi i ∧ lo i ≤ d i + remCount fs i) →
      (toPoly m p L).coeff d = Q.coeff d) :
    ∀ d : Fin m →₀ ℕ, (∀ i, lo i ≤ d i ∧ d i ≤ hi i) →
      (toPoly m p (evalFactors p lo hi fs L)).coeff d = (Q * pairPoly (ZMod p) fs).coeff d := by
  induction fs generalizing L Q with
  | nil =>
    intro d hd
    simp only [evalFactors, pairPoly, List.map_nil, List.prod_nil, mul_one]
    exact hmatch d fun i => ⟨(hd i).2, by simpa [remCount] using (hd i).1⟩
  | cons q rest ih =>
    rcases q with ⟨a, b⟩
    have hab : a ≠ b := hne (a, b) (by simp)
    have hnerest : ∀ r ∈ rest, r.1 ≠ r.2 := fun r hr => hne r (by simp [hr])
    have hpp : pairPoly (ZMod p) ((a, b) :: rest) =
        (MvPolynomial.X a - MvPolynomial.X b) * pairPoly (ZMod p) rest := rfl
    intro d hd
    rw [evalFactors, hpp, ← mul_assoc]
    refine ih hnerest _ (Q * (MvPolynomial.X a - MvPolynomial.X b)) ?_ d hd
    intro e he
    rw [toPoly_mergeMod, MvPolynomial.coeff_add]
    rw [coeff_stepBranchA a b hab (hi a) (lo b) (remCount rest b) (hhi a) L e (he a).1 (he b).2]
    rw [coeff_stepBranchB hp a b hab (hi b) (lo a) (remCount rest a) (hhi b) L e (he b).1 (he a).2]
    rw [mul_sub, MvPolynomial.coeff_sub, ← sub_eq_add_neg]
    congr 1
    · by_cases hea : e a = 0
      · have h0 : ∀ P : MvPolynomial (Fin m) (ZMod p), (P * MvPolynomial.X a).coeff e = 0 := by
          intro P; rw [mul_comm, MvPolynomial.coeff_X_mul']; simp [hea]
        rw [h0, h0]
      · have h1 : ∀ P : MvPolynomial (Fin m) (ZMod p),
            (P * MvPolynomial.X a).coeff e = P.coeff (e - Finsupp.single a 1) := by
          intro P; rw [mul_comm, MvPolynomial.coeff_X_mul']
          simp [hea]
        rw [h1, h1]
        apply hmatch
        intro i
        have hrc := remCount_cons a b i rest
        by_cases hia : i = a
        · subst hia
          have hsub : (e - (Finsupp.single i 1 : Fin m →₀ ℕ)) i = e i - 1 := by simp
          rw [hsub, hrc, if_pos (Or.inl rfl)]
          have := he i; omega
        · have hsub : (e - (Finsupp.single a 1 : Fin m →₀ ℕ)) i = e i := by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hia, Nat.sub_zero]
          rw [hsub, hrc]
          have := he i; split_ifs <;> omega
    · by_cases heb : e b = 0
      · have h0 : ∀ P : MvPolynomial (Fin m) (ZMod p), (P * MvPolynomial.X b).coeff e = 0 := by
          intro P; rw [mul_comm, MvPolynomial.coeff_X_mul']; simp [heb]
        rw [h0, h0]
      · have h1 : ∀ P : MvPolynomial (Fin m) (ZMod p),
            (P * MvPolynomial.X b).coeff e = P.coeff (e - Finsupp.single b 1) := by
          intro P; rw [mul_comm, MvPolynomial.coeff_X_mul']
          simp [heb]
        rw [h1, h1]
        apply hmatch
        intro i
        have hrc := remCount_cons a b i rest
        by_cases hib : i = b
        · subst hib
          have hsub : (e - (Finsupp.single i 1 : Fin m →₀ ℕ)) i = e i - 1 := by simp
          rw [hsub, hrc, if_pos (Or.inr rfl)]
          have := he i; omega
        · have hsub : (e - (Finsupp.single b 1 : Fin m →₀ ℕ)) i = e i := by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hib, Nat.sub_zero]
          rw [hsub, hrc]
          have := he i; split_ifs <;> omega

lemma coeff_evalFactors {m p : ℕ} (hp : 0 < p) (lo hi : Fin m → ℕ) (hhi : ∀ i, hi i ≤ 7)
    (fs : List (Fin m × Fin m)) (hne : ∀ q ∈ fs, q.1 ≠ q.2) :
    ∀ d : Fin m →₀ ℕ, (∀ i, lo i ≤ d i ∧ d i ≤ hi i) →
      (toPoly m p (evalFactors p lo hi fs [(0, 1 % p)])).coeff d = (pairPoly (ZMod p) fs).coeff d := by
  have h0 : toPoly m p [(0, 1 % p)] = 1 := by
    simp only [toPoly, add_zero, ZMod.natCast_mod, Nat.cast_one]
    have hdec0 : decode m 0 = 0 := by ext i; simp [decode_apply, getExp]
    rw [hdec0, MvPolynomial.monomial_zero']
    simp
  have h := coeff_evalFactors_aux hp lo hi hhi fs hne [(0, 1 % p)] (1 : MvPolynomial (Fin m) (ZMod p))
    (fun d _ => by rw [h0])
  simpa using h

lemma pairPoly_perm {m : ℕ} (R : Type*) [CommRing R] {fs gs : List (Fin m × Fin m)}
    (hperm : fs.Perm gs) : pairPoly R fs = pairPoly R gs :=
  (hperm.map _).prod_eq

def encodeTarget {m : ℕ} (target : Fin m → ℕ) : ℕ :=
  (List.finRange m).foldl (fun acc i => acc + target i * 8 ^ i.val) 0

def sumCoeffOf (p : ℕ) (L : List (ℕ × ℕ)) (code : ℕ) : ℕ :=
  (L.foldl (fun acc x => if x.1 == code then acc + x.2 else acc) 0) % p

private lemma decode_encodeTarget_aux {m : ℕ} (target : Fin m → ℕ) (ht : ∀ i, target i ≤ 7)
    (L : List (Fin m)) (hnd : L.Nodup) (acc : ℕ)
    (hacc : ∀ i : Fin m, i ∈ L → getExp acc i.val = 0) :
    ∀ j : Fin m,
      getExp (L.foldl (fun a i => a + target i * 8 ^ i.val) acc) j.val =
        if j ∈ L then target j else getExp acc j.val := by
  induction L generalizing acc with
  | nil => intro j; simp
  | cons x xs ih =>
    have hxnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxsnd : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hstep : ∀ k : ℕ, k ≤ target x →
        ∀ j : Fin m, getExp (acc + k * 8 ^ x.val) j.val =
          if j = x then k else getExp acc j.val := by
      intro k hk
      induction k with
      | zero =>
        intro j; simp only [zero_mul, add_zero]
        split_ifs with h
        · subst h; exact hacc j (by simp)
        · rfl
      | succ k ihk =>
        intro j
        have h1 : acc + (k + 1) * 8 ^ x.val = (acc + k * 8 ^ x.val) + 8 ^ x.val := by ring
        rw [h1]
        have hlt : getExp (acc + k * 8 ^ x.val) x.val < 7 := by
          rw [ihk (by omega) x, if_pos rfl]
          have := ht x; omega
        rw [getExp_add_pow8 _ _ _ hlt, ihk (by omega) j, ihk (by omega) x, if_pos rfl]
        by_cases hjx : j = x
        · subst hjx; simp
        · have hne : j.val ≠ x.val := fun h => hjx (Fin.ext h)
          simp [hjx, hne]
    simp only [List.foldl_cons]
    have hacc' : ∀ i : Fin m, i ∈ xs → getExp (acc + target x * 8 ^ x.val) i.val = 0 := by
      intro i hi
      have hne : i ≠ x := fun h => hxnot (h ▸ hi)
      rw [hstep (target x) le_rfl i, if_neg hne]
      exact hacc i (by simp [hi])
    intro j
    rw [ih hxsnd _ hacc' j]
    by_cases hjxs : j ∈ xs
    · rw [if_pos hjxs, if_pos (by simp [hjxs])]
    · rw [if_neg hjxs, hstep (target x) le_rfl j]
      by_cases hjx : j = x
      · subst hjx; simp
      · simp [hjx, hjxs]

lemma decode_encodeTarget {m : ℕ} (target : Fin m → ℕ) (ht : ∀ i, target i ≤ 7) :
    decode m (encodeTarget target) = Finsupp.equivFunOnFinite.symm target := by
  ext j
  change getExp (encodeTarget target) j.val = target j
  unfold encodeTarget
  have h := decode_encodeTarget_aux target ht (List.finRange m) (List.nodup_finRange m) 0
    (fun _ _ => by simp [getExp]) j
  simpa using h

private lemma decode_inj : ∀ {m : ℕ} (a b : ℕ), a < 8 ^ m → b < 8 ^ m →
    decode m a = decode m b → a = b := by
  intro m
  induction m with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ m ih =>
    intro a b ha hb heq
    have hdig : ∀ i < m + 1, (a / 8 ^ i) % 8 = (b / 8 ^ i) % 8 := fun i hi => by
      have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f ⟨i, hi⟩) heq
      simpa [decode_apply, getExp] using this
    have h0 : a % 8 = b % 8 := by simpa using hdig 0 (Nat.succ_pos m)
    have hq : a / 8 = b / 8 := by
      apply ih (a / 8) (b / 8)
      · rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa [pow_succ] using ha
      · rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa [pow_succ] using hb
      · ext i
        change (a / 8 / 8 ^ i.val) % 8 = (b / 8 / 8 ^ i.val) % 8
        have h1 := hdig (i.val + 1) (Nat.succ_lt_succ i.isLt)
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
        exact h1
    omega

private lemma toPoly_coeff_eq_sumCoeffOf {m p : ℕ} (L : List (ℕ × ℕ)) (code : ℕ)
    (hsmall : ∀ x ∈ L, x.1 < 8 ^ m) (hcode : code < 8 ^ m) :
    (toPoly m p L).coeff (decode m code) = (sumCoeffOf p L code : ZMod p) := by
  unfold sumCoeffOf
  rw [ZMod.natCast_mod]
  suffices ∀ (acc : ℕ),
      (acc : ZMod p) + (toPoly m p L).coeff (decode m code) =
        ((L.foldl (fun a x => if x.1 == code then a + x.2 else a) acc : ℕ) : ZMod p) by
    simpa using this 0
  induction L with
  | nil => intro acc; simp [toPoly]
  | cons x rest ih =>
    intro acc
    have hx : x.1 < 8 ^ m := hsmall x (by simp)
    have hrest : ∀ y ∈ rest, y.1 < 8 ^ m := fun y hy => hsmall y (by simp [hy])
    simp only [toPoly, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, List.foldl_cons]
    by_cases heq : x.1 = code
    · rw [if_pos (congrArg (decode m) heq)]
      have hbeq : (x.1 == code) = true := by simpa using heq
      rw [if_pos hbeq, ← ih hrest (acc + x.2), Nat.cast_add]
      ring
    · have hne : decode m x.1 ≠ decode m code := fun h => heq (decode_inj x.1 code hx hcode h)
      rw [if_neg hne, zero_add]
      have hbeq : (x.1 == code) = false := by simpa using heq
      rw [if_neg (by simp [hbeq])]
      exact ih hrest acc

private lemma add_pow8_lt {m : ℕ} (k : ℕ) (a : Fin m) (hk : k < 8 ^ m) (hlt7 : getExp k a.val < 7) :
    k + 8 ^ a.val < 8 ^ m := by
  have h8a : 0 < 8 ^ a.val := by positivity
  have hdiv : (k + 8 ^ a.val) / 8 ^ m = 0 := by
    have hdiv_eq : (k + 8 ^ a.val) / 8 ^ (a.val + 1) = k / 8 ^ (a.val + 1) := by
      have h1 : k = 8 ^ (a.val + 1) * (k / 8 ^ (a.val + 1)) + k % 8 ^ (a.val + 1) :=
        (Nat.div_add_mod k (8 ^ (a.val + 1))).symm
      have hrem : k % 8 ^ (a.val + 1) + 8 ^ a.val < 8 ^ (a.val + 1) := by
        have h2 : k % 8 ^ (a.val + 1) = 8 ^ a.val * (k / 8 ^ a.val % 8) + k % 8 ^ a.val := by
          have := Nat.div_add_mod (k % 8 ^ (a.val + 1)) (8 ^ a.val)
          have h3 : (k % 8 ^ (a.val + 1)) / 8 ^ a.val = k / 8 ^ a.val % 8 := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          have h4 : (k % 8 ^ (a.val + 1)) % 8 ^ a.val = k % 8 ^ a.val :=
            Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 8 (Nat.le_succ a.val))
          rw [h3, h4] at this; exact this.symm
        have h5 : k % 8 ^ a.val < 8 ^ a.val := Nat.mod_lt _ h8a
        rw [h2, pow_succ]; unfold getExp at hlt7; nlinarith
      conv_lhs => rw [h1, add_assoc]
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, add_zero]
    have hmpow : 8 ^ m = 8 ^ (a.val + 1) * 8 ^ (m - (a.val + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hmpow, ← Nat.div_div_eq_div_mul, hdiv_eq, Nat.div_div_eq_div_mul, ← hmpow]
    exact Nat.div_eq_of_lt hk
  by_contra hge
  push Not at hge
  have hpos : 0 < (k + 8 ^ a.val) / 8 ^ m := Nat.div_pos hge (by positivity)
  omega

private lemma stepBranchA_lt {m : ℕ} (a : Fin m) (b hia lob rcb : ℕ) (hhia : hia ≤ 7)
    (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, x.1 < 8 ^ m) :
    ∀ x ∈ stepBranchA a.val b hia lob rcb L, x.1 < 8 ^ m := by
  induction L with
  | nil => simp [stepBranchA]
  | cons kc rest ih =>
    rcases kc with ⟨k, c⟩
    have hk : k < 8 ^ m := hL (k, c) (by simp)
    have hrest := ih fun y hy => hL y (by simp [hy])
    simp only [stepBranchA]
    split_ifs with hcond
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hlt7 : getExp k a.val < 7 := by
          have := (Bool.and_eq_true _ _).mp hcond
          have h1 : getExp k a.val < hia := by simpa [Nat.blt_eq] using this.1
          omega
        exact add_pow8_lt k a hk hlt7
      · exact hrest x hx
    · exact hrest

private lemma stepBranchB_lt {m : ℕ} (p a : ℕ) (b : Fin m) (hib loa rca : ℕ) (hhib : hib ≤ 7)
    (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, x.1 < 8 ^ m) :
    ∀ x ∈ stepBranchB p a b.val hib loa rca L, x.1 < 8 ^ m := by
  induction L with
  | nil => simp [stepBranchB]
  | cons kc rest ih =>
    rcases kc with ⟨k, c⟩
    have hk : k < 8 ^ m := hL (k, c) (by simp)
    have hrest := ih fun y hy => hL y (by simp [hy])
    simp only [stepBranchB]
    split_ifs with hcond hnc
    · exact hrest
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hlt7 : getExp k b.val < 7 := by
          have := (Bool.and_eq_true _ _).mp hcond
          have h1 : getExp k b.val < hib := by simpa [Nat.blt_eq] using this.1
          omega
        exact add_pow8_lt k b hk hlt7
      · exact hrest x hx
    · exact hrest

private lemma mergeInsert_lt {m : ℕ} (p k1 c1 : ℕ) (xs : List (ℕ × ℕ))
    (mergeXs : List (ℕ × ℕ) → List (ℕ × ℕ))
    (hk1 : k1 < 8 ^ m) (hxs : ∀ x ∈ xs, x.1 < 8 ^ m)
    (hmerge : ∀ zs, (∀ z ∈ zs, z.1 < 8 ^ m) → ∀ w ∈ mergeXs zs, w.1 < 8 ^ m)
    (ys : List (ℕ × ℕ)) (hys : ∀ y ∈ ys, y.1 < 8 ^ m) :
    ∀ w ∈ mergeInsert p k1 c1 xs mergeXs ys, w.1 < 8 ^ m := by
  induction ys with
  | nil =>
    intro w hw
    simp only [mergeInsert, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hk1
    · exact hxs w hw
  | cons y ys ih =>
    rcases y with ⟨k2, c2⟩
    have hk2 : k2 < 8 ^ m := hys (k2, c2) (by simp)
    have hys' : ∀ z ∈ ys, z.1 < 8 ^ m := fun z hz => hys z (by simp [hz])
    intro w hw
    simp only [mergeInsert] at hw
    split_ifs at hw
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hk1
      · exact hmerge _ hys w hw
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hk2
      · exact ih hys' w hw
    · exact hmerge _ hys' w hw
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hk1
      · exact hmerge _ hys' w hw

private lemma mergeMod_lt {m : ℕ} (p : ℕ) (xs ys : List (ℕ × ℕ))
    (hxs : ∀ x ∈ xs, x.1 < 8 ^ m) (hys : ∀ y ∈ ys, y.1 < 8 ^ m) :
    ∀ z ∈ mergeMod p xs ys, z.1 < 8 ^ m := by
  induction xs generalizing ys with
  | nil => simpa [mergeMod] using hys
  | cons x xs ih =>
    rcases x with ⟨k1, c1⟩
    exact mergeInsert_lt p k1 c1 xs (mergeMod p xs) (hxs (k1, c1) (by simp))
      (fun w hw => hxs w (by simp [hw]))
      (fun zs hzs => ih zs (fun w hw => hxs w (by simp [hw])) hzs) ys hys

private lemma evalFactors_lt {m : ℕ} (p : ℕ) (lo hi : Fin m → ℕ) (hhi : ∀ i, hi i ≤ 7)
    (fs : List (Fin m × Fin m)) (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, x.1 < 8 ^ m) :
    ∀ x ∈ evalFactors p lo hi fs L, x.1 < 8 ^ m := by
  induction fs generalizing L with
  | nil => simpa [evalFactors] using hL
  | cons q rest ih =>
    rcases q with ⟨a, b⟩
    simp only [evalFactors]
    exact ih _ (mergeMod_lt p _ _ (stepBranchA_lt a _ _ _ _ (hhi a) L hL)
      (stepBranchB_lt p _ b _ _ _ (hhi b) L hL))

private lemma encodeTarget_lt {m : ℕ} (target : Fin m → ℕ) (ht : ∀ i, target i ≤ 7) :
    encodeTarget target < 8 ^ m := by
  unfold encodeTarget
  suffices ∀ (L : List (Fin m)) (acc : ℕ),
      (∀ i ∈ L, (acc / 8 ^ i.val) % 8 = 0) → L.Nodup → acc < 8 ^ m →
      L.foldl (fun a i => a + target i * 8 ^ i.val) acc < 8 ^ m by
    exact this (List.finRange m) 0 (fun _ _ => by simp) (List.nodup_finRange m) (by positivity)
  intro L
  induction L with
  | nil => intro acc _ _ hacc; exact hacc
  | cons x xs ih =>
    intro acc hacc hnd hlt
    have hxnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxsnd : xs.Nodup := (List.nodup_cons.mp hnd).2
    have h8x : 0 < 8 ^ x.val := by positivity
    have hstep : acc + target x * 8 ^ x.val < 8 ^ m := by
      have h1 : acc / 8 ^ (x.val + 1) = (acc + target x * 8 ^ x.val) / 8 ^ (x.val + 1) := by
        have h2 : acc = 8 ^ (x.val + 1) * (acc / 8 ^ (x.val + 1)) + acc % 8 ^ (x.val + 1) :=
          (Nat.div_add_mod acc (8 ^ (x.val + 1))).symm
        have hrem : acc % 8 ^ (x.val + 1) + target x * 8 ^ x.val < 8 ^ (x.val + 1) := by
          have h3 : acc % 8 ^ (x.val + 1) = 8 ^ x.val * (acc / 8 ^ x.val % 8) + acc % 8 ^ x.val := by
            have := Nat.div_add_mod (acc % 8 ^ (x.val + 1)) (8 ^ x.val)
            have h4 : (acc % 8 ^ (x.val + 1)) / 8 ^ x.val = acc / 8 ^ x.val % 8 := by
              rw [pow_succ, Nat.mod_mul_right_div_self]
            have h5 : (acc % 8 ^ (x.val + 1)) % 8 ^ x.val = acc % 8 ^ x.val :=
              Nat.mod_mod_of_dvd acc (Nat.pow_dvd_pow 8 (Nat.le_succ x.val))
            rw [h4, h5] at this; exact this.symm
          have h6 : acc / 8 ^ x.val % 8 = 0 := hacc x (by simp)
          have h7 : acc % 8 ^ x.val < 8 ^ x.val := Nat.mod_lt _ h8x
          have h8 : target x ≤ 7 := ht x
          rw [h3, h6, mul_zero, zero_add, pow_succ]
          nlinarith
        conv_rhs => rw [h2, add_assoc]
        rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, add_zero]
      have hmpow : 8 ^ m = 8 ^ (x.val + 1) * 8 ^ (m - (x.val + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hdiv0 : (acc + target x * 8 ^ x.val) / 8 ^ m = 0 := by
        rw [hmpow, ← Nat.div_div_eq_div_mul, ← h1, Nat.div_div_eq_div_mul, ← hmpow]
        exact Nat.div_eq_of_lt hlt
      by_contra hge
      push Not at hge
      have hpos : 0 < (acc + target x * 8 ^ x.val) / 8 ^ m := Nat.div_pos hge (by positivity)
      omega
    have hacc' : ∀ i ∈ xs, ((acc + target x * 8 ^ x.val) / 8 ^ i.val) % 8 = 0 := by
      intro i hi
      have hne : i ≠ x := fun h => hxnot (h ▸ hi)
      have h1 := decode_encodeTarget_aux target ht [x] (List.nodup_singleton x) acc
        (fun j hj => hacc j (by simp [List.mem_singleton.mp hj])) i
      simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton, if_neg hne] at h1
      simpa [getExp] using h1.trans (hacc i (by simp [hi]))
    exact ih _ hacc' hxsnd hstep

lemma pairPoly_coeff_ne_zero_of_eval {m p : ℕ} (hp : 0 < p) (target : Fin m → ℕ)
    (ht : ∀ i, target i ≤ 7) (fs : List (Fin m × Fin m)) (hne : ∀ q ∈ fs, q.1 ≠ q.2)
    (hres : Nat.beq (sumCoeffOf p (evalFactors p target target fs [(0, 1 % p)]) (encodeTarget target)) 0 = false) :
    (pairPoly ℚ fs).coeff (Finsupp.equivFunOnFinite.symm target) ≠ 0 := by
  have hres' : sumCoeffOf p (evalFactors p target target fs [(0, 1 % p)]) (encodeTarget target) ≠ 0 := by
    intro h0; rw [h0] at hres; simp at hres
  apply pairPoly_coeff_rat_ne_zero_of_zmod (p := p)
  rw [← decode_encodeTarget target ht]
  rw [← coeff_evalFactors hp target target ht fs hne (decode m (encodeTarget target))
    (fun i => by rw [decode_encodeTarget target ht]; simp)]
  have hlt := evalFactors_lt p target target ht fs [(0, 1 % p)]
    (fun x hx => by simp at hx; subst hx; positivity)
  rw [toPoly_coeff_eq_sumCoeffOf _ _ hlt (encodeTarget_lt target ht)]
  intro hzero
  have hltp : sumCoeffOf p (evalFactors p target target fs [(0, 1 % p)]) (encodeTarget target) < p :=
    Nat.mod_lt _ hp
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hval := congrArg ZMod.val hzero
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hltp] at hval
  exact hres' hval

end SparsePoly

/-! ### Part 0C: All 12 Kernel-Verified CN Coefficient Certificates -/

section CNCerts

def pairsC4D : List (Fin 8 × Fin 8) :=
  [(0, 4), (1, 4), (2, 4), (3, 4), (4, 5), (4, 7), (0, 6), (1, 6), (2, 6), (3, 6), (5, 6), (6, 7),
   (0, 5), (1, 5), (2, 5), (3, 5), (0, 7), (1, 7), (2, 7), (3, 7), (0, 3), (1, 3), (2, 3), (0, 2),
   (1, 2), (0, 1)]
def tgtC4D : Fin 8 → ℕ
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 3

def pairsC5_0 : List (Fin 10 × Fin 10) :=
  [(0, 5), (1, 5), (3, 5), (4, 5), (5, 6), (5, 9), (0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7),
   (0, 9), (1, 6), (2, 6), (4, 6), (6, 7), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8), (2, 7), (3, 7),
   (7, 8), (2, 3), (2, 4), (2, 8), (2, 9), (3, 8), (4, 8), (8, 9), (3, 4), (3, 9), (4, 9)]
def tgtC5_0 : Fin 10 → ℕ
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 3 | ⟨9, _⟩ => 3

def pairsC5_1 : List (Fin 10 × Fin 10) :=
  [(0, 5), (1, 5), (3, 5), (4, 5), (5, 6), (5, 9), (5, 7), (0, 1), (0, 2), (0, 3), (0, 4), (0, 6),
   (0, 7), (0, 9), (1, 6), (2, 6), (4, 6), (6, 7), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8), (2, 7),
   (3, 7), (7, 8), (2, 3), (2, 4), (2, 8), (2, 9), (3, 8), (4, 8), (8, 9), (3, 4), (3, 9), (4, 9)]
def tgtC5_1 : Fin 10 → ℕ
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 3 | ⟨9, _⟩ => 3

def pairsC5_2s : List (Fin 10 × Fin 10) :=
  [(0, 5), (1, 5), (3, 5), (4, 5), (5, 6), (5, 9), (5, 7), (5, 8), (0, 1), (0, 2), (0, 3), (0, 4),
   (0, 6), (0, 7), (0, 9), (1, 6), (2, 6), (4, 6), (6, 7), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8),
   (2, 7), (3, 7), (7, 8), (2, 3), (2, 4), (2, 8), (2, 9), (3, 8), (4, 8), (8, 9), (3, 4), (3, 9),
   (4, 9)]
def tgtC5_2s : Fin 10 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 4 | ⟨9, _⟩ => 3

def pairsC5_2d : List (Fin 10 × Fin 10) :=
  [(0, 5), (1, 5), (3, 5), (4, 5), (5, 6), (5, 9), (5, 7), (0, 1), (0, 2), (0, 3), (0, 4), (0, 6),
   (0, 7), (0, 9), (1, 6), (2, 6), (4, 6), (6, 7), (6, 8), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8),
   (2, 7), (3, 7), (7, 8), (2, 3), (2, 4), (2, 8), (2, 9), (3, 8), (4, 8), (8, 9), (3, 4), (3, 9),
   (4, 9)]
def tgtC5_2d : Fin 10 → ℕ
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 4 | ⟨9, _⟩ => 3

def pairsC5_3p : List (Fin 10 × Fin 10) :=
  [(0, 5), (1, 5), (3, 5), (4, 5), (5, 6), (5, 9), (5, 7), (0, 1), (0, 2), (0, 3), (0, 4), (0, 6),
   (0, 7), (0, 9), (1, 6), (2, 6), (4, 6), (6, 7), (6, 9), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8),
   (2, 7), (3, 7), (7, 8), (7, 9), (2, 3), (2, 4), (2, 8), (2, 9), (3, 8), (4, 8), (8, 9), (3, 4),
   (3, 9), (4, 9)]
def tgtC5_3p : Fin 10 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 2 | ⟨9, _⟩ => 4

def pairsC5_3b : List (Fin 10 × Fin 10) :=
  [(0, 5), (1, 5), (3, 5), (4, 5), (5, 6), (5, 9), (5, 7), (0, 1), (0, 2), (0, 3), (0, 4), (0, 6),
   (0, 7), (0, 9), (1, 6), (2, 6), (4, 6), (6, 7), (6, 8), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8),
   (2, 7), (3, 7), (7, 8), (7, 9), (2, 3), (2, 4), (2, 8), (2, 9), (3, 8), (4, 8), (8, 9), (3, 4),
   (3, 9), (4, 9)]
def tgtC5_3b : Fin 10 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 4 | ⟨9, _⟩ => 4

def pairsC5_4 : List (Fin 10 × Fin 10) :=
  [(0, 5), (1, 5), (3, 5), (4, 5), (5, 6), (5, 9), (5, 7), (5, 8), (0, 1), (0, 2), (0, 3), (0, 4),
   (0, 6), (0, 7), (0, 9), (1, 6), (2, 6), (4, 6), (6, 7), (6, 8), (1, 2), (1, 3), (1, 4), (1, 7),
   (1, 8), (2, 7), (3, 7), (7, 8), (7, 9), (2, 3), (2, 4), (2, 8), (2, 9), (3, 8), (4, 8), (8, 9),
   (3, 4), (3, 9), (4, 9)]
def tgtC5_4 : Fin 10 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 4 | ⟨9, _⟩ => 4

def pairsC5_5 : List (Fin 10 × Fin 10) :=
  [(0, 5), (1, 5), (3, 5), (4, 5), (5, 6), (5, 9), (5, 7), (5, 8), (0, 6), (1, 6), (2, 6), (4, 6),
   (6, 7), (6, 8), (6, 9), (0, 7), (1, 7), (2, 7), (3, 7), (7, 8), (7, 9), (1, 8), (2, 8), (3, 8),
   (4, 8), (8, 9), (0, 9), (2, 9), (3, 9), (4, 9), (0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3),
   (1, 4), (2, 3), (2, 4), (3, 4)]
def tgtC5_5 : Fin 10 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 4 | ⟨9, _⟩ => 4

def pairsC6 : List (Fin 12 × Fin 12) :=
  [(0, 7), (1, 7), (2, 7), (5, 7), (6, 7), (7, 8), (7, 10), (0, 8), (1, 8), (2, 8), (3, 8), (8, 9),
   (8, 11), (0, 1), (0, 2), (0, 4), (0, 5), (0, 11), (0, 6), (1, 6), (4, 6), (5, 6), (6, 11), (6, 9),
   (1, 2), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 9), (2, 10), (3, 9), (4, 9), (9, 10), (3, 4),
   (3, 5), (3, 10), (3, 11), (4, 10), (5, 10), (10, 11), (4, 5), (4, 11), (5, 11)]
def tgtC6 : Fin 12 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 2 | ⟨9, _⟩ => 3 | ⟨10, _⟩ => 3 | ⟨11, _⟩ => 3

def pairsC7 : List (Fin 14 × Fin 14) :=
  [(0, 13), (4, 13), (5, 13), (6, 13), (7, 13), (12, 13), (0, 6), (1, 6), (4, 6), (5, 6), (6, 7),
   (6, 8), (6, 12), (0, 7), (1, 7), (5, 7), (7, 8), (0, 1), (0, 2), (0, 5), (0, 8), (0, 9), (1, 8),
   (2, 8), (8, 9), (1, 2), (1, 3), (1, 9), (1, 10), (2, 9), (3, 9), (9, 10), (2, 3), (2, 4), (2, 10),
   (2, 11), (3, 10), (4, 10), (10, 11), (3, 4), (3, 5), (3, 11), (3, 12), (4, 11), (5, 11), (11, 12),
   (4, 5), (4, 12), (5, 12)]
def tgtC7 : Fin 14 → ℕ
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 3 | ⟨9, _⟩ => 3 | ⟨10, _⟩ => 3 | ⟨11, _⟩ => 3 | ⟨12, _⟩ => 3 | ⟨13, _⟩ => 2

def pairsInit : List (Fin 15 × Fin 15) :=
  [(14, 6), (6, 0), (6, 1), (6, 7), (6, 12), (6, 13), (14, 0), (0, 1), (0, 7), (0, 2), (0, 8),
   (0, 12), (0, 13), (14, 7), (7, 1), (7, 2), (7, 8), (14, 1), (1, 2), (1, 8), (1, 3), (1, 9),
   (8, 2), (8, 3), (8, 9), (2, 3), (2, 9), (2, 4), (2, 10), (9, 3), (9, 4), (9, 10), (3, 4),
   (3, 10), (3, 5), (3, 11), (10, 4), (10, 5), (10, 11)]
def loInit : Fin 15 → ℕ
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 3 | ⟨9, _⟩ => 3 | ⟨10, _⟩ => 3 | ⟨11, _⟩ => 0
  | ⟨12, _⟩ => 0 | ⟨13, _⟩ => 0 | ⟨14, _⟩ => 0
def hiInit : Fin 15 → ℕ
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 7 | ⟨5, _⟩ => 7
  | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 3 | ⟨9, _⟩ => 3 | ⟨10, _⟩ => 3 | ⟨11, _⟩ => 7
  | ⟨12, _⟩ => 7 | ⟨13, _⟩ => 7 | ⟨14, _⟩ => 7

set_option maxHeartbeats 2000000 in
lemma cert_C4D : (pairPoly ℚ pairsC4D).coeff (Finsupp.equivFunOnFinite.symm tgtC4D) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 7) tgtC4D (by decide) pairsC4D (by decide) rfl

set_option maxHeartbeats 4000000 in
lemma cert_C5_0 : (pairPoly ℚ pairsC5_0).coeff (Finsupp.equivFunOnFinite.symm tgtC5_0) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 2) tgtC5_0 (by decide) pairsC5_0 (by decide) rfl

set_option maxHeartbeats 4000000 in
lemma cert_C5_1 : (pairPoly ℚ pairsC5_1).coeff (Finsupp.equivFunOnFinite.symm tgtC5_1) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 7) tgtC5_1 (by decide) pairsC5_1 (by decide) rfl

set_option maxHeartbeats 4000000 in
lemma cert_C5_2s : (pairPoly ℚ pairsC5_2s).coeff (Finsupp.equivFunOnFinite.symm tgtC5_2s) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 2) tgtC5_2s (by decide) pairsC5_2s (by decide) rfl

set_option maxHeartbeats 4000000 in
lemma cert_C5_2d : (pairPoly ℚ pairsC5_2d).coeff (Finsupp.equivFunOnFinite.symm tgtC5_2d) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 7) tgtC5_2d (by decide) pairsC5_2d (by decide) rfl

set_option maxHeartbeats 4000000 in
lemma cert_C5_3p : (pairPoly ℚ pairsC5_3p).coeff (Finsupp.equivFunOnFinite.symm tgtC5_3p) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 7) tgtC5_3p (by decide) pairsC5_3p (by decide) rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma cert_C5_3b : (pairPoly ℚ pairsC5_3b).coeff (Finsupp.equivFunOnFinite.symm tgtC5_3b) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 7) tgtC5_3b (by decide) pairsC5_3b (by decide) rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma cert_C5_4 : (pairPoly ℚ pairsC5_4).coeff (Finsupp.equivFunOnFinite.symm tgtC5_4) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 7) tgtC5_4 (by decide) pairsC5_4 (by decide) rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma cert_C5_5 : (pairPoly ℚ pairsC5_5).coeff (Finsupp.equivFunOnFinite.symm tgtC5_5) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 7) tgtC5_5 (by decide) pairsC5_5 (by decide) rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma cert_C6 : (pairPoly ℚ pairsC6).coeff (Finsupp.equivFunOnFinite.symm tgtC6) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 2) tgtC6 (by decide) pairsC6 (by decide) rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma cert_C7 : (pairPoly ℚ pairsC7).coeff (Finsupp.equivFunOnFinite.symm tgtC7) ≠ 0 :=
  pairPoly_coeff_ne_zero_of_eval (by norm_num : 0 < 2) tgtC7 (by decide) pairsC7 (by decide) rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma cert_Init_eval :
    evalFactors 2 loInit hiInit pairsInit [(0, 1)] = [(1240631905069, 1), (1249221806893, 1)] :=
  rfl

-- Transfer step in ZMod 2: vars 0=xk, 1=yk1, 2=xk1, 3=xk2, 4=yk2
-- P(k) * (xk1 + yk1) = pairPoly (ZMod 2) [(0,2),(0,1),(1,2),(0,3),(0,4),(1,3),(1,4),(2,1)]
def pairsTrans : List (Fin 5 × Fin 5) :=
  [(0, 2), (0, 1), (1, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 1)]
def loTrans : Fin 5 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 0
def hiTrans : Fin 5 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 7

lemma cert_Trans_eval :
    evalFactors 2 loTrans hiTrans pairsTrans [(0, 1)] = [(540, 1), (4124, 1)] :=
  rfl

-- Final step in ZMod 2: vars 0=xn1, 1=yn, 2=xn
-- P(n-1) * (xn + yn) = pairPoly (ZMod 2) [(0,2),(0,1),(1,2),(2,1)], target (2,0,2)
def pairsFinal : List (Fin 3 × Fin 3) := [(0, 2), (0, 1), (1, 2), (2, 1)]
def tgtFinal : Fin 3 → ℕ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2

lemma cert_Final_eval :
    sumCoeffOf 2 (evalFactors 2 tgtFinal tgtFinal pairsFinal [(0, 1)]) (encodeTarget tgtFinal) = 1 :=
  rfl

end CNCerts

section GraphCore

open Classical

/-! ### Part 1A: Seeing relation, induced vertex deletion, and coloring extension -/

def sees {V : Type*} (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ x ∈ e, ∃ y ∈ f, x = y ∨ G.Adj x y

lemma sees_symm {V : Type*} {G : SimpleGraph V} {e f : Sym2 V} (h : sees G e f) :
    sees G f e := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine ⟨y, hy, x, hx, ?_⟩
  rcases hxy with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr hadj.symm

lemma isStrongEdgeColouring_iff {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {c : G.edgeSet → Fin m} :
    IsStrongEdgeColouring G c ↔ ∀ e f : G.edgeSet, e ≠ f → c e = c f → ¬ sees G e f := by
  unfold IsStrongEdgeColouring sees
  constructor
  · intro h e f hef hce ⟨x, hx, y, hy, hxy⟩
    have := h e f hef hce x hx y hy
    rcases hxy with rfl | hadj
    · exact this.1 rfl
    · exact this.2 hadj
  · intro h e f hef hce x hx y hy
    constructor
    · intro hxy; exact h e f hef hce ⟨x, hx, y, hy, Or.inl hxy⟩
    · intro hadj; exact h e f hef hce ⟨x, hx, y, hy, Or.inr hadj⟩

def deleteVerts {V : Type*} (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ U ∧ v ∉ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma deleteVerts_le {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    deleteVerts G U ≤ G :=
  fun _ _ h => h.1

lemma deleteVerts_neighborFinset_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (v : V) : (deleteVerts G U).neighborFinset v ⊆ G.neighborFinset v := by
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw.1

lemma deleteVerts_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (v : V) :
    (deleteVerts G U).degree v ≤ G.degree v := by
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using
    Finset.card_le_card (deleteVerts_neighborFinset_subset G U v)

lemma deleteVerts_maxDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    (deleteVerts G U).maxDegree ≤ G.maxDegree := by
  by_cases hV : Nonempty V
  · obtain ⟨v, hv⟩ := (deleteVerts G U).exists_maximal_degree_vertex
    rw [hv]
    exact (deleteVerts_degree_le G U v).trans (G.degree_le_maxDegree v)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [SimpleGraph.maxDegree]

lemma deleteVerts_mem_edgeSet_iff {V : Type*} (G : SimpleGraph V) (U : Finset V) (e : Sym2 V) :
    e ∈ (deleteVerts G U).edgeSet ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∉ U := by
  refine Sym2.ind (fun u v => ?_) e
  simp only [SimpleGraph.mem_edgeSet, deleteVerts, Sym2.mem_iff]
  constructor
  · intro ⟨hadj, hu, hv⟩
    exact ⟨hadj, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩
  · intro ⟨hadj, hnot⟩
    exact ⟨hadj, hnot u (Or.inl rfl), hnot v (Or.inr rfl)⟩

lemma deleteVerts_edgeFinset_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    (deleteVerts G U).edgeFinset ⊆ G.edgeFinset := by
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  exact ((deleteVerts_mem_edgeSet_iff G U e).mp he).1

lemma deleteVerts_edgeFinset_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    {u v : V} (hu : u ∈ U) (hadj : G.Adj u v) :
    (deleteVerts G U).edgeFinset.card < G.edgeFinset.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (deleteVerts_edgeFinset_subset G U)]
  refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
  rw [SimpleGraph.mem_edgeFinset, deleteVerts_mem_edgeSet_iff]
  intro ⟨_, hnot⟩
  exact hnot u (Sym2.mem_mk_left u v) hu

lemma sees_deleteVerts_iff {V : Type*} (G : SimpleGraph V) (U : Finset V)
    {e f : Sym2 V} (he : e ∈ (deleteVerts G U).edgeSet) (hf : f ∈ (deleteVerts G U).edgeSet) :
    sees G e f ↔ sees (deleteVerts G U) e f := by
  have he' := ((deleteVerts_mem_edgeSet_iff G U e).mp he).2
  have hf' := ((deleteVerts_mem_edgeSet_iff G U f).mp hf).2
  unfold sees
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x, hx, y, hy, ?_⟩
    rcases hxy with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr ⟨hadj, he' x hx, hf' y hy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x, hx, y, hy, ?_⟩
    rcases hxy with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr hadj.1

noncomputable def forbid {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) {k : ℕ}
    (φ : (deleteVerts G U).edgeSet → Fin k) (e : Sym2 V) : Finset (Fin k) :=
  ((Finset.univ : Finset (deleteVerts G U).edgeSet).filter (fun f => sees G e f.1)).image φ

noncomputable def avail {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) {k : ℕ}
    (φ : (deleteVerts G U).edgeSet → Fin k) (e : Sym2 V) : Finset (Fin k) :=
  Finset.univ \ forbid G U φ e

lemma mem_avail_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) {k : ℕ}
    (φ : (deleteVerts G U).edgeSet → Fin k) (e : Sym2 V) (col : Fin k) :
    col ∈ avail G U φ e ↔ ∀ f : (deleteVerts G U).edgeSet, sees G e f.1 → φ f ≠ col := by
  simp only [avail, Finset.mem_sdiff, Finset.mem_univ, true_and, forbid, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · intro h f hsee heq
    exact h ⟨f, hsee, heq⟩
  · rintro h ⟨f, hsee, heq⟩
    exact h f hsee heq

lemma card_forbid_le {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) {k : ℕ}
    (φ : (deleteVerts G U).edgeSet → Fin k) (e : Sym2 V) :
    (forbid G U φ e).card ≤ ((deleteVerts G U).edgeFinset.filter (fun f => sees G e f)).card := by
  unfold forbid
  refine Finset.card_image_le.trans (le_of_eq ?_)
  refine Finset.card_bij (fun f _ => f.1) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr f.2, hf⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro f hf
    rw [Finset.mem_filter] at hf
    exact ⟨⟨f, SimpleGraph.mem_edgeFinset.mp hf.1⟩, by simp [hf.2], rfl⟩

lemma card_avail_ge {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) {k : ℕ}
    (φ : (deleteVerts G U).edgeSet → Fin k) (e : Sym2 V) (b : ℕ)
    (hb : ((deleteVerts G U).edgeFinset.filter (fun f => sees G e f)).card ≤ b) :
    k - b ≤ (avail G U φ e).card := by
  unfold avail
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have := (card_forbid_le G U φ e).trans hb
  omega

lemma extend_coloring_of_cover {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Finset V} {k m : ℕ}
    {φ : (deleteVerts G U).edgeSet → Fin k} (hφ : IsStrongEdgeColouring (deleteVerts G U) φ)
    (es : Fin m → Sym2 V)
    (hcover : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e)
    (a : Fin m → Fin k)
    (havail : ∀ i, a i ∈ avail G U φ (es i))
    (hpair : ∀ i j, es i ≠ es j → sees G (es i) (es j) → a i ≠ a j) :
    ∃ c : G.edgeSet → Fin k, IsStrongEdgeColouring G c := by
  let c : G.edgeSet → Fin k := fun e =>
    if h : e.1 ∈ (deleteVerts G U).edgeSet then φ ⟨e.1, h⟩
    else
      have hex : ∃ u ∈ U, u ∈ e.1 := by
        by_contra hno
        push Not at hno
        exact h ((deleteVerts_mem_edgeSet_iff G U e.1).mpr ⟨e.2, fun x hx hu => hno x hu hx⟩)
      a (hcover e.1 e.2 hex).choose
  refine ⟨c, isStrongEdgeColouring_iff.mpr ?_⟩
  intro e f hef hce hsee
  by_cases he : e.1 ∈ (deleteVerts G U).edgeSet <;> by_cases hf : f.1 ∈ (deleteVerts G U).edgeSet
  · simp only [c, dif_pos he, dif_pos hf] at hce
    have hne' : (⟨e.1, he⟩ : (deleteVerts G U).edgeSet) ≠ ⟨f.1, hf⟩ :=
      fun h => hef (Subtype.ext (by injection h))
    exact isStrongEdgeColouring_iff.mp hφ _ _ hne' hce ((sees_deleteVerts_iff G U he hf).mp hsee)
  · simp only [c, dif_pos he, dif_neg hf] at hce
    set hfex : ∃ u ∈ U, u ∈ f.1 := by
      by_contra hno; push Not at hno
      exact hf ((deleteVerts_mem_edgeSet_iff G U f.1).mpr ⟨f.2, fun x hx hu => hno x hu hx⟩)
    set j := (hcover f.1 f.2 hfex).choose
    have hj : es j = f.1 := (hcover f.1 f.2 hfex).choose_spec
    have hmem := (mem_avail_iff G U φ (es j) (a j)).mp (havail j) ⟨e.1, he⟩ (hj ▸ sees_symm hsee)
    exact hmem hce
  · simp only [c, dif_neg he, dif_pos hf] at hce
    set heex : ∃ u ∈ U, u ∈ e.1 := by
      by_contra hno; push Not at hno
      exact he ((deleteVerts_mem_edgeSet_iff G U e.1).mpr ⟨e.2, fun x hx hu => hno x hu hx⟩)
    set i := (hcover e.1 e.2 heex).choose
    have hi : es i = e.1 := (hcover e.1 e.2 heex).choose_spec
    have hmem := (mem_avail_iff G U φ (es i) (a i)).mp (havail i) ⟨f.1, hf⟩ (hi ▸ hsee)
    exact hmem hce.symm
  · simp only [c, dif_neg he, dif_neg hf] at hce
    set heex : ∃ u ∈ U, u ∈ e.1 := by
      by_contra hno; push Not at hno
      exact he ((deleteVerts_mem_edgeSet_iff G U e.1).mpr ⟨e.2, fun x hx hu => hno x hu hx⟩)
    set hfex : ∃ u ∈ U, u ∈ f.1 := by
      by_contra hno; push Not at hno
      exact hf ((deleteVerts_mem_edgeSet_iff G U f.1).mpr ⟨f.2, fun x hx hu => hno x hu hx⟩)
    set i := (hcover e.1 e.2 heex).choose
    set j := (hcover f.1 f.2 hfex).choose
    have hi : es i = e.1 := (hcover e.1 e.2 heex).choose_spec
    have hj : es j = f.1 := (hcover f.1 f.2 hfex).choose_spec
    have hne_es : es i ≠ es j := by rw [hi, hj]; exact fun h => hef (Subtype.ext h)
    exact hpair i j hne_es (by rw [hi, hj]; exact hsee) hce

/-! ### Part 1B: Seeing-count helpers via incidence finsets -/

noncomputable def incFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => x ∈ e)

lemma card_incFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    (incFinset G x).card = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun e he => (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2).choose)
    ?_ ?_ ?_
  · intro e he
    have he1 := Finset.mem_filter.mp he
    have hspec : e = s(x, (Sym2.mem_iff_exists.mp he1.2).choose) :=
      (Sym2.mem_iff_exists.mp he1.2).choose_spec
    rw [SimpleGraph.mem_neighborFinset]
    have hadj : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he1.1
    rw [hspec] at hadj
    exact hadj
  · intro e1 he1 e2 he2 h
    have h1 := (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he1).2).choose_spec
    have h2 := (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he2).2).choose_spec
    rw [h1, h2, h]
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    have hmem : s(x, y) ∈ incFinset G x :=
      Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hy, Sym2.mem_mk_left x y⟩
    refine ⟨s(x, y), hmem, ?_⟩
    set w := (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hmem).2).choose
    have hspec : s(x, y) = s(x, w) :=
      (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hmem).2).choose_spec
    rcases Sym2.eq_iff.mp hspec with ⟨_, hyw⟩ | ⟨_, hyx⟩
    · exact hyw.symm
    · exact (G.loopless.irrefl x (hyx ▸ hy)).elim

lemma degree_deleteVerts_le_sub {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (x : V) :
    (deleteVerts G U).degree x ≤ G.degree x - (G.neighborFinset x ∩ U).card := by
  have hsub : (deleteVerts G U).neighborFinset x ⊆ G.neighborFinset x \ U := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    exact ⟨hy.1, hy.2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
  have hsdiff : (G.neighborFinset x \ U).card = G.degree x - (G.neighborFinset x ∩ U).card := by
    rw [Finset.card_sdiff, Finset.inter_comm, SimpleGraph.card_neighborFinset_eq_degree]
  omega

lemma degree_deleteVerts_le_of_adj_U {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (x : V) {S : Finset V} (hSU : S ⊆ U) (hSadj : ∀ u ∈ S, G.Adj x u) :
    (deleteVerts G U).degree x ≤ G.maxDegree - S.card := by
  have h1 := degree_deleteVerts_le_sub G U x
  have h2 : S ⊆ G.neighborFinset x ∩ U := by
    intro u hu
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨hSadj u hu, hSU hu⟩
  have h3 := Finset.card_le_card h2
  have h4 := G.degree_le_maxDegree x
  omega

lemma seeing_subset_biUnion {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (u v : V) (W : Finset V)
    (hW : ∀ y : V, y ∉ U → (y = u ∨ y = v ∨ G.Adj u y ∨ G.Adj v y) → y ∈ W) :
    (deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, v) f) ⊆
      W.biUnion (incFinset (deleteVerts G U)) := by
  intro f hf
  rw [Finset.mem_filter] at hf
  obtain ⟨x, hx, y, hy, hxy⟩ := hf.2
  have hyU : y ∉ U := ((deleteVerts_mem_edgeSet_iff G U f).mp (SimpleGraph.mem_edgeFinset.mp hf.1)).2 y hy
  rw [Finset.mem_biUnion]
  refine ⟨y, hW y hyU ?_, Finset.mem_filter.mpr ⟨hf.1, hy⟩⟩
  rw [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> rcases hxy with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl hadj))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr hadj))

lemma card_seeing_le_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (u v : V) (W : Finset V)
    (hW : ∀ y : V, y ∉ U → (y = u ∨ y = v ∨ G.Adj u y ∨ G.Adj v y) → y ∈ W) :
    ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, v) f)).card ≤
      ∑ y ∈ W, (deleteVerts G U).degree y := by
  calc ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, v) f)).card
      ≤ (W.biUnion (incFinset (deleteVerts G U))).card :=
        Finset.card_le_card (seeing_subset_biUnion G U u v W hW)
    _ ≤ ∑ y ∈ W, (incFinset (deleteVerts G U) y).card := Finset.card_biUnion_le
    _ = ∑ y ∈ W, (deleteVerts G U).degree y :=
        Finset.sum_congr rfl fun y _ => card_incFinset _ y

lemma card_seeing_pendant {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (u w : V) (hu : u ∈ U) (hw : w ∉ U)
    (hother : ∀ z, G.Adj u z → z ≠ w → z ∈ U) :
    ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, w) f)).card ≤
      (deleteVerts G U).degree w +
        ∑ z ∈ (deleteVerts G U).neighborFinset w, ((deleteVerts G U).degree z - 1) := by
  let G' := deleteVerts G U
  let A := incFinset G' w
  let B := (G'.neighborFinset w).biUnion (fun z => (incFinset G' z).erase s(w, z))
  have hsub : G'.edgeFinset.filter (fun f => sees G s(u, w) f) ⊆ A ∪ B := by
    intro f hf
    rw [Finset.mem_filter] at hf
    by_cases hwf : w ∈ f
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, hwf⟩)
    · apply Finset.mem_union_right
      obtain ⟨x, hx, y, hy, hxy⟩ := hf.2
      have hyU : y ∉ U := ((deleteVerts_mem_edgeSet_iff G U f).mp (SimpleGraph.mem_edgeFinset.mp hf.1)).2 y hy
      rw [Sym2.mem_iff] at hx
      have hyw : G'.Adj w y := by
        rcases hx with rfl | rfl
        · rcases hxy with rfl | hadj
          · exact absurd hu hyU
          · by_cases hyw' : y = w
            · subst hyw'; exact absurd hy hwf
            · exact absurd (hother y hadj hyw') hyU
        · rcases hxy with rfl | hadj
          · exact absurd hy hwf
          · exact ⟨hadj, hw, hyU⟩
      rw [Finset.mem_biUnion]
      refine ⟨y, (SimpleGraph.mem_neighborFinset G' _ _).mpr hyw,
        Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hf.1, hy⟩⟩⟩
      intro hfeq
      rw [hfeq] at hwf
      exact hwf (Sym2.mem_mk_left w y)
  calc (G'.edgeFinset.filter (fun f => sees G s(u, w) f)).card
      ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ G'.degree w + ∑ z ∈ G'.neighborFinset w, ((incFinset G' z).erase s(w, z)).card := by
        rw [card_incFinset]
        exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ = G'.degree w + ∑ z ∈ G'.neighborFinset w, (G'.degree z - 1) := by
        congr 1
        refine Finset.sum_congr rfl fun z hz => ?_
        have hadj : G'.Adj w z := (SimpleGraph.mem_neighborFinset G' _ _).mp hz
        have hmem : s(w, z) ∈ incFinset G' z :=
          Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_right w z⟩
        rw [Finset.card_erase_of_mem hmem, card_incFinset]

/-! ### Part 1C: Hall's Marriage Theorem & Greedy Coloring Helpers -/

lemma hall_or_bad {m c : ℕ} (S : Fin m → Finset (Fin c)) :
    (∃ f : Fin m → Fin c, Function.Injective f ∧ ∀ i, f i ∈ S i) ∨
    (∃ I : Finset (Fin m), (I.biUnion S).card < I.card) := by
  by_cases h : ∀ I : Finset (Fin m), I.card ≤ (I.biUnion S).card
  · left
    obtain ⟨f, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' S).mp h
    exact ⟨f, hinj, hmem⟩
  · right
    push Not at h
    exact h

lemma hall_of_size_bounds {m c : ℕ} (S : Fin m → Finset (Fin c))
    (h : ∀ I : Finset (Fin m), I.Nonempty → ∃ i ∈ I, I.card ≤ (S i).card) :
    ∃ f : Fin m → Fin c, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  rcases hall_or_bad S with hok | ⟨I, hbad⟩
  · exact hok
  · exfalso
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, hle⟩ := h I hne
    have hsub : S i ⊆ I.biUnion S := Finset.subset_biUnion_of_mem S hi
    have := Finset.card_le_card hsub
    omega

lemma hall_pair_inter {m c : ℕ} (S : Fin m → Finset (Fin c))
    {I : Finset (Fin m)} (hI : (I.biUnion S).card < I.card)
    {u v : Fin m} (hu : u ∈ I) (hv : v ∈ I) (hsum : I.card ≤ (S u).card + (S v).card) :
    (S u ∩ S v).Nonempty := by
  have hsub : S u ∪ S v ⊆ I.biUnion S := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact Finset.mem_biUnion.mpr ⟨u, hu, hx⟩
    · exact Finset.mem_biUnion.mpr ⟨v, hv, hx⟩
  have h1 : (S u ∪ S v).card ≤ (I.biUnion S).card := Finset.card_le_card hsub
  have h2 := Finset.card_union_add_card_inter (S u) (S v)
  exact Finset.card_pos.mp (by omega)

lemma greedy_distinct_color :
    ∀ {m c : ℕ} (S : Fin m → Finset (Fin c)),
      (∀ i : Fin m, i.val < (S i).card) →
      ∃ f : Fin m → Fin c, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  intro m
  induction m with
  | zero =>
    intro c _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro c S hcard
    obtain ⟨f0, hinj0, hmem0⟩ := ih (fun i : Fin m => S i.castSucc) (fun i => hcard i.castSucc)
    let used : Finset (Fin c) := Finset.univ.image f0
    have hused : used.card ≤ m := Finset.card_image_le.trans (by simp)
    have hlast : m < (S (Fin.last m)).card := hcard (Fin.last m)
    have hrem : (S (Fin.last m) \ used).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_inter (S (Fin.last m)) used
      have : (S (Fin.last m) ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨col, hcol⟩ := hrem
    rw [Finset.mem_sdiff] at hcol
    let f : Fin (m + 1) → Fin c := Fin.snoc f0 col
    refine ⟨f, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _; rfl
      · intro hij; exfalso
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact hcol.2 (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩)
      · intro hij; exfalso
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact hcol.2 (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩)
      · intro hij
        simp only [f, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hinj0 hij)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [f] using hcol.1
      · simpa [f] using hmem0 i'

/-! ### Part 1D: Simple Cycles and Shortest Cycle Extraction -/

def IsCycle {V : Type*} (G : SimpleGraph V) {n : ℕ} (v : Fin n → V) : Prop :=
  3 ≤ n ∧ Function.Injective v ∧
    ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)

lemma exists_cycle_of_minDegree_ge_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hne : G.edgeFinset.Nonempty)
    (hdeg : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v) :
    ∃ (n : ℕ) (v : Fin n → V), IsCycle G v := by
  let IsSimplePath (p : List V) : Prop := p.Nodup ∧ p.IsChain G.Adj ∧ 2 ≤ p.length
  have hex2 : ∃ p : List V, IsSimplePath p := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      refine ⟨[x, y], ?_, ?_, by simp⟩
      · simp [G.ne_of_adj hadj]
      · simp [hadj]
  have hlen_le : ∀ p : List V, p.Nodup → p.length ≤ Fintype.card V := by
    intro p hp
    have := List.toFinset_card_of_nodup hp
    rw [← this]
    exact Finset.card_le_univ _
  let lens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ p : List V, IsSimplePath p ∧ p.length = k)
  have hlens_ne : lens.Nonempty := by
    obtain ⟨p, hp⟩ := hex2
    refine ⟨p.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, p, hp, rfl⟩⟩
    exact Nat.lt_succ_of_le (hlen_le p hp.1)
  let M := lens.max' hlens_ne
  have hMmem : M ∈ lens := Finset.max'_mem lens hlens_ne
  obtain ⟨p, ⟨hnd, hchain, hlen2⟩, hpM⟩ := (Finset.mem_filter.mp hMmem).2
  have hmax : ∀ q : List V, IsSimplePath q → q.length ≤ p.length := by
    intro q hq
    have hqmem : q.length ∈ lens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le q hq.1)), q, hq, rfl⟩
    rw [hpM]
    exact Finset.le_max' lens q.length hqmem
  let u := p[p.length - 1]'(by omega)
  let prev := p[p.length - 2]'(by omega)
  have hadj_prev : G.Adj prev u := by
    have h := List.isChain_iff_getElem.mp hchain (p.length - 2) (by omega)
    have hidx : p.length - 2 + 1 = p.length - 1 := by omega
    simpa [prev, u, hidx] using h
  have hdegu : 2 ≤ G.degree u := hdeg u ((G.degree_pos_iff_exists_adj u).mpr ⟨prev, hadj_prev.symm⟩)
  have hne_other : ((G.neighborFinset u).erase prev).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj_prev.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨w, hw⟩ := hne_other
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
  have hw_ne_prev : w ≠ prev := hw.1
  have hadj_uw : G.Adj u w := hw.2
  have hw_mem : w ∈ p := by
    by_contra hnot
    let q := p ++ [w]
    have hqnd : q.Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton w, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]; intro h; exact hnot (h ▸ hx)⟩
    have hqchain : q.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [q, List.length_append, List.length_singleton] at hi
      by_cases hil : i + 1 < p.length
      · have h1 : q[i] = p[i] := List.getElem_append_left (by omega)
        have h2 : q[i + 1] = p[i + 1] := List.getElem_append_left hil
        rw [h1, h2]
        exact List.isChain_iff_getElem.mp hchain i hil
      · have hi_eq : i = p.length - 1 := by omega
        have h1 : q[i] = u := by
          have := List.getElem_append_left (as := p) (bs := [w]) (i := i) (by omega : i < p.length) (h' := by simp; omega)
          simpa [q, u, hi_eq] using this
        have h2 : q[i + 1] = w := by
          have := List.getElem_append_right (as := p) (bs := [w]) (i := i + 1) (by omega) (h₂ := by simp; omega)
          have hsub : i + 1 - p.length = 0 := by omega
          simpa [q, hsub] using this
        rw [h1, h2]
        exact hadj_uw
    have hle := hmax q ⟨hqnd, hqchain, by simp [q]; omega⟩
    simp [q] at hle
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hw_mem
  have hidx_ne1 : idx ≠ p.length - 1 := by
    intro h; subst h; exact G.ne_of_adj hadj_uw (by simpa [u] using hidx_eq)
  have hidx_ne2 : idx ≠ p.length - 2 := by
    intro h; subst h; exact hw_ne_prev (by simpa [prev] using hidx_eq.symm)
  have hidx_small : idx + 2 < p.length := by omega
  let n := p.length - idx
  have hn3 : 3 ≤ n := by omega
  let v : Fin n → V := fun i => p[idx + i.val]'(by omega)
  refine ⟨n, v, hn3, ?_, ?_⟩
  · intro i j hij
    have h := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨idx + i.val, by omega⟩)
      (a₂ := ⟨idx + j.val, by omega⟩) hij
    have hv : idx + i.val = idx + j.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro i
    by_cases hlast : i.val + 1 < n
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlast
      simp only [v, hmod]
      have h1 := List.isChain_iff_getElem.mp hchain (idx + i.val) (by omega)
      have hidx2 : idx + i.val + 1 = idx + (i.val + 1) := by omega
      simpa [hidx2] using h1
    · have hilast : i.val + 1 = n := by omega
      have hmod : (i.val + 1) % n = 0 := by rw [hilast, Nat.mod_self]
      simp only [v, hmod, add_zero]
      have h1 : p[idx + i.val]'(by omega) = u := by
        have : idx + i.val = p.length - 1 := by omega
        simp [u, this]
      rw [h1, hidx_eq]
      exact hadj_uw

lemma exists_shortest_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hne : G.edgeFinset.Nonempty)
    (hdeg : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v) :
    ∃ (n : ℕ) (v : Fin n → V), IsCycle G v ∧
      ∀ (m : ℕ) (w : Fin m → V), IsCycle G w → n ≤ m := by
  have hex : ∃ n, ∃ v : Fin n → V, IsCycle G v := exists_cycle_of_minDegree_ge_two G hne hdeg
  let n := Nat.find hex
  obtain ⟨v, hv⟩ := Nat.find_spec hex
  exact ⟨n, v, hv, fun m w hw => Nat.find_min' hex ⟨w, hw⟩⟩

/-! ### Part 2: `G.maxDegree ≤ 2` ⇒ Strong 5-Edge-Colouring -/

private lemma strong_five_coloring_aux :
    ∀ (E : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      G.edgeFinset.card = E → G.maxDegree ≤ 2 →
      ∃ c : G.edgeSet → Fin 5, IsStrongEdgeColouring G c := by
  intro E
  induction E using Nat.strong_induction_on with
  | h E ih =>
    intro V _ G hE hΔ
    by_cases hempty : G.edgeFinset = ∅
    · refine ⟨fun e => False.elim ?_, fun e => False.elim ?_⟩
      all_goals
        have : e.1 ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.2
        rw [hempty] at this; exact Finset.notMem_empty _ this
    · have hne : G.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      by_cases hdeg1 : ∃ v : V, G.degree v = 1
      · obtain ⟨v, hv1⟩ := hdeg1
        have hpos : 0 < G.degree v := by omega
        obtain ⟨u, hadj⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
        let U : Finset V := {v}
        have hlt : (deleteVerts G U).edgeFinset.card < E := by
          rw [← hE]; exact deleteVerts_edgeFinset_card_lt G U (Finset.mem_singleton_self v) hadj
        obtain ⟨φ, hφ⟩ := ih _ hlt (deleteVerts G U) rfl ((deleteVerts_maxDegree_le G U).trans hΔ)
        have huniq : ∀ z, G.Adj v z → z = u := by
          intro z hz
          have hcard : (G.neighborFinset v).card ≤ 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
          exact Finset.card_le_one.mp hcard z ((SimpleGraph.mem_neighborFinset G _ _).mpr hz)
            u ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj)
        have hcov : ∀ e ∈ G.edgeSet, (∃ x ∈ U, x ∈ e) → ∃ _ : Fin 1, s(v, u) = e := by
          intro e he ⟨x, hxU, hxe⟩
          rw [Finset.mem_singleton.mp hxU] at hxe
          obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hxe
          have hadjz : G.Adj v z := by rwa [hz] at he
          exact ⟨0, by rw [hz, huniq z hadjz]⟩
        have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v, u) f)).card ≤ 2 := by
          have h1 := card_seeing_pendant G U v u (Finset.mem_singleton_self v)
            (by simp [U, (G.ne_of_adj hadj).symm])
            (fun z hz hne => absurd (huniq z hz) hne)
          have hdu : (deleteVerts G U).degree u ≤ 1 := by
            have := degree_deleteVerts_le_of_adj_U G U u (S := {v}) (by simp [U]) (by simp [hadj.symm])
            simp at this; omega
          have hsum : ∑ z ∈ (deleteVerts G U).neighborFinset u, ((deleteVerts G U).degree z - 1) ≤ 1 := by
            calc ∑ z ∈ (deleteVerts G U).neighborFinset u, ((deleteVerts G U).degree z - 1)
                ≤ ∑ _ ∈ (deleteVerts G U).neighborFinset u, 1 := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  have := (deleteVerts_degree_le G U z).trans ((G.degree_le_maxDegree z).trans hΔ)
                  omega
              _ = (deleteVerts G U).degree u := by simp [SimpleGraph.card_neighborFinset_eq_degree]
              _ ≤ 1 := hdu
          omega
        have hav : 0 < (avail G U φ s(v, u)).card := by
          have := card_avail_ge G U φ s(v, u) 2 hsee; omega
        obtain ⟨col, hcol⟩ := Finset.card_pos.mp hav
        exact extend_coloring_of_cover hφ (fun _ : Fin 1 => s(v, u)) hcov (fun _ => col)
          (fun _ => hcol) (fun _ _ hne => absurd rfl hne)
      · push Not at hdeg1
        have hdeg2 : ∀ v : V, 0 < G.degree v → G.degree v = 2 := by
          intro v hv
          have hle := (G.degree_le_maxDegree v).trans hΔ
          have hne1 := hdeg1 v
          omega
        obtain ⟨n, v, hn3, hinj, hadj⟩ := exists_cycle_of_minDegree_ge_two G hne
          (fun x hx => le_of_eq (hdeg2 x hx).symm)
        let U : Finset V := Finset.univ.image v
        have hlt : (deleteVerts G U).edgeFinset.card < E := by
          rw [← hE]
          have h0 : G.Adj (v ⟨0, by omega⟩) (v ⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩) := hadj ⟨0, by omega⟩
          exact deleteVerts_edgeFinset_card_lt G U (Finset.mem_image_of_mem v (Finset.mem_univ _)) h0
        obtain ⟨φ, hφ⟩ := ih _ hlt (deleteVerts G U) rfl ((deleteVerts_maxDegree_le G U).trans hΔ)
        let succF : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        let predF : Fin n → Fin n := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        have hsucc_pred : ∀ i : Fin n, succF (predF i) = i := by
          intro i; apply Fin.ext
          simp only [succF, predF]
          rcases Nat.eq_zero_or_pos i.val with h0 | hpos
          · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          · have h1 : (i.val + n - 1) % n = i.val - 1 := by
              have : i.val + n - 1 = (i.val - 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : i.val - 1 + 1 = i.val := by omega
            rw [this, Nat.mod_eq_of_lt i.isLt]
        have hpred_adj : ∀ i : Fin n, G.Adj (v i) (v (predF i)) := by
          intro i
          have h1 : G.Adj (v (predF i)) (v (succF (predF i))) := hadj (predF i)
          rw [hsucc_pred i] at h1
          exact h1.symm
        have hne_sp : ∀ i : Fin n, succF i ≠ predF i := by
          intro i h
          have hval : (i.val + 1) % n = (i.val + n - 1) % n := congrArg Fin.val h
          by_cases h1 : i.val = 0
          · rw [h1] at hval
            rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 0 + n - 1 < n)] at hval
            omega
          · by_cases h2 : i.val + 1 = n
            · rw [h2, Nat.mod_self] at hval
              have h3 : i.val + n - 1 = (i.val - 1) + n := by omega
              rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
              omega
            · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)] at hval
              have h3 : i.val + n - 1 = (i.val - 1) + n := by omega
              rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
              omega
        have hnbrs : ∀ i : Fin n, ∀ y : V, G.Adj (v i) y → y = v (succF i) ∨ y = v (predF i) := by
          intro i y hy
          have hdegv : (G.neighborFinset (v i)).card = 2 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact hdeg2 (v i) ((G.degree_pos_iff_exists_adj _).mpr ⟨_, hadj i⟩)
          have hsub : ({v (succF i), v (predF i)} : Finset V) ⊆ G.neighborFinset (v i) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact hadj i
            · exact hpred_adj i
          have hcard2 : ({v (succF i), v (predF i)} : Finset V).card = 2 :=
            Finset.card_pair (fun h => hne_sp i (hinj h))
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          have hymem : y ∈ ({v (succF i), v (predF i)} : Finset V) := by
            rw [heq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hy
          simpa using hymem
        let es : Fin n → Sym2 V := fun i => s(v i, v (succF i))
        have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
          intro e he ⟨u, huU, hue⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huU
          obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hue
          have hadjy : G.Adj (v i) y := by rwa [hy] at he
          rcases hnbrs i y hadjy with rfl | rfl
          · exact ⟨i, hy.symm⟩
          · refine ⟨predF i, ?_⟩
            rw [hy]
            simp only [es, hsucc_pred i]
            exact Sym2.eq_swap
        have hav_all : ∀ i : Fin n, ∀ col : Fin 5, col ∈ avail G U φ (es i) := by
          intro i col
          rw [mem_avail_iff]
          intro f hsee
          exfalso
          obtain ⟨x, hx, y, hy, hxy⟩ := hsee
          have hyU : y ∉ U := ((deleteVerts_mem_edgeSet_iff G U f.1).mp f.2).2 y hy
          have hxU : x ∈ U := by
            simp only [es, Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem v (Finset.mem_univ _)
          rcases hxy with rfl | hadjxy
          · exact hyU hxU
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxU
            rcases hnbrs j y hadjxy with rfl | rfl <;>
              exact hyU (Finset.mem_image_of_mem v (Finset.mem_univ _))
        let a : Fin n → Fin 5 := fun i =>
          if h5 : n ≤ 5 then ⟨i.val, by omega⟩
          else if hq : i.val < 3 * (n / 3) then ⟨i.val % 3, by omega⟩
          else ⟨3 + (i.val - 3 * (n / 3)), by omega⟩
        refine extend_coloring_of_cover hφ es hcov a (fun i => hav_all i (a i)) ?_
        intro i j hne_es hsee haeq
        have hij : i ≠ j := fun h => hne_es (congrArg es h)
        have hcyclic : (i.val + 3 ≤ j.val ∧ j.val + 3 ≤ i.val + n) ∨
            (j.val + 3 ≤ i.val ∧ i.val + 3 ≤ j.val + n) := by
          by_cases h5 : n ≤ 5
          · simp only [a, dif_pos h5] at haeq
            have hv : i.val = j.val := by simpa using congrArg Fin.val haeq
            exact absurd (Fin.ext hv) hij
          · simp only [a, dif_neg h5] at haeq
            by_cases hiq : i.val < 3 * (n / 3) <;> by_cases hjq : j.val < 3 * (n / 3)
            · simp only [dif_pos hiq, dif_pos hjq] at haeq
              have hmod : i.val % 3 = j.val % 3 := by simpa using congrArg Fin.val haeq
              have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
              omega
            · simp only [dif_pos hiq, dif_neg hjq] at haeq
              have hv : i.val % 3 = 3 + (j.val - 3 * (n / 3)) := by simpa using congrArg Fin.val haeq
              omega
            · simp only [dif_neg hiq, dif_pos hjq] at haeq
              have hv : 3 + (i.val - 3 * (n / 3)) = j.val % 3 := by simpa using congrArg Fin.val haeq
              omega
            · simp only [dif_neg hiq, dif_neg hjq] at haeq
              have hv : 3 + (i.val - 3 * (n / 3)) = 3 + (j.val - 3 * (n / 3)) := by simpa using congrArg Fin.val haeq
              exact absurd (Fin.ext (by omega)) hij
        obtain ⟨x, hx, y, hy, hxy⟩ := hsee
        simp only [es, Sym2.mem_iff] at hx hy
        have hkl : ∃ k l : Fin n, (k = i ∨ k = succF i) ∧ (l = j ∨ l = succF j) ∧
            (k = l ∨ l = succF k ∨ l = predF k) := by
          have hk : ∃ k : Fin n, (k = i ∨ k = succF i) ∧ x = v k := by
            rcases hx with rfl | rfl
            · exact ⟨i, Or.inl rfl, rfl⟩
            · exact ⟨succF i, Or.inr rfl, rfl⟩
          have hl : ∃ l : Fin n, (l = j ∨ l = succF j) ∧ y = v l := by
            rcases hy with rfl | rfl
            · exact ⟨j, Or.inl rfl, rfl⟩
            · exact ⟨succF j, Or.inr rfl, rfl⟩
          obtain ⟨k, hk1, rfl⟩ := hk
          obtain ⟨l, hl1, rfl⟩ := hl
          refine ⟨k, l, hk1, hl1, ?_⟩
          rcases hxy with h | hadjkl
          · exact Or.inl (hinj h)
          · rcases hnbrs k (v l) hadjkl with h | h
            · exact Or.inr (Or.inl (hinj h))
            · exact Or.inr (Or.inr (hinj h))
        obtain ⟨k, l, hk, hl, hrel⟩ := hkl
        have hkval : k.val = i.val ∨ k.val = (i.val + 1) % n := by
          rcases hk with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hlval : l.val = j.val ∨ l.val = (j.val + 1) % n := by
          rcases hl with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hrelval : k.val = l.val ∨ l.val = (k.val + 1) % n ∨ l.val = (k.val + n - 1) % n := by
          rcases hrel with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hmod1 : ∀ t < n, (t + 1) % n = if t + 1 < n then t + 1 else 0 := by
          intro t ht; split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have : t + 1 = n := by omega
            rw [this, Nat.mod_self]
        have hmodp : ∀ t < n, (t + n - 1) % n = if t = 0 then n - 1 else t - 1 := by
          intro t ht; split_ifs with h
          · subst h; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          · have : t + n - 1 = (t - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1 i.val i.isLt] at hkval
        rw [hmod1 j.val j.isLt] at hlval
        rw [hmod1 k.val k.isLt, hmodp k.val k.isLt] at hrelval
        split_ifs at hkval hlval hrelval <;> omega

lemma strong_five_coloring_of_maxDegree_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hΔ : G.maxDegree ≤ 2) :
    ∃ c : G.edgeSet → Fin 5, IsStrongEdgeColouring G c :=
  strong_five_coloring_aux G.edgeFinset.card G rfl hΔ

/-! ### Part 3A: Minimal Counterexample Setup for `Δ ≤ 3` (Steps 1 & 2) -/

structure MinCounterex (V : Type*) [Fintype V] (G : SimpleGraph V) : Prop where
  maxDeg_le : G.maxDegree ≤ 3
  no_col : ¬ ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c
  ih : ∀ H : SimpleGraph V, H.edgeFinset.card < G.edgeFinset.card → H.maxDegree ≤ 3 →
    ∃ c : H.edgeSet → Fin 10, IsStrongEdgeColouring H c

lemma MinCounterex.edgeFinset_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) : G.edgeFinset.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hG.no_col
  refine ⟨fun e => False.elim ?_, fun e => False.elim ?_⟩
  all_goals
    have : e.1 ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.2
    rw [h] at this; exact Finset.notMem_empty _ this

lemma MinCounterex.color_deleteVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (U : Finset V) {u v : V} (hu : u ∈ U) (hadj : G.Adj u v) :
    ∃ φ : (deleteVerts G U).edgeSet → Fin 10, IsStrongEdgeColouring (deleteVerts G U) φ :=
  hG.ih (deleteVerts G U) (deleteVerts_edgeFinset_card_lt G U hu hadj)
    ((deleteVerts_maxDegree_le G U).trans hG.maxDeg_le)

lemma MinCounterex.degree_eq_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {v : V} (hpos : 0 < G.degree v) : G.degree v = 3 := by
  have hle : G.degree v ≤ 3 := (G.degree_le_maxDegree v).trans hG.maxDeg_le
  by_contra hne3
  rcases (by omega : G.degree v = 1 ∨ G.degree v = 2) with h1 | h2
  · obtain ⟨u, hadj⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
    let U : Finset V := {v}
    obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (Finset.mem_singleton_self v) hadj
    have huniq : ∀ z, G.Adj v z → z = u := fun z hz =>
      Finset.card_le_one.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
        z ((SimpleGraph.mem_neighborFinset G _ _).mpr hz) u ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj)
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v, u) f)).card ≤ 6 := by
      have h1' := card_seeing_pendant G U v u (Finset.mem_singleton_self v)
        (by simp [U, (G.ne_of_adj hadj).symm]) (fun z hz hne => absurd (huniq z hz) hne)
      have hdu : (deleteVerts G U).degree u ≤ 2 := by
        have := degree_deleteVerts_le_of_adj_U G U u (S := {v}) (by simp [U]) (by simp [hadj.symm])
        simp at this; have := hG.maxDeg_le; omega
      have hsum : ∑ z ∈ (deleteVerts G U).neighborFinset u, ((deleteVerts G U).degree z - 1) ≤ 4 := by
        calc ∑ z ∈ (deleteVerts G U).neighborFinset u, ((deleteVerts G U).degree z - 1)
            ≤ ∑ _ ∈ (deleteVerts G U).neighborFinset u, 2 := by
              refine Finset.sum_le_sum fun z _ => ?_
              have := (deleteVerts_degree_le G U z).trans ((G.degree_le_maxDegree z).trans hG.maxDeg_le)
              omega
          _ = 2 * (deleteVerts G U).degree u := by
              simp [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
          _ ≤ 4 := by omega
      omega
    have hav : 0 < (avail G U φ s(v, u)).card := by
      have := card_avail_ge G U φ s(v, u) 6 hsee; omega
    obtain ⟨col, hcol⟩ := Finset.card_pos.mp hav
    exact hG.no_col (extend_coloring_of_cover hφ (fun _ : Fin 1 => s(v, u))
      (fun e he ⟨x, hxU, hxe⟩ => by
        rw [Finset.mem_singleton.mp hxU] at hxe
        obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hxe
        have hadjz : G.Adj v z := by rwa [hz] at he
        exact ⟨0, by rw [hz, huniq z hadjz]⟩)
      (fun _ => col) (fun _ => hcol) (fun _ _ hne => absurd rfl hne))
  · have hcard2 : (G.neighborFinset v).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h2
    obtain ⟨u₁, u₂, hu12, hnbr⟩ := Finset.card_eq_two.mp hcard2
    have hadj1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hnbr]; simp)
    have hadj2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hnbr]; simp)
    let U : Finset V := {v}
    obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (Finset.mem_singleton_self v) hadj1
    have hboth : ∀ z, G.Adj v z → z = u₁ ∨ z = u₂ := by
      intro z hz
      have : z ∈ ({u₁, u₂} : Finset V) := by rw [← hnbr]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hz
      simpa using this
    have hbound : ∀ (a b : V), G.Adj v a → G.Adj v b → a ≠ b →
        (∀ z, G.Adj v z → z = a ∨ z = b) →
        2 ≤ (avail G U φ s(v, a)).card := by
      intro a b ha hb hab hall
      have haU : a ∉ U := by simp [U, (G.ne_of_adj ha).symm]
      have hbU : b ∉ U := by simp [U, (G.ne_of_adj hb).symm]
      have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v, a) f)).card ≤ 8 := by
        let A := incFinset (deleteVerts G U) a
        let B := incFinset (deleteVerts G U) b
        let C := ((deleteVerts G U).neighborFinset a).biUnion
          (fun z => (incFinset (deleteVerts G U) z).erase s(a, z))
        have hsub : (deleteVerts G U).edgeFinset.filter (fun f => sees G s(v, a) f) ⊆ A ∪ (B ∪ C) := by
          intro f hf
          rw [Finset.mem_filter] at hf
          by_cases haf : a ∈ f
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, haf⟩)
          · apply Finset.mem_union_right
            by_cases hbf : b ∈ f
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, hbf⟩)
            · apply Finset.mem_union_right
              obtain ⟨x, hx, y, hy, hxy⟩ := hf.2
              have hyU : y ∉ U := ((deleteVerts_mem_edgeSet_iff G U f).mp (SimpleGraph.mem_edgeFinset.mp hf.1)).2 y hy
              rw [Sym2.mem_iff] at hx
              have hya : (deleteVerts G U).Adj a y := by
                rcases hx with hx1 | hx1
                · rw [hx1] at hxy
                  rcases hxy with rfl | hadjy
                  · exact absurd (Finset.mem_singleton_self v) hyU
                  · rcases hall y hadjy with rfl | rfl
                    · exact absurd hy haf
                    · exact absurd hy hbf
                · rw [hx1] at hxy
                  rcases hxy with rfl | hadjy
                  · exact absurd hy haf
                  · exact ⟨hadjy, haU, hyU⟩
              rw [Finset.mem_biUnion]
              refine ⟨y, (SimpleGraph.mem_neighborFinset (deleteVerts G U) _ _).mpr hya,
                Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hf.1, hy⟩⟩⟩
              intro heq; rw [heq] at haf; exact haf (Sym2.mem_mk_left a y)
        have hda : (deleteVerts G U).degree a ≤ 2 := by
          have := degree_deleteVerts_le_of_adj_U G U a (S := {v}) (by simp [U]) (by simp [ha.symm])
          simp at this; have := hG.maxDeg_le; omega
        have hdb : (deleteVerts G U).degree b ≤ 2 := by
          have := degree_deleteVerts_le_of_adj_U G U b (S := {v}) (by simp [U]) (by simp [hb.symm])
          simp at this; have := hG.maxDeg_le; omega
        have hC : C.card ≤ 4 := by
          calc C.card ≤ ∑ z ∈ (deleteVerts G U).neighborFinset a,
                ((incFinset (deleteVerts G U) z).erase s(a, z)).card :=
                Finset.card_biUnion_le
            _ = ∑ z ∈ (deleteVerts G U).neighborFinset a, ((deleteVerts G U).degree z - 1) := by
                refine Finset.sum_congr rfl fun z hz => ?_
                have hmem : s(a, z) ∈ incFinset (deleteVerts G U) z := Finset.mem_filter.mpr
                  ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset (deleteVerts G U) _ _).mp hz),
                    Sym2.mem_mk_right a z⟩
                rw [Finset.card_erase_of_mem hmem, card_incFinset]
            _ ≤ ∑ _ ∈ (deleteVerts G U).neighborFinset a, 2 := by
                refine Finset.sum_le_sum fun z _ => ?_
                have := (deleteVerts_degree_le G U z).trans ((G.degree_le_maxDegree z).trans hG.maxDeg_le)
                omega
            _ = 2 * (deleteVerts G U).degree a := by simp [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
            _ ≤ 4 := by omega
        calc ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v, a) f)).card
            ≤ (A ∪ (B ∪ C)).card := Finset.card_le_card hsub
          _ ≤ A.card + (B ∪ C).card := Finset.card_union_le _ _
          _ ≤ A.card + (B.card + C.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ 2 + (2 + 4) := by rw [card_incFinset, card_incFinset]; omega
          _ = 8 := rfl
      have := card_avail_ge G U φ s(v, a) 8 hsee
      omega
    let es : Fin 2 → Sym2 V := ![s(v, u₁), s(v, u₂)]
    have hS : ∀ i : Fin 2, i.val < (avail G U φ (es i)).card := by
      intro i; fin_cases i
      · have := hbound u₁ u₂ hadj1 hadj2 hu12 hboth; simpa [es] using (by omega : 0 < (avail G U φ s(v, u₁)).card)
      · have := hbound u₂ u₁ hadj2 hadj1 hu12.symm (fun z hz => (hboth z hz).symm)
        simpa [es] using (by omega : 1 < (avail G U φ s(v, u₂)).card)
    obtain ⟨col, hinj, hmem⟩ := greedy_distinct_color (fun i => avail G U φ (es i)) hS
    exact hG.no_col (extend_coloring_of_cover hφ es
      (fun e he ⟨x, hxU, hxe⟩ => by
        rw [Finset.mem_singleton.mp hxU] at hxe
        obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hxe
        have hadjz : G.Adj v z := by rwa [hz] at he
        rcases hboth z hadjz with rfl | rfl
        · exact ⟨0, by simpa [es] using hz.symm⟩
        · exact ⟨1, by simpa [es] using hz.symm⟩)
      col hmem (fun i j hne _ hce => hne (congrArg es (hinj hce))))

lemma MinCounterex.exists_third_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b ∧ ∀ z, G.Adj v z → z = a ∨ z = b ∨ z = c := by
  have hdeg3 : (G.neighborFinset v).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hG.degree_eq_three ((G.degree_pos_iff_exists_adj v).mpr ⟨a, ha⟩)
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]; rcases hx with rfl | rfl <;> assumption
  have hsdiff : (G.neighborFinset v \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hdeg3, Finset.card_pair hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsdiff
  have hcmem : c ∈ G.neighborFinset v \ {a, b} := by rw [hc]; simp
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hcmem
  push Not at hcmem
  refine ⟨c, hcmem.1, hcmem.2.1, hcmem.2.2, fun z hz => ?_⟩
  by_cases hza : z = a
  · exact Or.inl hza
  · by_cases hzb : z = b
    · exact Or.inr (Or.inl hzb)
    · right; right
      have : z ∈ G.neighborFinset v \ {a, b} := by
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]; exact ⟨hz, by simp [hza, hzb]⟩
      rw [hc, Finset.mem_singleton] at this
      exact this

lemma MinCounterex.no_triangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {v₁ v₂ v₃ : V}
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h31 : G.Adj v₃ v₁) : False := by
  have hv12 : v₁ ≠ v₂ := G.ne_of_adj h12
  have hv23 : v₂ ≠ v₃ := G.ne_of_adj h23
  have hv31 : v₃ ≠ v₁ := G.ne_of_adj h31
  obtain ⟨w₁, hw1, hw1_2, hw1_3, hall1⟩ := hG.exists_third_neighbor h12 h31.symm hv23
  obtain ⟨w₂, hw2, hw2_1, hw2_3, hall2⟩ := hG.exists_third_neighbor h12.symm h23 hv31.symm
  obtain ⟨w₃, hw3, hw3_1, hw3_2, hall3⟩ := hG.exists_third_neighbor h31 h23.symm hv12
  let U : Finset V := {v₁}
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (Finset.mem_singleton_self v₁) h12
  have hv2U : v₂ ∉ U := by simp [U, hv12.symm]
  have hv3U : v₃ ∉ U := by simp [U, hv31]
  have hw1U : w₁ ∉ U := by simp [U, (G.ne_of_adj hw1).symm]
  have hdv2 : (deleteVerts G U).degree v₂ ≤ 2 := by
    have := degree_deleteVerts_le_of_adj_U G U v₂ (S := {v₁}) (by simp [U]) (by simp [h12.symm])
    simp at this; have := hG.maxDeg_le; omega
  have hdv3 : (deleteVerts G U).degree v₃ ≤ 2 := by
    have := degree_deleteVerts_le_of_adj_U G U v₃ (S := {v₁}) (by simp [U]) (by simp [h31])
    simp at this; have := hG.maxDeg_le; omega
  have hdw1 : (deleteVerts G U).degree w₁ ≤ 2 := by
    have := degree_deleteVerts_le_of_adj_U G U w₁ (S := {v₁}) (by simp [U]) (by simp [hw1.symm])
    simp at this; have := hG.maxDeg_le; omega
  have h23' : s(v₂, v₃) ∈ (deleteVerts G U).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ⟨h23, hv2U, hv3U⟩
  have hsee_f1 : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v₁, w₁) f)).card ≤ 9 := by
    let A := incFinset (deleteVerts G U) v₂
    let B := (incFinset (deleteVerts G U) v₃).erase s(v₂, v₃)
    let C := incFinset (deleteVerts G U) w₁
    let D := ((deleteVerts G U).neighborFinset w₁).biUnion
      (fun z => (incFinset (deleteVerts G U) z).erase s(w₁, z))
    have hsub : (deleteVerts G U).edgeFinset.filter (fun f => sees G s(v₁, w₁) f) ⊆ A ∪ (B ∪ (C ∪ D)) := by
      intro f hf
      rw [Finset.mem_filter] at hf
      by_cases h2f : v₂ ∈ f
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, h2f⟩)
      · apply Finset.mem_union_right
        by_cases h3f : v₃ ∈ f
        · apply Finset.mem_union_left
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hf.1, h3f⟩⟩
          intro heq; rw [heq] at h2f; exact h2f (Sym2.mem_mk_left v₂ v₃)
        · apply Finset.mem_union_right
          by_cases hwf : w₁ ∈ f
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, hwf⟩)
          · apply Finset.mem_union_right
            obtain ⟨x, hx, y, hy, hxy⟩ := hf.2
            have hyU : y ∉ U := ((deleteVerts_mem_edgeSet_iff G U f).mp (SimpleGraph.mem_edgeFinset.mp hf.1)).2 y hy
            rw [Sym2.mem_iff] at hx
            have hyw : (deleteVerts G U).Adj w₁ y := by
              rcases hx with hx1 | hx1
              · rw [hx1] at hxy
                rcases hxy with rfl | hadjy
                · exact absurd (Finset.mem_singleton_self v₁) hyU
                · rcases hall1 y hadjy with rfl | rfl | rfl
                  · exact absurd hy h2f
                  · exact absurd hy h3f
                  · exact absurd hy hwf
              · rw [hx1] at hxy
                rcases hxy with rfl | hadjy
                · exact absurd hy hwf
                · exact ⟨hadjy, hw1U, hyU⟩
            rw [Finset.mem_biUnion]
            refine ⟨y, (SimpleGraph.mem_neighborFinset (deleteVerts G U) _ _).mpr hyw,
              Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hf.1, hy⟩⟩⟩
            intro heq; rw [heq] at hwf; exact hwf (Sym2.mem_mk_left w₁ y)
    have hB : B.card ≤ 1 := by
      have hmem : s(v₂, v₃) ∈ incFinset (deleteVerts G U) v₃ := Finset.mem_filter.mpr ⟨h23', Sym2.mem_mk_right v₂ v₃⟩
      rw [Finset.card_erase_of_mem hmem, card_incFinset]; omega
    have hD : D.card ≤ 4 := by
      calc D.card ≤ ∑ z ∈ (deleteVerts G U).neighborFinset w₁,
            ((incFinset (deleteVerts G U) z).erase s(w₁, z)).card :=
            Finset.card_biUnion_le
        _ = ∑ z ∈ (deleteVerts G U).neighborFinset w₁, ((deleteVerts G U).degree z - 1) := by
            refine Finset.sum_congr rfl fun z hz => ?_
            have hmem : s(w₁, z) ∈ incFinset (deleteVerts G U) z := Finset.mem_filter.mpr
              ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset (deleteVerts G U) _ _).mp hz),
                Sym2.mem_mk_right w₁ z⟩
            rw [Finset.card_erase_of_mem hmem, card_incFinset]
        _ ≤ ∑ _ ∈ (deleteVerts G U).neighborFinset w₁, 2 := by
            refine Finset.sum_le_sum fun z _ => ?_
            have := (deleteVerts_degree_le G U z).trans ((G.degree_le_maxDegree z).trans hG.maxDeg_le)
            omega
        _ = 2 * (deleteVerts G U).degree w₁ := by simp [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
        _ ≤ 4 := by omega
    calc ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v₁, w₁) f)).card
        ≤ (A ∪ (B ∪ (C ∪ D))).card := Finset.card_le_card hsub
      _ ≤ A.card + (B.card + (C.card + D.card)) := by
          have := Finset.card_union_le A (B ∪ (C ∪ D))
          have := Finset.card_union_le B (C ∪ D)
          have := Finset.card_union_le C D
          omega
      _ ≤ 2 + (1 + (2 + 4)) := by rw [card_incFinset, card_incFinset]; omega
      _ = 9 := rfl
  have hsee_tri_edge : ∀ (a b wa : V), G.Adj v₁ a → G.Adj v₁ b → G.Adj a b → G.Adj a wa →
      a ≠ b → wa ≠ v₁ → wa ≠ b →
      (∀ z, G.Adj v₁ z → z = a ∨ z = b ∨ z = w₁) →
      (∀ z, G.Adj a z → z = v₁ ∨ z = b ∨ z = wa) →
      ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v₁, a) f)).card ≤ 7 := by
    intro a b wa ha hb hab hawa hneab hwav1 hwab hallv1 halla
    have haU : a ∉ U := by simp [U, (G.ne_of_adj ha).symm]
    have hbU : b ∉ U := by simp [U, (G.ne_of_adj hb).symm]
    have hwaU : wa ∉ U := by simp [U, hwav1]
    let A := incFinset (deleteVerts G U) a
    let B := (incFinset (deleteVerts G U) b).erase s(a, b)
    let C := incFinset (deleteVerts G U) w₁
    let D := (incFinset (deleteVerts G U) wa).erase s(a, wa)
    have hsub : (deleteVerts G U).edgeFinset.filter (fun f => sees G s(v₁, a) f) ⊆ A ∪ (B ∪ (C ∪ D)) := by
      intro f hf
      rw [Finset.mem_filter] at hf
      by_cases haf : a ∈ f
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, haf⟩)
      · apply Finset.mem_union_right
        by_cases hbf : b ∈ f
        · apply Finset.mem_union_left
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hf.1, hbf⟩⟩
          intro heq; rw [heq] at haf; exact haf (Sym2.mem_mk_left a b)
        · apply Finset.mem_union_right
          by_cases hwf : w₁ ∈ f
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, hwf⟩)
          · apply Finset.mem_union_right
            obtain ⟨x, hx, y, hy, hxy⟩ := hf.2
            have hyU : y ∉ U := ((deleteVerts_mem_edgeSet_iff G U f).mp (SimpleGraph.mem_edgeFinset.mp hf.1)).2 y hy
            rw [Sym2.mem_iff] at hx
            have hywa : y = wa := by
              rcases hx with hx1 | hx1
              · rw [hx1] at hxy
                rcases hxy with rfl | hadjy
                · exact absurd (Finset.mem_singleton_self v₁) hyU
                · rcases hallv1 y hadjy with rfl | rfl | rfl
                  · exact absurd hy haf
                  · exact absurd hy hbf
                  · exact absurd hy hwf
              · rw [hx1] at hxy
                rcases hxy with rfl | hadjy
                · exact absurd hy haf
                · rcases halla y hadjy with hy1 | rfl | rfl
                  · exact absurd (hy1 ▸ Finset.mem_singleton_self v₁) hyU
                  · exact absurd hy hbf
                  · rfl
            rw [hywa] at hy
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hf.1, hy⟩⟩
            intro heq; rw [heq] at haf; exact haf (Sym2.mem_mk_left a wa)
    have hda : (deleteVerts G U).degree a ≤ 2 := by
      have := degree_deleteVerts_le_of_adj_U G U a (S := {v₁}) (by simp [U]) (by simp [ha.symm])
      simp at this; have := hG.maxDeg_le; omega
    have hdb : (deleteVerts G U).degree b ≤ 2 := by
      have := degree_deleteVerts_le_of_adj_U G U b (S := {v₁}) (by simp [U]) (by simp [hb.symm])
      simp at this; have := hG.maxDeg_le; omega
    have hB : B.card ≤ 1 := by
      have hmem : s(a, b) ∈ incFinset (deleteVerts G U) b :=
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ⟨hab, haU, hbU⟩, Sym2.mem_mk_right a b⟩
      rw [Finset.card_erase_of_mem hmem, card_incFinset]; omega
    have hD : D.card ≤ 2 := by
      have hmem : s(a, wa) ∈ incFinset (deleteVerts G U) wa :=
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ⟨hawa, haU, hwaU⟩, Sym2.mem_mk_right a wa⟩
      rw [Finset.card_erase_of_mem hmem, card_incFinset]
      have := (deleteVerts_degree_le G U wa).trans ((G.degree_le_maxDegree wa).trans hG.maxDeg_le)
      omega
    calc ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v₁, a) f)).card
        ≤ (A ∪ (B ∪ (C ∪ D))).card := Finset.card_le_card hsub
      _ ≤ A.card + (B.card + (C.card + D.card)) := by
          have := Finset.card_union_le A (B ∪ (C ∪ D))
          have := Finset.card_union_le B (C ∪ D)
          have := Finset.card_union_le C D
          omega
      _ ≤ 2 + (1 + (2 + 2)) := by rw [card_incFinset, card_incFinset]; omega
      _ = 7 := rfl
  have hsee_e1 := hsee_tri_edge v₂ v₃ w₂ h12 h31.symm h23 hw2 hv23 hw2_1 hw2_3 hall1 hall2
  have hsee_e2 := hsee_tri_edge v₃ v₂ w₃ h31.symm h12 h23.symm hw3 hv23.symm hw3_1 hw3_2
    (fun z hz => by rcases hall1 z hz with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
    hall3
  let es : Fin 3 → Sym2 V := ![s(v₁, w₁), s(v₁, v₂), s(v₁, v₃)]
  have hS : ∀ i : Fin 3, i.val < (avail G U φ (es i)).card := by
    intro i; fin_cases i
    · have := card_avail_ge G U φ s(v₁, w₁) 9 hsee_f1; simpa [es] using (by omega : 0 < (avail G U φ s(v₁, w₁)).card)
    · have := card_avail_ge G U φ s(v₁, v₂) 7 hsee_e1; simpa [es] using (by omega : 1 < (avail G U φ s(v₁, v₂)).card)
    · have := card_avail_ge G U φ s(v₁, v₃) 7 hsee_e2; simpa [es] using (by omega : 2 < (avail G U φ s(v₁, v₃)).card)
  obtain ⟨col, hinj, hmem⟩ := greedy_distinct_color (fun i => avail G U φ (es i)) hS
  exact hG.no_col (extend_coloring_of_cover hφ es
    (fun e he ⟨x, hxU, hxe⟩ => by
      rw [Finset.mem_singleton.mp hxU] at hxe
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hxe
      have hadjz : G.Adj v₁ z := by rwa [hz] at he
      rcases hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨1, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨0, by simpa [es] using hz.symm⟩)
    col hmem (fun i j hne _ hce => hne (congrArg es (hinj hce))))

end GraphCore

section ShortestCycleAndSteps45

private lemma pairsInit_ne : ∀ p ∈ pairsInit, p.1 ≠ p.2 := fun p hp =>
  bne_iff_ne.mp (List.all_eq_true.mp (rfl : pairsInit.all (fun q => q.1 != q.2) = true) p hp)
private lemma hiInit_le : ∀ i : Fin 15, hiInit i ≤ 7 := by decide

open Classical

/-! ### Part 3B: Shortest-Cycle Structure (`n ≥ 4`) -/

private def succFin {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private def predFin {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

private def cdist (n i j : ℕ) : ℕ :=
  let d := (j + n - i) % n
  min d (n - d)

private lemma succFin_predFin {n : ℕ} (hn : 0 < n) (i : Fin n) :
    succFin hn (predFin hn i) = i := by
  apply Fin.ext; simp only [succFin, predFin]
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  · have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : i.val - 1 + 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt i.isLt]

private lemma predFin_succFin {n : ℕ} (hn : 0 < n) (i : Fin n) :
    predFin hn (succFin hn i) = i := by
  apply Fin.ext; simp only [succFin, predFin]
  by_cases hlast : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlast]
    have : i.val + 1 + n - 1 = i.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma succFin_ne_predFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    succFin (by omega) i ≠ predFin (by omega) i := by
  intro h
  have hv : (i.val + 1) % n = (i.val + n - 1) % n := congrArg Fin.val h
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 0 + n - 1 < n)] at hv
    omega
  · by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self] at hv
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)] at hv
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma shortest_cycle_arc {V : Type*} {G : SimpleGraph V} {n : ℕ} {v : Fin n → V}
    (hcyc : IsCycle G v) (i j : Fin n) (hij : i ≠ j) :
    ∃ p : Fin (cdist n i.val j.val + 1) → Fin n,
      1 ≤ cdist n i.val j.val ∧ 2 * cdist n i.val j.val ≤ n ∧ Function.Injective p ∧
      p ⟨0, by omega⟩ = i ∧ p ⟨cdist n i.val j.val, by omega⟩ = j ∧
      ∀ k : Fin (cdist n i.val j.val),
        G.Adj (v (p ⟨k.val, by omega⟩)) (v (p ⟨k.val + 1, by omega⟩)) := by
  rcases hcyc with ⟨hn3, hinj, hadj⟩
  let df := (j.val + n - i.val) % n
  have hdf_pos : 0 < df := by
    by_contra h0; push Not at h0
    have hmod : (j.val + n - i.val) % n = 0 := Nat.le_zero.mp h0
    by_cases hle : i.val ≤ j.val
    · have : j.val + n - i.val = (j.val - i.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
      exact hij (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hdf_lt : df < n := Nat.mod_lt _ (by omega)
  suffices hgen : ∀ d : ℕ, d = cdist n i.val j.val →
      ∃ p : Fin (d + 1) → Fin n,
        1 ≤ d ∧ 2 * d ≤ n ∧ Function.Injective p ∧
        p ⟨0, by omega⟩ = i ∧ p ⟨d, by omega⟩ = j ∧
        ∀ k : Fin d, G.Adj (v (p ⟨k.val, by omega⟩)) (v (p ⟨k.val + 1, by omega⟩)) from
    hgen (cdist n i.val j.val) rfl
  intro d hd
  by_cases hhalf : 2 * df ≤ n
  · have hcd : d = df := hd.trans (Nat.min_eq_left (by omega))
    subst hcd
    refine ⟨fun k => ⟨(i.val + k.val) % n, Nat.mod_lt _ (by omega)⟩, by omega, hhalf, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have hv : (i.val + a.val) % n = (i.val + b.val) % n := congrArg Fin.val hab
      have hsub : ∀ x < n, (i.val + x) % n = if i.val + x < n then i.val + x else i.val + x - n := by
        intro x hx; split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · calc (i.val + x) % n = ((i.val + x - n) + n) % n := by congr 1; omega
            _ = (i.val + x - n) % n := Nat.add_mod_right _ _
            _ = i.val + x - n := Nat.mod_eq_of_lt (by omega)
      rw [hsub a.val (by omega), hsub b.val (by omega)] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    · apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
    · apply Fin.ext
      have : (i.val + df) % n = j.val := by
        dsimp only [df]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i.val + (j.val + n - i.val) = j.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact this
    · intro k
      have hstep := hadj ⟨(i.val + k.val) % n, Nat.mod_lt _ (by omega)⟩
      have heq : ((i.val + k.val) % n + 1) % n = (i.val + (k.val + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      simpa [heq] using hstep
  · have hcd : d = n - df := hd.trans (Nat.min_eq_right (by omega))
    subst hcd
    refine ⟨fun k => ⟨(i.val + n - k.val) % n, Nat.mod_lt _ (by omega)⟩, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have hv : (i.val + n - a.val) % n = (i.val + n - b.val) % n := congrArg Fin.val hab
      have hsub : ∀ x ≤ n, (i.val + n - x) % n = if x ≤ i.val then i.val - x else i.val + n - x := by
        intro x hx; split_ifs with h
        · have : i.val + n - x = (i.val - x) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hsub a.val (by omega), hsub b.val (by omega)] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    · apply Fin.ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · apply Fin.ext
      have h1 : (i.val + n - (n - df)) % n = (i.val + df) % n := by
        have : i.val + n - (n - df) = i.val + df := by omega
        rw [this]
      dsimp only
      rw [h1]
      dsimp only [df]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : i.val + (j.val + n - i.val) = j.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · intro k
      have hstep := hadj ⟨(i.val + n - (k.val + 1)) % n, Nat.mod_lt _ (by omega)⟩
      have heq : ((i.val + n - (k.val + 1)) % n + 1) % n = (i.val + n - k.val) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i.val + n - (k.val + 1) + 1 = i.val + n - k.val := by omega
        rw [this]
      exact (by simpa [heq] using hstep : G.Adj _ _).symm

private lemma cdist_eq_one_iff {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    cdist n i.val j.val = 1 ↔ j = succFin (by omega) i ∨ j = predFin (by omega) i := by
  unfold cdist succFin predFin
  have hmod_df : (j.val + n - i.val) % n < n := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    dsimp only at h
    have hor : (j.val + n - i.val) % n = 1 ∨ (j.val + n - i.val) % n = n - 1 := by omega
    rcases hor with h1 | h2
    · left; apply Fin.ext
      have : (i.val + 1) % n = j.val := by
        rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i.val + (j.val + n - i.val) = j.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact this.symm
    · right; apply Fin.ext
      have : (i.val + n - 1) % n = j.val := by
        have hadd : i.val + (n - 1) = i.val + n - 1 := by omega
        rw [← hadd, ← h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i.val + (j.val + n - i.val) = j.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact this.symm
  · rintro (rfl | rfl)
    · have h1 : ((i.val + 1) % n + n - i.val) % n = 1 := by
        by_cases hlt : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt]
          have : i.val + 1 + n - i.val = 1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have : i.val + 1 = n := by omega
          rw [this, Nat.mod_self, zero_add]
          have : n - i.val = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      dsimp only; rw [h1]; omega
    · have h1 : ((i.val + n - 1) % n + n - i.val) % n = n - 1 := by
        by_cases h0 : i.val = 0
        · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        · have hsub : (i.val + n - 1) % n = i.val - 1 := by
            have : i.val + n - 1 = (i.val - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have : i.val - 1 + n - i.val = n - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      dsimp only; rw [h1]; omega

lemma shortest_cycle_induced {V : Type*} {G : SimpleGraph V} {n : ℕ} {v : Fin n → V}
    (hcyc : IsCycle G v) (hmin : ∀ m (w : Fin m → V), IsCycle G w → n ≤ m)
    {i j : Fin n} (hadj : G.Adj (v i) (v j)) :
    j = succFin (by have := hcyc.1; omega) i ∨ j = predFin (by have := hcyc.1; omega) i := by
  have hn3 := hcyc.1
  have hij : i ≠ j := fun h => G.loopless.irrefl _ (h ▸ hadj)
  by_contra hno
  have hdne1 : cdist n i.val j.val ≠ 1 := fun h => hno ((cdist_eq_one_iff hn3 i j).mp h)
  obtain ⟨p, hd1, hdhalf, hpinj, hp0, hpd, hpadj⟩ := shortest_cycle_arc hcyc i j hij
  let d := cdist n i.val j.val
  have hd2 : 2 ≤ d := by omega
  have hcyc' : IsCycle G (fun k : Fin (d + 1) => v (p k)) := by
    refine ⟨by omega, hcyc.2.1.comp hpinj, fun k => ?_⟩
    by_cases hk : k.val + 1 < d + 1
    · have hmod : (k.val + 1) % (d + 1) = k.val + 1 := Nat.mod_eq_of_lt hk
      simpa [hmod] using hpadj ⟨k.val, by omega⟩
    · have hk_eq : k.val = d := by omega
      have hmod : (k.val + 1) % (d + 1) = 0 := by
        have : k.val + 1 = d + 1 := by omega
        rw [this, Nat.mod_self]
      have h1 : p k = j := by convert hpd using 2; exact Fin.ext hk_eq
      have h2 : p ⟨(k.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩ = i := by
        convert hp0 using 2; exact Fin.ext hmod
      dsimp only
      rw [h1, h2]
      exact hadj.symm
  have hle := hmin (d + 1) _ hcyc'
  omega

/-- Shortest cycle (`n ≥ 5`): pendants `w i` are off the cycle, pairwise distinct, and `w i ~ w j` implies `n ≤ cdist n i j + 3`. -/
lemma shortest_cycle_w_props {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : MinCounterex V G)
    {n : ℕ} (hn5 : 5 ≤ n) {v : Fin n → V} (hcyc : IsCycle G v)
    (hmin : ∀ m (u : Fin m → V), IsCycle G u → n ≤ m) :
    ∃ w : Fin n → V,
      (∀ i, G.Adj (v i) (w i)) ∧
      (∀ i z, G.Adj (v i) z → z = v (succFin (by omega) i) ∨ z = v (predFin (by omega) i) ∨ z = w i) ∧
      (∀ i j, w i ≠ v j) ∧
      Function.Injective w ∧
      (∀ i j, G.Adj (w i) (w j) → n ≤ cdist n i.val j.val + 3) := by
  have hn3 : 3 ≤ n := by omega
  have hpred_adj : ∀ i : Fin n, G.Adj (v i) (v (predFin (by omega) i)) := by
    intro i
    have h1 : G.Adj (v (predFin (by omega) i)) (v (succFin (by omega) (predFin (by omega) i))) :=
      hcyc.2.2 (predFin (by omega) i)
    rw [succFin_predFin] at h1
    exact h1.symm
  have hexw : ∀ i : Fin n, ∃ x : V, G.Adj (v i) x ∧ x ≠ v (succFin (by omega) i) ∧
      x ≠ v (predFin (by omega) i) ∧
      ∀ z, G.Adj (v i) z → z = v (succFin (by omega) i) ∨ z = v (predFin (by omega) i) ∨ z = x := by
    intro i
    exact hG.exists_third_neighbor (hcyc.2.2 i) (hpred_adj i)
      (fun h => succFin_ne_predFin hn3 i (hcyc.2.1 h))
  choose w hw_adj hw_ns hw_np hw_all using hexw
  have hw_off : ∀ i j, w i ≠ v j := by
    intro i j heq
    have hadj : G.Adj (v i) (v j) := heq ▸ hw_adj i
    rcases shortest_cycle_induced hcyc hmin hadj with rfl | rfl
    · exact hw_ns i heq
    · exact hw_np i heq
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    obtain ⟨p, hd1, hdhalf, hpinj, hp0, hpd, hpadj⟩ := shortest_cycle_arc hcyc i j hne
    let d := cdist n i.val j.val
    let c : Fin (d + 2) → V := fun k =>
      if hk : k.val < d + 1 then v (p ⟨k.val, hk⟩) else w i
    have hc_cyc : IsCycle G c := by
      refine ⟨by omega, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a.val < d + 1 <;> by_cases hb : b.val < d + 1
        · simp only [c, dif_pos ha, dif_pos hb] at hab
          have := hpinj (hcyc.2.1 hab)
          exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) this)
        · simp only [c, dif_pos ha, dif_neg hb] at hab
          exact absurd hab.symm (hw_off i _)
        · simp only [c, dif_neg ha, dif_pos hb] at hab
          exact absurd hab (hw_off i _)
        · exact Fin.ext (by omega)
      · intro k
        by_cases hk1 : k.val < d
        · have hmod : (k.val + 1) % (d + 2) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [c, hmod, dif_pos (by omega : k.val < d + 1), dif_pos (by omega : k.val + 1 < d + 1)]
          exact hpadj ⟨k.val, hk1⟩
        · by_cases hk2 : k.val = d
          · have hmod : (k.val + 1) % (d + 2) = d + 1 := by
              rw [hk2]; exact Nat.mod_eq_of_lt (by omega)
            simp only [c, hmod, dif_pos (by omega : k.val < d + 1), dif_neg (by omega : ¬ d + 1 < d + 1)]
            have hp_eq : p ⟨k.val, by omega⟩ = j := by convert hpd using 2; exact Fin.ext hk2
            rw [hp_eq, hij]
            exact hw_adj j
          · have hk3 : k.val = d + 1 := by omega
            have hmod : (k.val + 1) % (d + 2) = 0 := by
              have : k.val + 1 = d + 2 := by omega
              rw [this, Nat.mod_self]
            simp only [c, hmod, dif_neg (by omega : ¬ k.val < d + 1), dif_pos (by omega : 0 < d + 1)]
            rw [hp0]
            exact (hw_adj i).symm
    have := hmin (d + 2) c hc_cyc
    omega
  have hw_nadj : ∀ i j, G.Adj (w i) (w j) → n ≤ cdist n i.val j.val + 3 := by
    intro i j hadjw
    have hne : i ≠ j := fun h => G.loopless.irrefl _ (h ▸ hadjw)
    obtain ⟨p, hd1, hdhalf, hpinj, hp0, hpd, hpadj⟩ := shortest_cycle_arc hcyc i j hne
    let d := cdist n i.val j.val
    let c : Fin (d + 3) → V := fun k =>
      if hk : k.val < d + 1 then v (p ⟨k.val, hk⟩)
      else if k.val = d + 1 then w j else w i
    have hc_cyc : IsCycle G c := by
      refine ⟨by omega, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a.val < d + 1 <;> by_cases hb : b.val < d + 1
        · simp only [c, dif_pos ha, dif_pos hb] at hab
          exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) (hpinj (hcyc.2.1 hab)))
        · simp only [c, dif_pos ha, dif_neg hb] at hab
          split_ifs at hab
          · exact absurd hab.symm (hw_off j _)
          · exact absurd hab.symm (hw_off i _)
        · simp only [c, dif_neg ha, dif_pos hb] at hab
          split_ifs at hab
          · exact absurd hab (hw_off j _)
          · exact absurd hab (hw_off i _)
        · simp only [c, dif_neg ha, dif_neg hb] at hab
          split_ifs at hab with ha1 hb1 hb1
          · exact Fin.ext (by omega)
          · exact absurd (hw_inj hab) hne.symm
          · exact absurd (hw_inj hab) hne
          · exact Fin.ext (by omega)
      · intro k
        by_cases hk1 : k.val < d
        · have hmod : (k.val + 1) % (d + 3) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [c, hmod, dif_pos (by omega : k.val < d + 1), dif_pos (by omega : k.val + 1 < d + 1)]
          exact hpadj ⟨k.val, hk1⟩
        · by_cases hk2 : k.val = d
          · have hmod : (k.val + 1) % (d + 3) = d + 1 := by rw [hk2]; exact Nat.mod_eq_of_lt (by omega)
            simp only [c, hmod, dif_pos (by omega : k.val < d + 1),
              dif_neg (by omega : ¬ d + 1 < d + 1), ↓reduceIte]
            have hp_eq : p ⟨k.val, by omega⟩ = j := by convert hpd using 2; exact Fin.ext hk2
            rw [hp_eq]
            exact hw_adj j
          · by_cases hk3 : k.val = d + 1
            · have hmod : (k.val + 1) % (d + 3) = d + 2 := by rw [hk3]; exact Nat.mod_eq_of_lt (by omega)
              simp only [c, hmod, dif_neg (by omega : ¬ k.val < d + 1),
                dif_neg (by omega : ¬ d + 2 < d + 1), if_pos hk3, if_neg (by omega : ¬ d + 2 = d + 1)]
              exact hadjw.symm
            · have hk4 : k.val = d + 2 := by omega
              have hmod : (k.val + 1) % (d + 3) = 0 := by
                have : k.val + 1 = d + 3 := by omega
                rw [this, Nat.mod_self]
              simp only [c, hmod, dif_neg (by omega : ¬ k.val < d + 1),
                (by omega : ¬ k.val = d + 1), ↓reduceIte, dif_pos (by omega : 0 < d + 1)]
              rw [hp0]
              exact (hw_adj i).symm
    exact hmin (d + 3) c hc_cyc
  exact ⟨w, hw_adj, hw_all, hw_off, hw_inj, hw_nadj⟩

/-- Universal CN helper for a minimal counterexample. -/
lemma MinCounterex.elim_by_cn {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (U : Finset V) {u0 v0 : V} (hu0 : u0 ∈ U) (hadj0 : G.Adj u0 v0)
    {m : ℕ} (es : Fin m → Sym2 V)
    (hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e)
    (pairs : List (Fin m × Fin m)) (k : Fin m → ℕ)
    (hlen : pairs.length = ∑ i, k i)
    (hcoeff : (pairPoly ℚ pairs).coeff (Finsupp.equivFunOnFinite.symm k) ≠ 0)
    (hcap : ∀ φ : (deleteVerts G U).edgeSet → Fin 10, ∀ i : Fin m, k i < (avail G U φ (es i)).card)
    (hpairs : ∀ i j : Fin m, es i ≠ es j → sees G (es i) (es j) → (i, j) ∈ pairs ∨ (j, i) ∈ pairs) :
    False := by
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U hu0 hadj0
  obtain ⟨a, haS, hap⟩ := cn_coloring_from_poly pairs k hlen hcoeff (fun i => avail G U φ (es i)) (hcap φ)
  exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee => by
    rcases hpairs i j hne hsee with h | h
    · exact hap (i, j) h
    · exact (hap (j, i) h).symm)

/-- Standard list sizes on `U = image v univ` for any shortest cycle `n ≥ 5`:
    `5 < |avail(e_i)|` and `3 + r < |avail(f_i)|` where `r` is the number of `j` with `w i ~ w j`. -/
private lemma shortest_cycle_avail_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {n : ℕ} (hn5 : 5 ≤ n) {v w : Fin n → V}
    (_hcyc : IsCycle G v)
    (hw_adj : ∀ i, G.Adj (v i) (w i))
    (hw_all : ∀ i z, G.Adj (v i) z → z = v (succFin (by omega) i) ∨ z = v (predFin (by omega) i) ∨ z = w i)
    (hw_off : ∀ i j, w i ≠ v j)
    (hw_inj : Function.Injective w)
    (φ : (deleteVerts G (Finset.univ.image v)).edgeSet → Fin 10) :
    let U := Finset.univ.image v
    (∀ i : Fin n, 5 < (avail G U φ s(v i, v (succFin (by omega) i))).card) ∧
    (∀ i : Fin n, 3 + (Finset.univ.filter (fun j : Fin n => G.Adj (w i) (w j))).card <
      (avail G U φ s(v i, w i)).card) := by
  intro U
  have hwU : ∀ j : Fin n, w j ∉ U := by
    intro j hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact hw_off j k hk.symm
  have hdeg_w : ∀ j : Fin n, (deleteVerts G U).degree (w j) ≤ 2 := by
    intro j
    have := degree_deleteVerts_le_of_adj_U G U (w j) (S := {v j})
      (by simp [U]) (by simp [(hw_adj j).symm])
    simp at this; have := hG.maxDeg_le; omega
  constructor
  · intro i
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v i, v (succFin (by omega) i)) f)).card ≤ 4 := by
      have h1 := card_seeing_le_sum G U (v i) (v (succFin (by omega) i))
        ({w i, w (succFin (by omega) i)} : Finset V) (fun y hyU hy => by
          rcases hy with rfl | rfl | hadj1 | hadj2
          · exact absurd (Finset.mem_image_of_mem v (Finset.mem_univ _)) hyU
          · exact absurd (Finset.mem_image_of_mem v (Finset.mem_univ _)) hyU
          · rcases hw_all i y hadj1 with rfl | rfl | rfl
            · exact absurd (Finset.mem_image_of_mem v (Finset.mem_univ _)) hyU
            · exact absurd (Finset.mem_image_of_mem v (Finset.mem_univ _)) hyU
            · simp
          · rcases hw_all (succFin (by omega) i) y hadj2 with rfl | rfl | rfl
            · exact absurd (Finset.mem_image_of_mem v (Finset.mem_univ _)) hyU
            · exact absurd (Finset.mem_image_of_mem v (Finset.mem_univ _)) hyU
            · simp)
      refine h1.trans ?_
      calc ∑ y ∈ ({w i, w (succFin (by omega) i)} : Finset V), (deleteVerts G U).degree y
          ≤ ∑ _ ∈ ({w i, w (succFin (by omega) i)} : Finset V), 2 := by
            refine Finset.sum_le_sum fun y hy => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> exact hdeg_w _
        _ ≤ 4 := by
            rw [Finset.sum_const, smul_eq_mul]
            have : ({w i, w (succFin (by omega) i)} : Finset V).card ≤ 2 := Finset.card_le_two
            omega
    have := card_avail_ge G U φ s(v i, v (succFin (by omega) i)) 4 hsee
    omega
  · intro i
    let D := Finset.univ.filter (fun j : Fin n => G.Adj (w i) (w j))
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(v i, w i) f)).card ≤ 6 - D.card := by
      have h1 := card_seeing_pendant G U (v i) (w i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
        (hwU i) (fun z hz hne => by
          rcases hw_all i z hz with rfl | rfl | rfl
          · exact Finset.mem_image_of_mem v (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem v (Finset.mem_univ _)
          · exact absurd rfl hne)
      let G' := deleteVerts G U
      let Wset : Finset V := D.image w
      have hWsub : Wset ⊆ G'.neighborFinset (w i) := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_filter] at hj
        exact (SimpleGraph.mem_neighborFinset G' _ _).mpr ⟨hj.2, hwU i, hwU j⟩
      have hWcard : Wset.card = D.card := Finset.card_image_of_injective D hw_inj
      have hDW : D.card ≤ G'.degree (w i) := by
        rw [← hWcard, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hWsub
      have hsum : ∑ z ∈ G'.neighborFinset (w i), (G'.degree z - 1) ≤ 2 * G'.degree (w i) - D.card := by
        have hsplit : ∑ z ∈ G'.neighborFinset (w i), (G'.degree z - 1) =
            (∑ z ∈ Wset, (G'.degree z - 1)) + ∑ z ∈ G'.neighborFinset (w i) \ Wset, (G'.degree z - 1) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hWsub]
        have hpart1 : ∑ z ∈ Wset, (G'.degree z - 1) ≤ Wset.card := by
          calc ∑ z ∈ Wset, (G'.degree z - 1)
              ≤ ∑ _ ∈ Wset, 1 := by
                refine Finset.sum_le_sum fun z hz => ?_
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
                have : G'.degree (w j) ≤ 2 := hdeg_w j
                omega
            _ = Wset.card := by simp
        have hpart2 : ∑ z ∈ G'.neighborFinset (w i) \ Wset, (G'.degree z - 1) ≤
            2 * (G'.neighborFinset (w i) \ Wset).card := by
          calc ∑ z ∈ G'.neighborFinset (w i) \ Wset, (G'.degree z - 1)
              ≤ ∑ _ ∈ G'.neighborFinset (w i) \ Wset, 2 := by
                refine Finset.sum_le_sum fun z _ => ?_
                have : G'.degree z ≤ 3 :=
                  (deleteVerts_degree_le G U z).trans ((G.degree_le_maxDegree z).trans hG.maxDeg_le)
                omega
            _ = 2 * (G'.neighborFinset (w i) \ Wset).card := by simp [mul_comm]
        have hsdiff : (G'.neighborFinset (w i) \ Wset).card = G'.degree (w i) - Wset.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWsub, SimpleGraph.card_neighborFinset_eq_degree]
        omega
      have hdi : G'.degree (w i) ≤ 2 := hdeg_w i
      change (G'.edgeFinset.filter (fun f => sees G s(v i, w i) f)).card ≤ 6 - D.card
      have h1' : (G'.edgeFinset.filter (fun f => sees G s(v i, w i) f)).card ≤
          G'.degree (w i) + ∑ z ∈ G'.neighborFinset (w i), (G'.degree z - 1) := h1
      omega
    have := card_avail_ge G U φ s(v i, w i) (6 - D.card) hsee
    have hDle : D.card ≤ 2 := by
      have hsub : D.image w ⊆ (deleteVerts G U).neighborFinset (w i) := by
        intro z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact (SimpleGraph.mem_neighborFinset (deleteVerts G U) _ _).mpr ⟨(Finset.mem_filter.mp hj).2, hwU i, hwU j⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective D hw_inj, SimpleGraph.card_neighborFinset_eq_degree] at this
      have := hdeg_w i; omega
    change 3 + D.card < (avail G U φ s(v i, w i)).card
    omega

/-- Edge cover of `U = image v univ` by the `2n` edges `e_0..e_{n-1}, f_0..f_{n-1}`. -/
private def cyclePlusEdges {V : Type*} {n : ℕ} (hn : 0 < n) (v w : Fin n → V) : Fin (2 * n) → Sym2 V :=
  fun k =>
    if h : k.val < n then s(v ⟨k.val, h⟩, v (succFin hn ⟨k.val, h⟩))
    else s(v ⟨k.val - n, by omega⟩, w ⟨k.val - n, by omega⟩)

private lemma cyclePlusEdges_cover {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    {v w : Fin n → V}
    (hw_all : ∀ i z, G.Adj (v i) z → z = v (succFin (by omega) i) ∨ z = v (predFin (by omega) i) ∨ z = w i) :
    ∀ e ∈ G.edgeSet, (∃ u ∈ Finset.univ.image v, u ∈ e) → ∃ k, cyclePlusEdges (by omega) v w k = e := by
  intro e he ⟨u, huU, hue⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huU
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
  have hadj : G.Adj (v i) z := by rwa [hz] at he
  rcases hw_all i z hadj with rfl | rfl | rfl
  · exact ⟨⟨i.val, by omega⟩, by simp [cyclePlusEdges, i.isLt, hz]⟩
  · refine ⟨⟨(predFin (by omega) i).val, by omega⟩, ?_⟩
    have hlt : (predFin (by omega) i).val < n := (predFin (by omega) i).isLt
    simp only [cyclePlusEdges, dif_pos hlt]
    rw [Fin.eta, succFin_predFin, hz, Sym2.eq_swap]
  · refine ⟨⟨n + i.val, by omega⟩, ?_⟩
    simp only [cyclePlusEdges, dif_neg (by omega : ¬ n + i.val < n)]
    have hsub : n + i.val - n = i.val := by omega
    simp [hsub, hz]

/-- Seeing criterion for two edges of `cyclePlusEdges`: gives exact necessary condition on indices! -/
private lemma cyclePlusEdges_sees_cond {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn5 : 5 ≤ n)
    {v w : Fin n → V} (hcyc : IsCycle G v)
    (hw_all : ∀ i z, G.Adj (v i) z → z = v (succFin (by omega) i) ∨ z = v (predFin (by omega) i) ∨ z = w i)
    (hw_off : ∀ i j, w i ≠ v j) (hw_inj : Function.Injective w)
    {p q : Fin (2 * n)} (hsee : sees G (cyclePlusEdges (by omega) v w p) (cyclePlusEdges (by omega) v w q)) :
    (p.val < n ∧ q.val < n ∧ cdist n p.val q.val ≤ 2) ∨
    (p.val < n ∧ n ≤ q.val ∧ ((q.val - n + n - p.val) % n ≤ 2 ∨ (q.val - n + n - p.val) % n = n - 1)) ∨
    (n ≤ p.val ∧ q.val < n ∧ ((p.val - n + n - q.val) % n ≤ 2 ∨ (p.val - n + n - q.val) % n = n - 1)) ∨
    (n ≤ p.val ∧ n ≤ q.val ∧ (cdist n (p.val - n) (q.val - n) ≤ 1 ∨
      G.Adj (w ⟨p.val - n, by omega⟩) (w ⟨q.val - n, by omega⟩))) := by
  have hn3 : 3 ≤ n := by omega
  -- Helper: if x = v a and y = v b and (x = y ∨ G.Adj x y), then cdist n a b ≤ 1
  have hvv : ∀ a b : Fin n, v a = v b ∨ G.Adj (v a) (v b) → cdist n a.val b.val ≤ 1 := by
    intro a b h
    rcases h with heq | hadj
    · have : a = b := hcyc.2.1 heq
      subst this; unfold cdist; simp
    · rcases hw_all a (v b) hadj with h1 | h1 | h1
      · have : b = succFin (by omega) a := hcyc.2.1 h1
        rw [(cdist_eq_one_iff hn3 a b).mpr (Or.inl this)]
      · have : b = predFin (by omega) a := hcyc.2.1 h1
        rw [(cdist_eq_one_iff hn3 a b).mpr (Or.inr this)]
      · exact absurd h1.symm (hw_off a b)
  -- Helper: if x = v a and y = w b and (x = y ∨ G.Adj x y), then a = b
  have hvw : ∀ a b : Fin n, v a = w b ∨ G.Adj (v a) (w b) → a = b := by
    intro a b h
    rcases h with heq | hadj
    · exact absurd heq.symm (hw_off b a)
    · rcases hw_all a (w b) hadj with h1 | h1 | h1
      · exact absurd h1 (hw_off b _)
      · exact absurd h1 (hw_off b _)
      · exact (hw_inj h1).symm
  -- Triangle-inequality-like helper for cdist when shifting by +1 mod n
  have hcd_shift : ∀ a b : Fin n, cdist n a.val b.val ≤ 1 →
      (b.val + n - a.val) % n = 0 ∨ (b.val + n - a.val) % n = 1 ∨ (b.val + n - a.val) % n = n - 1 := by
    intro a b h; unfold cdist at h; dsimp only at h
    have : (b.val + n - a.val) % n < n := Nat.mod_lt _ (by omega)
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hsee
  by_cases hp : p.val < n <;> by_cases hq : q.val < n
  · left; refine ⟨hp, hq, ?_⟩
    simp only [cyclePlusEdges, dif_pos hp, dif_pos hq, Sym2.mem_iff] at hx hy
    have hshift : ∀ a b : Fin n,
        (a.val = p.val ∨ a.val = (p.val + 1) % n) →
        (b.val = q.val ∨ b.val = (q.val + 1) % n) →
        cdist n a.val b.val ≤ 1 → cdist n p.val q.val ≤ 2 := by
      intro a b ha hb hcd
      have hd := hcd_shift a b hcd
      have hmod1 : ∀ t < n, (t + 1) % n = if t + 1 < n then t + 1 else 0 := by
        intro t ht; split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have : t + 1 = n := by omega
          rw [this, Nat.mod_self]
      have hdiff : ∀ u v : ℕ, u < n → v < n → (v + n - u) % n = if u ≤ v then v - u else v + n - u := by
        intro u v hu hv; split_ifs with h
        · have : v + n - u = (v - u) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1 p.val hp] at ha
      rw [hmod1 q.val hq] at hb
      rw [hdiff a.val b.val a.isLt b.isLt] at hd
      unfold cdist; dsimp only
      rw [hdiff p.val q.val hp hq]
      split_ifs at ha hb hd ⊢ <;> omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hshift ⟨p.val, hp⟩ ⟨q.val, hq⟩ (Or.inl rfl) (Or.inl rfl) (hvv _ _ hxy)
    · exact hshift ⟨p.val, hp⟩ (succFin (by omega) ⟨q.val, hq⟩) (Or.inl rfl) (Or.inr rfl) (hvv _ _ hxy)
    · exact hshift (succFin (by omega) ⟨p.val, hp⟩) ⟨q.val, hq⟩ (Or.inr rfl) (Or.inl rfl) (hvv _ _ hxy)
    · exact hshift (succFin (by omega) ⟨p.val, hp⟩) (succFin (by omega) ⟨q.val, hq⟩) (Or.inr rfl) (Or.inr rfl) (hvv _ _ hxy)
  · right; left; refine ⟨hp, by omega, ?_⟩
    simp only [cyclePlusEdges, dif_pos hp, dif_neg hq, Sym2.mem_iff] at hx hy
    let pi : Fin n := ⟨p.val, hp⟩
    let qi : Fin n := ⟨q.val - n, by omega⟩
    have hdiff : ∀ u v : ℕ, u < n → v < n → (v + n - u) % n = if u ≤ v then v - u else v + n - u := by
      intro u v hu hv; split_ifs with h
      · have : v + n - u = (v - u) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hmod1 : ∀ t < n, (t + 1) % n = if t + 1 < n then t + 1 else 0 := by
      intro t ht; split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : t + 1 = n := by omega
        rw [this, Nat.mod_self]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · have hd := hcd_shift pi qi (hvv pi qi hxy)
      change (qi.val + n - pi.val) % n ≤ 2 ∨ (qi.val + n - pi.val) % n = n - 1; omega
    · have heq := hvw pi qi hxy
      have hv : pi.val = qi.val := congrArg Fin.val heq
      rw [hdiff p.val (q.val - n) hp (by omega)]
      change (if pi.val ≤ qi.val then qi.val - pi.val else qi.val + n - pi.val) ≤ 2 ∨ _
      split_ifs <;> omega
    · have hd := hcd_shift (succFin (by omega) pi) qi (hvv _ qi hxy)
      rw [hdiff (succFin (by omega) pi).val qi.val (succFin (by omega) pi).isLt qi.isLt] at hd
      have hsp : (succFin (by omega) pi).val = (p.val + 1) % n := rfl
      rw [hsp, hmod1 p.val hp] at hd
      rw [hdiff p.val (q.val - n) hp (by omega)]
      change (if p.val ≤ qi.val then qi.val - p.val else qi.val + n - p.val) ≤ 2 ∨ _
      split_ifs at hd ⊢ <;> omega
    · have heq := hvw (succFin (by omega) pi) qi hxy
      have hv : (p.val + 1) % n = qi.val := congrArg Fin.val heq
      rw [hmod1 p.val hp] at hv
      rw [hdiff p.val (q.val - n) hp (by omega)]
      change (if p.val ≤ qi.val then qi.val - p.val else qi.val + n - p.val) ≤ 2 ∨ _
      split_ifs at hv ⊢ <;> omega
  · right; right; left; refine ⟨by omega, hq, ?_⟩
    simp only [cyclePlusEdges, dif_neg hp, dif_pos hq, Sym2.mem_iff] at hx hy
    let pi : Fin n := ⟨p.val - n, by omega⟩
    let qi : Fin n := ⟨q.val, hq⟩
    have hxy' : y = x ∨ G.Adj y x := by rcases hxy with rfl | h; exact Or.inl rfl; exact Or.inr h.symm
    have hdiff : ∀ u v : ℕ, u < n → v < n → (v + n - u) % n = if u ≤ v then v - u else v + n - u := by
      intro u v hu hv; split_ifs with h
      · have : v + n - u = (v - u) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hmod1 : ∀ t < n, (t + 1) % n = if t + 1 < n then t + 1 else 0 := by
      intro t ht; split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : t + 1 = n := by omega
        rw [this, Nat.mod_self]
    rcases hy with rfl | rfl <;> rcases hx with rfl | rfl
    · have hd := hcd_shift qi pi (hvv qi pi hxy')
      change (pi.val + n - qi.val) % n ≤ 2 ∨ (pi.val + n - qi.val) % n = n - 1; omega
    · have heq := hvw qi pi hxy'
      have hv : qi.val = pi.val := congrArg Fin.val heq
      rw [hdiff q.val (p.val - n) hq (by omega)]
      change (if qi.val ≤ pi.val then pi.val - qi.val else pi.val + n - qi.val) ≤ 2 ∨ _
      split_ifs <;> omega
    · have hd := hcd_shift (succFin (by omega) qi) pi (hvv _ pi hxy')
      rw [hdiff (succFin (by omega) qi).val pi.val (succFin (by omega) qi).isLt pi.isLt] at hd
      have hsq : (succFin (by omega) qi).val = (q.val + 1) % n := rfl
      rw [hsq, hmod1 q.val hq] at hd
      rw [hdiff q.val (p.val - n) hq (by omega)]
      change (if q.val ≤ pi.val then pi.val - q.val else pi.val + n - q.val) ≤ 2 ∨ _
      split_ifs at hd ⊢ <;> omega
    · have heq := hvw (succFin (by omega) qi) pi hxy'
      have hv : (q.val + 1) % n = pi.val := congrArg Fin.val heq
      rw [hmod1 q.val hq] at hv
      rw [hdiff q.val (p.val - n) hq (by omega)]
      change (if q.val ≤ pi.val then pi.val - q.val else pi.val + n - q.val) ≤ 2 ∨ _
      split_ifs at hv ⊢ <;> omega
  · right; right; right; refine ⟨by omega, by omega, ?_⟩
    simp only [cyclePlusEdges, dif_neg hp, dif_neg hq, Sym2.mem_iff] at hx hy
    let pi : Fin n := ⟨p.val - n, by omega⟩
    let qi : Fin n := ⟨q.val - n, by omega⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (hvv pi qi hxy)
    · have heq := hvw pi qi hxy
      left; have hval : p.val - n = q.val - n := congrArg Fin.val heq
      unfold cdist; dsimp only; rw [hval]; simp
    · have hxy' : v qi = w pi ∨ G.Adj (v qi) (w pi) := by
        rcases hxy with h | h; exact Or.inl h.symm; exact Or.inr h.symm
      have heq := hvw qi pi hxy'
      left; have hval : q.val - n = p.val - n := congrArg Fin.val heq
      unfold cdist; dsimp only; rw [hval]; simp
    · rcases hxy with heq | hadj
      · left; have hval : p.val - n = q.val - n := congrArg Fin.val (hw_inj heq)
        unfold cdist; dsimp only; rw [hval]; simp
      · exact Or.inr hadj

/-! ### Part 3C: Step 4 — No Shortest 5-Cycle (`C_5`) -/

private def diagIdx5 (i : Fin 5) : Fin 5 × Fin 5 :=
  match i.val with
  | 0 => (0, 2) | 1 => (1, 3) | 2 => (2, 4) | 3 => (3, 0) | _ => (4, 1)

private def isDihedral5 (σ : Fin 5 → Fin 5) : Bool :=
  (List.finRange 5).all (fun i =>
    let a := (σ ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩).val
    let b := (σ i).val
    Nat.beq ((a + 5 - b) % 5) 1 || Nat.beq ((b + 5 - a) % 5) 1) &&
  (List.finRange 5).all (fun i => (List.finRange 5).all (fun j =>
    Nat.beq i.val j.val || !Nat.beq (σ i).val (σ j).val))

private def dihedral5List : List (Fin 5 → Fin 5) :=
  (([0, 1, 2, 3, 4] : List (Fin 5)).map fun s i => ⟨(i.val + s.val) % 5, Nat.mod_lt _ (by omega)⟩) ++
  (([0, 1, 2, 3, 4] : List (Fin 5)).map fun s i => ⟨(s.val + 5 - i.val) % 5, Nat.mod_lt _ (by omega)⟩)

private def canonDiags5 : Fin 8 → List (Fin 5)
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [0]
  | ⟨2, _⟩ => [0, 3]
  | ⟨3, _⟩ => [0, 1]
  | ⟨4, _⟩ => [0, 2, 4]
  | ⟨5, _⟩ => [0, 2, 1]
  | ⟨6, _⟩ => [0, 1, 2, 3]
  | ⟨7, _⟩ => [0, 1, 2, 3, 4]

private def diagMatch5 (mask : Fin 32) (σ : Fin 5 → Fin 5) (c : Fin 8) : Bool :=
  (List.finRange 5).all fun d =>
    let p := diagIdx5 d
    let a := σ p.1; let b := σ p.2
    let orig := (List.finRange 5).any fun k =>
      let q := diagIdx5 k
      ((Nat.beq q.1.val a.val && Nat.beq q.2.val b.val) ||
       (Nat.beq q.1.val b.val && Nat.beq q.2.val a.val)) &&
      ((mask.val >>> k.val) &&& 1 == 1)
    let want := (canonDiags5 c).any (fun x => Nat.beq x.val d.val)
    orig == want

private lemma dihedral5_covers_all :
    ∀ mask : Fin 32, ∃ σ ∈ dihedral5List, ∃ c : Fin 8, diagMatch5 mask σ c = true := by
  decide

private lemma mem_dihedral5List_props {σ : Fin 5 → Fin 5} (hσ : σ ∈ dihedral5List) :
    Function.Injective σ ∧
      (∀ i : Fin 5,
        (σ (succFin (by omega) i) = succFin (by omega) (σ i) ∧
         σ (predFin (by omega) i) = predFin (by omega) (σ i)) ∨
        (σ (succFin (by omega) i) = predFin (by omega) (σ i) ∧
         σ (predFin (by omega) i) = succFin (by omega) (σ i))) ∧
      (∀ d : Fin 5, ∃ k : Fin 5,
        ((diagIdx5 k).1 = σ (diagIdx5 d).1 ∧ (diagIdx5 k).2 = σ (diagIdx5 d).2) ∨
        ((diagIdx5 k).1 = σ (diagIdx5 d).2 ∧ (diagIdx5 k).2 = σ (diagIdx5 d).1)) ∧
      (∀ a b : Fin 5, cdist 5 (σ a).val (σ b).val = cdist 5 a.val b.val) := by
  simp only [dihedral5List, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma bit_mask5 (b0 b1 b2 b3 b4 : Bool) (k : Fin 5) :
    ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0)) >>> k.val) &&& 1 == 1) =
    (match k.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) := by
  fin_cases k <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private lemma dihedral5_preserves_cycle {V : Type*} {G : SimpleGraph V} {v : Fin 5 → V}
    (hcyc : IsCycle G v) {σ : Fin 5 → Fin 5} (hσ : σ ∈ dihedral5List) :
    IsCycle G (v ∘ σ) := by
  obtain ⟨hinj, h1, _, _⟩ := mem_dihedral5List_props hσ
  refine ⟨by omega, hcyc.2.1.comp hinj, fun i => ?_⟩
  change G.Adj (v (σ i)) (v (σ (succFin (by omega) i)))
  rcases h1 i with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact hcyc.2.2 (σ i)
  · rw [h]
    have ha : G.Adj (v (predFin (by omega) (σ i))) (v (succFin (by omega) (predFin (by omega) (σ i)))) :=
      hcyc.2.2 (predFin (by omega) (σ i))
    rw [succFin_predFin] at ha; exact ha.symm

lemma MinCounterex.no_shortest_C5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {v : Fin 5 → V} (hcyc : IsCycle G v)
    (hmin : ∀ m (u : Fin m → V), IsCycle G u → 5 ≤ m) : False := by
  obtain ⟨w, hw_adj, hw_all, hw_off, hw_inj, hw_nadj⟩ := shortest_cycle_w_props hG le_rfl hcyc hmin
  -- Compute 5-bit mask of diagonals
  let b : Fin 5 → Bool := fun k => decide (G.Adj (w (diagIdx5 k).1) (w (diagIdx5 k).2))
  let maskVal : ℕ :=
    (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
    (if b 3 then 8 else 0) + (if b 4 then 16 else 0)
  let mask : Fin 32 := ⟨maskVal, by dsimp [maskVal]; split_ifs <;> omega⟩
  obtain ⟨σ, hσ, c, hmatch⟩ := dihedral5_covers_all mask
  -- Replace v by v' = v ∘ σ (still a shortest 5-cycle!) and w by w' = w ∘ σ!
  have hcyc' : IsCycle G (v ∘ σ) := dihedral5_preserves_cycle hcyc hσ
  obtain ⟨hσ_inj, hσ_adj, hσ_diag, hσ_cdist⟩ := mem_dihedral5List_props hσ
  let v' : Fin 5 → V := v ∘ σ
  let w' : Fin 5 → V := w ∘ σ
  have hw'_adj : ∀ i, G.Adj (v' i) (w' i) := fun i => hw_adj (σ i)
  have hw'_off : ∀ i j, w' i ≠ v' j := fun i j => hw_off (σ i) (σ j)
  have hw'_inj : Function.Injective w' := hw_inj.comp hσ_inj
  have hw'_all : ∀ i z, G.Adj (v' i) z →
      z = v' (succFin (by omega) i) ∨ z = v' (predFin (by omega) i) ∨ z = w' i := by
    intro i z hz
    rcases hw_all (σ i) z hz with rfl | rfl | rfl
    · rcases hσ_adj i with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl (by simp [v', h1])
      · exact Or.inr (Or.inl (by simp [v', h2]))
    · rcases hσ_adj i with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inl (by simp [v', h2]))
      · exact Or.inl (by simp [v', h1])
    · exact Or.inr (Or.inr rfl)
  -- Relate G.Adj (w' (diagIdx5 d).1) (w' (diagIdx5 d).2) to d ∈ canonDiags5 c!
  have hmask_bit : ∀ k : Fin 5, ((mask.val >>> k.val) &&& 1 == 1) = b k := by
    intro k; dsimp only [mask, maskVal]
    rw [bit_mask5]
    fin_cases k <;> rfl
  have hdiag_iff : ∀ d : Fin 5, G.Adj (w' (diagIdx5 d).1) (w' (diagIdx5 d).2) ↔ d ∈ canonDiags5 c := by
    intro d
    have hm := (List.all_eq_true.mp hmatch) d (List.mem_finRange d)
    simp only [beq_iff_eq] at hm
    have hwant : ((canonDiags5 c).any (fun x => Nat.beq x.val d.val) = true) ↔ d ∈ canonDiags5 c := by
      rw [List.any_eq_true]
      exact ⟨fun ⟨x, hx, heq⟩ => by have : x = d := Fin.ext (by simpa using heq); rwa [← this],
        fun hd => ⟨d, hd, by simp⟩⟩
    have horig : ((List.finRange 5).any fun k =>
        let q := diagIdx5 k
        ((Nat.beq q.1.val (σ (diagIdx5 d).1).val && Nat.beq q.2.val (σ (diagIdx5 d).2).val) ||
         (Nat.beq q.1.val (σ (diagIdx5 d).2).val && Nat.beq q.2.val (σ (diagIdx5 d).1).val)) &&
        ((mask.val >>> k.val) &&& 1 == 1)) = true ↔ G.Adj (w' (diagIdx5 d).1) (w' (diagIdx5 d).2) := by
      have hexk := hσ_diag d
      obtain ⟨k₀, hk₀⟩ := hexk
      rw [List.any_eq_true]
      constructor
      · rintro ⟨k, _, hk⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, hmask_bit] at hk
        have hadj_k : G.Adj (w (diagIdx5 k).1) (w (diagIdx5 k).2) := of_decide_eq_true hk.2
        rcases hk.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Fin.ext h1, Fin.ext h2] at hadj_k; exact hadj_k
        · rw [Fin.ext h1, Fin.ext h2] at hadj_k; exact hadj_k.symm
      · intro hadj
        refine ⟨k₀, List.mem_finRange k₀, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, hmask_bit]
        rcases hk₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩,
            decide_eq_true (by rwa [h1, h2])⟩
        · exact ⟨Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩,
            decide_eq_true (by rw [h1, h2]; exact hadj.symm)⟩
    rw [← horig, hm, hwant]
  -- Also no adjacent pendants w' i ~ w' (i+1)
  have hno_adj1 : ∀ i j : Fin 5, G.Adj (w' i) (w' j) →
      ∃ d ∈ canonDiags5 c, (i = (diagIdx5 d).1 ∧ j = (diagIdx5 d).2) ∨
                           (i = (diagIdx5 d).2 ∧ j = (diagIdx5 d).1) := by
    intro i j hadj
    have hcd := hw_nadj (σ i) (σ j) hadj
    have hcd' : cdist 5 i.val j.val = 2 := by
      rw [hσ_cdist i j] at hcd
      have hle2 : ∀ a b : Fin 5, cdist 5 a.val b.val ≤ 2 := by decide
      have := hle2 i j
      omega
    have hex : ∃ d : Fin 5, (i = (diagIdx5 d).1 ∧ j = (diagIdx5 d).2) ∨
                             (i = (diagIdx5 d).2 ∧ j = (diagIdx5 d).1) := by
      have hdec : ∀ a b : Fin 5, cdist 5 a.val b.val = 2 →
          ∃ d : Fin 5, (a = (diagIdx5 d).1 ∧ b = (diagIdx5 d).2) ∨
                       (a = (diagIdx5 d).2 ∧ b = (diagIdx5 d).1) := by decide
      exact hdec i j hcd'
    obtain ⟨d, hd⟩ := hex
    refine ⟨d, (hdiag_iff d).mp ?_, hd⟩
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  -- Now dispatch all 8 canonical classes via ONE helper!
  let U : Finset V := Finset.univ.image v'
  let es : Fin 10 → Sym2 V := cyclePlusEdges (by omega) v' w'
  have hcov := cyclePlusEdges_cover (n := 5) (by omega) hw'_all
  have hrun : ∀ (pairs : List (Fin 10 × Fin 10)) (tgt : Fin 10 → ℕ),
      pairs.length = ∑ i, tgt i →
      (pairPoly ℚ pairs).coeff (Finsupp.equivFunOnFinite.symm tgt) ≠ 0 →
      (∀ i : Fin 5, tgt ⟨i.val, by omega⟩ ≤ 5) →
      (∀ i : Fin 5, tgt ⟨5 + i.val, by omega⟩ ≤ 3 + ((canonDiags5 c).countP
        (fun d => Nat.beq (diagIdx5 d).1.val i.val || Nat.beq (diagIdx5 d).2.val i.val))) →
      (∀ p q : Fin 10, p ≠ q →
        ((p.val < 5 ∧ q.val < 5 ∧ cdist 5 p.val q.val ≤ 2) ∨
         (p.val < 5 ∧ 5 ≤ q.val ∧ ((q.val - 5 + 5 - p.val) % 5 ≤ 2 ∨ (q.val - 5 + 5 - p.val) % 5 = 4)) ∨
         (5 ≤ p.val ∧ q.val < 5 ∧ ((p.val - 5 + 5 - q.val) % 5 ≤ 2 ∨ (p.val - 5 + 5 - q.val) % 5 = 4)) ∨
         (5 ≤ p.val ∧ 5 ≤ q.val ∧ (cdist 5 (p.val - 5) (q.val - 5) ≤ 1 ∨
           ∃ d ∈ canonDiags5 c, (p.val - 5 = (diagIdx5 d).1.val ∧ q.val - 5 = (diagIdx5 d).2.val) ∨
                                (p.val - 5 = (diagIdx5 d).2.val ∧ q.val - 5 = (diagIdx5 d).1.val)))) →
        (p, q) ∈ pairs ∨ (q, p) ∈ pairs) →
      False := by
    intro pairs tgt hlen hcoeff hte htf hps
    refine hG.elim_by_cn U (Finset.mem_image_of_mem v' (Finset.mem_univ 0)) (hcyc'.2.2 0)
      es hcov pairs tgt hlen hcoeff ?_ ?_
    · intro φ k
      have ⟨hbe, hbf⟩ := shortest_cycle_avail_bounds hG le_rfl hcyc' hw'_adj hw'_all hw'_off hw'_inj φ
      by_cases hk : k.val < 5
      · have h1 := hbe ⟨k.val, hk⟩
        have h2 := hte ⟨k.val, hk⟩
        have hk_eq : (⟨k.val, by omega⟩ : Fin 10) = k := Fin.ext rfl
        dsimp only at h2; rw [hk_eq] at h2
        have heq : es k = s(v' ⟨k.val, hk⟩, v' (succFin (by omega) ⟨k.val, hk⟩)) := by
          simp [es, cyclePlusEdges, dif_pos hk]
        rw [heq]; dsimp only [U, v'] at *; omega
      · have h1 := hbf ⟨k.val - 5, by omega⟩
        have h2 := htf ⟨k.val - 5, by omega⟩
        have heq : es k = s(v' ⟨k.val - 5, by omega⟩, w' ⟨k.val - 5, by omega⟩) := by
          simp [es, cyclePlusEdges, dif_neg hk]
        -- Lower bound on filter card = countP in canonDiags5 c
        have hcnt : ((canonDiags5 c).countP
            (fun d => Nat.beq (diagIdx5 d).1.val (k.val - 5) || Nat.beq (diagIdx5 d).2.val (k.val - 5))) ≤
            (Finset.univ.filter (fun j : Fin 5 => G.Adj (w' ⟨k.val - 5, by omega⟩) (w' j))).card := by
          let i : Fin 5 := ⟨k.val - 5, by omega⟩
          let hitDiags : List (Fin 5) := (canonDiags5 c).filter
            (fun d => Nat.beq (diagIdx5 d).1.val i.val || Nat.beq (diagIdx5 d).2.val i.val)
          have hnd : hitDiags.Nodup := by
            refine List.Nodup.filter _ ?_
            fin_cases c <;> decide
          have hlen_hit : hitDiags.length = (canonDiags5 c).countP
              (fun d => Nat.beq (diagIdx5 d).1.val i.val || Nat.beq (diagIdx5 d).2.val i.val) :=
            List.countP_eq_length_filter.symm
          let other : Fin 5 → Fin 5 := fun d =>
            if (diagIdx5 d).1 = i then (diagIdx5 d).2 else (diagIdx5 d).1
          have hmap_sub : hitDiags.toFinset.image other ⊆
              Finset.univ.filter (fun j : Fin 5 => G.Adj (w' i) (w' j)) := by
            intro j hj
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
            rw [List.mem_toFinset] at hd
            have hd' := List.mem_filter.mp hd
            have hadjd : G.Adj (w' (diagIdx5 d).1) (w' (diagIdx5 d).2) := (hdiag_iff d).mpr hd'.1
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [Bool.or_eq_true, Nat.beq_eq] at hd'
            dsimp only [other]
            split_ifs with h1'
            · rwa [← h1']
            · rcases hd'.2 with h2' | h2'
              · exact absurd (Fin.ext h2') h1'
              · rw [← Fin.ext h2']; exact hadjd.symm
          have hinj_other : Set.InjOn other ↑hitDiags.toFinset := by
            intro d1 hd1 d2 hd2 heq_o
            simp only [Finset.mem_coe, List.mem_toFinset, hitDiags, List.mem_filter,
              Bool.or_eq_true, Nat.beq_eq] at hd1 hd2
            have hdec : ∀ (ii d1 d2 : Fin 5),
                ((diagIdx5 d1).1.val = ii.val ∨ (diagIdx5 d1).2.val = ii.val) →
                ((diagIdx5 d2).1.val = ii.val ∨ (diagIdx5 d2).2.val = ii.val) →
                (if (diagIdx5 d1).1 = ii then (diagIdx5 d1).2 else (diagIdx5 d1).1) =
                (if (diagIdx5 d2).1 = ii then (diagIdx5 d2).2 else (diagIdx5 d2).1) →
                d1 = d2 := by decide
            exact hdec i d1 d2 hd1.2 hd2.2 heq_o
          have hcard1 := Finset.card_le_card hmap_sub
          rw [Finset.card_image_of_injOn hinj_other, List.toFinset_card_of_nodup hnd, hlen_hit] at hcard1
          exact hcard1
        rw [heq]
        have hk_eq : (⟨5 + (k.val - 5), by omega⟩ : Fin 10) = k := Fin.ext (by dsimp only; omega)
        dsimp only at h2; rw [hk_eq] at h2
        dsimp only [U, v', w'] at *
        omega
    · intro p q hne hsee
      have hpq : p ≠ q := fun h => hne (congrArg es h)
      refine hps p q hpq ?_
      rcases cyclePlusEdges_sees_cond le_rfl hcyc' hw'_all hw'_off hw'_inj hsee with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · right; right; right
        refine ⟨h.1, h.2.1, ?_⟩
        rcases h.2.2 with h1 | hadj
        · exact Or.inl h1
        · right
          obtain ⟨d, hdc, hd⟩ := hno_adj1 _ _ hadj
          refine ⟨d, hdc, ?_⟩
          rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
          · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
  fin_cases c
  · exact hrun pairsC5_0 tgtC5_0 (by decide) cert_C5_0 (by decide) (by decide) (by decide)
  · exact hrun pairsC5_1 tgtC5_1 (by decide) cert_C5_1 (by decide) (by decide) (by decide)
  · exact hrun pairsC5_2s tgtC5_2s (by decide) cert_C5_2s (by decide) (by decide) (by decide)
  · exact hrun pairsC5_2d tgtC5_2d (by decide) cert_C5_2d (by decide) (by decide) (by decide)
  · exact hrun pairsC5_3p tgtC5_3p (by decide) cert_C5_3p (by decide) (by decide) (by decide)
  · exact hrun pairsC5_3b tgtC5_3b (by decide) cert_C5_3b (by decide) (by decide) (by decide)
  · exact hrun pairsC5_4 tgtC5_4 (by decide) cert_C5_4 (by decide) (by decide) (by decide)
  · exact hrun pairsC5_5 tgtC5_5 (by decide) cert_C5_5 (by decide) (by decide) (by decide)

/-! ### Part 3D: Step 5 — No Shortest Cycle `C_n` for `n ≥ 6` (`n = 6`, `n = 7`, `n ≥ 8`) -/

lemma MinCounterex.no_shortest_C6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {v : Fin 6 → V} (hcyc : IsCycle G v)
    (hmin : ∀ m (u : Fin m → V), IsCycle G u → 6 ≤ m) : False := by
  obtain ⟨w, hw_adj, hw_all, hw_off, hw_inj, hw_nadj⟩ := shortest_cycle_w_props hG (by omega) hcyc hmin
  let U : Finset V := Finset.univ.image v
  let es : Fin 12 → Sym2 V := cyclePlusEdges (by omega) v w
  refine hG.elim_by_cn U (Finset.mem_image_of_mem v (Finset.mem_univ ⟨0, by omega⟩)) (hcyc.2.2 ⟨0, by omega⟩)
    es (cyclePlusEdges_cover (n := 6) (by omega) hw_all) pairsC6 tgtC6 (by decide) cert_C6 ?_ ?_
  · intro φ k
    have ⟨hbe, hbf⟩ := shortest_cycle_avail_bounds hG (by omega) hcyc hw_adj hw_all hw_off hw_inj φ
    have hte : ∀ i : Fin 6, tgtC6 ⟨i.val, by omega⟩ ≤ 5 := by decide
    have htf : ∀ i : Fin 6, tgtC6 ⟨6 + i.val, by omega⟩ ≤ 3 := by decide
    by_cases hk : k.val < 6
    · have h1 := hbe ⟨k.val, hk⟩; have h2 := hte ⟨k.val, hk⟩
      have hkeq : (⟨k.val, by omega⟩ : Fin 12) = k := Fin.ext rfl
      dsimp only at h2; rw [hkeq] at h2
      have heq : es k = s(v ⟨k.val, hk⟩, v (succFin (by omega) ⟨k.val, hk⟩)) := by
        simp [es, cyclePlusEdges, dif_pos hk]
      rw [heq]; dsimp only [U] at *; omega
    · have h1 := hbf ⟨k.val - 6, by omega⟩; have h2 := htf ⟨k.val - 6, by omega⟩
      have heq : es k = s(v ⟨k.val - 6, by omega⟩, w ⟨k.val - 6, by omega⟩) := by
        simp [es, cyclePlusEdges, dif_neg hk]
      have hkeq : (⟨6 + (k.val - 6), by omega⟩ : Fin 12) = k := Fin.ext (by dsimp only; omega)
      dsimp only at h2; rw [hkeq] at h2
      rw [heq]; dsimp only [U] at *; omega
  · intro p q hne hsee
    have hpq : p ≠ q := fun h => hne (congrArg es h)
    have hcond :
        (p.val < 6 ∧ q.val < 6 ∧ cdist 6 p.val q.val ≤ 2) ∨
        (p.val < 6 ∧ 6 ≤ q.val ∧ ((q.val - 6 + 6 - p.val) % 6 ≤ 2 ∨ (q.val - 6 + 6 - p.val) % 6 = 5)) ∨
        (6 ≤ p.val ∧ q.val < 6 ∧ ((p.val - 6 + 6 - q.val) % 6 ≤ 2 ∨ (p.val - 6 + 6 - q.val) % 6 = 5)) ∨
        (6 ≤ p.val ∧ 6 ≤ q.val ∧ (cdist 6 (p.val - 6) (q.val - 6) ≤ 1 ∨ cdist 6 (p.val - 6) (q.val - 6) = 3)) := by
      rcases cyclePlusEdges_sees_cond (by omega) hcyc hw_all hw_off hw_inj hsee with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · right; right; right; refine ⟨h.1, h.2.1, ?_⟩
        rcases h.2.2 with h1 | hadj
        · exact Or.inl h1
        · right
          have := hw_nadj ⟨p.val - 6, by omega⟩ ⟨q.val - 6, by omega⟩ hadj
          unfold cdist at this ⊢; dsimp only at this ⊢; omega
    have hdec : ∀ p q : Fin 12, p ≠ q →
        ((p.val < 6 ∧ q.val < 6 ∧ cdist 6 p.val q.val ≤ 2) ∨
         (p.val < 6 ∧ 6 ≤ q.val ∧ ((q.val - 6 + 6 - p.val) % 6 ≤ 2 ∨ (q.val - 6 + 6 - p.val) % 6 = 5)) ∨
         (6 ≤ p.val ∧ q.val < 6 ∧ ((p.val - 6 + 6 - q.val) % 6 ≤ 2 ∨ (p.val - 6 + 6 - q.val) % 6 = 5)) ∨
         (6 ≤ p.val ∧ 6 ≤ q.val ∧ (cdist 6 (p.val - 6) (q.val - 6) ≤ 1 ∨ cdist 6 (p.val - 6) (q.val - 6) = 3))) →
        (p, q) ∈ pairsC6 ∨ (q, p) ∈ pairsC6 := by decide
    exact hdec p q hpq hcond

lemma MinCounterex.no_shortest_C7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {v : Fin 7 → V} (hcyc : IsCycle G v)
    (hmin : ∀ m (u : Fin m → V), IsCycle G u → 7 ≤ m) : False := by
  obtain ⟨w, hw_adj, hw_all, hw_off, hw_inj, hw_nadj⟩ := shortest_cycle_w_props hG (by omega) hcyc hmin
  let U : Finset V := Finset.univ.image v
  let es : Fin 14 → Sym2 V := cyclePlusEdges (by omega) v w
  refine hG.elim_by_cn U (Finset.mem_image_of_mem v (Finset.mem_univ ⟨0, by omega⟩)) (hcyc.2.2 ⟨0, by omega⟩)
    es (cyclePlusEdges_cover (n := 7) (by omega) hw_all) pairsC7 tgtC7 (by decide) cert_C7 ?_ ?_
  · intro φ k
    have ⟨hbe, hbf⟩ := shortest_cycle_avail_bounds hG (by omega) hcyc hw_adj hw_all hw_off hw_inj φ
    have hte : ∀ i : Fin 7, tgtC7 ⟨i.val, by omega⟩ ≤ 5 := by decide
    have htf : ∀ i : Fin 7, tgtC7 ⟨7 + i.val, by omega⟩ ≤ 3 := by decide
    by_cases hk : k.val < 7
    · have h1 := hbe ⟨k.val, hk⟩; have h2 := hte ⟨k.val, hk⟩
      have hkeq : (⟨k.val, by omega⟩ : Fin 14) = k := Fin.ext rfl
      dsimp only at h2; rw [hkeq] at h2
      have heq : es k = s(v ⟨k.val, hk⟩, v (succFin (by omega) ⟨k.val, hk⟩)) := by
        simp [es, cyclePlusEdges, dif_pos hk]
      rw [heq]; dsimp only [U] at *; omega
    · have h1 := hbf ⟨k.val - 7, by omega⟩; have h2 := htf ⟨k.val - 7, by omega⟩
      have heq : es k = s(v ⟨k.val - 7, by omega⟩, w ⟨k.val - 7, by omega⟩) := by
        simp [es, cyclePlusEdges, dif_neg hk]
      have hkeq : (⟨7 + (k.val - 7), by omega⟩ : Fin 14) = k := Fin.ext (by dsimp only; omega)
      dsimp only at h2; rw [hkeq] at h2
      rw [heq]; dsimp only [U] at *; omega
  · intro p q hne hsee
    have hpq : p ≠ q := fun h => hne (congrArg es h)
    have hcond :
        (p.val < 7 ∧ q.val < 7 ∧ cdist 7 p.val q.val ≤ 2) ∨
        (p.val < 7 ∧ 7 ≤ q.val ∧ ((q.val - 7 + 7 - p.val) % 7 ≤ 2 ∨ (q.val - 7 + 7 - p.val) % 7 = 6)) ∨
        (7 ≤ p.val ∧ q.val < 7 ∧ ((p.val - 7 + 7 - q.val) % 7 ≤ 2 ∨ (p.val - 7 + 7 - q.val) % 7 = 6)) ∨
        (7 ≤ p.val ∧ 7 ≤ q.val ∧ cdist 7 (p.val - 7) (q.val - 7) ≤ 1) := by
      rcases cyclePlusEdges_sees_cond (by omega) hcyc hw_all hw_off hw_inj hsee with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · right; right; right; refine ⟨h.1, h.2.1, ?_⟩
        rcases h.2.2 with h1 | hadj
        · exact h1
        · exfalso
          have := hw_nadj ⟨p.val - 7, by omega⟩ ⟨q.val - 7, by omega⟩ hadj
          unfold cdist at this; dsimp only at this; omega
    have hdec : ∀ p q : Fin 14, p ≠ q →
        ((p.val < 7 ∧ q.val < 7 ∧ cdist 7 p.val q.val ≤ 2) ∨
         (p.val < 7 ∧ 7 ≤ q.val ∧ ((q.val - 7 + 7 - p.val) % 7 ≤ 2 ∨ (q.val - 7 + 7 - p.val) % 7 = 6)) ∨
         (7 ≤ p.val ∧ q.val < 7 ∧ ((p.val - 7 + 7 - q.val) % 7 ≤ 2 ∨ (p.val - 7 + 7 - q.val) % 7 = 6)) ∨
         (7 ≤ p.val ∧ 7 ≤ q.val ∧ cdist 7 (p.val - 7) (q.val - 7) ≤ 1)) →
        (p, q) ∈ pairsC7 ∨ (q, p) ∈ pairsC7 := by decide
    exact hdec p q hpq hcond

/-! ### Part 3E: Tang–Bi Inductive CN Proof for All `n ≥ 8` -/

private lemma coeff_mul_reduce {σ : Type*} [DecidableEq σ] (A B : MvPolynomial σ (ZMod 2))
    (S : Finset σ) (d base : σ →₀ ℕ) (a b : σ)
    (hB : ∀ v ∈ B.support, ∀ s ∈ S, v s = 0)
    (hbase : base ≤ d)
    (hA : ∀ u : σ →₀ ℕ, u ≤ d → (∀ s ∈ S, u s = d s) →
      A.coeff u = (MvPolynomial.monomial (base + Finsupp.single a 1) (1 : ZMod 2) +
                   MvPolynomial.monomial (base + Finsupp.single b 1) (1 : ZMod 2)).coeff u) :
    (A * B).coeff d = ((MvPolynomial.X a + MvPolynomial.X b) * B).coeff (d - base) := by
  let M : MvPolynomial σ (ZMod 2) :=
    MvPolynomial.monomial (base + Finsupp.single a 1) 1 +
    MvPolynomial.monomial (base + Finsupp.single b 1) 1
  have hAB : (A * B).coeff d = (M * B).coeff d := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hB0 : B.coeff x.2 = 0
    · simp [hB0]
    · have hx2 : x.2 ∈ B.support := MvPolynomial.mem_support_iff.mpr hB0
      have hx1le : x.1 ≤ d := by rw [← hx]; exact le_self_add
      have hx1S : ∀ s ∈ S, x.1 s = d s := by
        intro s hs
        have hv0 := hB x.2 hx2 s hs
        have hsum : x.1 s + x.2 s = d s := by
          have := congrArg (fun f : σ →₀ ℕ => f s) hx
          simpa using this
        omega
      rw [hA x.1 hx1le hx1S]
  have hM : M = MvPolynomial.monomial base 1 * (MvPolynomial.X a + MvPolynomial.X b) := by
    simp only [M, mul_add, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  rw [hAB, hM, mul_assoc, MvPolynomial.coeff_monomial_mul']
  simp [hbase]

private lemma pairPoly_rename_eq {m k : ℕ} {R : Type*} [CommRing R] (f : Fin m → Fin k)
    (ps : List (Fin m × Fin m)) :
    MvPolynomial.rename f (pairPoly R ps) = pairPoly R (ps.map fun p => (f p.1, f p.2)) := by
  induction ps with
  | nil => simp [pairPoly]
  | cons p ps ih =>
    have h1 : pairPoly R (p :: ps) = (MvPolynomial.X p.1 - MvPolynomial.X p.2) * pairPoly R ps := rfl
    have h2 : pairPoly R ((f p.1, f p.2) :: ps.map fun q => (f q.1, f q.2)) =
        (MvPolynomial.X (f p.1) - MvPolynomial.X (f p.2)) *
          pairPoly R (ps.map fun q => (f q.1, f q.2)) := rfl
    rw [List.map_cons, h1, h2, map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, ih]

private lemma support_pairPoly_zero {k : ℕ} {R : Type*} [CommRing R]
    (ps : List (Fin k × Fin k)) (s : Fin k) (hnot : ∀ p ∈ ps, p.1 ≠ s ∧ p.2 ≠ s) :
    ∀ v ∈ (pairPoly R ps).support, v s = 0 := by
  induction ps with
  | nil =>
    intro v hv
    simp only [pairPoly, List.map_nil, List.prod_nil] at hv
    have h1 : v = 0 := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, if_neg (Ne.symm hne)] at hv
      exact hv rfl
    simp [h1]
  | cons p rest ih =>
    have hp : p.1 ≠ s ∧ p.2 ≠ s := hnot p (by simp)
    have hrest : ∀ q ∈ rest, q.1 ≠ s ∧ q.2 ≠ s := fun q hq => hnot q (by simp [hq])
    intro v hv
    have hcons : pairPoly R (p :: rest) = (MvPolynomial.X p.1 - MvPolynomial.X p.2) * pairPoly R rest := rfl
    rw [hcons, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hv
    have hex : ∃ x ∈ Finset.HasAntidiagonal.antidiagonal v,
        (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin k) R).coeff x.1 *
          (pairPoly R rest).coeff x.2 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (Finset.sum_eq_zero hall)
    obtain ⟨⟨u1, u2⟩, hanti, hmul⟩ := hex
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hanti
    have hu1 : (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin k) R).coeff u1 ≠ 0 :=
      left_ne_zero_of_mul hmul
    have hu2 : u2 ∈ (pairPoly R rest).support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul)
    have hu2s : u2 s = 0 := ih hrest u2 hu2
    have hu1s : u1 s = 0 := by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hu1
      by_cases h1 : Finsupp.single p.1 1 = u1
      · rw [← h1, Finsupp.single_eq_of_ne hp.1.symm]
      · by_cases h2 : Finsupp.single p.2 1 = u1
        · rw [← h2, Finsupp.single_eq_of_ne hp.2.symm]
        · simp [h1, h2] at hu1
    have hsum : u1 s + u2 s = v s := by
      have := congrArg (fun f : Fin k →₀ ℕ => f s) hanti; simpa using this
    omega

private lemma coeff_pairPoly_map_of_eval {m k : ℕ} (f : Fin m → Fin k) (hf : Function.Injective f)
    (ps : List (Fin m × Fin m)) (hne : ∀ q ∈ ps, q.1 ≠ q.2)
    (lo hi : Fin m → ℕ) (hhi : ∀ i, hi i ≤ 7)
    (c1 c2 : ℕ) (_hc1 : c1 < 8 ^ m) (_hc2 : c2 < 8 ^ m)
    (heval : evalFactors 2 lo hi ps [(0, 1)] = [(c1, 1), (c2, 1)])
    (u : Fin k →₀ ℕ) (hu : ∀ i : Fin m, lo i ≤ u (f i) ∧ u (f i) ≤ hi i) :
    (pairPoly (ZMod 2) (ps.map fun p => (f p.1, f p.2))).coeff u =
      (MvPolynomial.monomial (Finsupp.mapDomain f (decode m c1)) (1 : ZMod 2) +
       MvPolynomial.monomial (Finsupp.mapDomain f (decode m c2)) (1 : ZMod 2)).coeff u := by
  by_cases hsupp : ∀ s : Fin k, (∀ i : Fin m, f i ≠ s) → u s = 0
  · let u0 : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => u (f i))
    have hmap : Finsupp.mapDomain f u0 = u := by
      ext s
      by_cases hex : ∃ i, f i = s
      · obtain ⟨i, rfl⟩ := hex
        rw [Finsupp.mapDomain_apply hf]; rfl
      · push Not at hex
        rw [hsupp s hex, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩; exact hex i hi
    rw [← pairPoly_rename_eq, ← hmap, MvPolynomial.coeff_rename_mapDomain f hf]
    have hce := coeff_evalFactors (p := 2) (by norm_num) lo hi hhi ps hne u0 (fun i => hu i)
    rw [show (1 % 2 : ℕ) = 1 from rfl, heval] at hce
    rw [← hce]
    simp only [toPoly, add_zero, Nat.cast_one, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
    have hinj_md : ∀ a b : Fin m →₀ ℕ, Finsupp.mapDomain f a = Finsupp.mapDomain f b ↔ a = b :=
      fun a b => ⟨fun h => Finsupp.mapDomain_injective hf h, fun h => congrArg _ h⟩
    simp only [hinj_md]
  · push Not at hsupp
    obtain ⟨s, hsnot, hsne⟩ := hsupp
    have hL : (pairPoly (ZMod 2) (ps.map fun p => (f p.1, f p.2))).coeff u = 0 := by
      by_contra hne0
      have := support_pairPoly_zero (ps.map fun p => (f p.1, f p.2)) s
        (fun q hq => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
          exact ⟨hsnot p.1, hsnot p.2⟩) u (MvPolynomial.mem_support_iff.mpr hne0)
      exact hsne this
    have hR : ∀ a : Fin m →₀ ℕ, Finsupp.mapDomain f a ≠ u := by
      intro a heq
      have h0 : (Finsupp.mapDomain f a) s = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩; exact hsnot i hi
      exact hsne (heq ▸ h0)
    rw [hL, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      if_neg (hR _), if_neg (hR _), add_zero]

private def pairsStep7 : List (Fin 5 × Fin 5) :=
  [(0, 2), (0, 1), (1, 2), (0, 3), (0, 4), (1, 3), (1, 4)]

private def pairsFinal3 : List (Fin 3 × Fin 3) :=
  [(0, 2), (0, 1), (1, 2)]

private def embInitCn (n : ℕ) (hn : 8 ≤ n) : Fin 15 → Fin (2 * n)
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨2, by omega⟩
  | ⟨3, _⟩ => ⟨3, by omega⟩
  | ⟨4, _⟩ => ⟨4, by omega⟩
  | ⟨5, _⟩ => ⟨5, by omega⟩
  | ⟨6, _⟩ => ⟨n, by omega⟩
  | ⟨7, _⟩ => ⟨n + 1, by omega⟩
  | ⟨8, _⟩ => ⟨n + 2, by omega⟩
  | ⟨9, _⟩ => ⟨n + 3, by omega⟩
  | ⟨10, _⟩ => ⟨n + 4, by omega⟩
  | ⟨11, _⟩ => ⟨n + 5, by omega⟩
  | ⟨12, _⟩ => ⟨n - 2, by omega⟩
  | ⟨13, _⟩ => ⟨2 * n - 1, by omega⟩
  | ⟨14, _⟩ => ⟨n - 1, by omega⟩

private def embStepCn (n k : ℕ) (hk : k + 2 < n) : Fin 5 → Fin (2 * n)
  | ⟨0, _⟩ => ⟨k, by omega⟩
  | ⟨1, _⟩ => ⟨n + k + 1, by omega⟩
  | ⟨2, _⟩ => ⟨k + 1, by omega⟩
  | ⟨3, _⟩ => ⟨k + 2, by omega⟩
  | ⟨4, _⟩ => ⟨n + k + 2, by omega⟩

private def embFinalCn (n : ℕ) (hn : 8 ≤ n) : Fin 3 → Fin (2 * n)
  | ⟨0, _⟩ => ⟨n - 2, by omega⟩
  | ⟨1, _⟩ => ⟨2 * n - 1, by omega⟩
  | ⟨2, _⟩ => ⟨n - 1, by omega⟩

private def stepFactorsFrom (n : ℕ) (hn : 8 ≤ n) : (m : ℕ) → m ≤ n - 2 → List (Fin (2 * n) × Fin (2 * n))
  | m, hm =>
    if h : m < n - 2 then
      pairsStep7.map (fun p => (embStepCn n m (by omega) p.1, embStepCn n m (by omega) p.2)) ++
        stepFactorsFrom n hn (m + 1) (by omega)
    else
      pairsFinal3.map (fun p => (embFinalCn n hn p.1, embFinalCn n hn p.2))
termination_by m _ => n - 2 - m

private def pairsCn (n : ℕ) (hn : 8 ≤ n) : List (Fin (2 * n) × Fin (2 * n)) :=
  pairsInit.map (fun p => (embInitCn n hn p.1, embInitCn n hn p.2)) ++
    stepFactorsFrom n hn 4 (by omega)

private def tgtCn (n : ℕ) (_hn : 8 ≤ n) (i : Fin (2 * n)) : ℕ :=
  if i.val = 0 then 5
  else if i.val = 1 then 5
  else if i.val = 2 then 4
  else if i.val = 3 then 5
  else if i.val < n - 1 then 4
  else if i.val = n - 1 then 2
  else if i.val < 2 * n - 1 then 3
  else 2

private def remTgtCn (n m : ℕ) (i : Fin (2 * n)) : ℕ :=
  if m ≤ i.val ∧ i.val < n - 2 then 4
  else if i.val = n - 2 then 2
  else if i.val = n - 1 then 2
  else if n + m + 1 ≤ i.val ∧ i.val < 2 * n - 1 then 3
  else 0

private lemma tang_bi_rem_coeff (n : ℕ) (hn : 8 ≤ n) :
    ∀ (t m : ℕ) (hm4 : 4 ≤ m) (hm : m ≤ n - 2), n - 2 - m = t →
      ((MvPolynomial.X (⟨m + 1, by omega⟩ : Fin (2 * n)) + MvPolynomial.X (⟨n + m + 1, by omega⟩ : Fin (2 * n))) *
        pairPoly (ZMod 2) (stepFactorsFrom n hn m hm)).coeff
          (Finsupp.equivFunOnFinite.symm (remTgtCn n m)) = 1 := by
  intro t
  induction t with
  | zero =>
    intro m hm4 hm ht
    have hmeq : m = n - 2 := by omega
    subst hmeq
    unfold stepFactorsFrom; rw [dif_neg (by omega)]
    have h1 : (MvPolynomial.X ⟨n - 2 + 1, by omega⟩ + MvPolynomial.X ⟨n + (n - 2) + 1, by omega⟩ :
        MvPolynomial (Fin (2 * n)) (ZMod 2)) =
        MvPolynomial.X (embFinalCn n hn 2) - MvPolynomial.X (embFinalCn n hn 1) := by
      have ha : (⟨n - 2 + 1, by omega⟩ : Fin (2 * n)) = embFinalCn n hn 2 := Fin.ext (by simp [embFinalCn]; omega)
      have hb : (⟨n + (n - 2) + 1, by omega⟩ : Fin (2 * n)) = embFinalCn n hn 1 := Fin.ext (by simp [embFinalCn]; omega)
      rw [ha, hb, sub_eq_add_neg, CharTwo.neg_eq]
    rw [h1]
    have hprod : (MvPolynomial.X (embFinalCn n hn 2) - MvPolynomial.X (embFinalCn n hn 1)) *
        pairPoly (ZMod 2) (pairsFinal3.map fun p => (embFinalCn n hn p.1, embFinalCn n hn p.2)) =
        pairPoly (ZMod 2) (pairsFinal.map fun p => (embFinalCn n hn p.1, embFinalCn n hn p.2)) := by
      simp only [pairsFinal, pairsFinal3, List.map_cons, List.map_nil, pairPoly, List.prod_cons, List.prod_nil]
      ring
    rw [hprod, ← pairPoly_rename_eq]
    have hfinj : Function.Injective (embFinalCn n hn) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [embFinalCn, Fin.ext_iff] at hab ⊢ <;> omega
    have hmap : Finsupp.mapDomain (embFinalCn n hn) (Finsupp.equivFunOnFinite.symm tgtFinal) =
        Finsupp.equivFunOnFinite.symm (remTgtCn n (n - 2)) := by
      ext s
      by_cases hs0 : s = embFinalCn n hn 0
      · subst hs0; rw [Finsupp.mapDomain_apply hfinj]
        change tgtFinal 0 = remTgtCn n (n - 2) ⟨n - 2, by omega⟩
        simp [tgtFinal, remTgtCn]
      · by_cases hs1 : s = embFinalCn n hn 1
        · subst hs1; rw [Finsupp.mapDomain_apply hfinj]
          change tgtFinal 1 = remTgtCn n (n - 2) ⟨2 * n - 1, by omega⟩
          unfold tgtFinal remTgtCn; dsimp only; split_ifs <;> omega
        · by_cases hs2 : s = embFinalCn n hn 2
          · subst hs2; rw [Finsupp.mapDomain_apply hfinj]
            change tgtFinal 2 = remTgtCn n (n - 2) ⟨n - 1, by omega⟩
            unfold tgtFinal remTgtCn; dsimp only; split_ifs <;> omega
          · rw [Finsupp.mapDomain_of_notMem_range]
            · change 0 = remTgtCn n (n - 2) s
              unfold remTgtCn
              have hne0 : s.val ≠ n - 2 := fun h => hs0 (Fin.ext h)
              have hne1 : s.val ≠ 2 * n - 1 := fun h => hs1 (Fin.ext h)
              have hne2 : s.val ≠ n - 1 := fun h => hs2 (Fin.ext h)
              split_ifs <;> omega
            · rintro ⟨i, hi⟩; fin_cases i
              · exact hs0 hi.symm
              · exact hs1 hi.symm
              · exact hs2 hi.symm
    rw [← hmap, MvPolynomial.coeff_rename_mapDomain _ hfinj]
    have hce := coeff_evalFactors (p := 2) (by norm_num) tgtFinal tgtFinal (by decide) pairsFinal (by decide)
      (Finsupp.equivFunOnFinite.symm tgtFinal) (fun i => by simp)
    have hev_final : evalFactors 2 tgtFinal tgtFinal pairsFinal [(0, 1 % 2)] = [(encodeTarget tgtFinal, 1)] := rfl
    rw [hev_final] at hce
    rw [← hce]
    simp only [toPoly, add_zero, Nat.cast_one, decode_encodeTarget tgtFinal (by decide),
      MvPolynomial.coeff_monomial, ↓reduceIte]
  | succ t ih =>
    intro m hm4 hm ht
    have hmlt : m < n - 2 := by omega
    unfold stepFactorsFrom; rw [dif_pos hmlt]
    have hprod_app : pairPoly (ZMod 2) (pairsStep7.map (fun p => (embStepCn n m (by omega) p.1, embStepCn n m (by omega) p.2)) ++
        stepFactorsFrom n hn (m + 1) (by omega)) =
        pairPoly (ZMod 2) (pairsStep7.map (fun p => (embStepCn n m (by omega) p.1, embStepCn n m (by omega) p.2))) *
          pairPoly (ZMod 2) (stepFactorsFrom n hn (m + 1) (by omega)) := by
      simp [pairPoly]
    rw [hprod_app, ← mul_assoc]
    have hlin : (MvPolynomial.X ⟨m + 1, by omega⟩ + MvPolynomial.X ⟨n + m + 1, by omega⟩ :
        MvPolynomial (Fin (2 * n)) (ZMod 2)) *
        pairPoly (ZMod 2) (pairsStep7.map fun p => (embStepCn n m (by omega) p.1, embStepCn n m (by omega) p.2)) =
        pairPoly (ZMod 2) (pairsTrans.map fun p => (embStepCn n m (by omega) p.1, embStepCn n m (by omega) p.2)) := by
      have ha : (⟨m + 1, by omega⟩ : Fin (2 * n)) = embStepCn n m (by omega) 2 := rfl
      have hb : (⟨n + m + 1, by omega⟩ : Fin (2 * n)) = embStepCn n m (by omega) 1 := rfl
      rw [ha, hb]
      have hplus : (MvPolynomial.X (embStepCn n m (by omega) 2) + MvPolynomial.X (embStepCn n m (by omega) 1) :
          MvPolynomial (Fin (2 * n)) (ZMod 2)) =
          MvPolynomial.X (embStepCn n m (by omega) 2) - MvPolynomial.X (embStepCn n m (by omega) 1) := by
        rw [sub_eq_add_neg, CharTwo.neg_eq]
      rw [hplus]
      simp only [pairsTrans, pairsStep7, List.map_cons, List.map_nil, pairPoly, List.prod_cons, List.prod_nil]
      ring
    rw [hlin]
    let f := embStepCn n m (by omega)
    have hfinj : Function.Injective f := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [f, embStepCn, Fin.ext_iff] at hab ⊢ <;> omega
    -- Show stepFactorsFrom (m+1) does not mention f 0 = m or f 1 = n + m + 1
    have hB_not : ∀ (m' : ℕ) (hm' : m' ≤ n - 2), m + 1 ≤ m' →
        ∀ p ∈ stepFactorsFrom n hn m' hm',
          (p.1 ≠ f 0 ∧ p.2 ≠ f 0) ∧ (p.1 ≠ f 1 ∧ p.2 ≠ f 1) := by
      intro m' hm' hge
      induction hdiff : n - 2 - m' generalizing m' with
      | zero =>
        rw [stepFactorsFrom, dif_neg (by omega)]
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hne : ∀ x : Fin 3, embFinalCn n hn x ≠ f 0 ∧ embFinalCn n hn x ≠ f 1 := by
          intro x; fin_cases x <;> simp [embFinalCn, f, embStepCn, Fin.ext_iff] <;> omega
        exact ⟨⟨(hne q.1).1, (hne q.2).1⟩, ⟨(hne q.1).2, (hne q.2).2⟩⟩
      | succ d ihd =>
        rw [stepFactorsFrom, dif_pos (by omega)]
        intro p hp
        rw [List.mem_append] at hp
        rcases hp with hp | hp
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
          have hne : ∀ x : Fin 5, embStepCn n m' (by omega) x ≠ f 0 ∧ embStepCn n m' (by omega) x ≠ f 1 := by
            intro x; fin_cases x <;> simp [f, embStepCn, Fin.ext_iff] <;> omega
          exact ⟨⟨(hne q.1).1, (hne q.2).1⟩, ⟨(hne q.1).2, (hne q.2).2⟩⟩
        · exact ihd (m' + 1) (by omega) (by omega) (by omega) p hp
    have hB_supp : ∀ v ∈ (pairPoly (ZMod 2) (stepFactorsFrom n hn (m + 1) (by omega))).support,
        ∀ s ∈ ({f 0, f 1} : Finset (Fin (2 * n))), v s = 0 := by
      intro v hv s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact support_pairPoly_zero _ _ (fun p hp => (hB_not (m + 1) (by omega) le_rfl p hp).1) v hv
      · exact support_pairPoly_zero _ _ (fun p hp => (hB_not (m + 1) (by omega) le_rfl p hp).2) v hv
    let d := Finsupp.equivFunOnFinite.symm (remTgtCn n m)
    let base : Fin (2 * n) →₀ ℕ := Finsupp.single (f 0) 4 + Finsupp.single (f 1) 3
    have hrem0 : remTgtCn n m (f 0) = 4 := by
      dsimp only [remTgtCn, f, embStepCn]; rw [if_pos (by omega)]
    have hrem1 : remTgtCn n m (f 1) = 3 := by
      dsimp only [remTgtCn, f, embStepCn]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hrem0' : remTgtCn n (m + 1) (f 0) = 0 := by
      dsimp only [remTgtCn, f, embStepCn]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hrem1' : remTgtCn n (m + 1) (f 1) = 0 := by
      dsimp only [remTgtCn, f, embStepCn]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hbase : base ≤ d := by
      intro i
      simp only [base, Finsupp.add_apply, Finsupp.single_apply, d]
      change (if f 0 = i then 4 else 0) + (if f 1 = i then 3 else 0) ≤ remTgtCn n m i
      by_cases h0 : f 0 = i
      · subst h0; have hne : f 1 ≠ f 0 := fun h => by have := hfinj h; simp at this
        rw [if_pos rfl, if_neg hne, add_zero, hrem0]
      · by_cases h1 : f 1 = i
        · subst h1; rw [if_neg h0, if_pos rfl, zero_add, hrem1]
        · rw [if_neg h0, if_neg h1]; omega
    have hd_sub : d - base = Finsupp.equivFunOnFinite.symm (remTgtCn n (m + 1)) := by
      ext i
      simp only [Finsupp.tsub_apply, base, Finsupp.add_apply, Finsupp.single_apply, d]
      change remTgtCn n m i - ((if f 0 = i then 4 else 0) + (if f 1 = i then 3 else 0)) =
        remTgtCn n (m + 1) i
      by_cases h0 : f 0 = i
      · subst h0; have hne : f 1 ≠ f 0 := fun h => by have := hfinj h; simp at this
        rw [if_pos rfl, if_neg hne, hrem0, hrem0']
      · by_cases h1 : f 1 = i
        · subst h1; rw [if_neg h0, if_pos rfl, hrem1, hrem1']
        · rw [if_neg h0, if_neg h1, add_zero, Nat.sub_zero]
          have hv0 : i.val ≠ m := fun h => h0 (Fin.ext h.symm)
          have hv1 : i.val ≠ n + m + 1 := fun h => h1 (Fin.ext h.symm)
          unfold remTgtCn; split_ifs <;> omega
    have hA_eq : ∀ u : Fin (2 * n) →₀ ℕ, u ≤ d → (∀ s ∈ ({f 0, f 1} : Finset (Fin (2 * n))), u s = d s) →
        (pairPoly (ZMod 2) (pairsTrans.map fun p => (f p.1, f p.2))).coeff u =
          (MvPolynomial.monomial (base + Finsupp.single (f 3) 1) (1 : ZMod 2) +
           MvPolynomial.monomial (base + Finsupp.single (f 4) 1) (1 : ZMod 2)).coeff u := by
      intro u hu huS
      have hce := coeff_pairPoly_map_of_eval f hfinj pairsTrans (by decide) loTrans hiTrans (by decide)
        540 4124 (by norm_num) (by norm_num) cert_Trans_eval u (fun i => by
          have hle : u (f i) ≤ remTgtCn n m (f i) := hu (f i)
          fin_cases i
          · change loTrans 0 ≤ u (f 0) ∧ u (f 0) ≤ hiTrans 0
            have h0 := huS (f 0) (by simp); change u (f 0) = remTgtCn n m (f 0) at h0
            rw [hrem0] at h0; dsimp only [loTrans, hiTrans]; omega
          · change loTrans 1 ≤ u (f 1) ∧ u (f 1) ≤ hiTrans 1
            have h1 := huS (f 1) (by simp); change u (f 1) = remTgtCn n m (f 1) at h1
            rw [hrem1] at h1; dsimp only [loTrans, hiTrans]; omega
          · simp only [loTrans, hiTrans, f, embStepCn, remTgtCn] at hle ⊢; split_ifs at hle <;> omega
          · simp only [loTrans, hiTrans, f, embStepCn, remTgtCn] at hle ⊢; split_ifs at hle <;> omega
          · simp only [loTrans, hiTrans, f, embStepCn, remTgtCn] at hle ⊢; split_ifs at hle <;> omega)
      have hdec1 : Finsupp.mapDomain f (decode 5 540) = base + Finsupp.single (f 3) 1 := by
        have h1 : decode 5 540 = Finsupp.single (0 : Fin 5) 4 + Finsupp.single 1 3 + Finsupp.single 3 1 := by
          ext i; change getExp 540 i.val = _
          fin_cases i <;> simp [getExp]
        rw [h1, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
          Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      have hdec2 : Finsupp.mapDomain f (decode 5 4124) = base + Finsupp.single (f 4) 1 := by
        have h1 : decode 5 4124 = Finsupp.single (0 : Fin 5) 4 + Finsupp.single 1 3 + Finsupp.single 4 1 := by
          ext i; change getExp 4124 i.val = _
          fin_cases i <;> simp [getExp]
        rw [h1, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
          Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      rw [hce, hdec1, hdec2]
    rw [coeff_mul_reduce _ _ {f 0, f 1} d base (f 3) (f 4) hB_supp hbase hA_eq, hd_sub]
    have hf3 : f 3 = ⟨m + 1 + 1, by omega⟩ := Fin.ext (by dsimp [f, embStepCn])
    have hf4 : f 4 = ⟨n + (m + 1) + 1, by omega⟩ := Fin.ext (by dsimp [f, embStepCn]; omega)
    rw [hf3, hf4]
    exact ih (m + 1) (by omega) (by omega) (by omega)

set_option maxHeartbeats 800000 in
lemma tang_bi_coeff_ne_zero (n : ℕ) (hn : 8 ≤ n) :
    (pairPoly ℚ (pairsCn n hn)).coeff (Finsupp.equivFunOnFinite.symm (tgtCn n hn)) ≠ 0 := by
  apply pairPoly_coeff_rat_ne_zero_of_zmod (p := 2)
  have hsplit : pairPoly (ZMod 2) (pairsCn n hn) =
      pairPoly (ZMod 2) (pairsInit.map fun p => (embInitCn n hn p.1, embInitCn n hn p.2)) *
        pairPoly (ZMod 2) (stepFactorsFrom n hn 4 (by omega)) := by
    simp [pairsCn, pairPoly]
  rw [hsplit]
  let f := embInitCn n hn
  have hfinj : Function.Injective f := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [f, embInitCn, Fin.ext_iff] at hab ⊢ <;> omega
  let S : Finset (Fin (2 * n)) := {f 0, f 1, f 2, f 3, f 6, f 7, f 8, f 9, f 10}
  have hB_not : ∀ (m' : ℕ) (hm' : m' ≤ n - 2), 4 ≤ m' →
      ∀ p ∈ stepFactorsFrom n hn m' hm', ∀ s ∈ S, p.1 ≠ s ∧ p.2 ≠ s := by
    intro m' hm' hge
    induction hdiff : n - 2 - m' generalizing m' with
    | zero =>
      rw [stepFactorsFrom, dif_neg (by omega)]
      intro p hp s hs
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      have hne : ∀ x : Fin 3, embFinalCn n hn x ≠ s := by
        intro x
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
        fin_cases x <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [embFinalCn, f, embInitCn, Fin.ext_iff] <;> omega
      exact ⟨hne q.1, hne q.2⟩
    | succ d ihd =>
      rw [stepFactorsFrom, dif_pos (by omega)]
      intro p hp s hs
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
        have hne : ∀ x : Fin 5, embStepCn n m' (by omega) x ≠ s := by
          intro x
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
          fin_cases x <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [embStepCn, f, embInitCn, Fin.ext_iff] <;> omega
        exact ⟨hne q.1, hne q.2⟩
      · exact ihd (m' + 1) (by omega) (by omega) (by omega) p hp s hs
  have hB_supp : ∀ v ∈ (pairPoly (ZMod 2) (stepFactorsFrom n hn 4 (by omega))).support,
      ∀ s ∈ S, v s = 0 := fun v hv s hs =>
    support_pairPoly_zero _ _ (fun p hp => hB_not 4 (by omega) le_rfl p hp s hs) v hv
  let d := Finsupp.equivFunOnFinite.symm (tgtCn n hn)
  let base0Fun : Fin 15 → ℕ := fun j =>
    match j.val with
    | 0 => 5 | 1 => 5 | 2 => 4 | 3 => 5
    | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 3
    | 10 => 3 | 12 => 2 | 13 => 2 | _ => 0
  let base0 : Fin 15 →₀ ℕ := Finsupp.equivFunOnFinite.symm base0Fun
  let base : Fin (2 * n) →₀ ℕ := Finsupp.mapDomain f base0
  have hbase_apply : ∀ i : Fin (2 * n), base i =
      if i.val = 0 then 5 else if i.val = 1 then 5 else if i.val = 2 then 4
      else if i.val = 3 then 5 else if i.val = n - 2 then 2
      else if n ≤ i.val ∧ i.val ≤ n + 4 then 3
      else if i.val = 2 * n - 1 then 2 else 0 := by
    intro i
    by_cases hex : ∃ j : Fin 15, f j = i
    · obtain ⟨j, rfl⟩ := hex
      rw [Finsupp.mapDomain_apply hfinj]
      change base0Fun j = _
      have hne4 : 4 ≠ 2 * n - 1 := by omega
      have hne5 : 5 ≠ 2 * n - 1 := by omega
      have hnen5 : n + 5 ≠ 2 * n - 1 := by omega
      have hnen1 : n - 1 ≠ 2 * n - 1 := by omega
      fin_cases j <;> simp [base0Fun, f, embInitCn, hne4, hne5, hnen5, hnen1] <;> (repeat split_ifs) <;> omega
    · push Not at hex
      rw [Finsupp.mapDomain_of_notMem_range]
      · have hne : ∀ j : Fin 15, i.val ≠ (f j).val := fun j hv => hex j (Fin.ext hv.symm)
        have h0 := hne 0; have h1 := hne 1; have h2 := hne 2; have h3 := hne 3
        have h6 := hne 6; have h7 := hne 7; have h8 := hne 8; have h9 := hne 9
        have h10 := hne 10; have h12 := hne 12; have h13 := hne 13
        simp only [f, embInitCn] at h0 h1 h2 h3 h6 h7 h8 h9 h10 h12 h13
        split_ifs <;> omega
      · rintro ⟨j, hj⟩; exact hex j hj
  have hbase : base ≤ d := by
    intro i; rw [hbase_apply i]; change _ ≤ tgtCn n hn i; unfold tgtCn
    by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : i.val = 1
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i.val = 2
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2]
          by_cases h3 : i.val = 3
          · rw [if_pos h3, if_pos h3]
          · rw [if_neg h3, if_neg h3]
            by_cases h4 : i.val < n - 1
            · rw [if_pos h4]; split_ifs <;> omega
            · rw [if_neg h4, if_neg (by omega : i.val ≠ n - 2)]
              by_cases h5 : i.val = n - 1
              · rw [if_pos h5, if_neg (by omega), if_neg (by omega)]; omega
              · rw [if_neg h5]
                by_cases h6 : i.val < 2 * n - 1
                · rw [if_pos h6, if_neg (by omega : i.val ≠ 2 * n - 1)]; split_ifs <;> omega
                · rw [if_neg h6, if_neg (by omega), if_pos (by omega)]
  have hd_sub : d - base = Finsupp.equivFunOnFinite.symm (remTgtCn n 4) := by
    ext i; simp only [Finsupp.tsub_apply, hbase_apply i]
    change tgtCn n hn i - _ = remTgtCn n 4 i
    unfold tgtCn remTgtCn
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
        (4 ≤ i.val ∧ i.val < n - 2) ∨ i.val = n - 2 ∨ i.val = n - 1 ∨
        (n ≤ i.val ∧ i.val ≤ n + 4) ∨ (n + 5 ≤ i.val ∧ i.val < 2 * n - 1) ∨
        i.val = 2 * n - 1 := by omega
    rcases hcases with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · simp only [hc, ↓reduceIte, show ¬(0 = n - 2) by omega, show ¬(0 = n - 1) by omega,
        show ¬(4 ≤ 0 ∧ 0 < n - 2) by omega, show ¬(n + 4 + 1 ≤ 0 ∧ 0 < 2 * n - 1) by omega]
    · simp only [hc, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
        show ¬(1 = n - 2) by omega, show ¬(1 = n - 1) by omega,
        show ¬(4 ≤ 1 ∧ 1 < n - 2) by omega, show ¬(n + 4 + 1 ≤ 1 ∧ 1 < 2 * n - 1) by omega]
    · simp only [hc, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show ¬(2 = n - 2) by omega, show ¬(2 = n - 1) by omega,
        show ¬(4 ≤ 2 ∧ 2 < n - 2) by omega, show ¬(n + 4 + 1 ≤ 2 ∧ 2 < 2 * n - 1) by omega]
    · simp only [hc, ↓reduceIte, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        show ¬(3 = n - 2) by omega, show ¬(3 = n - 1) by omega,
        show ¬(4 ≤ 3 ∧ 3 < n - 2) by omega, show ¬(n + 4 + 1 ≤ 3 ∧ 3 < 2 * n - 1) by omega]
    · simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega, show i.val ≠ 3 by omega,
        show i.val < n - 1 by omega, show i.val ≠ n - 2 by omega,
        show ¬(n ≤ i.val ∧ i.val ≤ n + 4) by omega, show i.val ≠ 2 * n - 1 by omega,
        show 4 ≤ i.val ∧ i.val < n - 2 by omega, and_self, ↓reduceIte]
    · simp only [hc, show n - 2 ≠ 0 by omega, show n - 2 ≠ 1 by omega, show n - 2 ≠ 2 by omega, show n - 2 ≠ 3 by omega,
        show n - 2 < n - 1 by omega, show ¬(4 ≤ n - 2 ∧ n - 2 < n - 2) by omega, ↓reduceIte]
    · simp only [hc, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega, show n - 1 ≠ 3 by omega,
        show ¬(n - 1 < n - 1) by omega, show n - 1 ≠ n - 2 by omega,
        show ¬(n ≤ n - 1 ∧ n - 1 ≤ n + 4) by omega, show n - 1 ≠ 2 * n - 1 by omega,
        show ¬(4 ≤ n - 1 ∧ n - 1 < n - 2) by omega, ↓reduceIte]
    · simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega, show i.val ≠ 3 by omega,
        show ¬(i.val < n - 1) by omega, show i.val ≠ n - 1 by omega, show i.val < 2 * n - 1 by omega,
        show i.val ≠ n - 2 by omega, show n ≤ i.val ∧ i.val ≤ n + 4 by omega,
        show ¬(4 ≤ i.val ∧ i.val < n - 2) by omega, show ¬(n + 4 + 1 ≤ i.val) by omega,
        and_self, false_and, ↓reduceIte]
    · simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega, show i.val ≠ 3 by omega,
        show ¬(i.val < n - 1) by omega, show i.val ≠ n - 1 by omega, show i.val < 2 * n - 1 by omega,
        show i.val ≠ n - 2 by omega, show ¬(n ≤ i.val ∧ i.val ≤ n + 4) by omega, show i.val ≠ 2 * n - 1 by omega,
        show ¬(4 ≤ i.val ∧ i.val < n - 2) by omega, show n + 4 + 1 ≤ i.val by omega,
        and_self, ↓reduceIte]
    · simp only [hc, show 2 * n - 1 ≠ 0 by omega, show 2 * n - 1 ≠ 1 by omega, show 2 * n - 1 ≠ 2 by omega, show 2 * n - 1 ≠ 3 by omega,
        show ¬(2 * n - 1 < n - 1) by omega, show 2 * n - 1 ≠ n - 1 by omega, show ¬(2 * n - 1 < 2 * n - 1) by omega,
        show 2 * n - 1 ≠ n - 2 by omega, show ¬(n ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ n + 4) by omega,
        show ¬(4 ≤ 2 * n - 1 ∧ 2 * n - 1 < n - 2) by omega, and_false, ↓reduceIte]
  have hA_eq : ∀ u : Fin (2 * n) →₀ ℕ, u ≤ d → (∀ s ∈ S, u s = d s) →
      (pairPoly (ZMod 2) (pairsInit.map fun p => (f p.1, f p.2))).coeff u =
        (MvPolynomial.monomial (base + Finsupp.single (f 5) 1) (1 : ZMod 2) +
         MvPolynomial.monomial (base + Finsupp.single (f 11) 1) (1 : ZMod 2)).coeff u := by
    intro u hu huS
    have hce := coeff_pairPoly_map_of_eval f hfinj pairsInit pairsInit_ne loInit hiInit hiInit_le
      1240631905069 1249221806893 (by norm_num) (by norm_num) cert_Init_eval u (fun i => by
        have hle : u (f i) ≤ tgtCn n hn (f i) := hu (f i)
        have h5 : tgtCn n hn (f i) ≤ 5 := by unfold tgtCn; split_ifs <;> omega
        fin_cases i
        · have h := huS (f 0) (by simp [S]); change u (f 0) = tgtCn n hn (f 0) at h
          have hv : tgtCn n hn (f 0) = 5 := by simp [f, embInitCn, tgtCn]
          change 5 ≤ u (f 0) ∧ u (f 0) ≤ 5; omega
        · have h := huS (f 1) (by simp [S]); change u (f 1) = tgtCn n hn (f 1) at h
          have hv : tgtCn n hn (f 1) = 5 := by simp [f, embInitCn, tgtCn]
          change 5 ≤ u (f 1) ∧ u (f 1) ≤ 5; omega
        · have h := huS (f 2) (by simp [S]); change u (f 2) = tgtCn n hn (f 2) at h
          have hv : tgtCn n hn (f 2) = 4 := by simp [f, embInitCn, tgtCn]
          change 4 ≤ u (f 2) ∧ u (f 2) ≤ 4; omega
        · have h := huS (f 3) (by simp [S]); change u (f 3) = tgtCn n hn (f 3) at h
          have hv : tgtCn n hn (f 3) = 5 := by simp [f, embInitCn, tgtCn]
          change 5 ≤ u (f 3) ∧ u (f 3) ≤ 5; omega
        · dsimp only [loInit, hiInit] at hle h5 ⊢; omega
        · dsimp only [loInit, hiInit] at hle h5 ⊢; omega
        · have h := huS (f 6) (by simp [S]); change u (f 6) = tgtCn n hn (f 6) at h
          have hv : tgtCn n hn (f 6) = 3 := by unfold tgtCn; split_ifs <;> dsimp only [f, embInitCn] at * <;> omega
          change 3 ≤ u (f 6) ∧ u (f 6) ≤ 3; omega
        · have h := huS (f 7) (by simp [S]); change u (f 7) = tgtCn n hn (f 7) at h
          have hv : tgtCn n hn (f 7) = 3 := by unfold tgtCn; split_ifs <;> dsimp only [f, embInitCn] at * <;> omega
          change 3 ≤ u (f 7) ∧ u (f 7) ≤ 3; omega
        · have h := huS (f 8) (by simp [S]); change u (f 8) = tgtCn n hn (f 8) at h
          have hv : tgtCn n hn (f 8) = 3 := by unfold tgtCn; split_ifs <;> dsimp only [f, embInitCn] at * <;> omega
          change 3 ≤ u (f 8) ∧ u (f 8) ≤ 3; omega
        · have h := huS (f 9) (by simp [S]); change u (f 9) = tgtCn n hn (f 9) at h
          have hv : tgtCn n hn (f 9) = 3 := by unfold tgtCn; split_ifs <;> dsimp only [f, embInitCn] at * <;> omega
          change 3 ≤ u (f 9) ∧ u (f 9) ≤ 3; omega
        · have h := huS (f 10) (by simp [S]); change u (f 10) = tgtCn n hn (f 10) at h
          have hv : tgtCn n hn (f 10) = 3 := by unfold tgtCn; split_ifs <;> dsimp only [f, embInitCn] at * <;> omega
          change 3 ≤ u (f 10) ∧ u (f 10) ≤ 3; omega
        · dsimp only [loInit, hiInit] at hle h5 ⊢; omega
        · dsimp only [loInit, hiInit] at hle h5 ⊢; omega
        · dsimp only [loInit, hiInit] at hle h5 ⊢; omega
        · dsimp only [loInit, hiInit] at hle h5 ⊢; omega)
    have hdec1 : Finsupp.mapDomain f (decode 15 1240631905069) = base + Finsupp.single (f 5) 1 := by
      have h1 : decode 15 1240631905069 = base0 + Finsupp.single 5 1 := by
        ext i; change getExp 1240631905069 i.val = base0Fun i + (Finsupp.single (5 : Fin 15) 1) i
        fin_cases i <;> simp [getExp, base0Fun]
      rw [h1, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    have hdec2 : Finsupp.mapDomain f (decode 15 1249221806893) = base + Finsupp.single (f 11) 1 := by
      have h1 : decode 15 1249221806893 = base0 + Finsupp.single 11 1 := by
        ext i; change getExp 1249221806893 i.val = base0Fun i + (Finsupp.single (11 : Fin 15) 1) i
        fin_cases i <;> simp [getExp, base0Fun]
      rw [h1, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [hce, hdec1, hdec2]
  rw [coeff_mul_reduce _ _ S d base (f 5) (f 11) hB_supp hbase hA_eq, hd_sub]
  have hf5 : f 5 = ⟨4 + 1, by omega⟩ := rfl
  have hf11 : f 11 = ⟨n + 4 + 1, by omega⟩ := Fin.ext (by simp [f, embInitCn])
  rw [hf5, hf11, tang_bi_rem_coeff n hn (n - 6) 4 le_rfl (by omega) (by omega)]
  exact one_ne_zero

private lemma stepFactorsFrom_length (n : ℕ) (hn : 8 ≤ n) :
    ∀ (t m : ℕ) (hm : m ≤ n - 2), n - 2 - m = t →
      (stepFactorsFrom n hn m hm).length = 7 * t + 3 := by
  intro t
  induction t with
  | zero =>
    intro m hm ht
    rw [stepFactorsFrom, dif_neg (by omega)]
    simp [pairsFinal3]
  | succ t ih =>
    intro m hm ht
    rw [stepFactorsFrom, dif_pos (by omega), List.length_append, List.length_map,
      ih (m + 1) (by omega) (by omega)]
    simp [pairsStep7]; omega

private lemma mem_stepFactorsFrom_of_k (n : ℕ) (hn : 8 ≤ n) :
    ∀ (t m k : ℕ) (hm : m ≤ n - 2), m ≤ k → (hk : k < n - 2) → n - 2 - m = t →
      ∀ q ∈ pairsStep7, (embStepCn n k (by omega) q.1, embStepCn n k (by omega) q.2) ∈
        stepFactorsFrom n hn m hm := by
  intro t
  induction t with
  | zero => intro m k hm hmk hk ht; omega
  | succ t ih =>
    intro m k hm hmk hk ht q hq
    rw [stepFactorsFrom, dif_pos (by omega), List.mem_append]
    by_cases hkm : k = m
    · subst hkm; left; exact List.mem_map.mpr ⟨q, hq, rfl⟩
    · right; exact ih (m + 1) k (by omega) (by omega) hk (by omega) q hq

private lemma mem_stepFactorsFrom_final (n : ℕ) (hn : 8 ≤ n) :
    ∀ (t m : ℕ) (hm : m ≤ n - 2), n - 2 - m = t →
      ∀ q ∈ pairsFinal3, (embFinalCn n hn q.1, embFinalCn n hn q.2) ∈
        stepFactorsFrom n hn m hm := by
  intro t
  induction t with
  | zero =>
    intro m hm ht q hq
    rw [stepFactorsFrom, dif_neg (by omega)]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  | succ t ih =>
    intro m hm ht q hq
    rw [stepFactorsFrom, dif_pos (by omega), List.mem_append]
    right; exact ih (m + 1) (by omega) (by omega) q hq

lemma MinCounterex.no_shortest_Cge8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {n : ℕ} (hn8 : 8 ≤ n) {v : Fin n → V} (hcyc : IsCycle G v)
    (hmin : ∀ m (u : Fin m → V), IsCycle G u → n ≤ m) : False := by
  obtain ⟨w, hw_adj, hw_all, hw_off, hw_inj, hw_nadj⟩ := shortest_cycle_w_props hG (by omega) hcyc hmin
  let U : Finset V := Finset.univ.image v
  let es : Fin (2 * n) → Sym2 V := cyclePlusEdges (by omega) v w
  have hlen : (pairsCn n hn8).length = ∑ i, tgtCn n hn8 i := by
    have hL : (pairsCn n hn8).length = 7 * n := by
      simp only [pairsCn, List.length_append, List.length_map,
        stepFactorsFrom_length n hn8 (n - 6) 4 (by omega) (by omega)]
      have : pairsInit.length = 39 := rfl
      omega
    have hR : ∑ i : Fin (2 * n), tgtCn n hn8 i = 7 * n := by
      let g : ℕ → ℕ := fun k =>
        if k = 0 then 5 else if k = 1 then 5 else if k = 2 then 4 else if k = 3 then 5
        else if k < n - 1 then 4 else if k = n - 1 then 2 else if k < 2 * n - 1 then 3 else 2
      have hsum : ∑ i : Fin (2 * n), tgtCn n hn8 i = ∑ k ∈ Finset.range (2 * n), g k := by
        unfold tgtCn; exact Fin.sum_univ_eq_sum_range g (2 * n)
      rw [hsum, show 2 * n = (((4 + (n - 5)) + 1) + (n - 1)) + 1 by omega]
      rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
      have hb0 : ∑ k ∈ Finset.range 4, g k = 19 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, g]; norm_num
      have hb1 : ∑ k ∈ Finset.range (n - 5), g (4 + k) = 4 * (n - 5) := by
        have hc : ∀ k ∈ Finset.range (n - 5), g (4 + k) = 4 := fun k hk => by
          rw [Finset.mem_range] at hk; dsimp only [g]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_pos (by omega)]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      have hb2 : ∑ k ∈ Finset.range 1, g (4 + (n - 5) + k) = 2 := by
        rw [Finset.sum_range_one]; dsimp only [g]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
      have hb3 : ∑ k ∈ Finset.range (n - 1), g (4 + (n - 5) + 1 + k) = 3 * (n - 1) := by
        have hc : ∀ k ∈ Finset.range (n - 1), g (4 + (n - 5) + 1 + k) = 3 := fun k hk => by
          rw [Finset.mem_range] at hk; dsimp only [g]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      have hb4 : ∑ k ∈ Finset.range 1, g (4 + (n - 5) + 1 + (n - 1) + k) = 2 := by
        rw [Finset.sum_range_one]; dsimp only [g]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hb0, hb1, hb2, hb3, hb4]; omega
    omega
  refine hG.elim_by_cn U (Finset.mem_image_of_mem v (Finset.mem_univ ⟨0, by omega⟩)) (hcyc.2.2 ⟨0, by omega⟩)
    es (cyclePlusEdges_cover (n := n) (by omega) hw_all) (pairsCn n hn8) (tgtCn n hn8)
    hlen (tang_bi_coeff_ne_zero n hn8) ?_ ?_
  · intro φ k
    have ⟨hbe, hbf⟩ := shortest_cycle_avail_bounds hG (by omega) hcyc hw_adj hw_all hw_off hw_inj φ
    by_cases hk : k.val < n
    · have h1 := hbe ⟨k.val, hk⟩
      have heq : es k = s(v ⟨k.val, hk⟩, v (succFin (by omega) ⟨k.val, hk⟩)) := by
        simp [es, cyclePlusEdges, dif_pos hk]
      have hle : tgtCn n hn8 k ≤ 5 := by unfold tgtCn; split_ifs <;> omega
      dsimp only [U]; rw [heq]; omega
    · have h1 := hbf ⟨k.val - n, by omega⟩
      have heq : es k = s(v ⟨k.val - n, by omega⟩, w ⟨k.val - n, by omega⟩) := by
        simp [es, cyclePlusEdges, dif_neg hk]
      have hle : tgtCn n hn8 k ≤ 3 := by unfold tgtCn; split_ifs <;> omega
      dsimp only [U]; rw [heq]; omega
  · -- Seeing pairs membership in pairsCn n hn8
    intro p q hne hsee
    have hpq : p ≠ q := fun h => hne (congrArg es h)
    have hmemInit : ∀ a b : Fin 15, ((a, b) ∈ pairsInit ∨ (b, a) ∈ pairsInit) →
        (embInitCn n hn8 a, embInitCn n hn8 b) ∈ pairsCn n hn8 ∨
        (embInitCn n hn8 b, embInitCn n hn8 a) ∈ pairsCn n hn8 := by
      intro a b h
      rcases h with h | h
      · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨(a, b), h, rfl⟩))
      · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨(b, a), h, rfl⟩))
    have hmemStep : ∀ (k : ℕ) (hk4 : 4 ≤ k) (hkn : k < n - 2) (a b : Fin 5),
        ((a, b) ∈ pairsStep7 ∨ (b, a) ∈ pairsStep7) →
        (embStepCn n k (by omega) a, embStepCn n k (by omega) b) ∈ pairsCn n hn8 ∨
        (embStepCn n k (by omega) b, embStepCn n k (by omega) a) ∈ pairsCn n hn8 := by
      intro k hk4 hkn a b h
      rcases h with h | h
      · exact Or.inl (List.mem_append_right _ (mem_stepFactorsFrom_of_k n hn8 (n - 6) 4 k (by omega) hk4 hkn (by omega) (a, b) h))
      · exact Or.inr (List.mem_append_right _ (mem_stepFactorsFrom_of_k n hn8 (n - 6) 4 k (by omega) hk4 hkn (by omega) (b, a) h))
    have hmemFin : ∀ a b : Fin 3, ((a, b) ∈ pairsFinal3 ∨ (b, a) ∈ pairsFinal3) →
        (embFinalCn n hn8 a, embFinalCn n hn8 b) ∈ pairsCn n hn8 ∨
        (embFinalCn n hn8 b, embFinalCn n hn8 a) ∈ pairsCn n hn8 := by
      intro a b h
      rcases h with h | h
      · exact Or.inl (List.mem_append_right _ (mem_stepFactorsFrom_final n hn8 (n - 6) 4 (by omega) (by omega) (a, b) h))
      · exact Or.inr (List.mem_append_right _ (mem_stepFactorsFrom_final n hn8 (n - 6) 4 (by omega) (by omega) (b, a) h))
    -- Helper: (x_i, x_{i+d}) for d ∈ {1, 2}
    have hxx : ∀ (i : ℕ) (hi : i < n) (d : ℕ) (hd : d = 1 ∨ d = 2),
        (⟨i, by omega⟩, ⟨(i + d) % n, by have := Nat.mod_lt (i + d) (show 0 < n by omega); omega⟩) ∈ pairsCn n hn8 ∨
        (⟨(i + d) % n, by have := Nat.mod_lt (i + d) (show 0 < n by omega); omega⟩, ⟨i, by omega⟩) ∈ pairsCn n hn8 := by
      intro i hi d hd
      by_cases hi0 : i ≤ 3
      · have hmod : (i + d) % n = i + d := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rcases hd with rfl | rfl <;> interval_cases i
        · exact hmemInit 0 1 (by decide)
        · exact hmemInit 1 2 (by decide)
        · exact hmemInit 2 3 (by decide)
        · exact hmemInit 3 4 (by decide)
        · exact hmemInit 0 2 (by decide)
        · exact hmemInit 1 3 (by decide)
        · exact hmemInit 2 4 (by decide)
        · exact hmemInit 3 5 (by decide)
      · by_cases hik : i < n - 2
        · have hmod : (i + d) % n = i + d := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          rcases hd with rfl | rfl
          · exact hmemStep i (by omega) hik 0 2 (by decide)
          · exact hmemStep i (by omega) hik 0 3 (by decide)
        · by_cases hi2 : i = n - 2
          · subst hi2
            rcases hd with rfl | rfl
            · have hmod : (n - 2 + 1) % n = n - 1 := by
                rw [show n - 2 + 1 = n - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hmod]; exact hmemFin 0 2 (by decide)
            · have hmod : (n - 2 + 2) % n = 0 := by
                rw [show n - 2 + 2 = n by omega, Nat.mod_self]
              simp only [hmod]
              simpa [embInitCn] using hmemInit 12 0 (by decide)
          · have hi1 : i = n - 1 := by omega
            subst hi1
            rcases hd with rfl | rfl
            · have hmod : (n - 1 + 1) % n = 0 := by
                rw [show n - 1 + 1 = n by omega, Nat.mod_self]
              simp only [hmod]; exact hmemInit 14 0 (by decide)
            · have hmod : (n - 1 + 2) % n = 1 := by
                rw [show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              simp only [hmod]; exact hmemInit 14 1 (by decide)
    -- Helper: (x_i, y_j) where j = (i + d) % n, d ∈ {0, 1, 2, n - 1}
    have hxy : ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
        ((j + n - i) % n ≤ 2 ∨ (j + n - i) % n = n - 1) →
        (⟨i, by omega⟩, ⟨n + j, by omega⟩) ∈ pairsCn n hn8 ∨
        (⟨n + j, by omega⟩, ⟨i, by omega⟩) ∈ pairsCn n hn8 := by
      intro i j hi hj hcond
      have hdiff : (j + n - i) % n = if i ≤ j then j - i else j + n - i := by
        split_ifs with h
        · have : j + n - i = (j - i) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hdiff] at hcond
      have h4 : i = j ∨ (i + 1 < n ∧ j = i + 1) ∨ (i = n - 1 ∧ j = 0) ∨
          (i + 2 < n ∧ j = i + 2) ∨ (i = n - 2 ∧ j = 0) ∨ (i = n - 1 ∧ j = 1) ∨
          (j + 1 < n ∧ i = j + 1) ∨ (j = n - 1 ∧ i = 0) := by
        split_ifs at hcond <;> omega
      rcases h4 with rfl | ⟨hlt, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlt, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlt, rfl⟩ | ⟨rfl, rfl⟩
      · -- i = j
        by_cases h0 : i ≤ 4
        · interval_cases i
          · exact hmemInit 0 6 (by decide)
          · exact hmemInit 1 7 (by decide)
          · exact hmemInit 2 8 (by decide)
          · exact hmemInit 3 9 (by decide)
          · exact hmemInit 4 10 (by decide)
        · by_cases hlt : i < n - 1
          · simpa [embStepCn, Nat.add_assoc, (by omega : i - 1 + 1 = i)] using
              hmemStep (i - 1) (by omega) (by omega) 2 1 (by decide)
          · have hi1 : i = n - 1 := by omega
            subst hi1
            have h2n : n + (n - 1) = 2 * n - 1 := by omega
            simpa [embFinalCn, h2n] using hmemFin 2 1 (by decide)
      · -- j = i + 1, i + 1 < n
        by_cases h0 : i ≤ 3
        · interval_cases i
          · exact hmemInit 0 7 (by decide)
          · exact hmemInit 1 8 (by decide)
          · exact hmemInit 2 9 (by decide)
          · exact hmemInit 3 10 (by decide)
        · by_cases hlt2 : i < n - 2
          · exact hmemStep i (by omega) hlt2 0 1 (by decide)
          · have hi2 : i = n - 2 := by omega
            subst hi2
            have h2n : n + (n - 2 + 1) = 2 * n - 1 := by omega
            simpa [embFinalCn, h2n] using hmemFin 0 1 (by decide)
      · -- i = n - 1, j = 0
        simpa [embInitCn] using hmemInit 14 6 (by decide)
      · -- j = i + 2, i + 2 < n
        by_cases h0 : i ≤ 3
        · interval_cases i
          · exact hmemInit 0 8 (by decide)
          · exact hmemInit 1 9 (by decide)
          · exact hmemInit 2 10 (by decide)
          · exact hmemInit 3 11 (by decide)
        · exact hmemStep i (by omega) (by omega) 0 4 (by decide)
      · -- i = n - 2, j = 0
        simpa [embInitCn] using hmemInit 12 6 (by decide)
      · -- i = n - 1, j = 1
        simpa [embInitCn] using hmemInit 14 7 (by decide)
      · -- i = j + 1, j + 1 < n
        by_cases h0 : j ≤ 4
        · interval_cases j
          · exact hmemInit 1 6 (by decide)
          · exact hmemInit 2 7 (by decide)
          · exact hmemInit 3 8 (by decide)
          · exact hmemInit 4 9 (by decide)
          · exact hmemInit 5 10 (by decide)
        · by_cases hlt2 : j < n - 1
          · have h1 : j - 1 + 2 = j + 1 := by omega
            have h2 : n + (j - 1) + 1 = n + j := by omega
            simpa [embStepCn, h1, h2] using hmemStep (j - 1) (by omega) (by omega) 3 1 (by decide)
          · omega
      · -- j = n - 1, i = 0
        have h2n : n + (n - 1) = 2 * n - 1 := by omega
        simpa [embInitCn, h2n] using hmemInit 0 13 (by decide)
    -- Helper: (y_i, y_{(i+1)%n})
    have hyy : ∀ (i : ℕ) (hi : i < n),
        (⟨n + i, by omega⟩, ⟨n + (i + 1) % n, by have := Nat.mod_lt (i + 1) (show 0 < n by omega); omega⟩) ∈ pairsCn n hn8 ∨
        (⟨n + (i + 1) % n, by have := Nat.mod_lt (i + 1) (show 0 < n by omega); omega⟩, ⟨n + i, by omega⟩) ∈ pairsCn n hn8 := by
      intro i hi
      by_cases h0 : i ≤ 4
      · have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        interval_cases i
        · exact hmemInit 6 7 (by decide)
        · exact hmemInit 7 8 (by decide)
        · exact hmemInit 8 9 (by decide)
        · exact hmemInit 9 10 (by decide)
        · exact hmemInit 10 11 (by decide)
      · by_cases hlt : i + 1 < n
        · simp only [Nat.mod_eq_of_lt hlt]
          have h1 : n + (i - 1) + 1 = n + i := by omega
          have h2 : n + (i - 1) + 2 = n + (i + 1) := by omega
          simpa [embStepCn, h1, h2] using hmemStep (i - 1) (by omega) (by omega) 1 4 (by decide)
        · have hi1 : i = n - 1 := by omega
          subst hi1
          have hmod : (n - 1 + 1) % n = 0 := by
            rw [show n - 1 + 1 = n by omega, Nat.mod_self]
          simp only [hmod]
          have h2n : n + (n - 1) = 2 * n - 1 := by omega
          simpa [embInitCn, h2n] using hmemInit 13 6 (by decide)
    -- Now dispatch from cyclePlusEdges_sees_cond!
    rcases cyclePlusEdges_sees_cond (by omega) hcyc hw_all hw_off hw_inj hsee with h | h | h | h
    · rcases h with ⟨hp, hq, hcd⟩
      have hpq_val : p.val ≠ q.val := fun heq => hpq (Fin.ext heq)
      have hdiff : (q.val + n - p.val) % n = if p.val ≤ q.val then q.val - p.val else q.val + n - p.val := by
        split_ifs with h1
        · have : q.val + n - p.val = (q.val - p.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      unfold cdist at hcd; dsimp only at hcd; rw [hdiff] at hcd
      have hor : q.val = (p.val + 1) % n ∨ q.val = (p.val + 2) % n ∨
                 p.val = (q.val + 1) % n ∨ p.val = (q.val + 2) % n := by
        have hm : ∀ a d, a < n → (d = 1 ∨ d = 2) → (a + d) % n = if a + d < n then a + d else a + d - n := by
          intro a d ha hd; split_ifs with h1
          · exact Nat.mod_eq_of_lt h1
          · have heq : a + d = (a + d - n) + n := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hm p.val 1 hp (Or.inl rfl), hm p.val 2 hp (Or.inr rfl),
            hm q.val 1 hq (Or.inl rfl), hm q.val 2 hq (Or.inr rfl)]
        split_ifs at hcd ⊢ <;> omega
      rcases hor with h1 | h1 | h1 | h1
      · have hp' : (⟨p.val, by omega⟩ : Fin (2 * n)) = p := Fin.ext rfl
        have hq' : (⟨(p.val + 1) % n, by have := Nat.mod_lt (p.val + 1) (show 0 < n by omega); omega⟩ : Fin (2 * n)) = q := Fin.ext (by dsimp; omega)
        simpa [hp', hq'] using hxx p.val hp 1 (Or.inl rfl)
      · have hp' : (⟨p.val, by omega⟩ : Fin (2 * n)) = p := Fin.ext rfl
        have hq' : (⟨(p.val + 2) % n, by have := Nat.mod_lt (p.val + 2) (show 0 < n by omega); omega⟩ : Fin (2 * n)) = q := Fin.ext (by dsimp; omega)
        simpa [hp', hq'] using hxx p.val hp 2 (Or.inr rfl)
      · have hq' : (⟨q.val, by omega⟩ : Fin (2 * n)) = q := Fin.ext rfl
        have hp' : (⟨(q.val + 1) % n, by have := Nat.mod_lt (q.val + 1) (show 0 < n by omega); omega⟩ : Fin (2 * n)) = p := Fin.ext (by dsimp; omega)
        rw [or_comm]; simpa [hp', hq'] using hxx q.val hq 1 (Or.inl rfl)
      · have hq' : (⟨q.val, by omega⟩ : Fin (2 * n)) = q := Fin.ext rfl
        have hp' : (⟨(q.val + 2) % n, by have := Nat.mod_lt (q.val + 2) (show 0 < n by omega); omega⟩ : Fin (2 * n)) = p := Fin.ext (by dsimp; omega)
        rw [or_comm]; simpa [hp', hq'] using hxx q.val hq 2 (Or.inr rfl)
    · rcases h with ⟨hp, hq, hcond⟩
      have h1 := hxy p.val (q.val - n) hp (by omega) hcond
      have hp' : (⟨p.val, by omega⟩ : Fin (2 * n)) = p := Fin.ext rfl
      have hqeq : (⟨n + (q.val - n), by omega⟩ : Fin (2 * n)) = q := Fin.ext (by dsimp; omega)
      simpa [hp', hqeq] using h1
    · rcases h with ⟨hp, hq, hcond⟩
      have h1 := hxy q.val (p.val - n) hq (by omega) hcond
      have hq' : (⟨q.val, by omega⟩ : Fin (2 * n)) = q := Fin.ext rfl
      have hpeq : (⟨n + (p.val - n), by omega⟩ : Fin (2 * n)) = p := Fin.ext (by dsimp; omega)
      rw [or_comm]; simpa [hq', hpeq] using h1
    · rcases h with ⟨hp, hq, hcond⟩
      rcases hcond with hcd | hadj
      · have hpq_val : p.val - n ≠ q.val - n := fun heq => hpq (Fin.ext (by omega))
        have hdiff : (q.val - n + n - (p.val - n)) % n =
            if p.val - n ≤ q.val - n then q.val - n - (p.val - n) else q.val - n + n - (p.val - n) := by
          split_ifs with h1
          · have : q.val - n + n - (p.val - n) = (q.val - n - (p.val - n)) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        unfold cdist at hcd; dsimp only at hcd; rw [hdiff] at hcd
        have hor : q.val - n = (p.val - n + 1) % n ∨ p.val - n = (q.val - n + 1) % n := by
          have hm : ∀ a < n, (a + 1) % n = if a + 1 < n then a + 1 else 0 := by
            intro a ha; split_ifs with h1
            · exact Nat.mod_eq_of_lt h1
            · have heq : a + 1 = n := by omega
              rw [heq, Nat.mod_self]
          rw [hm (p.val - n) (by omega), hm (q.val - n) (by omega)]
          split_ifs at hcd ⊢ <;> omega
        rcases hor with h1 | h1
        · have hp' : (⟨n + (p.val - n), by omega⟩ : Fin (2 * n)) = p := Fin.ext (by dsimp; omega)
          have hq' : (⟨n + (p.val - n + 1) % n, by have := Nat.mod_lt (p.val - n + 1) (show 0 < n by omega); omega⟩ : Fin (2 * n)) = q := Fin.ext (by dsimp; omega)
          simpa [hp', hq'] using hyy (p.val - n) (by omega)
        · have hq' : (⟨n + (q.val - n), by omega⟩ : Fin (2 * n)) = q := Fin.ext (by dsimp; omega)
          have hp' : (⟨n + (q.val - n + 1) % n, by have := Nat.mod_lt (q.val - n + 1) (show 0 < n by omega); omega⟩ : Fin (2 * n)) = p := Fin.ext (by dsimp; omega)
          rw [or_comm]; simpa [hp', hq'] using hyy (q.val - n) (by omega)
      · exfalso
        have := hw_nadj ⟨p.val - n, by omega⟩ ⟨q.val - n, by omega⟩ hadj
        unfold cdist at this; dsimp only at this
        have hlt := Nat.mod_lt (q.val - n + n - (p.val - n)) (by omega : 0 < n)
        omega

end ShortestCycleAndSteps45

section Step3C4

private lemma pairsC4D_complete : ∀ i j : Fin 8, i ≠ j →
    ¬ (i = 4 ∧ j = 6) → ¬ (i = 6 ∧ j = 4) →
    ¬ (i = 5 ∧ j = 7) → ¬ (i = 7 ∧ j = 5) →
    (i, j) ∈ pairsC4D ∨ (j, i) ∈ pairsC4D := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [pairsC4D]

private def f2Color (p : Fin 12) : Fin 10 :=
  match p.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 2 | _ => 0

private lemma f2_eq_pairs : ∀ p q : Fin 12, p ≠ q → f2Color p = f2Color q →
    (p = 0 ∧ q = 11) ∨ (p = 11 ∧ q = 0) ∨ (p = 2 ∧ q = 10) ∨ (p = 10 ∧ q = 2) := by decide

private lemma hall4_fin4 : ∀ a b c1 c2 j : Fin 4,
    (a.val + b.val) % 2 = 0 → a ≠ b →
    (a.val + c1.val) % 2 = 1 → (a.val + c2.val) % 2 = 1 → c1 ≠ c2 →
    j = a ∨ j = b ∨ j = c1 ∨ j = c2 := by decide

open Classical

/-! ### Part 3F: Reusable Hall, Outer-Edge, and `forbidAt` Helpers for `C_4` -/

private lemma card_erase_ge {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.card - 1 ≤ (s.erase a).card := by
  by_cases h : a ∈ s
  · rw [Finset.card_erase_of_mem h]
  · rw [Finset.erase_eq_of_notMem h]; omega

private lemma card_sdiff_ge {α : Type*} [DecidableEq α] (s t : Finset α) :
    s.card - t.card ≤ (s \ t).card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 : (s ∩ t).card ≤ t.card := Finset.card_le_card Finset.inter_subset_right
  omega

private lemma hall_bad_not_le {m : ℕ} {S : Fin m → Finset (Fin 10)}
    {I : Finset (Fin m)} (hbad : (I.biUnion S).card < I.card)
    {T : Finset (Fin m)} {k : ℕ} (hbd : ∀ i, i ∉ T → k ≤ (S i).card)
    (hlt : T.card < I.card) : k < I.card := by
  by_contra hle; push Not at hle
  have hex : ∃ i ∈ I, i ∉ T := by
    by_contra hall; push Not at hall
    exact absurd (Finset.card_le_card hall) (by omega)
  obtain ⟨i, hi, hiT⟩ := hex
  have := Finset.card_le_card (Finset.subset_biUnion_of_mem S hi)
  have := hbd i hiT
  omega

private lemma hall_subtype_or_bad {m : ℕ} (P : Fin m → Prop) (S : Fin m → Finset (Fin 10)) :
    (∃ f : {i : Fin m // P i} → Fin 10, Function.Injective f ∧ ∀ i, f i ∈ S i.1) ∨
    (∃ I : Finset {i : Fin m // P i}, (I.biUnion (fun x => S x.1)).card < I.card) := by
  by_cases h : ∀ I : Finset {i : Fin m // P i}, I.card ≤ (I.biUnion (fun x => S x.1)).card
  · left
    obtain ⟨f, hinj, hmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : {i : Fin m // P i} => S x.1)).mp h
    exact ⟨f, hinj, hmem⟩
  · right; push Not at h; exact h

private lemma hall_subtype_bad_not_le {m : ℕ} {P : Fin m → Prop} (S : Fin m → Finset (Fin 10))
    {I : Finset {i : Fin m // P i}} (hbad : (I.biUnion (fun x => S x.1)).card < I.card)
    {T : Finset (Fin m)} {k : ℕ} (hbd : ∀ i : Fin m, P i → i ∉ T → k ≤ (S i).card)
    (hlt : T.card < I.card) : k < I.card := by
  by_contra hle; push Not at hle
  have hex : ∃ x ∈ I, x.1 ∉ T := by
    by_contra hall; push Not at hall
    have hsub : I.image Subtype.val ⊆ T := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hall x hx
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective I Subtype.val_injective] at h1
    omega
  obtain ⟨x, hx, hxT⟩ := hex
  have := Finset.card_le_card (Finset.subset_biUnion_of_mem (fun z : {i : Fin m // P i} => S z.1) hx)
  have := hbd x.1 x.2 hxT
  omega

private lemma hall_subtype_pair_inter {m : ℕ} {P : Fin m → Prop} (S : Fin m → Finset (Fin 10))
    {I : Finset {i : Fin m // P i}} (hI : (I.biUnion (fun x => S x.1)).card < I.card)
    {u v : {i : Fin m // P i}} (hu : u ∈ I) (hv : v ∈ I) (hsum : I.card ≤ (S u.1).card + (S v.1).card) :
    (S u.1 ∩ S v.1).Nonempty := by
  have hsub : S u.1 ∪ S v.1 ⊆ I.biUnion (fun x => S x.1) := by
    intro x hx; rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact Finset.mem_biUnion.mpr ⟨u, hu, hx⟩
    · exact Finset.mem_biUnion.mpr ⟨v, hv, hx⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_add_card_inter (S u.1) (S v.1)
  exact Finset.card_pos.mp (by omega)

private lemma card_subtype_le_compl {m : ℕ} {P : Fin m → Prop}
    (I : Finset {i : Fin m // P i}) (E : Finset (Fin m))
    (hE : ∀ i : Fin m, P i → i ∉ E) : I.card ≤ m - E.card := by
  have hsub : I.image Subtype.val ⊆ Finset.univ \ E := by
    intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hE x.1 x.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective I Subtype.val_injective, Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin] at h1
  exact h1

private lemma mem_subtype_of_card_eq {m : ℕ} {P : Fin m → Prop}
    {I : Finset {i : Fin m // P i}} {E : Finset (Fin m)}
    (hE : ∀ i : Fin m, P i → i ∉ E) (hcard : I.card = m - E.card)
    (x : {i : Fin m // P i}) : x ∈ I := by
  by_contra hnot
  have hsub : (insert x I).image Subtype.val ⊆ Finset.univ \ E := by
    intro y hy; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hE z.1 z.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_insert_of_notMem hnot,
    Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ,
    Fintype.card_fin] at h1
  omega

private lemma color_with_one_pair {m : ℕ} {S : Fin m → Finset (Fin 10)}
    {u v : Fin m} {α : Fin 10} (hαu : α ∈ S u) (hαv : α ∈ S v)
    (f : {i : Fin m // i ≠ u ∧ i ≠ v} → Fin 10)
    (hfinj : Function.Injective f) (hfmem : ∀ i, f i ∈ (S i.1).erase α) :
    ∃ a : Fin m → Fin 10, (∀ i, a i ∈ S i) ∧
      ∀ i j, i ≠ j → a i = a j → (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  let a : Fin m → Fin 10 := fun i =>
    if h : i = u ∨ i = v then α else f ⟨i, by push Not at h; exact h⟩
  refine ⟨a, fun i => ?_, fun i j hij haeq => ?_⟩
  · dsimp only [a]; split_ifs with h
    · rcases h with rfl | rfl <;> assumption
    · exact Finset.mem_of_mem_erase (hfmem _)
  · dsimp only [a] at haeq
    by_cases hi : i = u ∨ i = v <;> by_cases hj : j = u ∨ j = v
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hij
    · rw [dif_pos hi, dif_neg hj] at haeq
      exact absurd haeq.symm (Finset.mem_erase.mp (hfmem _)).1
    · rw [dif_neg hi, dif_pos hj] at haeq
      exact absurd haeq (Finset.mem_erase.mp (hfmem _)).1
    · rw [dif_neg hi, dif_neg hj] at haeq
      exact absurd (congrArg Subtype.val (hfinj haeq)) hij

private lemma color_with_two_pairs {m : ℕ} {S : Fin m → Finset (Fin 10)}
    {u1 v1 u2 v2 : Fin m} {α1 α2 : Fin 10}
    (hα1u : α1 ∈ S u1) (hα1v : α1 ∈ S v1)
    (hα2u : α2 ∈ (S u2).erase α1) (hα2v : α2 ∈ (S v2).erase α1)
    (f : {i : Fin m // i ≠ u1 ∧ i ≠ v1 ∧ i ≠ u2 ∧ i ≠ v2} → Fin 10)
    (hfinj : Function.Injective f) (hfmem : ∀ i, f i ∈ ((S i.1).erase α1).erase α2) :
    ∃ a : Fin m → Fin 10, (∀ i, a i ∈ S i) ∧
      ∀ i j, i ≠ j → a i = a j →
        (i = u1 ∧ j = v1) ∨ (i = v1 ∧ j = u1) ∨ (i = u2 ∧ j = v2) ∨ (i = v2 ∧ j = u2) := by
  have h12 : α2 ≠ α1 := (Finset.mem_erase.mp hα2u).1
  let a : Fin m → Fin 10 := fun i =>
    if h1 : i = u1 ∨ i = v1 then α1
    else if h2 : i = u2 ∨ i = v2 then α2
    else f ⟨i, by push Not at h1 h2; exact ⟨h1.1, h1.2, h2.1, h2.2⟩⟩
  refine ⟨a, fun i => ?_, fun i j hij haeq => ?_⟩
  · dsimp only [a]
    by_cases h1 : i = u1 ∨ i = v1
    · rw [dif_pos h1]; rcases h1 with rfl | rfl <;> assumption
    · rw [dif_neg h1]
      by_cases h2 : i = u2 ∨ i = v2
      · rw [dif_pos h2]
        rcases h2 with rfl | rfl
        · exact Finset.mem_of_mem_erase hα2u
        · exact Finset.mem_of_mem_erase hα2v
      · rw [dif_neg h2]
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hfmem _))
  · dsimp only [a] at haeq
    by_cases hi1 : i = u1 ∨ i = v1
    · rw [dif_pos hi1] at haeq
      by_cases hj1 : j = u1 ∨ j = v1
      · rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl
        · exact absurd rfl hij
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd rfl hij
      · rw [dif_neg hj1] at haeq
        by_cases hj2 : j = u2 ∨ j = v2
        · rw [dif_pos hj2] at haeq; exact absurd haeq.symm h12
        · rw [dif_neg hj2] at haeq
          exact absurd haeq.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hfmem _))).1
    · rw [dif_neg hi1] at haeq
      by_cases hi2 : i = u2 ∨ i = v2
      · rw [dif_pos hi2] at haeq
        by_cases hj1 : j = u1 ∨ j = v1
        · rw [dif_pos hj1] at haeq; exact absurd haeq h12
        · rw [dif_neg hj1] at haeq
          by_cases hj2 : j = u2 ∨ j = v2
          · rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
            · exact absurd rfl hij
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
            · exact absurd rfl hij
          · rw [dif_neg hj2] at haeq
            exact absurd haeq.symm (Finset.mem_erase.mp (hfmem _)).1
      · rw [dif_neg hi2] at haeq
        by_cases hj1 : j = u1 ∨ j = v1
        · rw [dif_pos hj1] at haeq
          exact absurd haeq (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hfmem _))).1
        · rw [dif_neg hj1] at haeq
          by_cases hj2 : j = u2 ∨ j = v2
          · rw [dif_pos hj2] at haeq
            exact absurd haeq (Finset.mem_erase.mp (hfmem _)).1
          · rw [dif_neg hj2] at haeq
            exact absurd (congrArg Subtype.val (hfinj haeq)) hij

private lemma not_sees_mk {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : a ≠ c ∧ ¬ G.Adj a c) (h2 : a ≠ d ∧ ¬ G.Adj a d)
    (h3 : b ≠ c ∧ ¬ G.Adj b c) (h4 : b ≠ d ∧ ¬ G.Adj b d) :
    ¬ sees G s(a, b) s(c, d) := by
  rintro ⟨x, hx, y, hy, hxy⟩
  simp only [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rcases hxy with h | h; exact h1.1 h; exact h1.2 h
  · rcases hxy with h | h; exact h2.1 h; exact h2.2 h
  · rcases hxy with h | h; exact h3.1 h; exact h3.2 h
  · rcases hxy with h | h; exact h4.1 h; exact h4.2 h

private lemma card_seeing_pendant_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (U : Finset V) (u w : V) (hu : u ∈ U) (hw : w ∉ U)
    (hother : ∀ z, G.Adj u z → z ≠ w → z ∈ U) {d : ℕ}
    (hdeg : (deleteVerts G U).degree w ≤ d) :
    ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, w) f)).card ≤ 3 * d := by
  have h1 := card_seeing_pendant G U u w hu hw hother
  have hsum : ∑ z ∈ (deleteVerts G U).neighborFinset w, ((deleteVerts G U).degree z - 1) ≤
      2 * (deleteVerts G U).degree w := by
    calc ∑ z ∈ (deleteVerts G U).neighborFinset w, ((deleteVerts G U).degree z - 1)
        ≤ ∑ _ ∈ (deleteVerts G U).neighborFinset w, 2 := by
          refine Finset.sum_le_sum fun z _ => ?_
          have := (deleteVerts_degree_le G U z).trans ((G.degree_le_maxDegree z).trans hG.maxDeg_le)
          omega
      _ = 2 * (deleteVerts G U).degree w := by
          rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
  omega

private lemma avail_pendant_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (U : Finset V) (φ : (deleteVerts G U).edgeSet → Fin 10)
    (u w : V) (hu : u ∈ U) (hw : w ∉ U)
    (hother : ∀ z, G.Adj u z → z ≠ w → z ∈ U) {d : ℕ}
    (hdeg : (deleteVerts G U).degree w ≤ d) :
    10 - 3 * d ≤ (avail G U φ s(u, w)).card :=
  card_avail_ge G U φ s(u, w) (3 * d) (card_seeing_pendant_le hG U u w hu hw hother hdeg)

private lemma deg_deleteVerts_le_of_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (U : Finset V) {x u : V} (hu : u ∈ U) (hadj : G.Adj x u) :
    (deleteVerts G U).degree x ≤ 2 := by
  have h := degree_deleteVerts_le_of_adj_U G U x (S := {u})
    (Finset.singleton_subset_iff.mpr hu) (fun _ hmem => Finset.mem_singleton.mp hmem ▸ hadj)
  simp only [Finset.card_singleton] at h
  have hle := hG.maxDeg_le
  omega

private lemma deg_deleteVerts_le_of_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (U : Finset V) {x u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hu1 : u₁ ∈ U) (hu2 : u₂ ∈ U) (h1 : G.Adj x u₁) (h2 : G.Adj x u₂) :
    (deleteVerts G U).degree x ≤ 1 := by
  have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset x ∩ U := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact ⟨h1, hu1⟩
    · exact ⟨h2, hu2⟩
  have hcard : 2 ≤ (G.neighborFinset x ∩ U).card := by
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have hd := degree_deleteVerts_le_sub G U x
  have hle := (G.degree_le_maxDegree x).trans hG.maxDeg_le
  omega

/-- Available colors after precoloring `r` outer edges `outs` with colors `d`. -/
private noncomputable def availAfter {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (φ : (deleteVerts G U).edgeSet → Fin 10) {r : ℕ} (outs : Fin r → Sym2 V)
    (d : Fin r → Fin 10) (e : Sym2 V) : Finset (Fin 10) :=
  (avail G U φ e).filter (fun c => ∀ j : Fin r, sees G e (outs j) → c ≠ d j)

private lemma card_availAfter_ge {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (φ : (deleteVerts G U).edgeSet → Fin 10) {r : ℕ} (outs : Fin r → Sym2 V)
    (d : Fin r → Fin 10) (e : Sym2 V) :
    (avail G U φ e).card - (Finset.univ.filter (fun j : Fin r => sees G e (outs j))).card ≤
      (availAfter G U φ outs d e).card := by
  let B : Finset (Fin 10) := (Finset.univ.filter (fun j : Fin r => sees G e (outs j))).image d
  have hsub : avail G U φ e \ B ⊆ availAfter G U φ outs d e := by
    intro c hc
    rw [Finset.mem_sdiff] at hc
    rw [availAfter, Finset.mem_filter]
    refine ⟨hc.1, fun j hj hcd => hc.2 ?_⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hcd.symm⟩
  have h1 := Finset.card_le_card hsub
  have h2 := card_sdiff_ge (avail G U φ e) B
  have h3 : B.card ≤ (Finset.univ.filter (fun j : Fin r => sees G e (outs j))).card :=
    Finset.card_image_le
  omega

private lemma extend_coloring_with_outer {V : Type*} [Fintype V] {G : SimpleGraph V}
    {U : Finset V} {φ : (deleteVerts G U).edgeSet → Fin 10}
    (hφ : IsStrongEdgeColouring (deleteVerts G U) φ)
    {m r : ℕ} (es : Fin m → Sym2 V) (outs : Fin r → Sym2 V)
    (hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → (∃ i, es i = e) ∨ (∃ j, outs j = e))
    (d : Fin r → Fin 10) (hd : ∀ j, d j ∈ avail G U φ (outs j))
    (hdpair : ∀ j1 j2, outs j1 ≠ outs j2 → sees G (outs j1) (outs j2) → d j1 ≠ d j2)
    (a : Fin m → Fin 10) (ha : ∀ i, a i ∈ availAfter G U φ outs d (es i))
    (hapair : ∀ i1 i2, es i1 ≠ es i2 → sees G (es i1) (es i2) → a i1 ≠ a i2) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  let esAll : Fin (m + r) → Sym2 V := fun k =>
    if hk : k.val < m then es ⟨k.val, hk⟩ else outs ⟨k.val - m, by omega⟩
  let aAll : Fin (m + r) → Fin 10 := fun k =>
    if hk : k.val < m then a ⟨k.val, hk⟩ else d ⟨k.val - m, by omega⟩
  refine extend_coloring_of_cover hφ esAll ?_ aAll ?_ ?_
  · intro e he hU
    rcases hcov e he hU with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨⟨i.val, by omega⟩, by simp [esAll, i.isLt, hi]⟩
    · exact ⟨⟨m + j.val, by omega⟩, by
        simp only [esAll, dif_neg (by omega : ¬ m + j.val < m)]
        have : (⟨m + j.val - m, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
        rw [this, hj]⟩
  · intro k
    dsimp only [esAll, aAll]
    by_cases hk : k.val < m
    · simp only [dif_pos hk]; exact (Finset.mem_filter.mp (ha ⟨k.val, hk⟩)).1
    · simp only [dif_neg hk]; exact hd ⟨k.val - m, by omega⟩
  · intro k1 k2 hne hsee
    dsimp only [esAll, aAll] at hne hsee ⊢
    by_cases h1 : k1.val < m <;> by_cases h2 : k2.val < m
    · simp only [dif_pos h1, dif_pos h2] at hne hsee ⊢
      exact hapair _ _ hne hsee
    · simp only [dif_pos h1, dif_neg h2] at hsee ⊢
      exact (Finset.mem_filter.mp (ha ⟨k1.val, h1⟩)).2 ⟨k2.val - m, by omega⟩ hsee
    · simp only [dif_neg h1, dif_pos h2] at hsee ⊢
      exact ((Finset.mem_filter.mp (ha ⟨k2.val, h2⟩)).2 ⟨k1.val - m, by omega⟩ (sees_symm hsee)).symm
    · simp only [dif_neg h1, dif_neg h2] at hne hsee ⊢
      exact hdpair _ _ hne hsee

/-- Colors used on edges of `deleteVerts G U` incident to vertex `x`. -/
private noncomputable def forbidAt {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (φ : (deleteVerts G U).edgeSet → Fin 10) (x : V) : Finset (Fin 10) :=
  Finset.univ.filter (fun c => ∃ e : (deleteVerts G U).edgeSet, x ∈ (e : Sym2 V) ∧ φ e = c)

private lemma card_forbidAt_le {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (φ : (deleteVerts G U).edgeSet → Fin 10) (x : V) :
    (forbidAt G U φ x).card ≤ (deleteVerts G U).degree x := by
  let G' := deleteVerts G U
  let inc : Finset G'.edgeSet := Finset.univ.filter (fun e : G'.edgeSet => x ∈ (e : Sym2 V))
  have hsub : forbidAt G U φ x ⊆ inc.image φ := by
    intro c hc
    obtain ⟨e, hxe, rfl⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩, rfl⟩
  have hbij : inc.card = (incFinset G' x).card := by
    refine Finset.card_bij (fun e _ => (e : Sym2 V)) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr e.2, (Finset.mem_filter.mp he).2⟩
    · intro e1 _ e2 _ h; exact Subtype.ext h
    · intro e he
      have he' := Finset.mem_filter.mp he
      exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mp he'.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩
  calc (forbidAt G U φ x).card
      ≤ (inc.image φ).card := Finset.card_le_card hsub
    _ ≤ inc.card := Finset.card_image_le
    _ = (incFinset G' x).card := hbij
    _ = G'.degree x := card_incFinset G' x

private lemma sdiff_biUnion_forbidAt_subset_avail {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Finset V) (φ : (deleteVerts G U).edgeSet → Fin 10) (u v : V) (W : Finset V)
    (hW : ∀ y : V, y ∉ U → (y = u ∨ y = v ∨ G.Adj u y ∨ G.Adj v y) → y ∈ W) :
    Finset.univ \ W.biUnion (forbidAt G U φ) ⊆ avail G U φ s(u, v) := by
  intro c hc
  rw [Finset.mem_sdiff] at hc
  rw [mem_avail_iff]
  intro f hsee hfc
  apply hc.2
  have hf_mem : (f : Sym2 V) ∈ (deleteVerts G U).edgeFinset.filter (fun g => sees G s(u, v) g) :=
    Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr f.2, hsee⟩
  have hbi := seeing_subset_biUnion G U u v W hW hf_mem
  obtain ⟨y, hyW, hyinc⟩ := Finset.mem_biUnion.mp hbi
  exact Finset.mem_biUnion.mpr ⟨y, hyW,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f, (Finset.mem_filter.mp hyinc).2, hfc⟩⟩⟩

/-! ### Part 3G: Structured `C_4` Context and Symmetry Transformations -/

private structure C4Data {V : Type*} (G : SimpleGraph V) where
  v0 : V
  v1 : V
  v2 : V
  v3 : V
  w0 : V
  w1 : V
  w2 : V
  w3 : V
  h01 : G.Adj v0 v1
  h12 : G.Adj v1 v2
  h23 : G.Adj v2 v3
  h30 : G.Adj v3 v0
  hv01 : v0 ≠ v1
  hv02 : v0 ≠ v2
  hv03 : v0 ≠ v3
  hv12 : v1 ≠ v2
  hv13 : v1 ≠ v3
  hv23 : v2 ≠ v3
  hn02 : ¬ G.Adj v0 v2
  hn13 : ¬ G.Adj v1 v3
  hw0 : G.Adj v0 w0
  hw1 : G.Adj v1 w1
  hw2 : G.Adj v2 w2
  hw3 : G.Adj v3 w3
  hall0 : ∀ z, G.Adj v0 z → z = v1 ∨ z = v3 ∨ z = w0
  hall1 : ∀ z, G.Adj v1 z → z = v2 ∨ z = v0 ∨ z = w1
  hall2 : ∀ z, G.Adj v2 z → z = v3 ∨ z = v1 ∨ z = w2
  hall3 : ∀ z, G.Adj v3 z → z = v0 ∨ z = v2 ∨ z = w3
  hw0_off : w0 ≠ v0 ∧ w0 ≠ v1 ∧ w0 ≠ v2 ∧ w0 ≠ v3
  hw1_off : w1 ≠ v0 ∧ w1 ≠ v1 ∧ w1 ≠ v2 ∧ w1 ≠ v3
  hw2_off : w2 ≠ v0 ∧ w2 ≠ v1 ∧ w2 ≠ v2 ∧ w2 ≠ v3
  hw3_off : w3 ≠ v0 ∧ w3 ≠ v1 ∧ w3 ≠ v2 ∧ w3 ≠ v3
  hw01 : w0 ≠ w1
  hw12 : w1 ≠ w2
  hw23 : w2 ≠ w3
  hw30 : w3 ≠ w0

private def C4Data.rot1 {V : Type*} {G : SimpleGraph V} (c : C4Data G) : C4Data G where
  v0 := c.v1; v1 := c.v2; v2 := c.v3; v3 := c.v0
  w0 := c.w1; w1 := c.w2; w2 := c.w3; w3 := c.w0
  h01 := c.h12; h12 := c.h23; h23 := c.h30; h30 := c.h01
  hv01 := c.hv12; hv02 := c.hv13; hv03 := c.hv01.symm
  hv12 := c.hv23; hv13 := c.hv02.symm; hv23 := c.hv03.symm
  hn02 := c.hn13; hn13 := fun h => c.hn02 h.symm
  hw0 := c.hw1; hw1 := c.hw2; hw2 := c.hw3; hw3 := c.hw0
  hall0 := c.hall1; hall1 := c.hall2; hall2 := c.hall3; hall3 := c.hall0
  hw0_off := ⟨c.hw1_off.2.1, c.hw1_off.2.2.1, c.hw1_off.2.2.2, c.hw1_off.1⟩
  hw1_off := ⟨c.hw2_off.2.1, c.hw2_off.2.2.1, c.hw2_off.2.2.2, c.hw2_off.1⟩
  hw2_off := ⟨c.hw3_off.2.1, c.hw3_off.2.2.1, c.hw3_off.2.2.2, c.hw3_off.1⟩
  hw3_off := ⟨c.hw0_off.2.1, c.hw0_off.2.2.1, c.hw0_off.2.2.2, c.hw0_off.1⟩
  hw01 := c.hw12; hw12 := c.hw23; hw23 := c.hw30; hw30 := c.hw01

private def C4Data.refl13 {V : Type*} {G : SimpleGraph V} (c : C4Data G) : C4Data G where
  v0 := c.v0; v1 := c.v3; v2 := c.v2; v3 := c.v1
  w0 := c.w0; w1 := c.w3; w2 := c.w2; w3 := c.w1
  h01 := c.h30.symm; h12 := c.h23.symm; h23 := c.h12.symm; h30 := c.h01.symm
  hv01 := c.hv03; hv02 := c.hv02; hv03 := c.hv01
  hv12 := c.hv23.symm; hv13 := c.hv13.symm; hv23 := c.hv12.symm
  hn02 := c.hn02; hn13 := fun h => c.hn13 h.symm
  hw0 := c.hw0; hw1 := c.hw3; hw2 := c.hw2; hw3 := c.hw1
  hall0 := fun z hz => by rcases c.hall0 z hz with rfl | rfl | rfl <;> tauto
  hall1 := fun z hz => by rcases c.hall3 z hz with rfl | rfl | rfl <;> tauto
  hall2 := fun z hz => by rcases c.hall2 z hz with rfl | rfl | rfl <;> tauto
  hall3 := fun z hz => by rcases c.hall1 z hz with rfl | rfl | rfl <;> tauto
  hw0_off := ⟨c.hw0_off.1, c.hw0_off.2.2.2, c.hw0_off.2.2.1, c.hw0_off.2.1⟩
  hw1_off := ⟨c.hw3_off.1, c.hw3_off.2.2.2, c.hw3_off.2.2.1, c.hw3_off.2.1⟩
  hw2_off := ⟨c.hw2_off.1, c.hw2_off.2.2.2, c.hw2_off.2.2.1, c.hw2_off.2.1⟩
  hw3_off := ⟨c.hw1_off.1, c.hw1_off.2.2.2, c.hw1_off.2.2.1, c.hw1_off.2.1⟩
  hw01 := c.hw30.symm; hw12 := c.hw23.symm; hw23 := c.hw12.symm; hw30 := c.hw01.symm

private lemma C4Data.ofCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {v : Fin 4 → V} (hcyc : IsCycle G v) : Nonempty (C4Data G) := by
  have hinj := hcyc.2.1
  have h01 : G.Adj (v 0) (v 1) := hcyc.2.2 0
  have h12 : G.Adj (v 1) (v 2) := hcyc.2.2 1
  have h23 : G.Adj (v 2) (v 3) := hcyc.2.2 2
  have h30 : G.Adj (v 3) (v 0) := hcyc.2.2 3
  have hv01 : v 0 ≠ v 1 := fun h => by have := hinj h; contradiction
  have hv02 : v 0 ≠ v 2 := fun h => by have := hinj h; contradiction
  have hv03 : v 0 ≠ v 3 := fun h => by have := hinj h; contradiction
  have hv12 : v 1 ≠ v 2 := fun h => by have := hinj h; contradiction
  have hv13 : v 1 ≠ v 3 := fun h => by have := hinj h; contradiction
  have hv23 : v 2 ≠ v 3 := fun h => by have := hinj h; contradiction
  have hn02 : ¬ G.Adj (v 0) (v 2) := fun h => hG.no_triangle h01 h12 h.symm
  have hn13 : ¬ G.Adj (v 1) (v 3) := fun h => hG.no_triangle h12 h23 h.symm
  obtain ⟨w0, hw0, hw0_1, hw0_3, hall0⟩ := hG.exists_third_neighbor h01 h30.symm hv13
  obtain ⟨w1, hw1, hw1_2, hw1_0, hall1⟩ := hG.exists_third_neighbor h12 h01.symm hv02.symm
  obtain ⟨w2, hw2, hw2_3, hw2_1, hall2⟩ := hG.exists_third_neighbor h23 h12.symm hv13.symm
  obtain ⟨w3, hw3, hw3_0, hw3_2, hall3⟩ := hG.exists_third_neighbor h30 h23.symm hv02
  exact ⟨{
    v0 := v 0, v1 := v 1, v2 := v 2, v3 := v 3, w0 := w0, w1 := w1, w2 := w2, w3 := w3
    h01 := h01, h12 := h12, h23 := h23, h30 := h30
    hv01 := hv01, hv02 := hv02, hv03 := hv03, hv12 := hv12, hv13 := hv13, hv23 := hv23
    hn02 := hn02, hn13 := hn13
    hw0 := hw0, hw1 := hw1, hw2 := hw2, hw3 := hw3
    hall0 := hall0, hall1 := hall1, hall2 := hall2, hall3 := hall3
    hw0_off := ⟨(G.ne_of_adj hw0).symm, hw0_1, fun h => hn02 (h ▸ hw0), hw0_3⟩
    hw1_off := ⟨hw1_0, (G.ne_of_adj hw1).symm, hw1_2, fun h => hn13 (h ▸ hw1)⟩
    hw2_off := ⟨fun h => hn02 (h ▸ hw2).symm, hw2_1, (G.ne_of_adj hw2).symm, hw2_3⟩
    hw3_off := ⟨hw3_0, fun h => hn13 (h ▸ hw3).symm, hw3_2, (G.ne_of_adj hw3).symm⟩
    hw01 := fun h => hG.no_triangle h01 hw1 (h ▸ hw0).symm
    hw12 := fun h => hG.no_triangle h12 hw2 (h ▸ hw1).symm
    hw23 := fun h => hG.no_triangle h23 hw3 (h ▸ hw2).symm
    hw30 := fun h => hG.no_triangle h30 hw0 (h ▸ hw3).symm
  }⟩

/-! ### Part 3H: Cases A, B, C, D of `C_4` -/

private lemma no_C4_A1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G) (heq02 : c.w0 = c.w2) (heq13 : c.w1 = c.w3)
    (hadj : G.Adj c.w0 c.w1) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3, c.w0, c.w1}
  have hw0_all : ∀ z, G.Adj c.w0 z → z = c.v0 ∨ z = c.v2 ∨ z = c.w1 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw0.symm (heq02 ▸ c.hw2.symm) c.hv02
    have hzw : c.w1 = z' := by
      rcases hall c.w1 hadj with h | h | h
      · exact absurd h c.hw1_off.1
      · exact absurd h c.hw1_off.2.2.1
      · exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hzw.symm)
  have hw1_all : ∀ z, G.Adj c.w1 z → z = c.v1 ∨ z = c.v3 ∨ z = c.w0 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw1.symm (heq13 ▸ c.hw3.symm) c.hv13
    have hzw : c.w0 = z' := by
      rcases hall c.w0 hadj.symm with h | h | h
      · exact absurd h c.hw0_off.2.1
      · exact absurd h c.hw0_off.2.2.2
      · exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hzw.symm)
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let es : Fin 9 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v1, c.w1), s(c.v2, c.w0), s(c.v3, c.w1), s(c.w0, c.w1)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact ⟨0, by simpa [es] using hz.symm⟩
      · exact ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨1, by simpa [es] using hz.symm⟩
      · exact ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es, heq02] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact ⟨3, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨7, by simpa [es, heq13] using hz.symm⟩
    · rcases hw0_all z hadjz with rfl | rfl | rfl
      · exact ⟨4, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨8, by simpa [es] using hz.symm⟩
    · rcases hw1_all z hadjz with rfl | rfl | rfl
      · exact ⟨5, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨7, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨8, by simpa [es, Sym2.eq_swap] using hz.symm⟩
  have hclosed : ∀ u ∈ U, ∀ z, G.Adj u z → z ∈ U := by
    intro u huU z hadjz
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU ⊢
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl <;> tauto
    · rcases c.hall1 z hadjz with rfl | rfl | rfl <;> tauto
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · tauto
      · tauto
      · rw [← heq02]; tauto
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · tauto
      · tauto
      · rw [← heq13]; tauto
    · rcases hw0_all z hadjz with rfl | rfl | rfl <;> tauto
    · rcases hw1_all z hadjz with rfl | rfl | rfl <;> tauto
  have havail : ∀ i : Fin 9, (⟨i.val, by omega⟩ : Fin 10) ∈ avail G U φ (es i) := by
    intro i; rw [mem_avail_iff]
    intro f ⟨x, hx, y, hy, hxy⟩ _
    have hxU : x ∈ U := by
      fin_cases i <;> dsimp [es] at hx <;> rw [Sym2.mem_iff] at hx <;> rcases hx with rfl | rfl <;> simp [U]
    have hyU : y ∉ U := by
      have hf := f.2; rw [deleteVerts_mem_edgeSet_iff] at hf; exact hf.2 y hy
    rcases hxy with rfl | hadjxy
    · exact hyU hxU
    · exact hyU (hclosed x hxU y hadjxy)
  exact hG.no_col (extend_coloring_of_cover hφ es hcov (fun i => ⟨i.val, by omega⟩) havail
    fun i j hne _ hce => hne (congrArg es (Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) hce))))

private lemma no_C4_A2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G) (heq02 : c.w0 = c.w2) (heq13 : c.w1 = c.w3) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3}
  have hw0U : c.w0 ∉ U := by simp [U, c.hw0_off]
  have hw1U : c.w1 ∉ U := by simp [U, c.hw1_off]
  have hd0 : (deleteVerts G U).degree c.w0 ≤ 1 :=
    deg_deleteVerts_le_of_two hG U c.hv02 (by simp [U]) (by simp [U]) c.hw0.symm (heq02 ▸ c.hw2.symm)
  have hd1 : (deleteVerts G U).degree c.w1 ≤ 1 :=
    deg_deleteVerts_le_of_two hG U c.hv13 (by simp [U]) (by simp [U]) c.hw1.symm (heq13 ▸ c.hw3.symm)
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let es : Fin 8 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v1, c.w1), s(c.v2, c.w0), s(c.v3, c.w1)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact ⟨0, by simpa [es] using hz.symm⟩
      · exact ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨1, by simpa [es] using hz.symm⟩
      · exact ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es, heq02] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact ⟨3, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨7, by simpa [es, heq13] using hz.symm⟩
  have hN_out : ∀ u ∈ U, ∀ z, G.Adj u z → z ∉ U → z = c.w0 ∨ z = c.w1 := by
    intro u huU z hadjz hzU
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl; exact absurd (by simp [U]) hzU; exact absurd (by simp [U]) hzU; exact Or.inl rfl
    · rcases c.hall1 z hadjz with rfl | rfl | rfl; exact absurd (by simp [U]) hzU; exact absurd (by simp [U]) hzU; exact Or.inr rfl
    · rcases c.hall2 z hadjz with rfl | rfl | rfl; exact absurd (by simp [U]) hzU; exact absurd (by simp [U]) hzU; exact Or.inl heq02.symm
    · rcases c.hall3 z hadjz with rfl | rfl | rfl; exact absurd (by simp [U]) hzU; exact absurd (by simp [U]) hzU; exact Or.inr heq13.symm
  have hsee_cyc : ∀ u v, u ∈ U → v ∈ U → 8 ≤ (avail G U φ s(u, v)).card := by
    intro u v hu hv
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, v) f)).card ≤ 2 := by
      have := card_seeing_le_sum G U u v {c.w0, c.w1} (fun y hyU hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hy with rfl | rfl | h | h
        · exact absurd hu hyU
        · exact absurd hv hyU
        · exact hN_out u hu y h hyU
        · exact hN_out v hv y h hyU)
      rw [Finset.sum_pair c.hw01] at this; omega
    exact card_avail_ge G U φ s(u, v) 2 hsee
  let S : Fin 8 → Finset (Fin 10) := fun i => avail G U φ (es i)
  have hS0 : 8 ≤ (S 0).card := hsee_cyc c.v0 c.v1 (by simp [U]) (by simp [U])
  have hSall : ∀ i : Fin 8, 7 ≤ (S i).card := by
    intro i; fin_cases i
    · change 7 ≤ (S 0).card; omega
    · have := hsee_cyc c.v1 c.v2 (by simp [U]) (by simp [U]); change 7 ≤ (avail G U φ s(c.v1, c.v2)).card; omega
    · have := hsee_cyc c.v2 c.v3 (by simp [U]) (by simp [U]); change 7 ≤ (avail G U φ s(c.v2, c.v3)).card; omega
    · have := hsee_cyc c.v3 c.v0 (by simp [U]) (by simp [U]); change 7 ≤ (avail G U φ s(c.v3, c.v0)).card; omega
    · exact avail_pendant_ge hG U φ c.v0 c.w0 (by simp [U]) hw0U
        (fun z hz hne => by rcases c.hall0 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd0
    · exact avail_pendant_ge hG U φ c.v1 c.w1 (by simp [U]) hw1U
        (fun z hz hne => by rcases c.hall1 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd1
    · exact avail_pendant_ge hG U φ c.v2 c.w0 (by simp [U]) hw0U
        (fun z hz hne => by rcases c.hall2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd heq02.symm hne) hd0
    · exact avail_pendant_ge hG U φ c.v3 c.w1 (by simp [U]) hw1U
        (fun z hz hne => by rcases c.hall3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd heq13.symm hne) hd1
  obtain ⟨a, hinj, hmem⟩ := hall_of_size_bounds S fun I hne => by
    by_cases hle7 : I.card ≤ 7
    · obtain ⟨i, hi⟩ := hne; exact ⟨i, hi, hle7.trans (hSall i)⟩
    · have hI8 : I.card = 8 := by have := Finset.card_le_univ I; simp at this; omega
      have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI8)
      exact ⟨0, hIu ▸ Finset.mem_univ 0, by omega⟩
  exact hG.no_col (extend_coloring_of_cover hφ es hcov a hmem
    fun i j hne _ hce => hne (congrArg es (hinj hce)))

private lemma no_C4_B {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G) (heq02 : c.w0 = c.w2)
    (hne13 : c.w1 ≠ c.w3) (hnadj13 : ¬ G.Adj c.w1 c.w3) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3}
  have hw0U : c.w0 ∉ U := by simp [U, c.hw0_off]
  have hw1U : c.w1 ∉ U := by simp [U, c.hw1_off]
  have hw3U : c.w3 ∉ U := by simp [U, c.hw3_off]
  have hd0 : (deleteVerts G U).degree c.w0 ≤ 1 :=
    deg_deleteVerts_le_of_two hG U c.hv02 (by simp [U]) (by simp [U]) c.hw0.symm (heq02 ▸ c.hw2.symm)
  have hd1 : (deleteVerts G U).degree c.w1 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) c.hw1.symm
  have hd3 : (deleteVerts G U).degree c.w3 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) c.hw3.symm
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let es : Fin 8 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v1, c.w1), s(c.v2, c.w0), s(c.v3, c.w3)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact ⟨0, by simpa [es] using hz.symm⟩
      · exact ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨1, by simpa [es] using hz.symm⟩
      · exact ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es, heq02] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact ⟨3, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨7, by simpa [es] using hz.symm⟩
  let S : Fin 8 → Finset (Fin 10) := fun i => avail G U φ (es i)
  have hS5 : 4 ≤ (S 5).card := avail_pendant_ge hG U φ c.v1 c.w1 (by simp [U]) hw1U
    (fun z hz hne => by rcases c.hall1 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd1
  have hS7 : 4 ≤ (S 7).card := avail_pendant_ge hG U φ c.v3 c.w3 (by simp [U]) hw3U
    (fun z hz hne => by rcases c.hall3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd3
  have hSbig : ∀ i : Fin 8, i ∉ ({5, 7} : Finset (Fin 8)) → 7 ≤ (S i).card := by
    intro i hi; fin_cases i
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v0, c.v1) f)).card ≤ 3 := by
        have := card_seeing_le_sum G U c.v0 c.v1 {c.w0, c.w1} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl
          · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
        rw [Finset.sum_pair c.hw01] at this; omega
      exact card_avail_ge G U φ s(c.v0, c.v1) 3 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v1, c.v2) f)).card ≤ 3 := by
        have := card_seeing_le_sum G U c.v1 c.v2 {c.w0, c.w1} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl
          · rcases c.hall2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl heq02.symm)
        rw [Finset.sum_pair c.hw01] at this; omega
      exact card_avail_ge G U φ s(c.v1, c.v2) 3 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v2, c.v3) f)).card ≤ 3 := by
        have := card_seeing_le_sum G U c.v2 c.v3 {c.w0, c.w3} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl heq02.symm
          · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
        rw [Finset.sum_pair c.hw30.symm] at this; omega
      exact card_avail_ge G U φ s(c.v2, c.v3) 3 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v3, c.v0) f)).card ≤ 3 := by
        have := card_seeing_le_sum G U c.v3 c.v0 {c.w0, c.w3} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl
          · rcases c.hall0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl)
        rw [Finset.sum_pair c.hw30.symm] at this; omega
      exact card_avail_ge G U φ s(c.v3, c.v0) 3 hsee
    · exact avail_pendant_ge hG U φ c.v0 c.w0 (by simp [U]) hw0U
        (fun z hz hne => by rcases c.hall0 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd0
    · simp at hi
    · exact avail_pendant_ge hG U φ c.v2 c.w0 (by simp [U]) hw0U
        (fun z hz hne => by rcases c.hall2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd heq02.symm hne) hd0
    · simp at hi
  have hns57 : ¬ sees G (es 5) (es 7) := not_sees_mk ⟨c.hv13, c.hn13⟩
    ⟨c.hw3_off.2.1.symm, fun h => by
      rcases c.hall1 c.w3 h with h1 | h1 | h1
      · exact c.hw3_off.2.2.1 h1
      · exact c.hw3_off.1 h1
      · exact hne13 h1.symm⟩
    ⟨c.hw1_off.2.2.2, fun h => by
      rcases c.hall3 c.w1 h.symm with h1 | h1 | h1
      · exact c.hw1_off.1 h1
      · exact c.hw1_off.2.2.1 h1
      · exact hne13 h1⟩
    ⟨hne13, hnadj13⟩
  rcases hall_or_bad S with ⟨a, hinj, hmem⟩ | ⟨I, hbad⟩
  · exact hG.no_col (extend_coloring_of_cover hφ es hcov a hmem
      fun i j hne _ hce => hne (congrArg es (hinj hce)))
  · have h4 : 4 < I.card := hall_bad_not_le hbad (T := ∅) (k := 4) (fun i _ => by
      by_cases h5 : i = 5; · subst h5; exact hS5
      · by_cases h7 : i = 7; · subst h7; exact hS7
        · have := hSbig i (by simp [h5, h7]); omega) (by simp only [Finset.card_empty]; omega)
    have h7 : 7 < I.card := hall_bad_not_le hbad (T := {5, 7}) (k := 7) hSbig
      (by have : ({5, 7} : Finset (Fin 8)).card = 2 := (by simp); omega)
    have hI8 : I.card = 8 := by have := Finset.card_le_univ I; simp at this; omega
    have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI8)
    obtain ⟨α, hα⟩ := hall_pair_inter S hbad (hIu ▸ Finset.mem_univ 5) (hIu ▸ Finset.mem_univ 7) (by omega)
    rw [Finset.mem_inter] at hα
    rcases hall_subtype_or_bad (fun i : Fin 8 => i ≠ 5 ∧ i ≠ 7) (fun i => (S i).erase α) with ⟨f, hfinj, hfmem⟩ | ⟨J, hJbad⟩
    · obtain ⟨a, haS, hap⟩ := color_with_one_pair hα.1 hα.2 f hfinj hfmem
      exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee hce => by
        have hij : i ≠ j := fun h => hne (congrArg es h)
        rcases hap i j hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hns57 hsee
        · exact hns57 (sees_symm hsee))
    · have h6 : 6 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α) hJbad (T := ∅) (k := 6) (fun i hi _ => by
        have := hSbig i (by simp [hi.1, hi.2]); have := card_erase_ge (S i) α; omega) (by simp only [Finset.card_empty]; omega)
      have hJle := card_subtype_le_compl J ({5, 7} : Finset (Fin 8)) (fun i hi => by simp [hi.1, hi.2])
      have : ({5, 7} : Finset (Fin 8)).card = 2 := by simp
      omega

private lemma no_C4_C2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G) (heq02 : c.w0 = c.w2)
    (hne13 : c.w1 ≠ c.w3) (hadj13 : G.Adj c.w1 c.w3) (hadj01 : G.Adj c.w0 c.w1) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3, c.w0, c.w1}
  have hw3U : c.w3 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨c.hw3_off.1, c.hw3_off.2.1, c.hw3_off.2.2.1, c.hw3_off.2.2.2, c.hw30, hne13.symm⟩
  have hw0_all : ∀ z, G.Adj c.w0 z → z = c.v0 ∨ z = c.v2 ∨ z = c.w1 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw0.symm (heq02 ▸ c.hw2.symm) c.hv02
    have hzw : c.w1 = z' := by
      rcases hall c.w1 hadj01 with h | h | h
      · exact absurd h c.hw1_off.1
      · exact absurd h c.hw1_off.2.2.1
      · exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hzw.symm)
  have hw1_all : ∀ z, G.Adj c.w1 z → z = c.v1 ∨ z = c.w0 ∨ z = c.w3 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw1.symm hadj01.symm c.hw0_off.2.1.symm
    have hzw : c.w3 = z' := by
      rcases hall c.w3 hadj13 with h | h | h
      · exact absurd h c.hw3_off.2.1
      · exact absurd h c.hw30
      · exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hzw.symm)
  have hd3 : (deleteVerts G U).degree c.w3 ≤ 1 :=
    deg_deleteVerts_le_of_two hG U c.hw1_off.2.2.2.symm (by simp [U]) (by simp [U]) c.hw3.symm hadj13.symm
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let es : Fin 10 → Sym2 V := ![s(c.v3, c.w3), s(c.w1, c.w3),
    s(c.v2, c.v3), s(c.v3, c.v0), s(c.v1, c.w1), s(c.w0, c.w1),
    s(c.v0, c.v1), s(c.v1, c.v2), s(c.v0, c.w0), s(c.v2, c.w0)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact ⟨6, by simpa [es] using hz.symm⟩
      · exact ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨8, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨7, by simpa [es] using hz.symm⟩
      · exact ⟨6, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨7, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨9, by simpa [es, heq02] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact ⟨3, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨0, by simpa [es] using hz.symm⟩
    · rcases hw0_all z hadjz with rfl | rfl | rfl
      · exact ⟨8, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨9, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es] using hz.symm⟩
    · rcases hw1_all z hadjz with rfl | rfl | rfl
      · exact ⟨4, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨1, by simpa [es] using hz.symm⟩
  have hN_out : ∀ u ∈ U, ∀ z, G.Adj u z → z ∉ U → z = c.w3 := by
    intro u huU z hadjz hzU
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl <;> exact absurd (by simp [U]) hzU
    · rcases c.hall1 z hadjz with rfl | rfl | rfl <;> exact absurd (by simp [U]) hzU
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact absurd (by simp [U]) hzU
      · exact absurd (by simp [U]) hzU
      · rw [← heq02] at hzU; exact absurd (by simp [U]) hzU
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact absurd (by simp [U]) hzU
      · exact absurd (by simp [U]) hzU
      · rfl
    · rcases hw0_all z hadjz with rfl | rfl | rfl <;> exact absurd (by simp [U]) hzU
    · rcases hw1_all z hadjz with rfl | rfl | rfl
      · exact absurd (by simp [U]) hzU
      · exact absurd (by simp [U]) hzU
      · rfl
  have hsee_in1 : ∀ u v, u ∈ U → v ∈ U → 9 ≤ (avail G U φ s(u, v)).card := by
    intro u v hu hv
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, v) f)).card ≤ 1 := by
      have := card_seeing_le_sum G U u v {c.w3} (fun y hyU hy => by
        rw [Finset.mem_singleton]
        rcases hy with rfl | rfl | h | h
        · exact absurd hu hyU
        · exact absurd hv hyU
        · exact hN_out u hu y h hyU
        · exact hN_out v hv y h hyU)
      simpa using this.trans hd3
    exact card_avail_ge G U φ s(u, v) 1 hsee
  have hsee_in0 : ∀ u v, u ∈ U → v ∈ U →
      (∀ z, G.Adj u z → z ∈ U) → (∀ z, G.Adj v z → z ∈ U) →
      10 ≤ (avail G U φ s(u, v)).card := by
    intro u v hu hv hnu hnv
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, v) f)).card ≤ 0 := by
      have := card_seeing_le_sum G U u v ∅ (fun y hyU hy => by
        rcases hy with rfl | rfl | h | h
        · exact absurd hu hyU
        · exact absurd hv hyU
        · exact absurd (hnu y h) hyU
        · exact absurd (hnv y h) hyU)
      simpa using this
    exact card_avail_ge G U φ s(u, v) 0 hsee
  have hU_v0 : ∀ z, G.Adj c.v0 z → z ∈ U := fun z hz => by rcases c.hall0 z hz with rfl | rfl | rfl <;> simp [U]
  have hU_v1 : ∀ z, G.Adj c.v1 z → z ∈ U := fun z hz => by rcases c.hall1 z hz with rfl | rfl | rfl <;> simp [U]
  have hU_v2 : ∀ z, G.Adj c.v2 z → z ∈ U := fun z hz => by
    rcases c.hall2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; rw [← heq02]; simp [U]
  have hU_w0 : ∀ z, G.Adj c.w0 z → z ∈ U := fun z hz => by rcases hw0_all z hz with rfl | rfl | rfl <;> simp [U]
  have hS : ∀ i : Fin 10, i.val < (avail G U φ (es i)).card := by
    intro i; fin_cases i
    · have := avail_pendant_ge hG U φ c.v3 c.w3 (by simp [U]) hw3U
        (fun z hz hne => by rcases c.hall3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd3
      change 0 < (avail G U φ s(c.v3, c.w3)).card; omega
    · have := avail_pendant_ge hG U φ c.w1 c.w3 (by simp [U]) hw3U
        (fun z hz hne => by rcases hw1_all z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd3
      change 1 < (avail G U φ s(c.w1, c.w3)).card; omega
    · have := hsee_in1 c.v2 c.v3 (by simp [U]) (by simp [U]); change 2 < (avail G U φ s(c.v2, c.v3)).card; omega
    · have := hsee_in1 c.v3 c.v0 (by simp [U]) (by simp [U]); change 3 < (avail G U φ s(c.v3, c.v0)).card; omega
    · have := hsee_in1 c.v1 c.w1 (by simp [U]) (by simp [U]); change 4 < (avail G U φ s(c.v1, c.w1)).card; omega
    · have := hsee_in1 c.w0 c.w1 (by simp [U]) (by simp [U]); change 5 < (avail G U φ s(c.w0, c.w1)).card; omega
    · have := hsee_in0 c.v0 c.v1 (by simp [U]) (by simp [U]) hU_v0 hU_v1; change 6 < (avail G U φ s(c.v0, c.v1)).card; omega
    · have := hsee_in0 c.v1 c.v2 (by simp [U]) (by simp [U]) hU_v1 hU_v2; change 7 < (avail G U φ s(c.v1, c.v2)).card; omega
    · have := hsee_in0 c.v0 c.w0 (by simp [U]) (by simp [U]) hU_v0 hU_w0; change 8 < (avail G U φ s(c.v0, c.w0)).card; omega
    · have := hsee_in0 c.v2 c.w0 (by simp [U]) (by simp [U]) hU_v2 hU_w0; change 9 < (avail G U φ s(c.v2, c.w0)).card; omega
  obtain ⟨a, hinj, hmem⟩ := greedy_distinct_color (fun i => avail G U φ (es i)) hS
  exact hG.no_col (extend_coloring_of_cover hφ es hcov a hmem
    fun i j hne _ hce => hne (congrArg es (hinj hce)))

private lemma no_C4_C1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G) (heq02 : c.w0 = c.w2)
    (hne13 : c.w1 ≠ c.w3) (hadj13 : G.Adj c.w1 c.w3)
    (hn01 : ¬ G.Adj c.w0 c.w1) (hn03 : ¬ G.Adj c.w0 c.w3) : False := by
  obtain ⟨z1, hz1, hz1_v1, hz1_w3, hall_w1⟩ := hG.exists_third_neighbor c.hw1.symm hadj13 c.hw3_off.2.1.symm
  obtain ⟨z3, hz3, hz3_v3, hz3_w1, hall_w3⟩ := hG.exists_third_neighbor c.hw3.symm hadj13.symm c.hw1_off.2.2.2.symm
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3, c.w1, c.w3}
  have hw0U : c.w0 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨c.hw0_off.1, c.hw0_off.2.1, c.hw0_off.2.2.1, c.hw0_off.2.2.2, c.hw01, c.hw30.symm⟩
  have hz1U : z1 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨?_, hz1_v1, ?_, ?_, (G.ne_of_adj hz1).symm, hz1_w3⟩
    · intro h; exact hG.no_triangle c.h01 c.hw1 (h ▸ hz1)
    · intro h; exact hG.no_triangle c.h12 (h ▸ hz1).symm c.hw1.symm
    · intro h; exact hG.no_triangle hadj13 c.hw3.symm (h ▸ hz1).symm
  have hz3U : z3 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨?_, ?_, ?_, hz3_v3, hz3_w1, (G.ne_of_adj hz3).symm⟩
    · intro h; exact hG.no_triangle c.h30 (h ▸ hz3).symm c.hw3.symm
    · intro h; exact hG.no_triangle hadj13.symm c.hw1.symm (h ▸ hz3).symm
    · intro h; exact hG.no_triangle c.h23 c.hw3 (h ▸ hz3)
  have hz1_ne_w0 : z1 ≠ c.w0 := fun h => hn01 (h ▸ hz1).symm
  have hz3_ne_w0 : z3 ≠ c.w0 := fun h => hn03 (h ▸ hz3).symm
  have hz13 : z1 ≠ z3 := fun h => hG.no_triangle hadj13 hz3 (h ▸ hz1).symm
  have hd_w0 : (deleteVerts G U).degree c.w0 ≤ 1 :=
    deg_deleteVerts_le_of_two hG U c.hv02 (by simp [U]) (by simp [U]) c.hw0.symm (heq02 ▸ c.hw2.symm)
  have hd_z1 : (deleteVerts G U).degree z1 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz1.symm
  have hd_z3 : (deleteVerts G U).degree z3 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz3.symm
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let outs : Fin 2 → Sym2 V := ![s(c.w1, z1), s(c.w3, z3)]
  have hout0 : 4 ≤ (avail G U φ (outs 0)).card := avail_pendant_ge hG U φ c.w1 z1 (by simp [U]) hz1U
    (fun z hz hne => by rcases hall_w1 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z1
  have hout1 : 4 ≤ (avail G U φ (outs 1)).card := avail_pendant_ge hG U φ c.w3 z3 (by simp [U]) hz3U
    (fun z hz hne => by rcases hall_w3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z3
  obtain ⟨d, hdinj, hdmem⟩ := greedy_distinct_color (fun j => avail G U φ (outs j)) fun j => by
    fin_cases j
    · change 0 < (avail G U φ (outs 0)).card; omega
    · change 1 < (avail G U φ (outs 1)).card; omega
  let es : Fin 9 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v2, c.w0), s(c.v1, c.w1), s(c.v3, c.w3), s(c.w1, c.w3)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → (∃ i, es i = e) ∨ (∃ j, outs j = e) := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨0, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨1, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨6, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨2, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨5, by simpa [es, heq02] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨3, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨7, by simpa [es] using hz.symm⟩
    · rcases hall_w1 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨6, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨8, by simpa [es] using hz.symm⟩
      · exact Or.inr ⟨0, by simpa [outs] using hz.symm⟩
    · rcases hall_w3 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨7, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨8, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inr ⟨1, by simpa [outs] using hz.symm⟩
  let S : Fin 9 → Finset (Fin 10) := fun i => availAfter G U φ outs d (es i)
  have hn_v0_w3 : ¬ G.Adj c.v0 c.w3 := fun h => by
    rcases c.hall0 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.1 h1; exact c.hw3_off.2.2.2 h1; exact c.hw30 h1
  have hn_v0_z3 : ¬ G.Adj c.v0 z3 := fun h => by
    rcases c.hall0 z3 h with h1 | h1 | h1; exact hz3U (by simp [U, h1]); exact hz3U (by simp [U, h1]); exact hz3_ne_w0 h1
  have hn_v0_w1 : ¬ G.Adj c.v0 c.w1 := fun h => by
    rcases c.hall0 c.w1 h with h1 | h1 | h1; exact c.hw1_off.2.1 h1; exact c.hw1_off.2.2.2 h1; exact c.hw01 h1.symm
  have hn_v0_z1 : ¬ G.Adj c.v0 z1 := fun h => by
    rcases c.hall0 z1 h with h1 | h1 | h1; exact hz1U (by simp [U, h1]); exact hz1U (by simp [U, h1]); exact hz1_ne_w0 h1
  have hn_v1_w3 : ¬ G.Adj c.v1 c.w3 := fun h => by
    rcases c.hall1 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.1 h1; exact c.hw3_off.1 h1; exact hne13 h1.symm
  have hn_v1_z3 : ¬ G.Adj c.v1 z3 := fun h => by
    rcases c.hall1 z3 h with h1 | h1 | h1 <;> exact hz3U (by simp [U, h1])
  have hn_v2_w3 : ¬ G.Adj c.v2 c.w3 := fun h => by
    rcases c.hall2 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.2 h1; exact c.hw3_off.2.1 h1; exact c.hw23 h1.symm
  have hn_v2_z3 : ¬ G.Adj c.v2 z3 := fun h => by
    rcases c.hall2 z3 h with h1 | h1 | h1; exact hz3U (by simp [U, h1]); exact hz3U (by simp [U, h1]); exact hz3_ne_w0 (h1.trans heq02.symm)
  have hn_v2_w1 : ¬ G.Adj c.v2 c.w1 := fun h => by
    rcases c.hall2 c.w1 h with h1 | h1 | h1; exact c.hw1_off.2.2.2 h1; exact c.hw1_off.2.1 h1; exact c.hw12 h1
  have hn_v2_z1 : ¬ G.Adj c.v2 z1 := fun h => by
    rcases c.hall2 z1 h with h1 | h1 | h1; exact hz1U (by simp [U, h1]); exact hz1U (by simp [U, h1]); exact hz1_ne_w0 (h1.trans heq02.symm)
  have hn_v3_w1 : ¬ G.Adj c.v3 c.w1 := fun h => by
    rcases c.hall3 c.w1 h with h1 | h1 | h1; exact c.hw1_off.1 h1; exact c.hw1_off.2.2.1 h1; exact hne13 h1
  have hn_v3_z1 : ¬ G.Adj c.v3 z1 := fun h => by
    rcases c.hall3 z1 h with h1 | h1 | h1 <;> exact hz1U (by simp [U, h1])
  have hS_fw0 : ∀ u : V, u ∈ U → (∀ z, G.Adj u z → z ≠ c.w0 → z ∈ U) →
      ¬ G.Adj u c.w1 → ¬ G.Adj u z1 → ¬ G.Adj u c.w3 → ¬ G.Adj u z3 →
      u ≠ c.w1 → u ≠ c.w3 →
      7 ≤ (availAfter G U φ outs d s(u, c.w0)).card := by
    intro u hu hoth hnw1 hnz1 hnw3 hnz3 hu1 hu3
    have hns0 : ¬ G.Adj c.w0 z1 → ¬ sees G s(u, c.w0) (outs 0) := fun hn =>
      not_sees_mk ⟨hu1, hnw1⟩ ⟨fun h => hz1U (h ▸ hu), hnz1⟩ ⟨c.hw01, hn01⟩ ⟨hz1_ne_w0.symm, hn⟩
    have hns1 : ¬ G.Adj c.w0 z3 → ¬ sees G s(u, c.w0) (outs 1) := fun hn =>
      not_sees_mk ⟨hu3, hnw3⟩ ⟨fun h => hz3U (h ▸ hu), hnz3⟩ ⟨c.hw30.symm, hn03⟩ ⟨hz3_ne_w0.symm, hn⟩
    have hcard_f := card_availAfter_ge G U φ outs d s(u, c.w0)
    by_cases h1 : G.Adj c.w0 z1
    · have hnot3 : ¬ G.Adj c.w0 z3 := fun h3 => by
        have hsub : ({z1, z3} : Finset V) ⊆ (deleteVerts G U).neighborFinset c.w0 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl; exact ⟨h1, hw0U, hz1U⟩; exact ⟨h3, hw0U, hz3U⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hz13, SimpleGraph.card_neighborFinset_eq_degree] at this; omega
      have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, c.w0) f)).card ≤ 2 := by
        have hp := card_seeing_pendant G U u c.w0 hu hw0U hoth
        have hN : (deleteVerts G U).neighborFinset c.w0 = {z1} := by
          have hz1_mem : z1 ∈ (deleteVerts G U).neighborFinset c.w0 :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨h1, hw0U, hz1U⟩
          have hcard1 : ((deleteVerts G U).neighborFinset c.w0).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            have hpos : 0 < ((deleteVerts G U).neighborFinset c.w0).card := Finset.card_pos.mpr ⟨z1, hz1_mem⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos; omega
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
          rw [hy] at hz1_mem ⊢; rw [Finset.mem_singleton.mp hz1_mem]
        rw [hN, Finset.sum_singleton] at hp; omega
      have ha8 := card_avail_ge G U φ s(u, c.w0) 2 hsee
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w0) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w0) (outs j)) ⊆ {0} := by
          intro j hj; simp only [Finset.mem_singleton]
          fin_cases j; rfl; exact absurd (Finset.mem_filter.mp hj).2 (hns1 hnot3)
        simpa using Finset.card_le_card hsub
      omega
    · by_cases h3 : G.Adj c.w0 z3
      · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, c.w0) f)).card ≤ 2 := by
          have hp := card_seeing_pendant G U u c.w0 hu hw0U hoth
          have hN : (deleteVerts G U).neighborFinset c.w0 = {z3} := by
            have hz3_mem : z3 ∈ (deleteVerts G U).neighborFinset c.w0 :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨h3, hw0U, hz3U⟩
            have hcard1 : ((deleteVerts G U).neighborFinset c.w0).card = 1 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]
              have hpos : 0 < ((deleteVerts G U).neighborFinset c.w0).card := Finset.card_pos.mpr ⟨z3, hz3_mem⟩
              rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos; omega
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
            rw [hy] at hz3_mem ⊢; rw [Finset.mem_singleton.mp hz3_mem]
          rw [hN, Finset.sum_singleton] at hp; omega
        have ha8 := card_avail_ge G U φ s(u, c.w0) 2 hsee
        have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w0) (outs j))).card ≤ 1 := by
          have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w0) (outs j)) ⊆ {1} := by
            intro j hj; simp only [Finset.mem_singleton]
            fin_cases j; exact absurd (Finset.mem_filter.mp hj).2 (hns0 h1); rfl
          simpa using Finset.card_le_card hsub
        omega
      · have ha7 := avail_pendant_ge hG U φ u c.w0 hu hw0U hoth hd_w0
        have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w0) (outs j))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; fin_cases j; exact hns0 h1; exact hns1 h3
        omega
  have hS_cycle : ∀ i : Fin 4, 8 ≤ (S ⟨i.val, by omega⟩).card := by
    intro i; fin_cases i
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v0, c.v1) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v0 c.v1 {c.w0} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
          · rcases c.hall1 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU)
        simpa using this.trans hd_w0
      have ha9 := card_avail_ge G U φ s(c.v0, c.v1) 1 hsee
      have hns : ¬ sees G s(c.v0, c.v1) (outs 1) := not_sees_mk
        ⟨c.hw3_off.1.symm, hn_v0_w3⟩ ⟨fun h => hz3U (by simp [U, ← h]), hn_v0_z3⟩
        ⟨c.hw3_off.2.1.symm, hn_v1_w3⟩ ⟨fun h => hz3U (by simp [U, ← h]), hn_v1_z3⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v0, c.v1) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(c.v0, c.v1) (outs j)) ⊆ {0} := by
          intro j hj; simp only [Finset.mem_singleton]
          fin_cases j; rfl; exact absurd (Finset.mem_filter.mp hj).2 hns
        simpa using Finset.card_le_card hsub
      have hc := card_availAfter_ge G U φ outs d s(c.v0, c.v1); change 8 ≤ (availAfter G U φ outs d s(c.v0, c.v1)).card; omega
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v1, c.v2) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v1 c.v2 {c.w0} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall1 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases c.hall2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact heq02.symm)
        simpa using this.trans hd_w0
      have ha9 := card_avail_ge G U φ s(c.v1, c.v2) 1 hsee
      have hns : ¬ sees G s(c.v1, c.v2) (outs 1) := not_sees_mk
        ⟨c.hw3_off.2.1.symm, hn_v1_w3⟩ ⟨fun h => hz3U (by simp [U, ← h]), hn_v1_z3⟩
        ⟨c.hw3_off.2.2.1.symm, hn_v2_w3⟩ ⟨fun h => hz3U (by simp [U, ← h]), hn_v2_z3⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v1, c.v2) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(c.v1, c.v2) (outs j)) ⊆ {0} := by
          intro j hj; simp only [Finset.mem_singleton]
          fin_cases j; rfl; exact absurd (Finset.mem_filter.mp hj).2 hns
        simpa using Finset.card_le_card hsub
      have hc := card_availAfter_ge G U φ outs d s(c.v1, c.v2); change 8 ≤ (availAfter G U φ outs d s(c.v1, c.v2)).card; omega
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v2, c.v3) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v2 c.v3 {c.w0} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact heq02.symm
          · rcases c.hall3 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU)
        simpa using this.trans hd_w0
      have ha9 := card_avail_ge G U φ s(c.v2, c.v3) 1 hsee
      have hns : ¬ sees G s(c.v2, c.v3) (outs 0) := not_sees_mk
        ⟨c.hw1_off.2.2.1.symm, hn_v2_w1⟩ ⟨fun h => hz1U (by simp [U, ← h]), hn_v2_z1⟩
        ⟨c.hw1_off.2.2.2.symm, hn_v3_w1⟩ ⟨fun h => hz1U (by simp [U, ← h]), hn_v3_z1⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v2, c.v3) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(c.v2, c.v3) (outs j)) ⊆ {1} := by
          intro j hj; simp only [Finset.mem_singleton]
          fin_cases j; exact absurd (Finset.mem_filter.mp hj).2 hns; rfl
        simpa using Finset.card_le_card hsub
      have hc := card_availAfter_ge G U φ outs d s(c.v2, c.v3); change 8 ≤ (availAfter G U φ outs d s(c.v2, c.v3)).card; omega
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v3, c.v0) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v3 c.v0 {c.w0} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall3 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases c.hall0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
        simpa using this.trans hd_w0
      have ha9 := card_avail_ge G U φ s(c.v3, c.v0) 1 hsee
      have hns : ¬ sees G s(c.v3, c.v0) (outs 0) := not_sees_mk
        ⟨c.hw1_off.2.2.2.symm, hn_v3_w1⟩ ⟨fun h => hz1U (by simp [U, ← h]), hn_v3_z1⟩
        ⟨c.hw1_off.1.symm, hn_v0_w1⟩ ⟨fun h => hz1U (by simp [U, ← h]), hn_v0_z1⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v3, c.v0) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(c.v3, c.v0) (outs j)) ⊆ {1} := by
          intro j hj; simp only [Finset.mem_singleton]
          fin_cases j; exact absurd (Finset.mem_filter.mp hj).2 hns; rfl
        simpa using Finset.card_le_card hsub
      have hc := card_availAfter_ge G U φ outs d s(c.v3, c.v0); change 8 ≤ (availAfter G U φ outs d s(c.v3, c.v0)).card; omega
  have hS4 : 7 ≤ (S 4).card := hS_fw0 c.v0 (by simp [U])
    (fun z hz hne => by rcases c.hall0 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne)
    hn_v0_w1 hn_v0_z1 hn_v0_w3 hn_v0_z3 c.hw1_off.1.symm c.hw3_off.1.symm
  have hS5 : 7 ≤ (S 5).card := hS_fw0 c.v2 (by simp [U])
    (fun z hz hne => by rcases c.hall2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd heq02.symm hne)
    hn_v2_w1 hn_v2_z1 hn_v2_w3 hn_v2_z3 c.hw1_off.2.2.1.symm c.hw3_off.2.2.1.symm
  have hS6 : 6 ≤ (S 6).card := by
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v1, c.w1) f)).card ≤ 2 := by
      have := card_seeing_le_sum G U c.v1 c.w1 {z1} (fun y hyU hy => by
        rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
        · exact absurd (by simp [U]) hyU
        · exact absurd (by simp [U]) hyU
        · rcases c.hall1 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
        · rcases hall_w1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
      simpa using this.trans hd_z1
    have ha8 := card_avail_ge G U φ s(c.v1, c.w1) 2 hsee
    have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v1, c.w1) (outs j))).card ≤ 2 := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v1, c.w1) (outs j)))
    have hc := card_availAfter_ge G U φ outs d s(c.v1, c.w1); change 6 ≤ (availAfter G U φ outs d s(c.v1, c.w1)).card; omega
  have hS7 : 6 ≤ (S 7).card := by
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v3, c.w3) f)).card ≤ 2 := by
      have := card_seeing_le_sum G U c.v3 c.w3 {z3} (fun y hyU hy => by
        rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
        · exact absurd (by simp [U]) hyU
        · exact absurd (by simp [U]) hyU
        · rcases c.hall3 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
        · rcases hall_w3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
      simpa using this.trans hd_z3
    have ha8 := card_avail_ge G U φ s(c.v3, c.w3) 2 hsee
    have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v3, c.w3) (outs j))).card ≤ 2 := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v3, c.w3) (outs j)))
    have hc := card_availAfter_ge G U φ outs d s(c.v3, c.w3); change 6 ≤ (availAfter G U φ outs d s(c.v3, c.w3)).card; omega
  have hS8 : 4 ≤ (S 8).card := by
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.w1, c.w3) f)).card ≤ 4 := by
      have := card_seeing_le_sum G U c.w1 c.w3 {z1, z3} (fun y hyU hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hy with rfl | rfl | h | h
        · exact absurd (by simp [U]) hyU
        · exact absurd (by simp [U]) hyU
        · rcases hall_w1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl
        · rcases hall_w3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
      rw [Finset.sum_pair hz13] at this; omega
    have ha6 := card_avail_ge G U φ s(c.w1, c.w3) 4 hsee
    have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.w1, c.w3) (outs j))).card ≤ 2 := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin 2 => sees G s(c.w1, c.w3) (outs j)))
    have hc := card_availAfter_ge G U φ outs d s(c.w1, c.w3); change 4 ≤ (availAfter G U φ outs d s(c.w1, c.w3)).card; omega
  have hSbd : ∀ i : Fin 9, (if i.val < 4 then 8 else if i.val < 6 then 7 else if i.val < 8 then 6 else 4) ≤ (S i).card := by
    intro i; fin_cases i
    · exact hS_cycle 0
    · exact hS_cycle 1
    · exact hS_cycle 2
    · exact hS_cycle 3
    · exact hS4
    · exact hS5
    · exact hS6
    · exact hS7
    · exact hS8
  have hns84 : ¬ sees G (es 8) (es 4) := not_sees_mk
    ⟨c.hw1_off.1, fun h => hn_v0_w1 h.symm⟩ ⟨c.hw01.symm, fun h => hn01 h.symm⟩
    ⟨c.hw3_off.1, fun h => hn_v0_w3 h.symm⟩ ⟨c.hw30, fun h => hn03 h.symm⟩
  rcases hall_or_bad S with ⟨a, hinj, hmem⟩ | ⟨I, hbad⟩
  · exact hG.no_col (extend_coloring_with_outer hφ es outs hcov d hdmem
      (fun j1 j2 hne _ hce => hne (congrArg outs (hdinj hce)))
      a hmem (fun i1 i2 hne _ hce => hne (congrArg es (hinj hce))))
  · have h4 : 4 < I.card := hall_bad_not_le hbad (T := ∅) (k := 4)
      (fun i _ => by have := hSbd i; split_ifs at this <;> omega) (by simp only [Finset.card_empty]; omega)
    have h6 : 6 < I.card := hall_bad_not_le hbad (T := {8}) (k := 6)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> simp at hi <;> omega) (by simp only [Finset.card_singleton]; omega)
    have h7 : 7 < I.card := hall_bad_not_le hbad (T := {6, 7, 8}) (k := 7)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> simp at hi <;> omega)
      (by have : ({6, 7, 8} : Finset (Fin 9)).card = 3 := (by simp); omega)
    have h8 : 8 < I.card := hall_bad_not_le hbad (T := {4, 5, 6, 7, 8}) (k := 8)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> simp at hi <;> omega)
      (by have : ({4, 5, 6, 7, 8} : Finset (Fin 9)).card = 5 := (by simp); omega)
    have hI9 : I.card = 9 := by have := Finset.card_le_univ I; simp at this; omega
    have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI9)
    obtain ⟨α, hα⟩ := hall_pair_inter S hbad (hIu ▸ Finset.mem_univ 8) (hIu ▸ Finset.mem_univ 4) (by omega)
    rw [Finset.mem_inter] at hα
    rcases hall_subtype_or_bad (fun i : Fin 9 => i ≠ 8 ∧ i ≠ 4) (fun i => (S i).erase α) with ⟨f, hfinj, hfmem⟩ | ⟨J, hJbad⟩
    · obtain ⟨a, haS, hap⟩ := color_with_one_pair hα.1 hα.2 f hfinj hfmem
      exact hG.no_col (extend_coloring_with_outer hφ es outs hcov d hdmem
        (fun j1 j2 hne _ hce => hne (congrArg outs (hdinj hce)))
        a haS fun i1 i2 hne hsee hce => by
          have hij : i1 ≠ i2 := fun h => hne (congrArg es h)
          rcases hap i1 i2 hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hns84 hsee
          · exact hns84 (sees_symm hsee))
    · have h5 : 5 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α) hJbad (T := ∅) (k := 5) (fun i hi _ => by
        have hSi := hSbd i; have := card_erase_ge (S i) α; fin_cases i <;> dsimp at * <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
      have h6' : 6 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α) hJbad (T := {6, 7}) (k := 6) (fun i hi hT => by
        have hSi := hSbd i; have := card_erase_ge (S i) α; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
        (by have : ({6, 7} : Finset (Fin 9)).card = 2 := (by simp); omega)
      have h7' : 7 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α) hJbad (T := {5, 6, 7}) (k := 7) (fun i hi hT => by
        have hSi := hSbd i; have := card_erase_ge (S i) α; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
        (by have : ({5, 6, 7} : Finset (Fin 9)).card = 3 := (by simp); omega)
      have hJle := card_subtype_le_compl J ({8, 4} : Finset (Fin 9)) (fun i hi => by simp [hi.1, hi.2])
      have : ({8, 4} : Finset (Fin 9)).card = 2 := by simp
      omega

private lemma no_C4_D {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G)
    (hne02 : c.w0 ≠ c.w2) (hne13 : c.w1 ≠ c.w3)
    (hn02 : ¬ G.Adj c.w0 c.w2) (hn13 : ¬ G.Adj c.w1 c.w3) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3}
  have hw0U : c.w0 ∉ U := by simp [U, c.hw0_off]
  have hw1U : c.w1 ∉ U := by simp [U, c.hw1_off]
  have hw2U : c.w2 ∉ U := by simp [U, c.hw2_off]
  have hw3U : c.w3 ∉ U := by simp [U, c.hw3_off]
  have hd0 : (deleteVerts G U).degree c.w0 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) c.hw0.symm
  have hd1 : (deleteVerts G U).degree c.w1 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) c.hw1.symm
  have hd2 : (deleteVerts G U).degree c.w2 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) c.hw2.symm
  have hd3 : (deleteVerts G U).degree c.w3 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) c.hw3.symm
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let es : Fin 8 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v1, c.w1), s(c.v2, c.w2), s(c.v3, c.w3)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact ⟨0, by simpa [es] using hz.symm⟩
      · exact ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨1, by simpa [es] using hz.symm⟩
      · exact ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact ⟨3, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨7, by simpa [es] using hz.symm⟩
  have hcap : ∀ i : Fin 8, tgtC4D i < (avail G U φ (es i)).card := by
    intro i; fin_cases i
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v0, c.v1) f)).card ≤ 4 := by
        have := card_seeing_le_sum G U c.v0 c.v1 {c.w0, c.w1} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl
          · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
        rw [Finset.sum_pair c.hw01] at this; omega
      have := card_avail_ge G U φ s(c.v0, c.v1) 4 hsee; change 5 < (avail G U φ s(c.v0, c.v1)).card; omega
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v1, c.v2) f)).card ≤ 4 := by
        have := card_seeing_le_sum G U c.v1 c.v2 {c.w1, c.w2} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl
          · rcases c.hall2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
        rw [Finset.sum_pair c.hw12] at this; omega
      have := card_avail_ge G U φ s(c.v1, c.v2) 4 hsee; change 4 < (avail G U φ s(c.v1, c.v2)).card; omega
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v2, c.v3) f)).card ≤ 4 := by
        have := card_seeing_le_sum G U c.v2 c.v3 {c.w2, c.w3} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl
          · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
        rw [Finset.sum_pair c.hw23] at this; omega
      have := card_avail_ge G U φ s(c.v2, c.v3) 4 hsee; change 3 < (avail G U φ s(c.v2, c.v3)).card; omega
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v3, c.v0) f)).card ≤ 4 := by
        have := card_seeing_le_sum G U c.v3 c.v0 {c.w3, c.w0} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl
          · rcases c.hall0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
        rw [Finset.sum_pair c.hw30] at this; omega
      have := card_avail_ge G U φ s(c.v3, c.v0) 4 hsee; change 2 < (avail G U φ s(c.v3, c.v0)).card; omega
    · have := avail_pendant_ge hG U φ c.v0 c.w0 (by simp [U]) hw0U
        (fun z hz hne => by rcases c.hall0 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd0
      change 3 < (avail G U φ s(c.v0, c.w0)).card; omega
    · have := avail_pendant_ge hG U φ c.v1 c.w1 (by simp [U]) hw1U
        (fun z hz hne => by rcases c.hall1 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd1
      change 3 < (avail G U φ s(c.v1, c.w1)).card; omega
    · have := avail_pendant_ge hG U φ c.v2 c.w2 (by simp [U]) hw2U
        (fun z hz hne => by rcases c.hall2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd2
      change 3 < (avail G U φ s(c.v2, c.w2)).card; omega
    · have := avail_pendant_ge hG U φ c.v3 c.w3 (by simp [U]) hw3U
        (fun z hz hne => by rcases c.hall3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd3
      change 3 < (avail G U φ s(c.v3, c.w3)).card; omega
  have hns46 : ¬ sees G (es 4) (es 6) := not_sees_mk ⟨c.hv02, c.hn02⟩
    ⟨c.hw2_off.1.symm, fun h => by
      rcases c.hall0 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.1 h1; exact c.hw2_off.2.2.2 h1; exact hne02 h1.symm⟩
    ⟨c.hw0_off.2.2.1, fun h => by
      rcases c.hall2 c.w0 h.symm with h1 | h1 | h1; exact c.hw0_off.2.2.2 h1; exact c.hw0_off.2.1 h1; exact hne02 h1⟩
    ⟨hne02, hn02⟩
  have hns57 : ¬ sees G (es 5) (es 7) := not_sees_mk ⟨c.hv13, c.hn13⟩
    ⟨c.hw3_off.2.1.symm, fun h => by
      rcases c.hall1 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.1 h1; exact c.hw3_off.1 h1; exact hne13 h1.symm⟩
    ⟨c.hw1_off.2.2.2, fun h => by
      rcases c.hall3 c.w1 h.symm with h1 | h1 | h1; exact c.hw1_off.1 h1; exact c.hw1_off.2.2.1 h1; exact hne13 h1⟩
    ⟨hne13, hn13⟩
  obtain ⟨a, haS, hap⟩ := cn_coloring_from_poly pairsC4D tgtC4D (by decide) cert_C4D
    (fun i => avail G U φ (es i)) hcap
  exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee => by
    have hij : i ≠ j := fun h => hne (congrArg es h)
    have h46 : ¬ (i = 4 ∧ j = 6) := fun ⟨hi, hj⟩ => hns46 (hi ▸ hj ▸ hsee)
    have h64 : ¬ (i = 6 ∧ j = 4) := fun ⟨hi, hj⟩ => hns46 (sees_symm (hi ▸ hj ▸ hsee))
    have h57 : ¬ (i = 5 ∧ j = 7) := fun ⟨hi, hj⟩ => hns57 (hi ▸ hj ▸ hsee)
    have h75 : ¬ (i = 7 ∧ j = 5) := fun ⟨hi, hj⟩ => hns57 (sees_symm (hi ▸ hj ▸ hsee))
    rcases pairsC4D_complete i j hij h46 h64 h57 h75 with h | h
    · exact hap (i, j) h
    · exact (hap (j, i) h).symm)
/-! ### Part 3I: Case E (`w0..w3` distinct, `w0 ~ w2`, `w1 ≁ w3`) -/

private lemma no_C4_E0 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G)
    (hne02 : c.w0 ≠ c.w2) (hne13 : c.w1 ≠ c.w3)
    (_hadj02 : G.Adj c.w0 c.w2) (hn13 : ¬ G.Adj c.w1 c.w3)
    {z0 z2 : V} (hz0 : G.Adj c.w0 z0) (hz2 : G.Adj c.w2 z2)
    (hall_w0 : ∀ z, G.Adj c.w0 z → z = c.v0 ∨ z = c.w2 ∨ z = z0)
    (hall_w2 : ∀ z, G.Adj c.w2 z → z = c.v2 ∨ z = c.w0 ∨ z = z2)
    (hz0U : z0 ∉ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w2} : Finset V))
    (hz2U : z2 ∉ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w2} : Finset V))
    (hz02 : z0 ≠ z2)
    (hz0_w1 : z0 ≠ c.w1) (hz0_w3 : z0 ≠ c.w3)
    (hz2_w1 : z2 ≠ c.w1) (hz2_w3 : z2 ≠ c.w3) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3, c.w0, c.w2}
  have hw1U : c.w1 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨c.hw1_off.1, c.hw1_off.2.1, c.hw1_off.2.2.1, c.hw1_off.2.2.2, c.hw01.symm, c.hw12⟩
  have hw3U : c.w3 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨c.hw3_off.1, c.hw3_off.2.1, c.hw3_off.2.2.1, c.hw3_off.2.2.2, c.hw30, c.hw23.symm⟩
  have hd_w1 : (deleteVerts G U).degree c.w1 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) c.hw1.symm
  have hd_w3 : (deleteVerts G U).degree c.w3 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) c.hw3.symm
  have hd_z0 : (deleteVerts G U).degree z0 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz0.symm
  have hd_z2 : (deleteVerts G U).degree z2 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz2.symm
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let W1 := forbidAt G U φ c.w1
  let W3 := forbidAt G U φ c.w3
  let Z0 := forbidAt G U φ z0
  let Z2 := forbidAt G U φ z2
  have hW1 : W1.card ≤ 2 := (card_forbidAt_le G U φ c.w1).trans hd_w1
  have hW3 : W3.card ≤ 2 := (card_forbidAt_le G U φ c.w3).trans hd_w3
  have hZ0 : Z0.card ≤ 2 := (card_forbidAt_le G U φ z0).trans hd_z0
  have hZ2 : Z2.card ≤ 2 := (card_forbidAt_le G U φ z2).trans hd_z2
  -- Subsets of `avail` for inner edges
  have hsub_e0 : Finset.univ \ W1 ⊆ avail G U φ s(c.v0, c.v1) := by
    simpa [W1] using sdiff_biUnion_forbidAt_subset_avail G U φ c.v0 c.v1 {c.w1} (fun y hyU hy => by
      rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
      · exact absurd (by simp [U]) hyU
      · exact absurd (by simp [U]) hyU
      · rcases c.hall0 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
      · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
  have hsub_e1 : Finset.univ \ W1 ⊆ avail G U φ s(c.v1, c.v2) := by
    simpa [W1] using sdiff_biUnion_forbidAt_subset_avail G U φ c.v1 c.v2 {c.w1} (fun y hyU hy => by
      rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
      · exact absurd (by simp [U]) hyU
      · exact absurd (by simp [U]) hyU
      · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
      · rcases c.hall2 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU)
  have hsub_e2 : Finset.univ \ W3 ⊆ avail G U φ s(c.v2, c.v3) := by
    simpa [W3] using sdiff_biUnion_forbidAt_subset_avail G U φ c.v2 c.v3 {c.w3} (fun y hyU hy => by
      rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
      · exact absurd (by simp [U]) hyU
      · exact absurd (by simp [U]) hyU
      · rcases c.hall2 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
      · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
  have hsub_e3 : Finset.univ \ W3 ⊆ avail G U φ s(c.v3, c.v0) := by
    simpa [W3] using sdiff_biUnion_forbidAt_subset_avail G U φ c.v3 c.v0 {c.w3} (fun y hyU hy => by
      rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
      · exact absurd (by simp [U]) hyU
      · exact absurd (by simp [U]) hyU
      · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
      · rcases c.hall0 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU)
  have hsub_f0 : Finset.univ \ Z0 ⊆ avail G U φ s(c.v0, c.w0) := by
    simpa [Z0] using sdiff_biUnion_forbidAt_subset_avail G U φ c.v0 c.w0 {z0} (fun y hyU hy => by
      rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
      · exact absurd (by simp [U]) hyU
      · exact absurd (by simp [U]) hyU
      · rcases c.hall0 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
      · rcases hall_w0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
  have hsub_f2 : Finset.univ \ Z2 ⊆ avail G U φ s(c.v2, c.w2) := by
    simpa [Z2] using sdiff_biUnion_forbidAt_subset_avail G U φ c.v2 c.w2 {z2} (fun y hyU hy => by
      rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
      · exact absurd (by simp [U]) hyU
      · exact absurd (by simp [U]) hyU
      · rcases c.hall2 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
      · rcases hall_w2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
  have hsub_g : Finset.univ \ (Z0 ∪ Z2) ⊆ avail G U φ s(c.w0, c.w2) := by
    have := sdiff_biUnion_forbidAt_subset_avail G U φ c.w0 c.w2 {z0, z2} (fun y hyU hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
      · exact absurd (by simp [U]) hyU
      · exact absurd (by simp [U]) hyU
      · rcases hall_w0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl
      · rcases hall_w2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
    simpa [Z0, Z2, Finset.biUnion_insert, Finset.biUnion_singleton] using this
  have ha_f1 : 4 ≤ (avail G U φ s(c.v1, c.w1)).card := avail_pendant_ge hG U φ c.v1 c.w1 (by simp [U]) hw1U
    (fun z hz hne => by rcases c.hall1 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_w1
  have ha_f3 : 4 ≤ (avail G U φ s(c.v3, c.w3)).card := avail_pendant_ge hG U φ c.v3 c.w3 (by simp [U]) hw3U
    (fun z hz hne => by rcases c.hall3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_w3
  have ha_h0 : 4 ≤ (avail G U φ s(c.w0, z0)).card := avail_pendant_ge hG U φ c.w0 z0 (by simp [U]) hz0U
    (fun z hz hne => by rcases hall_w0 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z0
  have ha_h2 : 4 ≤ (avail G U φ s(c.w2, z2)).card := avail_pendant_ge hG U φ c.w2 z2 (by simp [U]) hz2U
    (fun z hz hne => by rcases hall_w2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z2
  -- Cover of all 11 edges incident to U
  let es : Fin 11 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v2, c.w2), s(c.w0, c.w2), s(c.v1, c.w1), s(c.v3, c.w3), s(c.w0, z0), s(c.w2, z2)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact ⟨0, by simpa [es] using hz.symm⟩
      · exact ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨1, by simpa [es] using hz.symm⟩
      · exact ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨7, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact ⟨3, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨8, by simpa [es] using hz.symm⟩
    · rcases hall_w0 z hadjz with rfl | rfl | rfl
      · exact ⟨4, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es] using hz.symm⟩
      · exact ⟨9, by simpa [es] using hz.symm⟩
    · rcases hall_w2 z hadjz with rfl | rfl | rfl
      · exact ⟨5, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨10, by simpa [es] using hz.symm⟩
  -- Non-seeing pairs: (0, 10), (1, 9), and pairwise among {6, 7, 8}
  have hns_0_10 : ¬ sees G (es 0) (es 10) := not_sees_mk
    ⟨c.hw2_off.1.symm, fun h => by rcases c.hall0 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.1 h1; exact c.hw2_off.2.2.2 h1; exact hne02 h1.symm⟩
    ⟨fun h => hz2U (by simp [← h]), fun h => by rcases c.hall0 z2 h with h1 | h1 | h1 <;> exact hz2U (by simp [h1])⟩
    ⟨c.hw2_off.2.1.symm, fun h => by rcases c.hall1 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.2.1 h1; exact c.hw2_off.1 h1; exact c.hw12 h1.symm⟩
    ⟨fun h => hz2U (by simp [← h]), fun h => by rcases c.hall1 z2 h with h1 | h1 | h1; exact hz2U (by simp [h1]); exact hz2U (by simp [h1]); exact hz2_w1 h1⟩
  have hns_1_9 : ¬ sees G (es 1) (es 9) := not_sees_mk
    ⟨c.hw0_off.2.1.symm, fun h => by rcases c.hall1 c.w0 h with h1 | h1 | h1; exact c.hw0_off.2.2.1 h1; exact c.hw0_off.1 h1; exact c.hw01 h1⟩
    ⟨fun h => hz0U (by simp [← h]), fun h => by rcases c.hall1 z0 h with h1 | h1 | h1; exact hz0U (by simp [h1]); exact hz0U (by simp [h1]); exact hz0_w1 h1⟩
    ⟨c.hw0_off.2.2.1.symm, fun h => by rcases c.hall2 c.w0 h with h1 | h1 | h1; exact c.hw0_off.2.2.2 h1; exact c.hw0_off.2.1 h1; exact hne02 h1⟩
    ⟨fun h => hz0U (by simp [← h]), fun h => by rcases c.hall2 z0 h with h1 | h1 | h1 <;> exact hz0U (by simp [h1])⟩
  have hns_6_7 : ¬ sees G (es 6) (es 7) := not_sees_mk
    ⟨c.hw0_off.2.1, fun h => by rcases hall_w0 c.v1 h with h1 | h1 | h1; exact c.hv01.symm h1; exact c.hw2_off.2.1 h1.symm; exact hz0U (by simp [h1])⟩
    ⟨c.hw01, fun h => by rcases hall_w0 c.w1 h with h1 | h1 | h1; exact c.hw1_off.1 h1; exact c.hw12 h1; exact hz0_w1 h1.symm⟩
    ⟨c.hw2_off.2.1, fun h => by rcases hall_w2 c.v1 h with h1 | h1 | h1; exact c.hv12 h1; exact c.hw0_off.2.1 h1.symm; exact hz2U (by simp [h1])⟩
    ⟨c.hw12.symm, fun h => by rcases hall_w2 c.w1 h with h1 | h1 | h1; exact c.hw1_off.2.2.1 h1; exact c.hw01.symm h1; exact hz2_w1 h1.symm⟩
  have hns_6_8 : ¬ sees G (es 6) (es 8) := not_sees_mk
    ⟨c.hw0_off.2.2.2, fun h => by rcases hall_w0 c.v3 h with h1 | h1 | h1; exact c.hv03.symm h1; exact c.hw2_off.2.2.2 h1.symm; exact hz0U (by simp [h1])⟩
    ⟨c.hw30.symm, fun h => by rcases hall_w0 c.w3 h with h1 | h1 | h1; exact c.hw3_off.1 h1; exact c.hw23.symm h1; exact hz0_w3 h1.symm⟩
    ⟨c.hw2_off.2.2.2, fun h => by rcases hall_w2 c.v3 h with h1 | h1 | h1; exact c.hv23.symm h1; exact c.hw0_off.2.2.2 h1.symm; exact hz2U (by simp [h1])⟩
    ⟨c.hw23, fun h => by rcases hall_w2 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.1 h1; exact c.hw30 h1; exact hz2_w3 h1.symm⟩
  have hns_7_8 : ¬ sees G (es 7) (es 8) := not_sees_mk ⟨c.hv13, c.hn13⟩
    ⟨c.hw3_off.2.1.symm, fun h => by rcases c.hall1 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.1 h1; exact c.hw3_off.1 h1; exact hne13 h1.symm⟩
    ⟨c.hw1_off.2.2.2, fun h => by rcases c.hall3 c.w1 h.symm with h1 | h1 | h1; exact c.hw1_off.1 h1; exact c.hw1_off.2.2.1 h1; exact hne13 h1⟩
    ⟨hne13, hn13⟩
  -- Step E0.1 & E0.2: pick d2 ∈ avail(h2) \ W1, d0 ∈ avail(h0) \ (W1 ∪ {d2})
  have hne_d2 : (avail G U φ s(c.w2, z2) \ W1).Nonempty :=
    Finset.card_pos.mp (by have := card_sdiff_ge (avail G U φ s(c.w2, z2)) W1; omega)
  obtain ⟨d2, hd2⟩ := hne_d2
  rw [Finset.mem_sdiff] at hd2
  have hne_d0 : (avail G U φ s(c.w0, z0) \ insert d2 W1).Nonempty :=
    Finset.card_pos.mp (by
      have h1 := card_sdiff_ge (avail G U φ s(c.w0, z0)) (insert d2 W1)
      have h2 := Finset.card_insert_le d2 W1
      omega)
  obtain ⟨d0, hd0⟩ := hne_d0
  rw [Finset.mem_sdiff, Finset.mem_insert] at hd0
  push Not at hd0
  have hd02 : d0 ≠ d2 := hd0.2.1
  let Uc : Finset (Fin 10) := Finset.univ \ {d0, d2}
  have hUc : Uc.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hd02]
  let Sg : Finset (Fin 10) := Uc \ (Z0 ∪ Z2)
  let Sf1 : Finset (Fin 10) := avail G U φ s(c.v1, c.w1) ∩ Uc
  let Sf3 : Finset (Fin 10) := avail G U φ s(c.v3, c.w3) ∩ Uc
  have hSg_card : 4 ≤ Sg.card := by
    have h1 := card_sdiff_ge Uc (Z0 ∪ Z2); have h2 := Finset.card_union_le Z0 Z2
    change 4 ≤ (Uc \ (Z0 ∪ Z2)).card; omega
  have hSf1_card : 2 ≤ Sf1.card := by
    have h1 : avail G U φ s(c.v1, c.w1) \ {d0, d2} ⊆ Sf1 := by
      intro x hx; rw [Finset.mem_sdiff] at hx
      exact Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx.2⟩⟩
    have h2 := Finset.card_le_card h1
    have h3 := card_sdiff_ge (avail G U φ s(c.v1, c.w1)) {d0, d2}
    have h4 : ({d0, d2} : Finset (Fin 10)).card = 2 := Finset.card_pair hd02
    omega
  have hSf3_card : 2 ≤ Sf3.card := by
    have h1 : avail G U φ s(c.v3, c.w3) \ {d0, d2} ⊆ Sf3 := by
      intro x hx; rw [Finset.mem_sdiff] at hx
      exact Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx.2⟩⟩
    have h2 := Finset.card_le_card h1
    have h3 := card_sdiff_ge (avail G U φ s(c.v3, c.w3)) {d0, d2}
    have h4 : ({d0, d2} : Finset (Fin 10)).card = 2 := Finset.card_pair hd02
    omega
  -- Helper to assemble the 11-edge coloring from cg ∈ Sg, c1 ∈ Sf1, c3 ∈ Sf3, and 4 distinct colors in Uc \ {cg, c1, c3}
  have finish_E0 : ∀ (cg c1 c3 : Fin 10), cg ∈ Sg → c1 ∈ Sf1 → c3 ∈ Sf3 →
      ∀ (t : Fin 4 → Fin 10), Function.Injective t →
        t 0 ∈ (Uc \ {cg, c1, c3}) \ W3 → t 1 ∈ (Uc \ {cg, c1, c3}) \ W3 →
        t 2 ∈ (Uc \ {cg, c1, c3}) \ Z0 → t 3 ∈ (Uc \ {cg, c1, c3}) \ Z2 → False := by
    intro cg c1 c3 hcg hc1 hc3 t htinj ht0 ht1 ht2 ht3
    let a : Fin 11 → Fin 10 := ![d2, d0, t 0, t 1, t 2, t 3, cg, c1, c3, d0, d2]
    have hcg_U : cg ∈ Uc := (Finset.mem_sdiff.mp hcg).1
    have hc1_U : c1 ∈ Uc := (Finset.mem_inter.mp hc1).2
    have hc3_U : c3 ∈ Uc := (Finset.mem_inter.mp hc3).2
    have ht_in : ∀ k : Fin 4, t k ∈ Uc \ {cg, c1, c3} := by
      intro k; fin_cases k
      · exact (Finset.mem_sdiff.mp ht0).1
      · exact (Finset.mem_sdiff.mp ht1).1
      · exact (Finset.mem_sdiff.mp ht2).1
      · exact (Finset.mem_sdiff.mp ht3).1
    have ha_mem : ∀ i : Fin 11, a i ∈ avail G U φ (es i) := by
      intro i; fin_cases i
      · exact hsub_e0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd2.2⟩)
      · exact hsub_e1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd0.2.2⟩)
      · exact hsub_e2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ht0).2⟩)
      · exact hsub_e3 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ht1).2⟩)
      · exact hsub_f0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ht2).2⟩)
      · exact hsub_f2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ht3).2⟩)
      · exact hsub_g (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hcg).2⟩)
      · exact (Finset.mem_inter.mp hc1).1
      · exact (Finset.mem_inter.mp hc3).1
      · exact hd0.1
      · exact hd2.1
    have hU_ne : ∀ x ∈ Uc, x ≠ d0 ∧ x ≠ d2 := fun x hx => by
      have := (Finset.mem_sdiff.mp hx).2; simp only [Finset.mem_insert, Finset.mem_singleton] at this; push Not at this; exact this
    have ht_ne : ∀ k : Fin 4, t k ≠ d0 ∧ t k ≠ d2 ∧ t k ≠ cg ∧ t k ≠ c1 ∧ t k ≠ c3 := fun k => by
      have h1 := Finset.mem_sdiff.mp (ht_in k)
      have h2 := hU_ne (t k) h1.1
      have h3 := h1.2; simp only [Finset.mem_insert, Finset.mem_singleton] at h3; push Not at h3
      exact ⟨h2.1, h2.2, h3.1, h3.2.1, h3.2.2⟩
    exact hG.no_col (extend_coloring_of_cover hφ es hcov a ha_mem fun i j hne hsee hce => by
      have hij : i ≠ j := fun h => hne (congrArg es h)
      have hcg_ne := hU_ne cg hcg_U
      have hc1_ne := hU_ne c1 hc1_U
      have hc3_ne := hU_ne c3 hc3_U
      have ha_t : ∀ k : Fin 4, a ⟨k.val + 2, by omega⟩ = t k := by intro k; fin_cases k <;> rfl
      have ha_not_d2 : ∀ p : Fin 11, p ≠ 0 → p ≠ 10 → a p ≠ d2 := by
        intro p h0 h10; fin_cases p
        · exact absurd rfl h0
        · exact hd02
        · exact (ht_ne 0).2.1
        · exact (ht_ne 1).2.1
        · exact (ht_ne 2).2.1
        · exact (ht_ne 3).2.1
        · exact hcg_ne.2
        · exact hc1_ne.2
        · exact hc3_ne.2
        · exact hd02
        · exact absurd rfl h10
      have ha_not_d0 : ∀ p : Fin 11, p ≠ 1 → p ≠ 9 → a p ≠ d0 := by
        intro p h1 h9; fin_cases p
        · exact hd02.symm
        · exact absurd rfl h1
        · exact (ht_ne 0).1
        · exact (ht_ne 1).1
        · exact (ht_ne 2).1
        · exact (ht_ne 3).1
        · exact hcg_ne.1
        · exact hc1_ne.1
        · exact hc3_ne.1
        · exact absurd rfl h9
        · exact hd02.symm
      have ha_t_ne : ∀ (k : Fin 4) (p : Fin 11), p ≠ ⟨k.val + 2, by omega⟩ → a ⟨k.val + 2, by omega⟩ ≠ a p := by
        intro k p hp
        rw [ha_t k]
        fin_cases p
        · exact (ht_ne k).2.1
        · exact (ht_ne k).1
        · exact fun h => hp (Fin.ext (by have := congrArg Fin.val (htinj h); dsimp at this ⊢; omega))
        · exact fun h => hp (Fin.ext (by have := congrArg Fin.val (htinj h); dsimp at this ⊢; omega))
        · exact fun h => hp (Fin.ext (by have := congrArg Fin.val (htinj h); dsimp at this ⊢; omega))
        · exact fun h => hp (Fin.ext (by have := congrArg Fin.val (htinj h); dsimp at this ⊢; omega))
        · exact (ht_ne k).2.2.1
        · exact (ht_ne k).2.2.2.1
        · exact (ht_ne k).2.2.2.2
        · exact (ht_ne k).1
        · exact (ht_ne k).2.1
      by_cases hi0 : i = 0 ∨ i = 10
      · have hai : a i = d2 := by rcases hi0 with rfl | rfl <;> rfl
        have hj0 : j = 0 ∨ j = 10 := by
          by_contra hno; push Not at hno; exact ha_not_d2 j hno.1 hno.2 (hce.symm.trans hai)
        rcases hi0 with rfl | rfl <;> rcases hj0 with rfl | rfl
        · exact absurd rfl hij
        · exact hns_0_10 hsee
        · exact hns_0_10 (sees_symm hsee)
        · exact absurd rfl hij
      · by_cases hi1 : i = 1 ∨ i = 9
        · have hai : a i = d0 := by rcases hi1 with rfl | rfl <;> rfl
          have hj1 : j = 1 ∨ j = 9 := by
            by_contra hno; push Not at hno; exact ha_not_d0 j hno.1 hno.2 (hce.symm.trans hai)
          rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl
          · exact absurd rfl hij
          · exact hns_1_9 hsee
          · exact hns_1_9 (sees_symm hsee)
          · exact absurd rfl hij
        · by_cases hit : 2 ≤ i.val ∧ i.val ≤ 5
          · let ki : Fin 4 := ⟨i.val - 2, by omega⟩
            have hik : i = ⟨ki.val + 2, by omega⟩ := Fin.ext (by dsimp [ki]; omega)
            rw [hik] at hce hij; exact ha_t_ne ki j hij.symm hce
          · by_cases hjt : 2 ≤ j.val ∧ j.val ≤ 5
            · let kj : Fin 4 := ⟨j.val - 2, by omega⟩
              have hjk : j = ⟨kj.val + 2, by omega⟩ := Fin.ext (by dsimp [kj]; omega)
              rw [hjk] at hce hij; exact ha_t_ne kj i hij hce.symm
            · push Not at hi0 hi1
              have hi678 : i = 6 ∨ i = 7 ∨ i = 8 := by fin_cases i <;> simp at hi0 hi1 hit ⊢
              have hj678 : j = 6 ∨ j = 7 ∨ j = 8 := by
                by_cases hj0 : j = 0 ∨ j = 10
                · have haj : a j = d2 := by rcases hj0 with rfl | rfl <;> rfl
                  exact absurd (hce.trans haj) (ha_not_d2 i hi0.1 hi0.2)
                · by_cases hj1 : j = 1 ∨ j = 9
                  · have haj : a j = d0 := by rcases hj1 with rfl | rfl <;> rfl
                    exact absurd (hce.trans haj) (ha_not_d0 i hi1.1 hi1.2)
                  · push Not at hj0 hj1; fin_cases j <;> simp at hj0 hj1 hjt ⊢
              rcases hi678 with rfl | rfl | rfl <;> rcases hj678 with rfl | rfl | rfl
              · exact absurd rfl hij
              · exact hns_6_7 hsee
              · exact hns_6_8 hsee
              · exact hns_6_7 (sees_symm hsee)
              · exact absurd rfl hij
              · exact hns_7_8 hsee
              · exact hns_6_8 (sees_symm hsee)
              · exact hns_7_8 (sees_symm hsee)
              · exact absurd rfl hij)
  -- Helper for Case 1: if ∃ cg ∈ Sg, c1 ∈ Sf1, c3 ∈ Sf3 with ({cg, c1, c3}).card ≤ 2
  have hcase_overlap : ∀ cg c1 c3, cg ∈ Sg → c1 ∈ Sf1 → c3 ∈ Sf3 →
      ({cg, c1, c3} : Finset (Fin 10)).card ≤ 2 → False := by
    intro cg c1 c3 hcg hc1 hc3 hcard2
    let Vc := Uc \ {cg, c1, c3}
    have hVc : 6 ≤ Vc.card := by have := card_sdiff_ge Uc {cg, c1, c3}; change 6 ≤ (Uc \ {cg, c1, c3}).card; omega
    let T : Fin 4 → Finset (Fin 10) := ![Vc \ W3, Vc \ W3, Vc \ Z0, Vc \ Z2]
    have hT : ∀ k : Fin 4, k.val < (T k).card := by
      intro k; fin_cases k
      · have := card_sdiff_ge Vc W3; change 0 < (Vc \ W3).card; omega
      · have := card_sdiff_ge Vc W3; change 1 < (Vc \ W3).card; omega
      · have := card_sdiff_ge Vc Z0; change 2 < (Vc \ Z0).card; omega
      · have := card_sdiff_ge Vc Z2; change 3 < (Vc \ Z2).card; omega
    obtain ⟨t, htinj, htmem⟩ := greedy_distinct_color T hT
    exact finish_E0 cg c1 c3 hcg hc1 hc3 t htinj (htmem 0) (htmem 1) (htmem 2) (htmem 3)
  by_cases h12 : (Sg ∩ Sf1).Nonempty
  · obtain ⟨β, hβ⟩ := h12; rw [Finset.mem_inter] at hβ
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (by omega : 0 < Sf3.card)
    have hc2 : ({β, β, γ} : Finset (Fin 10)).card ≤ 2 := by
      simpa using (Finset.card_le_two : ({β, γ} : Finset (Fin 10)).card ≤ 2)
    exact hcase_overlap β β γ hβ.1 hβ.2 hγ hc2
  · by_cases h13 : (Sg ∩ Sf3).Nonempty
    · obtain ⟨β, hβ⟩ := h13; rw [Finset.mem_inter] at hβ
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (by omega : 0 < Sf1.card)
      have hc2 : ({β, γ, β} : Finset (Fin 10)).card ≤ 2 := by
        have : ({β, γ, β} : Finset (Fin 10)) = {β, γ} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl <;> simp⟩
        rw [this]; exact Finset.card_le_two
      exact hcase_overlap β γ β hβ.1 hγ hβ.2 hc2
    · by_cases h23 : (Sf1 ∩ Sf3).Nonempty
      · obtain ⟨β, hβ⟩ := h23; rw [Finset.mem_inter] at hβ
        obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (by omega : 0 < Sg.card)
        have hc2 : ({γ, β, β} : Finset (Fin 10)).card ≤ 2 := by
          have : ({γ, β, β} : Finset (Fin 10)) = {γ, β} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl <;> simp⟩
          rw [this]; exact Finset.card_le_two
        exact hcase_overlap γ β β hγ hβ.1 hβ.2 hc2
      · -- Pairwise disjoint inside Uc (card 8): forces |Sg| = 4 and Z0 ∩ Z2 ∩ Uc = ∅!
        rw [Finset.not_nonempty_iff_eq_empty] at h12 h13 h23
        have hdisj12 : Disjoint Sg Sf1 := Finset.disjoint_iff_inter_eq_empty.mpr h12
        have hdisj13 : Disjoint Sg Sf3 := Finset.disjoint_iff_inter_eq_empty.mpr h13
        have hdisj23 : Disjoint Sf1 Sf3 := Finset.disjoint_iff_inter_eq_empty.mpr h23
        have hsubU : Sg ∪ (Sf1 ∪ Sf3) ⊆ Uc := by
          intro x hx; simp only [Finset.mem_union] at hx
          rcases hx with h | h | h
          · exact (Finset.mem_sdiff.mp h).1
          · exact (Finset.mem_inter.mp h).2
          · exact (Finset.mem_inter.mp h).2
        have hcardU := Finset.card_le_card hsubU
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩),
          Finset.card_union_of_disjoint hdisj23] at hcardU
        have hSg_eq4 : Sg.card = 4 := by omega
        have hZ_inter_empty : (Uc ∩ (Z0 ∩ Z2)).card = 0 := by
          have h1 := Finset.card_sdiff_add_card_inter Uc (Z0 ∪ Z2)
          have h2 : Uc ∩ (Z0 ∪ Z2) = (Uc ∩ Z0) ∪ (Uc ∩ Z2) := Finset.inter_union_distrib_left _ _ _
          have h3 := Finset.card_union_add_card_inter (Uc ∩ Z0) (Uc ∩ Z2)
          have h4 : (Uc ∩ Z0) ∩ (Uc ∩ Z2) = Uc ∩ (Z0 ∩ Z2) := by ext x; simp only [Finset.mem_inter]; exact ⟨fun ⟨⟨hu, h0⟩, ⟨_, h2⟩⟩ => ⟨hu, h0, h2⟩, fun ⟨hu, h0, h2⟩ => ⟨⟨hu, h0⟩, ⟨hu, h2⟩⟩⟩
          have h5 : (Uc ∩ Z0).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hZ0
          have h6 : (Uc ∩ Z2).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hZ2
          rw [h2] at h1; rw [h4] at h3; change Sg.card + _ = Uc.card at h1; omega
        obtain ⟨cg, hcg⟩ := Finset.card_pos.mp (by omega : 0 < Sg.card)
        obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by omega : 0 < Sf1.card)
        obtain ⟨c3, hc3⟩ := Finset.card_pos.mp (by omega : 0 < Sf3.card)
        let Vc := Uc \ {cg, c1, c3}
        have hVc5 : 5 ≤ Vc.card := by
          have h1 := card_sdiff_ge Uc {cg, c1, c3}
          have h2 : ({cg, c1, c3} : Finset (Fin 10)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          change 5 ≤ (Uc \ {cg, c1, c3}).card; omega
        let T : Fin 4 → Finset (Fin 10) := ![Vc \ W3, Vc \ W3, Vc \ Z0, Vc \ Z2]
        have hT3 : ∀ k : Fin 4, 3 ≤ (T k).card := by
          intro k; fin_cases k
          · have := card_sdiff_ge Vc W3; change 3 ≤ (Vc \ W3).card; omega
          · have := card_sdiff_ge Vc W3; change 3 ≤ (Vc \ W3).card; omega
          · have := card_sdiff_ge Vc Z0; change 3 ≤ (Vc \ Z0).card; omega
          · have := card_sdiff_ge Vc Z2; change 3 ≤ (Vc \ Z2).card; omega
        rcases hall_or_bad T with ⟨t, htinj, htmem⟩ | ⟨I, hIbad⟩
        · exact finish_E0 cg c1 c3 hcg hc1 hc3 t htinj (htmem 0) (htmem 1) (htmem 2) (htmem 3)
        · have h3 : 3 < I.card := hall_bad_not_le hIbad (T := ∅) (k := 3) (fun k _ => hT3 k) (by simp only [Finset.card_empty]; omega)
          have hI4 : I.card = 4 := by have := Finset.card_le_univ I; simp at this; omega
          have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI4)
          have hVc_sub : Vc ⊆ I.biUnion T := by
            intro x hx
            have hxU : x ∈ Uc := (Finset.mem_sdiff.mp hx).1
            have hnotboth : ¬ (x ∈ Z0 ∧ x ∈ Z2) := fun ⟨hx0, hx2⟩ => by
              have hmem : x ∈ Uc ∩ (Z0 ∩ Z2) := Finset.mem_inter.mpr ⟨hxU, Finset.mem_inter.mpr ⟨hx0, hx2⟩⟩
              rw [Finset.card_eq_zero.mp hZ_inter_empty] at hmem; exact Finset.notMem_empty x hmem
            by_cases hx0 : x ∈ Z0
            · exact Finset.mem_biUnion.mpr ⟨3, hIu ▸ Finset.mem_univ 3,
                Finset.mem_sdiff.mpr ⟨hx, fun hx2 => hnotboth ⟨hx0, hx2⟩⟩⟩
            · exact Finset.mem_biUnion.mpr ⟨2, hIu ▸ Finset.mem_univ 2,
                Finset.mem_sdiff.mpr ⟨hx, hx0⟩⟩
          have := Finset.card_le_card hVc_sub
          omega

set_option maxHeartbeats 800000 in
private lemma no_C4_E1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G)
    (hne02 : c.w0 ≠ c.w2) (hne13 : c.w1 ≠ c.w3)
    (_hadj02 : G.Adj c.w0 c.w2) (_hn13 : ¬ G.Adj c.w1 c.w3)
    {z2 : V} (hz0 : G.Adj c.w0 c.w1) (hz2 : G.Adj c.w2 z2)
    (hall_w0 : ∀ z, G.Adj c.w0 z → z = c.v0 ∨ z = c.w2 ∨ z = c.w1)
    (hall_w2 : ∀ z, G.Adj c.w2 z → z = c.v2 ∨ z = c.w0 ∨ z = z2)
    (hz2U : z2 ∉ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w2} : Finset V))
    (hz2_w1 : z2 ≠ c.w1) (hz2_w3 : z2 ≠ c.w3) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3, c.w0, c.w2}
  have hw1U : c.w1 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨c.hw1_off.1, c.hw1_off.2.1, c.hw1_off.2.2.1, c.hw1_off.2.2.2, c.hw01.symm, c.hw12⟩
  have hw3U : c.w3 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨c.hw3_off.1, c.hw3_off.2.1, c.hw3_off.2.2.1, c.hw3_off.2.2.2, c.hw30, c.hw23.symm⟩
  have hd_w1 : (deleteVerts G U).degree c.w1 ≤ 1 :=
    deg_deleteVerts_le_of_two hG U c.hw0_off.2.1.symm (by simp [U]) (by simp [U]) c.hw1.symm hz0.symm
  have hd_w3 : (deleteVerts G U).degree c.w3 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) c.hw3.symm
  have hd_z2 : (deleteVerts G U).degree z2 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz2.symm
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let es : Fin 11 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v2, c.w2), s(c.w0, c.w2), s(c.v1, c.w1), s(c.w0, c.w1), s(c.v3, c.w3), s(c.w2, z2)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact ⟨0, by simpa [es] using hz.symm⟩
      · exact ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨1, by simpa [es] using hz.symm⟩
      · exact ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨7, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact ⟨3, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨9, by simpa [es] using hz.symm⟩
    · rcases hall_w0 z hadjz with rfl | rfl | rfl
      · exact ⟨4, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es] using hz.symm⟩
      · exact ⟨8, by simpa [es] using hz.symm⟩
    · rcases hall_w2 z hadjz with rfl | rfl | rfl
      · exact ⟨5, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨10, by simpa [es] using hz.symm⟩
  let S : Fin 11 → Finset (Fin 10) := fun i => avail G U φ (es i)
  have hSbd : ∀ i : Fin 11, (match i.val with
      | 0 | 1 | 4 => 9 | 2 | 3 | 5 => 8 | 6 | 7 | 8 => 7 | _ => 4) ≤ (S i).card := by
    intro i; fin_cases i
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v0, c.v1) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v0 c.v1 {c.w1} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall0 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
        simpa using this.trans hd_w1
      exact card_avail_ge G U φ s(c.v0, c.v1) 1 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v1, c.v2) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v1 c.v2 {c.w1} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
          · rcases c.hall2 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU)
        simpa using this.trans hd_w1
      exact card_avail_ge G U φ s(c.v1, c.v2) 1 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v2, c.v3) f)).card ≤ 2 := by
        have := card_seeing_le_sum G U c.v2 c.v3 {c.w3} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall2 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
        simpa using this.trans hd_w3
      exact card_avail_ge G U φ s(c.v2, c.v3) 2 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v3, c.v0) f)).card ≤ 2 := by
        have := card_seeing_le_sum G U c.v3 c.v0 {c.w3} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
          · rcases c.hall0 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU)
        simpa using this.trans hd_w3
      exact card_avail_ge G U φ s(c.v3, c.v0) 2 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v0, c.w0) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v0 c.w0 {c.w1} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall0 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases hall_w0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
        simpa using this.trans hd_w1
      exact card_avail_ge G U φ s(c.v0, c.w0) 1 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v2, c.w2) f)).card ≤ 2 := by
        have := card_seeing_le_sum G U c.v2 c.w2 {z2} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall2 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases hall_w2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
        simpa using this.trans hd_z2
      exact card_avail_ge G U φ s(c.v2, c.w2) 2 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.w0, c.w2) f)).card ≤ 3 := by
        have := card_seeing_le_sum G U c.w0 c.w2 {c.w1, z2} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases hall_w0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl
          · rcases hall_w2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
        rw [Finset.sum_pair hz2_w1.symm] at this; omega
      exact card_avail_ge G U φ s(c.w0, c.w2) 3 hsee
    · exact avail_pendant_ge hG U φ c.v1 c.w1 (by simp [U]) hw1U
        (fun z hz hne => by rcases c.hall1 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_w1
    · exact avail_pendant_ge hG U φ c.w0 c.w1 (by simp [U]) hw1U
        (fun z hz hne => by rcases hall_w0 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_w1
    · exact avail_pendant_ge hG U φ c.v3 c.w3 (by simp [U]) hw3U
        (fun z hz hne => by rcases c.hall3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_w3
    · exact avail_pendant_ge hG U φ c.w2 z2 (by simp [U]) hz2U
        (fun z hz hne => by rcases hall_w2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z2
  have hns_0_10 : ¬ sees G (es 0) (es 10) := not_sees_mk
    ⟨c.hw2_off.1.symm, fun h => by rcases c.hall0 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.1 h1; exact c.hw2_off.2.2.2 h1; exact hne02 h1.symm⟩
    ⟨fun h => hz2U (by simp [← h]), fun h => by rcases c.hall0 z2 h with h1 | h1 | h1 <;> exact hz2U (by simp [h1])⟩
    ⟨c.hw2_off.2.1.symm, fun h => by rcases c.hall1 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.2.1 h1; exact c.hw2_off.1 h1; exact c.hw12 h1.symm⟩
    ⟨fun h => hz2U (by simp [← h]), fun h => by rcases c.hall1 z2 h with h1 | h1 | h1; exact hz2U (by simp [h1]); exact hz2U (by simp [h1]); exact hz2_w1 h1⟩
  have hns_6_9 : ¬ sees G (es 6) (es 9) := not_sees_mk
    ⟨c.hw0_off.2.2.2, fun h => by rcases hall_w0 c.v3 h with h1 | h1 | h1; exact c.hv03.symm h1; exact c.hw2_off.2.2.2 h1.symm; exact c.hw1_off.2.2.2 h1.symm⟩
    ⟨c.hw30.symm, fun h => by rcases hall_w0 c.w3 h with h1 | h1 | h1; exact c.hw3_off.1 h1; exact c.hw23.symm h1; exact hne13 h1.symm⟩
    ⟨c.hw2_off.2.2.2, fun h => by rcases hall_w2 c.v3 h with h1 | h1 | h1; exact c.hv23.symm h1; exact c.hw0_off.2.2.2 h1.symm; exact hz2U (by simp [h1])⟩
    ⟨c.hw23, fun h => by rcases hall_w2 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.1 h1; exact c.hw30 h1; exact hz2_w3 h1.symm⟩
  -- After coloring BOTH (0, 10) and (6, 9), the remaining 7 edges always satisfy Hall!
  have h7_ok : ∀ α1 α2 : Fin 10,
      ∃ f : {i : Fin 11 // i ≠ 0 ∧ i ≠ 10 ∧ i ≠ 6 ∧ i ≠ 9} → Fin 10,
        Function.Injective f ∧ ∀ x, f x ∈ ((S x.1).erase α1).erase α2 := by
    intro α1 α2
    rcases hall_subtype_or_bad (fun i : Fin 11 => i ≠ 0 ∧ i ≠ 10 ∧ i ≠ 6 ∧ i ≠ 9)
        (fun i => ((S i).erase α1).erase α2) with hok | ⟨K, hKbad⟩
    · exact hok
    · exfalso
      have her : ∀ i : Fin 11, (S i).card - 2 ≤ (((S i).erase α1).erase α2).card := fun i => by
        have h1 := card_erase_ge (S i) α1; have h2 := card_erase_ge ((S i).erase α1) α2; omega
      have h5 : 5 < K.card := hall_subtype_bad_not_le (fun i => ((S i).erase α1).erase α2) hKbad (T := ∅) (k := 5) (fun i hi _ => by
        have hSi := hSbd i; have := her i; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
      have h6 : 6 < K.card := hall_subtype_bad_not_le (fun i => ((S i).erase α1).erase α2) hKbad (T := {7, 8}) (k := 6) (fun i hi hT => by
        have hSi := hSbd i; have := her i; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega)
        (by have : ({7, 8} : Finset (Fin 11)).card = 2 := (by simp); omega)
      have h7 : 7 < K.card := hall_subtype_bad_not_le (fun i => ((S i).erase α1).erase α2) hKbad (T := {2, 3, 5, 7, 8}) (k := 7) (fun i hi hT => by
        have hSi := hSbd i; have := her i; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega)
        (by have : ({2, 3, 5, 7, 8} : Finset (Fin 11)).card = 5 := (by simp); omega)
      have hKle := card_subtype_le_compl K ({0, 10, 6, 9} : Finset (Fin 11)) (fun i hi => by simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2])
      have : ({0, 10, 6, 9} : Finset (Fin 11)).card = 4 := by simp
      omega
  rcases hall_or_bad S with ⟨a, hinj, hmem⟩ | ⟨I, hbad⟩
  · exact hG.no_col (extend_coloring_of_cover hφ es hcov a hmem
      fun i j hne _ hce => hne (congrArg es (hinj hce)))
  · have h4 : 4 < I.card := hall_bad_not_le hbad (T := ∅) (k := 4)
      (fun i _ => by have := hSbd i; fin_cases i <;> dsimp at * <;> norm_num at this <;> omega) (by simp only [Finset.card_empty]; omega)
    have h7 : 7 < I.card := hall_bad_not_le hbad (T := {9, 10}) (k := 7)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi <;> omega)
      (by have : ({9, 10} : Finset (Fin 11)).card = 2 := (by simp); omega)
    have h8 : 8 < I.card := hall_bad_not_le hbad (T := {6, 7, 8, 9, 10}) (k := 8)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi <;> omega)
      (by have : ({6, 7, 8, 9, 10} : Finset (Fin 11)).card = 5 := (by simp); omega)
    have h9 : 9 < I.card := hall_bad_not_le hbad (T := {2, 3, 5, 6, 7, 8, 9, 10}) (k := 9)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi <;> omega)
      (by have : ({2, 3, 5, 6, 7, 8, 9, 10} : Finset (Fin 11)).card = 8 := (by simp); omega)
    -- |I| ≥ 10 out of 11 ⇒ either {0, 10} ⊆ I or {6, 9} ⊆ I!
    have hor : ((0 : Fin 11) ∈ I ∧ (10 : Fin 11) ∈ I) ∨ ((6 : Fin 11) ∈ I ∧ (9 : Fin 11) ∈ I) := by
      by_contra hno; push Not at hno
      have hex1 : ∃ x ∈ ({0, 10} : Finset (Fin 11)), x ∉ I := by
        by_cases h0 : (0 : Fin 11) ∈ I; exact ⟨10, by simp, hno.1 h0⟩; exact ⟨0, by simp, h0⟩
      have hex2 : ∃ y ∈ ({6, 9} : Finset (Fin 11)), y ∉ I := by
        by_cases h6 : (6 : Fin 11) ∈ I; exact ⟨9, by simp, hno.2 h6⟩; exact ⟨6, by simp, h6⟩
      obtain ⟨x, hx, hxI⟩ := hex1; obtain ⟨y, hy, hyI⟩ := hex2
      have hxy : x ≠ y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      have hsub : I ⊆ Finset.univ \ {x, y} := fun z hz =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl; exact hxI hz; exact hyI hz⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hxy] at h1
      omega
    rcases hor with ⟨h0I, h10I⟩ | ⟨h6I, h9I⟩
    · have hS0 := hSbd 0; have hS10 := hSbd 10; dsimp at hS0 hS10; norm_num at hS0 hS10
      have hIle : I.card ≤ 11 := by simpa using Finset.card_le_univ I
      obtain ⟨α1, hα1⟩ := hall_pair_inter S hbad h0I h10I (by omega)
      rw [Finset.mem_inter] at hα1
      rcases hall_subtype_or_bad (fun i : Fin 11 => i ≠ 0 ∧ i ≠ 10) (fun i => (S i).erase α1) with ⟨f, hfinj, hfmem⟩ | ⟨J, hJbad⟩
      · obtain ⟨a, haS, hap⟩ := color_with_one_pair hα1.1 hα1.2 f hfinj hfmem
        exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee hce => by
          have hij : i ≠ j := fun h => hne (congrArg es h)
          rcases hap i j hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hns_0_10 hsee; exact hns_0_10 (sees_symm hsee))
      · have h3 : 3 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := ∅) (k := 3) (fun i hi _ => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
        have h6 : 6 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {9}) (k := 6) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega) (by simp only [Finset.card_singleton]; omega)
        have h7' : 7 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {6, 7, 8, 9}) (k := 7) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega)
          (by have : ({6, 7, 8, 9} : Finset (Fin 11)).card = 4 := (by simp); omega)
        have h8' : 8 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {2, 3, 5, 6, 7, 8, 9}) (k := 8) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega)
          (by have : ({2, 3, 5, 6, 7, 8, 9} : Finset (Fin 11)).card = 7 := (by simp); omega)
        have hJle := card_subtype_le_compl J ({0, 10} : Finset (Fin 11)) (fun i hi => by simp [hi.1, hi.2])
        have hE2 : ({0, 10} : Finset (Fin 11)).card = 2 := by simp
        have hJ9 : J.card = 11 - ({0, 10} : Finset (Fin 11)).card := by omega
        have h6J : (⟨6, by decide⟩ : {i : Fin 11 // i ≠ 0 ∧ i ≠ 10}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ9 _
        have h9J : (⟨9, by decide⟩ : {i : Fin 11 // i ≠ 0 ∧ i ≠ 10}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ9 _
        have hS6 := hSbd 6; have hS9 := hSbd 9; dsimp at hS6 hS9; norm_num at hS6 hS9
        have he6 := card_erase_ge (S 6) α1; have he9 := card_erase_ge (S 9) α1
        obtain ⟨α2, hα2⟩ := hall_subtype_pair_inter (fun i => (S i).erase α1) hJbad h6J h9J (by dsimp only; omega)
        rw [Finset.mem_inter] at hα2
        obtain ⟨f, hfinj, hfmem⟩ := h7_ok α1 α2
        obtain ⟨a, haS, hap⟩ := color_with_two_pairs hα1.1 hα1.2 hα2.1 hα2.2 f hfinj hfmem
        exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee hce => by
          have hij : i ≠ j := fun h => hne (congrArg es h)
          rcases hap i j hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hns_0_10 hsee
          · exact hns_0_10 (sees_symm hsee)
          · exact hns_6_9 hsee
          · exact hns_6_9 (sees_symm hsee))
    · have hS6 := hSbd 6; have hS9 := hSbd 9; dsimp at hS6 hS9; norm_num at hS6 hS9
      have hIle : I.card ≤ 11 := by simpa using Finset.card_le_univ I
      obtain ⟨α1, hα1⟩ := hall_pair_inter S hbad h6I h9I (by omega)
      rw [Finset.mem_inter] at hα1
      rcases hall_subtype_or_bad (fun i : Fin 11 => i ≠ 6 ∧ i ≠ 9) (fun i => (S i).erase α1) with ⟨f, hfinj, hfmem⟩ | ⟨J, hJbad⟩
      · obtain ⟨a, haS, hap⟩ := color_with_one_pair hα1.1 hα1.2 f hfinj hfmem
        exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee hce => by
          have hij : i ≠ j := fun h => hne (congrArg es h)
          rcases hap i j hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hns_6_9 hsee; exact hns_6_9 (sees_symm hsee))
      · have h3 : 3 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := ∅) (k := 3) (fun i hi _ => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
        have h6 : 6 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {10}) (k := 6) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega) (by simp only [Finset.card_singleton]; omega)
        have h7' : 7 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {7, 8, 10}) (k := 7) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega)
          (by have : ({7, 8, 10} : Finset (Fin 11)).card = 3 := (by simp); omega)
        have h8' : 8 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {2, 3, 5, 7, 8, 10}) (k := 8) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega)
          (by have : ({2, 3, 5, 7, 8, 10} : Finset (Fin 11)).card = 6 := (by simp); omega)
        have hJle := card_subtype_le_compl J ({6, 9} : Finset (Fin 11)) (fun i hi => by simp [hi.1, hi.2])
        have hE2 : ({6, 9} : Finset (Fin 11)).card = 2 := by simp
        have hJ9 : J.card = 11 - ({6, 9} : Finset (Fin 11)).card := by omega
        have h0J : (⟨0, by decide⟩ : {i : Fin 11 // i ≠ 6 ∧ i ≠ 9}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ9 _
        have h10J : (⟨10, by decide⟩ : {i : Fin 11 // i ≠ 6 ∧ i ≠ 9}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ9 _
        have hS0 := hSbd 0; have hS10 := hSbd 10; dsimp at hS0 hS10; norm_num at hS0 hS10
        have he0 := card_erase_ge (S 0) α1; have he10 := card_erase_ge (S 10) α1
        obtain ⟨α2, hα2⟩ := hall_subtype_pair_inter (fun i => (S i).erase α1) hJbad h0J h10J (by dsimp only; omega)
        rw [Finset.mem_inter] at hα2
        obtain ⟨f, hfinj, hfmem⟩ := h7_ok α1 α2
        let f' : {i : Fin 11 // i ≠ 6 ∧ i ≠ 9 ∧ i ≠ 0 ∧ i ≠ 10} → Fin 10 :=
          fun x => f ⟨x.1, x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1⟩
        have hf'inj : Function.Injective f' := fun x y h =>
          Subtype.ext (Subtype.mk.inj (hfinj h))
        obtain ⟨a, haS, hap⟩ := color_with_two_pairs hα1.1 hα1.2 hα2.1 hα2.2 f' hf'inj
          (fun x => hfmem ⟨x.1, x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1⟩)
        exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee hce => by
          have hij : i ≠ j := fun h => hne (congrArg es h)
          rcases hap i j hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hns_6_9 hsee
          · exact hns_6_9 (sees_symm hsee)
          · exact hns_0_10 hsee
          · exact hns_0_10 (sees_symm hsee))

set_option maxHeartbeats 800000 in
private lemma no_C4_E3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G)
    (hne02 : c.w0 ≠ c.w2) (hne13 : c.w1 ≠ c.w3)
    (_hadj02 : G.Adj c.w0 c.w2) (_hn13 : ¬ G.Adj c.w1 c.w3)
    (hz0 : G.Adj c.w0 c.w1) (hz2 : G.Adj c.w2 c.w3)
    (hall_w0 : ∀ z, G.Adj c.w0 z → z = c.v0 ∨ z = c.w2 ∨ z = c.w1)
    (hall_w2 : ∀ z, G.Adj c.w2 z → z = c.v2 ∨ z = c.w0 ∨ z = c.w3) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3, c.w0, c.w2}
  have hw1U : c.w1 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨c.hw1_off.1, c.hw1_off.2.1, c.hw1_off.2.2.1, c.hw1_off.2.2.2, c.hw01.symm, c.hw12⟩
  have hw3U : c.w3 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨c.hw3_off.1, c.hw3_off.2.1, c.hw3_off.2.2.1, c.hw3_off.2.2.2, c.hw30, c.hw23.symm⟩
  have hd_w1 : (deleteVerts G U).degree c.w1 ≤ 1 :=
    deg_deleteVerts_le_of_two hG U c.hw0_off.2.1.symm (by simp [U]) (by simp [U]) c.hw1.symm hz0.symm
  have hd_w3 : (deleteVerts G U).degree c.w3 ≤ 1 :=
    deg_deleteVerts_le_of_two hG U c.hw2_off.2.2.2.symm (by simp [U]) (by simp [U]) c.hw3.symm hz2.symm
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let es : Fin 11 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v2, c.w2), s(c.w0, c.w2), s(c.v1, c.w1), s(c.w0, c.w1), s(c.v3, c.w3), s(c.w2, c.w3)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact ⟨0, by simpa [es] using hz.symm⟩
      · exact ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨1, by simpa [es] using hz.symm⟩
      · exact ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨7, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact ⟨3, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨9, by simpa [es] using hz.symm⟩
    · rcases hall_w0 z hadjz with rfl | rfl | rfl
      · exact ⟨4, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es] using hz.symm⟩
      · exact ⟨8, by simpa [es] using hz.symm⟩
    · rcases hall_w2 z hadjz with rfl | rfl | rfl
      · exact ⟨5, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨10, by simpa [es] using hz.symm⟩
  let S : Fin 11 → Finset (Fin 10) := fun i => avail G U φ (es i)
  have hSbd : ∀ i : Fin 11, (if i.val < 6 then 9 else if i.val = 6 then 8 else 7) ≤ (S i).card := by
    intro i; fin_cases i
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v0, c.v1) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v0 c.v1 {c.w1} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall0 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
        simpa using this.trans hd_w1
      exact card_avail_ge G U φ s(c.v0, c.v1) 1 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v1, c.v2) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v1 c.v2 {c.w1} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall1 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
          · rcases c.hall2 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU)
        simpa using this.trans hd_w1
      exact card_avail_ge G U φ s(c.v1, c.v2) 1 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v2, c.v3) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v2 c.v3 {c.w3} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall2 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
        simpa using this.trans hd_w3
      exact card_avail_ge G U φ s(c.v2, c.v3) 1 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v3, c.v0) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v3 c.v0 {c.w3} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
          · rcases c.hall0 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU)
        simpa using this.trans hd_w3
      exact card_avail_ge G U φ s(c.v3, c.v0) 1 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v0, c.w0) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v0 c.w0 {c.w1} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall0 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases hall_w0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
        simpa using this.trans hd_w1
      exact card_avail_ge G U φ s(c.v0, c.w0) 1 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.v2, c.w2) f)).card ≤ 1 := by
        have := card_seeing_le_sum G U c.v2 c.w2 {c.w3} (fun y hyU hy => by
          rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases c.hall2 y h with rfl | rfl | rfl <;> exact absurd (by simp [U]) hyU
          · rcases hall_w2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
        simpa using this.trans hd_w3
      exact card_avail_ge G U φ s(c.v2, c.w2) 1 hsee
    · have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(c.w0, c.w2) f)).card ≤ 2 := by
        have := card_seeing_le_sum G U c.w0 c.w2 {c.w1, c.w3} (fun y hyU hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
          · exact absurd (by simp [U]) hyU
          · exact absurd (by simp [U]) hyU
          · rcases hall_w0 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inl rfl
          · rcases hall_w2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; exact Or.inr rfl)
        rw [Finset.sum_pair hne13] at this; omega
      exact card_avail_ge G U φ s(c.w0, c.w2) 2 hsee
    · exact avail_pendant_ge hG U φ c.v1 c.w1 (by simp [U]) hw1U
        (fun z hz hne => by rcases c.hall1 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_w1
    · exact avail_pendant_ge hG U φ c.w0 c.w1 (by simp [U]) hw1U
        (fun z hz hne => by rcases hall_w0 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_w1
    · exact avail_pendant_ge hG U φ c.v3 c.w3 (by simp [U]) hw3U
        (fun z hz hne => by rcases c.hall3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_w3
    · exact avail_pendant_ge hG U φ c.w2 c.w3 (by simp [U]) hw3U
        (fun z hz hne => by rcases hall_w2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_w3
  have hns_0_10 : ¬ sees G (es 0) (es 10) := not_sees_mk
    ⟨c.hw2_off.1.symm, fun h => by rcases c.hall0 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.1 h1; exact c.hw2_off.2.2.2 h1; exact hne02 h1.symm⟩
    ⟨c.hw3_off.1.symm, fun h => by rcases c.hall0 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.1 h1; exact c.hw3_off.2.2.2 h1; exact c.hw30 h1⟩
    ⟨c.hw2_off.2.1.symm, fun h => by rcases c.hall1 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.2.1 h1; exact c.hw2_off.1 h1; exact c.hw12 h1.symm⟩
    ⟨c.hw3_off.2.1.symm, fun h => by rcases c.hall1 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.1 h1; exact c.hw3_off.1 h1; exact hne13 h1.symm⟩
  have hns_2_8 : ¬ sees G (es 2) (es 8) := not_sees_mk
    ⟨c.hw0_off.2.2.1.symm, fun h => by rcases c.hall2 c.w0 h with h1 | h1 | h1; exact c.hw0_off.2.2.2 h1; exact c.hw0_off.2.1 h1; exact hne02 h1⟩
    ⟨c.hw1_off.2.2.1.symm, fun h => by rcases c.hall2 c.w1 h with h1 | h1 | h1; exact c.hw1_off.2.2.2 h1; exact c.hw1_off.2.1 h1; exact c.hw12 h1⟩
    ⟨c.hw0_off.2.2.2.symm, fun h => by rcases c.hall3 c.w0 h with h1 | h1 | h1; exact c.hw0_off.1 h1; exact c.hw0_off.2.2.1 h1; exact c.hw30 h1.symm⟩
    ⟨c.hw1_off.2.2.2.symm, fun h => by rcases c.hall3 c.w1 h with h1 | h1 | h1; exact c.hw1_off.1 h1; exact c.hw1_off.2.2.1 h1; exact hne13 h1⟩
  have h7_ok : ∀ α1 α2 : Fin 10,
      ∃ f : {i : Fin 11 // i ≠ 0 ∧ i ≠ 10 ∧ i ≠ 2 ∧ i ≠ 8} → Fin 10,
        Function.Injective f ∧ ∀ x, f x ∈ ((S x.1).erase α1).erase α2 := by
    intro α1 α2
    rcases hall_subtype_or_bad (fun i : Fin 11 => i ≠ 0 ∧ i ≠ 10 ∧ i ≠ 2 ∧ i ≠ 8)
        (fun i => ((S i).erase α1).erase α2) with hok | ⟨K, hKbad⟩
    · exact hok
    · exfalso
      have her : ∀ i : Fin 11, (S i).card - 2 ≤ (((S i).erase α1).erase α2).card := fun i => by
        have h1 := card_erase_ge (S i) α1; have h2 := card_erase_ge ((S i).erase α1) α2; omega
      have h5 : 5 < K.card := hall_subtype_bad_not_le (fun i => ((S i).erase α1).erase α2) hKbad (T := ∅) (k := 5) (fun i hi _ => by
        have hSi := hSbd i; have := her i; fin_cases i <;> dsimp at * <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
      have h6 : 6 < K.card := hall_subtype_bad_not_le (fun i => ((S i).erase α1).erase α2) hKbad (T := {7, 9}) (k := 6) (fun i hi hT => by
        have hSi := hSbd i; have := her i; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
        (by have : ({7, 9} : Finset (Fin 11)).card = 2 := (by simp); omega)
      have h7 : 7 < K.card := hall_subtype_bad_not_le (fun i => ((S i).erase α1).erase α2) hKbad (T := {6, 7, 9}) (k := 7) (fun i hi hT => by
        have hSi := hSbd i; have := her i; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
        (by have : ({6, 7, 9} : Finset (Fin 11)).card = 3 := (by simp); omega)
      have hKle := card_subtype_le_compl K ({0, 10, 2, 8} : Finset (Fin 11)) (fun i hi => by simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2])
      have : ({0, 10, 2, 8} : Finset (Fin 11)).card = 4 := by simp
      omega
  rcases hall_or_bad S with ⟨a, hinj, hmem⟩ | ⟨I, hbad⟩
  · exact hG.no_col (extend_coloring_of_cover hφ es hcov a hmem
      fun i j hne _ hce => hne (congrArg es (hinj hce)))
  · have h7 : 7 < I.card := hall_bad_not_le hbad (T := ∅) (k := 7)
      (fun i _ => by have := hSbd i; split_ifs at this <;> omega) (by simp only [Finset.card_empty]; omega)
    have h8 : 8 < I.card := hall_bad_not_le hbad (T := {7, 8, 9, 10}) (k := 8)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> simp at hi <;> omega)
      (by have : ({7, 8, 9, 10} : Finset (Fin 11)).card = 4 := (by simp); omega)
    have h9 : 9 < I.card := hall_bad_not_le hbad (T := {6, 7, 8, 9, 10}) (k := 9)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> simp at hi <;> omega)
      (by have : ({6, 7, 8, 9, 10} : Finset (Fin 11)).card = 5 := (by simp); omega)
    have hor : ((0 : Fin 11) ∈ I ∧ (10 : Fin 11) ∈ I) ∨ ((2 : Fin 11) ∈ I ∧ (8 : Fin 11) ∈ I) := by
      by_contra hno; push Not at hno
      have hex1 : ∃ x ∈ ({0, 10} : Finset (Fin 11)), x ∉ I := by
        by_cases h0 : (0 : Fin 11) ∈ I; exact ⟨10, by simp, hno.1 h0⟩; exact ⟨0, by simp, h0⟩
      have hex2 : ∃ y ∈ ({2, 8} : Finset (Fin 11)), y ∉ I := by
        by_cases h2 : (2 : Fin 11) ∈ I; exact ⟨8, by simp, hno.2 h2⟩; exact ⟨2, by simp, h2⟩
      obtain ⟨x, hx, hxI⟩ := hex1; obtain ⟨y, hy, hyI⟩ := hex2
      have hxy : x ≠ y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      have hsub : I ⊆ Finset.univ \ {x, y} := fun z hz =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl; exact hxI hz; exact hyI hz⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hxy] at h1
      omega
    rcases hor with ⟨h0I, h10I⟩ | ⟨h2I, h8I⟩
    · have hS0 := hSbd 0; have hS10 := hSbd 10; dsimp at hS0 hS10
      have hIle : I.card ≤ 11 := by simpa using Finset.card_le_univ I
      obtain ⟨α1, hα1⟩ := hall_pair_inter S hbad h0I h10I (by omega)
      rw [Finset.mem_inter] at hα1
      rcases hall_subtype_or_bad (fun i : Fin 11 => i ≠ 0 ∧ i ≠ 10) (fun i => (S i).erase α1) with ⟨f, hfinj, hfmem⟩ | ⟨J, hJbad⟩
      · obtain ⟨a, haS, hap⟩ := color_with_one_pair hα1.1 hα1.2 f hfinj hfmem
        exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee hce => by
          have hij : i ≠ j := fun h => hne (congrArg es h)
          rcases hap i j hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hns_0_10 hsee; exact hns_0_10 (sees_symm hsee))
      · have h6 : 6 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := ∅) (k := 6) (fun i hi _ => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
        have h7' : 7 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {7, 8, 9}) (k := 7) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
          (by have : ({7, 8, 9} : Finset (Fin 11)).card = 3 := (by simp); omega)
        have h8' : 8 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {6, 7, 8, 9}) (k := 8) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
          (by have : ({6, 7, 8, 9} : Finset (Fin 11)).card = 4 := (by simp); omega)
        have hJle := card_subtype_le_compl J ({0, 10} : Finset (Fin 11)) (fun i hi => by simp [hi.1, hi.2])
        have hE2 : ({0, 10} : Finset (Fin 11)).card = 2 := by simp
        have hJ9 : J.card = 11 - ({0, 10} : Finset (Fin 11)).card := by omega
        have h2J : (⟨2, by decide⟩ : {i : Fin 11 // i ≠ 0 ∧ i ≠ 10}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ9 _
        have h8J : (⟨8, by decide⟩ : {i : Fin 11 // i ≠ 0 ∧ i ≠ 10}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ9 _
        have hS2 := hSbd 2; have hS8 := hSbd 8; dsimp at hS2 hS8
        have he2 := card_erase_ge (S 2) α1; have he8 := card_erase_ge (S 8) α1
        obtain ⟨α2, hα2⟩ := hall_subtype_pair_inter (fun i => (S i).erase α1) hJbad h2J h8J (by dsimp only; omega)
        rw [Finset.mem_inter] at hα2
        obtain ⟨f, hfinj, hfmem⟩ := h7_ok α1 α2
        obtain ⟨a, haS, hap⟩ := color_with_two_pairs hα1.1 hα1.2 hα2.1 hα2.2 f hfinj hfmem
        exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee hce => by
          have hij : i ≠ j := fun h => hne (congrArg es h)
          rcases hap i j hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hns_0_10 hsee
          · exact hns_0_10 (sees_symm hsee)
          · exact hns_2_8 hsee
          · exact hns_2_8 (sees_symm hsee))
    · have hS2 := hSbd 2; have hS8 := hSbd 8; dsimp at hS2 hS8
      have hIle : I.card ≤ 11 := by simpa using Finset.card_le_univ I
      obtain ⟨α1, hα1⟩ := hall_pair_inter S hbad h2I h8I (by omega)
      rw [Finset.mem_inter] at hα1
      rcases hall_subtype_or_bad (fun i : Fin 11 => i ≠ 2 ∧ i ≠ 8) (fun i => (S i).erase α1) with ⟨f, hfinj, hfmem⟩ | ⟨J, hJbad⟩
      · obtain ⟨a, haS, hap⟩ := color_with_one_pair hα1.1 hα1.2 f hfinj hfmem
        exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee hce => by
          have hij : i ≠ j := fun h => hne (congrArg es h)
          rcases hap i j hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hns_2_8 hsee; exact hns_2_8 (sees_symm hsee))
      · have h6 : 6 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := ∅) (k := 6) (fun i hi _ => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
        have h7' : 7 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {7, 9, 10}) (k := 7) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
          (by have : ({7, 9, 10} : Finset (Fin 11)).card = 3 := (by simp); omega)
        have h8' : 8 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {6, 7, 9, 10}) (k := 8) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
          (by have : ({6, 7, 9, 10} : Finset (Fin 11)).card = 4 := (by simp); omega)
        have hJle := card_subtype_le_compl J ({2, 8} : Finset (Fin 11)) (fun i hi => by simp [hi.1, hi.2])
        have hE2 : ({2, 8} : Finset (Fin 11)).card = 2 := by simp
        have hJ9 : J.card = 11 - ({2, 8} : Finset (Fin 11)).card := by omega
        have h0J : (⟨0, by decide⟩ : {i : Fin 11 // i ≠ 2 ∧ i ≠ 8}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ9 _
        have h10J : (⟨10, by decide⟩ : {i : Fin 11 // i ≠ 2 ∧ i ≠ 8}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ9 _
        have hS0 := hSbd 0; have hS10 := hSbd 10; dsimp at hS0 hS10
        have he0 := card_erase_ge (S 0) α1; have he10 := card_erase_ge (S 10) α1
        obtain ⟨α2, hα2⟩ := hall_subtype_pair_inter (fun i => (S i).erase α1) hJbad h0J h10J (by dsimp only; omega)
        rw [Finset.mem_inter] at hα2
        obtain ⟨f, hfinj, hfmem⟩ := h7_ok α1 α2
        let f' : {i : Fin 11 // i ≠ 2 ∧ i ≠ 8 ∧ i ≠ 0 ∧ i ≠ 10} → Fin 10 :=
          fun x => f ⟨x.1, x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1⟩
        have hf'inj : Function.Injective f' := fun x y h =>
          Subtype.ext (Subtype.mk.inj (hfinj h))
        obtain ⟨a, haS, hap⟩ := color_with_two_pairs hα1.1 hα1.2 hα2.1 hα2.2 f' hf'inj
          (fun x => hfmem ⟨x.1, x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1⟩)
        exact hG.no_col (extend_coloring_of_cover hφ es hcov a haS fun i j hne hsee hce => by
          have hij : i ≠ j := fun h => hne (congrArg es h)
          rcases hap i j hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hns_2_8 hsee
          · exact hns_2_8 (sees_symm hsee)
          · exact hns_0_10 hsee
          · exact hns_0_10 (sees_symm hsee))

private lemma no_C4_E {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G)
    (hne02 : c.w0 ≠ c.w2) (hne13 : c.w1 ≠ c.w3)
    (hadj02 : G.Adj c.w0 c.w2) (hn13 : ¬ G.Adj c.w1 c.w3) : False := by
  obtain ⟨z0, hz0, hz0_v0, hz0_w2, hall_w0⟩ := hG.exists_third_neighbor c.hw0.symm hadj02 c.hw2_off.1.symm
  obtain ⟨z2, hz2, hz2_v2, hz2_w0, hall_w2⟩ := hG.exists_third_neighbor c.hw2.symm hadj02.symm c.hw0_off.2.2.1.symm
  have hz0U : z0 ∉ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨hz0_v0, ?_, ?_, ?_, (G.ne_of_adj hz0).symm, hz0_w2⟩
    · intro h; exact hG.no_triangle c.h01 (h ▸ hz0).symm c.hw0.symm
    · intro h; exact hG.no_triangle hadj02 c.hw2.symm (h ▸ hz0).symm
    · intro h; exact hG.no_triangle c.h30 c.hw0 (h ▸ hz0)
  have hz2U : z2 ∉ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨?_, ?_, hz2_v2, ?_, hz2_w0, (G.ne_of_adj hz2).symm⟩
    · intro h; exact hG.no_triangle hadj02.symm c.hw0.symm (h ▸ hz2).symm
    · intro h; exact hG.no_triangle c.h12 c.hw2 (h ▸ hz2)
    · intro h; exact hG.no_triangle c.h23 (h ▸ hz2).symm c.hw2.symm
  have hz02 : z0 ≠ z2 := fun h => hG.no_triangle hadj02 hz2 (h ▸ hz0).symm
  by_cases h01 : z0 = c.w1
  · subst h01
    by_cases h23 : z2 = c.w3
    · subst h23; exact no_C4_E3 hG c hne02 hne13 hadj02 hn13 hz0 hz2 hall_w0 hall_w2
    · exact no_C4_E1 hG c hne02 hne13 hadj02 hn13 hz0 hz2 hall_w0 hall_w2 hz2U hz02.symm h23
  · by_cases h03 : z0 = c.w3
    · subst h03
      by_cases h21 : z2 = c.w1
      · subst h21
        exact no_C4_E3 hG c.refl13 hne02 hne13.symm hadj02 (fun h => hn13 h.symm) hz0 hz2 hall_w0 hall_w2
      · exact no_C4_E1 hG c.refl13 hne02 hne13.symm hadj02 (fun h => hn13 h.symm) hz0 hz2 hall_w0 hall_w2
          (by intro hm; apply hz2U; simp only [C4Data.refl13, Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto) hz02.symm h21
    · by_cases h23 : z2 = c.w3
      · subst h23
        exact no_C4_E1 hG c.rot1.rot1 hne02.symm hne13.symm hadj02.symm (fun h => hn13 h.symm) hz2 hz0 hall_w2 hall_w0
          (by intro hm; apply hz0U; simp only [C4Data.rot1, Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
          h03 h01
      · by_cases h21 : z2 = c.w1
        · subst h21
          exact no_C4_E1 hG c.rot1.rot1.refl13 hne02.symm hne13 hadj02.symm hn13 hz2 hz0 hall_w2 hall_w0
            (by intro hm; apply hz0U; simp only [C4Data.rot1, C4Data.refl13, Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
            h01 h03
        · exact no_C4_E0 hG c hne02 hne13 hadj02 hn13 hz0 hz2 hall_w0 hall_w2 hz0U hz2U hz02 h01 h03 h21 h23

/-! ### Part 3J: Case F (`w0..w3` distinct, `w0 ~ w2`, `w1 ~ w3`) -/

private lemma no_C4_F2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G)
    (hne02 : c.w0 ≠ c.w2) (hne13 : c.w1 ≠ c.w3)
    (hadj02 : G.Adj c.w0 c.w2) (hadj13 : G.Adj c.w1 c.w3)
    (hc01 : G.Adj c.w0 c.w1) (hc23 : G.Adj c.w2 c.w3) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3, c.w0, c.w1, c.w2, c.w3}
  have hall_w0 : ∀ z, G.Adj c.w0 z → z = c.v0 ∨ z = c.w2 ∨ z = c.w1 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw0.symm hadj02 c.hw2_off.1.symm
    have hzw : c.w1 = z' := by
      rcases hall c.w1 hc01 with h | h | h; exact absurd h c.hw1_off.1; exact absurd h c.hw12; exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hzw.symm)
  have hall_w1 : ∀ z, G.Adj c.w1 z → z = c.v1 ∨ z = c.w3 ∨ z = c.w0 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw1.symm hadj13 c.hw3_off.2.1.symm
    have hzw : c.w0 = z' := by
      rcases hall c.w0 hc01.symm with h | h | h; exact absurd h c.hw0_off.2.1; exact absurd h c.hw30.symm; exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hzw.symm)
  have hall_w2 : ∀ z, G.Adj c.w2 z → z = c.v2 ∨ z = c.w0 ∨ z = c.w3 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw2.symm hadj02.symm c.hw0_off.2.2.1.symm
    have hzw : c.w3 = z' := by
      rcases hall c.w3 hc23 with h | h | h; exact absurd h c.hw3_off.2.2.1; exact absurd h c.hw30; exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hzw.symm)
  have hall_w3 : ∀ z, G.Adj c.w3 z → z = c.v3 ∨ z = c.w1 ∨ z = c.w2 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw3.symm hadj13.symm c.hw1_off.2.2.2.symm
    have hzw : c.w2 = z' := by
      rcases hall c.w2 hc23.symm with h | h | h; exact absurd h c.hw2_off.2.2.2; exact absurd h c.hw12.symm; exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hzw.symm)
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let es : Fin 12 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v1, c.w1), s(c.v2, c.w2), s(c.v3, c.w3),
    s(c.w0, c.w2), s(c.w1, c.w3), s(c.w0, c.w1), s(c.w2, c.w3)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → ∃ i, es i = e := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact ⟨0, by simpa [es] using hz.symm⟩
      · exact ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact ⟨1, by simpa [es] using hz.symm⟩
      · exact ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact ⟨2, by simpa [es] using hz.symm⟩
      · exact ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨6, by simpa [es] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact ⟨3, by simpa [es] using hz.symm⟩
      · exact ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨7, by simpa [es] using hz.symm⟩
    · rcases hall_w0 z hadjz with rfl | rfl | rfl
      · exact ⟨4, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨8, by simpa [es] using hz.symm⟩
      · exact ⟨10, by simpa [es] using hz.symm⟩
    · rcases hall_w1 z hadjz with rfl | rfl | rfl
      · exact ⟨5, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨9, by simpa [es] using hz.symm⟩
      · exact ⟨10, by simpa [es, Sym2.eq_swap] using hz.symm⟩
    · rcases hall_w2 z hadjz with rfl | rfl | rfl
      · exact ⟨6, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨8, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨11, by simpa [es] using hz.symm⟩
    · rcases hall_w3 z hadjz with rfl | rfl | rfl
      · exact ⟨7, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨9, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact ⟨11, by simpa [es, Sym2.eq_swap] using hz.symm⟩
  have hclosed : ∀ u ∈ U, ∀ z, G.Adj u z → z ∈ U := by
    intro u huU z hadjz
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU ⊢
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl <;> tauto
    · rcases c.hall1 z hadjz with rfl | rfl | rfl <;> tauto
    · rcases c.hall2 z hadjz with rfl | rfl | rfl <;> tauto
    · rcases c.hall3 z hadjz with rfl | rfl | rfl <;> tauto
    · rcases hall_w0 z hadjz with rfl | rfl | rfl <;> tauto
    · rcases hall_w1 z hadjz with rfl | rfl | rfl <;> tauto
    · rcases hall_w2 z hadjz with rfl | rfl | rfl <;> tauto
    · rcases hall_w3 z hadjz with rfl | rfl | rfl <;> tauto
  let a : Fin 12 → Fin 10 := f2Color
  have havail : ∀ i : Fin 12, a i ∈ avail G U φ (es i) := by
    intro i; rw [mem_avail_iff]
    intro f ⟨x, hx, y, hy, hxy⟩ _
    have hxU : x ∈ U := by
      fin_cases i <;> dsimp [es] at hx <;> rw [Sym2.mem_iff] at hx <;> rcases hx with rfl | rfl <;> simp [U]
    have hyU : y ∉ U := by
      have hf := f.2; rw [deleteVerts_mem_edgeSet_iff] at hf; exact hf.2 y hy
    rcases hxy with rfl | hadjxy
    · exact hyU hxU
    · exact hyU (hclosed x hxU y hadjxy)
  have hns_0_11 : ¬ sees G (es 0) (es 11) := not_sees_mk
    ⟨c.hw2_off.1.symm, fun h => by rcases c.hall0 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.1 h1; exact c.hw2_off.2.2.2 h1; exact hne02 h1.symm⟩
    ⟨c.hw3_off.1.symm, fun h => by rcases c.hall0 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.1 h1; exact c.hw3_off.2.2.2 h1; exact c.hw30 h1⟩
    ⟨c.hw2_off.2.1.symm, fun h => by rcases c.hall1 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.2.1 h1; exact c.hw2_off.1 h1; exact c.hw12 h1.symm⟩
    ⟨c.hw3_off.2.1.symm, fun h => by rcases c.hall1 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.1 h1; exact c.hw3_off.1 h1; exact hne13 h1.symm⟩
  have hns_2_10 : ¬ sees G (es 2) (es 10) := not_sees_mk
    ⟨c.hw0_off.2.2.1.symm, fun h => by rcases c.hall2 c.w0 h with h1 | h1 | h1; exact c.hw0_off.2.2.2 h1; exact c.hw0_off.2.1 h1; exact hne02 h1⟩
    ⟨c.hw1_off.2.2.1.symm, fun h => by rcases c.hall2 c.w1 h with h1 | h1 | h1; exact c.hw1_off.2.2.2 h1; exact c.hw1_off.2.1 h1; exact c.hw12 h1⟩
    ⟨c.hw0_off.2.2.2.symm, fun h => by rcases c.hall3 c.w0 h with h1 | h1 | h1; exact c.hw0_off.1 h1; exact c.hw0_off.2.2.1 h1; exact c.hw30 h1.symm⟩
    ⟨c.hw1_off.2.2.2.symm, fun h => by rcases c.hall3 c.w1 h with h1 | h1 | h1; exact c.hw1_off.1 h1; exact c.hw1_off.2.2.1 h1; exact hne13 h1⟩
  exact hG.no_col (extend_coloring_of_cover hφ es hcov a havail fun i j hne hsee hce => by
    have hij : i ≠ j := fun h => hne (congrArg es h)
    have hpair : (i = 0 ∧ j = 11) ∨ (i = 11 ∧ j = 0) ∨ (i = 2 ∧ j = 10) ∨ (i = 10 ∧ j = 2) :=
      f2_eq_pairs i j hij hce
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hns_0_11 hsee
    · exact hns_0_11 (sees_symm hsee)
    · exact hns_2_10 hsee
    · exact hns_2_10 (sees_symm hsee))

set_option maxHeartbeats 800000 in
private lemma no_C4_F1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G)
    (hne02 : c.w0 ≠ c.w2) (hne13 : c.w1 ≠ c.w3)
    (hadj02 : G.Adj c.w0 c.w2) (hadj13 : G.Adj c.w1 c.w3)
    (hc01 : G.Adj c.w0 c.w1) (hn23 : ¬ G.Adj c.w2 c.w3)
    (hn03 : ¬ G.Adj c.w0 c.w3) (hn21 : ¬ G.Adj c.w2 c.w1) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3, c.w0, c.w1, c.w2, c.w3}
  have hall_w0 : ∀ z, G.Adj c.w0 z → z = c.v0 ∨ z = c.w2 ∨ z = c.w1 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw0.symm hadj02 c.hw2_off.1.symm
    have hzw : c.w1 = z' := by
      rcases hall c.w1 hc01 with h | h | h; exact absurd h c.hw1_off.1; exact absurd h c.hw12; exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hzw.symm)
  have hall_w1 : ∀ z, G.Adj c.w1 z → z = c.v1 ∨ z = c.w3 ∨ z = c.w0 := by
    obtain ⟨z', _, _, _, hall⟩ := hG.exists_third_neighbor c.hw1.symm hadj13 c.hw3_off.2.1.symm
    have hzw : c.w0 = z' := by
      rcases hall c.w0 hc01.symm with h | h | h; exact absurd h c.hw0_off.2.1; exact absurd h c.hw30.symm; exact h
    intro z hz; rcases hall z hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hzw.symm)
  obtain ⟨z2, hz2, hz2_v2, hz2_w0, hall_w2⟩ := hG.exists_third_neighbor c.hw2.symm hadj02.symm c.hw0_off.2.2.1.symm
  obtain ⟨z3, hz3, hz3_v3, hz3_w1, hall_w3⟩ := hG.exists_third_neighbor c.hw3.symm hadj13.symm c.hw1_off.2.2.2.symm
  have hz2U : z2 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨?_, ?_, hz2_v2, ?_, hz2_w0, ?_, (G.ne_of_adj hz2).symm, ?_⟩
    · intro h; exact hG.no_triangle hadj02.symm c.hw0.symm (h ▸ hz2).symm
    · intro h; exact hG.no_triangle c.h12 c.hw2 (h ▸ hz2)
    · intro h; exact hG.no_triangle c.h23 (h ▸ hz2).symm c.hw2.symm
    · intro h; exact hn21 (h ▸ hz2)
    · intro h; exact hn23 (h ▸ hz2)
  have hz3U : z3 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨?_, ?_, ?_, hz3_v3, ?_, hz3_w1, ?_, (G.ne_of_adj hz3).symm⟩
    · intro h; exact hG.no_triangle c.h30 (h ▸ hz3).symm c.hw3.symm
    · intro h; exact hG.no_triangle hadj13.symm c.hw1.symm (h ▸ hz3).symm
    · intro h; exact hG.no_triangle c.h23 c.hw3 (h ▸ hz3)
    · intro h; exact hn03 (h ▸ hz3).symm
    · intro h; exact hn23 (h ▸ hz3).symm
  have hd_z2 : (deleteVerts G U).degree z2 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz2.symm
  have hd_z3 : (deleteVerts G U).degree z3 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz3.symm
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let outs : Fin 2 → Sym2 V := ![s(c.w2, z2), s(c.w3, z3)]
  have hout0 : 4 ≤ (avail G U φ (outs 0)).card := avail_pendant_ge hG U φ c.w2 z2 (by simp [U]) hz2U
    (fun z hz hne => by rcases hall_w2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z2
  have hout1 : 4 ≤ (avail G U φ (outs 1)).card := avail_pendant_ge hG U φ c.w3 z3 (by simp [U]) hz3U
    (fun z hz hne => by rcases hall_w3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z3
  obtain ⟨d, hdinj, hdmem⟩ := greedy_distinct_color (fun j => avail G U φ (outs j)) fun j => by
    fin_cases j
    · change 0 < (avail G U φ (outs 0)).card; omega
    · change 1 < (avail G U φ (outs 1)).card; omega
  let es : Fin 11 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v1, c.w1), s(c.v2, c.w2), s(c.v3, c.w3),
    s(c.w0, c.w2), s(c.w1, c.w3), s(c.w0, c.w1)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → (∃ i, es i = e) ∨ (∃ j, outs j = e) := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨0, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨1, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨2, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨6, by simpa [es] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨3, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨7, by simpa [es] using hz.symm⟩
    · rcases hall_w0 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨4, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨8, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨10, by simpa [es] using hz.symm⟩
    · rcases hall_w1 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨5, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨9, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨10, by simpa [es, Sym2.eq_swap] using hz.symm⟩
    · rcases hall_w2 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨6, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨8, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inr ⟨0, by simpa [outs] using hz.symm⟩
    · rcases hall_w3 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨7, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨9, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inr ⟨1, by simpa [outs] using hz.symm⟩
  -- Helper: vertices inside U with no neighbors outside U
  have hU_in : ∀ u ∈ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w1} : Finset V), ∀ z, G.Adj u z → z ∈ U := by
    intro u hu z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hz with rfl | rfl | rfl <;> simp [U]
    · rcases c.hall1 z hz with rfl | rfl | rfl <;> simp [U]
    · rcases c.hall2 z hz with rfl | rfl | rfl <;> simp [U]
    · rcases c.hall3 z hz with rfl | rfl | rfl <;> simp [U]
    · rcases hall_w0 z hz with rfl | rfl | rfl <;> simp [U]
    · rcases hall_w1 z hz with rfl | rfl | rfl <;> simp [U]
  have hav10 : ∀ u v, u ∈ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w1} : Finset V) →
      v ∈ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w1} : Finset V) → 10 ≤ (avail G U φ s(u, v)).card := by
    intro u v hu hv
    have huU : u ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [U]
    have hvU : v ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [U]
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, v) f)).card ≤ 0 := by
      have := card_seeing_le_sum G U u v ∅ (fun y hyU hy => by
        rcases hy with rfl | rfl | h | h
        · exact absurd huU hyU
        · exact absurd hvU hyU
        · exact absurd (hU_in u hu y h) hyU
        · exact absurd (hU_in v hv y h) hyU)
      simpa using this
    exact card_avail_ge G U φ s(u, v) 0 hsee
  -- Helper: non-seeing against `outs 0 = s(w2, z2)` or `outs 1 = s(w3, z3)`
  have hn_not_out : ∀ u, u ∈ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w1} : Finset V) →
      (¬ G.Adj u c.w2 → u ≠ c.w2 ∧ ¬ G.Adj u c.w2 ∧ u ≠ z2 ∧ ¬ G.Adj u z2) ∧
      (¬ G.Adj u c.w3 → u ≠ c.w3 ∧ ¬ G.Adj u c.w3 ∧ u ≠ z3 ∧ ¬ G.Adj u z3) := by
    intro u hu
    have huU : u ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [U]
    have huw2 : u ≠ c.w2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact c.hw2_off.1.symm
      · exact c.hw2_off.2.1.symm
      · exact c.hw2_off.2.2.1.symm
      · exact c.hw2_off.2.2.2.symm
      · exact hne02
      · exact c.hw12
    have huw3 : u ≠ c.w3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact c.hw3_off.1.symm
      · exact c.hw3_off.2.1.symm
      · exact c.hw3_off.2.2.1.symm
      · exact c.hw3_off.2.2.2.symm
      · exact c.hw30.symm
      · exact hne13
    exact ⟨fun hn => ⟨huw2, hn, fun h => hz2U (h ▸ huU), fun h => hz2U (hU_in u hu z2 h)⟩,
           fun hn => ⟨huw3, hn, fun h => hz3U (h ▸ huU), fun h => hz3U (hU_in u hu z3 h)⟩⟩
  have hnw2_v0 : ¬ G.Adj c.v0 c.w2 := fun h => by rcases c.hall0 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.1 h1; exact c.hw2_off.2.2.2 h1; exact hne02 h1.symm
  have hnw2_v1 : ¬ G.Adj c.v1 c.w2 := fun h => by rcases c.hall1 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.2.1 h1; exact c.hw2_off.1 h1; exact c.hw12 h1.symm
  have hnw2_v3 : ¬ G.Adj c.v3 c.w2 := fun h => by rcases c.hall3 c.w2 h with h1 | h1 | h1; exact c.hw2_off.1 h1; exact c.hw2_off.2.2.1 h1; exact c.hw23 h1
  have hnw3_v0 : ¬ G.Adj c.v0 c.w3 := fun h => by rcases c.hall0 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.1 h1; exact c.hw3_off.2.2.2 h1; exact c.hw30 h1
  have hnw3_v1 : ¬ G.Adj c.v1 c.w3 := fun h => by rcases c.hall1 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.1 h1; exact c.hw3_off.1 h1; exact hne13 h1.symm
  have hnw3_v2 : ¬ G.Adj c.v2 c.w3 := fun h => by rcases c.hall2 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.2 h1; exact c.hw3_off.2.1 h1; exact c.hw23 h1.symm
  let S : Fin 11 → Finset (Fin 10) := fun i => availAfter G U φ outs d (es i)
  -- Helper for edges hitting `w2` (`f2`, `g`): always ≥ 7 (whether z2 = z3 or z2 ≠ z3!)
  have hS_w2 : ∀ u ∈ ({c.v2, c.w0} : Finset V), 7 ≤ (availAfter G U φ outs d s(u, c.w2)).card := by
    intro u hu
    have hu6 : u ∈ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w1} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
    have huU : u ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [U]
    have hsee_le : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, c.w2) f)).card ≤ (deleteVerts G U).degree z2 := by
      have := card_seeing_le_sum G U u c.w2 {z2} (fun y hyU hy => by
        rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
        · exact absurd huU hyU
        · exact absurd (by simp [U]) hyU
        · exact absurd (hU_in u hu6 y h) hyU
        · rcases hall_w2 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
      simpa using this
    have hc := card_availAfter_ge G U φ outs d s(u, c.w2)
    by_cases hzz : z2 = z3
    · have hd1 : (deleteVerts G U).degree z2 ≤ 1 :=
        deg_deleteVerts_le_of_two hG U c.hw23 (by simp [U]) (by simp [U]) hz2.symm (hzz ▸ hz3.symm)
      have ha9 := card_avail_ge G U φ s(u, c.w2) 1 (hsee_le.trans hd1)
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w2) (outs j))).card ≤ 2 := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w2) (outs j)))
      omega
    · have ha8 := card_avail_ge G U φ s(u, c.w2) 2 (hsee_le.trans hd_z2)
      have hun3 : ¬ G.Adj u c.w3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl; exact hnw3_v2; exact hn03
      have hpu := (hn_not_out u hu6).2 hun3
      have hns1 : ¬ sees G s(u, c.w2) (outs 1) := not_sees_mk ⟨hpu.1, hpu.2.1⟩ ⟨hpu.2.2.1, hpu.2.2.2⟩
        ⟨c.hw23, hn23⟩ ⟨fun h => hz3U (by simp [U, ← h]), fun h => by
          rcases hall_w2 z3 h with h1 | h1 | h1; exact hz3U (by simp [U, h1]); exact hz3U (by simp [U, h1]); exact hzz h1.symm⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w2) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w2) (outs j)) ⊆ {0} := by
          intro j hj; simp only [Finset.mem_singleton]
          fin_cases j; rfl; exact absurd (Finset.mem_filter.mp hj).2 hns1
        simpa using Finset.card_le_card hsub
      omega
  -- Helper for edges hitting `w3` (`f3`, `g'`): always ≥ 7!
  have hS_w3 : ∀ u ∈ ({c.v3, c.w1} : Finset V), 7 ≤ (availAfter G U φ outs d s(u, c.w3)).card := by
    intro u hu
    have hu6 : u ∈ ({c.v0, c.v1, c.v2, c.v3, c.w0, c.w1} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
    have huU : u ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [U]
    have hsee_le : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(u, c.w3) f)).card ≤ (deleteVerts G U).degree z3 := by
      have := card_seeing_le_sum G U u c.w3 {z3} (fun y hyU hy => by
        rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
        · exact absurd huU hyU
        · exact absurd (by simp [U]) hyU
        · exact absurd (hU_in u hu6 y h) hyU
        · rcases hall_w3 y h with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl)
      simpa using this
    have hc := card_availAfter_ge G U φ outs d s(u, c.w3)
    by_cases hzz : z2 = z3
    · have hd1 : (deleteVerts G U).degree z3 ≤ 1 :=
        deg_deleteVerts_le_of_two hG U c.hw23 (by simp [U]) (by simp [U]) (hzz ▸ hz2.symm) hz3.symm
      have ha9 := card_avail_ge G U φ s(u, c.w3) 1 (hsee_le.trans hd1)
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w3) (outs j))).card ≤ 2 := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w3) (outs j)))
      omega
    · have ha8 := card_avail_ge G U φ s(u, c.w3) 2 (hsee_le.trans hd_z3)
      have hun2 : ¬ G.Adj u c.w2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl; exact hnw2_v3; exact fun h => hn21 h.symm
      have hpu := (hn_not_out u hu6).1 hun2
      have hns0 : ¬ sees G s(u, c.w3) (outs 0) := not_sees_mk ⟨hpu.1, hpu.2.1⟩ ⟨hpu.2.2.1, hpu.2.2.2⟩
        ⟨c.hw23.symm, fun h => hn23 h.symm⟩ ⟨fun h => hz2U (by simp [U, ← h]), fun h => by
          rcases hall_w3 z2 h with h1 | h1 | h1; exact hz2U (by simp [U, h1]); exact hz2U (by simp [U, h1]); exact hzz h1⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w3) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(u, c.w3) (outs j)) ⊆ {1} := by
          intro j hj; simp only [Finset.mem_singleton]
          fin_cases j; exact absurd (Finset.mem_filter.mp hj).2 hns0; rfl
        simpa using Finset.card_le_card hsub
      omega
  have hSbd : ∀ i : Fin 11, (match i.val with
      | 0 => 10 | 1 | 3 | 4 | 5 => 9 | 2 | 10 => 8 | _ => 7) ≤ (S i).card := by
    intro i; fin_cases i
    · have ha := hav10 c.v0 c.v1 (by simp) (by simp)
      have h0 := hn_not_out c.v0 (by simp); have h1 := hn_not_out c.v1 (by simp)
      have hns0 : ¬ sees G s(c.v0, c.v1) (outs 0) :=
        let p0 := h0.1 hnw2_v0; let p1 := h1.1 hnw2_v1
        not_sees_mk ⟨p0.1, p0.2.1⟩ ⟨p0.2.2.1, p0.2.2.2⟩ ⟨p1.1, p1.2.1⟩ ⟨p1.2.2.1, p1.2.2.2⟩
      have hns1 : ¬ sees G s(c.v0, c.v1) (outs 1) :=
        let p0 := h0.2 hnw3_v0; let p1 := h1.2 hnw3_v1
        not_sees_mk ⟨p0.1, p0.2.1⟩ ⟨p0.2.2.1, p0.2.2.2⟩ ⟨p1.1, p1.2.1⟩ ⟨p1.2.2.1, p1.2.2.2⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v0, c.v1) (outs j))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; fin_cases j; exact hns0; exact hns1
      have hc := card_availAfter_ge G U φ outs d s(c.v0, c.v1); change 10 ≤ (availAfter G U φ outs d s(c.v0, c.v1)).card; omega
    · have ha := hav10 c.v1 c.v2 (by simp) (by simp)
      have h1 := (hn_not_out c.v1 (by simp)).2 hnw3_v1; have h2 := (hn_not_out c.v2 (by simp)).2 hnw3_v2
      have hns1 : ¬ sees G s(c.v1, c.v2) (outs 1) :=
        not_sees_mk ⟨h1.1, h1.2.1⟩ ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.1, h2.2.1⟩ ⟨h2.2.2.1, h2.2.2.2⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v1, c.v2) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(c.v1, c.v2) (outs j)) ⊆ {0} := by
          intro j hj; simp only [Finset.mem_singleton]; fin_cases j; rfl; exact absurd (Finset.mem_filter.mp hj).2 hns1
        simpa using Finset.card_le_card hsub
      have hc := card_availAfter_ge G U φ outs d s(c.v1, c.v2); change 9 ≤ (availAfter G U φ outs d s(c.v1, c.v2)).card; omega
    · have ha := hav10 c.v2 c.v3 (by simp) (by simp)
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v2, c.v3) (outs j))).card ≤ 2 := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v2, c.v3) (outs j)))
      have hc := card_availAfter_ge G U φ outs d s(c.v2, c.v3); change 8 ≤ (availAfter G U φ outs d s(c.v2, c.v3)).card; omega
    · have ha := hav10 c.v3 c.v0 (by simp) (by simp)
      have h3 := (hn_not_out c.v3 (by simp)).1 hnw2_v3; have h0 := (hn_not_out c.v0 (by simp)).1 hnw2_v0
      have hns0 : ¬ sees G s(c.v3, c.v0) (outs 0) :=
        not_sees_mk ⟨h3.1, h3.2.1⟩ ⟨h3.2.2.1, h3.2.2.2⟩ ⟨h0.1, h0.2.1⟩ ⟨h0.2.2.1, h0.2.2.2⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v3, c.v0) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(c.v3, c.v0) (outs j)) ⊆ {1} := by
          intro j hj; simp only [Finset.mem_singleton]; fin_cases j; exact absurd (Finset.mem_filter.mp hj).2 hns0; rfl
        simpa using Finset.card_le_card hsub
      have hc := card_availAfter_ge G U φ outs d s(c.v3, c.v0); change 9 ≤ (availAfter G U φ outs d s(c.v3, c.v0)).card; omega
    · have ha := hav10 c.v0 c.w0 (by simp) (by simp)
      have h0 := (hn_not_out c.v0 (by simp)).2 hnw3_v0; have hw := (hn_not_out c.w0 (by simp)).2 hn03
      have hns1 : ¬ sees G s(c.v0, c.w0) (outs 1) :=
        not_sees_mk ⟨h0.1, h0.2.1⟩ ⟨h0.2.2.1, h0.2.2.2⟩ ⟨hw.1, hw.2.1⟩ ⟨hw.2.2.1, hw.2.2.2⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v0, c.w0) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(c.v0, c.w0) (outs j)) ⊆ {0} := by
          intro j hj; simp only [Finset.mem_singleton]; fin_cases j; rfl; exact absurd (Finset.mem_filter.mp hj).2 hns1
        simpa using Finset.card_le_card hsub
      have hc := card_availAfter_ge G U φ outs d s(c.v0, c.w0); change 9 ≤ (availAfter G U φ outs d s(c.v0, c.w0)).card; omega
    · have ha := hav10 c.v1 c.w1 (by simp) (by simp)
      have h1 := (hn_not_out c.v1 (by simp)).1 hnw2_v1; have hw := (hn_not_out c.w1 (by simp)).1 (fun h => hn21 h.symm)
      have hns0 : ¬ sees G s(c.v1, c.w1) (outs 0) :=
        not_sees_mk ⟨h1.1, h1.2.1⟩ ⟨h1.2.2.1, h1.2.2.2⟩ ⟨hw.1, hw.2.1⟩ ⟨hw.2.2.1, hw.2.2.2⟩
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.v1, c.w1) (outs j))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun j : Fin 2 => sees G s(c.v1, c.w1) (outs j)) ⊆ {1} := by
          intro j hj; simp only [Finset.mem_singleton]; fin_cases j; exact absurd (Finset.mem_filter.mp hj).2 hns0; rfl
        simpa using Finset.card_le_card hsub
      have hc := card_availAfter_ge G U φ outs d s(c.v1, c.w1); change 9 ≤ (availAfter G U φ outs d s(c.v1, c.w1)).card; omega
    · exact hS_w2 c.v2 (by simp)
    · exact hS_w3 c.v3 (by simp)
    · exact hS_w2 c.w0 (by simp)
    · exact hS_w3 c.w1 (by simp)
    · have ha := hav10 c.w0 c.w1 (by simp) (by simp)
      have hflt : (Finset.univ.filter (fun j : Fin 2 => sees G s(c.w0, c.w1) (outs j))).card ≤ 2 := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin 2 => sees G s(c.w0, c.w1) (outs j)))
      have hc := card_availAfter_ge G U φ outs d s(c.w0, c.w1); change 8 ≤ (availAfter G U φ outs d s(c.w0, c.w1)).card; omega
  have hns_8_7 : ¬ sees G (es 8) (es 7) := not_sees_mk
    ⟨c.hw0_off.2.2.2, fun h => by rcases hall_w0 c.v3 h with h1 | h1 | h1; exact c.hv03.symm h1; exact c.hw2_off.2.2.2 h1.symm; exact c.hw1_off.2.2.2 h1.symm⟩
    ⟨c.hw30.symm, hn03⟩
    ⟨c.hw2_off.2.2.2, fun h => hnw2_v3 h.symm⟩
    ⟨c.hw23, hn23⟩
  rcases hall_or_bad S with ⟨a, hinj, hmem⟩ | ⟨I, hbad⟩
  · exact hG.no_col (extend_coloring_with_outer hφ es outs hcov d hdmem
      (fun j1 j2 hne _ hce => hne (congrArg outs (hdinj hce)))
      a hmem (fun i1 i2 hne _ hce => hne (congrArg es (hinj hce))))
  · have h7 : 7 < I.card := hall_bad_not_le hbad (T := ∅) (k := 7)
      (fun i _ => by have := hSbd i; fin_cases i <;> dsimp at * <;> norm_num at this <;> omega) (by simp only [Finset.card_empty]; omega)
    have h8 : 8 < I.card := hall_bad_not_le hbad (T := {6, 7, 8, 9}) (k := 8)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi <;> omega)
      (by have : ({6, 7, 8, 9} : Finset (Fin 11)).card = 4 := (by simp); omega)
    have h9 : 9 < I.card := hall_bad_not_le hbad (T := {2, 6, 7, 8, 9, 10}) (k := 9)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi <;> omega)
      (by have : ({2, 6, 7, 8, 9, 10} : Finset (Fin 11)).card = 6 := (by simp); omega)
    have h78 : (8 : Fin 11) ∈ I ∧ (7 : Fin 11) ∈ I := by
      have h0not : I.card = 10 → (0 : Fin 11) ∉ I := fun h10 h0I => by
        have h1 := Finset.card_le_card (Finset.subset_biUnion_of_mem S h0I)
        have hS0 := hSbd 0; dsimp at hS0; norm_num at hS0; omega
      have hIle : I.card ≤ 11 := by simpa using Finset.card_le_univ I
      by_cases h11 : I.card = 11
      · have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using h11)
        exact ⟨hIu ▸ Finset.mem_univ 8, hIu ▸ Finset.mem_univ 7⟩
      · have h10 : I.card = 10 := by omega
        have hIsub : I ⊆ Finset.univ.erase 0 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => h0not h10 (h ▸ hx), Finset.mem_univ _⟩
        have hIeq : I = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hIsub (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
        rw [hIeq]; simp
    have hS8 := hSbd 8; have hS7 := hSbd 7; dsimp at hS8 hS7; norm_num at hS8 hS7
    have hIle : I.card ≤ 11 := by simpa using Finset.card_le_univ I
    obtain ⟨α, hα⟩ := hall_pair_inter S hbad h78.1 h78.2 (by omega)
    rw [Finset.mem_inter] at hα
    rcases hall_subtype_or_bad (fun i : Fin 11 => i ≠ 8 ∧ i ≠ 7) (fun i => (S i).erase α) with ⟨f, hfinj, hfmem⟩ | ⟨J, hJbad⟩
    · obtain ⟨a, haS, hap⟩ := color_with_one_pair hα.1 hα.2 f hfinj hfmem
      exact hG.no_col (extend_coloring_with_outer hφ es outs hcov d hdmem
        (fun j1 j2 hne _ hce => hne (congrArg outs (hdinj hce)))
        a haS fun i1 i2 hne hsee hce => by
          have hij : i1 ≠ i2 := fun h => hne (congrArg es h)
          rcases hap i1 i2 hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hns_8_7 hsee
          · exact hns_8_7 (sees_symm hsee))
    · have h6 : 6 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α) hJbad (T := ∅) (k := 6) (fun i hi _ => by
        have hSi := hSbd i; have := card_erase_ge (S i) α; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
      have h7' : 7 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α) hJbad (T := {6, 9}) (k := 7) (fun i hi hT => by
        have hSi := hSbd i; have := card_erase_ge (S i) α; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega)
        (by have : ({6, 9} : Finset (Fin 11)).card = 2 := (by simp); omega)
      have h8' : 8 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α) hJbad (T := {2, 6, 9, 10}) (k := 8) (fun i hi hT => by
        have hSi := hSbd i; have := card_erase_ge (S i) α; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT <;> omega)
        (by have : ({2, 6, 9, 10} : Finset (Fin 11)).card = 4 := (by simp); omega)
      have h9' : 9 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α) hJbad (T := {1, 2, 3, 4, 5, 6, 9, 10}) (k := 9) (fun i hi hT => by
        have hSi := hSbd i; have := card_erase_ge (S i) α; fin_cases i <;> dsimp at * <;> norm_num at hSi <;> simp at hi hT; omega)
        (by have : ({1, 2, 3, 4, 5, 6, 9, 10} : Finset (Fin 11)).card = 8 := (by simp); omega)
      have hJle := card_subtype_le_compl J ({8, 7} : Finset (Fin 11)) (fun i hi => by simp [hi.1, hi.2])
      have : ({8, 7} : Finset (Fin 11)).card = 2 := by simp
      omega

set_option maxHeartbeats 800000 in
private lemma no_C4_F0 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G)
    (hne02 : c.w0 ≠ c.w2) (hne13 : c.w1 ≠ c.w3)
    (hadj02 : G.Adj c.w0 c.w2) (hadj13 : G.Adj c.w1 c.w3)
    (hn01 : ¬ G.Adj c.w0 c.w1) (hn03 : ¬ G.Adj c.w0 c.w3)
    (hn21 : ¬ G.Adj c.w2 c.w1) (hn23 : ¬ G.Adj c.w2 c.w3) : False := by
  let U : Finset V := {c.v0, c.v1, c.v2, c.v3, c.w0, c.w1, c.w2, c.w3}
  obtain ⟨z0, hz0, hz0_v0, hz0_w2, hall_w0⟩ := hG.exists_third_neighbor c.hw0.symm hadj02 c.hw2_off.1.symm
  obtain ⟨z1, hz1, hz1_v1, hz1_w3, hall_w1⟩ := hG.exists_third_neighbor c.hw1.symm hadj13 c.hw3_off.2.1.symm
  obtain ⟨z2, hz2, hz2_v2, hz2_w0, hall_w2⟩ := hG.exists_third_neighbor c.hw2.symm hadj02.symm c.hw0_off.2.2.1.symm
  obtain ⟨z3, hz3, hz3_v3, hz3_w1, hall_w3⟩ := hG.exists_third_neighbor c.hw3.symm hadj13.symm c.hw1_off.2.2.2.symm
  have hz0U : z0 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨hz0_v0, ?_, ?_, ?_, (G.ne_of_adj hz0).symm, ?_, hz0_w2, ?_⟩
    · intro h; exact hG.no_triangle c.h01 (h ▸ hz0).symm c.hw0.symm
    · intro h; exact hG.no_triangle hadj02 c.hw2.symm (h ▸ hz0).symm
    · intro h; exact hG.no_triangle c.h30 c.hw0 (h ▸ hz0)
    · intro h; exact hn01 (h ▸ hz0)
    · intro h; exact hn03 (h ▸ hz0)
  have hz1U : z1 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨?_, hz1_v1, ?_, ?_, ?_, (G.ne_of_adj hz1).symm, ?_, hz1_w3⟩
    · intro h; exact hG.no_triangle c.h01 c.hw1 (h ▸ hz1)
    · intro h; exact hG.no_triangle c.h12 (h ▸ hz1).symm c.hw1.symm
    · intro h; exact hG.no_triangle hadj13 c.hw3.symm (h ▸ hz1).symm
    · intro h; exact hn01 (h ▸ hz1).symm
    · intro h; exact hn21 (h ▸ hz1).symm
  have hz2U : z2 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨?_, ?_, hz2_v2, ?_, hz2_w0, ?_, (G.ne_of_adj hz2).symm, ?_⟩
    · intro h; exact hG.no_triangle hadj02.symm c.hw0.symm (h ▸ hz2).symm
    · intro h; exact hG.no_triangle c.h12 c.hw2 (h ▸ hz2)
    · intro h; exact hG.no_triangle c.h23 (h ▸ hz2).symm c.hw2.symm
    · intro h; exact hn21 (h ▸ hz2)
    · intro h; exact hn23 (h ▸ hz2)
  have hz3U : z3 ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨?_, ?_, ?_, hz3_v3, ?_, hz3_w1, ?_, (G.ne_of_adj hz3).symm⟩
    · intro h; exact hG.no_triangle c.h30 (h ▸ hz3).symm c.hw3.symm
    · intro h; exact hG.no_triangle hadj13.symm c.hw1.symm (h ▸ hz3).symm
    · intro h; exact hG.no_triangle c.h23 c.hw3 (h ▸ hz3)
    · intro h; exact hn03 (h ▸ hz3).symm
    · intro h; exact hn23 (h ▸ hz3).symm
  have hz02 : z0 ≠ z2 := fun h => hG.no_triangle hadj02 hz2 (h ▸ hz0).symm
  have hz13 : z1 ≠ z3 := fun h => hG.no_triangle hadj13 hz3 (h ▸ hz1).symm
  have hd_z0 : (deleteVerts G U).degree z0 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz0.symm
  have hd_z1 : (deleteVerts G U).degree z1 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz1.symm
  have hd_z2 : (deleteVerts G U).degree z2 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz2.symm
  have hd_z3 : (deleteVerts G U).degree z3 ≤ 2 := deg_deleteVerts_le_of_one hG U (by simp [U]) hz3.symm
  obtain ⟨φ, hφ⟩ := hG.color_deleteVerts U (by simp [U]) c.h01
  let outs : Fin 4 → Sym2 V := ![s(c.w0, z0), s(c.w1, z1), s(c.w2, z2), s(c.w3, z3)]
  have hout : ∀ j : Fin 4, j.val < (avail G U φ (outs j)).card := by
    intro j; fin_cases j
    · have := avail_pendant_ge hG U φ c.w0 z0 (by simp [U]) hz0U
        (fun z hz hne => by rcases hall_w0 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z0
      change 0 < (avail G U φ s(c.w0, z0)).card; omega
    · have := avail_pendant_ge hG U φ c.w1 z1 (by simp [U]) hz1U
        (fun z hz hne => by rcases hall_w1 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z1
      change 1 < (avail G U φ s(c.w1, z1)).card; omega
    · have := avail_pendant_ge hG U φ c.w2 z2 (by simp [U]) hz2U
        (fun z hz hne => by rcases hall_w2 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z2
      change 2 < (avail G U φ s(c.w2, z2)).card; omega
    · have := avail_pendant_ge hG U φ c.w3 z3 (by simp [U]) hz3U
        (fun z hz hne => by rcases hall_w3 z hz with rfl | rfl | rfl; simp [U]; simp [U]; exact absurd rfl hne) hd_z3
      change 3 < (avail G U φ s(c.w3, z3)).card; omega
  obtain ⟨d, hdinj, hdmem⟩ := greedy_distinct_color (fun j => avail G U φ (outs j)) hout
  let es : Fin 10 → Sym2 V := ![s(c.v0, c.v1), s(c.v1, c.v2), s(c.v2, c.v3), s(c.v3, c.v0),
    s(c.v0, c.w0), s(c.v1, c.w1), s(c.v2, c.w2), s(c.v3, c.w3), s(c.w0, c.w2), s(c.w1, c.w3)]
  have hcov : ∀ e ∈ G.edgeSet, (∃ u ∈ U, u ∈ e) → (∃ i, es i = e) ∨ (∃ j, outs j = e) := by
    intro e he ⟨u, huU, hue⟩
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hue
    have hadjz : G.Adj u z := by rwa [hz] at he
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c.hall0 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨0, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨3, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨4, by simpa [es] using hz.symm⟩
    · rcases c.hall1 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨1, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨0, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨5, by simpa [es] using hz.symm⟩
    · rcases c.hall2 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨2, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨1, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨6, by simpa [es] using hz.symm⟩
    · rcases c.hall3 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨3, by simpa [es] using hz.symm⟩
      · exact Or.inl ⟨2, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨7, by simpa [es] using hz.symm⟩
    · rcases hall_w0 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨4, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨8, by simpa [es] using hz.symm⟩
      · exact Or.inr ⟨0, by simpa [outs] using hz.symm⟩
    · rcases hall_w1 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨5, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨9, by simpa [es] using hz.symm⟩
      · exact Or.inr ⟨1, by simpa [outs] using hz.symm⟩
    · rcases hall_w2 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨6, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨8, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inr ⟨2, by simpa [outs] using hz.symm⟩
    · rcases hall_w3 z hadjz with rfl | rfl | rfl
      · exact Or.inl ⟨7, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inl ⟨9, by simpa [es, Sym2.eq_swap] using hz.symm⟩
      · exact Or.inr ⟨3, by simpa [outs] using hz.symm⟩
  -- Unified neighbor & seeing helpers for F0
  let vArr : Fin 4 → V := ![c.v0, c.v1, c.v2, c.v3]
  let wArr : Fin 4 → V := ![c.w0, c.w1, c.w2, c.w3]
  let zArr : Fin 4 → V := ![z0, z1, z2, z3]
  have hv_in : ∀ i : Fin 4, ∀ z, G.Adj (vArr i) z → z ∈ U := by
    intro i z hz; fin_cases i
    · rcases c.hall0 z hz with rfl | rfl | rfl <;> simp [U]
    · rcases c.hall1 z hz with rfl | rfl | rfl <;> simp [U]
    · rcases c.hall2 z hz with rfl | rfl | rfl <;> simp [U]
    · rcases c.hall3 z hz with rfl | rfl | rfl <;> simp [U]
  have hz_out : ∀ j : Fin 4, zArr j ∉ U := by intro j; fin_cases j <;> assumption
  have hv_ne_w : ∀ i j : Fin 4, vArr i ≠ wArr j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact c.hw0_off.1.symm
    · exact c.hw1_off.1.symm
    · exact c.hw2_off.1.symm
    · exact c.hw3_off.1.symm
    · exact c.hw0_off.2.1.symm
    · exact c.hw1_off.2.1.symm
    · exact c.hw2_off.2.1.symm
    · exact c.hw3_off.2.1.symm
    · exact c.hw0_off.2.2.1.symm
    · exact c.hw1_off.2.2.1.symm
    · exact c.hw2_off.2.2.1.symm
    · exact c.hw3_off.2.2.1.symm
    · exact c.hw0_off.2.2.2.symm
    · exact c.hw1_off.2.2.2.symm
    · exact c.hw2_off.2.2.2.symm
    · exact c.hw3_off.2.2.2.symm
  have hv_nadj_w : ∀ i j : Fin 4, i ≠ j → ¬ G.Adj (vArr i) (wArr j) := by
    intro i j hij h; fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    · rcases c.hall0 c.w1 h with h1 | h1 | h1; exact c.hw1_off.2.1 h1; exact c.hw1_off.2.2.2 h1; exact c.hw01 h1.symm
    · rcases c.hall0 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.1 h1; exact c.hw2_off.2.2.2 h1; exact hne02 h1.symm
    · rcases c.hall0 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.1 h1; exact c.hw3_off.2.2.2 h1; exact c.hw30 h1
    · rcases c.hall1 c.w0 h with h1 | h1 | h1; exact c.hw0_off.2.2.1 h1; exact c.hw0_off.1 h1; exact c.hw01 h1
    · rcases c.hall1 c.w2 h with h1 | h1 | h1; exact c.hw2_off.2.2.1 h1; exact c.hw2_off.1 h1; exact c.hw12 h1.symm
    · rcases c.hall1 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.1 h1; exact c.hw3_off.1 h1; exact hne13 h1.symm
    · rcases c.hall2 c.w0 h with h1 | h1 | h1; exact c.hw0_off.2.2.2 h1; exact c.hw0_off.2.1 h1; exact hne02 h1
    · rcases c.hall2 c.w1 h with h1 | h1 | h1; exact c.hw1_off.2.2.2 h1; exact c.hw1_off.2.1 h1; exact c.hw12 h1
    · rcases c.hall2 c.w3 h with h1 | h1 | h1; exact c.hw3_off.2.2.2 h1; exact c.hw3_off.2.1 h1; exact c.hw23 h1.symm
    · rcases c.hall3 c.w0 h with h1 | h1 | h1; exact c.hw0_off.1 h1; exact c.hw0_off.2.2.1 h1; exact c.hw30 h1.symm
    · rcases c.hall3 c.w1 h with h1 | h1 | h1; exact c.hw1_off.1 h1; exact c.hw1_off.2.2.1 h1; exact hne13 h1
    · rcases c.hall3 c.w2 h with h1 | h1 | h1; exact c.hw2_off.1 h1; exact c.hw2_off.2.2.1 h1; exact c.hw23 h1
  have hv_memU : ∀ i : Fin 4, vArr i ∈ U := by intro i; fin_cases i <;> simp [vArr, U]
  have hw_memU : ∀ i : Fin 4, wArr i ∈ U := by intro i; fin_cases i <;> simp [wArr, U]
  have hw_inj : Function.Injective wArr := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp only [wArr] at h
    all_goals first | rfl | exact absurd h c.hw01 | exact absurd h.symm c.hw01 | exact absurd h hne02 | exact absurd h.symm hne02 | exact absurd h c.hw30.symm | exact absurd h.symm c.hw30.symm | exact absurd h c.hw12 | exact absurd h.symm c.hw12 | exact absurd h hne13 | exact absurd h.symm hne13 | exact absurd h c.hw23 | exact absurd h.symm c.hw23
  have hw_out_eq : ∀ i : Fin 4, ∀ y, y ∉ U → G.Adj (wArr i) y → y = zArr i := by
    intro i y hyU hy; fin_cases i
    · rcases hall_w0 y hy with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
    · rcases hall_w1 y hy with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
    · rcases hall_w2 y hy with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
    · rcases hall_w3 y hy with rfl | rfl | rfl; exact absurd (by simp [U]) hyU; exact absurd (by simp [U]) hyU; rfl
  have hw_nadj_opp : ∀ i j : Fin 4, (i.val + j.val) % 2 = 1 → ¬ G.Adj (wArr i) (wArr j) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp at h
    · exact hn01
    · exact hn03
    · exact fun h' => hn01 h'.symm
    · exact fun h' => hn21 h'.symm
    · exact hn21
    · exact hn23
    · exact fun h' => hn03 h'.symm
    · exact fun h' => hn23 h'.symm
  have houts_eq : ∀ j : Fin 4, outs j = s(wArr j, zArr j) := by intro j; fin_cases j <;> rfl
  -- Bound for cycle edges e_i: ≥ 8
  have hS_cyc : ∀ i : Fin 4, 8 ≤ (availAfter G U φ outs d s(vArr i, vArr ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)).card := by
    intro i
    let i1 : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
    have hsee : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(vArr i, vArr i1) f)).card ≤ 0 := by
      have := card_seeing_le_sum G U (vArr i) (vArr i1) ∅ (fun y hyU hy => by
        rcases hy with rfl | rfl | h | h
        · exact absurd (hv_memU i) hyU
        · exact absurd (hv_memU i1) hyU
        · exact absurd (hv_in i y h) hyU
        · exact absurd (hv_in i1 y h) hyU)
      simpa using this
    have ha10 := card_avail_ge G U φ s(vArr i, vArr i1) 0 hsee
    have hflt : (Finset.univ.filter (fun j : Fin 4 => sees G s(vArr i, vArr i1) (outs j))).card ≤ 2 := by
      have hsub : Finset.univ.filter (fun j : Fin 4 => sees G s(vArr i, vArr i1) (outs j)) ⊆ {i, i1} := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hno; push Not at hno
        have hns : ¬ sees G s(vArr i, vArr i1) (outs j) := by
          rw [houts_eq j]
          exact not_sees_mk
            ⟨hv_ne_w i j, hv_nadj_w i j hno.1.symm⟩ ⟨fun h => hz_out j (h ▸ hv_memU i), fun h => hz_out j (hv_in i _ h)⟩
            ⟨hv_ne_w i1 j, hv_nadj_w i1 j hno.2.symm⟩ ⟨fun h => hz_out j (h ▸ hv_memU i1), fun h => hz_out j (hv_in i1 _ h)⟩
        exact hns (Finset.mem_filter.mp hj).2
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hc := card_availAfter_ge G U φ outs d s(vArr i, vArr i1)
    change 8 ≤ (availAfter G U φ outs d s(vArr i, vArr i1)).card; omega
  -- Bound for pendant edges f_i = s(v_i, w_i): ≥ 6
  have hS_pend : ∀ i : Fin 4, 6 ≤ (availAfter G U φ outs d s(vArr i, wArr i)).card := by
    intro i
    let opp : Fin 4 := ⟨(i.val + 2) % 4, Nat.mod_lt _ (by omega)⟩
    let o1 : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
    let o3 : Fin 4 := ⟨(i.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
    have ho13 : zArr o1 ≠ zArr o3 := by fin_cases i <;> first | exact hz13 | exact hz02.symm | exact hz13.symm | exact hz02
    have hsee_le : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(vArr i, wArr i) f)).card ≤
        (deleteVerts G U).degree (zArr i) := by
      have := card_seeing_le_sum G U (vArr i) (wArr i) {zArr i} (fun y hyU hy => by
        rw [Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
        · exact absurd (hv_memU i) hyU
        · exact absurd (hw_memU i) hyU
        · exact absurd (hv_in i y h) hyU
        · exact hw_out_eq i y hyU h)
      simpa using this
    have hns_opp : ∀ j : Fin 4, (i.val + j.val) % 2 = 1 → zArr i ≠ zArr j → ¬ sees G s(vArr i, wArr i) (outs j) := by
      intro j hpar hzne; rw [houts_eq j]
      have hij : i ≠ j := fun h => by subst h; omega
      exact not_sees_mk
        ⟨hv_ne_w i j, hv_nadj_w i j hij⟩ ⟨fun h => hz_out j (h ▸ hv_memU i), fun h => hz_out j (hv_in i _ h)⟩
        ⟨fun h => hij (hw_inj h), hw_nadj_opp i j hpar⟩
        ⟨fun h => hz_out j (h ▸ hw_memU i), fun h => hzne (hw_out_eq i (zArr j) (hz_out j) h).symm⟩
    have hc := card_availAfter_ge G U φ outs d s(vArr i, wArr i)
    have hzi_adj : G.Adj (zArr i) (wArr i) := by fin_cases i <;> first | exact hz0.symm | exact hz1.symm | exact hz2.symm | exact hz3.symm
    have hzo1_adj : G.Adj (zArr o1) (wArr o1) := by fin_cases i <;> first | exact hz0.symm | exact hz1.symm | exact hz2.symm | exact hz3.symm
    have hzo3_adj : G.Adj (zArr o3) (wArr o3) := by fin_cases i <;> first | exact hz0.symm | exact hz1.symm | exact hz2.symm | exact hz3.symm
    have hwi_o1 : wArr i ≠ wArr o1 := fun h => by have := hw_inj h; fin_cases i <;> simp [o1] at this
    have hwi_o3 : wArr i ≠ wArr o3 := fun h => by have := hw_inj h; fin_cases i <;> simp [o3] at this
    by_cases h1 : zArr i = zArr o1
    · have hd1 : (deleteVerts G U).degree (zArr i) ≤ 1 :=
        deg_deleteVerts_le_of_two hG U hwi_o1 (hw_memU i) (hw_memU o1) hzi_adj (h1 ▸ hzo1_adj)
      have ha9 := card_avail_ge G U φ s(vArr i, wArr i) 1 (hsee_le.trans hd1)
      have hns3 : ¬ sees G s(vArr i, wArr i) (outs o3) :=
        hns_opp o3 (by dsimp [o1, o3]; fin_cases i <;> rfl) (h1 ▸ ho13)
      have hflt : (Finset.univ.filter (fun j : Fin 4 => sees G s(vArr i, wArr i) (outs j))).card ≤ 3 := by
        have hsub : Finset.univ.filter (fun j : Fin 4 => sees G s(vArr i, wArr i) (outs j)) ⊆ Finset.univ.erase o3 :=
          fun j hj => Finset.mem_erase.mpr ⟨fun h => hns3 (h ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ _⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this; exact this
      omega
    · by_cases h3 : zArr i = zArr o3
      · have hd1 : (deleteVerts G U).degree (zArr i) ≤ 1 :=
          deg_deleteVerts_le_of_two hG U hwi_o3 (hw_memU i) (hw_memU o3) hzi_adj (h3 ▸ hzo3_adj)
        have ha9 := card_avail_ge G U φ s(vArr i, wArr i) 1 (hsee_le.trans hd1)
        have hns1 : ¬ sees G s(vArr i, wArr i) (outs o1) :=
          hns_opp o1 (by dsimp [o1, o3]; fin_cases i <;> rfl) h1
        have hflt : (Finset.univ.filter (fun j : Fin 4 => sees G s(vArr i, wArr i) (outs j))).card ≤ 3 := by
          have hsub : Finset.univ.filter (fun j : Fin 4 => sees G s(vArr i, wArr i) (outs j)) ⊆ Finset.univ.erase o1 :=
            fun j hj => Finset.mem_erase.mpr ⟨fun h => hns1 (h ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ _⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this; exact this
        omega
      · have hd2 : (deleteVerts G U).degree (zArr i) ≤ 2 := by fin_cases i <;> assumption
        have ha8 := card_avail_ge G U φ s(vArr i, wArr i) 2 (hsee_le.trans hd2)
        have hflt : (Finset.univ.filter (fun j : Fin 4 => sees G s(vArr i, wArr i) (outs j))).card ≤ 2 := by
          have hsub : Finset.univ.filter (fun j : Fin 4 => sees G s(vArr i, wArr i) (outs j)) ⊆ {i, opp} := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hno; push Not at hno
            have hj_eq : j = o1 ∨ j = o3 := by fin_cases i <;> fin_cases j <;> simp [opp, o1, o3] at hno ⊢
            rcases hj_eq with rfl | rfl
            · exact hns_opp o1 (by dsimp [o1, o3]; fin_cases i <;> rfl) h1 (Finset.mem_filter.mp hj).2
            · exact hns_opp o3 (by dsimp [o1, o3]; fin_cases i <;> rfl) h3 (Finset.mem_filter.mp hj).2
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
  -- Bound for diagonals g = s(w0, w2) and g' = s(w1, w3): ≥ 4!
  have hS_diag : ∀ a b c1 c2 : Fin 4,
      (a.val + b.val) % 2 = 0 → a ≠ b →
      (a.val + c1.val) % 2 = 1 → (a.val + c2.val) % 2 = 1 → c1 ≠ c2 →
      zArr a ≠ zArr b → zArr c1 ≠ zArr c2 →
      4 ≤ (availAfter G U φ outs d s(wArr a, wArr b)).card := by
    intro a b c1 c2 hpar_ab hab hpar1 hpar2 hc12 hzab hzc12
    have hpar_b1 : (b.val + c1.val) % 2 = 1 := by omega
    have hpar_b2 : (b.val + c2.val) % 2 = 1 := by omega
    have hsee_le : ((deleteVerts G U).edgeFinset.filter (fun f => sees G s(wArr a, wArr b) f)).card ≤
        (deleteVerts G U).degree (zArr a) + (deleteVerts G U).degree (zArr b) := by
      have := card_seeing_le_sum G U (wArr a) (wArr b) {zArr a, zArr b} (fun y hyU hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hy with rfl | rfl | h | h
        · exact absurd (hw_memU a) hyU
        · exact absurd (hw_memU b) hyU
        · exact Or.inl (hw_out_eq a y hyU h)
        · exact Or.inr (hw_out_eq b y hyU h))
      rwa [Finset.sum_pair hzab] at this
    have hns_c : ∀ k : Fin 4, (a.val + k.val) % 2 = 1 → zArr k ≠ zArr a → zArr k ≠ zArr b →
        ¬ sees G s(wArr a, wArr b) (outs k) := by
      intro k hpk hka hkb; rw [houts_eq k]
      have hbk : (b.val + k.val) % 2 = 1 := by omega
      exact not_sees_mk
        ⟨fun h => by have := hw_inj h; omega, hw_nadj_opp a k hpk⟩
        ⟨fun h => hz_out k (h ▸ hw_memU a), fun h => hka (hw_out_eq a (zArr k) (hz_out k) h)⟩
        ⟨fun h => by have := hw_inj h; omega, hw_nadj_opp b k hbk⟩
        ⟨fun h => hz_out k (h ▸ hw_memU b), fun h => hkb (hw_out_eq b (zArr k) (hz_out k) h)⟩
    have hdeg_z : ∀ k : Fin 4, (deleteVerts G U).degree (zArr k) ≤ 2 := by intro k; fin_cases k <;> assumption
    have hdeg_eq : ∀ u v : Fin 4, u ≠ v → zArr u = zArr v → (deleteVerts G U).degree (zArr u) ≤ 1 := by
      intro u v huv heq
      have hu : G.Adj (zArr u) (wArr u) := by fin_cases u <;> first | exact hz0.symm | exact hz1.symm | exact hz2.symm | exact hz3.symm
      have hv : G.Adj (zArr v) (wArr v) := by fin_cases v <;> first | exact hz0.symm | exact hz1.symm | exact hz2.symm | exact hz3.symm
      exact deg_deleteVerts_le_of_two hG U (fun h => huv (hw_inj h)) (hw_memU u) (hw_memU v) hu (heq ▸ hv)
    let r1 : ℕ := if zArr c1 = zArr a ∨ zArr c1 = zArr b then 1 else 0
    let r2 : ℕ := if zArr c2 = zArr a ∨ zArr c2 = zArr b then 1 else 0
    have hdeg_sum : (deleteVerts G U).degree (zArr a) + (deleteVerts G U).degree (zArr b) ≤ 4 - (r1 + r2) := by
      have ha2 := hdeg_z a; have hb2 := hdeg_z b
      have hda : (deleteVerts G U).degree (zArr a) ≤ 2 - (if zArr a = zArr c1 ∨ zArr a = zArr c2 then 1 else 0) := by
        split_ifs with h
        · rcases h with h | h
          · exact hdeg_eq a c1 (by intro he; subst he; omega) h
          · exact hdeg_eq a c2 (by intro he; subst he; omega) h
        · exact ha2
      have hdb : (deleteVerts G U).degree (zArr b) ≤ 2 - (if zArr b = zArr c1 ∨ zArr b = zArr c2 then 1 else 0) := by
        split_ifs with h
        · rcases h with h | h
          · exact hdeg_eq b c1 (by intro he; subst he; omega) h
          · exact hdeg_eq b c2 (by intro he; subst he; omega) h
        · exact hb2
      dsimp only [r1, r2]
      by_cases h1a : zArr c1 = zArr a <;> by_cases h1b : zArr c1 = zArr b <;>
        by_cases h2a : zArr c2 = zArr a <;> by_cases h2b : zArr c2 = zArr b
      all_goals try exact absurd (h1a.symm.trans h1b) hzab
      all_goals try exact absurd (h2a.symm.trans h2b) hzab
      all_goals try exact absurd (h1a.trans h2a.symm) hzc12
      all_goals try exact absurd (h1b.trans h2b.symm) hzc12
      all_goals
        have h1a' : zArr a = zArr c1 ↔ zArr c1 = zArr a := eq_comm
        have h1b' : zArr b = zArr c1 ↔ zArr c1 = zArr b := eq_comm
        have h2a' : zArr a = zArr c2 ↔ zArr c2 = zArr a := eq_comm
        have h2b' : zArr b = zArr c2 ↔ zArr c2 = zArr b := eq_comm
        simp only [h1a', h1b', h2a', h2b', h1a, h1b, h2a, h2b, true_or, or_true, false_or, or_false, ↓reduceIte] at hda hdb ⊢
        omega
    have hflt : (Finset.univ.filter (fun j : Fin 4 => sees G s(wArr a, wArr b) (outs j))).card ≤ 2 + r1 + r2 := by
      have hall4 : ∀ j : Fin 4, j = a ∨ j = b ∨ j = c1 ∨ j = c2 :=
        fun j => hall4_fin4 a b c1 c2 j hpar_ab hab hpar1 hpar2 hc12
      let T : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => sees G s(wArr a, wArr b) (outs j))
      have hsub : T ⊆ ({a, b} : Finset (Fin 4)) ∪ (if zArr c1 = zArr a ∨ zArr c1 = zArr b then {c1} else ∅) ∪
          (if zArr c2 = zArr a ∨ zArr c2 = zArr b then {c2} else ∅) := by
        intro j hj
        have hseej := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases hall4 j with rfl | rfl | hj1 | hj2
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · rw [hj1] at hseej ⊢
          by_cases h : zArr c1 = zArr a ∨ zArr c1 = zArr b
          · exact Or.inl (Or.inr (by simp [h]))
          · push Not at h; exact absurd hseej (hns_c c1 hpar1 h.1 h.2)
        · rw [hj2] at hseej ⊢
          by_cases h : zArr c2 = zArr a ∨ zArr c2 = zArr b
          · exact Or.inr (by simp [h])
          · push Not at h; exact absurd hseej (hns_c c2 hpar2 h.1 h.2)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (({a, b} : Finset (Fin 4)) ∪ (if zArr c1 = zArr a ∨ zArr c1 = zArr b then {c1} else ∅))
        (if zArr c2 = zArr a ∨ zArr c2 = zArr b then {c2} else ∅)
      have h3 := Finset.card_union_le ({a, b} : Finset (Fin 4)) (if zArr c1 = zArr a ∨ zArr c1 = zArr b then {c1} else ∅)
      have h4 : ({a, b} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
      have h5 : (if zArr c1 = zArr a ∨ zArr c1 = zArr b then ({c1} : Finset (Fin 4)) else ∅).card = r1 := by
        dsimp only [r1]; split_ifs <;> simp
      have h6 : (if zArr c2 = zArr a ∨ zArr c2 = zArr b then ({c2} : Finset (Fin 4)) else ∅).card = r2 := by
        dsimp only [r2]; split_ifs <;> simp
      change T.card ≤ 2 + r1 + r2; omega
    have ha := card_avail_ge G U φ s(wArr a, wArr b) (4 - (r1 + r2)) (hsee_le.trans hdeg_sum)
    have hc := card_availAfter_ge G U φ outs d s(wArr a, wArr b)
    have hr_le : r1 + r2 ≤ 2 := by dsimp only [r1, r2]; split_ifs <;> omega
    omega
  let S : Fin 10 → Finset (Fin 10) := fun i => availAfter G U φ outs d (es i)
  have hSbd : ∀ i : Fin 10, (if i.val < 4 then 8 else if i.val < 8 then 6 else 4) ≤ (S i).card := by
    intro i; fin_cases i
    · exact hS_cyc 0
    · exact hS_cyc 1
    · exact hS_cyc 2
    · exact hS_cyc 3
    · exact hS_pend 0
    · exact hS_pend 1
    · exact hS_pend 2
    · exact hS_pend 3
    · exact hS_diag 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) hz02 hz13
    · exact hS_diag 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) hz13 hz02
  have hns_8_5 : ¬ sees G (es 8) (es 5) := not_sees_mk
    ⟨c.hw0_off.2.1, fun h => hv_nadj_w 1 0 (by decide) h.symm⟩ ⟨c.hw01, hn01⟩
    ⟨c.hw2_off.2.1, fun h => hv_nadj_w 1 2 (by decide) h.symm⟩ ⟨c.hw12.symm, hn21⟩
  have hns_9_4 : ¬ sees G (es 9) (es 4) := not_sees_mk
    ⟨c.hw1_off.1, fun h => hv_nadj_w 0 1 (by decide) h.symm⟩ ⟨c.hw01.symm, fun h => hn01 h.symm⟩
    ⟨c.hw3_off.1, fun h => hv_nadj_w 0 3 (by decide) h.symm⟩ ⟨c.hw30, fun h => hn03 h.symm⟩
  -- After coloring BOTH (8, 5) and (9, 4), the remaining 6 edges always satisfy Hall!
  have h6_ok : ∀ α1 α2 : Fin 10,
      ∃ f : {i : Fin 10 // i ≠ 8 ∧ i ≠ 5 ∧ i ≠ 9 ∧ i ≠ 4} → Fin 10,
        Function.Injective f ∧ ∀ x, f x ∈ ((S x.1).erase α1).erase α2 := by
    intro α1 α2
    rcases hall_subtype_or_bad (fun i : Fin 10 => i ≠ 8 ∧ i ≠ 5 ∧ i ≠ 9 ∧ i ≠ 4)
        (fun i => ((S i).erase α1).erase α2) with hok | ⟨K, hKbad⟩
    · exact hok
    · exfalso
      have her : ∀ i : Fin 10, (S i).card - 2 ≤ (((S i).erase α1).erase α2).card := fun i => by
        have h1 := card_erase_ge (S i) α1; have h2 := card_erase_ge ((S i).erase α1) α2; omega
      have h4 : 4 < K.card := hall_subtype_bad_not_le (fun i => ((S i).erase α1).erase α2) hKbad (T := ∅) (k := 4) (fun i hi _ => by
        have hSi := hSbd i; have := her i; fin_cases i <;> dsimp at * <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
      have h6 : 6 < K.card := hall_subtype_bad_not_le (fun i => ((S i).erase α1).erase α2) hKbad (T := {6, 7}) (k := 6) (fun i hi hT => by
        have hSi := hSbd i; have := her i; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
        (by have : ({6, 7} : Finset (Fin 10)).card = 2 := (by simp); omega)
      have hKle := card_subtype_le_compl K ({8, 5, 9, 4} : Finset (Fin 10)) (fun i hi => by simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2])
      have : ({8, 5, 9, 4} : Finset (Fin 10)).card = 4 := by simp
      omega
  rcases hall_or_bad S with ⟨a, hinj, hmem⟩ | ⟨I, hbad⟩
  · exact hG.no_col (extend_coloring_with_outer hφ es outs hcov d hdmem
      (fun j1 j2 hne _ hce => hne (congrArg outs (hdinj hce)))
      a hmem (fun i1 i2 hne _ hce => hne (congrArg es (hinj hce))))
  · have h4 : 4 < I.card := hall_bad_not_le hbad (T := ∅) (k := 4)
      (fun i _ => by have := hSbd i; split_ifs at this <;> omega) (by simp only [Finset.card_empty]; omega)
    have h6 : 6 < I.card := hall_bad_not_le hbad (T := {8, 9}) (k := 6)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> simp at hi <;> omega)
      (by have : ({8, 9} : Finset (Fin 10)).card = 2 := (by simp); omega)
    have h8 : 8 < I.card := hall_bad_not_le hbad (T := {4, 5, 6, 7, 8, 9}) (k := 8)
      (fun i hi => by have hSi := hSbd i; fin_cases i <;> dsimp at * <;> simp at hi <;> omega)
      (by have : ({4, 5, 6, 7, 8, 9} : Finset (Fin 10)).card = 6 := (by simp); omega)
    -- |I| ≥ 9 out of 10 ⇒ either {8, 5} ⊆ I or {9, 4} ⊆ I!
    have hor : ((8 : Fin 10) ∈ I ∧ (5 : Fin 10) ∈ I) ∨ ((9 : Fin 10) ∈ I ∧ (4 : Fin 10) ∈ I) := by
      by_contra hno; push Not at hno
      have hex1 : ∃ x ∈ ({8, 5} : Finset (Fin 10)), x ∉ I := by
        by_cases h8' : (8 : Fin 10) ∈ I; exact ⟨5, by simp, hno.1 h8'⟩; exact ⟨8, by simp, h8'⟩
      have hex2 : ∃ y ∈ ({9, 4} : Finset (Fin 10)), y ∉ I := by
        by_cases h9' : (9 : Fin 10) ∈ I; exact ⟨4, by simp, hno.2 h9'⟩; exact ⟨9, by simp, h9'⟩
      obtain ⟨x, hx, hxI⟩ := hex1; obtain ⟨y, hy, hyI⟩ := hex2
      have hxy : x ≠ y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      have hsub : I ⊆ Finset.univ \ {x, y} := fun z hz =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl; exact hxI hz; exact hyI hz⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hxy] at h1
      omega
    rcases hor with ⟨h8I, h5I⟩ | ⟨h9I, h4I⟩
    · have hS8 := hSbd 8; have hS5 := hSbd 5; dsimp at hS8 hS5
      have hIle : I.card ≤ 10 := by simpa using Finset.card_le_univ I
      obtain ⟨α1, hα1⟩ := hall_pair_inter S hbad h8I h5I (by omega)
      rw [Finset.mem_inter] at hα1
      rcases hall_subtype_or_bad (fun i : Fin 10 => i ≠ 8 ∧ i ≠ 5) (fun i => (S i).erase α1) with ⟨f, hfinj, hfmem⟩ | ⟨J, hJbad⟩
      · obtain ⟨a, haS, hap⟩ := color_with_one_pair hα1.1 hα1.2 f hfinj hfmem
        exact hG.no_col (extend_coloring_with_outer hφ es outs hcov d hdmem
          (fun j1 j2 hne _ hce => hne (congrArg outs (hdinj hce)))
          a haS fun i1 i2 hne hsee hce => by
            have hij : i1 ≠ i2 := fun h => hne (congrArg es h)
            rcases hap i1 i2 hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hns_8_5 hsee; exact hns_8_5 (sees_symm hsee))
      · have h3 : 3 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := ∅) (k := 3) (fun i hi _ => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
        have h5 : 5 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {9}) (k := 5) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega) (by simp only [Finset.card_singleton]; omega)
        have h7 : 7 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {4, 6, 7, 9}) (k := 7) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
          (by have : ({4, 6, 7, 9} : Finset (Fin 10)).card = 4 := (by simp); omega)
        have hJle := card_subtype_le_compl J ({8, 5} : Finset (Fin 10)) (fun i hi => by simp [hi.1, hi.2])
        have hE2 : ({8, 5} : Finset (Fin 10)).card = 2 := by simp
        have hJ8 : J.card = 10 - ({8, 5} : Finset (Fin 10)).card := by omega
        have h9J : (⟨9, by decide⟩ : {i : Fin 10 // i ≠ 8 ∧ i ≠ 5}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ8 _
        have h4J : (⟨4, by decide⟩ : {i : Fin 10 // i ≠ 8 ∧ i ≠ 5}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ8 _
        have hS9 := hSbd 9; have hS4 := hSbd 4; dsimp at hS9 hS4
        have he9 := card_erase_ge (S 9) α1; have he4 := card_erase_ge (S 4) α1
        obtain ⟨α2, hα2⟩ := hall_subtype_pair_inter (fun i => (S i).erase α1) hJbad h9J h4J (by dsimp only; omega)
        rw [Finset.mem_inter] at hα2
        obtain ⟨f, hfinj, hfmem⟩ := h6_ok α1 α2
        obtain ⟨a, haS, hap⟩ := color_with_two_pairs hα1.1 hα1.2 hα2.1 hα2.2 f hfinj hfmem
        exact hG.no_col (extend_coloring_with_outer hφ es outs hcov d hdmem
          (fun j1 j2 hne _ hce => hne (congrArg outs (hdinj hce)))
          a haS fun i1 i2 hne hsee hce => by
            have hij : i1 ≠ i2 := fun h => hne (congrArg es h)
            rcases hap i1 i2 hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hns_8_5 hsee
            · exact hns_8_5 (sees_symm hsee)
            · exact hns_9_4 hsee
            · exact hns_9_4 (sees_symm hsee))
    · have hS9 := hSbd 9; have hS4 := hSbd 4; dsimp at hS9 hS4
      have hIle : I.card ≤ 10 := by simpa using Finset.card_le_univ I
      obtain ⟨α1, hα1⟩ := hall_pair_inter S hbad h9I h4I (by omega)
      rw [Finset.mem_inter] at hα1
      rcases hall_subtype_or_bad (fun i : Fin 10 => i ≠ 9 ∧ i ≠ 4) (fun i => (S i).erase α1) with ⟨f, hfinj, hfmem⟩ | ⟨J, hJbad⟩
      · obtain ⟨a, haS, hap⟩ := color_with_one_pair hα1.1 hα1.2 f hfinj hfmem
        exact hG.no_col (extend_coloring_with_outer hφ es outs hcov d hdmem
          (fun j1 j2 hne _ hce => hne (congrArg outs (hdinj hce)))
          a haS fun i1 i2 hne hsee hce => by
            have hij : i1 ≠ i2 := fun h => hne (congrArg es h)
            rcases hap i1 i2 hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hns_9_4 hsee; exact hns_9_4 (sees_symm hsee))
      · have h3 : 3 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := ∅) (k := 3) (fun i hi _ => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi <;> omega) (by simp only [Finset.card_empty]; omega)
        have h5 : 5 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {8}) (k := 5) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega) (by simp only [Finset.card_singleton]; omega)
        have h7 : 7 < J.card := hall_subtype_bad_not_le (fun i => (S i).erase α1) hJbad (T := {5, 6, 7, 8}) (k := 7) (fun i hi hT => by
          have hSi := hSbd i; have := card_erase_ge (S i) α1; fin_cases i <;> dsimp at * <;> simp at hi hT <;> omega)
          (by have : ({5, 6, 7, 8} : Finset (Fin 10)).card = 4 := (by simp); omega)
        have hJle := card_subtype_le_compl J ({9, 4} : Finset (Fin 10)) (fun i hi => by simp [hi.1, hi.2])
        have hE2 : ({9, 4} : Finset (Fin 10)).card = 2 := by simp
        have hJ8 : J.card = 10 - ({9, 4} : Finset (Fin 10)).card := by omega
        have h8J : (⟨8, by decide⟩ : {i : Fin 10 // i ≠ 9 ∧ i ≠ 4}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ8 _
        have h5J : (⟨5, by decide⟩ : {i : Fin 10 // i ≠ 9 ∧ i ≠ 4}) ∈ J :=
          mem_subtype_of_card_eq (fun i hi => by simp [hi.1, hi.2]) hJ8 _
        have hS8 := hSbd 8; have hS5 := hSbd 5; dsimp at hS8 hS5
        have he8 := card_erase_ge (S 8) α1; have he5 := card_erase_ge (S 5) α1
        obtain ⟨α2, hα2⟩ := hall_subtype_pair_inter (fun i => (S i).erase α1) hJbad h8J h5J (by dsimp only; omega)
        rw [Finset.mem_inter] at hα2
        obtain ⟨f, hfinj, hfmem⟩ := h6_ok α1 α2
        let f' : {i : Fin 10 // i ≠ 9 ∧ i ≠ 4 ∧ i ≠ 8 ∧ i ≠ 5} → Fin 10 :=
          fun x => f ⟨x.1, x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1⟩
        have hf'inj : Function.Injective f' := fun x y h =>
          Subtype.ext (Subtype.mk.inj (hfinj h))
        obtain ⟨a, haS, hap⟩ := color_with_two_pairs hα1.1 hα1.2 hα2.1 hα2.2 f' hf'inj
          (fun x => hfmem ⟨x.1, x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1⟩)
        exact hG.no_col (extend_coloring_with_outer hφ es outs hcov d hdmem
          (fun j1 j2 hne _ hce => hne (congrArg outs (hdinj hce)))
          a haS fun i1 i2 hne hsee hce => by
            have hij : i1 ≠ i2 := fun h => hne (congrArg es h)
            rcases hap i1 i2 hij hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hns_9_4 hsee
            · exact hns_9_4 (sees_symm hsee)
            · exact hns_8_5 hsee
            · exact hns_8_5 (sees_symm hsee))

private lemma no_C4_F {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) (c : C4Data G)
    (hne02 : c.w0 ≠ c.w2) (hne13 : c.w1 ≠ c.w3)
    (hadj02 : G.Adj c.w0 c.w2) (hadj13 : G.Adj c.w1 c.w3) : False := by
  -- Degree 3 at each w_i forces cross-edges between {w0,w2} and {w1,w3} to be a matching!
  have hno_fork : ∀ (x a b y1 y2 : V), G.Adj x a → G.Adj x b → G.Adj x y1 → G.Adj x y2 →
      a ≠ b → y1 ≠ a → y1 ≠ b → y2 ≠ a → y2 ≠ b → y1 ≠ y2 → False := by
    intro x a b y1 y2 ha hb hy1 hy2 hab h1a h1b h2a h2b h12
    obtain ⟨z, _, _, _, hall⟩ := hG.exists_third_neighbor ha hb hab
    rcases hall y1 hy1 with h | h | h
    · exact h1a h
    · exact h1b h
    · rcases hall y2 hy2 with h' | h' | h'
      · exact h2a h'
      · exact h2b h'
      · exact h12 (h.trans h'.symm)
  have h01_03 : G.Adj c.w0 c.w1 → ¬ G.Adj c.w0 c.w3 := fun h1 h2 =>
    hno_fork c.w0 c.v0 c.w2 c.w1 c.w3 c.hw0.symm hadj02 h1 h2 c.hw2_off.1.symm
      c.hw1_off.1 c.hw12 c.hw3_off.1 c.hw23.symm hne13
  have h21_23 : G.Adj c.w2 c.w1 → ¬ G.Adj c.w2 c.w3 := fun h1 h2 =>
    hno_fork c.w2 c.v2 c.w0 c.w1 c.w3 c.hw2.symm hadj02.symm h1 h2 c.hw0_off.2.2.1.symm
      c.hw1_off.2.2.1 c.hw01.symm c.hw3_off.2.2.1 c.hw30 hne13
  have h01_21 : G.Adj c.w0 c.w1 → ¬ G.Adj c.w2 c.w1 := fun h1 h2 =>
    hno_fork c.w1 c.v1 c.w3 c.w0 c.w2 c.hw1.symm hadj13 h1.symm h2.symm c.hw3_off.2.1.symm
      c.hw0_off.2.1 c.hw30.symm c.hw2_off.2.1 c.hw23 hne02
  have h03_23 : G.Adj c.w0 c.w3 → ¬ G.Adj c.w2 c.w3 := fun h1 h2 =>
    hno_fork c.w3 c.v3 c.w1 c.w0 c.w2 c.hw3.symm hadj13.symm h1.symm h2.symm c.hw1_off.2.2.2.symm
      c.hw0_off.2.2.2 c.hw01 c.hw2_off.2.2.2 c.hw12.symm hne02
  by_cases h01 : G.Adj c.w0 c.w1
  · by_cases h23 : G.Adj c.w2 c.w3
    · exact no_C4_F2 hG c hne02 hne13 hadj02 hadj13 h01 h23
    · exact no_C4_F1 hG c hne02 hne13 hadj02 hadj13 h01 h23 (h01_03 h01) (h01_21 h01)
  · by_cases h23 : G.Adj c.w2 c.w3
    · exact no_C4_F1 hG c.rot1.rot1 hne02.symm hne13.symm hadj02.symm hadj13.symm h23 h01
        (fun h => h21_23 h h23) (fun h => h03_23 h h23)
    · by_cases h03 : G.Adj c.w0 c.w3
      · by_cases h21 : G.Adj c.w2 c.w1
        · exact no_C4_F2 hG c.refl13 hne02 hne13.symm hadj02 hadj13.symm h03 h21
        · exact no_C4_F1 hG c.refl13 hne02 hne13.symm hadj02 hadj13.symm h03 h21 h01 h23
      · by_cases h21 : G.Adj c.w2 c.w1
        · exact no_C4_F1 hG c.rot1.rot1.refl13 hne02.symm hne13 hadj02.symm hadj13 h21 h03 h23 h01
        · exact no_C4_F0 hG c hne02 hne13 hadj02 hadj13 h01 h03 h21 h23

/-! ### Part 3K: Complete `C_4` Elimination (`MinCounterex.no_C4`) -/

lemma MinCounterex.no_C4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : MinCounterex V G) {v : Fin 4 → V} (hcyc : IsCycle G v) : False := by
  obtain ⟨c⟩ := C4Data.ofCycle hG hcyc
  by_cases heq02 : c.w0 = c.w2
  · by_cases heq13 : c.w1 = c.w3
    · by_cases h01 : G.Adj c.w0 c.w1
      · exact no_C4_A1 hG c heq02 heq13 h01
      · exact no_C4_A2 hG c heq02 heq13
    · by_cases h13 : G.Adj c.w1 c.w3
      · by_cases h01 : G.Adj c.w0 c.w1
        · exact no_C4_C2 hG c heq02 heq13 h13 h01
        · by_cases h03 : G.Adj c.w0 c.w3
          · exact no_C4_C2 hG c.refl13 heq02 (Ne.symm heq13) h13.symm h03
          · exact no_C4_C1 hG c heq02 heq13 h13 h01 h03
      · exact no_C4_B hG c heq02 heq13 h13
  · by_cases heq13 : c.w1 = c.w3
    · by_cases h02 : G.Adj c.w0 c.w2
      · by_cases h12 : G.Adj c.w1 c.w2
        · exact no_C4_C2 hG c.rot1 heq13 (Ne.symm heq02) h02.symm h12
        · by_cases h10 : G.Adj c.w1 c.w0
          · exact no_C4_C2 hG c.rot1.refl13 heq13 heq02 h02 h10
          · exact no_C4_C1 hG c.rot1 heq13 (Ne.symm heq02) h02.symm h12 h10
      · exact no_C4_B hG c.rot1 heq13 (Ne.symm heq02) (fun h => h02 h.symm)
    · by_cases h02 : G.Adj c.w0 c.w2
      · by_cases h13 : G.Adj c.w1 c.w3
        · exact no_C4_F hG c heq02 heq13 h02 h13
        · exact no_C4_E hG c heq02 heq13 h02 h13
      · by_cases h13 : G.Adj c.w1 c.w3
        · exact no_C4_E hG c.rot1 heq13 (Ne.symm heq02) h13 (fun h => h02 h.symm)
        · exact no_C4_D hG c heq02 heq13 h02 h13

end Step3C4

section MainTheorem

open Classical

private lemma strong_ten_coloring_aux {V : Type*} [Fintype V] :
    ∀ k : ℕ, ∀ G : SimpleGraph V, G.edgeFinset.card = k → G.maxDegree ≤ 3 →
      ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G hcard hΔ
    by_contra hno
    have hG : MinCounterex V G := {
      maxDeg_le := hΔ
      no_col := hno
      ih := fun H hlt hHΔ => ih H.edgeFinset.card (hcard ▸ hlt) H rfl hHΔ
    }
    have hne := hG.edgeFinset_nonempty
    have hdeg2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v := fun v hv => by
      have := hG.degree_eq_three hv; omega
    obtain ⟨n, v, hcyc, hmin⟩ := exists_shortest_cycle G hne hdeg2
    have hn3 : 3 ≤ n := hcyc.1
    by_cases h3 : n = 3
    · subst h3
      exact hG.no_triangle (hcyc.2.2 0) (hcyc.2.2 1) (hcyc.2.2 2)
    · by_cases h4 : n = 4
      · subst h4
        exact hG.no_C4 hcyc
      · by_cases h5 : n = 5
        · subst h5
          exact hG.no_shortest_C5 hcyc hmin
        · by_cases h6 : n = 6
          · subst h6
            exact hG.no_shortest_C6 hcyc hmin
          · by_cases h7 : n = 7
            · subst h7
              exact hG.no_shortest_C7 hcyc hmin
            · exact hG.no_shortest_Cge8 (by omega) hcyc hmin

lemma strong_ten_coloring_of_maxDegree_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hΔ : G.maxDegree ≤ 3) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c :=
  strong_ten_coloring_aux G.edgeFinset.card G rfl hΔ

end MainTheorem

end StrongEdgeCol

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R1.H1 := by
  intro V _ G _ h2 h3
  by_cases hΔ2 : G.maxDegree = 2
  · obtain ⟨c, hc⟩ := StrongEdgeCol.strong_five_coloring_of_maxDegree_le_two G
      (by convert (show G.maxDegree ≤ 2 by omega))
    refine ⟨5, c, hc, fun _ => ?_, fun hodd => ?_⟩
    · rw [hΔ2]; norm_num
    · rw [hΔ2] at hodd; exact absurd hodd (by decide)
  · have hΔ3 : G.maxDegree = 3 := by omega
    obtain ⟨c, hc⟩ := StrongEdgeCol.strong_ten_coloring_of_maxDegree_le_three G
      (by convert (show G.maxDegree ≤ 3 by omega))
    refine ⟨10, c, hc, fun heven => ?_, fun _ => ?_⟩
    · rw [hΔ3] at heven; exact absurd heven (by decide)
    · rw [hΔ3]; norm_num
