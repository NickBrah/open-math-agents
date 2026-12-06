import OMAReductions.R_mo_376613_R1

/-!
Restrict a colouring polynomial to any embedded palette by setting every other
variable to zero. To compare an individual monomial, it suffices to keep the
colours appearing in it. A nonzero monomial uses at most one colour per vertex.
-/

namespace OMA.TreePalette

open OMA.S_mo_376613 MvPolynomial
open scoped BigOperators

lemma restrict_colours (T : FiniteTree) {s k : ℕ} {f : Fin s → Fin k}
    (hf : Function.Injective f) :
    killCompl hf (chromaticIn T k) = chromaticIn T s := by
  classical
  let good (r : ℕ) := (Finset.univ : Finset (Fin T.n → Fin r)).filter
    (fun c => ∀ u v, T.graph.Adj u v → c u ≠ c v)
  let lift (c : Fin T.n → Fin s) : Fin T.n → Fin k := fun v => f (c v)
  have lift_inj : Function.Injective lift := fun _ _ h =>
    funext fun v => hf (congrFun h v)
  have good_lift (c : Fin T.n → Fin s) : lift c ∈ good k ↔ c ∈ good s := by
    simp [good, lift, hf.eq_iff]
  have subset : (good s).image lift ⊆ good k := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact (good_lift d).mpr hd
  have keep (i : Fin s) : killCompl hf (X (f i) : MvPolynomial (Fin k) ℕ) = X i := by
    simpa only [rename_X] using killCompl_rename_app hf (X i : MvPolynomial (Fin s) ℕ)
  change killCompl hf (∑ c ∈ good k, ∏ v, X (c v)) = ∑ c ∈ good s, ∏ v, X (c v)
  rw [map_sum]
  calc
    _ = ∑ c ∈ (good s).image lift, killCompl hf (∏ v, X (c v)) := by
      symm
      apply Finset.sum_subset subset
      intro c hc hnot
      have hex : ∃ v, c v ∉ Set.range f := by
        by_contra! hall
        choose d hd using hall
        have heq : lift d = c := funext hd
        have hdgood : lift d ∈ good k := heq.symm ▸ hc
        exact hnot (Finset.mem_image.mpr ⟨d, (good_lift d).mp hdgood, heq⟩)
      obtain ⟨v, hv⟩ := hex
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      simp [killCompl]
      exact fun i hi => hv ⟨i, hi⟩
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ eq => lift_inj eq)]
      apply Finset.sum_congr rfl
      intro c _
      rw [map_prod]
      exact Finset.prod_congr rfl (fun v _ => keep (c v))

lemma large_support_zero (T : FiniteTree) {k : ℕ} (d : Fin k →₀ ℕ)
    (h : T.n < d.support.card) : (chromaticIn T k).coeff d = 0 := by
  classical
  apply coeff_eq_zero_of_totalDegree_lt
  apply lt_of_le_of_lt (OMA.R_mo_376613_R1.degree_bound T k)
  apply lt_of_lt_of_le h
  calc
    d.support.card = ∑ _i ∈ d.support, 1 := by simp
    _ ≤ ∑ i ∈ d.support, d i := Finset.sum_le_sum fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

/-- Equality at any palette size that covers both vertex sets implies equality
on every finite palette. -/
lemma equal_on_larger_palette (A B : FiniteTree) {n : ℕ} (hA : A.n ≤ n)
    (hB : B.n ≤ n) (h : chromaticIn A n = chromaticIn B n) (k : ℕ) :
    chromaticIn A k = chromaticIn B k := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases hsize : d.support.card ≤ n
  · let f : Fin d.support.card → Fin k := fun i => (d.support.equivFin.symm i).val
    have hf : Function.Injective f := Subtype.val_injective.comp d.support.equivFin.symm.injective
    have hs : (↑d.support : Set (Fin k)) ⊆ Set.range f := by
      intro i hi
      refine ⟨d.support.equivFin ⟨i, hi⟩, ?_⟩
      simp [f]
    have hsmall := congrArg (killCompl (R := ℕ) (Fin.castLE_injective hsize)) h
    rw [restrict_colours A, restrict_colours B] at hsmall
    have hc := congrArg (MvPolynomial.coeff (d.comapDomain f hf.injOn)) hsmall
    rw [← restrict_colours A hf, ← restrict_colours B hf,
      coeff_killCompl, coeff_killCompl, d.mapDomain_comapDomain f hf hs] at hc
    exact hc
  · have hbig := Nat.lt_of_not_ge hsize
    rw [large_support_zero A d (lt_of_le_of_lt hA hbig),
      large_support_zero B d (lt_of_le_of_lt hB hbig)]

/-- For each size bound, one bounded vector compares the full chromatic
symmetric functions of every pair of trees within that bound. -/
lemma bounded_test_all_palettes (n : ℕ) :
    ∃ z : Fin n → ℕ, (∀ i, z i ≤ ((n + 1) * 2 ^ (n * n)) ^ 2 * n) ∧
      ∀ A B : FiniteTree, A.n ≤ n → B.n ≤ n →
        (eval z (chromaticIn A n) = eval z (chromaticIn B n) ↔
          ∀ k, chromaticIn A k = chromaticIn B k) := by
  obtain ⟨z, hz, hsep⟩ := OMA.R_mo_376613_R1.bounded_tree_point n
  refine ⟨z, hz, ?_⟩
  intro A B hA hB
  exact ⟨fun h => equal_on_larger_palette A B hA hB (hsep A B hA hB h),
    fun h => congrArg (eval z) (h n)⟩

end OMA.TreePalette

theorem OMA.solution : OMA.R_mo_376613_R1.H3 := by
  intro A B h
  exact OMA.TreePalette.equal_on_larger_palette A B (le_max_left _ _) (le_max_right _ _) h
