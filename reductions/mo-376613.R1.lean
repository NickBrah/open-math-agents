import OMAStatements.S_mo_376613

/-!
# Testing tree chromatic symmetric functions by integer evaluations

Source: https://mathoverflow.net/questions/376613
Credit: @NickBrah

The generator sees only the number of colours, given in unary. It outputs a list
of binary integers with a separator after every entry. Missing weights are zero.
H1 asks for a uniform choice of one evaluation point for the whole family at
that size. H2 concerns evaluation of a supplied point. On a tree, a suitable
algorithm stores, at each vertex, the sum of weights of colourings of its
subtree for each fixed colour of that vertex. H3 concerns the number of colours
needed to witness a difference.
-/

namespace OMA.R_mo_376613_R1

open OMA.S_mo_376613

/-- Construct in polynomial time a point separating the finite polynomials. -/
def H1 : Prop :=
  let encodeWeights := fun xs : List ℕ => xs.flatMap fun x =>
    (Computability.encodeNat x).map some ++ [none]
  ∃ w : ℕ → List ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime Computability.unaryEncodeNat encodeWeights w) ∧
    ∀ A B : FiniteTree,
      let n := max A.n B.n
      let z : Fin n → ℕ := fun i => (w n).getD i.val 0
      MvPolynomial.eval z (chromaticIn A n) = MvPolynomial.eval z (chromaticIn B n) →
        chromaticIn A n = chromaticIn B n

/-- Turn a polynomial-time weight generator into a polynomial-time comparison
of the two weighted proper-colouring counts. -/
def H2 : Prop :=
  let encodeWeights := fun xs : List ℕ => xs.flatMap fun x =>
    (Computability.encodeNat x).map some ++ [none]
  ∀ w : ℕ → List ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime Computability.unaryEncodeNat encodeWeights w) →
    Nonempty (Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool
      (fun pair =>
        let n := max pair.1.n pair.2.n
        let z : Fin n → ℕ := fun i => (w n).getD i.val 0
        decide (MvPolynomial.eval z (chromaticIn pair.1 n) =
          MvPolynomial.eval z (chromaticIn pair.2 n))))

/-- No monomial of a tree colouring uses more colours than there are vertices. -/
def H3 : Prop :=
  ∀ A B : FiniteTree, chromaticIn A (max A.n B.n) = chromaticIn B (max A.n B.n) →
    ∀ k, chromaticIn A k = chromaticIn B k

/-- One integer evaluation separates every pair in a finite family. The grid
size depends only on the family size and the degree bound. This gives existence;
H1 also requires a uniform polynomial-time construction. -/
lemma finite_family_separator {ι : Type*} [Fintype ι] {k D : ℕ}
    (P : ι → MvPolynomial (Fin k) ℤ) (hd : ∀ i, (P i).totalDegree ≤ D)
    (S : Finset ℤ) (hS : Fintype.card ι ^ 2 * D < S.card) :
    ∃ x : Fin k → ℤ, (∀ i, x i ∈ S) ∧
      ∀ i j, MvPolynomial.eval x (P i) = MvPolynomial.eval x (P j) → P i = P j := by
  classical
  let pairs := (Finset.univ : Finset (ι × ι)).filter fun ij => P ij.1 ≠ P ij.2
  let delta := fun ij : ι × ι => P ij.1 - P ij.2
  let F := ∏ ij ∈ pairs, delta ij
  have hF : F ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ij hij
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hij).2
  have hcount : pairs.card ≤ Fintype.card ι ^ 2 := by
    simpa only [Fintype.card_prod, pow_two] using Finset.card_le_univ pairs
  have hdeg : F.totalDegree ≤ Fintype.card ι ^ 2 * D := calc
    F.totalDegree ≤ ∑ ij ∈ pairs, (delta ij).totalDegree :=
      MvPolynomial.totalDegree_finsetProd pairs delta
    _ ≤ ∑ _ij ∈ pairs, D := Finset.sum_le_sum fun ij _ =>
      (MvPolynomial.totalDegree_sub (P ij.1) (P ij.2)).trans (max_le (hd ij.1) (hd ij.2))
    _ = pairs.card * D := by simp
    _ ≤ Fintype.card ι ^ 2 * D := Nat.mul_le_mul_right D hcount
  have hex : ∃ x : Fin k → ℤ, (∀ i, x i ∈ S) ∧ MvPolynomial.eval x F ≠ 0 := by
    by_contra! hall
    apply hF
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset F (fun _ => S)
    · intro i
      exact ((MvPolynomial.degreeOf_le_totalDegree F i).trans hdeg).trans_lt hS
    · exact hall
  obtain ⟨x, hx, hFx⟩ := hex
  refine ⟨x, hx, ?_⟩
  intro i j heq
  by_contra hne
  apply hFx
  change MvPolynomial.eval x (∏ ij ∈ pairs, delta ij) = 0
  rw [map_prod]
  have hpair : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  apply Finset.prod_eq_zero hpair
  simp [delta, heq]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_376613.main := by
  classical
  rintro ⟨w, hgen, hsep⟩ heval hcolours
  let test : FiniteTree × FiniteTree → Bool := fun pair =>
    let n := max pair.1.n pair.2.n
    let z : Fin n → ℕ := fun i => (w n).getD i.val 0
    decide (MvPolynomial.eval z (chromaticIn pair.1 n) =
      MvPolynomial.eval z (chromaticIn pair.2 n))
  have htest : test = sameChromaticFunction := by
    funext ⟨A, B⟩
    unfold test sameChromaticFunction
    apply decide_eq_decide.mpr
    constructor
    · intro h
      exact hcolours A B (hsep A B h)
    · intro h
      exact congrArg _ (h (max A.n B.n))
  rw [← htest]
  exact heval w hgen

end OMA.R_mo_376613_R1
