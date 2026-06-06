import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Formalizing Elementary Set Identities in Lean

This file contains the main Lean code for my final project on formalizing
elementary set identities in Lean. The project shows how familiar set
identities can be translated into machine-checkable proofs using set
extensionality.

The main method is to prove equality of sets by introducing an arbitrary element
`x` and proving that `x` belongs to the left-hand set if and only if it belongs
to the right-hand set. After applying extensionality, the proofs become ordinary
logical arguments: union corresponds to disjunction, intersection corresponds to
conjunction, complement corresponds to negation, and set difference corresponds
to membership in the first set together with non-membership in the second.
-/

open Set

variable {α : Type*}
variable (A B C : Set α)

/--
The first completed theorem proves commutativity of union. This states that 
an element of `A ∪ B` is either in `A` or in `B`, and therefore it is
also an element of `B ∪ A` when switching the two cases. Also, the reverse direction
is identical with the roles of `A` and `B` exchanged.
-/
theorem union_comm_ext : A ∪ B = B ∪ A := by
  ext x
  constructor
  · intro hx
    cases hx with
    | inl hA =>
        right
        exact hA
    | inr hB =>
        left
        exact hB
  · intro hx
    cases hx with
    | inl hB =>
        right
        exact hB
    | inr hA =>
        left
        exact hA

/--
The second completed theorem proves commutativity of intersection. This proves that membership 
in `A ∩ B` gives two pieces of information: membership in `A` and membership in
`B`. In order to prove membership in `B ∩ A`, the proof reverses the order of
these two pieces of information.
-/
theorem inter_comm_ext : A ∩ B = B ∩ A := by
  ext x
  constructor
  · intro hx
    constructor
    · exact hx.2
    · exact hx.1
  · intro hx
    constructor
    · exact hx.2
    · exact hx.1

/--
This theorem proves associativity of union. Membership in `(A ∪ B) ∪ C`
is essentially the idea that an element is either in `A ∪ B` or in `C`. If it is in `A ∪ B`,
there is a second case split which shows that it's either in `A` or in `B`.
Moreover, the proof repackages the cases to prove membership in `A ∪ (B ∪ C)`,
and then proves the reverse direction in a similar way.
-/
theorem union_assoc_ext : (A ∪ B) ∪ C = A ∪ (B ∪ C) := by
  ext x
  constructor
  · intro hx
    cases hx with
    | inl hAB =>
        cases hAB with
        | inl hA =>
            left
            exact hA
        | inr hB =>
            right
            left
            exact hB
    | inr hC =>
        right
        right
        exact hC
  · intro hx
    cases hx with
    | inl hA =>
        left
        left
        exact hA
    | inr hBC =>
        cases hBC with
        | inl hB =>
            left
            right
            exact hB
        | inr hC =>
            right
            exact hC

/--
This theorem proves associativity of intersection. This shows the same extensionality 
method as before but on a slightly more nested identity. The proof here separates the nested 
conjunctions and then repackages the same information just with different parentheses.
-/
theorem inter_assoc_ext : (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  ext x
  constructor
  · intro hx
    constructor
    · exact hx.1.1
    · constructor
      · exact hx.1.2
      · exact hx.2
  · intro hx
    constructor
    · constructor
      · exact hx.1
      · exact hx.2.1
    · exact hx.2.2

/--
This theorem connects set difference with complement. The statement
`A \ B = A ∩ Bᶜ` states that the elements of `A` (excluding the elements of `B`)
are exactly the elements that are in `A` and also in the complement of `B`.
Lean can simplify this proof because the membership in `A \ B` and the membership in
`A ∩ Bᶜ` reduces to the same logical condition.
-/
theorem diff_eq_inter_compl_ext : A \ B = A ∩ Bᶜ := by
  ext x
  constructor
  · intro hx
    exact hx
  · intro hx
    exact hx

/--
This theorem proves one distributive law for sets. This combines both kinds of logical
structure touched on before. The intersection gives conjunctions, while union gives cases. 
Lean reveals the hidden structure of the informal Venn diagram argument and makes it more explicit.
-/
theorem inter_union_distrib_ext :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  constructor
  · intro hx
    have hA : x ∈ A := hx.1
    have hBC : x ∈ B ∪ C := hx.2
    cases hBC with
    | inl hB =>
        left
        constructor
        · exact hA
        · exact hB
    | inr hC =>
        right
        constructor
        · exact hA
        · exact hC
  · intro hx
    cases hx with
    | inl hAB =>
        constructor
        · exact hAB.1
        · left
          exact hAB.2
    | inr hAC =>
        constructor
        · exact hAC.1
        · right
          exact hAC.2

/--
This next theorem proves the second distributive law for sets. It states that the union 
distributes over intersection, which is an element is in `A ∪ (B ∩ C)` exactly when it 
is both in `A ∪ B` and in `A ∪ C`. Then the forward direction splits into two cases 
which depends on whether the element is in `A` or in `B ∩ C`. And the reverse direction uses 
the two union hypotheses to recover either membership in `A` or membership in both `B` and `C`.
-/
theorem union_inter_distrib_ext :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  constructor
  · intro hx
    cases hx with
    | inl hA =>
      constructor
      · left
        exact hA
      · left
        exact hA
    | inr hBC =>
      constructor
      · right
        exact hBC.1
      · right
        exact hBC.2
  · intro hx
    cases hx.1 with
    | inl hA =>
      left
      exact hA
    | inr hB =>
      cases hx.2 with
      | inl hA =>
        left
        exact hA
      | inr hC =>
        right
        constructor
        · exact hB
        · exact hC

/--
Now this last theorem proves one of De Morgan's laws for sets. The complement of
`A ∪ B` is the set of elements that are not in `A` and not in `B`. And so the proof
uses extensionality to reduce set equality to membership logic, then uses negation 
to rule out each side of the union.
-/
theorem compl_union_ext : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  ext x
  constructor
  · intro hx
    constructor
    · intro hA
      apply hx
      left
      exact hA
    · intro hB
      apply hx
      right
      exact hB
  · intro hx hAB
    cases hAB with
    | inl hA =>
      exact hx.1 hA
    | inr hB =>
      exact hx.2 hB
