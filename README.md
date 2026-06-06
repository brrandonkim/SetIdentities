# Formalizing Elementary Set Identities in Lean

My project formalizes elementary set identities in Lean using Mathlib.

## Project goal

The goal of this project is to display how normal set-theoretic arguments can also be Lean proofs that are verifiable. It also is to build a Lean formalization project that contains set equality, subset relations, and logical reasoning. I formalized a collection of basic set identities, like union, intersection, complement, set difference, and subset equivalences. Furthermore, the main method I used was set extensionality, and I expanded on proving two sets equal, introducing an arbitrary element and proving that membership in one set is equivalent to membership in the other.

## Implemented theorems

The main Lean file proves the following identities for arbitrary sets `A`, `B`, and `C` over an arbitrary type `α`:

- Commutativity of union: `A ∪ B = B ∪ A`
- Commutativity of intersection: `A ∩ B = B ∩ A`
- Associativity of union: `(A ∪ B) ∪ C = A ∪ (B ∪ C)`
- Associativity of intersection: `(A ∩ B) ∩ C = A ∩ (B ∩ C)`
- Set difference as intersection with complement: `A \ B = A ∩ Bᶜ`
- Distributivity of intersection over union: `A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)`
- Distributivity of union over intersection: `A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`
- De Morgan's law for union: `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ`

## Main file

The main code is located in:
SetIdentities/Basic.lean