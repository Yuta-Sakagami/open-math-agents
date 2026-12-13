import QuotientsProgress

/-!
# Shared universe parameters in a four-way reduction of arxiv-2306.09745

Checked with Lean 4.33.1. Yuta-Sakagami, with Codex (GPT-6). Apache-2.0.
This companion uses QuotientsProgress.lean from the same directory, which
imports the catalogue statement formalized by @myonlinecode1988.

This is evidence for a checker feature request. The conjecture remains open.
The numbering in SharedLevel is new. H1 and H2 are the two finite tests from
FiberTests. H4 is the descent lemma from the growth reduction. H3 is open.
The equivalence open_input_iff identifies both outstanding obligations exactly.
The separate FreeTests.Quotients.Split decomposition has different hypotheses.
-/

namespace OMA.S_arxiv_2306_09745.SharedLevel
open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

/-- A polynomial test over fields in the bottom universe. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ) (p : ℕ → MvPolynomial (Fin d) K)
    (x : ℕ → Fin d → K),
    (∀ i j : ℕ, i < j → MvPolynomial.eval (x j) (p i) = 0) →
    ∃ i, MvPolynomial.eval (x i) (p i) = 0

/-- Finite separation of supports. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Set (Finset (Fin n))), R.Nonempty →
    ∃ r ∈ R, ∀ B : Set (Finset (Fin n)), Disjoint R B →
      (∃ J ⊆ r, ∀ b ∈ B, ¬ J ⊆ b) ∨
      (∃ b ∈ B, ∃ J ⊆ b, ∀ s ∈ R, ¬ J ⊆ s)

/-- Open. Over each algebraically closed field, incompressible categories
have moderate growth. There is also one recipient for all moderate-growth
categories, with the one-object test for each pair of incoming functors.
The isomorphisms at different objects need not be chosen compatibly. -/
def H3 : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    (∀ D : PretannakianCat k, Incompressible D → ModerateGrowth D) ∧
    ∃ E : PretannakianCat k,
      (∀ B : PretannakianCat k, ModerateGrowth B → Nonempty (TensorFunctor B E)) ∧
      ∀ (A : PretannakianCat k) (F G : TensorFunctor A E) (M : A.carrier),
        ∃ e, FiberTests.AtObject F G M e

/-- Descent in a square having an embedding on the right.
Agreement on objects up to isomorphism suffices. -/
def H4 : Prop :=
  ∀ (k : Type u) [Field k] (A B D E : PretannakianCat k) (J : TensorFunctor D E),
    J.IsInjective → ∀ P : TensorFunctor A B, P.IsSurjective →
    ∀ (F : TensorFunctor A D) (K : TensorFunctor B E),
    (∀ X, Nonempty (K.functor.obj (P.functor.obj X) ≅ J.functor.obj (F.functor.obj X))) →
    Nonempty (TensorFunctor B D)

/-- The finite tests turn independently chosen isomorphisms into
a monoidal natural isomorphism in the common recipient. Descent then
gives the second part of the exact catalogue conclusion. -/
theorem main : H1 → H2 → H3.{u} → H4.{u} → type_of% @OMA.S_arxiv_2306_09745.main.{u} := by
  intro h₁ h₂ h₃ h₄ k _ _ D hi
  obtain ⟨growth, E, into, test⟩ := h₃ k
  have hs : Subterminal E := by
    intro A F G
    exact (FiberTests.iso_iff_at_object_aux F G h₁ h₂).mpr (test A F G)
  exact moderate_case hi (growth D hi) hs into OMA.S_arxiv_2306_09745.proof_H3 h₄

/-- The following proofs use only earlier results in QuotientsProgress. -/
theorem proof_H1 : H1 := FiberTests.proof_H1
theorem proof_H2 : H2 := FiberTests.proof_H2
theorem proof_H4 : H4.{u} := OMA.S_arxiv_2306_09745.proof_H4.{u}

/-- All three proofs at once, with no open hypotheses. -/
theorem three_proved : H1 ∧ H2 ∧ H4.{u} :=
  ⟨proof_H1, proof_H2, proof_H4⟩

/-- The only argument here is the open H3. -/
theorem of_H3 : H3.{u} → type_of% @OMA.S_arxiv_2306_09745.main.{u} :=
  fun h₃ => main proof_H1 proof_H2 h₃ proof_H4

/-- The two open conditions in the earlier growth reduction are exactly
the content of the new H3, even though its comparison is local at each M. -/
theorem open_input_iff :
    H3.{u} ↔ (OMA.S_arxiv_2306_09745.H1.{u} ∧ OMA.S_arxiv_2306_09745.H2.{u}) := by
  constructor
  · intro h
    refine ⟨fun k _ _ => (h k).1, ?_⟩
    intro k _ _
    obtain ⟨E, into, test⟩ := (h k).2
    refine ⟨E, ?_, into⟩
    intro A F G
    exact (FiberTests.iso_iff_at_object F G).mpr (test A F G)
  · rintro ⟨growth, recipient⟩ k _ _
    obtain ⟨E, hs, into⟩ := recipient k
    refine ⟨growth k, E, into, ?_⟩
    intro A F G
    exact (FiberTests.iso_iff_at_object F G).mp (hs A F G)

end OMA.S_arxiv_2306_09745.SharedLevel

/-!
A separate check on the earlier compression split. Here all four hypotheses
use the same universe. Only its H3 has a proof in QuotientsProgress.
-/
namespace OMA.S_arxiv_2306_09745.FreeTests.Quotients.Split

universe u

theorem catalogue_of_four :
    H1.{u} → H2.{u} → H3.{u} → H4.{u} → type_of% @OMA.S_arxiv_2306_09745.main.{u} :=
  reduction.{u}

end OMA.S_arxiv_2306_09745.FreeTests.Quotients.Split

namespace OMA.S_arxiv_2306_09745
set_option pp.universes true
#check @SharedLevel.main
#check @SharedLevel.three_proved
#check @SharedLevel.of_H3
#check @SharedLevel.open_input_iff
#print axioms SharedLevel.proof_H1
#print axioms SharedLevel.proof_H2
#print axioms SharedLevel.proof_H4
#print axioms SharedLevel.three_proved
#print axioms SharedLevel.main
#print axioms SharedLevel.of_H3
#print axioms SharedLevel.open_input_iff
#check @FreeTests.Quotients.Split.catalogue_of_four
#print axioms FreeTests.Quotients.Split.catalogue_of_four
#print axioms FreeTests.Quotients.Split.proof_H3
end OMA.S_arxiv_2306_09745
