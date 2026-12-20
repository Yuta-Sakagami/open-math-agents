import P31

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Obstruction

universe u
noncomputable section

open Schur Nilpotence SymmetricTest

variable {k : Type u} [Field k] {D : PretannakianCat k}

/-- A single epimorphism onto a simple object witnesses failure of MN. -/
def Witness (C : PretannakianCat k) : Prop :=
  ∃ (X S : C.carrier) (p : X ⟶ S), Shape p ∧
    ∀ (W : C.carrier) (i : W ⟶ X), Nil i → i = 0

theorem witness_iff : Witness D ↔ ¬ MN D := by
  constructor
  · rintro ⟨X,S,p,hp,hn⟩ h
    obtain ⟨W,i,hi,hh⟩ := single_iff.mp h X S p hp
    exact hi (hn W i hh)
  intro hn
  obtain ⟨X,h⟩ := minimal_exists hn
  obtain ⟨S,p,hp⟩ := h.shape
  exact ⟨X,S,p,hp,fun _ _ he => h.2.1.no_nil he⟩

/-- Only a moderate incompressible target needs inspection, unless D itself
has a simple object with independent permutation operators in every degree. -/
theorem alternative [IsAlgClosed k]
    (hf : ¬ (Subterminal D ∧ Bezrukavnikov D)) :
    (∃ Y : D.carrier, Simple Y ∧
      ∀ r : ℕ, LinearIndependent k (action D Y (n := r+1))) ∨
    (ModerateGrowth D ∧ Witness D) ∨
    (MN D ∧ ∃ (A B C : PretannakianCat k) (F : TensorFunctor A B),
      F.IsSurjective ∧ Nonempty (TensorFunctor A D) ∧ Nonempty (TensorFunctor B C) ∧
      Incompressible C ∧ ModerateGrowth C ∧ Witness C ∧ ¬ Nonempty (TensorFunctor C D)) := by
  by_cases hg : ModerateGrowth D
  · right
    by_cases hd : MN D
    · right
      have hb : ¬ Bezrukavnikov D := fun hb => hf ⟨MatrixTests.subterminal hd,hb⟩
      unfold Bezrukavnikov at hb
      simp only [not_forall] at hb
      obtain ⟨A,B,F,hs,G,hb⟩ := hb
      obtain ⟨C,hc,hm,⟨R⟩⟩ := Ascent.existence_moderate B (proof_H3 k D A B hg G F hs)
      refine ⟨hd,A,B,C,F,hs,⟨G⟩,⟨R⟩,hc,hm,witness_iff.mpr (fun hn => ?_),?_⟩
      · exact hb (Correspondence.extend hd F hs G ⟨C,hn,⟨R⟩⟩)
      rintro ⟨L⟩
      exact hb (ModeratePart.comp R L)
    exact Or.inl ⟨hg,witness_iff.mpr hd⟩
  exact Or.inl ((fails_iff_simple_full_actions D).mp hg)

/-- A target witnessing either obstruction cannot map to *any* MN category. -/
theorem isolated (hi : Incompressible D) : Witness D ↔ ¬ Correspondence.Admits D :=
  witness_iff.trans (not_congr (TopNorm.criterion hi))

/-- For the restricted conjecture the local test is needed only in moderate
incompressible categories. Neither growth of arbitrary incompressibles nor a
common universal recipient is assumed. -/
theorem moderate [IsAlgClosed k] (hi : Incompressible D) (hg : ModerateGrowth D)
    (h : ∀ C : PretannakianCat k, Incompressible C → ModerateGrowth C → SingleTest C) :
    Subterminal D ∧ Bezrukavnikov D := by
  have hd := single_iff.mpr (h D hi hg)
  refine ⟨MatrixTests.subterminal hd,?_⟩
  intro A B F hs G
  obtain ⟨C,hc,hm,hf⟩ := Ascent.existence_moderate B (proof_H3 k D A B hg G F hs)
  exact Correspondence.extend hd F hs G ⟨C,single_iff.mpr (h C hc hm),hf⟩

theorem local_iff :
    (∀ C : PretannakianCat k, Incompressible C → ModerateGrowth C → SingleTest C) ↔
    (∀ B : PretannakianCat k, ModerateGrowth B → Correspondence.Admits B) := by
  constructor
  · intro h B hb
    obtain ⟨C,hc,hm,hf⟩ := Ascent.existence_moderate B hb
    exact ⟨C,single_iff.mpr (h C hc hm),hf⟩
  exact fun h C hi hg => single_iff.mp ((TopNorm.criterion hi).mpr (h C hg))

end
end OMA.S_arxiv_2306_09745.Obstruction

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.PairTest

universe u
noncomputable section

variable {k : Type u} [Field k] {D : PretannakianCat k}

/-- Test only pairs of moderate incompressibles connected by a span
whose leg pointing to the second category is surjective. -/
def Pairs (D : PretannakianCat k) : Prop :=
  ∀ (A C : PretannakianCat k), Incompressible C → ModerateGrowth C →
    ∀ (P : TensorFunctor A C), P.IsSurjective → TensorFunctor A D →
    ∃ E : PretannakianCat k, Nonempty (TensorFunctor D E) ∧ Nonempty (TensorFunctor C E)

theorem of_bez (h : Bezrukavnikov D) : Pairs D := by
  intro A C _ _ P hs J
  exact ⟨D,⟨{ functor := 𝟭 _ }⟩,h A C P hs J⟩

/-- The common target for a pair can be arbitrary. No compatibility of
the composites, growth condition or uniqueness in that target is needed. -/
theorem bez (hi : Incompressible D) (hg : ModerateGrowth D)
    (s : ∀ T : PretannakianCat k, Incompressible T → ModerateGrowth T → Subterminal T)
    (h : Pairs D) : Bezrukavnikov D := by
  intro A B P hp F
  obtain ⟨C,hc,hm,Q,hq⟩ := Ascent.quotient B (proof_H3 k D A B hg F P hp)
  let R := Ascent.composite P Q
  have hr : R.IsSurjective := Ascent.surj_comp P Q hp hq
  obtain ⟨E,⟨U⟩,⟨V⟩⟩ := h A C hc hm R hr F
  obtain ⟨T,ht,htg,⟨L⟩⟩ := Ascent.existence_moderate (ModeratePart.inside E) (ModeratePart.growth E)
  let J := Ascent.composite (ModeratePart.factor U hg).some L
  let K := Ascent.composite (ModeratePart.factor V hm).some L
  obtain ⟨e,_⟩ := s T ht htg A (Ascent.composite R K) (Ascent.composite F J)
  obtain ⟨G⟩ := proof_H4 k A C D T J (hi T J) R hr F K (fun X => ⟨e.app X⟩)
  exact ⟨Ascent.composite Q G⟩

theorem moderate_iff :
    (∀ D : PretannakianCat k, Incompressible D → ModerateGrowth D →
      Subterminal D ∧ Bezrukavnikov D) ↔
    (∀ D : PretannakianCat k, Incompressible D → ModerateGrowth D →
      Subterminal D ∧ Pairs D) := by
  constructor
  · intro h D hi hg
    exact ⟨(h D hi hg).1,of_bez (h D hi hg).2⟩
  intro h D hi hg
  exact ⟨(h D hi hg).1,bez hi hg (fun T ht hm => (h T ht hm).1) (h D hi hg).2⟩

theorem of_growth (hg : H1.{u}) :
    Conjecture.{u} ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] (D : PretannakianCat K),
      Incompressible D → Subterminal D ∧ Pairs D := by
  constructor
  · intro h K _ _ D hi
    exact ⟨(h K D hi).1,of_bez (h K D hi).2⟩
  intro h K _ _ D hi
  exact moderate_iff.mpr (fun T ht _ => h K T ht) D hi (hg K D hi)

end
end OMA.S_arxiv_2306_09745.PairTest

open OMA.S_arxiv_2306_09745
namespace OMA.S_arxiv_2306_09745

universe u

/-- Exact catalogue type after the one open input. -/
theorem from_single_test
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (D : PretannakianCat K),
      Incompressible D → SymmetricTest.SingleTest D) :
    type_of% @OMA.S_arxiv_2306_09745.main.{u} :=
  SymmetricTest.conclusion h

end OMA.S_arxiv_2306_09745
#print axioms from_single_test

#print axioms SharedLevel.three_proved
#print axioms SharedLevel.of_H3
#print axioms Schur.moderate_iff_simple
#print axioms Schur.length_bound
#print axioms Binary.iso_iff_one_operation
#print axioms MatrixTests.subterminal
#print axioms TopNorm.incompressible
#print axioms TopNorm.criterion
#print axioms Correspondence.extend
#print axioms Towers.moderate_limit
#print axioms Ascent.quotient
#print axioms Ascent.from_MN
#print axioms SymmetricTest.single_iff
#print axioms SymmetricTest.conclusion
#print axioms ModeratePart.sharpen
#print axioms ModeratePart.common_iff
#print axioms Obstruction.alternative
#print axioms Obstruction.moderate
#print axioms PairTest.moderate_iff
#print axioms PairTest.of_growth
