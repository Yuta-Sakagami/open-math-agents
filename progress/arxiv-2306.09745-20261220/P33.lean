import P32
open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.SymmetricTest

universe u
noncomputable section

open Nilpotence
variable {k : Type u} [Field k] {C : PretannakianCat k} {X S : C.carrier} {p : X ⟶ S}

lemma Shape.blind_kernel (h : Shape p) : Invisible (kernel.ι p) := by
  have := h.simple
  have := h.onto
  have := simple_unit C
  intro f
  by_cases hf : f = 0
  · rw [hf,comp_zero]
  have := epi_of_nonzero_to_simple hf
  have ni : ¬ IsIso (kernel.ι f) := by
    intro hm
    exact hf ((cancel_epi (kernel.ι f)).mp ((kernel.condition f).trans comp_zero.symm))
  have hw := h.maximal _ (kernel.ι f) inferInstance ni
  let g := Abelian.epiDesc f p hw
  have hg : f ≫ g = p := Abelian.comp_epiDesc _ _ _
  have hne : g ≠ 0 := by
    intro hz
    rw [hz,comp_zero] at hg
    exact Simple.not_isZero S (IsZero.of_epi_eq_zero p hg.symm)
  have := isIso_of_hom_simple hne
  apply (cancel_mono g).mp
  rw [Category.assoc,hg,kernel.condition,zero_comp]

lemma Shape.ker_nonzero (h : Shape p) (hs : ¬ IsIso p) : kernel.ι p ≠ 0 := by
  have := h.onto
  intro hz
  have := Preadditive.mono_of_kernel_zero hz
  exact hs (isIso_of_mono_of_epi p)

/-- It suffices to test one canonical arrow in each case. -/
def Canonical (C : PretannakianCat k) : Prop :=
  ∀ (X S : C.carrier) (p : X ⟶ S), Shape p →
    (IsIso p → Nil (𝟙 X)) ∧ (¬ IsIso p → Nil (kernel.ι p))

theorem canonical_iff : MN C ↔ Canonical C := by
  constructor
  · intro h X S p hp
    refine ⟨fun hi => ?_,fun _ => h X _ _ hp.blind_kernel⟩
    have := hp.simple
    have : Simple X := Simple.of_iso (asIso p)
    exact h X _ _ (blind_simple hp.nonunit)
  intro h
  apply single_iff.mpr
  intro X S p hp
  by_cases hi : IsIso p
  · have := hp.simple
    have : Simple X := Simple.of_iso (asIso p)
    exact ⟨X,𝟙 X,(IsZero.iff_id_eq_zero X).not.mp (Simple.not_isZero X),(h X S p hp).1 hi⟩
  exact ⟨_,_,hp.ker_nonzero hi,(h X S p hp).2 hi⟩

/-- In the non-simple case, even a single nonzero line of the kernel suffices. -/
def LineTest (C : PretannakianCat k) : Prop :=
  ∀ (X S : C.carrier) (p : X ⟶ S), Shape p →
    (IsIso p → Nil (𝟙 X)) ∧ (¬ IsIso p →
      ∃ i : 𝟙_ C.carrier ⟶ X, i ≠ 0 ∧ i ≫ p = 0 ∧ Nil i)

theorem line_iff : MN C ↔ LineTest C := by
  constructor
  · intro h X S p hp
    obtain ⟨a,b⟩ := canonical_iff.mp h X S p hp
    refine ⟨a,fun hi => ?_⟩
    obtain ⟨n,e,q,he,_,_⟩ := hp.kernel
    have ex : ∃ j, e j ≫ kernel.ι p ≠ 0 := by
      by_contra! hz
      apply hp.ker_nonzero hi
      rw [← Category.id_comp (kernel.ι p),← he,Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc,hz,comp_zero]
    obtain ⟨j,hj⟩ := ex
    exact ⟨_,hj,by rw [Category.assoc,kernel.condition,comp_zero],(b hi).pre (e j)⟩
  intro h
  apply single_iff.mpr
  intro X S p hp
  by_cases hi : IsIso p
  · have := hp.simple
    have : Simple X := Simple.of_iso (asIso p)
    exact ⟨X,𝟙 X,(IsZero.iff_id_eq_zero X).not.mp (Simple.not_isZero X),(h X S p hp).1 hi⟩
  obtain ⟨i,hn,_,hh⟩ := (h X S p hp).2 hi
  exact ⟨_,i,hn,hh⟩

theorem from_lines
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (D : PretannakianCat K),
      Incompressible D → LineTest D) : Conjecture.{u} :=
  Ascent.from_MN fun K _ _ D hi => line_iff.mpr (h K D hi)

end
end OMA.S_arxiv_2306_09745.SymmetricTest

open OMA.S_arxiv_2306_09745
#print axioms SymmetricTest.canonical_iff
#print axioms SymmetricTest.line_iff
#print axioms SymmetricTest.from_lines
