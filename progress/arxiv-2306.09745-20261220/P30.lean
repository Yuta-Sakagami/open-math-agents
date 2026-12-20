import P29

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.SymmetricTest

universe u

noncomputable section

open Schur Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {X Y Z V W T U : C.carrier} {n m r : ℕ}

def Bad (X : C.carrier) : Prop :=
  ∃ (W : C.carrier) (i : W ⟶ X), Invisible i ∧ ¬ Nil i

def Reduced (X : C.carrier) : Prop := ∀ (Y : C.carrier) (p : Y ⟶ X), Mono p → Nil p → p = 0

lemma Reduced.sub {i : W ⟶ X} (h : Reduced X) (hi : Mono i) : Reduced W := by
  intro V p hp hv
  exact (cancel_mono i).mp ((h V (p ≫ i) inferInstance (hv.post i)).trans zero_comp.symm)

lemma Reduced.no_nil (h : Reduced X) {i : W ⟶ X} (hi : Nil i) : i = 0 := by
  have hv : Nil (image.ι i) := by
    obtain ⟨r,hr⟩ := hi
    refine ⟨r,fun T t ht => ?_⟩
    have := onto (factorThruImage i) (r+1)
    apply (cancel_epi (powerMap (factorThruImage i) (r+1))).mp
    rw [← Category.assoc,← power_comp,image.fac,hr _ _ ht,comp_zero]
  rw [← image.fac i,h _ _ inferInstance hv,comp_zero]

lemma reduced_quotient (h : Bad X) : ∃ Y : C.carrier, Bad Y ∧ Reduced Y := by
  have := (C.isPretannakian.finiteLength X).2
  suffices aux : ∀ M : Subobject X, ∀ (Y : C.carrier) (p : X ⟶ Y), Epi p →
      kernelSubobject p = M → Bad Y → ∃ Z : C.carrier, Bad Z ∧ Reduced Z by
    exact aux _ X (𝟙 X) inferInstance rfl h
  intro M
  induction M using (wellFounded_gt (α := Subobject X)).induction with
  | h M ih =>
    intro Y p hp hM hb
    by_cases r : Reduced Y
    · exact ⟨Y,hb,r⟩
    unfold Reduced at r
    push Not at r
    obtain ⟨V,m,hm,hv,hn⟩ := r
    have hs : ¬ IsIso (cokernel.π m) := by
      intro hi
      exact hn ((cancel_mono (cokernel.π m)).mp ((cokernel.condition m).trans zero_comp.symm))
    have lt := kernel_lt_of_epi p _ hs
    rw [hM] at lt
    refine ih _ lt _ (p ≫ cokernel.π m) inferInstance rfl ?_
    obtain ⟨W,i,hi,hn⟩ := hb
    exact ⟨W,i ≫ cokernel.π m,hi.post _,fun hz => hn (Nil.merge i m hv hz)⟩

def Minimal (X : C.carrier) : Prop :=
  Bad X ∧ Reduced X ∧ ∀ (Y : C.carrier) (i : Y ⟶ X), Mono i → ¬ IsIso i → ¬ Bad Y

theorem minimal_exists (h : ¬ MN C) : ∃ X : C.carrier, Minimal X := by
  have hb : ∃ X : C.carrier, Bad X := by
    by_contra hn
    apply h
    intro X W i hi
    by_contra he
    exact hn ⟨X,W,i,hi,he⟩
  obtain ⟨X,hX⟩ := hb
  obtain ⟨Y,hy,r⟩ := reduced_quotient hX
  have := (C.isPretannakian.finiteLength Y).1
  suffices aux : ∀ M : Subobject Y, ∀ (Z : C.carrier) (i : Z ⟶ Y) [Mono i],
      Subobject.mk i = M → Bad Z → ∃ T : C.carrier, Minimal T by
    exact aux _ Y (𝟙 Y) rfl hy
  intro M
  induction M using (wellFounded_lt (α := Subobject Y)).induction with
  | h M ih =>
    intro Z i hi he hz
    by_cases hm : Minimal Z
    · exact ⟨Z,hm⟩
    have hs : ¬ (∀ (U : C.carrier) (j : U ⟶ Z), Mono j → ¬ IsIso j → ¬ Bad U) :=
      fun q => hm ⟨hz,r.sub hi,q⟩
    push Not at hs
    obtain ⟨U,j,hj,ne,hb⟩ := hs
    subst M
    exact ih _ (Subobject.mk_lt_mk_of_comm (i₁ := j ≫ i) (i₂ := i) j rfl ne)
      U (j ≫ i) rfl hb

def UnitSum (Y : C.carrier) : Prop :=
  ∃ (n : ℕ) (e : Fin n → (𝟙_ C.carrier ⟶ Y)) (q : Fin n → (Y ⟶ 𝟙_ C.carrier)),
    (∑ i, q i ≫ e i) = 𝟙 Y ∧ (∀ i, e i ≫ q i = 𝟙 _) ∧ (∀ i j, i ≠ j → e i ≫ q j = 0)

lemma Minimal.below (h : Minimal X) (i : Y ⟶ X) [Mono i] (hn : ¬ IsIso i) : UnitSum Y := by
  have := FiberTests.finite_to_unit C Y
  let b := Module.finBasis k (Y ⟶ 𝟙_ C.carrier)
  obtain ⟨U,p,e,q,ep,hp,hq,he,hneq⟩ := coordinates C b
  have hv : Invisible (kernel.ι p) := by
    intro v
    rw [← b.sum_repr v,Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [Linear.comp_smul,← hp j,kernel.condition_assoc,zero_comp,smul_zero]
  have hz : Nil (kernel.ι p) := by
    by_contra nh
    exact h.2.2 _ i inferInstance hn ⟨_,_,hv,nh⟩
  have := Preadditive.mono_of_kernel_zero ((h.2.1.sub (i := i) inferInstance).no_nil hz)
  have := isIso_of_mono_of_epi p
  refine ⟨_,fun j => e j ≫ inv p,fun j => p ≫ q j,?_,?_,?_⟩
  · simp only [Category.assoc p,← Category.assoc (q _),← Preadditive.sum_comp,
      ← Preadditive.comp_sum,hq,Category.id_comp,IsIso.hom_inv_id]
  · intro j
    simp [he]
  intro j l hj
  simp [hneq j l hj]

lemma UnitSum.kill (h : UnitSum Y) {f : W ⟶ X} (hf : Invisible f) (p : X ⟶ Y) : f ≫ p = 0 := by
  obtain ⟨n,e,q,hq,_⟩ := h
  rw [← Category.comp_id (f ≫ p),← hq,Preadditive.comp_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Category.assoc,Category.assoc f p (q j),hf,zero_comp]

lemma Minimal.blind (h : Minimal X) (m : 𝟙_ C.carrier ⟶ X) : Invisible m := by
  have := simple_unit C
  intro v
  by_contra hv
  have := isIso_of_hom_simple hv
  have hn : ¬ IsIso (kernel.ι v) := by
    intro hi
    have he : v = 0 := (cancel_epi (kernel.ι v)).mp ((kernel.condition v).trans comp_zero.symm)
    exact hv (by rw [he,comp_zero])
  let r := inv (m ≫ v) ≫ m
  have hr : r ≫ v = 𝟙 _ := by simp [r]
  let p := kernel.lift v (𝟙 X - v ≫ r) (by simp [Category.assoc,hr])
  obtain ⟨W,i,hi,hh⟩ := h.1
  have he := (h.below (kernel.ι v) hn).kill hi p
  have h₁ := congrArg (· ≫ kernel.ι v) he
  rw [Category.assoc,show p ≫ kernel.ι v = _ from kernel.lift_ι _ _ _,
    Preadditive.comp_sub,Category.comp_id,← Category.assoc,hi,zero_comp,sub_zero,zero_comp] at h₁
  exact hh (by rw [h₁]; exact nil_zero _ _)

lemma Minimal.maximal (h : Minimal X) {S : C.carrier} [Simple S] (p : X ⟶ S)
    (i : Y ⟶ X) [Mono i] (hn : ¬ IsIso i) : i ≫ p = 0 := by
  have := simple_unit C
  obtain ⟨n,e,q,hq,_⟩ := h.below i hn
  rw [← Category.id_comp i,← hq,Preadditive.sum_comp,Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro j _
  have hz : (e j ≫ i) ≫ p = 0 := by
    by_contra hv
    have := isIso_of_hom_simple hv
    have he := h.blind (e j ≫ i) (p ≫ inv ((e j ≫ i) ≫ p))
    rw [← Category.assoc,IsIso.hom_inv_id] at he
    exact nonzero_unit C ((IsZero.iff_id_eq_zero _).mpr he)
  rw [Category.assoc,Category.assoc,← Category.assoc (e j),hz,comp_zero]

end
end OMA.S_arxiv_2306_09745.SymmetricTest

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.SymmetricTest

universe u

noncomputable section

open Schur Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {X Y Z V W T U : C.carrier} {n m r : ℕ}

/-- An epimorphism onto a simple object that kills every proper subobject.
The kernel is a finite sum of tensor units, possibly zero. -/
structure Shape {S : C.carrier} (p : X ⟶ S) : Prop where
  nonunit : ¬ Nonempty (X ≅ 𝟙_ C.carrier)
  simple : Simple S
  onto : Epi p
  kernel : UnitSum (Limits.kernel p)
  maximal : ∀ (Y : C.carrier) (i : Y ⟶ X), Mono i → ¬ IsIso i → i ≫ p = 0

lemma Minimal.shape (h : Minimal X) : ∃ (S : C.carrier) (p : X ⟶ S), Shape p := by
  have hn : ¬ IsZero X := by
    intro hz
    obtain ⟨W,i,hi,he⟩ := h.1
    exact he (by rw [hz.eq_of_tgt i 0]; exact nil_zero W X)
  have := (C.isPretannakian.finiteLength X).2
  obtain ⟨S,p,hp,hs⟩ := simple_quotient X hn
  have ni : ¬ IsIso (kernel.ι p) := by
    intro he
    have hz := (cancel_epi (kernel.ι p)).mp ((kernel.condition p).trans comp_zero.symm)
    exact Simple.not_isZero S (IsZero.of_epi_eq_zero p hz)
  refine ⟨S,p,?_,hs,hp,h.below _ ni,fun _ i _ hi => h.maximal p i hi⟩
  rintro ⟨e⟩
  have he := h.blind e.inv e.hom
  rw [Iso.inv_hom_id] at he
  exact nonzero_unit C ((IsZero.iff_id_eq_zero _).mpr he)

lemma Shape.invisible {S : C.carrier} {p : X ⟶ S} (h : Shape p) :
    ∃ (W : C.carrier) (i : W ⟶ X), i ≠ 0 ∧ Invisible i := by
  have := h.simple
  have := h.onto
  have := simple_unit C
  by_cases hi : IsIso p
  · have : Simple X := Simple.of_iso (asIso p)
    exact ⟨X,𝟙 X,(IsZero.iff_id_eq_zero X).not.mp (Simple.not_isZero X),
      blind_simple h.nonunit⟩
  have he : kernel.ι p ≠ 0 := by
    intro hz
    have := Preadditive.mono_of_kernel_zero hz
    exact hi (isIso_of_mono_of_epi p)
  refine ⟨_,kernel.ι p,he,fun f => ?_⟩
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

def SingleTest (C : PretannakianCat k) : Prop :=
  ∀ (X S : C.carrier) (p : X ⟶ S), Shape p →
    ∃ (W : C.carrier) (i : W ⟶ X), i ≠ 0 ∧ Nil i

theorem single_iff : MN C ↔ SingleTest C := by
  constructor
  · intro h X S p hp
    obtain ⟨W,i,hi,hv⟩ := hp.invisible
    exact ⟨W,i,hi,h X W i hv⟩
  intro t
  by_contra hn
  obtain ⟨X,h⟩ := minimal_exists hn
  obtain ⟨S,p,hp⟩ := h.shape
  obtain ⟨W,i,hi,hv⟩ := t X S p hp
  exact hi (h.2.1.no_nil hv)

theorem conclusion
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (D : PretannakianCat K),
      Incompressible D → SingleTest D) : Conjecture.{u} :=
  Ascent.from_MN fun K _ _ D hi => single_iff.mpr (h K D hi)

end
end OMA.S_arxiv_2306_09745.SymmetricTest

open OMA.S_arxiv_2306_09745
#print axioms SymmetricTest.single_iff
#print axioms SymmetricTest.conclusion
