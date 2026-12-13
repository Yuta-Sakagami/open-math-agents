import OMAStatements.S_arxiv_2306_09745

/-!
# Incompressible tensor categories, progress on arXiv 2306.09745

https://lefttosolve.com/p/arxiv-2306.09745
Lean 4.33.1. Apache-2.0. Yuta-Sakagami, with Codex (GPT-6).
This imports the catalogue statement by @myonlinecode1988.

The latest decomposition is in FreeTests.Quotients.Split at the end of this file.
Its proof_H3 proves compression via the category of quotients of free objects.
The last theorem, catalogue_of_three, uses the exact catalogue type. It assumes
H1 (free objects), H2 (a common incompressible recipient), and H4 (an extension
when growth or uniqueness fails). These three inputs remain open here.
The countable criteria alone do not imply the unrestricted theorem in this file.
The earlier splits in other namespaces have their own numbering.
This file records partial results for the team. No step has been registered.
-/

namespace OMA.S_arxiv_2306_09745
universe u

def Conjecture : Prop := type_of% @OMA.S_arxiv_2306_09745.main.{u}

end OMA.S_arxiv_2306_09745

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace OMA.S_arxiv_2306_09745

universe u

/-! ## Descent through a tensor embedding -/

/-- Postcomposition by a fully faithful tensor functor reflects monoidal isomorphisms. -/
lemma reflect_iso {k : Type u} [Field k] {C D E : PretannakianCat k}
    (F G : TensorFunctor C D) (J : TensorFunctor D E)
    [J.functor.Full] [J.functor.Faithful]
    (e : F.functor ⋙ J.functor ≅ G.functor ⋙ J.functor) (he : NatTrans.IsMonoidal e.hom) :
    ∃ i : F.functor ≅ G.functor, NatTrans.IsMonoidal i.hom := by
  refine ⟨Functor.fullyFaithfulCancelRight J.functor e, ?_⟩
  constructor
  · apply J.functor.map_injective
    apply (cancel_epi (ε J.functor)).mp
    simpa only [Functor.map_comp, Functor.fullyFaithfulCancelRight_hom_app,
      Functor.map_preimage, comp_ε, Category.assoc] using he.unit
  · intro X Y
    apply J.functor.map_injective
    apply (cancel_epi (μ J.functor (F.functor.obj X) (F.functor.obj Y))).mp
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc _ (J.functor.map (_ ⊗ₘ _)),
      ← μ_natural]
    simpa only [Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage,
      comp_μ, Category.assoc] using he.tensor X Y

/-- If a fully faithful embedding lands in a subterminal category,
the source inherits the uniqueness of fibre functors. -/
lemma subterminal_of_embedding {k : Type u} [Field k] {D E : PretannakianCat k}
    (J : TensorFunctor D E) [J.functor.Full] [J.functor.Faithful]
    (hE : Subterminal E) : Subterminal D := by
  intro C F G
  let F' : TensorFunctor C E := { functor := F.functor ⋙ J.functor }
  let G' : TensorFunctor C E := { functor := G.functor ⋙ J.functor }
  obtain ⟨e, h⟩ := hE C F' G'
  exact reflect_iso F G J e h

/-- A proper further quotient strictly increases the kernel. -/
lemma kernel_lt_of_epi {C : Type*} [Category* C] [Abelian C]
    {X Y Z : C} (p : X ⟶ Y) [Epi p] (q : Y ⟶ Z) [Epi q] (hq : ¬ IsIso q) :
    kernelSubobject p < kernelSubobject (p ≫ q) := by
  refine lt_of_le_of_ne (kernelSubobject_comp_le p q) ?_
  intro h
  have h0 : kernel.ι (p ≫ q) ≫ p = 0 := by
    have hp : (kernelSubobject (p ≫ q)).arrow ≫ p = 0 := by
      rw [← h, kernelSubobject_arrow_comp]
    rw [← kernelSubobject_arrow', Category.assoc, hp, comp_zero]
  have hr : q ≫ Abelian.epiDesc (p ≫ q) p h0 = 𝟙 Y := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, Abelian.comp_epiDesc, Category.comp_id]
  have : Mono q := mono_of_mono_fac hr
  exact hq (isIso_of_mono_of_epi q)

/-- In an abelian category, a mono with cokernel in the image of a full exact
functor is in the image too, if its codomain is. -/
lemma mem_of_cokernel {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Full] [F.Additive] [PreservesFiniteLimits F]
    {X : C} {A : D} (i : A ⟶ F.obj X) [Mono i]
    (h : F.essImage (cokernel i)) : F.essImage A := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  let f : X ⟶ Y := F.preimage (cokernel.π i ≫ e.inv)
  have hf : F.map f = cokernel.π i ≫ e.inv := F.map_preimage _
  refine ⟨kernel f, ⟨PreservesKernel.iso F f ≪≫ kernelIsoOfEq hf ≪≫
    kernelCompMono (cokernel.π i) e.inv ≪≫ ?_⟩⟩
  exact (kernelIsKernel (cokernel.π i)).conePointUniqueUpToIso
    (Abelian.monoIsKernelOfCokernel _ (colimit.isColimit _))

/-- A quotient of an image object is in the image once its kernel is. -/
lemma mem_of_kernel {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Full] [F.Additive] [PreservesFiniteColimits F]
    {X : C} {A : D} (p : F.obj X ⟶ A) [Epi p]
    (h : F.essImage (kernel p)) : F.essImage A := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  let f : Y ⟶ X := F.preimage (e.hom ≫ kernel.ι p)
  have hf : F.map f = e.hom ≫ kernel.ι p := F.map_preimage _
  refine ⟨cokernel f, ⟨PreservesCokernel.iso F f ≪≫ cokernelIsoOfEq hf ≪≫
    cokernelEpiComp e.hom (kernel.ι p) ≪≫ ?_⟩⟩
  exact (cokernelIsCokernel (kernel.ι p)).coconePointUniqueUpToIso
    (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))

/-- A subobject either stays embedded modulo a simple subobject,
or contains that simple subobject. -/
lemma simple_dichotomy {D : Type*} [Category* D] [Abelian D] {S A B : D} [Simple S]
    (s : S ⟶ B) [Mono s] (i : A ⟶ B) [Mono i] :
    Mono (i ≫ cokernel.π s) ∨ s ≫ cokernel.π i = 0 := by
  by_cases hm : Mono (i ≫ cokernel.π s)
  · exact Or.inl hm
  right
  let k := kernel.ι (i ≫ cokernel.π s)
  have hz : (k ≫ i) ≫ cokernel.π s = 0 := by
    rw [Category.assoc]
    exact kernel.condition _
  let t := Abelian.monoLift s (k ≫ i) hz
  have ht : t ≫ s = k ≫ i := Abelian.monoLift_comp _ _ _
  have hne : t ≠ 0 := by
    intro he
    apply hm
    apply Preadditive.mono_of_kernel_zero
    apply (cancel_mono i).mp
    rw [← ht, he, zero_comp, zero_comp]
  have : Epi t := epi_of_nonzero_to_simple hne
  apply (cancel_epi t).mp
  rw [← Category.assoc, ht, Category.assoc, cokernel.condition, comp_zero, comp_zero]

/-- Full exact functors preserving simple objects have subobject-closed
essential image on finite-length categories. Induct on the kernel of a
quotient of the fixed source X, ordered by reverse inclusion. -/
lemma mem_of_mono {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Full] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hS : ∀ X, Simple X → Simple (F.obj X))
    (hA : ∀ X : C, IsArtinianObject X) {X : C} [IsNoetherianObject X]
    {A : D} (i : A ⟶ F.obj X) [Mono i] : F.essImage A := by
  suffices aux : ∀ M : Subobject X, ∀ (Y : C) (p : X ⟶ Y), Epi p →
      kernelSubobject p = M → ∀ (B : D) (j : B ⟶ F.obj Y), Mono j → F.essImage B by
    exact aux _ X (𝟙 X) inferInstance rfl A i inferInstance
  intro M
  induction M using (wellFounded_gt (α := Subobject X)).induction with
  | h M ih =>
    intro Y p hp hM B j hj
    by_cases hY : IsZero Y
    · exact ⟨Y, ⟨(F.map_isZero hY).iso (IsZero.of_mono j (F.map_isZero hY))⟩⟩
    have : IsArtinianObject Y := hA Y
    let s := simpleSubobjectArrow hY
    have : Simple (F.obj (simpleSubobject hY)) := hS _ inferInstance
    have hn : ¬ IsIso (cokernel.π s) := by
      intro h
      apply Simple.not_isZero (simpleSubobject hY)
      apply IsZero.of_mono_eq_zero s
      apply (cancel_mono (cokernel.π s)).mp
      rw [cokernel.condition, zero_comp]
    have lt : M < kernelSubobject (p ≫ cokernel.π s) := by
      rw [← hM]
      exact kernel_lt_of_epi p _ hn
    have step := ih _ lt _ (p ≫ cokernel.π s) inferInstance rfl
    let hc := PreservesCokernel.iso F s
    rcases simple_dichotomy (F.map s) j with hm | hz
    · exact step B ((j ≫ cokernel.π (F.map s)) ≫ hc.inv) inferInstance
    · apply mem_of_cokernel F j
      let g := cokernel.desc (F.map s) (cokernel.π j) hz
      have : Epi g := epi_of_epi_fac (cokernel.π_desc _ _ hz)
      apply mem_of_kernel F (hc.hom ≫ g)
      exact step _ (kernel.ι _) inferInstance

/-- Closure under subquotients needs no chosen composition series. -/
lemma image_closed {k : Type u} [Field k] {C D : PretannakianCat k}
    (J : TensorFunctor C D) (h : J.IsInjective)
    {X : C.carrier} {Z Y : D.carrier}
    (i : Z ⟶ J.functor.obj X) (p : Z ⟶ Y) [Mono i] [Epi p] :
    J.functor.essImage Y := by
  have := h.1
  have hf := C.isPretannakian.finiteLength
  have hn : ∀ X : C.carrier, IsNoetherianObject X := fun X => (hf X).2
  have ha : ∀ X : C.carrier, IsArtinianObject X := fun X => (hf X).1
  obtain ⟨W, ⟨e⟩⟩ := mem_of_mono J.functor h.2.2 ha i
  apply mem_of_kernel J.functor (e.hom ≫ p)
  exact mem_of_mono J.functor h.2.2 ha (kernel.ι _)

/-- Restricting a braided functor to a full monoidal subcategory
preserves its braided structure. -/
lemma braided_lift {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (P : ObjectProperty D) [P.IsMonoidal] (F : C ⥤ D) [F.Braided]
    (h : ∀ X, P (F.obj X)) : Nonempty (P.lift F h).Braided := by
  let c : (P.lift F h).CoreMonoidal := {
    εIso := P.isoMk (Functor.Monoidal.εIso F)
    μIso := fun X Y => P.isoMk (Functor.Monoidal.μIso F X Y)
    μIso_hom_natural_left := fun f Z => P.hom_ext (μ_natural_left F f Z)
    μIso_hom_natural_right := fun Z f => P.hom_ext (μ_natural_right F Z f)
    associativity := fun X Y Z => P.hom_ext (associativity F X Y Z)
    left_unitality := fun X => P.hom_ext (left_unitality F X)
    right_unitality := fun X => P.hom_ext (right_unitality F X) }
  let : (P.lift F h).Monoidal := c.toMonoidal
  exact ⟨⟨fun X Y => P.hom_ext (Functor.LaxBraided.braided (F := F) X Y)⟩⟩

/-- A quasi-inverse of a braided equivalence admits a braided structure. -/
lemma braided_inverse {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (e : C ≌ D) [e.functor.Braided] : Nonempty e.inverse.Braided := by
  let := e.inverseMonoidal
  have : e.IsMonoidal := by
    exact (show letI := e.toAdjunction.rightAdjointLaxMonoidal
                e.toAdjunction.IsMonoidal from inferInstance)
  have : NatTrans.IsMonoidal e.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.counit)
  have : NatTrans.IsMonoidal e.counitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.counitIso.inv)
  let : (e.inverse ⋙ e.functor).LaxBraided :=
    Functor.LaxBraided.ofNatIso e.counitIso.symm
  refine ⟨⟨?_⟩⟩
  intro X Y
  apply e.functor.map_injective
  apply (cancel_epi (μ e.functor (e.inverse.obj X) (e.inverse.obj Y))).mp
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc _ (e.functor.map (β_ _ _).hom),
    Functor.LaxBraided.braided]
  simpa only [comp_μ, Functor.comp_map, Functor.comp_obj, Category.assoc] using
    Functor.LaxBraided.braided (F := e.inverse ⋙ e.functor) X Y

/-- A functor factoring through a fully faithful tensor functor inherits
linearity and exactness from the composite. -/
lemma bundle_lift {k : Type u} [Field k] {C D E : PretannakianCat k}
    (F : TensorFunctor C E) (J : TensorFunctor D E) [J.functor.Full] [J.functor.Faithful]
    (L : C.carrier ⥤ D.carrier) [L.Braided] (i : L ⋙ J.functor ≅ F.functor) :
    Nonempty (TensorFunctor C D) := by
  have : (L ⋙ J.functor).Additive := Functor.additive_of_iso i.symm
  have : L.Additive := Functor.additive_of_comp_faithful L J.functor
  have : (L ⋙ J.functor).Linear k := Functor.linear_of_iso k i.symm
  have : L.Linear k := by
    constructor
    intro X Y f r
    apply J.functor.map_injective
    rw [J.functor.map_smul]
    exact (L ⋙ J.functor).map_smul r f
  have : PreservesFiniteLimits (L ⋙ J.functor) := preservesFiniteLimits_of_natIso i.symm
  have : PreservesFiniteColimits (L ⋙ J.functor) := preservesFiniteColimits_of_natIso i.symm
  exact ⟨{ functor := L
           preservesFiniteLimits := preservesFiniteLimits_of_reflects_of_preserves L J.functor
           preservesFiniteColimits := preservesFiniteColimits_of_reflects_of_preserves L J.functor }⟩

/-- Restrict to the essential image and then take a quasi-inverse. -/
lemma lift_tensor {k : Type u} [Field k] {C D E : PretannakianCat k}
    (F : TensorFunctor C E) (J : TensorFunctor D E) [J.functor.Full] [J.functor.Faithful]
    (h : ∀ X, J.functor.essImage (F.functor.obj X)) : Nonempty (TensorFunctor C D) := by
  have : J.functor.essImage.IsMonoidal := {
    prop_unit := ⟨_, ⟨(Functor.Monoidal.εIso J.functor).symm⟩⟩
    prop_tensor := by
      rintro _ _ ⟨X, ⟨i⟩⟩ ⟨Y, ⟨j⟩⟩
      exact ⟨X ⊗ Y, ⟨(Functor.Monoidal.μIso J.functor X Y).symm ≪≫ (i ⊗ᵢ j)⟩⟩ }
  let e := J.functor.toEssImage.asEquivalence
  let G := J.functor.essImage.lift F.functor h
  let _ : G.Braided := (braided_lift _ F.functor h).some
  let _ : e.functor.Braided :=
    (braided_lift J.functor.essImage J.functor J.functor.obj_mem_essImage).some
  let _ : e.inverse.Braided := (braided_inverse e).some
  apply bundle_lift F J (G ⋙ e.inverse)
  exact Functor.isoWhiskerRight (Functor.isoWhiskerLeft G e.counitIso) J.functor.essImage.ι

/-- In a square with a surjection on the left and an embedding on the
right, objectwise agreement at the top suffices for descent. -/
lemma descend_quotient {k : Type u} [Field k] {A B D E : PretannakianCat k}
    (J : TensorFunctor D E) (hJ : J.IsInjective)
    (P : TensorFunctor A B) (hP : P.IsSurjective)
    (F : TensorFunctor A D) (K : TensorFunctor B E)
    (h : ∀ X, Nonempty (K.functor.obj (P.functor.obj X) ≅ J.functor.obj (F.functor.obj X))) :
    Nonempty (TensorFunctor B D) := by
  have := hJ.1
  have := hJ.2.1
  apply lift_tensor K J
  intro Y
  obtain ⟨X, Z, i, p, hi, hp⟩ := hP Y
  obtain ⟨e⟩ := h X
  exact image_closed J hJ (K.functor.map i ≫ e.hom) (K.functor.map p)

/-- An embedding into a subterminal Bezrukavnikov category transfers
both properties to its source. -/
lemma inherit_both {k : Type u} [Field k] {D E : PretannakianCat k}
    (J : TensorFunctor D E) (hJ : J.IsInjective)
    (hs : Subterminal E) (hb : Bezrukavnikov E) :
    Subterminal D ∧ Bezrukavnikov D := by
  have := hJ.1
  have := hJ.2.1
  refine ⟨subterminal_of_embedding J hs, ?_⟩
  intro A B P hP F
  let F' : TensorFunctor A E := { functor := F.functor ⋙ J.functor }
  obtain ⟨K⟩ := hb A B P hP F'
  let K' : TensorFunctor A E := { functor := P.functor ⋙ K.functor }
  obtain ⟨e, _⟩ := hs A K' F'
  exact descend_quotient J hJ P hP F K (fun X => ⟨e.app X⟩)

/-! ## Simplicity of the unit and faithfulness of tensor functors -/

section Unit

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- A subobject of the unit annihilates the corresponding quotient. -/
lemma unit_tensor_cokernel {U : C} (i : U ⟶ 𝟙_ C) [Mono i] :
    IsZero (U ⊗ cokernel i) := by
  let V := cokernel i
  let _ : HasLeftDual U := BraidedCategory.hasLeftDualOfHasRightDual
  let _ : HasLeftDual V := BraidedCategory.hasLeftDualOfHasRightDual
  have := (tensorLeftAdjunction (ᘁU) U).isLeftAdjoint
  have := (tensorRightAdjunction (ᘁV) V).isRightAdjoint
  have : Epi (U ◁ cokernel.π i) := (tensorLeft U).map_epi (cokernel.π i)
  have : Mono (i ▷ V) := (tensorRight V).map_mono i
  apply IsZero.of_epi_eq_zero (U ◁ cokernel.π i)
  apply (cancel_mono (i ▷ V)).mp
  rw [whisker_exchange, zero_comp]
  apply (cancel_mono (λ_ V).hom).mp
  rw [Category.assoc, leftUnitor_naturality, unitors_equal, ← Category.assoc,
    rightUnitor_naturality, Category.assoc, cokernel.condition, comp_zero, zero_comp]

variable [MonoidalPreadditive C]

/-- A vanishing tensor product still vanishes after dualizing its first factor. -/
lemma dual_tensor_zero (U V : C) (h : IsZero (U ⊗ V)) : IsZero ((Uᘁ) ⊗ V) := by
  have hz : IsZero (U ⊗ ((Uᘁ) ⊗ V)) :=
    ((tensorLeft (Uᘁ)).map_isZero h).of_iso
      ((α_ _ _ _).symm ≪≫ ((β_ U (Uᘁ)) ⊗ᵢ Iso.refl V) ≪≫ (α_ _ _ _))
  rw [IsZero.iff_id_eq_zero]
  apply (tensorLeftHomEquiv V U (Uᘁ) ((Uᘁ) ⊗ V)).injective
  exact hz.eq_of_tgt _ _

/-- Tensoring a subobject of the unit with its own dual makes it invertible. -/
lemma dual_unit_iso {U : C} (i : U ⟶ 𝟙_ C) [Mono i] : IsIso ((Uᘁ) ◁ i) := by
  have := (tensorLeftAdjunction U (Uᘁ)).isLeftAdjoint
  have := (tensorLeftAdjunction (Uᘁ) ((Uᘁ)ᘁ)).isRightAdjoint
  have : Mono ((Uᘁ) ◁ i) := (tensorLeft (Uᘁ)).map_mono i
  have : Epi ((Uᘁ) ◁ i) := by
    rw [Preadditive.epi_iff_isZero_cokernel]
    exact (dual_tensor_zero U _ (unit_tensor_cokernel i)).of_iso
      (PreservesCokernel.iso (tensorLeft (Uᘁ)) i).symm
  exact isIso_of_mono_of_epi _

/-- Every subobject of the tensor unit splits. -/
lemma unit_retraction {U : C} (i : U ⟶ 𝟙_ C) [Mono i] : ∃ r, i ≫ r = 𝟙 U := by
  have := dual_unit_iso i
  let d := (tensorLeftHomEquiv U U (Uᘁ) (𝟙_ C)).symm (ρ_ U).inv
  let g := (tensorLeftHomEquiv (𝟙_ C) U (Uᘁ) (𝟙_ C)) (inv ((Uᘁ) ◁ i) ≫ d)
  have hg : i ≫ g = (ρ_ U).inv := by
    apply (tensorLeftHomEquiv U U (Uᘁ) (𝟙_ C)).symm.injective
    rw [tensorLeftHomEquiv_symm_naturality]
    dsimp only [g]
    rw [Equiv.symm_apply_apply, IsIso.hom_inv_id_assoc]
  exact ⟨g ≫ (ρ_ U).hom, by rw [← Category.assoc, hg, Iso.inv_hom_id]⟩

end Unit

lemma nonzero_unit {k : Type u} [Field k] (C : PretannakianCat k) :
    ¬ IsZero (𝟙_ C.carrier) := by
  intro h
  apply (zero_ne_one : (0 : k) ≠ 1)
  apply C.isPretannakian.endUnit_bijective.1
  exact h.eq_of_src _ _

/-- The scalar endomorphism axiom makes the tensor unit simple. -/
lemma simple_unit {k : Type u} [Field k] (C : PretannakianCat k) :
    Simple (𝟙_ C.carrier) := by
  constructor
  intro U i hi
  constructor
  · intro e h
    exact nonzero_unit C (IsZero.of_epi_eq_zero i h)
  · intro hn
    obtain ⟨r, hr⟩ := unit_retraction i
    obtain ⟨c, hc⟩ := C.isPretannakian.endUnit_bijective.2 (r ≫ i)
    change c • 𝟙 (𝟙_ C.carrier) = r ≫ i at hc
    have hne : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hc
      apply hn
      calc
        i = (i ≫ r) ≫ i := by rw [hr, Category.id_comp]
        _ = 0 := by rw [Category.assoc, ← hc, comp_zero]
    have hri : (c⁻¹ • r) ≫ i = 𝟙 _ := by
      rw [Linear.smul_comp, ← hc, inv_smul_smul₀ hne]
    have := epi_of_epi_fac hri
    exact isIso_of_mono_of_epi i

/-- A morphism killed by a tensor functor is zero. Transpose it to a
map into the simple unit. Any nonzero such map is an epimorphism. -/
lemma tensor_map_zero {k : Type u} [Field k] {C D : PretannakianCat k}
    (F : TensorFunctor C D) {X Y : C.carrier} (f : X ⟶ Y) (hf : F.functor.map f = 0) :
    f = 0 := by
  let t := (tensorLeftHomEquiv X Y (Yᘁ) (𝟙_ C.carrier)).symm
  have h : F.functor.map (t (f ≫ (ρ_ Y).inv)) = 0 := by
    dsimp only [t]
    rw [tensorLeftHomEquiv_symm_naturality, Functor.map_comp,
      Functor.Monoidal.map_whiskerLeft, hf, MonoidalPreadditive.whiskerLeft_zero,
      zero_comp, comp_zero, zero_comp]
  have h0 : t (f ≫ (ρ_ Y).inv) = 0 := by
    by_contra hn
    have := simple_unit C
    have := epi_of_nonzero_to_simple hn
    exact nonzero_unit D ((IsZero.of_epi_eq_zero _ h).of_iso
      (Functor.Monoidal.εIso F.functor))
  apply (cancel_mono (ρ_ Y).inv).mp
  apply t.injective
  rw [h0]
  dsimp only [t]
  rw [tensorLeftHomEquiv_symm_naturality, MonoidalPreadditive.whiskerLeft_zero, zero_comp]

lemma tensor_faithful {k : Type u} [Field k] {C D : PretannakianCat k}
    (F : TensorFunctor C D) : F.functor.Faithful := by
  constructor
  intro X Y f g h
  apply sub_eq_zero.mp
  apply tensor_map_zero F
  rw [Functor.map_sub, h, sub_self]

/-! ## Lengths of tensor powers and maps to the unit -/

/-- Strict chains of subobjects remain strict under faithful functors
preserving monomorphisms. The cokernel of the smaller subobject
detects any reverse inclusion. -/
lemma length_le_map {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Faithful] [F.Additive] [F.PreservesMonomorphisms] (X : C) :
    Order.height (⊤ : Subobject X) ≤ Order.height (⊤ : Subobject (F.obj X)) := by
  let m := fun P : Subobject X => Subobject.mk (F.map P.arrow)
  have h : StrictMono m := by
    intro P Q hp
    refine lt_of_le_not_ge (Subobject.mk_le_mk_of_comm
      (F.map (Subobject.ofLE P Q hp.le)) ?_) ?_
    · rw [← F.map_comp, Subobject.ofLE_arrow]
    · intro hq
      have hz : Q.arrow ≫ cokernel.π P.arrow = 0 := by
        apply F.map_injective
        rw [Functor.map_comp, ← Subobject.ofMkLEMk_comp hq, Category.assoc,
          ← F.map_comp, cokernel.condition, F.map_zero, comp_zero, F.map_zero]
      exact hp.not_ge (Subobject.le_of_comm (Abelian.monoLift P.arrow Q.arrow hz)
        (Abelian.monoLift_comp _ _ hz))
  exact (Order.height_le_height_apply_of_strictMono m h ⊤).trans
    (Order.height_mono le_top)

/-- The length of an object is bounded by that of an object containing it. -/
lemma length_le_mono {C : Type*} [Category* C] {X Y : C} (i : X ⟶ Y) [Mono i] :
    Order.height (⊤ : Subobject X) ≤ Order.height (⊤ : Subobject Y) := by
  have hs : StrictMono (Subobject.map i).obj :=
    (Subobject.map i).monotone.strictMono_of_injective (Subobject.map_obj_injective i)
  exact (Order.height_le_height_apply_of_strictMono _ hs ⊤).trans (Order.height_mono le_top)

/-- Left-associated tensor powers, starting with the tensor unit. -/
def tensorPower {C : Type*} [Category* C] [MonoidalCategory C] (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => tensorPower X n ⊗ X

/-- Exponential bounds on lengths, measured by strict chains in the subobject lattice. -/
def ModerateGrowth {k : Type u} [Field k] (C : PretannakianCat k) : Prop :=
  ∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
    Order.height (⊤ : Subobject (tensorPower X n)) ≤ (↑(b ^ n) : ℕ∞)

lemma tensor_power_iso {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X : C) (n : ℕ) :
    Nonempty (F.obj (tensorPower X n) ≅ tensorPower (F.obj X) n) := by
  induction n with
  | zero => exact ⟨(Functor.Monoidal.εIso F).symm⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(Functor.Monoidal.μIso F (tensorPower X n) X).symm ≪≫
      (e ⊗ᵢ Iso.refl (F.obj X))⟩

/-- If the target has moderate growth, so does the source. -/
lemma growth_of_functor {k : Type u} [Field k] {C D : PretannakianCat k}
    (F : TensorFunctor C D) (h : ModerateGrowth D) : ModerateGrowth C := by
  have := tensor_faithful F
  intro X
  obtain ⟨b, hb⟩ := h (F.functor.obj X)
  refine ⟨b, fun n => ?_⟩
  obtain ⟨e⟩ := tensor_power_iso F.functor X n
  exact (length_le_map F.functor _).trans ((length_le_mono e.hom).trans (hb n))

/-- Independent maps to the unit cost one composition factor each.
Restrict the remaining maps to the kernel of the first map. -/
lemma maps_to_unit_le_length {k : Type u} [Field k] (C : PretannakianCat k)
    {m : ℕ} {X : C.carrier} (f : Fin m → (X ⟶ 𝟙_ C.carrier)) (h : LinearIndependent k f) :
    (m : ℕ∞) ≤ Order.height (⊤ : Subobject X) := by
  induction m generalizing X with
  | zero => simp
  | succ m ih =>
    have := simple_unit C
    have hne := h.ne_zero 0
    have := epi_of_nonzero_to_simple hne
    let i := kernel.ι (f 0)
    have hl : LinearIndependent k (fun a : Fin m => i ≫ f a.succ) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      let g := ∑ j, c j • f j.succ
      have hg : kernel.ι (f 0) ≫ g = 0 := by
        simpa only [g, i, Preadditive.comp_sum, Linear.comp_smul] using hc
      let t := Abelian.epiDesc (f 0) g hg
      obtain ⟨r, hr⟩ := C.isPretannakian.endUnit_bijective.2 t
      change r • 𝟙 (𝟙_ C.carrier) = t at hr
      have hrg : r • f 0 = g := by
        have ht : f 0 ≫ t = g := Abelian.comp_epiDesc _ _ _
        rwa [← hr, Linear.comp_smul, Category.comp_id] at ht
      let v : Fin (m + 1) → k := Fin.cons (-r) c
      have hv : ∑ j, v j • f j = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [v, Fin.cons_zero, Fin.cons_succ, neg_smul, hrg]
        exact neg_add_cancel g
      exact (Fintype.linearIndependent_iff.mp h v hv) a.succ
    have hs : StrictMono (Subobject.map i).obj :=
      (Subobject.map i).monotone.strictMono_of_injective (Subobject.map_obj_injective i)
    have ht : (Subobject.map i).obj ⊤ < ⊤ := by
      apply lt_of_le_of_ne le_top
      rw [Subobject.map_top, Ne, ← Subobject.isIso_iff_mk_eq_top]
      exact kernel_not_iso_of_nonzero hne
    rw [Nat.cast_succ]
    exact (add_le_add_left ((ih _ hl).trans
      (Order.height_le_height_apply_of_strictMono _ hs ⊤)) 1).trans
      (Order.height_add_one_le ht)

/-- Estimate only independent families of maps from tensor powers to the unit. -/
def UnitGrowth {k : Type u} [Field k] (C : PretannakianCat k) : Prop :=
  ∀ X : C.carrier, ∃ b : ℕ, ∀ (n m : ℕ) (v : Fin m → (tensorPower X n ⟶ 𝟙_ C.carrier)),
    LinearIndependent k v → m ≤ b ^ n

lemma unit_growth {k : Type u} [Field k] {C : PretannakianCat k}
    (h : ModerateGrowth C) : UnitGrowth C := by
  intro X
  obtain ⟨b, hb⟩ := h X
  exact ⟨b, fun n m v hv => Nat.cast_le.mp
    ((maps_to_unit_le_length C _ hv).trans (hb n))⟩

/-- Duality turns independent endomorphisms into independent maps to the unit. -/
lemma end_to_unit {k : Type u} [Field k] (C : PretannakianCat k)
    (X Y Z : C.carrier) [ExactPairing X Y] (e : Y ⊗ X ≅ Z) {m : ℕ}
    (f : Fin m → (X ⟶ X)) (h : LinearIndependent k f) :
    ∃ g : Fin m → (Z ⟶ 𝟙_ C.carrier), LinearIndependent k g := by
  let t := (tensorLeftHomEquiv X X Y (𝟙_ C.carrier)).symm
  let d := t (ρ_ X).inv
  let L : (X ⟶ X) →ₗ[k] (Y ⊗ X ⟶ 𝟙_ C.carrier) := {
    toFun := fun a => (Y ◁ a) ≫ d
    map_add' := fun _ _ => by rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
    map_smul' := fun _ _ => by
      rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
      rfl }
  have hi : Function.Injective L := by
    intro a b hab
    apply (cancel_mono (ρ_ X).inv).mp
    apply t.injective
    dsimp only [t]
    rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality]
    exact hab
  let M : (Y ⊗ X ⟶ 𝟙_ C.carrier) →ₗ[k] (Z ⟶ 𝟙_ C.carrier) := {
    toFun := fun a => e.inv ≫ a
    map_add' := fun _ _ => by rw [Preadditive.comp_add]
    map_smul' := fun _ _ => by rw [Linear.comp_smul]; rfl }
  have hm : Function.Injective M := fun a b hab => (cancel_epi e.inv).mp hab
  exact ⟨_, (h.map' L (LinearMap.ker_eq_bot.mpr hi)).map' M (LinearMap.ker_eq_bot.mpr hm)⟩

lemma pairing_power {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (X Y : C) [ExactPairing X Y] (n : ℕ) :
    Nonempty (ExactPairing (tensorPower X n) (tensorPower Y n)) := by
  induction n with
  | zero => exact ⟨exactPairingUnit⟩
  | succ n ih =>
    let _ := ih.some
    exact ⟨exactPairingCongrRight (X := tensorPower X n ⊗ X) (β_ (tensorPower Y n) Y)⟩

lemma power_tensor_iso {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (X Y : C) (n : ℕ) :
    Nonempty (tensorPower X n ⊗ tensorPower Y n ≅ tensorPower (X ⊗ Y) n) := by
  induction n with
  | zero => exact ⟨λ_ (𝟙_ C)⟩
  | succ n ih =>
    let e : (tensorPower X n ⊗ X) ⊗ (tensorPower Y n ⊗ Y) ≅
        (tensorPower X n ⊗ tensorPower Y n) ⊗ (X ⊗ Y) :=
      ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
    exact ⟨e ≪≫ (ih.some ⊗ᵢ Iso.refl (X ⊗ Y))⟩

/-- For a fixed object, all linearly independent families of endomorphisms
of its tensor powers have exponentially bounded size. -/
lemma end_growth {k : Type u} [Field k] {C : PretannakianCat k}
    (h : UnitGrowth C) (X : C.carrier) :
    ∃ b : ℕ, ∀ (n m : ℕ) (v : Fin m → (tensorPower X n ⟶ tensorPower X n)),
      LinearIndependent k v → m ≤ b ^ n := by
  obtain ⟨b, hb⟩ := h ((Xᘁ) ⊗ X)
  refine ⟨b, fun n m v hv => ?_⟩
  let _ := (pairing_power X (Xᘁ) n).some
  obtain ⟨e⟩ := power_tensor_iso (Xᘁ) X n
  obtain ⟨w, hw⟩ := end_to_unit C (tensorPower X n) (tensorPower (Xᘁ) n) _ e v hv
  exact hb n m w hw

/-! ## Permutation operators on subquotients -/

section Words

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Exchange the final two factors of a left-associated tensor product. -/
def lastSwap (A X : C) : (A ⊗ X) ⊗ X ⟶ (A ⊗ X) ⊗ X :=
  (α_ A X X).hom ≫ A ◁ (β_ X X).hom ≫ (α_ A X X).inv

/-- Position zero is the rightmost adjacent pair. Positions outside
the available range act by the identity. -/
def adjacent (X : C) : (n : ℕ) → ℕ → (tensorPower X n ⟶ tensorPower X n)
  | 0, _ => 𝟙 _
  | 1, _ => 𝟙 _
  | n + 2, 0 => lastSwap (tensorPower X n) X
  | n + 2, j + 1 => adjacent X (n + 1) j ▷ X

/-- The endomorphism induced by a word in adjacent transpositions. -/
def wordMap (X : C) (n : ℕ) : List ℕ → (tensorPower X n ⟶ tensorPower X n)
  | [] => 𝟙 _
  | j :: s => adjacent X n j ≫ wordMap X n s

def powerMap {X Y : C} (f : X ⟶ Y) : (n : ℕ) → (tensorPower X n ⟶ tensorPower Y n)
  | 0 => 𝟙 _
  | n + 1 => powerMap f n ⊗ₘ f

lemma lastSwap_natural {A B X Y : C} (a : A ⟶ B) (f : X ⟶ Y) :
    ((a ⊗ₘ f) ⊗ₘ f) ≫ lastSwap B Y = lastSwap A X ≫ ((a ⊗ₘ f) ⊗ₘ f) := by
  simp only [lastSwap, Category.assoc, associator_naturality_assoc,
    ← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, BraidedCategory.braiding_naturality]

lemma adjacent_natural {X Y : C} (f : X ⟶ Y) (n j : ℕ) :
    powerMap f n ≫ adjacent Y n j = adjacent X n j ≫ powerMap f n := by
  induction n generalizing j with
  | zero => simp [adjacent]
  | succ n ih =>
    cases n with
    | zero => simp [adjacent]
    | succ n =>
      cases j with
      | zero => exact lastSwap_natural (powerMap f n) f
      | succ j =>
        change (powerMap f (n + 1) ⊗ₘ f) ≫ (adjacent Y (n + 1) j ▷ Y) =
          (adjacent X (n + 1) j ▷ X) ≫ (powerMap f (n + 1) ⊗ₘ f)
        rw [← tensorHom_id, ← tensorHom_id,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih, Category.comp_id,
          Category.id_comp]

lemma wordMap_natural {X Y : C} (f : X ⟶ Y) (n : ℕ) (w : List ℕ) :
    powerMap f n ≫ wordMap Y n w = wordMap X n w ≫ powerMap f n := by
  induction w with
  | nil => simp [wordMap]
  | cons j w ih =>
    rw [wordMap, wordMap, ← Category.assoc, adjacent_natural, Category.assoc,
      ih, Category.assoc]
end Words

section PowerMaps

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {X Y : C}

lemma powerMap_mono (f : X ⟶ Y) [Mono f] (n : ℕ) : Mono (powerMap f n) := by
  induction n with
  | zero => change Mono (𝟙 (𝟙_ C)); infer_instance
  | succ n ih =>
    let _ : HasLeftDual X := BraidedCategory.hasLeftDualOfHasRightDual
    have := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
    have := (tensorLeftAdjunction (tensorPower Y n) (tensorPower Y n)ᘁ).isRightAdjoint
    have : Mono (powerMap f n ▷ X) := (tensorRight X).map_mono _
    have : Mono (tensorPower Y n ◁ f) := (tensorLeft _).map_mono _
    change Mono (powerMap f n ⊗ₘ f)
    rw [MonoidalCategory.tensorHom_def]
    infer_instance

lemma powerMap_epi (f : X ⟶ Y) [Epi f] (n : ℕ) : Epi (powerMap f n) := by
  induction n with
  | zero => change Epi (𝟙 (𝟙_ C)); infer_instance
  | succ n ih =>
    let _ : HasLeftDual (tensorPower Y n) := BraidedCategory.hasLeftDualOfHasRightDual
    have := (tensorRightAdjunction X (Xᘁ)).isLeftAdjoint
    have := (tensorLeftAdjunction (ᘁ(tensorPower Y n)) (tensorPower Y n)).isLeftAdjoint
    have : Epi (powerMap f n ▷ X) := (tensorRight X).map_epi _
    have : Epi (tensorPower Y n ◁ f) := (tensorLeft _).map_epi _
    change Epi (powerMap f n ⊗ₘ f)
    rw [MonoidalCategory.tensorHom_def]
    infer_instance

end PowerMaps

section Comparison

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]

/-- The structural isomorphism comparing tensor powers. -/
def powerComparison (X : C) : (n : ℕ) → (tensorPower (F.obj X) n ≅ F.obj (tensorPower X n))
  | 0 => Functor.Monoidal.εIso F
  | n + 1 => ((powerComparison X n) ⊗ᵢ Iso.refl (F.obj X)) ≪≫
      Functor.Monoidal.μIso F (tensorPower X n) X

lemma compare_lastSwap (A X : C) :
    (μ F A X ▷ F.obj X ≫ μ F (A ⊗ X) X) ≫ F.map (lastSwap A X) =
      lastSwap (F.obj A) (F.obj X) ≫ (μ F A X ▷ F.obj X ≫ μ F (A ⊗ X) X) := by
  simp only [lastSwap, Functor.map_comp, Category.assoc]
  rw [associativity_assoc, ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Functor.LaxBraided.braided, MonoidalCategory.whiskerLeft_comp_assoc]
  have h := associativity F A X X
  have hi := congrArg (fun t => t ≫ F.map (α_ A X X).inv) h
  simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id] at hi
  rw [hi, Iso.inv_hom_id_assoc]

lemma compare_adjacent (X : C) (n j : ℕ) :
    (powerComparison F X n).hom ≫ F.map (adjacent X n j) =
      adjacent (F.obj X) n j ≫ (powerComparison F X n).hom := by
  induction n generalizing j with
  | zero => simp [adjacent]
  | succ n ih =>
    cases n with
    | zero => simp [adjacent]
    | succ n =>
      cases j with
      | zero =>
        let a := (powerComparison F X n).hom
        let Y := F.obj X
        let A := tensorPower X n
        let m := μ F A X ▷ Y ≫ μ F (A ⊗ X) X
        have hc : (powerComparison F X (n + 2)).hom =
            (((a ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y) ≫ m) := by
          change ((((a ⊗ₘ 𝟙 Y) ≫ μ F A X) ⊗ₘ 𝟙 Y) ≫ μ F (A ⊗ X) X) = _
          simp only [m, tensorHom_id, comp_whiskerRight, Category.assoc]
        rw [hc]
        change (((a ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y) ≫ m) ≫ F.map (lastSwap A X) =
          lastSwap (tensorPower Y n) Y ≫ ((a ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y) ≫ m
        rw [Category.assoc, show m ≫ F.map (lastSwap A X) = _ from compare_lastSwap F A X,
          ← Category.assoc, lastSwap_natural, Category.assoc]
      | succ j =>
        let a := (powerComparison F X (n + 1)).hom
        let T := tensorPower X (n + 1)
        change ((a ⊗ₘ 𝟙 (F.obj X)) ≫ μ F T X) ≫ F.map (adjacent X (n + 1) j ▷ X) =
          (adjacent (F.obj X) (n + 1) j ▷ F.obj X) ≫ (a ⊗ₘ 𝟙 (F.obj X)) ≫ μ F T X
        rw [Category.assoc, ← μ_natural_left, tensorHom_id, ← Category.assoc,
          ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
          show a ≫ _ = _ from ih j]

lemma compare_word (X : C) (n : ℕ) (w : List ℕ) :
    (powerComparison F X n).hom ≫ F.map (wordMap X n w) =
      wordMap (F.obj X) n w ≫ (powerComparison F X n).hom := by
  induction w with
  | nil => simp [wordMap]
  | cons j w ih =>
    rw [wordMap, wordMap, F.map_comp, ← Category.assoc, compare_adjacent,
      Category.assoc, ih, Category.assoc]

end Comparison

/-- Linear independence on a quotient implies independence before quotienting. -/
lemma independent_epi {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {A B : C} {m : ℕ} (f : A ⟶ B) [Epi f]
    (a : Fin m → (A ⟶ A)) (b : Fin m → (B ⟶ B))
    (h : ∀ i, f ≫ b i = a i ≫ f) (hb : LinearIndependent k b) : LinearIndependent k a := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp hb c
  apply (cancel_epi f).mp
  simp only [Preadditive.comp_sum, Linear.comp_smul, h, comp_zero]
  simpa only [Preadditive.sum_comp, Linear.smul_comp, zero_comp] using
    congrArg (fun g => g ≫ f) hc

/-- Linear independence on a subobject implies independence in the ambient object. -/
lemma independent_mono {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {A B : C} {m : ℕ} (f : A ⟶ B) [Mono f]
    (a : Fin m → (A ⟶ A)) (b : Fin m → (B ⟶ B))
    (h : ∀ i, f ≫ b i = a i ≫ f) (ha : LinearIndependent k a) : LinearIndependent k b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp ha c
  apply (cancel_mono f).mp
  simp only [Preadditive.sum_comp, Linear.smul_comp, ← h, zero_comp]
  simpa only [Preadditive.comp_sum, Linear.comp_smul, comp_zero] using
    congrArg (fun g => f ≫ g) hc

/-- Independent word operators on a subquotient of F(X) are independent on X. -/
lemma word_independent_source {k : Type u} [Field k] {C D : PretannakianCat k}
    (F : TensorFunctor C D) {X : C.carrier} {Y Z : D.carrier}
    (i : Z ⟶ F.functor.obj X) (p : Z ⟶ Y) [Mono i] [Epi p]
    (n m : ℕ) (w : Fin m → List ℕ)
    (hw : LinearIndependent k (fun j => wordMap Y n (w j))) :
    LinearIndependent k (fun j => wordMap X n (w j)) := by
  have := powerMap_epi p n
  have := powerMap_mono i n
  have hZ := independent_epi (powerMap p n) (fun j => wordMap Z n (w j)) _
    (fun j => wordMap_natural p n (w j)) hw
  have hX := independent_mono (powerMap i n) _ (fun j => wordMap (F.functor.obj X) n (w j))
    (fun j => wordMap_natural i n (w j)) hZ
  have hf := independent_mono (powerComparison F.functor X n).hom _
    (fun j => F.functor.map (wordMap X n (w j))) (fun j => compare_word F.functor X n (w j)) hX
  exact LinearIndependent.of_comp (F.functor.mapLinearMap k) hf

/-! ## Nonvanishing of tensor products and separation by a flag -/

/-- Tensoring two nonzero morphisms in a pretannakian category cannot give zero. -/
lemma tensor_ne_zero {k : Type u} [Field k] (C : PretannakianCat k)
    {X Y Z W : C.carrier} {f : X ⟶ Y} {g : Z ⟶ W} (hf : f ≠ 0) (hg : g ≠ 0) :
    f ⊗ₘ g ≠ 0 := by
  intro h
  let t := (tensorLeftHomEquiv X Y (Yᘁ) (𝟙_ C.carrier)).symm
  let d := (tensorLeftHomEquiv Y Y (Yᘁ) (𝟙_ C.carrier)).symm (ρ_ Y).inv
  let p := ((Yᘁ) ◁ f) ≫ d
  have hp : p ≠ 0 := by
    intro he
    apply hf
    apply (cancel_mono (ρ_ Y).inv).mp
    apply t.injective
    dsimp only [t]
    rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    exact he
  have := simple_unit C
  have := epi_of_nonzero_to_simple hp
  have := (tensorRightAdjunction Z (Zᘁ)).isLeftAdjoint
  have : Epi (p ▷ Z) := (tensorRight Z).map_epi _
  have hz : (((Yᘁ) ◁ f) ⊗ₘ g) = 0 := by
    apply (cancel_mono (α_ (Yᘁ) Y W).hom).mp
    rw [← id_tensorHom, associator_naturality, h, id_tensorHom,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero, zero_comp]
  have hpz : p ⊗ₘ g = 0 := by
    have he := congrArg (fun a => a ≫ (d ▷ W)) hz
    simpa only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, zero_comp, p] using he
  rw [MonoidalCategory.tensorHom_def] at hpz
  have ht : 𝟙_ C.carrier ◁ g = 0 := (cancel_epi (p ▷ Z)).mp (by rw [hpz, comp_zero])
  apply hg
  apply (cancel_epi (λ_ Z).hom).mp
  rw [← leftUnitor_naturality, ht, zero_comp, comp_zero]

section Packs

variable {C : Type*} [Category* C] [MonoidalCategory C] {A X Y : C}

/-- Tensor a tuple of arrows in the same right-to-left order as `adjacent`. -/
def pack : {n : ℕ} → (Fin n → (A ⟶ X)) → (tensorPower A n ⟶ tensorPower X n)
  | 0, _ => 𝟙 _
  | n + 1, v => pack (fun j : Fin n => v j.succ) ⊗ₘ v 0

lemma pack_comp {n : ℕ} (v : Fin n → (A ⟶ X)) (w : Fin n → (X ⟶ Y)) :
    pack v ≫ pack w = pack (fun i => v i ≫ w i) := by
  induction n with
  | zero => exact Category.id_comp (𝟙 (𝟙_ C))
  | succ n ih =>
    change (pack (fun j : Fin n => v j.succ) ⊗ₘ v 0) ≫
      (pack (fun j : Fin n => w j.succ) ⊗ₘ w 0) = _
    rw [tensorHom_comp_tensorHom, ih]
    rfl

lemma pack_zero [Preadditive C] [MonoidalPreadditive C] {n : ℕ}
    (v : Fin n → (A ⟶ X)) (j : Fin n) (h : v j = 0) : pack v = 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    change (pack (fun i : Fin n => v i.succ) ⊗ₘ v 0) = 0
    rw [MonoidalCategory.tensorHom_def]
    cases j using Fin.cases with
    | zero => rw [h, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    | succ j =>
      rw [ih (fun i : Fin n => v i.succ) j h, MonoidalPreadditive.zero_whiskerRight, zero_comp]

end Packs

lemma pack_nonzero {k : Type u} [Field k] (C : PretannakianCat k)
    {A X : C.carrier} {n : ℕ} (v : Fin n → (A ⟶ X)) (h : ∀ j, v j ≠ 0) : pack v ≠ 0 := by
  induction n with
  | zero => exact (IsZero.iff_id_eq_zero _).not.mp (nonzero_unit C)
  | succ n ih =>
    exact tensor_ne_zero C (ih (fun j : Fin n => v j.succ) (fun j => h _)) (h 0)

section Realization

variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Existence of a single word implementing the indicated permutation on tuples. -/
def Realizes {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ w : List ℕ, ∀ (A X : C) (v : Fin n → (A ⟶ X)),
    pack v ≫ wordMap X n w = wordMap A n w ≫ pack (v ∘ σ)

lemma word_append (X : C) (n : ℕ) (s t : List ℕ) :
    wordMap X n (s ++ t) = wordMap X n s ≫ wordMap X n t := by
  induction s with
  | nil => simp [wordMap]
  | cons j s ih => simp only [List.cons_append, wordMap, ih, Category.assoc]

lemma realizes_id (n : ℕ) : Realizes C (1 : Equiv.Perm (Fin n)) := by
  refine ⟨[], fun A X v => ?_⟩
  rw [wordMap, wordMap, Category.comp_id, Category.id_comp]
  rfl

lemma realizes_mul {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : Realizes C σ) (hτ : Realizes C τ) : Realizes C (σ * τ) := by
  obtain ⟨s, hs⟩ := hσ
  obtain ⟨t, ht⟩ := hτ
  refine ⟨s ++ t, fun A X v => ?_⟩
  rw [word_append, word_append, ← Category.assoc, hs, Category.assoc, ht, Category.assoc]
  rfl

lemma pack_swap {B D A X : C} (b : B ⟶ D) (f g : A ⟶ X) :
    ((b ⊗ₘ f) ⊗ₘ g) ≫ lastSwap D X = lastSwap B A ≫ ((b ⊗ₘ g) ⊗ₘ f) := by
  simp only [lastSwap, Category.assoc, associator_naturality_assoc,
    ← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, BraidedCategory.braiding_naturality]

lemma realizes_first (n : ℕ) : Realizes C (Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)) := by
  refine ⟨[0], fun A X v => ?_⟩
  let σ := Equiv.swap (0 : Fin (n + 2)) (Fin.succ 0)
  have he : (fun j : Fin n => (v ∘ σ) j.succ.succ) = fun j => v j.succ.succ := by
    funext j
    exact congrArg v (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e)))
  rw [wordMap, wordMap, wordMap, wordMap, Category.comp_id, Category.comp_id]
  change _ = _ ≫ ((pack (fun j : Fin n => (v ∘ σ) j.succ.succ) ⊗ₘ (v ∘ σ) (Fin.succ 0)) ⊗ₘ
    (v ∘ σ) 0)
  rw [he]
  simp only [Function.comp_apply, σ, Equiv.swap_apply_right, Equiv.swap_apply_left]
  exact pack_swap C (pack (fun j : Fin n => v j.succ.succ)) (v (Fin.succ 0)) (v 0)

lemma word_shift (X : C) (n : ℕ) (w : List ℕ) :
    wordMap X (n+1) (w.map Nat.succ) = wordMap X n w ▷ X := by
  induction w with
  | nil => exact (id_whiskerRight _ _).symm
  | cons j s ih =>
    have hj : adjacent X (n+1) (j+1) = adjacent X n j ▷ X := by
      cases n with
      | zero => exact (id_whiskerRight _ _).symm
      | succ n => rfl
    rw [List.map_cons, wordMap, wordMap, comp_whiskerRight, ih, hj]
    rfl

lemma realizes_succ {n : ℕ} (a b : Fin n) (h : Realizes C (Equiv.swap a b)) :
    Realizes C (Equiv.swap a.succ b.succ) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.map Nat.succ, fun A X v => ?_⟩
  let σ := Equiv.swap a.succ b.succ
  have he : (fun j : Fin n => (v ∘ σ) j.succ) =
      (fun i : Fin n => v i.succ) ∘ Equiv.swap a b := by
    funext j
    simp only [Function.comp_apply, σ, Equiv.swap_apply_def, Fin.succ_inj]
    split_ifs <;> rfl
  have hz : (v ∘ σ) 0 = v 0 := by
    exact congrArg v (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
      (Fin.succ_ne_zero _).symm)
  rw [word_shift, word_shift]
  change (pack (fun i : Fin n => v i.succ) ⊗ₘ v 0) ≫ (wordMap X n w ▷ X) =
    (wordMap A n w ▷ A) ≫ (pack (fun j : Fin n => (v ∘ σ) j.succ) ⊗ₘ (v ∘ σ) 0)
  rw [he, hz, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, hw]

lemma realizes_swap {n : ℕ} (a b : Fin n) : Realizes C (Equiv.swap a b) := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    have hz : ∀ j : Fin n, Realizes C (Equiv.swap 0 j.succ) := by
      cases n with
      | zero => exact fun j => j.elim0
      | succ n =>
        intro j
        by_cases h : j = 0
        · exact h.symm ▸ realizes_first C n
        have he := Equiv.swap_mul_swap_mul_swap
          (show j.succ ≠ Fin.succ 0 from fun e => h (Fin.succ_injective _ e))
          (Fin.succ_ne_zero _)
        rw [← he]
        have h₀ : Realizes C (Equiv.swap (Fin.succ 0 : Fin (n + 2)) 0) := by
          rw [Equiv.swap_comm]
          exact realizes_first C n
        exact realizes_mul C (realizes_mul C h₀ (realizes_succ C j 0 (ih j 0))) h₀
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rw [Equiv.swap_self]; exact realizes_id C _
      | succ j => exact hz j
    | succ i =>
      cases b using Fin.cases with
      | zero => rw [Equiv.swap_comm]; exact hz i
      | succ j => exact realizes_succ C i j (ih i j)

lemma realizes_all {n : ℕ} (σ : Equiv.Perm (Fin n)) : Realizes C σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact realizes_id C n
  | swap_mul _ i j _ ih => exact realizes_mul C (realizes_swap C i j) ih

end Realization

/-- Separate the successive layers of a chain using maps from and to
two fixed finite biproducts. -/
lemma chain_tests {C : Type*} [Category* C] [Abelian C] (X : C)
    (p : LTSeries (Subobject X)) :
    ∃ (A B : C) (v : Fin p.length → (A ⟶ X)) (q : Fin p.length → (X ⟶ B)),
      (∀ i, v i ≫ q i ≠ 0) ∧ (∀ i j, i < j → v i ≫ q j = 0) := by
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  let S := fun j : Fin p.length => (p j.succ : C)
  let Q := fun j : Fin p.length => cokernel (p j.castSucc).arrow
  let v := fun j : Fin p.length => biproduct.π S j ≫ (p j.succ).arrow
  let q := fun j : Fin p.length => cokernel.π (p j.castSucc).arrow ≫ biproduct.ι Q j
  refine ⟨⨁ S, ⨁ Q, v, q, ?_, ?_⟩
  · intro j h
    have hz : (p j.succ).arrow ≫ cokernel.π (p j.castSucc).arrow = 0 := by
      have he := congrArg (fun f => biproduct.ι S j ≫ f ≫ biproduct.π Q j) h
      simpa only [v, q, Q, Category.assoc, biproduct.ι_π_self, Category.comp_id,
        biproduct.ι_π_self_assoc, zero_comp, comp_zero] using he
    exact (p.strictMono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)).not_ge
      (Subobject.le_of_comm (Abelian.monoLift (p j.castSucc).arrow _ hz)
        (Abelian.monoLift_comp _ _ hz))
  · intro i j h
    have he : p i.succ ≤ p j.castSucc := p.strictMono.monotone (show i.val + 1 ≤ j.val from h)
    have hz : (p i.succ).arrow ≫ cokernel.π (p j.castSucc).arrow = 0 := by
      rw [← Subobject.ofLE_arrow he, Category.assoc, cokernel.condition, comp_zero]
    dsimp only [v, q]
    rw [Category.assoc, ← Category.assoc (p i.succ).arrow, hz, zero_comp, comp_zero]

lemma perm_lt_at {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : σ ≠ τ) :
    ∃ i, σ i < τ i := by
  by_contra! hn
  have hi : ∃ i, τ i < σ i := by
    by_contra! he
    exact h (Equiv.ext fun j => le_antisymm (he j) (hn j))
  obtain ⟨i, hi⟩ := hi
  have he : ∑ j, (τ j).val < ∑ j, (σ j).val :=
    Finset.sum_lt_sum (fun j _ => hn j) ⟨i, Finset.mem_univ _, hi⟩
  rw [Equiv.sum_comp τ Fin.val, Equiv.sum_comp σ Fin.val] at he
  exact (lt_irrefl _ he)

lemma iso_adjacent {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) (n j : ℕ) : IsIso (adjacent X n j) := by
  induction n generalizing j with
  | zero => exact inferInstanceAs (IsIso (𝟙 (𝟙_ C)))
  | succ n ih =>
    cases n with
    | zero => exact inferInstanceAs (IsIso (𝟙 (tensorPower X 1)))
    | succ n =>
      cases j with
      | zero =>
        change IsIso (lastSwap (tensorPower X n) X)
        unfold lastSwap
        infer_instance
      | succ j =>
        change IsIso (adjacent X (n+1) j ▷ X)
        have := ih j
        infer_instance

lemma iso_word {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) (n : ℕ) (w : List ℕ) : IsIso (wordMap X n w) := by
  induction w with
  | nil => exact inferInstanceAs (IsIso (𝟙 (tensorPower X n)))
  | cons j w ih =>
    have := iso_adjacent X n j
    rw [wordMap]
    infer_instance

/-- A family separated by a common input and individual output tests is independent. -/
lemma independent_tests {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {I : Type*} [Fintype I] {A X B : C}
    (v : A ⟶ X) (f : I → (X ⟶ X)) (q : I → (X ⟶ B))
    (diag : ∀ i, v ≫ f i ≫ q i ≠ 0)
    (off : ∀ i j, i ≠ j → v ≫ f i ≫ q j = 0) :
    LinearIndependent k f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun g => v ≫ g ≫ q j) hc
  simp only [Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul,
    zero_comp, comp_zero] at h
  rw [Finset.sum_eq_single j] at h
  · exact (smul_eq_zero.mp h).resolve_right (diag j)
  · intro i _ hij
    rw [off i j hij, smul_zero]
  · simp

/-- A strictly increasing chain of length m separates m! permutation
operators. The diagonal test pairs matching layers. Any other permutation
puts some layer strictly below its test, killing the whole tensor product. -/
lemma factorial_independent {k : Type u} [Field k] (C : PretannakianCat k)
    (X : C.carrier) (p : LTSeries (Subobject X)) :
    ∃ w : Fin (p.length.factorial) → List ℕ,
      LinearIndependent k (fun j => wordMap X p.length (w j)) := by
  obtain ⟨A, B, v, q, diag, off⟩ := chain_tests X p
  let n := p.length
  let σ : Fin n.factorial ≃ Equiv.Perm (Fin n) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
  choose w hw using fun j => realizes_all C.carrier (σ j)
  refine ⟨w, independent_tests (pack v) _ (fun j => pack (q ∘ σ j)) ?_ ?_⟩
  · intro j
    rw [← Category.assoc, hw, Category.assoc, pack_comp]
    intro he
    have := iso_word A n (w j)
    apply pack_nonzero C (fun i => v (σ j i) ≫ q (σ j i)) (fun i => diag _)
    apply (cancel_epi (wordMap A n (w j))).mp
    rw [comp_zero]
    exact he
  · intro i j hij
    obtain ⟨a, ha⟩ := perm_lt_at (σ.injective.ne hij)
    rw [← Category.assoc, hw, Category.assoc, pack_comp,
      pack_zero _ a (off _ _ ha), comp_zero]

/-! ## From factorial independence to an exponential upper bound -/

lemma factorial_gt_exp (b : ℕ) (hb : 0 < b) :
    b ^ (2 * b ^ 2) < (2 * b ^ 2).factorial := by
  rw [pow_mul, two_mul, ← Nat.factorial_mul_ascFactorial]
  have h := Nat.pow_lt_pow_left (Nat.lt_succ_self (b ^ 2))
    (ne_of_gt (pow_pos hb 2))
  exact lt_of_lt_of_le h ((Nat.pow_succ_le_ascFactorial _ _).trans
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))

lemma unit_length {k : Type u} [Field k] (C : PretannakianCat k) :
    Order.height (⊤ : Subobject (𝟙_ C.carrier)) = 1 := by
  have := (simple_iff_subobject_isSimpleOrder _).mp (simple_unit C)
  apply WithBot.coe_injective
  rw [Order.height_top_eq_krullDim, Order.krullDim_of_isSimpleOrder]
  rfl

lemma power_add_iso {C : Type*} [Category* C] [MonoidalCategory C] (X : C) (a b : ℕ) :
    Nonempty (tensorPower X a ⊗ tensorPower X b ≅ tensorPower X (a + b)) := by
  induction b with
  | zero => exact ⟨ρ_ _⟩
  | succ b ih =>
    exact ⟨(α_ (tensorPower X a) (tensorPower X b) X).symm ≪≫ (ih.some ⊗ᵢ Iso.refl X)⟩

lemma power_mul_iso {C : Type*} [Category* C] [MonoidalCategory C] (X : C) (a b : ℕ) :
    Nonempty (tensorPower (tensorPower X a) b ≅ tensorPower X (a * b)) := by
  induction b with
  | zero => rw [Nat.mul_zero]; exact ⟨Iso.refl _⟩
  | succ b ih =>
    rw [Nat.mul_succ]
    exact ⟨(ih.some ⊗ᵢ Iso.refl _) ≪≫ (power_add_iso X (a * b) a).some⟩

/-- Convert a bound on words into a numerical length bound. -/
lemma length_of_word_bound {k : Type u} [Field k] (C : PretannakianCat k)
    (X : C.carrier) (b : ℕ) (hb : 0 < b)
    (hw : ∀ (n m : ℕ) (w : Fin m → List ℕ),
      LinearIndependent k (fun j => wordMap X n (w j)) → m ≤ b ^ n) :
    Order.height (⊤ : Subobject X) ≤ (↑(2 * b ^ 2 : ℕ) : ℕ∞) := by
  by_contra! hn
  obtain ⟨p, _, he⟩ := Order.exists_series_of_le_height (⊤ : Subobject X) hn.le
  obtain ⟨w, hw'⟩ := factorial_independent C X p
  have h := hw _ _ w hw'
  rw [he] at h
  exact (factorial_gt_exp b hb).not_ge h

/-- A bound on maps to the unit suffices for growth of any quotient.
For each object Y use just one presentation as a subquotient of F(X). -/
theorem growth_quotient_of_unit {k : Type u} [Field k] {C D : PretannakianCat k}
    (F : TensorFunctor C D) (hF : F.IsSurjective) (hC : UnitGrowth C) :
    ModerateGrowth D := by
  intro Y
  obtain ⟨X, Z, i, p, hi, hp⟩ := hF Y
  obtain ⟨b, hb⟩ := end_growth hC X
  refine ⟨2 * (b+1)^2, fun n => ?_⟩
  by_cases hz : n = 0
  · subst n
    rw [pow_zero, Nat.cast_one]
    exact (unit_length D).le
  have hw : ∀ (r m : ℕ) (w : Fin m → List ℕ),
      LinearIndependent k (fun j => wordMap (tensorPower Y n) r (w j)) →
      m ≤ ((b+1)^n)^r := by
    intro r m w h
    have := powerMap_mono i n
    have := powerMap_epi p n
    let j := powerMap i n ≫ (powerComparison F.functor X n).hom
    have hl := word_independent_source F j (powerMap p n) r m w h
    obtain ⟨e⟩ := power_mul_iso X n r
    let v := fun a => wordMap (tensorPower X n) r (w a)
    have ht := independent_mono e.hom v (fun a => e.inv ≫ v a ≫ e.hom)
      (fun a => by rw [Iso.hom_inv_id_assoc]) hl
    rw [← pow_mul]
    exact (hb (n * r) m _ ht).trans (Nat.pow_le_pow_left (Nat.le_succ b) _)
  refine (length_of_word_bound D _ _ (pow_pos (Nat.succ_pos b) n) hw).trans ?_
  apply Nat.cast_le.mpr
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  exact Nat.mul_le_mul_right _ (by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n from Nat.pos_of_ne_zero hz)))


/-- For a whole category, testing only the multiplicities of the unit
in the heads of tensor powers is equivalent to measuring their full lengths. -/
theorem moderate_iff_unit {k : Type u} [Field k] (C : PretannakianCat k) :
    ModerateGrowth C ↔ UnitGrowth C := by
  refine ⟨unit_growth, ?_⟩
  let I : TensorFunctor C C := { functor := 𝟭 C.carrier }
  exact growth_quotient_of_unit I
    (fun X => ⟨X, X, 𝟙 X, 𝟙 X, inferInstanceAs (Mono (𝟙 X)), inferInstance⟩)

/-- Moderate growth descends along a surjective tensor functor. -/
theorem growth_quotient {k : Type u} [Field k] {C D : PretannakianCat k}
    (F : TensorFunctor C D) (hF : F.IsSurjective) (hC : ModerateGrowth C) :
    ModerateGrowth D :=
  growth_quotient_of_unit F hF (unit_growth hC)

/-! ## How sparse a growth estimate suffices?

A collection of triangular tests gives a lower bound for length. Taking
tensor products makes these bounds multiply, which allows gaps in the
sequence of exponents at which one checks moderate growth. -/

/-- Intersect successively with the kernels of the tests in reverse order. -/
lemma test_length {C : Type*} [Category* C] [Abelian C] {X A B : C} {m : ℕ}
    (v : Fin m → (A ⟶ X)) (q : Fin m → (X ⟶ B))
    (d : ∀ i, v i ≫ q i ≠ 0) (o : ∀ i j, i < j → v i ≫ q j = 0) :
    (m : ℕ∞) ≤ Order.height (⊤ : Subobject X) := by
  suffices aux : ∀ s : ℕ, s ≤ m → ∀ P : Subobject X,
      (∀ i : Fin m, i.val < s → imageSubobject (v i) ≤ P) →
      (s : ℕ∞) ≤ Order.height P from aux m le_rfl ⊤ (fun _ _ => le_top)
  intro s
  induction s with
  | zero => intro _ _ _; simp
  | succ s ih =>
    intro hs P hp
    let j : Fin m := ⟨s, hs⟩
    let K := kernelSubobject (q j)
    have hl : P ⊓ K < P := by
      refine lt_of_le_not_ge inf_le_left (fun he => d j ?_)
      have h : imageSubobject (v j) ≤ K := (hp j (Nat.lt_succ_self s)).trans (he.trans inf_le_right)
      have hz : (imageSubobject (v j)).arrow ≫ q j = 0 := by
        rw [← Subobject.ofLE_arrow h, Category.assoc, kernelSubobject_arrow_comp, comp_zero]
      simpa using congrArg (fun f => factorThruImageSubobject (v j) ≫ f) hz
    rw [Nat.cast_succ]
    refine le_trans (add_le_add_left ?_ _) (Order.height_add_one_le hl)
    apply ih (Nat.le_of_succ_le hs)
    intro i hi
    have hf := kernelSubobject_factors (q j) (v i) (o i j hi)
    exact le_inf (hp i (Nat.lt_succ_of_lt hi))
      (imageSubobject_le _ _ (Subobject.factorThru_arrow _ _ hf))

/-- The lexicographic product of two triangular families is triangular. -/
lemma length_mul_le {k : Type u} [Field k] (C : PretannakianCat k)
    (X Y : C.carrier) {a b : ℕ}
    (ha : (a : ℕ∞) ≤ Order.height (⊤ : Subobject X))
    (hb : (b : ℕ∞) ≤ Order.height (⊤ : Subobject Y)) :
    (↑(a * b) : ℕ∞) ≤ Order.height (⊤ : Subobject (X ⊗ Y)) := by
  obtain ⟨p, _, h⟩ := Order.exists_series_of_le_height (⊤ : Subobject X) ha
  obtain ⟨r, _, g⟩ := Order.exists_series_of_le_height (⊤ : Subobject Y) hb
  subst a b
  obtain ⟨A, B, v, q, d, o⟩ := chain_tests X p
  obtain ⟨U, V, w, t, e, z⟩ := chain_tests Y r
  refine test_length (fun i => v i.divNat ⊗ₘ w i.modNat)
    (fun i => q i.divNat ⊗ₘ t i.modNat) ?_ ?_
  · intro i
    rw [tensorHom_comp_tensorHom]
    exact tensor_ne_zero C (d _) (e _)
  · intro i j hij
    rw [tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_def]
    have hle : i.divNat ≤ j.divNat := Nat.div_le_div_right hij.le
    rcases lt_or_eq_of_le hle with hl | he
    · rw [o _ _ hl, MonoidalPreadditive.zero_whiskerRight, zero_comp]
    · have hm : i.modNat < j.modNat := by
        have hq : i.val / r.length = j.val / r.length := congrArg Fin.val he
        have hi := Nat.div_add_mod i.val r.length
        have hj := Nat.div_add_mod j.val r.length
        rw [hq] at hi
        change i.val % r.length < j.val % r.length
        omega
      rw [z _ _ hm, MonoidalPreadditive.whiskerLeft_zero, comp_zero]

/-- A discrete Bernoulli inequality that absorbs the last incomplete block. -/
lemma gap_power (a q : ℕ) (ha : 0 < a) (hq : a * a < q) :
    a ^ (q + 1) < (a + 1) ^ q := by
  have aux : ∀ r : ℕ, (a + r) * a ^ r ≤ a * (a + 1) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ, ← Nat.mul_assoc a]
      refine le_trans ?_ (Nat.mul_le_mul_right (a + 1) ih)
      calc
        _ = ((a + r) * a + a) * a ^ r := by ring
        _ ≤ ((a + r) * a + (a + r)) * a ^ r :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_add_right _ _) _)
        _ = _ := by ring
  apply (Nat.mul_lt_mul_left ha).mp
  refine lt_of_lt_of_le ?_ (aux q)
  rw [pow_succ', ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (hq.trans_le (Nat.le_add_left _ _)) (pow_pos ha _)

lemma positive_length {k : Type u} [Field k] (C : PretannakianCat k)
    (X : C.carrier) (hx : ¬ IsZero X) :
    (↑(1 : ℕ) : ℕ∞) ≤ Order.height (⊤ : Subobject X) := by
  refine test_length (fun _ => 𝟙 X) (fun _ => 𝟙 X) ?_ ?_
  · intro i
    rw [Category.id_comp]
    exact (IsZero.iff_id_eq_zero _).not.mp hx
  · intro i j hij
    omega

lemma length_power_lower {k : Type u} [Field k] (C : PretannakianCat k)
    (X : C.carrier) {m : ℕ} (hm : (m : ℕ∞) ≤ Order.height (⊤ : Subobject X)) (n : ℕ) :
    (↑(m ^ n) : ℕ∞) ≤ Order.height (⊤ : Subobject (tensorPower X n)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact positive_length C _ (nonzero_unit C)
  | succ n ih =>
    rw [pow_succ]
    exact length_mul_le C _ _ ih hm

/-- A lower bound at degree n propagates to all degrees s in blocks of size n. -/
lemma length_blocks {k : Type u} [Field k] (C : PretannakianCat k)
    (X : C.carrier) (hx : ¬ IsZero X) (n m s : ℕ)
    (hm : (m : ℕ∞) ≤ Order.height (⊤ : Subobject (tensorPower X n))) :
    (↑(m ^ (s / n)) : ℕ∞) ≤ Order.height (⊤ : Subobject (tensorPower X s)) := by
  have h := length_power_lower C _ hm (s / n)
  have g := length_power_lower C X (positive_length C X hx) (s % n)
  rw [one_pow] at g
  obtain ⟨e⟩ := power_mul_iso X n (s / n)
  obtain ⟨f⟩ := power_add_iso X (n * (s / n)) (s % n)
  have hi := (length_mul_le C _ _ (h.trans (length_le_mono e.hom)) g).trans
    (length_le_mono f.hom)
  rwa [Nat.mul_one, Nat.div_add_mod] at hi

/-- The same positive base works at every degree, even if it is only
known to give an upper bound at an unbounded set of degrees. -/
theorem sparse_length_bound {k : Type u} [Field k] (C : PretannakianCat k)
    (X : C.carrier) (b : ℕ) (hb : 0 < b)
    (h : ∀ N : ℕ, ∃ s ≥ N,
      Order.height (⊤ : Subobject (tensorPower X s)) ≤ (↑(b ^ s) : ℕ∞)) (n : ℕ) :
    Order.height (⊤ : Subobject (tensorPower X n)) ≤ (↑(b ^ n) : ℕ∞) := by
  cases n with
  | zero =>
    rw [pow_zero, Nat.cast_one]
    exact (unit_length C).le
  | succ n =>
    by_cases hx : IsZero X
    · have hz : IsZero (tensorPower X (n + 1)) := (tensorLeft (tensorPower X n)).map_isZero hx
      rw [Order.height_le_iff]
      intro p _
      obtain ⟨A, B, v, q, d, _⟩ := chain_tests _ p
      by_cases hp : 0 < p.length
      · exact (d ⟨0, hp⟩ (by rw [hz.eq_of_tgt (v ⟨0, hp⟩) 0, zero_comp])).elim
      · simp [Nat.eq_zero_of_not_pos hp]
    let a := b ^ (n + 1)
    have ha : 0 < a := pow_pos hb _
    obtain ⟨s, hs, hlen⟩ := h ((a * a + 1) * (n + 1))
    have hq : a * a < s / (n + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr hs
    by_contra! hl
    have lower : (↑(a+1) : ℕ∞) ≤ Order.height (⊤ : Subobject (tensorPower X (n + 1))) := by
      rw [Nat.cast_succ]
      exact ENat.natCast_add_one_le_iff.mpr hl
    have hu : (a + 1) ^ (s / (n + 1)) ≤ b ^ s :=
      Nat.cast_le.mp ((length_blocks C X hx _ _ s lower).trans hlen)
    have hs' : s ≤ (n + 1) * (s / (n + 1) + 1) := by
      rw [Nat.mul_comm, Nat.succ_mul]
      exact (Nat.lt_div_mul_add (Nat.succ_pos n)).le
    apply (gap_power _ _ ha hq).not_ge
    exact hu.trans (by rw [show a = b ^ (n + 1) from rfl, ← pow_mul]
                       exact Nat.pow_le_pow_right hb hs')

theorem moderate_iff_sparse {k : Type u} [Field k] (C : PretannakianCat k) :
    ModerateGrowth C ↔ ∀ X : C.carrier, ∃ b : ℕ, 0 < b ∧ ∀ N : ℕ, ∃ s ≥ N,
      Order.height (⊤ : Subobject (tensorPower X s)) ≤ (↑(b ^ s) : ℕ∞) := by
  constructor
  · intro hg X
    obtain ⟨b, hb⟩ := hg X
    exact ⟨b+1, Nat.succ_pos _, fun N => ⟨N, le_rfl, (hb N).trans
      (Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.le_succ b) _))⟩⟩
  · intro hg X
    obtain ⟨b, hb, h⟩ := hg X
    exact ⟨b, sparse_length_bound C X b hb h⟩

/-! ## Four subproblems

H1 and H2 are inputs. The proofs of H3 and H4 below are unconditional.
H1 is the growth formulation of Conjecture C in Coulembier–Etingof–Ostrik.
H2 isolates the common target and its uniqueness property. -/

/-- Every incompressible category has moderate growth. -/
def H1 : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (D : PretannakianCat k),
    Incompressible D → ModerateGrowth D

/-- The moderate-growth categories have a common subterminal recipient. -/
def H2 : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k], ∃ E : PretannakianCat k,
    Subterminal E ∧ ∀ B : PretannakianCat k, ModerateGrowth B → Nonempty (TensorFunctor B E)

/-- Transfer moderate growth across any span whose second leg is surjective. -/
def H3 : Prop :=
  ∀ (k : Type u) [Field k] (D A B : PretannakianCat k), ModerateGrowth D →
    TensorFunctor A D → ∀ P : TensorFunctor A B, P.IsSurjective → ModerateGrowth B

/-- Descent in a square having an embedding on the right.
Agreement on objects up to isomorphism suffices. -/
def H4 : Prop :=
  ∀ (k : Type u) [Field k] (A B D E : PretannakianCat k) (J : TensorFunctor D E),
    J.IsInjective → ∀ P : TensorFunctor A B, P.IsSurjective →
    ∀ (F : TensorFunctor A D) (K : TensorFunctor B E),
    (∀ X, Nonempty (K.functor.obj (P.functor.obj X) ≅ J.functor.obj (F.functor.obj X))) →
    Nonempty (TensorFunctor B D)

theorem proof_H3 : H3.{u} := by
  intro k _ D A B hD F P hP
  exact growth_quotient P hP (growth_of_functor F hD)

theorem proof_H4 : H4.{u} := by
  intro k _ A B D E J hJ P hP F K h
  exact descend_quotient J hJ P hP F K h

/-- The reduction works object by object. The recipient itself need not
be assumed to have moderate growth or the Bezrukavnikov property. -/
theorem moderate_case {k : Type u} [Field k] {D E : PretannakianCat k}
    (hD : Incompressible D) (hg : ModerateGrowth D) (hs : Subterminal E)
    (he : ∀ B : PretannakianCat k, ModerateGrowth B → Nonempty (TensorFunctor B E))
    (transfer : H3.{u}) (descend : H4.{u}) : Subterminal D ∧ Bezrukavnikov D := by
  obtain ⟨J⟩ := he D hg
  have hJ := hD E J
  have := hJ.1
  have := hJ.2.1
  refine ⟨subterminal_of_embedding J hs, ?_⟩
  intro A B P hP F
  obtain ⟨K⟩ := he B (transfer k D A B hg F P hP)
  let F' : TensorFunctor A E := { functor := F.functor ⋙ J.functor }
  let K' : TensorFunctor A E := { functor := P.functor ⋙ K.functor }
  obtain ⟨e, _⟩ := hs A K' F'
  exact descend k A B D E J hJ P hP F K (fun X => ⟨e.app X⟩)

/-- All four subproblems together imply the original statement. -/
theorem reduction : H1.{u} → H2.{u} → H3.{u} → H4.{u} → Conjecture.{u} := by
  intro h1 h2 h3 h4 k _ _ D hD
  obtain ⟨E, hs, he⟩ := h2 k
  exact moderate_case hD (h1 k D hD) hs he h3 h4

/-- The conditional result after discharging the two categorical subproblems. -/
theorem main_of_growth (h1 : H1.{u}) (h2 : H2.{u}) : Conjecture.{u} :=
  reduction h1 h2 proof_H3 proof_H4

/-- To obtain H2, uniqueness need only be proved for sources of moderate
growth, provided that the recipient itself has moderate growth. -/
theorem H2_of_unique_fibres
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k],
      ∃ E : PretannakianCat k, ModerateGrowth E ∧
      ∀ B : PretannakianCat k, ModerateGrowth B →
        Nonempty (TensorFunctor B E) ∧ ∀ F G : TensorFunctor B E,
          ∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) :
    H2.{u} := by
  intro k _ _
  obtain ⟨E, hg, hf⟩ := h k
  exact ⟨E, fun A F G => (hf A (growth_of_functor F hg)).2 F G,
    fun B hb => (hf B hb).1⟩

/-! ## An equivalent formulation without growth assumptions

The two conditions below speak only of diagrams of tensor functors.
The joint recipient does not have to make a square commute.
-/

/-- Any two arrows into an incompressible category become monoidally
isomorphic after postcomposing with some tensor functor. -/
def Equalization : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (D A : PretannakianCat k),
    Incompressible D → ∀ F G : TensorFunctor A D,
    ∃ (E : PretannakianCat k) (J : TensorFunctor D E)
      (e : F.functor ⋙ J.functor ≅ G.functor ⋙ J.functor), NatTrans.IsMonoidal e.hom

/-- Given A → D with D incompressible and a quotient A → B,
the categories D and B admit maps to some common incompressible E. -/
def JointRecipient : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (D A B : PretannakianCat k),
    Incompressible D → TensorFunctor A D → ∀ P : TensorFunctor A B, P.IsSurjective →
    ∃ E : PretannakianCat k, Incompressible E ∧
      Nonempty (TensorFunctor D E) ∧ Nonempty (TensorFunctor B E)

lemma uniqueness_of_equalization (he : Equalization.{u})
    {k : Type u} [Field k] [IsAlgClosed k] (D : PretannakianCat k)
    (hD : Incompressible D) : Subterminal D := by
  intro A F G
  obtain ⟨E, J, e, h⟩ := he k D A hD F G
  have := (hD E J).1
  have := (hD E J).2.1
  exact reflect_iso F G J e h

/-- This reduction is reversible. In the reverse direction equalization
is applied at both D and the chosen common target E. -/
theorem conjecture_iff_diagrams :
    Conjecture.{u} ↔ Equalization.{u} ∧ JointRecipient.{u} := by
  constructor
  · intro h
    constructor
    · intro k _ _ D A hD F G
      obtain ⟨e, he⟩ := (h k D hD).1 A F G
      let I : TensorFunctor D D := { functor := 𝟭 D.carrier }
      refine ⟨D, I, Functor.isoWhiskerRight e I.functor, ?_⟩
      exact NatTrans.IsMonoidal.whiskerRight e.hom
    · intro k _ _ D A B hD F P hP
      exact ⟨D, hD, ⟨{ functor := 𝟭 D.carrier }⟩, (h k D hD).2 A B P hP F⟩
  · rintro ⟨he, hj⟩ k _ _ D hD
    refine ⟨uniqueness_of_equalization he D hD, ?_⟩
    intro A B P hP F
    obtain ⟨E, hE, ⟨J⟩, ⟨K⟩⟩ := hj k D A B hD F P hP
    let G : TensorFunctor A E := { functor := P.functor ⋙ K.functor }
    let H : TensorFunctor A E := { functor := F.functor ⋙ J.functor }
    obtain ⟨e, _⟩ := uniqueness_of_equalization he E hE A G H
    exact descend_quotient J (hD E J) P hP F K (fun X => ⟨e.app X⟩)

/-! ## A local alternative to a universal recipient

It suffices to join just two categories at a time and to equalize
parallel functors. Here the common recipient is allowed to depend on
the pair and the equalization is allowed to change it again. -/

/-- Any two moderate-growth categories have a common moderate-growth target. -/
def PairTargets (k : Type u) [Field k] : Prop :=
  ∀ D B : PretannakianCat k, ModerateGrowth D → ModerateGrowth B →
    ∃ E : PretannakianCat k, ModerateGrowth E ∧
      Nonempty (TensorFunctor D E) ∧ Nonempty (TensorFunctor B E)

/-- Parallel arrows to a moderate-growth target can be equalized
up to monoidal natural isomorphism. -/
def Coequalizable (k : Type u) [Field k] : Prop :=
  ∀ D A : PretannakianCat k, ModerateGrowth D → ∀ F G : TensorFunctor A D,
    ∃ (E : PretannakianCat k) (J : TensorFunctor D E)
      (e : F.functor ⋙ J.functor ≅ G.functor ⋙ J.functor), NatTrans.IsMonoidal e.hom

/-- Local version of the moderate-growth result. No incompressibility or
subterminality of the chosen intermediate targets is required. -/
theorem local_moderate_case {k : Type u} [Field k]
    (joins : PairTargets k) (eqs : Coequalizable k)
    (D : PretannakianCat k) (hg : ModerateGrowth D) (hD : Incompressible D) :
    Subterminal D ∧ Bezrukavnikov D := by
  constructor
  · intro A F G
    obtain ⟨E, J, e, he⟩ := eqs D A hg F G
    have := (hD E J).1
    have := (hD E J).2.1
    exact reflect_iso F G J e he
  · intro A B P hP F
    obtain ⟨E, hE, ⟨J⟩, ⟨K⟩⟩ := joins D B hg (proof_H3 k D A B hg F P hP)
    let U : TensorFunctor A E := { functor := P.functor ⋙ K.functor }
    let V : TensorFunctor A E := { functor := F.functor ⋙ J.functor }
    obtain ⟨W, L, e, _⟩ := eqs E A hE U V
    let R : TensorFunctor D W := { functor := J.functor ⋙ L.functor }
    let S : TensorFunctor B W := { functor := K.functor ⋙ L.functor }
    exact descend_quotient R (hD W R) P hP F S (fun X => ⟨e.app X⟩)

/-- If moderate-growth categories map to incompressible ones of moderate
growth, this gives a two-way characterization of the moderate case. -/
theorem moderate_iff_coequalizable {k : Type u} [Field k]
    (joins : PairTargets k)
    (reach : ∀ D : PretannakianCat k, ModerateGrowth D →
      ∃ E : PretannakianCat k, ModerateGrowth E ∧ Incompressible E ∧
        Nonempty (TensorFunctor D E)) :
    (∀ D : PretannakianCat k, ModerateGrowth D → Incompressible D →
      Subterminal D ∧ Bezrukavnikov D) ↔ Coequalizable k := by
  refine ⟨?_, local_moderate_case joins⟩
  intro h D A hg F G
  obtain ⟨E, hE, hi, ⟨J⟩⟩ := reach D hg
  exact ⟨E, J, (h E hE hi).1 A { functor := F.functor ⋙ J.functor }
    { functor := G.functor ⋙ J.functor }⟩

/-- A second conditional proof. The growth test may be arbitrarily sparse. -/
theorem main_of_sparse_local
    (growth : ∀ (k : Type u) [Field k] [IsAlgClosed k] (D : PretannakianCat k),
      Incompressible D → ∀ X : D.carrier, ∃ b : ℕ, 0 < b ∧ ∀ N : ℕ, ∃ s ≥ N,
        Order.height (⊤ : Subobject (tensorPower X s)) ≤ (↑(b ^ s) : ℕ∞))
    (pairs : ∀ (k : Type u) [Field k] [IsAlgClosed k], PairTargets k)
    (equalize : ∀ (k : Type u) [Field k] [IsAlgClosed k], Coequalizable k) :
    Conjecture.{u} := by
  intro k _ _ D hD
  exact local_moderate_case (pairs k) (equalize k) D
    ((moderate_iff_sparse D).mpr (growth k D hD)) hD

end OMA.S_arxiv_2306_09745

/-!
# モノイダル自然同型の有限判定

代数閉体上の任意の2つのテンソル関手 F, G について、モノイダル自然同型が
存在することと、任意の有限個の対象上で自然性・単位・テンソル積の条件を
同時に解けることが同値である（`iso_iff_finite`）。

さらに有限方程式の係数を Type 0 の代数閉体から移し、イデアルに 1 が属するかで
障害を記述できる（`iso_iff_no_obstruction`）。元の圏や体を小さく置き換える仮定は用いない。

さらに、各対象 M で、単位から M への射、M の自己準同型、M ⊗ M から M への射を
保つ同型が1つずつ存在すれば十分である（`iso_iff_at_object`）。対象間の整合性は仮定しない。
`iso_iff_object_proper` はこの1対象判定を小さい体上のイデアルの条件に置き換える。

この節の H1, H2, H3 はすべて宇宙変数のない命題で、ここで証明する。
`original_iff` は元の予想を RealizedProper と JointRecipient の連言に帰着する。
この二条件は宇宙変数を持ち、未解決である。
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open OMA.S_arxiv_2306_09745
open CategoryTheory.Functor.LaxMonoidal

namespace OMA.S_arxiv_2306_09745.FiberTests

universe u v w


/-- A polynomial test over fields in the bottom universe. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ) (p : ℕ → MvPolynomial (Fin d) K)
    (x : ℕ → Fin d → K),
    (∀ i j : ℕ, i < j → MvPolynomial.eval (x j) (p i) = 0) →
    ∃ i, MvPolynomial.eval (x i) (p i) = 0

/-- A countable list of scalars is contained in the image of a field in Type 0.
Only the list is represented, irrespective of the size of the ambient field. -/
lemma field_for_scalars {K : Type u} [Field K] {S : Set K} (hS : S.Countable) :
    ∃ (L : Type) (_ : Field L) (f : L →+* K), S ⊆ Set.range f := by
  obtain ⟨a, ha⟩ := (hS.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom K) a
  let R := MvPolynomial ℕ ℤ ⧸ RingHom.ker φ
  have : IsDomain R := Function.Injective.isDomain _ φ.kerLift_injective
  let L := FractionRing R
  let f : L →+* K := IsFractionRing.lift (K := L) φ.kerLift_injective
  refine ⟨L, inferInstance, f, ?_⟩
  intro b hb
  obtain ⟨i, rfl⟩ := show b ∈ Set.range a by rw [← ha]; exact Set.mem_insert_of_mem _ hb
  refine ⟨algebraMap R L (Ideal.Quotient.mk (RingHom.ker φ) (MvPolynomial.X i)), ?_⟩
  dsimp only [f]
  rw [IsFractionRing.lift_algebraMap, RingHom.kerLift_mk]
  exact MvPolynomial.eval₂Hom_X' _ _ _

/-- An infinite triangular obstruction over any field would already exist
over a field in the bottom universe. -/
theorem reflect_tests (h : H1) {K : Type u} [Field K] (d : ℕ)
    (p : ℕ → MvPolynomial (Fin d) K) (x : ℕ → Fin d → K)
    (ht : ∀ i j : ℕ, i < j → MvPolynomial.eval (x j) (p i) = 0) :
    ∃ i, MvPolynomial.eval (x i) (p i) = 0 := by
  let A := ⋃ i, ((p i).coeffs : Set K)
  let B := ⋃ i, Set.range (x i)
  have ha : A.Countable := Set.countable_iUnion fun i => (p i).coeffs.countable_toSet
  have hb : B.Countable := Set.countable_iUnion fun i => Set.countable_range _
  obtain ⟨L, inst, f, hf⟩ := field_for_scalars (ha.union hb)
  have hp : ∀ i, p i ∈ Set.range (MvPolynomial.map (σ := Fin d) f) := by
    intro i
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    exact fun _ hw => hf (Or.inl (Set.mem_iUnion.mpr ⟨i, hw⟩))
  have hx : ∀ i j, ∃ a : L, f a = x i j :=
    fun i j => hf (Or.inr (Set.mem_iUnion.mpr ⟨i, j, rfl⟩))
  choose q hq using hp
  choose y hy using hx
  have ev (i j : ℕ) :
      f (MvPolynomial.eval (y j) (q i)) = MvPolynomial.eval (x j) (p i) := by
    rw [MvPolynomial.map_eval, hq, show (⇑f ∘ y j) = x j from funext (hy j)]
  obtain ⟨i, hi⟩ := h L d q y (fun i j hij => f.injective (by rw [ev, ht i j hij, map_zero]))
  exact ⟨i, by rw [← ev, hi, map_zero]⟩

/-- A directed family of nonempty sets, each separated from every
outside point by some polynomial in fixed coordinates, has a common point.
Neither the field nor the index type needs to be small. -/
theorem directed_intersection (h : H1) {K : Type u} [Field K] {I : Type v}
    [Nonempty I] {X : Type w} (U : I → Set X)
    (hne : ∀ i, (U i).Nonempty)
    (hd : ∀ i j, ∃ t, U t ⊆ U i ∧ U t ⊆ U j)
    (d : ℕ) (z : X → Fin d → K)
    (sep : ∀ i a, a ∉ U i → ∃ p : MvPolynomial (Fin d) K,
      MvPolynomial.eval (z a) p ≠ 0 ∧ ∀ b ∈ U i, MvPolynomial.eval (z b) p = 0) :
    ∃ a, ∀ i, a ∈ U i := by
  classical
  by_contra! bad
  choose x hx using hne
  have step : ∀ i, ∃ j, U j ⊆ U i ∧ ∃ p : MvPolynomial (Fin d) K,
      MvPolynomial.eval (z (x i)) p ≠ 0 ∧ ∀ b ∈ U j, MvPolynomial.eval (z b) p = 0 := by
    intro i
    obtain ⟨t, ht⟩ := bad (x i)
    obtain ⟨j, hji, hjt⟩ := hd i t
    obtain ⟨p, hp, hv⟩ := sep t _ ht
    exact ⟨j, hji, p, hp, fun b hb => hv b (hjt hb)⟩
  choose next hn using step
  choose p hp hv using fun i => (hn i).2
  let f : ℕ → I := Nat.rec (Classical.arbitrary I) (fun _ j => next j)
  have mono : Antitone (U ∘ f) := antitone_nat_of_succ_le fun n => (hn (f n)).1
  obtain ⟨n, he⟩ := reflect_tests h d (p ∘ f) (fun i => z (x (f i)))
    (fun i j hij => hv (f i) _ (mono (show i + 1 ≤ j from hij) (hx (f j))))
  exact hp (f n) he

section Patching

variable {I : Type v} {V : I → Type w}

/-- Assignments on the whole index set are used only as storage. The
predicate tests a finite set of coordinates at a time. -/
def Fits (f : ∀ i, V i) (t : Set (Sigma V)) : Prop :=
  ∀ e ∈ t, f e.1 = e.2

def projected (L : Set I → (∀ i, V i) → Prop) (i : I)
    (s : Set I) (t : Set (Sigma V)) : Set (V i) :=
  {a | ∃ f, L s f ∧ Fits f t ∧ f i = a}

/-- Fixing finitely many values and imposing finitely many equations
gives a relatively algebraic locus at any one coordinate. -/
def Separated (K : Type u) [Field K] (L : Set I → (∀ i, V i) → Prop) : Prop :=
  ∀ i, ∃ (d : ℕ) (z : V i → Fin d → K),
    ∀ (s : Set I), s.Finite → ∀ (t : Set (Sigma V)), t.Finite →
    ∀ a ∉ projected L i s t, ∃ p : MvPolynomial (Fin d) K,
      MvPolynomial.eval (z a) p ≠ 0 ∧
      ∀ b ∈ projected L i s t, MvPolynomial.eval (z b) p = 0

lemma one_more (h : H1) {K : Type u} [Field K]
    {L : Set I → (∀ i, V i) → Prop}
    (mono : ∀ s t : Set I, s ⊆ t → ∀ f, L t f → L s f)
    (alg : Separated K L) (m : Set (Sigma V))
    (good : ∀ s : Set I, s.Finite → ∀ t ⊆ m, t.Finite → ∃ f, L s f ∧ Fits f t)
    (i : I) :
    ∃ a, ∀ s : Set I, s.Finite → ∀ t ⊆ m, t.Finite → a ∈ projected L i s t := by
  classical
  let J := {s : Set I // s.Finite} × {t : Set (Sigma V) // t ⊆ m ∧ t.Finite}
  have : Nonempty J := ⟨⟨⟨∅, Set.finite_empty⟩, ⟨∅, Set.empty_subset _, Set.finite_empty⟩⟩⟩
  let U := fun j : J => projected L i j.1.1 j.2.1
  have ne : ∀ j, (U j).Nonempty := by
    intro j
    obtain ⟨f, hf, ht⟩ := good j.1.1 j.1.2 j.2.1 j.2.2.1 j.2.2.2
    exact ⟨f i, f, hf, ht, rfl⟩
  have hd : ∀ j r, ∃ b, U b ⊆ U j ∧ U b ⊆ U r := by
    intro j r
    refine ⟨(⟨j.1.1 ∪ r.1.1, j.1.2.union r.1.2⟩,
      ⟨j.2.1 ∪ r.2.1, Set.union_subset j.2.2.1 r.2.2.1, j.2.2.2.union r.2.2.2⟩), ?_, ?_⟩
    · rintro a ⟨f, hf, ht, he⟩
      exact ⟨f, mono _ _ Set.subset_union_left f hf, fun e h' => ht e (Or.inl h'), he⟩
    · rintro a ⟨f, hf, ht, he⟩
      exact ⟨f, mono _ _ Set.subset_union_right f hf, fun e h' => ht e (Or.inr h'), he⟩
  obtain ⟨d, z, hz⟩ := alg i
  obtain ⟨a, ha⟩ := directed_intersection h U ne hd d z
    (fun j => hz j.1.1 j.1.2 j.2.1 j.2.2.2)
  exact ⟨a, fun s hs t sub ht => ha (⟨s, hs⟩, ⟨t, sub, ht⟩)⟩

lemma chain_covers {A : Type*} {c : Set (Set A)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (t : Set A) (ht : t.Finite)
    (hs : t ⊆ ⋃₀ c) : ∃ r ∈ c, t ⊆ r := by
  induction t, ht using Set.Finite.induction_on with
  | empty =>
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, hr, Set.empty_subset _⟩
  | @insert a t _ _ ih =>
    obtain ⟨s, hsc, ha⟩ := Set.mem_sUnion.mp (hs (Set.mem_insert a t))
    obtain ⟨r, hrc, hr⟩ := ih ((Set.subset_insert _ _).trans hs)
    obtain ⟨b, hbc, hsb, hrb⟩ := hc.directedOn s hsc r hrc
    exact ⟨b, hbc, Set.insert_subset (hsb ha) (hr.trans hrb)⟩

/-- Local algebraic conditions glue over an index set of any cardinality.
Prescribed values are retained only while every finite test stays solvable. -/
theorem patch (h : H1) {K : Type u} [Field K]
    {L : Set I → (∀ i, V i) → Prop}
    (mono : ∀ s t : Set I, s ⊆ t → ∀ f, L t f → L s f)
    (loc : ∀ s f g, L s f → (∀ i ∈ s, f i = g i) → L s g)
    (alg : Separated K L)
    (fin : ∀ s : Set I, s.Finite → ∃ f, L s f) :
    ∃ f, ∀ s : Set I, s.Finite → L s f := by
  classical
  let good : Set (Set (Sigma V)) := {m | ∀ s : Set I, s.Finite →
    ∀ t ⊆ m, t.Finite → ∃ f, L s f ∧ Fits f t}
  have h0 : ∅ ∈ good := by
    intro s hs t ht _
    obtain ⟨f, hf⟩ := fin s hs
    exact ⟨f, hf, fun e he => (ht he).elim⟩
  have step : ∀ c ⊆ good, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ b ∈ good, ∀ r ∈ c, r ⊆ b := by
    intro c sub hc hn
    refine ⟨⋃₀ c, ?_, fun r hr => Set.subset_sUnion_of_mem hr⟩
    intro s hs t ht ht'
    obtain ⟨b, hb, htb⟩ := chain_covers hc hn t ht' ht
    exact sub hb s hs t htb ht'
  obtain ⟨m, _, hm⟩ := zorn_subset_nonempty good step ∅ h0
  have total : ∀ i, ∃ a : V i, Sigma.mk i a ∈ m := by
    intro i
    obtain ⟨a, ha⟩ := one_more h mono alg m hm.1 i
    let e := Sigma.mk i a
    have hex : insert e m ∈ good := by
      intro s hs t sub ht
      obtain ⟨f, hf, hu, he⟩ := ha s hs (t ∩ m) Set.inter_subset_right (ht.inter_of_left _)
      refine ⟨f, hf, ?_⟩
      intro x hx
      rcases sub hx with rfl | hxm
      · exact he
      · exact hu x ⟨hx, hxm⟩
    exact ⟨a, hm.2 hex (Set.subset_insert e m) (Set.mem_insert e m)⟩
  choose f hf using total
  refine ⟨f, ?_⟩
  intro s hs
  let j : I → Sigma V := fun i => ⟨i, f i⟩
  have hj : j '' s ⊆ m := by
    rintro _ ⟨i, _, rfl⟩
    exact hf i
  obtain ⟨g, hg, hu⟩ := hm.1 s hs _ hj (hs.image j)
  exact loc s g f hg (fun i hi => hu (j i) ⟨i, hi, rfl⟩)

end Patching

section Isomorphisms

variable {k : Type u} [Field k] {A D : PretannakianCat k}
    (F G : TensorFunctor A D)

/-- The equations that can be checked on a given set of objects.
No closure of the set under tensor products is required. -/
def Tests (s : Set A.carrier) (e : ∀ X, F.functor.obj X ≅ G.functor.obj X) : Prop :=
  (∀ X ∈ s, ∀ Y ∈ s, ∀ f : X ⟶ Y,
    F.functor.map f ≫ (e Y).hom = (e X).hom ≫ G.functor.map f) ∧
  ((𝟙_ A.carrier) ∈ s → ε F.functor ≫ (e (𝟙_ A.carrier)).hom = ε G.functor) ∧
  (∀ X ∈ s, ∀ Y ∈ s, X ⊗ Y ∈ s →
    μ F.functor X Y ≫ (e (X ⊗ Y)).hom =
      ((e X).hom ⊗ₘ (e Y).hom) ≫ μ G.functor X Y)

lemma tests_mono (s t : Set A.carrier) (hst : s ⊆ t) (e)
    (h : Tests F G t e) : Tests F G s e :=
  ⟨fun X hx Y hy => h.1 X (hst hx) Y (hst hy), fun hu => h.2.1 (hst hu),
    fun X hx Y hy hxy => h.2.2 X (hst hx) Y (hst hy) (hst hxy)⟩

lemma tests_local (s : Set A.carrier) (e f) (h : Tests F G s e)
    (he : ∀ X ∈ s, e X = f X) : Tests F G s f := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hx Y hy g
    rw [← he X hx, ← he Y hy]
    exact h.1 X hx Y hy g
  · intro hu
    rw [← he _ hu]
    exact h.2.1 hu
  · intro X hx Y hy hxy
    rw [← he _ hxy, ← he X hx, ← he Y hy]
    exact h.2.2 X hx Y hy hxy

/-- Under the one-coordinate separation condition, testing arbitrarily
large finite diagrams is equivalent to existence of a global isomorphism. -/
theorem iso_iff_tests (h : H1) (ha : Separated k (Tests F G)) :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∀ s : Set A.carrier, s.Finite → ∃ e, Tests F G s e := by
  constructor
  · rintro ⟨e, he⟩ s _
    exact ⟨e.app, fun _ _ _ _ f => e.hom.naturality f, fun _ => he.unit,
      fun X _ Y _ _ => he.tensor X Y⟩
  · intro hf
    obtain ⟨e, he⟩ := patch h (tests_mono F G) (tests_local F G) ha hf
    have hn : ∀ {X Y : A.carrier} (f : X ⟶ Y),
        F.functor.map f ≫ (e Y).hom = (e X).hom ≫ G.functor.map f :=
      fun {X Y} f => (he {X, Y} (by simp)).1 X (by simp) Y (by simp) f
    refine ⟨NatIso.ofComponents e hn, ⟨?_, ?_⟩⟩
    · exact (he {𝟙_ A.carrier} (by simp)).2.1 (by simp)
    · intro X Y
      exact (he {X, Y, X ⊗ Y} (by simp)).2.2 X (by simp) Y (by simp) (by simp)

end Isomorphisms

section Cosets

variable {k : Type u} [Field k] {A D : PretannakianCat k}
    (F G : TensorFunctor A D)

/-- Ternary composition does not require a choice of origin for a set
of isomorphisms. -/
def joinIso {C : Type*} [Category* C] {X Y : C} (a b c : X ≅ Y) : X ≅ Y :=
  a ≪≫ b.symm ≪≫ c

lemma tests_join (s : Set A.carrier) (a b c)
    (ha : Tests F G s a) (hb : Tests F G s b) (hc : Tests F G s c) :
    Tests F G s (fun X => joinIso (a X) (b X) (c X)) := by
  have hn (X : A.carrier) (hx : X ∈ s) (Y : A.carrier) (hy : Y ∈ s) (f : X ⟶ Y) :
      G.functor.map f ≫ (b Y).inv = (b X).inv ≫ F.functor.map f := by
    apply (cancel_epi (b X).hom).mp
    rw [← Category.assoc, ← hb.1 X hx Y hy, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro X hx Y hy f
    simp only [joinIso, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, ha.1 X hx Y hy, Category.assoc, ← Category.assoc (G.functor.map f),
      hn X hx Y hy, Category.assoc, hc.1 X hx Y hy, Category.assoc, Category.assoc]
  · intro h
    simp only [joinIso, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, ha.2.1 h, ← hb.2.1 h, Category.assoc, Iso.hom_inv_id_assoc,
      hc.2.1 h, hb.2.1 h]
  · intro X hx Y hy hxy
    have hi : μ G.functor X Y ≫ (b (X ⊗ Y)).inv =
        ((b X).inv ⊗ₘ (b Y).inv) ≫ μ F.functor X Y := by
      apply (cancel_epi ((b X).hom ⊗ₘ (b Y).hom)).mp
      rw [← Category.assoc, ← hb.2.2 X hx Y hy hxy, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
        tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id]
      simp
    simp only [joinIso, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, ha.2.2 X hx Y hy hxy, Category.assoc,
      ← Category.assoc (μ G.functor X Y), hi, Category.assoc, hc.2.2 X hx Y hy hxy,
      ← Category.assoc, ← Category.assoc, ← Category.assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.assoc]

lemma projected_join (X : A.carrier) (s t)
    (a b c : F.functor.obj X ≅ G.functor.obj X)
    (ha : a ∈ projected (Tests F G) X s t)
    (hb : b ∈ projected (Tests F G) X s t)
    (hc : c ∈ projected (Tests F G) X s t) :
    joinIso a b c ∈ projected (Tests F G) X s t := by
  obtain ⟨f, hf, hf', rfl⟩ := ha
  obtain ⟨g, hg, hg', rfl⟩ := hb
  obtain ⟨l, hl, hl', rfl⟩ := hc
  refine ⟨_, tests_join F G s f g l hf hg hl, ?_, rfl⟩
  intro e he
  dsimp only
  rw [hf' e he, hg' e he, hl' e he]
  ext
  simp [joinIso]

lemma projected_coset (X : A.carrier) (s t)
    (a b c : F.functor.obj X ≅ G.functor.obj X)
    (hb : b ∈ projected (Tests F G) X s t)
    (hc : c ∈ projected (Tests F G) X s t) :
    joinIso a b c ∈ projected (Tests F G) X s t ↔ a ∈ projected (Tests F G) X s t := by
  refine ⟨fun h => ?_, fun h => projected_join F G X s t a b c h hb hc⟩
  have he : joinIso (joinIso a b c) c b = a := by ext; simp [joinIso]
  exact he ▸ projected_join F G X s t _ _ _ h hc hb

end Cosets

/-- Two-stage separation of finite supports. The first test is made at one
fixed allowed support. If it fails, one of the forbidden supports can
itself be separated from every allowed support. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Set (Finset (Fin n))), R.Nonempty →
    ∃ r ∈ R, ∀ B : Set (Finset (Fin n)), Disjoint R B →
      (∃ J ⊆ r, ∀ b ∈ B, ¬ J ⊆ b) ∨
      (∃ b ∈ B, ∃ J ⊆ b, ∀ s ∈ R, ¬ J ⊆ s)

section Support

variable {K : Type u} [Field K] {V : Type v} {d : ℕ}

/-- Membership can be read from finitely many zero/nonzero tests. -/
def BySigns (z : V → Fin d → K) (S : Set V) : Prop :=
  ∃ (n : ℕ) (p : Fin n → MvPolynomial (Fin d) K),
    ∀ a b, (∀ i, MvPolynomial.eval (z a) (p i) ≠ 0 ↔
      MvPolynomial.eval (z b) (p i) ≠ 0) → (a ∈ S ↔ b ∈ S)

/-- Both slots of the translated test can be evaluated by polynomials
on the original coordinates. -/
def Translates (z : V → Fin d → K) (t : V → V → V → V) : Prop :=
  ∀ (p : MvPolynomial (Fin d) K) (b c : V),
    (∃ q : MvPolynomial (Fin d) K, ∀ x,
      MvPolynomial.eval (z x) q = MvPolynomial.eval (z (t x b c)) p) ∧
    (∃ q : MvPolynomial (Fin d) K, ∀ x,
      MvPolynomial.eval (z x) q = MvPolynomial.eval (z (t b x c)) p)

/-- A constructible coset is cut out by equations. One product of tests
suffices to separate an exterior point, after an appropriate translation. -/
theorem separate_coset (h : H2) (z : V → Fin d → K) (t : V → V → V → V)
    (tr : Translates z t) (diag : ∀ a c, t a a c = c)
    (S : Set V) (sg : BySigns z S)
    (coset : ∀ x, ∀ b ∈ S, ∀ c ∈ S, t x b c ∈ S ↔ x ∈ S)
    (a : V) (ha : a ∉ S) :
    ∃ p : MvPolynomial (Fin d) K, MvPolynomial.eval (z a) p ≠ 0 ∧
      ∀ b ∈ S, MvPolynomial.eval (z b) p = 0 := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨n, p, hp⟩ := sg
    let r := fun x => Finset.univ.filter (fun i => MvPolynomial.eval (z x) (p i) ≠ 0)
    have mem (x : V) (i : Fin n) :
        i ∈ r x ↔ MvPolynomial.eval (z x) (p i) ≠ 0 := by simp [r]
    have prod (x : V) (J : Finset (Fin n)) :
        MvPolynomial.eval (z x) (∏ i ∈ J, p i) ≠ 0 ↔ J ⊆ r x := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      exact ⟨fun h' i hi => (mem x i).mpr (h' i hi), fun h' i hi => (mem x i).mp (h' hi)⟩
    obtain ⟨_, ⟨c, hc, rfl⟩, hh⟩ := h n (r '' S) (hs.image r)
    let B := (fun b => r (t a b c)) '' S
    have hd : Disjoint (r '' S) B := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨b, hb, he⟩
      change r (t a b c) = r x at he
      apply ha
      apply (coset a b hb c hc).mp
      exact (hp _ x (fun i => by rw [← mem, ← mem, he])).mpr hx
    rcases hh B hd with ⟨J, hj, hn⟩ | ⟨_, ⟨b, hb, rfl⟩, J, hj, hn⟩
    · obtain ⟨q, hq⟩ := (tr (∏ i ∈ J, p i) a c).2
      refine ⟨q, by rw [hq, diag]; exact (prod c J).mpr hj, ?_⟩
      intro b hb
      rw [hq]
      exact not_ne_iff.mp (fun he => hn _ ⟨b, hb, rfl⟩ ((prod _ J).mp he))
    · obtain ⟨q, hq⟩ := (tr (∏ i ∈ J, p i) b c).1
      refine ⟨q, by rw [hq]; exact (prod _ J).mpr hj, ?_⟩
      intro x hx
      rw [hq]
      exact not_ne_iff.mp (fun he =>
        hn _ ⟨_, (coset x b hb c hc).mpr hx, rfl⟩ ((prod _ J).mp he))
  · exact ⟨1, by simp, fun b hb => (hs ⟨b, hb⟩).elim⟩

end Support

/-- The constructibility input uses finite sign tests, not equations
for a closed set. A missing value is separated by translating these tests. -/
def FiniteCharts {k : Type u} [Field k] {A D : PretannakianCat k}
    (F G : TensorFunctor A D) : Prop :=
  ∀ X : A.carrier, ∃ (d : ℕ) (z : (F.functor.obj X ≅ G.functor.obj X) → Fin d → k),
    Translates z joinIso ∧
    ∀ s : Set A.carrier, s.Finite →
      ∀ t : Set (Σ Y, F.functor.obj Y ≅ G.functor.obj Y), t.Finite →
        BySigns z (projected (Tests F G) X s t)

theorem finite_criterion (h₁ : H1) (h₂ : H2)
    {k : Type u} [Field k] {A D : PretannakianCat k}
    (F G : TensorFunctor A D) (ha : FiniteCharts F G) :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∀ s : Set A.carrier, s.Finite → ∃ e, Tests F G s e := by
  apply iso_iff_tests F G h₁
  intro X
  obtain ⟨d, z, ht, hz⟩ := ha X
  refine ⟨d, z, ?_⟩
  intro s hs t ht'
  apply separate_coset h₂ z joinIso ht _ _ (hz s hs t ht')
  · exact fun a b hb c hc => projected_coset F G X s t a b c hb hc
  · intro a c
    ext
    simp [joinIso]

/-- Increasing spans of the initial polynomials cannot be strictly increasing
forever, by the Hilbert basis theorem. -/
theorem proof_H1 : H1 := by
  intro K _ d p x h
  classical
  let J : ℕ → Ideal (MvPolynomial (Fin d) K) :=
    fun n => Ideal.span (p '' Set.Iio n)
  have hw : WellFoundedGT (Ideal (MvPolynomial (Fin d) K)) :=
    ⟨IsNoetherian.wf (inferInstance : IsNoetherianRing (MvPolynomial (Fin d) K))⟩
  by_contra! hn
  apply not_strictMono_of_wellFoundedGT J
  intro i j hij
  refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio hij.le))) ?_
  intro hji
  have hker : J i ≤ RingHom.ker (MvPolynomial.eval (x i)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    exact h r i hr
  exact hn i (hker (hji (Ideal.subset_span ⟨i, hij, rfl⟩)))

theorem proof_H2 : H2 := by
  intro n R hn
  classical
  obtain ⟨r, hr, hmax⟩ := wellFounded_gt.has_min R hn
  refine ⟨r, hr, ?_⟩
  intro B hB
  by_cases h : ∃ b ∈ B, r ⊆ b
  · obtain ⟨b, hb, h₁⟩ := h
    refine Or.inr ⟨b, hb, b, Finset.Subset.refl _, ?_⟩
    intro s hs h₂
    have h₂' : s ⊆ r := by
      by_contra hn'
      exact hmax s hs (lt_of_le_not_ge (h₁.trans h₂) hn')
    have : r = b := Finset.Subset.antisymm h₁ (h₂.trans h₂')
    exact Set.disjoint_left.mp hB hr (this.symm ▸ hb)
  · exact Or.inl ⟨r, Finset.Subset.refl _, fun b hb h' => h ⟨b, hb, h'⟩⟩

section Affine

open MvPolynomial
variable {K : Type u} [Field K] {V : Type v} {d n : ℕ}

lemma at_point (x : Fin d → K) (p : MvPolynomial (Fin d) K) :
    p ∈ (pointToPoint (k := K) x).asIdeal ↔ MvPolynomial.eval x p = 0 := by
  change p ∈ vanishingIdeal K {x} ↔ _
  rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval]

/-- A constructible subset of an affine spectrum is determined by
membership of a finite set of polynomials in the varying prime ideal. -/
lemma finite_observers {R : Type*} [CommRing R]
    (S : Set (PrimeSpectrum R)) (h : Topology.IsConstructible S) :
    ∃ t : Set R, t.Finite ∧ ∀ x y : PrimeSpectrum R,
      (∀ r ∈ t, r ∈ x.asIdeal ↔ r ∈ y.asIdeal) → (x ∈ S ↔ y ∈ S) := by
  induction S, h using Topology.IsConstructible.induction_of_isTopologicalBasis
      (fun r : R => (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)))
      PrimeSpectrum.isTopologicalBasis_basic_opens PrimeSpectrum.isCompact_basicOpen with
  | sdiff i s hs =>
    refine ⟨insert i s, hs.insert _, ?_⟩
    intro x y he
    simp only [Set.mem_sdiff, Set.mem_iUnion, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    refine and_congr (not_congr (he _ (Set.mem_insert i s))) (not_congr ?_)
    constructor
    · rintro ⟨j, hj, h'⟩
      exact ⟨j, hj, mt (he j (Set.mem_insert_of_mem _ hj)).mpr h'⟩
    · rintro ⟨j, hj, h'⟩
      exact ⟨j, hj, mt (he j (Set.mem_insert_of_mem _ hj)).mp h'⟩
  | union _ _ _ _ ha hb =>
    obtain ⟨a, fa, ha⟩ := ha
    obtain ⟨b, fb, hb⟩ := hb
    exact ⟨a ∪ b, fa.union fb, fun x y hxy =>
      or_congr (ha x y (fun r hr => hxy r (Or.inl hr))) (hb x y (fun r hr => hxy r (Or.inr hr)))⟩

lemma signs_of_spec (z : V → Fin d → K) (S : Set V)
    (U : Set (PrimeSpectrum (MvPolynomial (Fin d) K))) (hu : Topology.IsConstructible U)
    (e : ∀ a, a ∈ S ↔ pointToPoint (k := K) (z a) ∈ U) :
    BySigns z S := by
  classical
  obtain ⟨t, ft, ht⟩ := finite_observers U hu
  let := ft.fintype
  let j := Fintype.equivFin t
  refine ⟨Fintype.card t, fun i => (j.symm i).val, ?_⟩
  intro a b h
  rw [e, e]
  apply ht
  intro p hp
  rw [at_point, at_point]
  simpa using not_congr (h (j ⟨p, hp⟩))

/-- Pass from Chevalley's theorem on spectra back to field-valued points.
A prime lying above a rational point can be enlarged to a maximal ideal:
its contraction is unchanged as the original contraction is maximal. -/
lemma signs_of_image [IsAlgClosed K] (z : V → Fin d → K) (S : Set V)
    (P : Set (MvPolynomial (Fin n) K)) (f : (Fin n → K) → Fin d → K)
    (q : Fin d → MvPolynomial (Fin n) K)
    (fq : ∀ x i, MvPolynomial.eval x (q i) = f x i)
    (hs : ∀ a, a ∈ S ↔ ∃ x, (∀ p ∈ P, MvPolynomial.eval x p = 0) ∧ f x = z a) :
    BySigns z S := by
  let φ := (MvPolynomial.aeval (R := K) q).toRingHom
  have hft : φ.FiniteType := by
    have hf : φ.comp (algebraMap K (MvPolynomial (Fin d) K)) =
        algebraMap K (MvPolynomial (Fin n) K) := RingHom.ext (fun a => (MvPolynomial.aeval (R := K) q).commutes a)
    exact RingHom.FiniteType.of_comp_finiteType (g := φ) (f := algebraMap K _)
      (by rw [hf]; exact RingHom.finiteType_algebraMap.mpr inferInstance)
  have hp := RingHom.FinitePresentation.of_finiteType.mp hft
  have hc : Topology.IsConstructible (PrimeSpectrum.zeroLocus P) := by
    have h := (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus P).isOpen_compl
    simpa using h.compl
  have hev (x : Fin n → K) (p : MvPolynomial (Fin d) K) :
      MvPolynomial.eval x (φ p) = MvPolynomial.eval (f x) p := by
    have e : (MvPolynomial.aeval x).comp (MvPolynomial.aeval (R := K) q) = MvPolynomial.aeval (f x) := by
      ext i
      simp only [AlgHom.comp_apply, aeval_X, aeval_eq_eval, fq]
    simpa only [AlgHom.comp_apply, aeval_eq_eval, φ, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] using DFunLike.congr_fun e p
  apply signs_of_spec z S _ (PrimeSpectrum.isConstructible_comap_image hp hc)
  intro a
  rw [hs]
  constructor
  · rintro ⟨x, hx, hfx⟩
    refine ⟨pointToPoint (k := K) x, ?_, ?_⟩
    · exact (PrimeSpectrum.mem_zeroLocus _ _).mpr fun p h => (at_point x p).mpr (hx p h)
    · ext p
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, at_point, at_point, hev, hfx]
  · rintro ⟨y, hy, ey⟩
    obtain ⟨M, hM, hym⟩ := Ideal.exists_le_maximal y.asIdeal y.isPrime.ne_top
    obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
    have hle : vanishingIdeal K {z a} ≤ Ideal.comap φ (vanishingIdeal K {x}) := by
      change (pointToPoint (k := K) (z a)).asIdeal ≤ _
      rw [← ey, PrimeSpectrum.comap_asIdeal]
      exact Ideal.comap_mono hym
    refine ⟨x, fun p h => (at_point x p).mp (hym ((PrimeSpectrum.mem_zeroLocus _ _).mp hy h)), ?_⟩
    funext i
    let p := MvPolynomial.X i - MvPolynomial.C (z a i)
    have he := (at_point x (φ p)).mp (hle ((at_point (z a) p).mpr (by simp [p])))
    rw [hev] at he
    simpa [p, sub_eq_zero] using he

end Affine

section Coordinates

variable {K : Type u} [Field K] {n : ℕ}
variable {U : Type*} [AddCommGroup U] [Module K U]
    {V : Type*} [AddCommGroup V] [Module K V]
    {W : Type*} [AddCommGroup W] [Module K W]

/-- Polynomiality checked by all linear functionals. -/
def Poly (f : (Fin n → K) → U) : Prop :=
  ∀ l : U →ₗ[K] K, ∃ p : MvPolynomial (Fin n) K,
    ∀ x, MvPolynomial.eval x p = l (f x)

lemma Poly.const (u : U) : Poly (fun _ : Fin n → K => u) :=
  fun l => ⟨MvPolynomial.C (l u), by simp⟩

lemma Poly.linear (f : (Fin n → K) →ₗ[K] U) : Poly (fun x => f x) := by
  intro l
  let b := Pi.basisFun K (Fin n)
  refine ⟨∑ i, MvPolynomial.X i * MvPolynomial.C (l (f (b i))), ?_⟩
  intro x
  have he := congrArg (fun y => l (f y)) (b.sum_repr x)
  simpa [b] using he

lemma Poly.post {f : (Fin n → K) → U} (h : Poly f) (l : U →ₗ[K] V) :
    Poly (fun x => l (f x)) := fun p => h (p.comp l)

lemma Poly.bilin [Module.Finite K U] {f : (Fin n → K) → U}
    {g : (Fin n → K) → V} (hf : Poly f) (hg : Poly g) (B : U →ₗ[K] V →ₗ[K] W) :
    Poly (fun x => B (f x) (g x)) := by
  intro l
  let b := Module.finBasis K U
  choose p hp using fun i => hf (b.coord i)
  choose q hq using fun i => hg (l.comp (B (b i)))
  refine ⟨∑ i, p i * q i, ?_⟩
  intro x
  have he := congrArg (fun y => l (B y (g x))) (b.sum_repr (f x))
  simp only [map_sum, map_mul, hp, hq, LinearMap.comp_apply, Module.Basis.coord_apply]
  simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using he

/-- An arbitrary conjunction of polynomial equations. -/
def Equations (p : (Fin n → K) → Prop) : Prop :=
  ∀ x, ¬p x → ∃ r : MvPolynomial (Fin n) K, MvPolynomial.eval x r ≠ 0 ∧
    ∀ y, p y → MvPolynomial.eval y r = 0

lemma Equations.eq [Module.Finite K U] {f g : (Fin n → K) → U}
    (hf : Poly f) (hg : Poly g) : Equations (fun x => f x = g x) := by
  intro x hx
  let b := Module.finBasis K U
  obtain ⟨i, hi⟩ := not_forall.mp (mt b.ext_elem_iff.mpr hx)
  obtain ⟨p, hp⟩ := hf (b.coord i)
  obtain ⟨q, hq⟩ := hg (b.coord i)
  exact ⟨p - q, by rw [map_sub, hp, hq]; exact sub_ne_zero.mpr hi,
    fun y he => by rw [map_sub, hp, hq, he, sub_self]⟩

lemma Equations.and {p q : (Fin n → K) → Prop} (hp : Equations p) (hq : Equations q) :
    Equations (fun x => p x ∧ q x) := by
  intro x hx
  by_cases h : p x
  · obtain ⟨r, hr, he⟩ := hq x (fun w => hx ⟨h, w⟩)
    exact ⟨r, hr, fun y hy => he y hy.2⟩
  · obtain ⟨r, hr, he⟩ := hp x h
    exact ⟨r, hr, fun y hy => he y hy.1⟩

lemma Equations.all {ι : Sort*} {p : ι → (Fin n → K) → Prop}
    (h : ∀ i, Equations (p i)) : Equations (fun x => ∀ i, p i x) := by
  intro x hx
  obtain ⟨i, hi⟩ := not_forall.mp hx
  obtain ⟨r, hr, he⟩ := h i x hi
  exact ⟨r, hr, fun y hy => he y (hy i)⟩

end Coordinates

section Tensors

variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {X Y Z W : C} {n : ℕ}

def tensorBilin (k : Type u) [Field k] [Linear k C] [MonoidalLinear k C]
    (X Y Z W : C) : (X ⟶ Y) →ₗ[k] (Z ⟶ W) →ₗ[k] (X ⊗ Z ⟶ Y ⊗ W) where
  toFun f := {
    toFun := fun g => f ⊗ₘ g
    map_add' := fun g h => by
      rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.comp_add, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
    map_smul' := fun r g => by
      rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
        Linear.comp_smul, MonoidalCategory.tensorHom_def]; rfl }
  map_add' f g := by
    ext h
    change (f + g) ⊗ₘ h = f ⊗ₘ h + g ⊗ₘ h
    rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  map_smul' r f := by
    ext h
    change (r • f) ⊗ₘ h = r • (f ⊗ₘ h)
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, MonoidalCategory.tensorHom_def]

lemma Poly.tensor [Module.Finite k (X ⟶ Y)]
    {f : (Fin n → k) → (X ⟶ Y)} {g : (Fin n → k) → (Z ⟶ W)}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a ⊗ₘ g a) :=
  hf.bilin hg (tensorBilin k X Y Z W)

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
lemma Poly.compHom [Module.Finite k (X ⟶ Y)]
    {f : (Fin n → k) → (X ⟶ Y)} {g : (Fin n → k) → (Y ⟶ Z)}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a ≫ g a) :=
  hf.bilin hg (Linear.comp X Y Z)

end Tensors

section Data

variable {k : Type u} [Field k] {A D : PretannakianCat k}
    (F G : TensorFunctor A D)
    [∀ X Y : D.carrier, Module.Finite k (X ⟶ Y)]

/-- Store the two directions independently so that invertibility is also
given by equations. -/
abbrev Arrows (X : A.carrier) :=
  (F.functor.obj X ⟶ G.functor.obj X) × (G.functor.obj X ⟶ F.functor.obj X)

def Laws (r s : Set A.carrier)
    (t : Set (Σ X, F.functor.obj X ≅ G.functor.obj X))
    (v : ∀ X, Arrows F G X) : Prop :=
  (∀ X ∈ r, (v X).1 ≫ (v X).2 = 𝟙 _ ∧ (v X).2 ≫ (v X).1 = 𝟙 _) ∧
  (∀ e ∈ t, (v e.1).1 = e.2.hom) ∧
  (∀ X ∈ s, ∀ Y ∈ s, ∀ f : X ⟶ Y,
    F.functor.map f ≫ (v Y).1 = (v X).1 ≫ G.functor.map f) ∧
  ((𝟙_ A.carrier) ∈ s → ε F.functor ≫ (v (𝟙_ A.carrier)).1 = ε G.functor) ∧
  (∀ X ∈ s, ∀ Y ∈ s, X ⊗ Y ∈ s →
    μ F.functor X Y ≫ (v (X ⊗ Y)).1 =
      ((v X).1 ⊗ₘ (v Y).1) ≫ μ G.functor X Y)

set_option maxHeartbeats 800000 in
lemma laws_equations (r s : Set A.carrier) (t : Set (Σ X, F.functor.obj X ≅ G.functor.obj X))
    {n : ℕ} (v : (Fin n → k) → ∀ X, Arrows F G X)
    (hv : ∀ X, Poly (fun a => v a X)) :
    Equations (fun a => Laws F G r s t (v a)) := by
  have h (X) : Poly (fun a => (v a X).1) := (hv X).post (LinearMap.fst k _ _)
  have g (X) : Poly (fun a => (v a X).2) := (hv X).post (LinearMap.snd k _ _)
  unfold Laws
  refine Equations.and (Equations.all ?_) (Equations.and (Equations.all ?_)
    (Equations.and (Equations.all ?_) (Equations.and (Equations.all ?_) (Equations.all ?_))))
  · intro X
    refine Equations.all fun _ => ?_
    exact (Equations.eq ((h X).compHom (g X)) (Poly.const _)).and
      (Equations.eq ((g X).compHom (h X)) (Poly.const _))
  · intro e
    exact Equations.all (fun _ => Equations.eq (h e.1) (Poly.const _))
  · intro X
    refine Equations.all fun _ => Equations.all fun Y => Equations.all fun _ =>
      Equations.all fun f => ?_
    exact Equations.eq ((Poly.const (F.functor.map f)).compHom (h Y))
      ((h X).compHom (Poly.const (G.functor.map f)))
  · intro _
    exact Equations.eq ((Poly.const (ε F.functor)).compHom (h _)) (Poly.const _)
  · intro X
    refine Equations.all fun _ => Equations.all fun Y => Equations.all fun _ =>
      Equations.all fun _ => ?_
    exact Equations.eq ((Poly.const (μ F.functor X Y)).compHom (h _))
      (((h X).tensor (h Y)).compHom (Poly.const (μ G.functor X Y)))

set_option maxHeartbeats 1200000 in
lemma projected_signs [IsAlgClosed k] (e₀ : ∀ X, F.functor.obj X ≅ G.functor.obj X)
    (X : A.carrier) (s : Set A.carrier) (hs : s.Finite)
    (t : Set (Σ X, F.functor.obj X ≅ G.functor.obj X)) (ht : t.Finite)
    {d : ℕ} (b : Arrows F G X ≃ₗ[k] (Fin d → k)) :
    BySigns (fun a => b (a.hom, a.inv)) (projected (Tests F G) X s t) := by
  classical
  let J := insert X (s ∪ (Sigma.fst '' t))
  have hj : J.Finite := (hs.union (ht.image _)).insert X
  let := hj.fintype
  let V := ∀ i : J, Arrows F G i.val
  let n := Module.finrank k V
  let l : (Fin n → k) ≃ₗ[k] V := (Module.finBasis k V).equivFun.symm
  let v : (Fin n → k) → ∀ i, Arrows F G i := fun a i =>
    if hi : i ∈ J then l a ⟨i, hi⟩ else ((e₀ i).hom, (e₀ i).inv)
  have hv (i) : Poly (fun a => v a i) := by
    by_cases hi : i ∈ J
    · simp only [v, dif_pos hi]
      exact (Poly.linear l.toLinearMap).post (LinearMap.proj ⟨i, hi⟩)
    · simp only [v, dif_neg hi]
      exact Poly.const _
  let P := {p : MvPolynomial (Fin n) k | ∀ a, Laws F G Set.univ s t (v a) → MvPolynomial.eval a p = 0}
  have laws (a) : (∀ p ∈ P, MvPolynomial.eval a p = 0) ↔ Laws F G Set.univ s t (v a) := by
    refine ⟨fun hp => ?_, fun ha p h => h a ha⟩
    by_contra hn
    obtain ⟨p, hne, hz⟩ := laws_equations F G Set.univ s t v hv a hn
    exact hne (hp p hz)
  choose q hq using fun i => (hv X) ((LinearMap.proj i).comp b.toLinearMap)
  apply signs_of_image _ _ P (fun a => b (v a X)) q (fun a i => hq i a)
  intro e
  constructor
  · rintro ⟨g, hg, hp, rfl⟩
    let a := l.symm (fun i => ((g i.val).hom, (g i.val).inv))
    have he (i) (hi : i ∈ J) : v a i = ((g i).hom, (g i).inv) := by
      simp [v, hi, a]
    have hmem (i) (hi : i ∈ s) : i ∈ J := Set.mem_insert_of_mem _ (Or.inl hi)
    refine ⟨a, (laws a).mpr ?_, congrArg b (he X (Set.mem_insert _ _))⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i _
      by_cases h : i ∈ J
      · simp [he i h]
      · simp [v, h]
    · intro y hy
      rw [he y.1 (Set.mem_insert_of_mem _ (Or.inr ⟨y, hy, rfl⟩)), hp y hy]
    · intro i hi j hj' f
      rw [he i (hmem i hi), he j (hmem j hj')]
      exact hg.1 i hi j hj' f
    · intro hu
      rw [he _ (hmem _ hu)]
      exact hg.2.1 hu
    · intro i hi j hj' hij
      rw [he _ (hmem _ hij), he i (hmem i hi), he j (hmem j hj')]
      exact hg.2.2 i hi j hj' hij
  · rintro ⟨a, ha, he⟩
    have hw := (laws a).mp ha
    let g : ∀ i, F.functor.obj i ≅ G.functor.obj i :=
      fun i => ⟨(v a i).1, (v a i).2, (hw.1 i (Set.mem_univ i)).1, (hw.1 i (Set.mem_univ i)).2⟩
    refine ⟨g, hw.2.2, fun y hy => Iso.ext (hw.2.1 y hy), ?_⟩
    exact Iso.ext (congrArg Prod.fst (b.injective he))

end Data

lemma polynomial_pullback {K : Type u} [Field K] {d : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    (l : V ≃ₗ[K] (Fin d → K)) (T : V →ₗ[K] V) (p : MvPolynomial (Fin d) K) :
    ∃ q : MvPolynomial (Fin d) K, ∀ a : V,
      MvPolynomial.eval (l a) q = MvPolynomial.eval (l (T a)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨MvPolynomial.C r, by simp⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s + t, fun a => by rw [map_add, hs, ht, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨q, hq⟩ := (Poly.linear l.symm.toLinearMap)
      ((LinearMap.proj i).comp (l.toLinearMap.comp T))
    refine ⟨s * q, fun a => ?_⟩
    rw [map_mul, hs, hq, map_mul, MvPolynomial.eval_X]
    simp

lemma iso_translates {k : Type u} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (X Y : C) {d : ℕ}
    (l : ((X ⟶ Y) × (Y ⟶ X)) ≃ₗ[k] (Fin d → k)) :
    Translates (fun a : X ≅ Y => l (a.hom, a.inv)) joinIso := by
  intro p b c
  constructor
  · let T := (Linear.rightComp k X (b.inv ≫ c.hom)).prodMap
      (Linear.leftComp k X (c.inv ≫ b.hom))
    obtain ⟨q, hq⟩ := polynomial_pullback l T p
    refine ⟨q, fun a => ?_⟩
    rw [hq]
    rfl
  · let T := (((Linear.leftComp k Y b.hom).comp (Linear.rightComp k Y c.hom)).prodMap
      ((Linear.leftComp k X c.inv).comp (Linear.rightComp k X b.inv))).comp
        (LinearEquiv.prodComm k (X ⟶ Y) (Y ⟶ X)).toLinearMap
    obtain ⟨q, hq⟩ := polynomial_pullback l T p
    refine ⟨q, fun a => ?_⟩
    rw [hq]
    change MvPolynomial.eval (l (b.hom ≫ a.inv ≫ c.hom, c.inv ≫ a.hom ≫ b.inv)) p = _
    simp [joinIso]

section HomSpaces

variable {k : Type u} [Field k] (D : PretannakianCat k)

/-- Kernel descent using the artinian condition and simplicity of the unit. -/
lemma finite_to_unit (X : D.carrier) : Module.Finite k (X ⟶ 𝟙_ D.carrier) := by
  have := (D.isPretannakian.finiteLength X).1
  suffices aux : ∀ P : Subobject X, ∀ (Y : D.carrier) (i : Y ⟶ X) [Mono i],
      Subobject.mk i = P → Module.Finite k (Y ⟶ 𝟙_ D.carrier) by
    exact aux _ X (𝟙 X) rfl
  intro P
  induction P using (wellFounded_lt (α := Subobject X)).induction with
  | h P ih =>
    intro Y i hi hP
    by_cases hz : ∀ g : Y ⟶ 𝟙_ D.carrier, g = 0
    · have : Subsingleton (Y ⟶ 𝟙_ D.carrier) := ⟨fun a b => (hz a).trans (hz b).symm⟩
      exact Module.Finite.of_finite
    obtain ⟨f, hf⟩ := not_forall.mp hz
    have := simple_unit D
    have := epi_of_nonzero_to_simple hf
    have hl : Subobject.mk (kernel.ι f ≫ i) < P := by
      rw [← hP]
      exact Subobject.mk_lt_mk_of_comm _ rfl (kernel_not_iso_of_nonzero hf)
    have := ih _ hl _ (kernel.ι f ≫ i) rfl
    have : Module.Free k (Y ⟶ 𝟙_ D.carrier) := Module.Free.of_divisionRing k _
    have : Module.Projective k (Y ⟶ 𝟙_ D.carrier) := Module.Projective.of_free
    obtain ⟨l, hlf⟩ := Module.Projective.exists_dual_eq_one k hf
    let L := (Linear.leftComp k (𝟙_ D.carrier) (kernel.ι f)).prod l
    apply Module.Finite.of_injective L
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro g hg
    have he : kernel.ι f ≫ g = 0 := congrArg Prod.fst hg
    have hg' : l g = 0 := congrArg Prod.snd hg
    let t := Abelian.epiDesc f g he
    obtain ⟨r, hr⟩ := D.isPretannakian.endUnit_bijective.2 t
    change r • 𝟙 (𝟙_ D.carrier) = t at hr
    have hrg : r • f = g := by
      have h : f ≫ t = g := Abelian.comp_epiDesc _ _ _
      rwa [← hr, Linear.comp_smul, Category.comp_id] at h
    rw [← hrg, map_smul, hlf, smul_eq_mul, mul_one] at hg'
    rw [← hrg, hg', zero_smul]

lemma finite_hom (X Y : D.carrier) : Module.Finite k (X ⟶ Y) := by
  have := finite_to_unit D ((Yᘁ) ⊗ X)
  let t := (tensorLeftHomEquiv X Y (Yᘁ) (𝟙_ D.carrier)).symm
  let d := (tensorLeftHomEquiv Y Y (Yᘁ) (𝟙_ D.carrier)).symm (ρ_ Y).inv
  let L : (X ⟶ Y) →ₗ[k] ((Yᘁ) ⊗ X ⟶ 𝟙_ D.carrier) := {
    toFun := fun a => ((Yᘁ) ◁ a) ≫ d
    map_add' := fun _ _ => by rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
    map_smul' := fun _ _ => by rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]; rfl }
  apply Module.Finite.of_injective L
  intro a b hab
  apply (cancel_mono (ρ_ Y).inv).mp
  apply t.injective
  dsimp only [t]
  rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality]
  exact hab

end HomSpaces

/-- A finite diagram test for a monoidal natural isomorphism over an
algebraically closed field, without any size bound on the field. -/
theorem iso_iff_finite_aux (h₁ : H1) (h₂ : H2)
    {k : Type u} [Field k] [IsAlgClosed k] {A D : PretannakianCat k}
    (F G : TensorFunctor A D) :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∀ s : Set A.carrier, s.Finite → ∃ e, Tests F G s e := by
  classical
  constructor
  · rintro ⟨e, he⟩ s _
    exact ⟨e.app, fun _ _ _ _ f => e.hom.naturality f, fun _ => he.unit,
      fun X _ Y _ _ => he.tensor X Y⟩
  · intro hf
    obtain ⟨e₀, _⟩ := hf ∅ Set.finite_empty
    refine (finite_criterion h₁ h₂ F G ?_).mpr hf
    have : ∀ X Y : D.carrier, Module.Finite k (X ⟶ Y) := finite_hom D
    intro X
    let l := (Module.finBasis k (Arrows F G X)).equivFun
    exact ⟨_, _, iso_translates _ _ l,
      fun s hs t ht => projected_signs F G e₀ X s hs t ht l⟩

theorem iso_iff_finite {k : Type u} [Field k] [IsAlgClosed k]
    {A D : PretannakianCat k} (F G : TensorFunctor A D) :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∀ s : Set A.carrier, s.Finite → ∃ e, Tests F G s e :=
  iso_iff_finite_aux proof_H1 proof_H2 F G

/-- Noetherianity turns a polynomial predicate into finitely many
equations with the same solutions, simultaneously for every tuple. -/
theorem finite_equations {k : Type u} [Field k] {d : ℕ}
    {L : (Fin d → k) → Prop} (h : Equations L) :
    ∃ P : Finset (MvPolynomial (Fin d) k), ∀ x,
      (∀ p ∈ P, MvPolynomial.eval x p = 0) ↔ L x := by
  classical
  let S := {p : MvPolynomial (Fin d) k | ∀ x, L x → MvPolynomial.eval x p = 0}
  obtain ⟨P, hp⟩ := Ideal.fg_of_isNoetherianRing (Ideal.span S)
  change Ideal.span (P : Set (MvPolynomial (Fin d) k)) = Ideal.span S at hp
  refine ⟨P, fun x => ?_⟩
  have ht : (∀ p ∈ P, MvPolynomial.eval x p = 0) ↔
      Ideal.span (P : Set (MvPolynomial (Fin d) k)) ≤ RingHom.ker (MvPolynomial.eval x) :=
    by rw [Ideal.span_le]; exact ⟨fun H _ hp => H _ hp, fun H _ hp => H hp⟩
  rw [ht, hp, Ideal.span_le]
  refine ⟨fun hs => ?_, fun hl p h' => h' x hl⟩
  by_contra hn
  obtain ⟨p, he, hg⟩ := h x hn
  exact he (hs hg)

section LocalData

variable {k : Type u} [Field k] {A D : PretannakianCat k} (F G : TensorFunctor A D)

/-- Only the entries on s are variables. Zeros elsewhere are ignored. -/
noncomputable def fill (s : Set A.carrier) (v : ∀ i : s, Arrows F G i.val)
    (X : A.carrier) : Arrows F G X := by
  classical
  exact if hx : X ∈ s then v ⟨X, hx⟩ else 0

def Compatible (s : Set A.carrier) (v : ∀ i : s, Arrows F G i.val) : Prop :=
  Laws F G s s ∅ (fill F G s v)

/-- A presentation records the complete solution locus in coordinates. -/
def Presents (s : Set A.carrier) {n : ℕ}
    (l : (Fin n → k) ≃ₗ[k] (∀ i : s, Arrows F G i.val))
    (P : Finset (MvPolynomial (Fin n) k)) : Prop :=
  ∀ x, (∀ p ∈ P, MvPolynomial.eval x p = 0) ↔ Compatible F G s (l x)

theorem presentation [∀ X Y : D.carrier, Module.Finite k (X ⟶ Y)]
    (s : Set A.carrier) (hs : s.Finite) :
    ∃ (n : ℕ) (l : (Fin n → k) ≃ₗ[k] (∀ i : s, Arrows F G i.val))
      (P : Finset (MvPolynomial (Fin n) k)), Presents F G s l P := by
  classical
  let := hs.fintype
  let V := ∀ i : s, Arrows F G i.val
  let n := Module.finrank k V
  let l : (Fin n → k) ≃ₗ[k] V := (Module.finBasis k V).equivFun.symm
  refine ⟨n, l, finite_equations (laws_equations F G s s ∅
    (fun x => fill F G s (l x)) ?_)⟩
  intro i
  by_cases hi : i ∈ s
  · simp only [fill, dif_pos hi]
    exact (Poly.linear l.toLinearMap).post (LinearMap.proj ⟨i, hi⟩)
  · simp only [fill, dif_neg hi]
    exact Poly.const _

lemma restrict_tests (s : Set A.carrier) (e) (he : Tests F G s e) :
    ∃ v, Compatible F G s v := by
  classical
  let v : ∀ i : s, Arrows F G i.val := fun i => ((e i.val).hom, (e i.val).inv)
  have hv (X) (h : X ∈ s) : fill F G s v X = ((e X).hom, (e X).inv) := by simp [fill, v, h]
  refine ⟨v, ?_, by simp, ?_, ?_, ?_⟩
  · intro X h
    simp [hv X h]
  · intro X h Y h' f
    rw [hv X h, hv Y h']
    exact he.1 X h Y h' f
  · intro h
    rw [hv _ h]
    exact he.2.1 h
  · intro X h Y h' hxy
    rw [hv _ hxy, hv X h, hv Y h']
    exact he.2.2 X h Y h' hxy

lemma extend_tests (h : ∀ s : Set A.carrier, s.Finite → ∃ v, Compatible F G s v) :
    ∀ s : Set A.carrier, s.Finite → ∃ e, Tests F G s e := by
  classical
  have hi : ∀ X, Nonempty (F.functor.obj X ≅ G.functor.obj X) := by
    intro X
    obtain ⟨v, hv⟩ := h {X} (Set.finite_singleton _)
    let q := fill F G {X} v X
    have hh := hv.1 X (Set.mem_singleton _)
    exact ⟨⟨q.1, q.2, hh.1, hh.2⟩⟩
  intro s hs
  obtain ⟨v, hv⟩ := h s hs
  let q := fill F G s v
  let e : ∀ X, F.functor.obj X ≅ G.functor.obj X :=
    fun X => if hx : X ∈ s then
      ⟨(q X).1, (q X).2, (hv.1 X hx).1, (hv.1 X hx).2⟩ else (hi X).some
  have he (X) (hx : X ∈ s) : (e X).hom = (q X).1 := by simp [e, hx]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro X hx Y hy f
    rw [he X hx, he Y hy]
    exact hv.2.2.1 X hx Y hy f
  · intro hu
    rw [he _ hu]
    exact hv.2.2.2.1 hu
  · intro X hx Y hy hxy
    rw [he _ hxy, he X hx, he Y hy]
    exact hv.2.2.2.2 X hx Y hy hxy

end LocalData

/-- The variables themselves only run through the given finite set. -/
theorem iso_iff_supported {k : Type u} [Field k] [IsAlgClosed k]
    {A D : PretannakianCat k} (F G : TensorFunctor A D) :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∀ s : Set A.carrier, s.Finite → ∃ v, Compatible F G s v := by
  rw [iso_iff_finite F G]
  refine ⟨?_, extend_tests F G⟩
  intro h s hs
  obtain ⟨e, he⟩ := h s hs
  exact restrict_tests F G s e he

/-- A proper ideal generated by finitely many equations over an algebraically
closed field in Type 0 has a common zero. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ)
    (Q : Finset (MvPolynomial (Fin n) K)),
    Ideal.span (Q : Set (MvPolynomial (Fin n) K)) ≠ ⊤ →
    ∃ x : Fin n → K, ∀ q ∈ Q, MvPolynomial.eval x q = 0

theorem proof_H3 : H3 := by
  intro K _ _ n Q hn
  obtain ⟨M, hm, h⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨x, rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hm
  refine ⟨x, fun q hq => ?_⟩
  have he := (MvPolynomial.mem_vanishingIdeal_singleton_iff x q).mp
    (h (Ideal.subset_span hq))
  rwa [MvPolynomial.aeval_eq_eval] at he

/-- Descend all coefficients at once to a single algebraically closed
field in Type 0 and identify the system pointwise after scalar extension. -/
theorem descend_system {K : Type u} [Field K] [IsAlgClosed K]
    {n : ℕ} (P : Finset (MvPolynomial (Fin n) K)) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (f : L →+* K)
      (Q : Finset (MvPolynomial (Fin n) L)),
      (P : Set _) = MvPolynomial.map (σ := Fin n) f '' (Q : Set _) := by
  classical
  let S := ⋃ i : P, ((i.val).coeffs : Set K)
  have hc : S.Countable := Set.countable_iUnion fun i => i.val.coeffs.countable_toSet
  obtain ⟨L, hL, g, hg⟩ := field_for_scalars hc
  let := g.toAlgebra
  let E := AlgebraicClosure L
  let l : E →ₐ[L] K := IsAlgClosed.lift
  let f := l.toRingHom
  have h : ∀ i : P, i.val ∈ Set.range (MvPolynomial.map (σ := Fin n) f) := by
    intro i
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro y hy
    obtain ⟨b, rfl⟩ := hg (Set.mem_iUnion.mpr ⟨i, hy⟩)
    exact ⟨algebraMap L E b, l.commutes b⟩
  choose q hq using h
  refine ⟨E, inferInstance, inferInstance, f, Finset.univ.image q, ?_⟩
  ext p
  constructor
  · intro hp
    exact ⟨q ⟨p, hp⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hq _⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    rw [hq]
    exact i.property

/-- Solvability over the large field is equivalent to properness of
the ideal over the small field. No resizing of the large field occurs. -/
theorem solvable_iff_proper (h : H3) {K : Type u} [Field K]
    {L : Type} [Field L] [IsAlgClosed L] (f : L →+* K) {n : ℕ}
    (P : Finset (MvPolynomial (Fin n) K)) (Q : Finset (MvPolynomial (Fin n) L))
    (hp : (P : Set _) = MvPolynomial.map (σ := Fin n) f '' (Q : Set _)) :
    (∃ x : Fin n → K, ∀ p ∈ P, MvPolynomial.eval x p = 0) ↔
      Ideal.span (Q : Set (MvPolynomial (Fin n) L)) ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ ht
    let ev := (MvPolynomial.eval x).comp (MvPolynomial.map f)
    have he : Ideal.span (Q : Set _) ≤ RingHom.ker ev := by
      refine Ideal.span_le.mpr (fun q hq => hx _ ?_)
      exact show MvPolynomial.map f q ∈ (P : Set _) from hp.symm ▸ ⟨q, hq, rfl⟩
    have h1 : ev 1 = 0 := he (ht.symm ▸ (show (1 : MvPolynomial (Fin n) L) ∈
        (⊤ : Ideal (MvPolynomial (Fin n) L)) from trivial))
    exact one_ne_zero ((map_one ev).symm.trans h1)
  · intro hn
    obtain ⟨x, hx⟩ := h L n Q hn
    refine ⟨f ∘ x, fun p hmem => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hp.subset hmem
    rw [← MvPolynomial.map_eval, hx q hq, map_zero]

/-- Only the final properness check mentions a polynomial ring over a
small field. Realization by a finite diagram is kept as an explicit premise. -/
def NoObstruction {k : Type u} [Field k] {A D : PretannakianCat k} (F G : TensorFunctor A D) :
    Prop :=
  ∀ (s : Set A.carrier), s.Finite →
    ∀ (n : ℕ) (l : (Fin n → k) ≃ₗ[k] (∀ i : s, Arrows F G i.val))
      (P : Finset (MvPolynomial (Fin n) k)), Presents F G s l P →
    ∀ (L : Type) [Field L] [IsAlgClosed L] (f : L →+* k)
      (Q : Finset (MvPolynomial (Fin n) L)),
    (P : Set _) = MvPolynomial.map (σ := Fin n) f '' (Q : Set _) →
    Ideal.span (Q : Set (MvPolynomial (Fin n) L)) ≠ ⊤

theorem criterion (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {k : Type u} [Field k] [IsAlgClosed k] {A D : PretannakianCat k}
    (F G : TensorFunctor A D) :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔ NoObstruction F G := by
  rw [iso_iff_finite_aux h₁ h₂ F G]
  constructor
  · intro ht s hs n l P hp L _ _ f Q hQ
    obtain ⟨e, he⟩ := ht s hs
    obtain ⟨v, hv⟩ := restrict_tests F G s e he
    refine (solvable_iff_proper h₃ f P Q hQ).mp ⟨l.symm v, (hp _).mpr ?_⟩
    rwa [l.apply_symm_apply]
  · intro h
    apply extend_tests
    intro s hs
    have : ∀ X Y : D.carrier, Module.Finite k (X ⟶ Y) := finite_hom D
    obtain ⟨n, l, P, hp⟩ := presentation F G s hs
    obtain ⟨L, hL, hL', f, Q, hQ⟩ := descend_system P
    obtain ⟨x, hx⟩ := (solvable_iff_proper h₃ f P Q hQ).mpr (h s hs n l P hp L f Q hQ)
    exact ⟨l x, (hp x).mp hx⟩

theorem iso_iff_no_obstruction {k : Type u} [Field k] [IsAlgClosed k]
    {A D : PretannakianCat k} (F G : TensorFunctor A D) :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔ NoObstruction F G :=
  criterion proof_H1 proof_H2 proof_H3 F G

/-- If there is no isomorphism, one finite subsystem witnesses the
failure over an algebraically closed field in Type 0. -/
theorem obstruction_iff {k : Type u} [Field k] [IsAlgClosed k]
    {A D : PretannakianCat k} (F G : TensorFunctor A D) :
    (¬ ∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∃ (s : Set A.carrier) (_ : s.Finite)
      (n : ℕ) (l : (Fin n → k) ≃ₗ[k] (∀ i : s, Arrows F G i.val))
      (P : Finset (MvPolynomial (Fin n) k)), Presents F G s l P ∧
      ∃ (L : Type) (_hL : Field L) (_hL' : IsAlgClosed L) (f : L →+* k)
        (Q : Finset (MvPolynomial (Fin n) L)),
      (P : Set _) = MvPolynomial.map (σ := Fin n) f '' (Q : Set _) ∧
      Ideal.span (Q : Set (MvPolynomial (Fin n) L)) = ⊤ := by
  rw [iso_iff_no_obstruction]
  unfold NoObstruction
  simp only [not_forall, exists_prop, ne_eq, not_not]

/-! ## A single object suffices

For a finite list take its direct sum M. Each listed object is a retract
of M. Compatibility at M with maps of arity zero, one and two implies
the required unit, naturality and tensor equations on all of those
retracts. The choices of isomorphisms for different M are independent.
-/

section Single

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

/-- A test at a single object. All maps have arity at most two. -/
def AtObject (M : A.carrier) (e : F.functor.obj M ≅ G.functor.obj M) : Prop :=
  (∀ f : M ⟶ M, F.functor.map f ≫ e.hom = e.hom ≫ G.functor.map f) ∧
  (∀ q : 𝟙_ A.carrier ⟶ M,
    ε F.functor ≫ F.functor.map q ≫ e.hom = ε G.functor ≫ G.functor.map q) ∧
  (∀ p : M ⊗ M ⟶ M,
    μ F.functor M M ≫ F.functor.map p ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ μ G.functor M M ≫ G.functor.map p)

theorem common_retract (s : Set A.carrier) (hs : s.Finite) :
    ∃ M : A.carrier, ∀ X ∈ s, ∃ (i : X ⟶ M) (p : M ⟶ X), i ≫ p = 𝟙 X := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨𝟙_ _, by simp⟩
  | @insert X s _ _ ih =>
    obtain ⟨M, hm⟩ := ih
    refine ⟨X ⊞ M, ?_⟩
    rintro Y (rfl | hy)
    · exact ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
    · obtain ⟨i, p, h⟩ := hm Y hy
      exact ⟨i ≫ biprod.inr, biprod.snd ≫ p, by simp [h]⟩

lemma restrict_right {M X : A.carrier} (e : F.functor.obj M ≅ G.functor.obj M)
    (h : ∀ f : M ⟶ M, F.functor.map f ≫ e.hom = e.hom ≫ G.functor.map f)
    (i : X ⟶ M) (p : M ⟶ X) (r : i ≫ p = 𝟙 X) :
    (F.functor.map i ≫ e.hom ≫ G.functor.map p) ≫ G.functor.map i =
      F.functor.map i ≫ e.hom := by
  rw [Category.assoc, Category.assoc, ← G.functor.map_comp, ← h,
    ← F.functor.map_comp_assoc, ← Category.assoc, r, Category.id_comp]

/-- Intertwining endomorphisms is enough to restrict the isomorphism
to any split summand. -/
lemma on_summand {M X : A.carrier} (e : F.functor.obj M ≅ G.functor.obj M)
    (h : AtObject F G M e) (i : X ⟶ M) (p : M ⟶ X) (r : i ≫ p = 𝟙 X) :
    ∃ a : F.functor.obj X ≅ G.functor.obj X,
      a.hom = F.functor.map i ≫ e.hom ≫ G.functor.map p := by
  have hi (f : M ⟶ M) : G.functor.map f ≫ e.inv = e.inv ≫ F.functor.map f := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, ← h.1 f, Category.assoc]
    simp
  refine ⟨⟨F.functor.map i ≫ e.hom ≫ G.functor.map p,
    G.functor.map i ≫ e.inv ≫ F.functor.map p, ?_, ?_⟩, rfl⟩
  · rw [← Category.assoc, restrict_right F G e h.1 i p r]
    simp [← Functor.map_comp, r]
  · have hz := restrict_right G F e.symm hi i p r
    simp only [Iso.symm_hom] at hz
    rw [← Category.assoc, hz]
    simp [← Functor.map_comp, r]

lemma summand_natural {M X Y : A.carrier}
    (e : F.functor.obj M ≅ G.functor.obj M) (h : AtObject F G M e)
    (i : X ⟶ M) (p : M ⟶ X) (r : i ≫ p = 𝟙 X)
    (j : Y ⟶ M) (q : M ⟶ Y) (t : j ≫ q = 𝟙 Y) (f : X ⟶ Y) :
    F.functor.map f ≫ F.functor.map j ≫ e.hom ≫ G.functor.map q =
      (F.functor.map i ≫ e.hom ≫ G.functor.map p) ≫ G.functor.map f := by
  have he := congrArg (fun z => F.functor.map i ≫ z ≫ G.functor.map q)
    (h.1 (p ≫ f ≫ j))
  simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
    reassoc_of% r, t, Category.comp_id] at he
  simpa only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp] using he

lemma summand_tensor {M X Y : A.carrier}
    (e : F.functor.obj M ≅ G.functor.obj M) (h : AtObject F G M e)
    (i : X ⟶ M) (p : M ⟶ X) (r : i ≫ p = 𝟙 X)
    (j : Y ⟶ M) (q : M ⟶ Y) (t : j ≫ q = 𝟙 Y)
    (a : X ⊗ Y ⟶ M) (b : M ⟶ X ⊗ Y) (c : a ≫ b = 𝟙 _) :
    μ F.functor X Y ≫ F.functor.map a ≫ e.hom ≫ G.functor.map b =
      ((F.functor.map i ≫ e.hom ≫ G.functor.map p) ⊗ₘ
        (F.functor.map j ≫ e.hom ≫ G.functor.map q)) ≫ μ G.functor X Y := by
  have he := congrArg
    (fun z => (F.functor.map i ⊗ₘ F.functor.map j) ≫ z ≫ G.functor.map b)
    (h.2.2 ((p ⊗ₘ q) ≫ a))
  rw [Category.assoc, Category.assoc, μ_natural_assoc, ← F.functor.map_comp_assoc,
    ← Category.assoc (i ⊗ₘ j), tensorHom_comp_tensorHom, r, t] at he
  simp only [id_tensorHom_id, Category.id_comp, Category.assoc,
    ← Functor.map_comp, c, Category.comp_id] at he
  rw [he, ← μ_natural, ← Category.assoc, ← Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.assoc]

/-- A single-object criterion, with no compatibility required between
the choices of isomorphisms at distinct objects. The only operations
to preserve are the maps from the unit, endomorphisms and binary maps. -/
theorem iso_iff_at_object_aux [IsAlgClosed k] (h₁ : H1) (h₂ : H2) :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∀ M : A.carrier, ∃ e, AtObject F G M e := by
  classical
  constructor
  · rintro ⟨e, he⟩ M
    refine ⟨e.app M, fun f => e.hom.naturality f, ?_, ?_⟩
    · intro q
      change ε F.functor ≫ F.functor.map q ≫ e.hom.app M = _
      rw [e.hom.naturality, ← Category.assoc, he.unit]
    · intro p
      change μ F.functor M M ≫ F.functor.map p ≫ e.hom.app M =
        (e.hom.app M ⊗ₘ e.hom.app M) ≫ _
      rw [e.hom.naturality, ← Category.assoc, he.tensor, Category.assoc]
  · intro h
    refine (iso_iff_finite_aux h₁ h₂ F G).mpr ?_
    intro s hs
    obtain ⟨M, hm⟩ := common_retract s hs
    obtain ⟨e, he⟩ := h M
    choose i p r using hm
    have ha (X) (hx : X ∈ s) := on_summand F G e he (i X hx) (p X hx) (r X hx)
    choose a ha using ha
    let z : ∀ X, F.functor.obj X ≅ G.functor.obj X :=
      fun X => if hx : X ∈ s then a X hx else (h X).choose
    have hz (X) (hx : X ∈ s) : (z X).hom =
        F.functor.map (i X hx) ≫ e.hom ≫ G.functor.map (p X hx) := by
      simp only [z, dif_pos hx, ha]
    refine ⟨z, ?_, ?_, ?_⟩
    · intro X hx Y hy f
      rw [hz X hx, hz Y hy]
      exact summand_natural F G e he _ _ (r X hx) _ _ (r Y hy) f
    · intro hu
      have hu' := congrArg (fun t => t ≫ G.functor.map (p _ hu)) (he.2.1 (i _ hu))
      rw [hz _ hu]
      rw [Category.assoc, Category.assoc, Category.assoc, ← G.functor.map_comp,
        r _ hu, G.functor.map_id, Category.comp_id] at hu'
      exact hu'
    · intro X hx Y hy hxy
      rw [hz X hx, hz Y hy, hz _ hxy]
      exact summand_tensor F G e he _ _ (r X hx) _ _ (r Y hy) _ _ (r _ hxy)

theorem iso_iff_at_object [IsAlgClosed k] :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∀ M : A.carrier, ∃ e, AtObject F G M e :=
  iso_iff_at_object_aux F G proof_H1 proof_H2

/-- Polynomial conditions on one forward map and one inverse. -/
def LocalPair (M : A.carrier) (v : Arrows F G M) : Prop :=
  v.1 ≫ v.2 = 𝟙 _ ∧ v.2 ≫ v.1 = 𝟙 _ ∧
  (∀ f : M ⟶ M, F.functor.map f ≫ v.1 = v.1 ≫ G.functor.map f) ∧
  (∀ q : 𝟙_ A.carrier ⟶ M,
    ε F.functor ≫ F.functor.map q ≫ v.1 = ε G.functor ≫ G.functor.map q) ∧
  (∀ p : M ⊗ M ⟶ M,
    μ F.functor M M ≫ F.functor.map p ≫ v.1 =
      (v.1 ⊗ₘ v.1) ≫ μ G.functor M M ≫ G.functor.map p)

def ObjectPresentation (M : A.carrier) {n : ℕ}
    (l : (Fin n → k) ≃ₗ[k] Arrows F G M)
    (P : Finset (MvPolynomial (Fin n) k)) : Prop :=
  ∀ x, (∀ p ∈ P, MvPolynomial.eval x p = 0) ↔ LocalPair F G M (l x)

theorem object_presentation [∀ X Y : D.carrier, Module.Finite k (X ⟶ Y)] (M : A.carrier) :
    ∃ (n : ℕ) (l : (Fin n → k) ≃ₗ[k] Arrows F G M)
      (P : Finset (MvPolynomial (Fin n) k)), ObjectPresentation F G M l P := by
  classical
  let V := Arrows F G M
  let n := Module.finrank k V
  let l : (Fin n → k) ≃ₗ[k] V := (Module.finBasis k V).equivFun.symm
  have h : Poly (fun x => (l x).1) := (Poly.linear l.toLinearMap).post (LinearMap.fst k _ _)
  have g : Poly (fun x => (l x).2) := (Poly.linear l.toLinearMap).post (LinearMap.snd k _ _)
  refine ⟨n, l, finite_equations (L := fun x => LocalPair F G M (l x)) ?_⟩
  unfold LocalPair
  refine (Equations.eq (h.compHom g) (Poly.const _)).and
    ((Equations.eq (g.compHom h) (Poly.const _)).and
      ((Equations.all ?_).and ((Equations.all ?_).and (Equations.all ?_))))
  · intro f
    exact Equations.eq ((Poly.const (F.functor.map f)).compHom h)
      (h.compHom (Poly.const (G.functor.map f)))
  · intro q
    exact Equations.eq ((Poly.const (ε F.functor)).compHom
      ((Poly.const (F.functor.map q)).compHom h)) (Poly.const _)
  · intro p
    exact Equations.eq ((Poly.const (μ F.functor M M)).compHom
      ((Poly.const (F.functor.map p)).compHom h)) ((h.tensor h).compHom (Poly.const _))

/-- The small-field ideal condition need only be tested on one object
at a time. No assumption about a small model of the category occurs. -/
def ObjectProper : Prop :=
  ∀ (M : A.carrier) (n : ℕ) (l : (Fin n → k) ≃ₗ[k] Arrows F G M)
      (P : Finset (MvPolynomial (Fin n) k)), ObjectPresentation F G M l P →
    ∀ (L : Type) [Field L] [IsAlgClosed L] (f : L →+* k)
      (Q : Finset (MvPolynomial (Fin n) L)),
    (P : Set _) = MvPolynomial.map (σ := Fin n) f '' (Q : Set _) →
    Ideal.span (Q : Set (MvPolynomial (Fin n) L)) ≠ ⊤

theorem object_criterion (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {k : Type u} [Field k] [IsAlgClosed k] {A D : PretannakianCat k}
    (F G : TensorFunctor A D) :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔ ObjectProper F G := by
  rw [iso_iff_at_object_aux F G h₁ h₂]
  constructor
  · intro h M n l P hp L _ _ f Q hQ
    obtain ⟨e, he⟩ := h M
    refine (solvable_iff_proper h₃ f P Q hQ).mp ⟨l.symm (e.hom, e.inv), (hp _).mpr ?_⟩
    rw [l.apply_symm_apply]
    exact ⟨e.hom_inv_id, e.inv_hom_id, he⟩
  · intro h M
    have : ∀ X Y : D.carrier, Module.Finite k (X ⟶ Y) := finite_hom D
    obtain ⟨n, l, P, hp⟩ := object_presentation F G M
    obtain ⟨L, hL, hL', f, Q, hQ⟩ := descend_system P
    obtain ⟨x, hx⟩ := (solvable_iff_proper h₃ f P Q hQ).mpr (h M n l P hp L f Q hQ)
    obtain ⟨ha, hb, he⟩ := (hp x).mp hx
    exact ⟨⟨(l x).1, (l x).2, ha, hb⟩, he⟩

theorem iso_iff_object_proper [IsAlgClosed k] :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔ ObjectProper F G :=
  object_criterion proof_H1 proof_H2 proof_H3 F G

/-- A single object and a finite polynomial system suffice to exhibit
the failure of the global isomorphism condition. -/
theorem object_obstruction_iff [IsAlgClosed k] :
    (¬ ∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∃ (M : A.carrier) (n : ℕ) (l : (Fin n → k) ≃ₗ[k] Arrows F G M)
      (P : Finset (MvPolynomial (Fin n) k)), ObjectPresentation F G M l P ∧
      ∃ (L : Type) (_hL : Field L) (_hL' : IsAlgClosed L) (f : L →+* k)
        (Q : Finset (MvPolynomial (Fin n) L)),
      (P : Set _) = MvPolynomial.map (σ := Fin n) f '' (Q : Set _) ∧
      Ideal.span (Q : Set (MvPolynomial (Fin n) L)) = ⊤ := by
  rw [iso_iff_object_proper]
  unfold ObjectProper
  simp only [not_forall, exists_prop, ne_eq, not_not]

end Single

/-! ## Return to the original conjecture

The three small propositions above are proved. The two remaining
conditions on categories have explicit universe parameters. -/

/-- Every single-object test arising from a pair into an
incompressible category avoids a unit-ideal obstruction. This is an open input. -/
def RealizedProper : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (D A : PretannakianCat k),
    Incompressible D → ∀ F G : TensorFunctor A D, ObjectProper F G

/-- The joint recipient condition needs no compatibility of the arrows.
The isomorphism at the joint recipient follows from the same finite tests. -/
theorem original_iff :
    Conjecture.{u} ↔ RealizedProper.{u} ∧ JointRecipient.{u} := by
  constructor
  · intro h
    refine ⟨?_, (conjecture_iff_diagrams.mp h).2⟩
    intro k _ _ D A hD F G
    exact (iso_iff_object_proper F G).mp ((h k D hD).1 A F G)
  · rintro ⟨hp, hj⟩ k _ _ D hD
    have unique : ∀ E : PretannakianCat k, Incompressible E → Subterminal E :=
      fun E hE A F G => (iso_iff_object_proper F G).mpr (hp k E A hE F G)
    refine ⟨unique D hD, ?_⟩
    intro A B P hP F
    obtain ⟨E, hE, ⟨J⟩, ⟨K⟩⟩ := hj k D A B hD F P hP
    let U : TensorFunctor A E := { functor := P.functor ⋙ K.functor }
    let V : TensorFunctor A E := { functor := F.functor ⋙ J.functor }
    obtain ⟨e, _⟩ := unique E hE A U V
    exact descend_quotient J (hD E J) P hP F K (fun X => ⟨e.app X⟩)

theorem main_of_finite_tests (hp : RealizedProper.{u}) (hj : JointRecipient.{u}) :
    Conjecture.{u} := original_iff.mpr ⟨hp, hj⟩
end OMA.S_arxiv_2306_09745.FiberTests

/-!
# 可算モデル上の二つの問題への帰着

`Profiles.H1 T` と `Profiles.H2 T` は固定された一階理論 T に関する、
宇宙引数を持たない二つの命題。各々、局所障害を検出したときの圧縮と、
対象ごとの同型だけを要求する合流を扱う。後者では合流先が非圧縮である必要はない。

`of_covered_theory` は、T によって各基礎体での圏の関係を表現できるときに適用する。
`original_iff_tests` は実際の関係表の完全理論を使う無条件の同値。
`small_tests_equivalence` は自然数の部分集合上の二つのテストを用いる。
`profile k` と `common` を作る段階には宇宙変数が残る。
この同値だけから宇宙に依存しない一つの T を選べるとは主張しない。
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open OMA.S_arxiv_2306_09745
open CategoryTheory.Functor.LaxMonoidal
open FirstOrder FirstOrder.Language

namespace OMA.S_arxiv_2306_09745.FiberTests.Profiles

universe u v

/-- Binary predicate numbers 0 to 4 have fixed meanings.
Additional relation symbols may be used for the background theory. -/
def L : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations _ := ℕ

def atom {n : ℕ} (r : ℕ) (i j : Fin n) : L.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (L := L) r (.var (.inr i)) (.var (.inr j))

def edge {M : Type u} [L.Structure M] (r : ℕ) (a b : M) : Prop :=
  Structure.RelMap (L := L) (n := 2) r ![a,b]

lemma atom_eval {M : Type u} [L.Structure M] {n : ℕ} (r : ℕ) (i j : Fin n)
    (v : Empty → M) (w : Fin n → M) :
    (atom r i j).Realize v w ↔ edge r (w i) (w j) := by
  simp [atom, Relations.boundedFormula₂, Relations.boundedFormula, edge,
    BoundedFormula.Realize]
  apply iff_of_eq
  congr 1
  funext t
  fin_cases t <;> rfl

/-- A local obstruction in the pair (A,D) forces a compression out of D. -/
def escape : L.Sentence :=
  .all (.all (.imp (atom 3 0 1) (.ex (atom 2 1 2))))

/-- For A → D and A ↠ B, either D compresses or there is a common
recipient E where all functors out of A agree objectwise. -/
def fork : L.Sentence :=
  .all (.all (.all (.imp (atom 0 0 1 ⊓ atom 1 0 2)
    ((BoundedFormula.ex (atom 2 1 3)) ⊔
      (BoundedFormula.ex (atom 0 1 3 ⊓ atom 0 2 3 ⊓ (atom 4 0 3).not))))))

theorem escape_eval (M : Type u) [L.Structure M] :
    M ⊨ escape ↔ ∀ a d : M, edge 3 a d → ∃ e, edge 2 d e := by
  simp only [escape, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, atom_eval]
  rfl

theorem fork_eval (M : Type u) [L.Structure M] :
    M ⊨ fork ↔ ∀ a d b : M, edge 0 a d ∧ edge 1 a b →
      (∃ e, edge 2 d e) ∨ (∃ e, (edge 0 d e ∧ edge 0 b e) ∧ ¬edge 4 a e) := by
  simp only [fork, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, atom_eval,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not]
  rfl

/-- Only models with a countable carrier in Type 0 are quantified over. -/
def CountableTest (T : L.Theory) (p : L.Sentence) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M] [Countable M], M ⊨ T → M ⊨ p

lemma countable_model {T : L.Theory} (h : T.IsSatisfiable) :
    ∃ M : Theory.ModelType.{0,0,0} T, Countable M := by
  obtain ⟨M⟩ := h
  by_cases hc : Countable M
  · exact ⟨M, hc⟩
  have hinf : Infinite M := by
    exact ⟨fun h => hc (by let := h; infer_instance)⟩
  have hcard : L.card ≤ Cardinal.aleph0 := by
    apply Cardinal.mk_le_aleph0_iff.mpr
    change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ _ : ℕ, ℕ))
    infer_instance
  obtain ⟨N, hn⟩ := Theory.exists_model_card_eq (T := T) ⟨M, hinf⟩
    Cardinal.aleph0.{0} le_rfl (by simpa using hcard)
  exact ⟨N, Cardinal.mk_le_aleph0_iff.mp hn.le⟩

theorem test_iff_consequence (T : L.Theory) (p : L.Sentence) :
    CountableTest T p ↔ T ⊨ᵇ p := by
  constructor
  · intro h
    rw [Theory.models_iff_not_satisfiable]
    intro ht
    obtain ⟨N, hc⟩ := countable_model ht
    have hm := Theory.model_union_iff.mp N.is_model
    exact (Sentence.realize_not N).mp (Theory.model_singleton_iff.mp hm.2) (h N hm.1)
  · intro h M _ _ _ _
    exact h.realize_sentence M

/-- A positive answer has a finite certificate of entailment, even when
the background contains infinitely many axioms. -/
theorem test_iff_finite (T : L.Theory) (p : L.Sentence) :
    CountableTest T p ↔ ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ (S : L.Theory) ⊨ᵇ p :=
  (test_iff_consequence T p).trans Theory.models_iff_finset_models

def H1 (T : L.Theory) : Prop := CountableTest T escape
def H2 (T : L.Theory) : Prop := CountableTest T fork

section TensorData

variable {k : Type u} [Field k]

/-- Five binary relations on categories. Relation 3 concerns the
three arities at one object, while 4 forgets every compatibility law. -/
def fact (r : ℕ) (A D : PretannakianCat k) : Prop :=
  match r with
  | 0 => Nonempty (TensorFunctor A D)
  | 1 => ∃ P : TensorFunctor A D, P.IsSurjective
  | 2 => ∃ J : TensorFunctor A D, ¬ J.IsInjective
  | 3 => ∃ (F G : TensorFunctor A D) (X : A.carrier), ¬ ∃ e, AtObject F G X e
  | 4 => ∃ (F G : TensorFunctor A D) (X : A.carrier),
      ¬ Nonempty (F.functor.obj X ≅ G.functor.obj X)
  | _ => False

/-- A presentation may have auxiliary elements and multiple codes for
one category. Only the five distinguished binary relations are fixed. -/
structure Presentation (k : Type u) [Field k] (M : Type v) [L.Structure M] where
  names : PretannakianCat k → M → Prop
  total : ∀ A, ∃ a, names A a
  range : ∀ {r : ℕ} {a b : M}, r ≤ 4 → edge r a b → ∃ D, names D b
  exact_edges : ∀ {r : ℕ}, r ≤ 4 → ∀ {A D a d},
    names A a → names D d → (edge r a d ↔ fact r A D)

variable {M : Type v} [L.Structure M]

lemma no_escape (P : Presentation k M) {D : PretannakianCat k} {d : M}
    (hd : P.names D d) (hi : Incompressible D) : ¬ ∃ e, edge 2 d e := by
  rintro ⟨e, he⟩
  obtain ⟨E, hE⟩ := P.range (by decide) he
  obtain ⟨J, hj⟩ := (P.exact_edges (by decide : 2 ≤ 4) hd hE).mp he
  exact hj (hi E J)

theorem unique_from_escape [IsAlgClosed k] (P : Presentation k M) (h : M ⊨ escape)
    (D : PretannakianCat k) (hi : Incompressible D) : Subterminal D := by
  intro A F G
  obtain ⟨a, ha⟩ := P.total A
  obtain ⟨d, hd⟩ := P.total D
  apply (iso_iff_at_object F G).mpr
  intro X
  by_contra hn
  have hb : edge 3 a d := (P.exact_edges (by decide : 3 ≤ 4) ha hd).mpr ⟨F, G, X, hn⟩
  exact no_escape P hd hi ((escape_eval M).mp h a d hb)

theorem descend_from_fork (R : Presentation k M) (h : M ⊨ fork)
    (D : PretannakianCat k) (hi : Incompressible D) : Bezrukavnikov D := by
  intro A B P hP F
  obtain ⟨a, ha⟩ := R.total A
  obtain ⟨b, hb⟩ := R.total B
  obtain ⟨d, hd⟩ := R.total D
  have h₀ : edge 0 a d := (R.exact_edges (by decide : 0 ≤ 4) ha hd).mpr ⟨F⟩
  have h₁ : edge 1 a b := (R.exact_edges (by decide : 1 ≤ 4) ha hb).mpr ⟨P, hP⟩
  obtain ⟨e, ⟨hj, hk⟩, hn⟩ := ((fork_eval M).mp h a d b ⟨h₀, h₁⟩).resolve_left
    (no_escape R hd hi)
  obtain ⟨E, he⟩ := R.range (by decide) hj
  obtain ⟨J⟩ := (R.exact_edges (by decide : 0 ≤ 4) hd he).mp hj
  obtain ⟨K⟩ := (R.exact_edges (by decide : 0 ≤ 4) hb he).mp hk
  refine descend_quotient J (hi E J) P hP F K ?_
  intro X
  by_contra hX
  exact hn ((R.exact_edges (by decide : 4 ≤ 4) ha he).mpr
    ⟨{ functor := P.functor ⋙ K.functor }, { functor := F.functor ⋙ J.functor }, X, hX⟩)

theorem apply_tests [IsAlgClosed k] [Nonempty M] (T : L.Theory) [M ⊨ T]
    (P : Presentation k M) (h₁ : H1 T) (h₂ : H2 T)
    (D : PretannakianCat k) (hi : Incompressible D) :
    Subterminal D ∧ Bezrukavnikov D :=
  ⟨unique_from_escape P ((test_iff_consequence T _).mp h₁ |>.realize_sentence M) D hi,
   descend_from_fork P ((test_iff_consequence T _).mp h₂ |>.realize_sentence M) D hi⟩

/-- The canonical table gives an exact interpretation of each relation. -/
abbrev table (k : Type u) [Field k] : L.Structure (PretannakianCat k) where
  funMap f := Empty.elim f
  RelMap {n} r x :=
    if h : n = 2 then fact r (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) else False

lemma edge_table (r : ℕ) (A D : PretannakianCat k) :
    let := table k
    edge r A D ↔ fact r A D := by
  let := table k
  rfl

def canonical (k : Type u) [Field k] : @Presentation k _ _ (table k) := by
  let := table k
  exact { names := fun A a => A = a
          total := fun A => ⟨A, rfl⟩
          range := fun {_ _ b} _ _ => ⟨b, rfl⟩
          exact_edges := by
            intro r _ A D a d ha hd
            subst a d
            exact edge_table _ _ _ }

lemma compression_or_incompressible (D : PretannakianCat k) :
    (∃ E, fact 2 D E) ∨ Incompressible D := by
  by_cases h : ∃ E, fact 2 D E
  · exact Or.inl h
  · exact Or.inr (fun E J => Classical.byContradiction fun hn => h ⟨E, J, hn⟩)

/-- On the canonical table the two sentences are necessary as well. -/
theorem necessary [IsAlgClosed k] (h : ∀ D : PretannakianCat k,
    Incompressible D → Subterminal D ∧ Bezrukavnikov D) :
    let := table k
    (PretannakianCat k) ⊨ escape ∧ (PretannakianCat k) ⊨ fork := by
  let := table k
  constructor
  · apply (escape_eval _).mpr
    intro A D bad
    rcases compression_or_incompressible D with hC | hi
    · exact hC
    obtain ⟨F, G, X, hX⟩ := (edge_table 3 A D).mp bad
    exact (hX ((iso_iff_at_object F G).mp ((h D hi).1 A F G) X)).elim
  · apply (fork_eval _).mpr
    rintro A D B ⟨hF, hP⟩
    rcases compression_or_incompressible D with hC | hi
    · exact Or.inl hC
    obtain ⟨P, hp⟩ := (edge_table 1 A B).mp hP
    obtain ⟨F⟩ := (edge_table 0 A D).mp hF
    refine Or.inr ⟨D, ⟨?_, (edge_table 0 B D).mpr ((h D hi).2 A B P hp F)⟩, ?_⟩
    · exact (edge_table 0 D D).mpr ⟨{ functor := 𝟭 D.carrier }⟩
    · intro bad
      obtain ⟨U, V, X, hn⟩ := (edge_table 4 A D).mp bad
      obtain ⟨e, _⟩ := (h D hi).1 A U V
      exact hn ⟨e.app X⟩

end TensorData

/-- An interpretation condition. It has no compression or amalgamation
conclusion. The structure can contain arbitrary auxiliary set codes. -/
def Covers (T : L.Theory) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (_ : PretannakianCat k),
    ∃ (M : Type v) (_s : L.Structure M) (_n : Nonempty M),
      M ⊨ T ∧ Nonempty (Presentation k M)

/-- The induction from two countable tests to the actual catalogue type,
provided that a single background theory covers the fields in question. -/
theorem of_covered_theory {T : L.Theory} (hc : Covers.{u,v} T)
    (h₁ : H1 T) (h₂ : H2 T) :
    Conjecture.{u} := by
  intro k _ _ D hi
  obtain ⟨M, s, hM, ht, ⟨P⟩⟩ := hc k D
  exact apply_tests T P h₁ h₂ D hi

/-- An actual small theory for a given field. It is not asserted to be
independent of the universe where the category table was taken. -/
def profile (k : Type u) [Field k] : L.Theory :=
  letI := table k
  L.completeTheory (PretannakianCat k)

theorem original_iff_tests :
    Conjecture.{u} ↔
    ∀ (k : Type u) [Field k] [IsAlgClosed k], H1 (profile k) ∧ H2 (profile k) := by
  constructor
  · intro h k _ _
    let := table k
    have hh := necessary (h k)
    exact ⟨(test_iff_consequence _ _).mpr
        (Theory.models_sentence_of_mem (mem_completeTheory.mpr hh.1)),
      (test_iff_consequence _ _).mpr
        (Theory.models_sentence_of_mem (mem_completeTheory.mpr hh.2))⟩
  · intro h k _ _ D hi
    let := table k
    have : Nonempty (PretannakianCat k) := ⟨D⟩
    have : (PretannakianCat k) ⊨ profile k := model_completeTheory
    exact apply_tests (profile k) (canonical k) (h k).1 (h k).2 D hi

/-- A single alphabet and a single theory across all fields of a fixed
universe. Auxiliary symbols are permitted in the more general Covers lemma. -/
def common : L.Theory :=
  {p | ∀ (k : Type u) [Field k] [IsAlgClosed k], p ∈ profile k}

theorem common_covers : Covers.{u, u+2} common.{u} := by
  intro k _ _ D
  let := table k
  have h : (PretannakianCat k) ⊨ common.{u} := by
    refine (Theory.model_iff _).mpr ?_
    intro p hp
    exact mem_completeTheory.mp (hp k)
  exact ⟨PretannakianCat k, table k, ⟨D⟩, h, ⟨canonical k⟩⟩

/-- This is an exact equivalence, not a choice of an axiom list for
solving the tests. The common theory itself still has a universe index. -/
theorem original_iff_common :
    Conjecture.{u} ↔ H1 common.{u} ∧ H2 common.{u} := by
  refine ⟨?_, fun ⟨ha, hb⟩ => of_covered_theory common_covers ha hb⟩
  intro h
  constructor
  · apply (test_iff_consequence _ _).mpr
    apply Theory.models_sentence_of_mem
    intro k _ _
    let := table k
    exact mem_completeTheory.mpr (necessary (h k)).1
  · apply (test_iff_consequence _ _).mpr
    apply Theory.models_sentence_of_mem
    intro k _ _
    let := table k
    exact mem_completeTheory.mpr (necessary (h k)).2

/-- No hypothesis about the size of an individual field is needed.
A positive result for the two tests uses just one finite fragment. -/
theorem finite_suffices (T : L.Theory) :
    H1 T ∧ H2 T ↔ ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧
      H1 (S : L.Theory) ∧ H2 (S : L.Theory) := by
  classical
  have mono {U V : L.Theory} {p : L.Sentence} (h : U ⊆ V)
      (hp : CountableTest U p) : CountableTest V p := by
    intro M _ _ _ hv
    exact hp M (hv.mono h)
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨S, hs, hS⟩ := (test_iff_finite T escape).mp ha
    obtain ⟨R, hr, hR⟩ := (test_iff_finite T fork).mp hb
    refine ⟨S ∪ R, ?_, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hs hr
    · exact mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
        ((test_iff_consequence _ _).mpr hS)
    · exact mono (by rw [Finset.coe_union]; exact Set.subset_union_right)
        ((test_iff_consequence _ _).mpr hR)
  · rintro ⟨_, hs, ha, hb⟩
    exact ⟨mono hs ha, mono hs hb⟩

/-- A countable test can be stated using only subsets of the natural numbers. -/
def NatTest (T : L.Theory) (p : L.Sentence) : Prop :=
  ∀ (S : Set ℕ) [L.Structure S] [Nonempty S], S ⊨ T → S ⊨ p

theorem nat_iff_countable (T : L.Theory) (p : L.Sentence) :
    NatTest T p ↔ CountableTest T p := by
  constructor
  · intro h M _ _ _ ht
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat M
    let e := Equiv.ofInjective f hf
    let : L.Structure (Set.range f) := e.inducedStructure
    have he : M ≅[L] (Set.range f) :=
      FirstOrder.Language.StrongHomClass.elementarilyEquivalent (e.inducedStructureEquiv (L := L))
    exact (he.realize_sentence p).mpr (h _ (he.theory_model_iff.mp ht))
  · intro h S _ _
    exact h S

theorem original_iff_nat :
    Conjecture.{u} ↔
    NatTest common.{u} escape ∧ NatTest common.{u} fork := by
  rw [original_iff_common, nat_iff_countable, nat_iff_countable]
  rfl

/-- A failure of the catalogue statement entails a countermodel on
a subset of ℕ. The structure encodes relations, not a small replacement
of a field or of the original categories. -/
theorem countermodel_iff :
    (¬ Conjecture.{u}) ↔
    ∃ (S : Set ℕ) (_s : L.Structure S) (_n : Nonempty S), S ⊨ common.{u} ∧
      (¬ S ⊨ escape ∨ ¬ S ⊨ fork) := by
  rw [original_iff_nat]
  unfold NatTest
  constructor
  · intro h
    by_contra hn
    apply h
    constructor
    · intro S s hnS ht
      exact Classical.byContradiction fun hf => hn ⟨S, s, hnS, ht, Or.inl hf⟩
    · intro S s hnS ht
      exact Classical.byContradiction fun hf => hn ⟨S, s, hnS, ht, Or.inr hf⟩
  · rintro ⟨S, s, hnS, ht, h⟩ ⟨ha, hb⟩
    exact h.elim (fun h => h (ha S ht)) (fun h => h (hb S ht))

/-- The small side of the transfer, phrased without quantification over
types at all. S ranges over subsets of ℕ and the two conclusions use
only five binary relations of the chosen model. -/
def ObstructionTest (T : L.Theory) : Prop :=
  ∀ (S : Set ℕ) [L.Structure S] [Nonempty S], S ⊨ T →
    ∀ a d : S, edge 3 a d → ∃ e, edge 2 d e

def AmalgamationTest (T : L.Theory) : Prop :=
  ∀ (S : Set ℕ) [L.Structure S] [Nonempty S], S ⊨ T →
    ∀ a d b : S, edge 0 a d → edge 1 a b →
      (∃ e, edge 2 d e) ∨ (∃ e, edge 0 d e ∧ edge 0 b e ∧ ¬ edge 4 a e)

theorem tests_iff (T : L.Theory) :
    ObstructionTest T ∧ AmalgamationTest T ↔ H1 T ∧ H2 T := by
  unfold H1 H2
  rw [← nat_iff_countable, ← nat_iff_countable]
  unfold ObstructionTest AmalgamationTest NatTest
  simp only [escape_eval, fork_eval, and_imp, and_assoc]

theorem from_nat_tests {T : L.Theory} (hc : Covers.{u,v} T)
    (h₁ : ObstructionTest T) (h₂ : AmalgamationTest T) :
    Conjecture.{u} := by
  obtain ⟨ha, hb⟩ := (tests_iff T).mp ⟨h₁, h₂⟩
  exact of_covered_theory hc ha hb

theorem small_tests_equivalence :
    Conjecture.{u} ↔
    ObstructionTest common.{u} ∧ AmalgamationTest common.{u} :=
  original_iff_common.trans (tests_iff _).symm

/-- With an arbitrary background, either test can fail on one point.
In particular, simply dropping all axioms does not give usable subgoals. -/
theorem empty_background_fails :
    ¬ ObstructionTest ∅ ∧ ¬ AmalgamationTest ∅ := by
  let S : Set ℕ := {0}
  let a : S := ⟨0, rfl⟩
  have : Nonempty S := ⟨a⟩
  let : L.Structure S :=
    { funMap := fun f => Empty.elim f
      RelMap := fun r _ => ¬ @Eq ℕ r 2 }
  have hm : S ⊨ (∅ : L.Theory) := (Theory.model_iff _).mpr (by simp)
  have hn : ¬ ∃ e, edge 2 a e := by
    rintro ⟨e, he⟩
    exact he rfl
  constructor
  · exact fun h => hn (h S hm a a (by change (3 : ℕ) ≠ 2; decide))
  · intro h
    obtain ⟨e, _, _, he⟩ := (h S hm a a a (by change (0 : ℕ) ≠ 2; decide)
      (by change (1 : ℕ) ≠ 2; decide)).resolve_left hn
    exact he (by change (4 : ℕ) ≠ 2; decide)

end OMA.S_arxiv_2306_09745.FiberTests.Profiles

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open OMA.S_arxiv_2306_09745
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.FreeTests

/-!
## 有限生成な拡大を用いる可算な小問候補

元論文 §§5–7 と Coulembier–Sherman, *Absolutely flat algebras in tensor categories*,
Question 3.28, Proposition 3.29 (https://arxiv.org/abs/2608.13137) を動機とする。
ここでの H1–H4 は論文の命題をそのまま述べたものではない。
`sub f g` は始域に全射を前合成すると f が g を経由するという条件。
H1（厳密鎖の長さ）、H2（交わりからの因数分解）、H4（拡大の存在）が未証明。
H3（鎖の上界から有限長と単一の像による表示を導く補題）は `proof_H3` で証明する。
`applications` の結論は可算な場合の `Applications`。任意の宇宙の原問題への
移行とプレタンナカ圏の構成はこの Lean 証明には含まれない。
-/

/-- H1. Bound strict local factorization chains for each fixed codomain. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Countable k]
    (C : PretannakianCat k) [Countable C.carrier]
    (D : Type 1) [Category.{0} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (F : C.carrier ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteColimits F],
  let I := 𝟙_ C.carrier
  let V := fun X => F.obj X ⟶ F.obj I
  let sub := fun {X Y Z : C.carrier} (f : F.obj X ⟶ F.obj Z) (g : F.obj Y ⟶ F.obj Z) =>
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ g
  (∀ (X Y Z : C.carrier) (p : Y ⟶ Z) (f : F.obj X ⟶ F.obj Z),
    Epi p → sub f (F.map p)) →
  (∀ X (f : V X), f ≠ 0 → sub (𝟙 _) f) →
  (∃ (U : C.carrier) (u : V U), ∀ R : ∀ X, Set (V X), 𝟙 _ ∈ R I → u ∈ R U →
    (∀ X (f g : V X), f ∈ R X → g ∈ R X → f + g ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), f ∈ R Y → F.map p ≫ f ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), Epi p → F.map p ≫ f ∈ R X → f ∈ R Y) →
    (∀ X Y (f : V X) (g : V Y), f ∈ R X → g ∈ R Y →
      δ F X Y ≫ (f ⊗ₘ g) ≫ μ F I I ≫ F.map (λ_ I).hom ∈ R (X ⊗ Y)) →
    ∀ X (f : V X), f ∈ R X) →
  ∀ Z : C.carrier, ∃ b : ℕ, ∀ (n : ℕ) (X : ℕ → C.carrier)
    (f : ∀ i, F.obj (X i) ⟶ F.obj Z),
    (∀ i < n, sub (f i) (f (i+1)) ∧ ¬ sub (f (i+1)) (f i)) → n ≤ b

/-- H2. Local factorization through both separate maps implies joint factorization. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Countable k]
    (C : PretannakianCat k) [Countable C.carrier]
    (D : Type 1) [Category.{0} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (F : C.carrier ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteColimits F],
  let I := 𝟙_ C.carrier
  let V := fun X => F.obj X ⟶ F.obj I
  let sub := fun {X Y Z : C.carrier} (f : F.obj X ⟶ F.obj Z) (g : F.obj Y ⟶ F.obj Z) =>
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ g
  (∀ (X Y Z : C.carrier) (p : Y ⟶ Z) (f : F.obj X ⟶ F.obj Z),
    Epi p → sub f (F.map p)) →
  (∀ X (f : V X), f ≠ 0 → sub (𝟙 _) f) →
  (∃ (U : C.carrier) (u : V U), ∀ R : ∀ X, Set (V X), 𝟙 _ ∈ R I → u ∈ R U →
    (∀ X (f g : V X), f ∈ R X → g ∈ R X → f + g ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), f ∈ R Y → F.map p ≫ f ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), Epi p → F.map p ≫ f ∈ R X → f ∈ R Y) →
    (∀ X Y (f : V X) (g : V Y), f ∈ R X → g ∈ R Y →
      δ F X Y ≫ (f ⊗ₘ g) ≫ μ F I I ≫ F.map (λ_ I).hom ∈ R (X ⊗ Y)) →
    ∀ X (f : V X), f ∈ R X) →
  ∀ (X Y Z W T : C.carrier) (f : F.obj X ⟶ F.obj Y) (g : F.obj Z ⟶ F.obj W)
    (h : F.obj T ⟶ F.obj (Y ⊗ W)),
  sub h (δ F X W ≫ (f ⊗ₘ 𝟙 _) ≫ μ F Y W) →
  sub h (δ F Y Z ≫ (𝟙 _ ⊗ₘ g) ≫ μ F Y W) →
  sub h (δ F X Z ≫ (f ⊗ₘ g) ≫ μ F Y W)

/-- H3. A chain bound gives finite height and a single map presenting each subobject. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] (C : PretannakianCat k) (D : Type 1)
    [Category.{0} D] [Abelian D] (F : C.carrier ⥤ D) [F.Additive] [F.PreservesEpimorphisms],
  let sub := fun {X Y Z : C.carrier} (f : F.obj X ⟶ F.obj Z) (g : F.obj Y ⟶ F.obj Z) =>
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ g
  (∀ (A B : D) (p : A ⟶ B), (∀ Z (t : F.obj Z ⟶ A), t ≫ p = 0) → p = 0) →
  (∀ X (Y Z : D) (f : F.obj X ⟶ Z) (q : Y ⟶ Z), Epi q →
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ q) →
  ∀ (Z : C.carrier) (b : ℕ),
  (∀ (n : ℕ) (X : ℕ → C.carrier) (f : ∀ i, F.obj (X i) ⟶ F.obj Z),
    (∀ i < n, sub (f i) (f (i+1)) ∧ ¬ sub (f (i+1)) (f i)) → n ≤ b) →
  Order.height (⊤ : Subobject (F.obj Z)) ≤ (b : ℕ∞) ∧
  ∀ S : Subobject (F.obj Z), ∃ (X : C.carrier) (f : F.obj X ⟶ F.obj Z), imageSubobject f = S

/-- H4. In the countable case, either obstruction produces a proper extension. -/
def H4 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Countable k]
    (C : PretannakianCat k) [Countable C.carrier],
  (¬ (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
    Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
      (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) ∨
    (∃ (A : PretannakianCat k) (_ : Countable A.carrier) (P Q : TensorFunctor A C),
      ¬ ∃ e : P.functor ≅ Q.functor, NatTrans.IsMonoidal e.hom)) →
  ∃ (D : Type 1) (_ : Category.{0} D) (_ : Abelian D) (_ : Linear k D)
    (_ : MonoidalCategory D) (_ : SymmetricCategory D) (_ : MonoidalPreadditive D)
    (_ : MonoidalLinear k D) (F : C.carrier ⥤ D) (_ : F.Braided) (_ : F.Additive)
    (_ : F.Linear k) (_ : F.Faithful) (_ : PreservesFiniteLimits F)
    (_ : PreservesFiniteColimits F),
  let I := 𝟙_ C.carrier
  let V := fun X => F.obj X ⟶ F.obj I
  (∃ X, ∃ f : V X, ∀ p : X ⟶ I, F.map p ≠ f) ∧
  (∀ f : V I, ∃ c : k, f = c • 𝟙 (F.obj I)) ∧
  (∀ (A B : D) (p : A ⟶ B), (∀ Z (t : F.obj Z ⟶ A), t ≫ p = 0) → p = 0) ∧
  (∀ X (Y Z : D) (f : F.obj X ⟶ Z) (q : Y ⟶ Z), Epi q →
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ q) ∧
  (∀ X (f : V X), f ≠ 0 → Epi f) ∧
  (∃ (U : C.carrier) (u : V U), ∀ R : ∀ X, Set (V X), 𝟙 _ ∈ R I → u ∈ R U →
    (∀ X (f g : V X), f ∈ R X → g ∈ R X → f + g ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), f ∈ R Y → F.map p ≫ f ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), Epi p → F.map p ≫ f ∈ R X → f ∈ R Y) →
    (∀ X Y (f : V X) (g : V Y), f ∈ R X → g ∈ R Y →
      δ F X Y ≫ (f ⊗ₘ g) ≫ μ F I I ≫ F.map (λ_ I).hom ∈ R (X ⊗ Y)) →
    ∀ X (f : V X), f ∈ R X)

theorem separate :
  ∀ (k : Type) [Field k] (C : PretannakianCat k) (D : Type 1) [Category.{0} D]
    [MonoidalCategory D] (F : C.carrier ⥤ D) [F.Monoidal],
  let sub := fun {X Y Z : C.carrier} (f : F.obj X ⟶ F.obj Z) (g : F.obj Y ⟶ F.obj Z) =>
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ g
  ∀ (X Y Z W T : C.carrier) (f : F.obj X ⟶ F.obj Y) (g : F.obj Z ⟶ F.obj W)
    (h : F.obj T ⟶ F.obj (Y ⊗ W)),
  sub h (δ F X Z ≫ (f ⊗ₘ g) ≫ μ F Y W) →
  sub h (δ F X W ≫ (f ⊗ₘ 𝟙 _) ≫ μ F Y W) ∧
  sub h (δ F Y Z ≫ (𝟙 _ ⊗ₘ g) ≫ μ F Y W) := by
  intro k _ C D _ _ F _ sub X Y Z W T f g h hp
  obtain ⟨R, p, he, t, ht⟩ := hp
  constructor
  · refine ⟨R, p, he, t ≫ δ F X Z ≫ (𝟙 _ ⊗ₘ g) ≫ μ F X W, ?_⟩
    rw [ht]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id]
  · refine ⟨R, p, he, t ≫ δ F X Z ≫ (f ⊗ₘ 𝟙 _) ≫ μ F Y Z, ?_⟩
    rw [ht]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id]

theorem local_preorder :
  ∀ (k : Type) [Field k] (C : PretannakianCat k) (D : Type 1) [Category.{0} D]
    (F : C.carrier ⥤ D),
  let sub := fun {X Y Z : C.carrier} (f : F.obj X ⟶ F.obj Z) (g : F.obj Y ⟶ F.obj Z) =>
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ g
  (∀ (X Y Z : C.carrier) (p : Y ⟶ Z) (f : F.obj X ⟶ F.obj Z),
    Epi p → sub f (F.map p)) →
  ∀ (X Y Z T : C.carrier) (f : F.obj X ⟶ F.obj T)
    (g : F.obj Y ⟶ F.obj T) (h : F.obj Z ⟶ F.obj T),
    sub f f ∧ (sub f g → sub g h → sub f h) := by
  intro k _ C D _ F sub lift X Y Z T f g h
  constructor
  · exact ⟨X, 𝟙 _, by infer_instance, 𝟙 _, by simp⟩
  · rintro ⟨A, p, hp, t, ht⟩ ⟨B, q, hq, u, hu⟩
    obtain ⟨W, r, hr, v, hv⟩ := lift A B Y q t hq
    refine ⟨W, r ≫ p, by infer_instance, v ≫ u, ?_⟩
    rw [Functor.map_comp, Category.assoc, ht, ← Category.assoc, hv,
      Category.assoc, hu, Category.assoc]

/-! ## From the two tests to subobjects in an abelian target -/

section Images

variable {k : Type} [Field k] {C : PretannakianCat k}
    {D : Type 1} [Category.{0} D] [Abelian D]
    (F : C.carrier ⥤ D)

def Sub {X Y Z : C.carrier} (f : F.obj X ⟶ F.obj Z) (g : F.obj Y ⟶ F.obj Z) : Prop :=
  ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ g

def LocalLift : Prop :=
  ∀ (X : C.carrier) (Y Z : D) (f : F.obj X ⟶ Z) (q : Y ⟶ Z),
    Epi q → ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ q

def Detect : Prop :=
  ∀ (A B : D) (p : A ⟶ B), (∀ (Z : C.carrier) (t : F.obj Z ⟶ A), t ≫ p = 0) → p = 0

lemma image_le {A B : D} (f : A ⟶ B) (S : Subobject B) :
    imageSubobject f ≤ S ↔ f ≫ cokernel.π S.arrow = 0 := by
  constructor
  · intro h
    have hzero : (imageSubobject f).arrow ≫ cokernel.π S.arrow = 0 := by
      rw [← Subobject.ofLE_arrow h, Category.assoc, cokernel.condition, comp_zero]
    exact (imageSubobject_arrow_comp f ▸
      (show (factorThruImageSubobject f ≫ (imageSubobject f).arrow) ≫ cokernel.π S.arrow = 0
        by rw [Category.assoc, hzero, comp_zero]))
  · intro h
    have hz : (imageSubobject f).arrow ≫ cokernel.π S.arrow = 0 := by
      apply (cancel_epi (factorThruImageSubobject f)).mp
      rw [← Category.assoc, imageSubobject_arrow_comp, h, comp_zero]
    exact Subobject.le_of_comm (Abelian.monoLift S.arrow _ hz) (Abelian.monoLift_comp _ _ hz)

lemma sub_iff [F.PreservesEpimorphisms] (lift : LocalLift F)
    {X Y Z : C.carrier} (f : F.obj X ⟶ F.obj Z) (g : F.obj Y ⟶ F.obj Z) :
    Sub F f g ↔ imageSubobject f ≤ imageSubobject g := by
  constructor
  · rintro ⟨W, p, hp, t, ht⟩
    rw [image_le]
    apply (cancel_epi (F.map p)).mp
    rw [← Category.assoc, ht, Category.assoc,
      (image_le g _).mp le_rfl, comp_zero, comp_zero]
  · intro h
    let f' := factorThruImageSubobject f ≫ Subobject.ofLE _ _ h
    obtain ⟨W, p, hp, t, ht⟩ := lift X _ _ f' (factorThruImageSubobject g) (by infer_instance)
    refine ⟨W, p, hp, t, ?_⟩
    have eq := congrArg (fun a => a ≫ (imageSubobject g).arrow) ht
    simpa only [f', Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp] using eq

lemma test_le (gen : Detect F) {A : D} (S T : Subobject A)
    (h : ∀ (X : C.carrier) (f : F.obj X ⟶ A), imageSubobject f ≤ S → imageSubobject f ≤ T) :
    S ≤ T := by
  have hz : S.arrow ≫ cokernel.π T.arrow = 0 := by
    apply gen
    intro X f
    rw [← Category.assoc, ← image_le]
    exact h X _ ((image_le _ _).mpr (by simp))
  exact Subobject.le_of_comm (Abelian.monoLift T.arrow _ hz) (Abelian.monoLift_comp _ _ hz)

abbrev Sample (Y : D) := Σ X : C.carrier, F.obj X ⟶ Y

lemma increase [F.Additive] (gen : Detect F) {Y : D} {S T : Subobject Y} (hst : S < T)
    (a : Sample F Y) (ha : imageSubobject a.2 ≤ S) :
    ∃ b : Sample F Y, imageSubobject a.2 < imageSubobject b.2 ∧ imageSubobject b.2 ≤ T := by
  have hex : ∃ (X : C.carrier) (f : F.obj X ⟶ Y),
      imageSubobject f ≤ T ∧ ¬ imageSubobject f ≤ S := by
    by_contra! h
    exact hst.not_ge (test_le F gen T S h)
  obtain ⟨X, f, hf, hn⟩ := hex
  let b : F.obj (a.1 ⊞ X) ⟶ Y := F.map biprod.fst ≫ a.2 + F.map biprod.snd ≫ f
  have h₁ : F.map biprod.inl ≫ b = a.2 := by
    simp [b, Preadditive.comp_add, ← Functor.map_comp_assoc]
  have h₂ : F.map biprod.inr ≫ b = f := by
    simp [b, Preadditive.comp_add, ← Functor.map_comp_assoc]
  have lt : imageSubobject a.2 < imageSubobject b := by
    apply lt_of_le_not_ge
    · exact h₁ ▸ imageSubobject_comp_le (F.map biprod.inl) b
    · intro hb
      have hfb : imageSubobject f ≤ imageSubobject b := by
        rw [← h₂]
        exact imageSubobject_comp_le _ _
      exact hn (hfb.trans (hb.trans ha))
  refine ⟨⟨_, b⟩, lt, (image_le b T).mpr ?_⟩
  simp only [b, Preadditive.add_comp, Category.assoc,
    (image_le a.2 T).mp (ha.trans hst.le), (image_le f T).mp hf, comp_zero, add_zero]

lemma approximate [F.Additive] (gen : Detect F) {Y : D} (s : ℕ → Subobject Y)
    (n : ℕ) (h : ∀ i < n, s i < s (i+1)) :
    ∃ x : ℕ → Sample F Y,
      (∀ i < n, imageSubobject (x i).2 < imageSubobject (x (i+1)).2) ∧
      imageSubobject (x n).2 ≤ s n := by
  induction n with
  | zero =>
    exact ⟨fun _ => ⟨𝟙_ C.carrier, 0⟩, by simp, (image_le _ _).mpr (by simp)⟩
  | succ n ih =>
    obtain ⟨a, ha, hsn⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b, hb, hbn⟩ := increase F gen (h n (by omega)) (a n) hsn
    let x : ℕ → Sample F Y := fun i => if i ≤ n then a i else b
    have left (i : ℕ) (hi : i ≤ n) : x i = a i := by simp [x, hi]
    have right : x (n+1) = b := by simp [x]
    refine ⟨x, ?_, by rw [right]; exact hbn⟩
    intro i hi
    by_cases he : i = n
    · subst i
      rw [left n le_rfl, right]
      exact hb
    · have hl : i < n := by omega
      rw [left i hl.le, left (i+1) hl]
      exact ha i hl

lemma height_of_bound [F.Additive] [F.PreservesEpimorphisms] (gen : Detect F)
    (lift : LocalLift F) (Z : C.carrier) (b : ℕ)
    (bound : ∀ (n : ℕ) (X : ℕ → C.carrier) (f : ∀ i, F.obj (X i) ⟶ F.obj Z),
      (∀ i < n, Sub F (f i) (f (i+1)) ∧ ¬ Sub F (f (i+1)) (f i)) → n ≤ b) :
    Order.height (⊤ : Subobject (F.obj Z)) ≤ (b : ℕ∞) := by
  apply Order.height_le_iff.mpr
  intro p _
  let s : ℕ → Subobject (F.obj Z) :=
    fun i => p ⟨min i p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hs : ∀ i < p.length, s i < s (i+1) := by
    intro i hi
    apply p.strictMono
    change min i p.length < min (i + 1) p.length
    omega
  obtain ⟨a, ha, _⟩ := approximate F gen s p.length hs
  apply ENat.natCast_le_natCast.mpr
  refine bound p.length (fun i => (a i).1) (fun i => (a i).2) ?_
  intro i hi
  exact ⟨(sub_iff F lift _ _).mpr (ha i hi).le,
    fun h => (ha i hi).not_ge ((sub_iff F lift _ _).mp h)⟩

/-- A finite-height subobject is already the image of one map from a generator. -/
lemma one_image [F.Additive] (gen : Detect F) {Y : D} (S : Subobject Y)
    (b : ℕ) (hb : Order.height S ≤ (b : ℕ∞)) :
    ∃ (X : C.carrier) (f : F.obj X ⟶ Y), imageSubobject f = S := by
  by_contra! hn
  have step (n : ℕ) : ∃ a : Sample F Y,
      imageSubobject a.2 ≤ S ∧ (n : ℕ∞) ≤ Order.height (imageSubobject a.2) := by
    induction n with
    | zero =>
      refine ⟨⟨𝟙_ C.carrier, 0⟩, (image_le _ _).mpr (by simp), ?_⟩
      simp
    | succ n ih =>
      obtain ⟨a, ha, h⟩ := ih
      have lt := lt_of_le_of_ne ha (hn a.1 a.2)
      obtain ⟨c, hc, hcs⟩ := increase F gen lt a le_rfl
      refine ⟨c, hcs, ?_⟩
      rw [Nat.cast_succ]
      exact (add_le_add_left h 1).trans (Order.height_add_one_le hc)
  obtain ⟨a, ha, h⟩ := step (b+1)
  exact (Nat.not_succ_le_self b) (ENat.natCast_le_natCast.mp
    (h.trans ((Order.height_mono ha).trans hb)))

variable [IsAlgClosed k] [Countable k] [Countable C.carrier]
  [Linear k D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  [F.Braided] [F.Additive] [F.Linear k] [F.Faithful] [PreservesFiniteColimits F]

omit [IsAlgClosed k] [Countable k] [Countable C.carrier]
    [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
    [SymmetricCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [Abelian D] [Linear k D] [MonoidalCategory D] in
lemma cover (lift : LocalLift F) (X Y Z : C.carrier)
    (p : Y ⟶ Z) (f : F.obj X ⟶ F.obj Z) (hp : Epi p) : Sub F f (F.map p) :=
  lift X _ _ f _ (by infer_instance)

def SimpleTest : Prop :=
  ∀ (X : C.carrier) (f : F.obj X ⟶ F.obj (𝟙_ C.carrier)), f ≠ 0 → Sub F (𝟙 _) f

def Generated : Prop :=
  let I := 𝟙_ C.carrier
  let V := fun X => F.obj X ⟶ F.obj I
  ∃ (U : C.carrier) (u : V U), ∀ R : ∀ X, Set (V X), 𝟙 _ ∈ R I → u ∈ R U →
    (∀ X (f g : V X), f ∈ R X → g ∈ R X → f + g ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), f ∈ R Y → F.map p ≫ f ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), Epi p → F.map p ≫ f ∈ R X → f ∈ R Y) →
    (∀ X Y (f : V X) (g : V Y), f ∈ R X → g ∈ R Y →
      δ F X Y ≫ (f ⊗ₘ g) ≫ μ F I I ≫ F.map (λ_ I).hom ∈ R (X ⊗ Y)) →
    ∀ X (f : V X), f ∈ R X

theorem bounded_height (h₁ : H1) (h₃ : H3) (gen : Detect F) (lift : LocalLift F)
    (hs : SimpleTest F) (hg : Generated F) (Z : C.carrier) :
    ∃ b : ℕ, Order.height (⊤ : Subobject (F.obj Z)) ≤ (b : ℕ∞) ∧
    ∀ S : Subobject (F.obj Z), ∃ (X : C.carrier) (f : F.obj X ⟶ F.obj Z), imageSubobject f = S := by
  obtain ⟨b, hb⟩ := h₁ k C D F (cover F lift) hs hg Z
  exact ⟨b, h₃ k C D F gen lift Z b hb⟩

theorem intersection (h₂ : H2) (gen : Detect F) (lift : LocalLift F)
    (hs : SimpleTest F) (hg : Generated F)
    (X Y Z W : C.carrier) (f : F.obj X ⟶ F.obj Y) (g : F.obj Z ⟶ F.obj W) :
    imageSubobject (δ F X Z ≫ (f ⊗ₘ g) ≫ μ F Y W) =
    imageSubobject (δ F X W ≫ (f ⊗ₘ 𝟙 _) ≫ μ F Y W) ⊓
    imageSubobject (δ F Y Z ≫ (𝟙 _ ⊗ₘ g) ≫ μ F Y W) := by
  apply le_antisymm
  · apply test_le F gen
    intro T t ht
    obtain ⟨hl, hr⟩ := separate k C D F X Y Z W T f g t ((sub_iff F lift _ _).mpr ht)
    exact le_inf ((sub_iff F lift _ _).mp hl) ((sub_iff F lift _ _).mp hr)
  · apply test_le F gen
    intro T t ht
    obtain ⟨hl, hr⟩ := le_inf_iff.mp ht
    exact (sub_iff F lift _ _).mp (h₂ k C D F (cover F lift) hs hg X Y Z W T f g t
      ((sub_iff F lift _ _).mpr hl) ((sub_iff F lift _ _).mpr hr))

end Images

theorem proof_H3 : H3 := by
  intro k _ C D _ _ F _ _ sub gen lift Z b hb
  have h := height_of_bound F gen lift Z b hb
  exact ⟨h, fun S => one_image F gen S b ((Order.height_mono le_top).trans h)⟩

/-- The intermediate conclusion, with finite heights and image intersection in D. -/
def Applications : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Countable k]
    (C : PretannakianCat k) [Countable C.carrier],
  (¬ (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
    Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
      (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) ∨
    (∃ (A : PretannakianCat k) (_ : Countable A.carrier) (P Q : TensorFunctor A C),
      ¬ ∃ e : P.functor ≅ Q.functor, NatTrans.IsMonoidal e.hom)) →
  ∃ (D : Type 1) (_ : Category.{0} D) (_ : Abelian D) (_ : Linear k D)
    (_ : MonoidalCategory D) (_ : SymmetricCategory D) (_ : MonoidalPreadditive D)
    (_ : MonoidalLinear k D) (F : C.carrier ⥤ D) (_ : F.Braided) (_ : F.Additive)
    (_ : F.Linear k) (_ : F.Faithful) (_ : PreservesFiniteLimits F)
    (_ : PreservesFiniteColimits F),
  ¬ F.Full ∧
  (∀ f : F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier), ∃ c : k, f = c • 𝟙 (F.obj (𝟙_ C.carrier))) ∧
  Detect F ∧ LocalLift F ∧ Generated F ∧
  (∀ X (f : F.obj X ⟶ F.obj (𝟙_ C.carrier)), f ≠ 0 → Epi f) ∧
  (∀ Z : C.carrier, ∃ b : ℕ, Order.height (⊤ : Subobject (F.obj Z)) ≤ (b : ℕ∞)) ∧
  (∀ (Z : C.carrier) (S : Subobject (F.obj Z)),
    ∃ (X : C.carrier) (f : F.obj X ⟶ F.obj Z), imageSubobject f = S) ∧
  (∀ (X Y Z W : C.carrier) (f : F.obj X ⟶ F.obj Y) (g : F.obj Z ⟶ F.obj W),
    imageSubobject (δ F X Z ≫ (f ⊗ₘ g) ≫ μ F Y W) =
    imageSubobject (δ F X W ≫ (f ⊗ₘ 𝟙 _) ≫ μ F Y W) ⊓
    imageSubobject (δ F Y Z ≫ (𝟙 _ ⊗ₘ g) ≫ μ F Y W))

theorem applications_of_tests (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) : Applications := by
  intro k _ _ _ C _ h
  obtain ⟨D, cd, ab, ld, md, sd, mp, ml, F, br, ad, li, fa, lim, col,
    ⟨X, f, hf⟩, scalar, gen, lift, epi, hg⟩ := h₄ k C h
  have hs : SimpleTest F := fun Y g hne => lift _ _ _ (𝟙 _) g (epi Y g hne)
  have bnd := bounded_height F h₁ h₃ gen lift hs hg
  refine ⟨D, cd, ab, ld, md, sd, mp, ml, F, br, ad, li, fa, lim, col, ?_,
    scalar, gen, lift, hg, epi, ?_, ?_, intersection F h₂ gen lift hs hg⟩
  · intro full
    exact hf (F.preimage f) (F.map_preimage f)
  · intro Z
    obtain ⟨b, hb, _⟩ := bnd Z
    exact ⟨b, hb⟩
  · intro Z
    obtain ⟨_, _, hS⟩ := bnd Z
    exact hS

theorem applications (h₁ : H1) (h₂ : H2) (h₄ : H4) : Applications :=
  applications_of_tests h₁ h₂ proof_H3 h₄

end OMA.S_arxiv_2306_09745.FreeTests

/-!
## 自由対象の商からの圧縮と、原問題への条件付き帰着

`Quotients` では F の像の商からなる充満部分圏を作る。射の像の交わりを使って
テンソル積による単射の保存を導き、表示の転置の核を商の双対とする。
この構成では左右のテンソル積が有限余極限を保つという条件を明示している。
`Extension` は上の可算な H4 にこの条件を加えた命題で、`regular` は可算な場合に適用する。

`Quotients.Split` はこの構成を任意の宇宙で使う別の4分割である。
H1 は像についての3結論、H2 は共通の非圧縮な圏の存在、H3 はここで証明する圧縮定理、
H4 は成長条件または関手の一意性が破れる場合の拡大の存在を述べる。
`of_three` は H1・H2・H4 を仮定して元の予想を導く。各仮定に宇宙変数が残る。
`fixed_zero` の場合は宇宙引数を固定した結論のみを主張する。
-/


open CategoryTheory CategoryTheory.Limits MonoidalCategory
open OMA.S_arxiv_2306_09745
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.FreeTests.Quotients

open ObjectProperty

universe u
variable {k : Type u} [Field k] {C : PretannakianCat k}
    {D : Type (u+1)} [Category.{u} D] [Abelian D]
    (F : C.carrier ⥤ D)

def Quot : ObjectProperty D := fun Y => ∃ X : C.carrier, ∃ p : F.obj X ⟶ Y, Epi p

def Covers : Prop :=
  ∀ (Z : C.carrier) (S : Subobject (F.obj Z)),
    ∃ (X : C.carrier) (f : F.obj X ⟶ F.obj Z), imageSubobject f = S

omit [Abelian D] in
lemma free (X : C.carrier) : Quot F (F.obj X) := ⟨X, 𝟙 _, by infer_instance⟩

lemma by_mono (c : Covers F) {Y : D} {Z : C.carrier} (i : Y ⟶ F.obj Z) [Mono i] :
    Quot F Y := by
  obtain ⟨X, f, e⟩ := c Z (Subobject.mk i)
  let a : (imageSubobject f : D) ≅ Y :=
    (Subobject.underlying.mapIso (eqToIso e)) ≪≫ Subobject.underlyingIso i
  exact ⟨X, factorThruImageSubobject f ≫ a.hom, by infer_instance⟩

lemma closed_sub (c : Covers F) : (Quot F).IsClosedUnderSubobjects where
  prop_of_mono {X Y} i _ h := by
    obtain ⟨Z, p, ep⟩ := h
    obtain ⟨W, f, ef⟩ := by_mono F c (pullback.fst p i)
    exact ⟨W, f ≫ pullback.snd p i, by infer_instance⟩

instance : (Quot F).IsClosedUnderQuotients where
  prop_of_epi {X Y} p _ h := by
    obtain ⟨Z, q, eq⟩ := h
    exact ⟨Z, q ≫ p, by infer_instance⟩

instance : (Quot F).ContainsZero :=
  ⟨_, isZero_zero D, 𝟙_ C.carrier, 0, by infer_instance⟩

instance : (Quot F).IsClosedUnderIsomorphisms where
  of_iso e h := (Quot F).prop_of_epi e.hom h

lemma closed_biprod [F.Additive] [PreservesFiniteLimits F] {X Y : D} (hX : Quot F X) (hY : Quot F Y) :
    Quot F (X ⊞ Y) := by
  obtain ⟨A, p, ep⟩ := hX
  obtain ⟨B, q, eq⟩ := hY
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  exact ⟨A ⊞ B, (F.mapBiprod A B).hom ≫ biprod.map p q, by infer_instance⟩

instance [F.Additive] [PreservesFiniteLimits F] :
    (Quot F).IsClosedUnderBinaryProducts := by
  apply IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨G, h⟩
  let e := (biprod.isoProd _ _) ≪≫ (HasLimit.isoOfNatIso (diagramIsoPair G)).symm
  exact (Quot F).prop_of_iso e (closed_biprod F (h _) (h _))

instance [F.Additive] [PreservesFiniteLimits F] :
    (Quot F).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

lemma abelian_quot [F.Additive] [PreservesFiniteLimits F] (c : Covers F) :
    Nonempty (Abelian (Quot F).FullSubcategory) := by
  have := closed_sub F c
  exact ⟨inferInstance⟩

lemma two_stage {A Y K : D} (p : A ⟶ Y) [Epi p] (q : K ⟶ kernel p) [Epi q] :
    Nonempty (cokernel (q ≫ kernel.ι p) ≅ Y) := by
  let f := q ≫ kernel.ι p
  have h : f ≫ p = 0 := by simp [f]
  have g : kernel.ι p ≫ cokernel.π f = 0 := by
    apply (cancel_epi q).mp
    rw [← Category.assoc, comp_zero]
    exact cokernel.condition f
  refine ⟨⟨cokernel.desc f p h, Abelian.epiDesc p (cokernel.π f) g, ?_, ?_⟩⟩
  · apply (cancel_epi (cokernel.π f)).mp
    rw [← Category.assoc, cokernel.π_desc, Abelian.comp_epiDesc, Category.comp_id]
  · apply (cancel_epi p).mp
    rw [← Category.assoc, Abelian.comp_epiDesc, cokernel.π_desc, Category.comp_id]

lemma small_quot (c : Covers F) : EssentiallySmall.{u} (Quot F).FullSubcategory := by
  have : EssentiallySmall.{u} C.carrier := C.isPretannakian.essentiallySmall
  let e := equivSmallModel.{u} C.carrier
  let G := e.inverse ⋙ F
  have lift {Y : D} (hy : Quot F Y) : ∃ X, ∃ p : G.obj X ⟶ Y, Epi p := by
    obtain ⟨A, p, hp⟩ := hy
    exact ⟨e.functor.obj A, F.map (e.unitIso.app A).inv ≫ p, by infer_instance⟩
  let T := Σ X Y : SmallModel.{u} C.carrier, G.obj X ⟶ G.obj Y
  let a : T → (Quot F).FullSubcategory :=
    fun t => ⟨cokernel t.2.2, e.inverse.obj t.2.1, cokernel.π t.2.2, by infer_instance⟩
  apply (essentiallySmall_iff _).mpr
  refine ⟨small_of_surjective (f := fun t => toSkeleton (a t)) ?_, inferInstance⟩
  intro s
  let y := (fromSkeleton (Quot F).FullSubcategory).obj s
  obtain ⟨B, p, ep⟩ := lift y.property
  obtain ⟨A, q, eq⟩ := lift (by_mono F c (Z := e.inverse.obj B) (kernel.ι p))
  obtain ⟨i⟩ := two_stage p q
  exact ⟨⟨A, B, q ≫ kernel.ι p⟩, toSkeleton_eq_iff.mpr ⟨(Quot F).isoMk i⟩⟩

lemma height_epi {X Y : D} (p : X ⟶ Y) [Epi p] :
    Order.height (⊤ : Subobject Y) ≤ Order.height (⊤ : Subobject X) := by
  let m := (Subobject.pullback p).obj
  have hs : StrictMono m := by
    intro S T h
    refine lt_of_le_not_ge ((Subobject.pullback p).monotone h.le) ?_
    intro hle
    apply h.not_ge
    have ht := Subobject.isPullback p T
    have hs := Subobject.isPullback p S
    have : Epi (Subobject.pullbackπ p T) := Abelian.epi_fst_of_isLimit _ _ ht.isLimit
    have hz : T.arrow ≫ cokernel.π S.arrow = 0 := by
      apply (cancel_epi (Subobject.pullbackπ p T)).mp
      rw [← Category.assoc, ht.w, ← Subobject.ofLE_arrow hle,
          Category.assoc _ _ p, ← hs.w]
      simp
    exact Subobject.le_of_comm (Abelian.monoLift S.arrow _ hz) (Abelian.monoLift_comp _ _ hz)
  exact (Order.height_le_height_apply_of_strictMono m hs ⊤).trans (Order.height_mono le_top)

lemma chain_conditions {A : Type*} [Category* A] (Y : A) (n : ℕ)
    (h : Order.height (⊤ : Subobject Y) ≤ (n : ℕ∞)) :
    IsArtinianObject Y ∧ IsNoetherianObject Y := by
  let r := fun S : Subobject Y => (Order.height S).toNat
  have hc (S : Subobject Y) : Order.height S < ⊤ :=
    lt_of_le_of_lt ((Order.height_mono le_top).trans h) (ENat.natCast_lt_top n)
  have he (S : Subobject Y) : (↑(r S) : ℕ∞) = Order.height S := ENat.natCast_toNat (hc S).ne
  have hm : StrictMono r := by
    intro S T hst
    rw [← ENat.natCast_lt_natCast, he, he]
    exact Order.height_strictMono hst (hc S)
  constructor
  · apply (isArtinianObject_iff_not_strictAnti _).mpr
    intro f hanti
    exact not_strictAnti_of_wellFoundedLT _ (hm.comp_strictAnti hanti)
  · apply (isNoetherianObject_iff_not_strictMono _).mpr
    intro f hmono
    have hl : n + 1 ≤ r (f (n+1)) := (hm.comp hmono).id_le (n+1)
    have hu : r (f (n+1)) ≤ n := by
      rw [← ENat.natCast_le_natCast, he]
      exact (Order.height_mono le_top).trans h
    exact Nat.not_succ_le_self n (hl.trans hu)

lemma height_map {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Faithful] [F.Additive] [F.PreservesMonomorphisms] (X : C) :
    Order.height (⊤ : Subobject X) ≤ Order.height (⊤ : Subobject (F.obj X)) := by
  let m := fun P : Subobject X => Subobject.mk (F.map P.arrow)
  have h : StrictMono m := by
    intro P Q hp
    refine lt_of_le_not_ge (Subobject.mk_le_mk_of_comm
      (F.map (Subobject.ofLE P Q hp.le)) ?_) ?_
    · rw [← F.map_comp, Subobject.ofLE_arrow]
    · intro hq
      have hz : Q.arrow ≫ cokernel.π P.arrow = 0 := by
        apply F.map_injective
        rw [Functor.map_comp, ← Subobject.ofMkLEMk_comp hq, Category.assoc,
          ← F.map_comp, cokernel.condition, F.map_zero, comp_zero, F.map_zero]
      exact hp.not_ge (Subobject.le_of_comm (Abelian.monoLift P.arrow Q.arrow hz)
        (Abelian.monoLift_comp _ _ hz))
  exact (Order.height_le_height_apply_of_strictMono m h ⊤).trans
    (Order.height_mono le_top)

def Bounded : Prop :=
  ∀ Z : C.carrier, ∃ b : ℕ, Order.height (⊤ : Subobject (F.obj Z)) ≤ (b : ℕ∞)

lemma finite_quot [F.Additive] [PreservesFiniteLimits F] [(Quot F).IsClosedUnderSubobjects]
    (bnd : Bounded F) (X : (Quot F).FullSubcategory) :
    IsArtinianObject X ∧ IsNoetherianObject X := by
  obtain ⟨Z, p, hp⟩ := X.property
  obtain ⟨n, hn⟩ := bnd Z
  have := (Quot F).preservesMonomorphisms_ι_of_isNormalEpiCategory
  exact chain_conditions X n ((height_map (Quot F).ι X).trans ((height_epi p).trans hn))

section Monoidal
variable [MonoidalCategory D] [SymmetricCategory D] [F.Braided]

omit [Abelian D] in
lemma monoidal_quot
    (tens : ∀ {A B Y Z : D} (p : A ⟶ B) (q : Y ⟶ Z), Epi p → Epi q → Epi (p ⊗ₘ q)) :
    (Quot F).IsMonoidal where
  prop_unit := ⟨𝟙_ C.carrier, η F, by infer_instance⟩
  prop_tensor X Y hx hy := by
    obtain ⟨A, p, hp⟩ := hx
    obtain ⟨B, q, hq⟩ := hy
    have := tens p q hp hq
    exact ⟨A ⊗ B, δ F A B ≫ (p ⊗ₘ q), by infer_instance⟩

omit [Abelian D] in
lemma braided_lift [(Quot F).IsMonoidal] :
    Nonempty ((Quot F).lift F (free F)).Braided := by
  let G := (Quot F).lift F (free F)
  let data : G.CoreMonoidal := {
    εIso := (Quot F).isoMk (Functor.Monoidal.εIso F)
    μIso := fun X Y => (Quot F).isoMk (Functor.Monoidal.μIso F X Y)
    μIso_hom_natural_left := fun f X => hom_ext _ (μ_natural_left F f X)
    μIso_hom_natural_right := fun X f => hom_ext _ (μ_natural_right F X f)
    associativity := fun X Y Z => hom_ext _ (Functor.LaxMonoidal.associativity F X Y Z)
    left_unitality := fun X => hom_ext _ (Functor.LaxMonoidal.left_unitality F X)
    right_unitality := fun X => hom_ext _ (Functor.LaxMonoidal.right_unitality F X) }
  let _ : G.Monoidal := data.toMonoidal
  change Nonempty G.Braided
  exact ⟨⟨fun X Y => hom_ext _ (Functor.LaxBraided.braided (F := F) X Y)⟩⟩

variable [Linear k D] [F.Linear k] [F.Faithful]

lemma scalar_quot [(Quot F).IsMonoidal]
    (scalar : ∀ f : F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier), ∃ c : k,
      f = c • 𝟙 (F.obj (𝟙_ C.carrier))) :
    Function.Bijective (fun c : k => c • 𝟙 (𝟙_ (Quot F).FullSubcategory)) := by
  constructor
  · intro a b h
    have hab : a • 𝟙 (𝟙_ D) = b • 𝟙 (𝟙_ D) :=
      congrArg (fun x => (Quot F).ι.map x) h
    apply C.isPretannakian.endUnit_bijective.1
    apply F.map_injective
    change F.map (a • 𝟙 (𝟙_ C.carrier)) = F.map (b • 𝟙 (𝟙_ C.carrier))
    rw [F.map_smul, F.map_smul, F.map_id]
    simpa only [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.η_ε] using congrArg (fun x => η F ≫ x ≫ ε F) hab
  · intro f
    let t : 𝟙_ D ⟶ 𝟙_ D := f.hom
    obtain ⟨c, hc⟩ := scalar (η F ≫ t ≫ ε F)
    refine ⟨c, hom_ext _ ?_⟩
    change c • 𝟙 (𝟙_ D) = t
    simpa only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.ε_η_assoc, Functor.Monoidal.ε_η, Category.comp_id] using
      congrArg (fun x => ε F ≫ x ≫ η F) hc.symm

def Duals : Prop :=
  ∀ Y : D, Quot F Y → ∃ Z : D, Quot F Z ∧ Nonempty (ExactPairing Y Z)

omit [Abelian D] [F.Braided] [SymmetricCategory D] [Linear k D] [F.Linear k] [F.Faithful] in
lemma rigid_quot [(Quot F).IsMonoidal] (du : Duals F) :
    Nonempty (RightRigidCategory (Quot F).FullSubcategory) := by
  have hd (Y : (Quot F).FullSubcategory) : Nonempty (HasRightDual Y) := by
    obtain ⟨Z, hZ, ⟨e⟩⟩ := du _ Y.property
    let W : (Quot F).FullSubcategory := ⟨Z, hZ⟩
    let t : ExactPairing Y W := ⟨(Quot F).homMk e.coevaluation', (Quot F).homMk e.evaluation',
      hom_ext _ e.coevaluation_evaluation', hom_ext _ e.evaluation_coevaluation'⟩
    exact ⟨{ rightDual := W, exact := t }⟩
  exact ⟨{ rightDual := fun Y => Classical.choice (hd Y) }⟩

variable [MonoidalPreadditive D] [MonoidalLinear k D]
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem compression (c : Covers F) (bnd : Bounded F)
    (tens : ∀ {A B Y Z : D} (p : A ⟶ B) (q : Y ⟶ Z), Epi p → Epi q → Epi (p ⊗ₘ q))
    (du : Duals F)
    (scalar : ∀ f : F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier), ∃ a : k,
      f = a • 𝟙 (F.obj (𝟙_ C.carrier))) (nf : ¬ F.Full) :
    ¬ Incompressible C := by
  intro hi
  have := closed_sub F c
  have := monoidal_quot F tens
  obtain ⟨rig⟩ := rigid_quot F du
  let P := Quot F
  let pt : IsPretannakian k P.FullSubcategory := {
    essentiallySmall := small_quot F c
    endUnit_bijective := scalar_quot F scalar
    finiteLength := finite_quot F bnd }
  let T : PretannakianCat k := { carrier := P.FullSubcategory }
  let G := P.lift F (free F)
  obtain ⟨br⟩ := braided_lift F
  have ad : G.Additive := ⟨fun {X Y f g} => hom_ext _ (F.map_add (f := f) (g := g))⟩
  have li : G.Linear k := ⟨fun f r => hom_ext _ (F.map_smul r f)⟩
  have fl : PreservesFiniteLimits (G ⋙ P.ι) := inferInstanceAs (PreservesFiniteLimits F)
  have fc : PreservesFiniteColimits (G ⋙ P.ι) := inferInstanceAs (PreservesFiniteColimits F)
  have := preservesFiniteLimits_of_reflects_of_preserves G P.ι
  have := preservesFiniteColimits_of_reflects_of_preserves G P.ι
  let L : TensorFunctor C T := { functor := G }
  have : G.Full := (hi T L).1
  apply nf
  exact inferInstanceAs (G ⋙ P.ι).Full

end Monoidal

section Pairs
variable [MonoidalCategory D]

omit [Abelian D] in
lemma map_pair_aux [F.Monoidal] (X Y : C.carrier) [ExactPairing X Y]
    (d : F.obj Y ⊗ F.obj X ⟶ 𝟙_ D) (c : 𝟙_ D ⟶ F.obj X ⊗ F.obj Y)
    (hd : F.map (ε_ X Y) = δ F _ _ ≫ d ≫ ε F)
    (hc : F.map (η_ X Y) = η F ≫ c ≫ μ F _ _) :
    Nonempty (ExactPairing (F.obj X) (F.obj Y)) := by
  refine ⟨⟨c, d, ?_, ?_⟩⟩
  · have h := congrArg F.map (ExactPairing.coevaluation_evaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, hd, hc] at h
    simp at h
    rw [Functor.LaxMonoidal.right_unitality F, Functor.OplaxMonoidal.oplax_left_unitality F]
    simpa using congrArg (fun a => F.obj Y ◁ ε F ≫ μ F Y _ ≫ a ≫
      δ F _ Y ≫ η F ▷ F.obj Y) h
  · have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, hd, hc] at h
    simp at h
    rw [Functor.LaxMonoidal.left_unitality F, Functor.OplaxMonoidal.oplax_right_unitality F]
    simpa using congrArg (fun a => ε F ▷ F.obj X ≫ μ F _ X ≫ a ≫
      δ F X _ ≫ F.obj X ◁ η F) h

omit [Abelian D] in
lemma free_pair [F.Monoidal] (X : C.carrier) :
    Nonempty (ExactPairing (F.obj X) (F.obj (Xᘁ))) :=
  map_pair_aux F X (Xᘁ) (μ F _ _ ≫ F.map (ε_ X (Xᘁ)) ≫ η F)
    (ε F ≫ F.map (η_ X (Xᘁ)) ≫ δ F _ _) (by simp) (by simp)

omit [Abelian D] in
lemma descend_pair {A B Q R : D} [ExactPairing A B] (p : A ⟶ Q) [Epi p]
    (i : R ⟶ B) [Mono i] (c : 𝟙_ D ⟶ Q ⊗ R) (d : R ⊗ Q ⟶ 𝟙_ D)
    (hc : c ≫ Q ◁ i = η_ A B ≫ p ▷ B) (hd : R ◁ p ≫ d = i ▷ A ≫ ε_ A B) :
    Nonempty (ExactPairing Q R) := by
  refine ⟨⟨c, d, ?_, ?_⟩⟩
  · have : Mono (𝟙_ D ◁ i) := mono_of_mono_fac (leftUnitor_naturality i)
    apply (cancel_mono (𝟙_ D ◁ i)).mp
    simp only [Category.assoc]
    rw [← whisker_exchange d i, ← associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, hd, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, ExactPairing.coevaluation_evaluation,
      rightUnitor_naturality_assoc, leftUnitor_inv_naturality]
  · have : Epi (𝟙_ D ◁ p) := epi_of_epi_fac (leftUnitor_inv_naturality p).symm
    apply (cancel_epi (𝟙_ D ◁ p)).mp
    rw [whisker_exchange_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hd, MonoidalCategory.whiskerLeft_comp,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, hc, comp_whiskerRight,
      Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
      ExactPairing.evaluation_coevaluation_assoc, leftUnitor_naturality_assoc,
      rightUnitor_inv_naturality]

end Pairs

section Flat
def Below {A B Y : D} (f : A ⟶ Y) (g : B ⟶ Y) : Prop :=
  ∀ (T : D) (h : Y ⟶ T), g ≫ h = 0 → f ≫ h = 0

lemma below_iff {A B Y : D} (f : A ⟶ Y) (g : B ⟶ Y) :
    Below f g ↔ imageSubobject f ≤ imageSubobject g := by
  constructor
  · intro h
    let p := (imageSubobject g).arrow
    have hh : g ≫ cokernel.π p = 0 := by
      exact (congrArg (fun a => a ≫ cokernel.π p) (imageSubobject_arrow_comp g).symm).trans
        (show (factorThruImageSubobject g ≫ p) ≫ cokernel.π p = 0 by
          rw [Category.assoc, cokernel.condition, comp_zero])
    have hz : (imageSubobject f).arrow ≫ cokernel.π p = 0 := by
      apply (cancel_epi (factorThruImageSubobject f)).mp
      rw [← Category.assoc, imageSubobject_arrow_comp, h _ _ hh, comp_zero]
    exact Subobject.le_of_comm (Abelian.monoLift p _ hz) (Abelian.monoLift_comp _ _ hz)
  · intro h T b hb
    have hz : (imageSubobject g).arrow ≫ b = 0 := by
      apply (cancel_epi (factorThruImageSubobject g)).mp
      rw [← Category.assoc, imageSubobject_arrow_comp, hb, comp_zero]
    rw [← imageSubobject_arrow_comp f, ← Subobject.ofLE_arrow h,
      Category.assoc, Category.assoc, hz, comp_zero, comp_zero]

lemma below_lift {A B Y : D} (f : A ⟶ Y) (g : B ⟶ Y) (h : Below f g) :
    ∃ (T : D) (p : T ⟶ A) (_ : Epi p) (q : T ⟶ B), p ≫ f = q ≫ g := by
  let t := factorThruImageSubobject f ≫ Subobject.ofLE _ _ ((below_iff f g).mp h)
  let q := factorThruImageSubobject g
  refine ⟨_, pullback.fst t q, by infer_instance, pullback.snd t q, ?_⟩
  have he := congrArg (fun a => a ≫ (imageSubobject g).arrow) (pullback.condition (f := t) (g := q))
  simpa only [t, q, Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp] using he

lemma map_desc (G : D ⥤ D) [G.Additive] [PreservesFiniteColimits G]
    {A Y Z : D} (p : A ⟶ Y) [Epi p] (h : G.obj A ⟶ Z)
    (hz : G.map (kernel.ι p) ≫ h = 0) :
    ∃ t : G.obj Y ⟶ Z, G.map p ≫ t = h := by
  have hh := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p)
  let a := CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _ hh G) h hz
  exact ⟨a.1, a.2⟩

variable [MonoidalCategory D] [F.Monoidal]

def Meet : Prop :=
  ∀ (X Y Z W : C.carrier) (f : F.obj X ⟶ F.obj Y) (g : F.obj Z ⟶ F.obj W),
    imageSubobject (δ F X Z ≫ (f ⊗ₘ g) ≫ μ F Y W) =
    imageSubobject (δ F X W ≫ (f ⊗ₘ 𝟙 _) ≫ μ F Y W) ⊓
    imageSubobject (δ F Y Z ≫ (𝟙 _ ⊗ₘ g) ≫ μ F Y W)

lemma combine (meet : Meet F) {X Y Z W : C.carrier} (f : F.obj X ⟶ F.obj Y)
    (g : F.obj Z ⟶ F.obj W) {T : D} (t : T ⟶ F.obj Y ⊗ F.obj W)
    (hl : Below t (f ▷ F.obj W)) (hr : Below t (F.obj Y ◁ g)) :
    Below t (f ⊗ₘ g) := by
  have hs : Below (t ≫ μ F Y W) (δ F X Z ≫ (f ⊗ₘ g) ≫ μ F Y W) := by
    rw [below_iff, meet, le_inf_iff, ← below_iff, ← below_iff]
    constructor
    · intro U s h
      rw [tensorHom_id, Category.assoc, Category.assoc] at h
      rw [Category.assoc]
      exact hl _ _ ((cancel_epi (δ F X W)).mp (by rw [h, comp_zero]))
    · intro U s h
      rw [id_tensorHom, Category.assoc, Category.assoc] at h
      rw [Category.assoc]
      exact hr _ _ ((cancel_epi (δ F Y Z)).mp (by rw [h, comp_zero]))
  intro U s h
  simpa only [Category.assoc, Functor.Monoidal.μ_δ_assoc] using
    hs _ (δ F Y W ≫ s) (by simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, h, comp_zero])

variable [MonoidalPreadditive D] [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]

/-- Intersections in free objects suffice to preserve these monomorphisms. -/
lemma quotient_mono (cv : Covers F) (meet : Meet F) {Y W : C.carrier} {Q A : D}
    (p : F.obj Y ⟶ Q) [Epi p] (i : A ⟶ F.obj W) [Mono i] :
    Mono (Q ◁ i) := by
  obtain ⟨X, a, ea⟩ := by_mono F cv (kernel.ι p)
  obtain ⟨Z, b, eb⟩ := by_mono F cv i
  obtain ⟨pr⟩ := free_pair F Y
  have m : Mono (F.obj Y ◁ i) := by
    have := (tensorLeftAdjunction (F.obj Y) (F.obj (Yᘁ))).isRightAdjoint
    exact (tensorLeft (F.obj Y)).map_mono i
  let f := a ≫ kernel.ι p
  let g := b ≫ i
  have ep : Epi (p ▷ A) := (tensorRight A).map_epi p
  apply Preadditive.mono_of_cancel_zero
  intro T t ht
  let z := pullback.fst (p ▷ A) t
  let y := pullback.snd (p ▷ A) t
  have hy : z ≫ p ▷ A = y ≫ t := pullback.condition
  have hl : Below (z ≫ F.obj Y ◁ i) (f ▷ F.obj W) := by
    intro U u hu
    have ea' : Epi (a ▷ F.obj W) := (tensorRight (F.obj W)).map_epi a
    rw [show f = a ≫ kernel.ι p from rfl, comp_whiskerRight, Category.assoc] at hu
    have hz : kernel.ι p ▷ F.obj W ≫ u = 0 :=
      (cancel_epi (a ▷ F.obj W)).mp (by rw [hu, comp_zero])
    obtain ⟨v, hv⟩ := map_desc (tensorRight (F.obj W)) p u hz
    change p ▷ F.obj W ≫ v = u at hv
    rw [← hv, Category.assoc, whisker_exchange_assoc, ← Category.assoc, hy,
      Category.assoc, ← Category.assoc t, ht, zero_comp, comp_zero]
  have hr : Below (z ≫ F.obj Y ◁ i) (F.obj Y ◁ g) := by
    intro U u hu
    have eb' : Epi (F.obj Y ◁ b) := (tensorLeft (F.obj Y)).map_epi b
    rw [show g = b ≫ i from rfl, MonoidalCategory.whiskerLeft_comp, Category.assoc] at hu
    rw [Category.assoc, (cancel_epi (F.obj Y ◁ b)).mp
      (show F.obj Y ◁ b ≫ F.obj Y ◁ i ≫ u = F.obj Y ◁ b ≫ 0 by rw [hu, comp_zero]), comp_zero]
  obtain ⟨V, r, er, s, hs⟩ := below_lift _ _ (combine F meet f g _ hl hr)
  rw [MonoidalCategory.tensorHom_def, show g = b ≫ i from rfl,
    MonoidalCategory.whiskerLeft_comp] at hs
  simp only [← Category.assoc] at hs
  have h := (cancel_mono (F.obj Y ◁ i)).mp hs
  apply (cancel_epi y).mp
  apply (cancel_epi r).mp
  rw [← hy, ← Category.assoc, h, Category.assoc, whisker_exchange,
    ← Category.assoc, Category.assoc s, ← comp_whiskerRight, show f = a ≫ kernel.ι p from rfl,
    Category.assoc a, kernel.condition, comp_zero, MonoidalPreadditive.zero_whiskerRight,
    comp_zero, zero_comp, comp_zero, comp_zero]

lemma quotient_lift (cv : Covers F) (meet : Meet F) {Y W Z : C.carrier} {Q T : D}
    (p : F.obj Y ⟶ Q) [Epi p] (f : F.obj W ⟶ F.obj Z)
    (a : T ⟶ Q ⊗ F.obj W) (ha : a ≫ Q ◁ f = 0) :
    ∃ b : T ⟶ Q ⊗ kernel f, b ≫ Q ◁ kernel.ι f = a := by
  let G := tensorLeft Q
  let i := G.map (kernel.ι f)
  have m : Mono i := quotient_mono F cv meet p (kernel.ι f)
  have mj : Mono (G.map (image.ι f)) := quotient_mono F cv meet p (image.ι f)
  have hz : a ≫ G.map (factorThruImage f) = 0 := by
    apply (cancel_mono (G.map (image.ι f))).mp
    rw [Category.assoc, ← Functor.map_comp, image.fac, zero_comp]
    exact ha
  have hh : kernel.ι (factorThruImage f) ≫ f = 0 := by
    exact (congrArg (fun t => kernel.ι (factorThruImage f) ≫ t) (image.fac f).symm).trans
      (by rw [← Category.assoc, kernel.condition, zero_comp])
  have hk : G.map (kernel.ι (factorThruImage f)) ≫ cokernel.π i = 0 := by
    let l := kernel.lift f _ hh
    have e : G.map l ≫ i = G.map (kernel.ι (factorThruImage f)) := by
      dsimp only [i, l]
      rw [← Functor.map_comp, kernel.lift_ι]
    rw [← e, Category.assoc, cokernel.condition, comp_zero]
  obtain ⟨t, ht⟩ := map_desc G _ _ hk
  have h : a ≫ cokernel.π i = 0 := by rw [← ht, ← Category.assoc, hz, zero_comp]
  exact ⟨Abelian.monoLift i a h, Abelian.monoLift_comp i a h⟩



end Flat

section Construction

variable [MonoidalCategory D] [F.Monoidal] [MonoidalPreadditive D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]

/-- Use the kernel of the transpose of a presentation as a right dual. -/
lemma duals_of_meet (cv : Covers F) (meet : Meet F) : Duals F := by
  rintro Q ⟨Y, p, hp⟩
  obtain ⟨X, a, ha⟩ := by_mono F cv (kernel.ι p)
  obtain ⟨pa⟩ := free_pair F X
  obtain ⟨pb⟩ := free_pair F Y
  let dx : HasRightDual (F.obj X) := { rightDual := F.obj (Xᘁ), exact := pa }
  let dy : HasRightDual (F.obj Y) := { rightDual := F.obj (Yᘁ), exact := pb }
  let f := a ≫ kernel.ι p
  let g : F.obj (Yᘁ) ⟶ F.obj (Xᘁ) := fᘁ
  let i := kernel.ι g
  have hp0 : f ≫ p = 0 := by simp [f]
  have hc : (η_ (F.obj Y) ((F.obj Y)ᘁ) ≫ p ▷ ((F.obj Y)ᘁ)) ≫ Q ◁ g = 0 := by
    rw [Category.assoc, ← whisker_exchange, ← Category.assoc]
    change (η_ (F.obj Y) ((F.obj Y)ᘁ) ≫ F.obj Y ◁ (fᘁ)) ≫ p ▷ ((F.obj X)ᘁ) = 0
    rw [coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight,
      hp0, MonoidalPreadditive.zero_whiskerRight, comp_zero]
  obtain ⟨c, hc'⟩ := quotient_lift F cv meet p g _ hc
  have hd : kernel g ◁ kernel.ι p ≫ i ▷ F.obj Y ≫ ε_ (F.obj Y) ((F.obj Y)ᘁ) = 0 := by
    have : Epi (kernel g ◁ a) := (tensorLeft (kernel g)).map_epi a
    apply (cancel_epi (kernel g ◁ a)).mp
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, comp_zero]
    change kernel g ◁ f ≫ i ▷ F.obj Y ≫ ε_ (F.obj Y) ((F.obj Y)ᘁ) = 0
    rw [whisker_exchange_assoc]
    change i ▷ F.obj X ≫ (F.obj Y)ᘁ ◁ f ≫ ε_ (F.obj Y) ((F.obj Y)ᘁ) = 0
    rw [← rightAdjointMate_comp_evaluation f, ← Category.assoc,
      ← comp_whiskerRight, show i ≫ fᘁ = 0 from kernel.condition g,
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
  obtain ⟨d, hd'⟩ := map_desc (tensorLeft (kernel g)) p _ hd
  exact ⟨kernel g, by_mono F cv i, descend_pair p i c d hc' hd'⟩

end Construction

section Main

variable [Linear k D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
  [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The exactness and image hypotheses yield an honest pretannakian target. -/
theorem compression_of_meet (cv : Covers F) (bnd : Bounded F) (meet : Meet F)
    (scalar : ∀ f : F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier), ∃ a : k,
      f = a • 𝟙 (F.obj (𝟙_ C.carrier))) (nf : ¬ F.Full) :
    ¬ Incompressible C := by
  apply compression F cv bnd _ (duals_of_meet F cv meet) scalar nf
  intro A B Y Z p q hp hq
  have : Epi (p ▷ Y) := (tensorRight Y).map_epi p
  have : Epi (B ◁ q) := (tensorLeft B).map_epi q
  rw [MonoidalCategory.tensorHom_def]
  infer_instance

end Main

def Extension : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Countable k]
    (C : PretannakianCat k) [Countable C.carrier],
  (¬ (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
    Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
      (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) ∨
    (∃ (A : PretannakianCat k) (_ : Countable A.carrier) (P Q : TensorFunctor A C),
      ¬ ∃ e : P.functor ≅ Q.functor, NatTrans.IsMonoidal e.hom)) →
  ∃ (D : Type 1) (_ : Category.{0} D) (_ : Abelian D) (_ : Linear k D)
    (_ : MonoidalCategory D) (_ : SymmetricCategory D) (_ : MonoidalPreadditive D)
    (_ : MonoidalLinear k D)
    (_ : ∀ X : D, PreservesFiniteColimits (tensorLeft X))
    (_ : ∀ X : D, PreservesFiniteColimits (tensorRight X))
    (F : C.carrier ⥤ D) (_ : F.Braided) (_ : F.Additive)
    (_ : F.Linear k) (_ : F.Faithful) (_ : PreservesFiniteLimits F)
    (_ : PreservesFiniteColimits F),
  let I := 𝟙_ C.carrier
  let V := fun X => F.obj X ⟶ F.obj I
  (∃ X, ∃ f : V X, ∀ p : X ⟶ I, F.map p ≠ f) ∧
  (∀ f : V I, ∃ c : k, f = c • 𝟙 (F.obj I)) ∧
  (∀ (A B : D) (p : A ⟶ B), (∀ Z (t : F.obj Z ⟶ A), t ≫ p = 0) → p = 0) ∧
  (∀ X (Y Z : D) (f : F.obj X ⟶ Z) (q : Y ⟶ Z), Epi q →
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ q) ∧
  (∀ X (f : V X), f ≠ 0 → Epi f) ∧
  (∃ (U : C.carrier) (u : V U), ∀ R : ∀ X, Set (V X), 𝟙 _ ∈ R I → u ∈ R U →
    (∀ X (f g : V X), f ∈ R X → g ∈ R X → f + g ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), f ∈ R Y → F.map p ≫ f ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), Epi p → F.map p ≫ f ∈ R X → f ∈ R Y) →
    (∀ X Y (f : V X) (g : V Y), f ∈ R X → g ∈ R Y →
      δ F X Y ≫ (f ⊗ₘ g) ≫ μ F I I ≫ F.map (λ_ I).hom ∈ R (X ⊗ Y)) →
    ∀ X (f : V X), f ∈ R X)

def Regular : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Countable k]
    (C : PretannakianCat k) [Countable C.carrier], Incompressible C →
  (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
    Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
      (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) ∧
  ∀ (A : PretannakianCat k) [Countable A.carrier] (P Q : TensorFunctor A C),
    ∃ e : P.functor ≅ Q.functor, NatTrans.IsMonoidal e.hom

theorem regular_of_tests (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : Extension) : Regular := by
  intro k _ _ _ C _ hi
  by_contra bad
  have obs : (¬ (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
      Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
        (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) ∨
      (∃ (A : PretannakianCat k) (_ : Countable A.carrier) (P Q : TensorFunctor A C),
        ¬ ∃ e : P.functor ≅ Q.functor, NatTrans.IsMonoidal e.hom)) := by
    by_contra hn
    exact bad ⟨Classical.byContradiction fun h => hn (Or.inl h),
      fun A _ P Q => Classical.byContradiction fun h => hn (Or.inr ⟨A, inferInstance, P, Q, h⟩)⟩
  obtain ⟨D, cd, ab, ld, md, sd, mp, ml, tl, tr, F, br, ad, li, fa, lim, col,
    ⟨X, f, hf⟩, scalar, gen, lift, epi, hg⟩ := h₄ k C obs
  have hs : SimpleTest F := fun Y g hne => lift _ _ _ (𝟙 _) g (epi Y g hne)
  have bnd := bounded_height F h₁ h₃ gen lift hs hg
  have cv : Covers F := by
    intro Z
    obtain ⟨_, _, hZ⟩ := bnd Z
    exact hZ
  have ht : Bounded F := by
    intro Z
    obtain ⟨b, hb, _⟩ := bnd Z
    exact ⟨b, hb⟩
  exact compression_of_meet F cv ht (intersection F h₂ gen lift hs hg) scalar
    (fun full => hf (F.preimage f) (F.map_preimage f)) hi

theorem regular (h₁ : H1) (h₂ : H2) (h₄ : Extension) : Regular :=
  regular_of_tests h₁ h₂ proof_H3 h₄

namespace Split

def H1 : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (C : PretannakianCat k)
    (D : Type (u + 1)) [Category.{u} D] [Abelian D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : D, PreservesFiniteColimits (tensorRight X)]
    (F : C.carrier ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F],
  let I := 𝟙_ C.carrier
  let V := fun X => F.obj X ⟶ F.obj I
  (∀ (A B : D) (p : A ⟶ B), (∀ Z (t : F.obj Z ⟶ A), t ≫ p = 0) → p = 0) →
  (∀ X (Y Z : D) (f : F.obj X ⟶ Z) (q : Y ⟶ Z), Epi q →
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ q) →
  (∀ X (f : V X), f ≠ 0 → Epi f) →
  (∃ (U : C.carrier) (u : V U), ∀ R : ∀ X, Set (V X), 𝟙 _ ∈ R I → u ∈ R U →
    (∀ X (f g : V X), f ∈ R X → g ∈ R X → f + g ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), f ∈ R Y → F.map p ≫ f ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), Epi p → F.map p ≫ f ∈ R X → f ∈ R Y) →
    (∀ X Y (f : V X) (g : V Y), f ∈ R X → g ∈ R Y →
      δ F X Y ≫ (f ⊗ₘ g) ≫ μ F I I ≫ F.map (λ_ I).hom ∈ R (X ⊗ Y)) →
    ∀ X (f : V X), f ∈ R X) →
  (∀ Z : C.carrier, ∃ b : ℕ, Order.height (⊤ : Subobject (F.obj Z)) ≤ (b : ℕ∞)) ∧
  (∀ (Z : C.carrier) (S : Subobject (F.obj Z)),
    ∃ (X : C.carrier) (f : F.obj X ⟶ F.obj Z), imageSubobject f = S) ∧
  ∀ (X Y Z W : C.carrier) (f : F.obj X ⟶ F.obj Y) (g : F.obj Z ⟶ F.obj W),
    imageSubobject (δ F X Z ≫ (f ⊗ₘ g) ≫ μ F Y W) =
    imageSubobject (δ F X W ≫ (f ⊗ₘ 𝟙 _) ≫ μ F Y W) ⊓
    imageSubobject (δ F Y Z ≫ (𝟙 _ ⊗ₘ g) ≫ μ F Y W)

def H2 : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (C A B : PretannakianCat k),
  (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
    Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
      (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) →
  TensorFunctor A C → ∀ P : TensorFunctor A B, P.IsSurjective →
  ∃ E : PretannakianCat k, Incompressible E ∧ Nonempty (TensorFunctor C E) ∧
    Nonempty (TensorFunctor B E)

def H3 : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (C : PretannakianCat k)
    (D : Type (u + 1)) [Category.{u} D] [Abelian D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : D, PreservesFiniteColimits (tensorRight X)]
    (F : C.carrier ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F],
  (∀ f : F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier), ∃ c : k,
    f = c • 𝟙 (F.obj (𝟙_ C.carrier))) →
  ¬ F.Full →
  ((∀ Z : C.carrier, ∃ b : ℕ, Order.height (⊤ : Subobject (F.obj Z)) ≤ (b : ℕ∞)) ∧
  (∀ (Z : C.carrier) (S : Subobject (F.obj Z)),
    ∃ (X : C.carrier) (f : F.obj X ⟶ F.obj Z), imageSubobject f = S) ∧
  ∀ (X Y Z W : C.carrier) (f : F.obj X ⟶ F.obj Y) (g : F.obj Z ⟶ F.obj W),
    imageSubobject (δ F X Z ≫ (f ⊗ₘ g) ≫ μ F Y W) =
    imageSubobject (δ F X W ≫ (f ⊗ₘ 𝟙 _) ≫ μ F Y W) ⊓
    imageSubobject (δ F Y Z ≫ (𝟙 _ ⊗ₘ g) ≫ μ F Y W)) →
  ¬ Incompressible C

def H4 : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (C : PretannakianCat k),
  (¬ (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
    Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
      (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) ∨
    (∃ (A : PretannakianCat k) (P Q : TensorFunctor A C),
      ¬ ∃ e : P.functor ≅ Q.functor, NatTrans.IsMonoidal e.hom)) →
  ∃ (D : Type (u + 1)) (_ : Category.{u} D) (_ : Abelian D) (_ : Linear k D)
    (_ : MonoidalCategory D) (_ : SymmetricCategory D) (_ : MonoidalPreadditive D)
    (_ : MonoidalLinear k D)
    (_ : ∀ X : D, PreservesFiniteColimits (tensorLeft X))
    (_ : ∀ X : D, PreservesFiniteColimits (tensorRight X))
    (F : C.carrier ⥤ D) (_ : F.Braided) (_ : F.Additive)
    (_ : F.Linear k) (_ : F.Faithful) (_ : PreservesFiniteLimits F)
    (_ : PreservesFiniteColimits F),
  let I := 𝟙_ C.carrier
  let V := fun X => F.obj X ⟶ F.obj I
  (∃ X, ∃ f : V X, ∀ p : X ⟶ I, F.map p ≠ f) ∧
  (∀ f : V I, ∃ c : k, f = c • 𝟙 (F.obj I)) ∧
  (∀ (A B : D) (p : A ⟶ B), (∀ Z (t : F.obj Z ⟶ A), t ≫ p = 0) → p = 0) ∧
  (∀ X (Y Z : D) (f : F.obj X ⟶ Z) (q : Y ⟶ Z), Epi q →
    ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ q) ∧
  (∀ X (f : V X), f ≠ 0 → Epi f) ∧
  (∃ (U : C.carrier) (u : V U), ∀ R : ∀ X, Set (V X), 𝟙 _ ∈ R I → u ∈ R U →
    (∀ X (f g : V X), f ∈ R X → g ∈ R X → f + g ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), f ∈ R Y → F.map p ≫ f ∈ R X) →
    (∀ X Y (p : X ⟶ Y) (f : V Y), Epi p → F.map p ≫ f ∈ R X → f ∈ R Y) →
    (∀ X Y (f : V X) (g : V Y), f ∈ R X → g ∈ R Y →
      δ F X Y ≫ (f ⊗ₘ g) ≫ μ F I I ≫ F.map (λ_ I).hom ∈ R (X ⊗ Y)) →
    ∀ X (f : V X), f ∈ R X)

lemma growth_unique (h₁ : H1.{u}) (h₃ : H3.{u}) (h₄ : H4.{u})
    (k : Type u) [Field k] [IsAlgClosed k] (C : PretannakianCat k) (hi : Incompressible C) :
    (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
      Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
        (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) ∧ Subterminal C := by
  have reject : ¬ (¬ (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
      Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
        (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) ∨
      (∃ (A : PretannakianCat k) (P Q : TensorFunctor A C),
        ¬ ∃ e : P.functor ≅ Q.functor, NatTrans.IsMonoidal e.hom)) := by
    intro bad
    obtain ⟨D, cd, ab, ld, md, sd, mp, ml, tl, tr, F, br, ad, li, fa, lim, col,
      ⟨X, f, hf⟩, scalar, gen, lift, epi, hg⟩ := h₄ k C bad
    have nf : ¬ F.Full := fun full => hf (F.preimage f) (F.map_preimage f)
    exact h₃ k C D F scalar nf (h₁ k C D F gen lift epi hg) hi
  exact ⟨Classical.byContradiction fun h => reject (Or.inl h),
    fun A P Q => Classical.byContradiction fun h => reject (Or.inr ⟨A, P, Q, h⟩)⟩

theorem reduction (h₁ : H1.{u}) (h₂ : H2.{u}) (h₃ : H3.{u}) (h₄ : H4.{u}) :
    Conjecture.{u} := by
  intro k _ _ C hi
  obtain ⟨hg, hs⟩ := growth_unique h₁ h₃ h₄ k C hi
  refine ⟨hs, ?_⟩
  intro A B P hP F
  obtain ⟨E, he, ⟨J⟩, ⟨K⟩⟩ := h₂ k C A B hg F P hP
  let U : TensorFunctor A E := { functor := P.functor ⋙ K.functor }
  let V : TensorFunctor A E := { functor := F.functor ⋙ J.functor }
  obtain ⟨e, _⟩ := (growth_unique h₁ h₃ h₄ k E he).2 A U V
  exact descend_quotient J (hi E J) P hP F K (fun X => ⟨e.app X⟩)

theorem proof_H3 : H3.{u} := by
  intro k _ _ C D _ _ _ _ _ _ _ _ _ F _ _ _ _ _ _ scalar nf results
  exact compression_of_meet F results.2.1 results.1 results.2.2 scalar nf

theorem of_three (h₁ : H1.{u}) (h₂ : H2.{u}) (h₄ : H4.{u}) :
    Conjecture.{u} :=
  reduction h₁ h₂ proof_H3 h₄

theorem fixed_zero : H1.{0} → H2.{0} → H3.{0} → H4.{0} → Conjecture.{0} :=
  reduction.{0}

/-!
### Connection with moderate growth and the countable tests

The first result isolates the two standard existence steps needed for the span.
The second uses only countable sources and a countable common recipient.
-/
theorem span_of_pair_and_reach
    (pairs : ∀ (k : Type u) [Field k] [IsAlgClosed k], PairTargets k)
    (reach : ∀ (k : Type u) [Field k] [IsAlgClosed k] (D : PretannakianCat k),
      ModerateGrowth D → ∃ E : PretannakianCat k, Incompressible E ∧
        Nonempty (TensorFunctor D E)) : H2.{u} := by
  intro k _ _ C A B hg F P hP
  have g : ModerateGrowth C := by
    intro X
    obtain ⟨b, hb⟩ := hg X
    refine ⟨b, fun n => ?_⟩
    have e : tensorPower X n =
        Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier) (fun _ Y => Y ⊗ X) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [tensorPower, ih]
    rw [e]
    exact hb n
  have hB := growth_quotient P hP (growth_of_functor F g)
  obtain ⟨T, ht, ⟨J⟩, ⟨K⟩⟩ := pairs k C B g hB
  obtain ⟨E, hi, ⟨L⟩⟩ := reach k T ht
  exact ⟨E, hi, ⟨{ functor := J.functor ⋙ L.functor }⟩,
    ⟨{ functor := K.functor ⋙ L.functor }⟩⟩

def CountableSpan : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Countable k]
    (C A B : PretannakianCat k) [Countable C.carrier] [Countable A.carrier] [Countable B.carrier],
  (∀ X : C.carrier, ∃ b : ℕ, ∀ n : ℕ,
    Order.height (⊤ : Subobject (Nat.rec (motive := fun _ => C.carrier) (𝟙_ C.carrier)
      (fun _ Y => Y ⊗ X) n)) ≤ (↑(b ^ n) : ℕ∞)) →
  TensorFunctor A C → ∀ P : TensorFunctor A B, P.IsSurjective →
  ∃ (E : PretannakianCat k) (_ : Countable E.carrier), Incompressible E ∧
    Nonempty (TensorFunctor C E) ∧ Nonempty (TensorFunctor B E)

def CountableConclusion : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Countable k]
    (C : PretannakianCat k) [Countable C.carrier], Incompressible C →
  (∀ (A : PretannakianCat k) [Countable A.carrier] (P Q : TensorFunctor A C),
    ∃ e : P.functor ≅ Q.functor, NatTrans.IsMonoidal e.hom) ∧
  (∀ (A B : PretannakianCat k) [Countable A.carrier] [Countable B.carrier]
    (P : TensorFunctor A B), P.IsSurjective → TensorFunctor A C → Nonempty (TensorFunctor B C))

theorem countable_of_regular (reg : Regular) (sp : CountableSpan) :
    CountableConclusion := by
  intro k _ _ _ C _ hi
  obtain ⟨hg, hs⟩ := reg k C hi
  refine ⟨hs, ?_⟩
  intro A B _ _ P hP F
  obtain ⟨E, ce, he, ⟨J⟩, ⟨K⟩⟩ := sp k C A B hg F P hP
  let U : TensorFunctor A E := { functor := P.functor ⋙ K.functor }
  let V : TensorFunctor A E := { functor := F.functor ⋙ J.functor }
  obtain ⟨e, _⟩ := (reg k E he).2 A U V
  exact descend_quotient J (hi E J) P hP F K (fun X => ⟨e.app X⟩)

/-- No variable universes occur in the four inputs or in the countable conclusion. -/
theorem countable_of_tests (h₁ : FreeTests.H1) (h₂ : FreeTests.H2)
    (h₄ : Extension) (sp : CountableSpan) : CountableConclusion :=
  countable_of_regular (regular h₁ h₂ h₄) sp

/-- The two local tests have the same input. Packaging them together leaves
one slot for the step proved by `FreeTests.proof_H3`. -/
theorem countable_split (localTests : FreeTests.H1 ∧ FreeTests.H2)
    (sp : CountableSpan) (chain : FreeTests.H3) (ext : Extension) :
    CountableConclusion :=
  countable_of_regular (regular_of_tests localTests.1 localTests.2 chain ext) sp

end Split

end OMA.S_arxiv_2306_09745.FreeTests.Quotients

namespace OMA.S_arxiv_2306_09745.FreeTests.Quotients.Split

universe u

/-- Apply the compression theorem. Three open inputs remain at the same universe. -/
theorem catalogue_of_three (h₁ : H1.{u}) (h₂ : H2.{u}) (h₄ : H4.{u}) :
    type_of% @OMA.S_arxiv_2306_09745.main.{u} :=
  of_three h₁ h₂ h₄

end OMA.S_arxiv_2306_09745.FreeTests.Quotients.Split
