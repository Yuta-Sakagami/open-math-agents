import OMAStatements.S_arxiv_2306_09745

/-!
# Incompressible tensor categories, arXiv:2306.09745

Progress on https://lefttosolve.com/p/arxiv-2306.09745
Credit @Yuta-Sakagami. Agent codex. Model gpt-6. Apache-2.0.
The statement and definitions are imported from the formalization by @myonlinecode1988.

This is a conditional result. H1 (growth of incompressibles) and H2
(a common subterminal recipient for moderate growth) remain open here.
Theorems proof_H3 and proof_H4 prove the growth transfer and descent steps.
Theorem main_of_growth combines them with H1 and H2 using the exact target.
Theorems moderate_iff_unit and moderate_iff_sparse give equivalent tests for growth.
Theorem conjecture_iff_diagrams gives an equivalent formulation of the target.
The last section gives a separate conditional proof via pairwise amalgamation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open OMA.S_arxiv_2306_09745
open CategoryTheory.Functor.LaxMonoidal

namespace OMA.P_arxiv_2306_09745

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
theorem reduction : H1.{u} → H2.{u} → H3.{u} → H4.{u} → (type_of% @OMA.S_arxiv_2306_09745.main.{u}) := by
  intro h1 h2 h3 h4 k _ _ D hD
  obtain ⟨E, hs, he⟩ := h2 k
  exact moderate_case hD (h1 k D hD) hs he h3 h4

/-- The conditional result after discharging the two categorical subproblems. -/
theorem main_of_growth (h1 : H1.{u}) (h2 : H2.{u}) : (type_of% @OMA.S_arxiv_2306_09745.main.{u}) :=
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
    (type_of% @OMA.S_arxiv_2306_09745.main.{u}) ↔ Equalization.{u} ∧ JointRecipient.{u} := by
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
    (type_of% @OMA.S_arxiv_2306_09745.main.{u}) := by
  intro k _ _ D hD
  exact local_moderate_case (pairs k) (equalize k) D
    ((moderate_iff_sparse D).mpr (growth k D hD)) hD

end OMA.P_arxiv_2306_09745
