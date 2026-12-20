import P24

open CategoryTheory CategoryTheory.Limits MonoidalCategory ObjectProperty
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Images
universe u
noncomputable section

variable {k : Type u} [Field k] {C D : PretannakianCat k} (F : TensorFunctor C D)

open scoped ZeroObject

def part : ObjectProperty D.carrier := fun Y =>
  ∃ (X : C.carrier) (U : D.carrier) (i : U ⟶ F.functor.obj X) (p : U ⟶ Y), Mono i ∧ Epi p

lemma source (X : C.carrier) : part F (F.functor.obj X) :=
  ⟨X,_,𝟙 _,𝟙 _,by infer_instance,by infer_instance⟩

instance : (part F).IsClosedUnderSubobjects where
  prop_of_mono {X Y} m _ h := by
    obtain ⟨Z,U,i,p,hi,hp⟩ := h
    exact ⟨Z,_,pullback.fst p m ≫ i,pullback.snd p m,by infer_instance,by infer_instance⟩

instance : (part F).IsClosedUnderQuotients where
  prop_of_epi {X Y} q _ h := by
    obtain ⟨Z,U,i,p,hi,hp⟩ := h
    exact ⟨Z,U,i,p ≫ q,hi,by infer_instance⟩

instance : (part F).ContainsZero :=
  ⟨_,isZero_zero D.carrier,(part F).prop_of_epi (0 : F.functor.obj (𝟙_ C.carrier) ⟶ 0) (source F _)⟩

instance : (part F).IsClosedUnderIsomorphisms where
  of_iso e h := (part F).prop_of_epi e.hom h

lemma direct_sum {X Y : D.carrier} (hx : part F X) (hy : part F Y) : part F (X ⊞ Y) := by
  obtain ⟨A,U,i,p,hi,hp⟩ := hx
  obtain ⟨B,V,j,q,hj,hq⟩ := hy
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F.functor
  exact ⟨A ⊞ B,U ⊞ V,biprod.map i j ≫ (F.functor.mapBiprod A B).inv,
    biprod.map p q,by infer_instance,by infer_instance⟩

instance : (part F).IsClosedUnderBinaryProducts := by
  apply IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨G,h⟩
  let e := (biprod.isoProd _ _) ≪≫ (HasLimit.isoOfNatIso (diagramIsoPair G)).symm
  exact (part F).prop_of_iso e (direct_sum F (h _) (h _))

instance : (part F).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

lemma ab : Nonempty (Abelian (part F).FullSubcategory) := ⟨inferInstance⟩

lemma small : EssentiallySmall.{u} (part F).FullSubcategory := by
  have := D.isPretannakian.essentiallySmall
  exact essentiallySmall_of_fully_faithful (part F).ι

lemma mate_epi {A : Type (u+1)} [Category.{u} A] [Abelian A] [MonoidalCategory A]
    [MonoidalPreadditive A] [SymmetricCategory A] {X Y : A} [HasRightDual X]
    [HasRightDual Y] (i : X ⟶ Y) (hi : ∀ Z, Mono (i ▷ Z)) : Epi (iᘁ) := by
  apply Preadditive.epi_of_cancel_zero
  intro Z g hg
  have := hi Z
  have hz : η_ X (Xᘁ) ≫ X ◁ g = 0 := by
    apply (cancel_mono (i ▷ Z)).mp
    rw [Category.assoc,whisker_exchange,← Category.assoc,← coevaluation_comp_rightAdjointMate,
      Category.assoc,← MonoidalCategory.whiskerLeft_comp,hg]
    simp
  apply (cancel_epi (ρ_ (Xᘁ)).hom).mp
  rw [← tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft (Y := X),hz]
  simp [tensorLeftHomEquiv]

end
end OMA.S_arxiv_2306_09745.Images

open CategoryTheory CategoryTheory.Limits MonoidalCategory ObjectProperty
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Images
universe u
noncomputable section

variable {k : Type u} [Field k] {C D : PretannakianCat k} (F : TensorFunctor C D)

lemma chain {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Faithful] [F.Additive] [F.PreservesMonomorphisms] (X : C)
    (hf : IsArtinianObject (F.obj X) ∧ IsNoetherianObject (F.obj X)) :
    IsArtinianObject X ∧ IsNoetherianObject X := by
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

  rw [isArtinianObject_iff_not_strictAnti,isNoetherianObject_iff_not_strictMono] at hf ⊢
  exact ⟨fun f a => hf.1 _ (h.comp_strictAnti a), fun f a => hf.2 _ (h.comp a)⟩

lemma reflect_mono {X Y : (part F).FullSubcategory} (i : X ⟶ Y) [Mono ((part F).ι.map i)] :
    Mono i := by
  constructor
  intro _ f g h
  apply (part F).ι.map_injective
  apply (cancel_mono ((part F).ι.map i)).mp
  rw [← Functor.map_comp,← Functor.map_comp,h]

lemma reflect_epi {X Y : (part F).FullSubcategory} (p : X ⟶ Y) [Epi ((part F).ι.map p)] :
    Epi p := by
  constructor
  intro _ f g h
  apply (part F).ι.map_injective
  apply (cancel_epi ((part F).ι.map p)).mp
  rw [← Functor.map_comp,← Functor.map_comp,h]

instance inc_mono : (part F).ι.PreservesMonomorphisms where
  preserves {X Y} f _ := by
    let i := (part F).ι.map f
    let K : (part F).FullSubcategory := ⟨kernel i,(part F).prop_of_mono (kernel.ι i) X.property⟩
    let m : K ⟶ X := (part F).homMk (kernel.ι i)
    have hm : m ≫ f = 0 := hom_ext _ (kernel.condition i)
    have hz : m = 0 := (cancel_mono f).mp (hm.trans zero_comp.symm)
    apply Preadditive.mono_of_kernel_zero
    exact congrArg (fun t => (part F).ι.map t) hz

lemma finite (X : (part F).FullSubcategory) : IsArtinianObject X ∧ IsNoetherianObject X :=
  chain (part F).ι _ (D.isPretannakian.finiteLength X.obj)

lemma surj {Y : (part F).FullSubcategory} :
    ∃ (X : C.carrier) (Z : (part F).FullSubcategory)
      (i : Z ⟶ ((part F).lift F.functor (source F)).obj X) (p : Z ⟶ Y),
      Mono i ∧ Epi p := by
  obtain ⟨X,U,i,p,hi,hp⟩ := Y.property
  let Z : (part F).FullSubcategory := ⟨U,(part F).prop_of_mono i (source F _)⟩
  let a : Z ⟶ ((part F).lift F.functor (source F)).obj X := (part F).homMk i
  let b : Z ⟶ Y := (part F).homMk p
  have : Mono ((part F).ι.map a) := hi
  have : Epi ((part F).ι.map b) := hp
  exact ⟨X,Z,a,b,reflect_mono F a,reflect_epi F b⟩

lemma simple (Y : (part F).FullSubcategory) [Simple Y] : Simple Y.obj := by
  constructor
  intro X i hi
  let U : (part F).FullSubcategory := ⟨X,(part F).prop_of_mono i Y.property⟩
  let m : U ⟶ Y := (part F).homMk i
  have : Mono ((part F).ι.map m) := hi
  have : Mono m := reflect_mono F m
  have hh : IsIso ((part F).ι.map m) ↔ IsIso m := by
    constructor
    · intro h; exact isIso_of_reflects_iso _ (part F).ι
    · intro h; infer_instance
  change IsIso ((part F).ι.map m) ↔ (part F).ι.map m ≠ 0
  rw [hh,Simple.mono_isIso_iff_nonzero]
  exact not_congr (part F).ι.map_eq_zero_iff.symm

end
end OMA.S_arxiv_2306_09745.Images

open CategoryTheory CategoryTheory.Limits MonoidalCategory ObjectProperty
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Images
universe u
noncomputable section

variable {k : Type u} [Field k] {C D : PretannakianCat k} (F : TensorFunctor C D)

open TopNorm

instance monoidal : (part F).IsMonoidal where
  prop_unit := (part F).prop_of_epi (η F.functor) (source F _)
  prop_tensor X Y hx hy := by
    obtain ⟨A,U,i,p,hi,hp⟩ := hx
    obtain ⟨B,V,j,q,hj,hq⟩ := hy
    have := monic i j
    exact ⟨A ⊗ B,U ⊗ V,(i ⊗ₘ j) ≫ μ F.functor A B,p ⊗ₘ q,by infer_instance,epic p q⟩

lemma dual {X : D.carrier} (hx : part F X) : part F (Xᘁ) := by
  obtain ⟨Y,U,i,p,hi,hp⟩ := hx
  have hq : Mono (pᘁ) := Visibility.mate_mono p (fun Z => by
    rw [← id_tensorHom]; exact epic (𝟙 Z) p)
  apply (part F).prop_of_mono (pᘁ)
  let _ : HasRightDual (F.functor.obj Y) :=
    { rightDual := F.functor.obj (Yᘁ), exact := Nilpotence.imagePair F.functor Y }
  have : Epi (iᘁ) := mate_epi i (fun Z => by rw [← tensorHom_id]; exact monic i (𝟙 Z))
  exact (part F).prop_of_epi (iᘁ) (source F (Yᘁ))

instance rigid : RightRigidCategory (part F).FullSubcategory where
  rightDual Y :=
    { rightDual := ⟨Y.objᘁ,dual F Y.property⟩
      exact :=
        ⟨(part F).homMk (η_ Y.obj (Y.objᘁ)), (part F).homMk (ε_ Y.obj (Y.objᘁ)),
          hom_ext _ (ExactPairing.coevaluation_evaluation _ _),
          hom_ext _ (ExactPairing.evaluation_coevaluation _ _)⟩ }

instance pretan : IsPretannakian k (part F).FullSubcategory where
  essentiallySmall := small F
  finiteLength := finite F
  endUnit_bijective := by
    constructor
    · intro c d h
      apply D.isPretannakian.endUnit_bijective.1
      exact congrArg (fun f => (part F).ι.map f) h
    intro f
    obtain ⟨c,hc⟩ := D.isPretannakian.endUnit_bijective.2 ((part F).ι.map f)
    exact ⟨c,(part F).ι.map_injective hc⟩

lemma braided_lift :
    Nonempty ((part F).lift F.functor (source F)).Braided := by
  let G := (part F).lift F.functor (source F)
  let data : G.CoreMonoidal := {
    εIso := (part F).isoMk (Functor.Monoidal.εIso F.functor)
    μIso := fun X Y => (part F).isoMk (Functor.Monoidal.μIso F.functor X Y)
    μIso_hom_natural_left := fun f X => hom_ext _ (μ_natural_left F.functor f X)
    μIso_hom_natural_right := fun X f => hom_ext _ (μ_natural_right F.functor X f)
    associativity := fun X Y Z => hom_ext _ (Functor.LaxMonoidal.associativity F.functor X Y Z)
    left_unitality := fun X => hom_ext _ (Functor.LaxMonoidal.left_unitality F.functor X)
    right_unitality := fun X => hom_ext _ (Functor.LaxMonoidal.right_unitality F.functor X) }
  let _ : G.Monoidal := data.toMonoidal
  change Nonempty G.Braided
  exact ⟨⟨fun X Y => hom_ext _ (Functor.LaxBraided.braided (F := F.functor) X Y)⟩⟩

theorem smaller (hg : ModerateGrowth C) (h : ¬ F.IsInjective) :
    ∃ (T : PretannakianCat k) (L : TensorFunctor C T),
      ModerateGrowth T ∧ L.IsSurjective ∧ ¬ L.IsInjective := by
  let T : PretannakianCat k := { carrier := (part F).FullSubcategory }
  let G := (part F).lift F.functor (source F)
  obtain ⟨br⟩ := braided_lift F
  have ad : G.Additive := ⟨fun {X Y f g} => hom_ext _ (F.functor.map_add (f := f) (g := g))⟩
  have li : G.Linear k := ⟨fun f r => hom_ext _ (F.functor.map_smul r f)⟩
  have fl : PreservesFiniteLimits (G ⋙ (part F).ι) := inferInstanceAs (PreservesFiniteLimits F.functor)
  have fc : PreservesFiniteColimits (G ⋙ (part F).ι) :=
    inferInstanceAs (PreservesFiniteColimits F.functor)
  have := preservesFiniteLimits_of_reflects_of_preserves G (part F).ι
  have := preservesFiniteColimits_of_reflects_of_preserves G (part F).ι
  let L : TensorFunctor C T := { functor := G }
  have hs : L.IsSurjective := fun Y => surj F (Y := Y)
  refine ⟨T,L,growth_quotient L hs hg,hs,?_⟩
  intro he
  have : G.Full := he.1
  apply h
  refine ⟨inferInstanceAs (G ⋙ (part F).ι).Full,tensor_faithful F,?_⟩
  intro X hx
  have : Simple (G.obj X) := he.2.2 X hx
  exact simple F (G.obj X)

theorem successor (hg : ModerateGrowth C) (hi : ¬ Incompressible C) :
    ∃ (T : PretannakianCat k) (L : TensorFunctor C T),
      ModerateGrowth T ∧ L.IsSurjective ∧ ¬ L.IsInjective := by
  unfold Incompressible at hi
  push Not at hi
  obtain ⟨D,F,h⟩ := hi
  exact smaller F hg h

end
end OMA.S_arxiv_2306_09745.Images

open OMA.S_arxiv_2306_09745
#print axioms Images.successor
