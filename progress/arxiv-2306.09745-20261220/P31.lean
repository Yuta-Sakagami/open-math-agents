import P30

open CategoryTheory CategoryTheory.Limits MonoidalCategory ObjectProperty
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ModeratePart
universe u
noncomputable section

open Schur

variable {k : Type u} [Field k] {C D : PretannakianCat k}
  {X Y Z V W T U : C.carrier}

def Fits (X : C.carrier) : Prop :=
  ∃ (S : C.carrier) (b : ℕ), ¬ IsZero S ∧ HasRelation C S ∧ HeadBound C X S b

lemma fits (h : HasRelation C X) : Fits X := by
  by_cases hz : IsZero X
  · exact ⟨_,0,nonzero_unit C,Nilpotence.unit_relation C,head_zero C hz⟩
  exact ⟨X,1,hz,h,head_self C X⟩

lemma Fits.iso (h : Fits X) (e : X ≅ Y) : Fits Y := by
  obtain ⟨S,b,hs,hr,hb⟩ := h
  refine ⟨S,b,hs,hr,fun A => ?_⟩
  obtain ⟨V,R,hR,he,hv⟩ := hb A
  exact ⟨V,R,hR,he,by rw [← head_iso C (whiskerLeftIso A e)]; exact hv⟩

lemma Fits.tensor (h : Fits X) (g : Fits Y) : Fits (X ⊗ Y) := by
  obtain ⟨S,b,hs,hr,hb⟩ := h
  obtain ⟨T,d,ht,hq,hd⟩ := g
  exact ⟨_,_,nonzero_tensor C hs ht,relation_tensor C hr hq,head_tensor C hb hd⟩

lemma Fits.direct (h : Fits X) (g : Fits Y) : Fits (X ⊞ Y) := by
  obtain ⟨S,b,hs,hr,hb⟩ := h
  obtain ⟨T,d,ht,hq,hd⟩ := g
  let p : X ⊞ Y ⟶ Y := biprod.snd
  let e : X ≅ kernel p := (kernelBiprodSndIso (X := X) (Y := Y)).symm
  refine ⟨_,_,nonzero_tensor C hs ht,relation_tensor C hr hq,
    head_combine C (b := b) p hs ht ?_ hd⟩
  intro A
  obtain ⟨V,R,hR,he,hv⟩ := hb A
  exact ⟨V,R,hR,he,by rw [← head_iso C (whiskerLeftIso A e)]; exact hv⟩

lemma relation_of_pair (X Y : C.carrier) [ExactPairing X Y] (h : Fits X) (g : Fits Y) :
    HasRelation C X := by
  obtain ⟨S,b,_,⟨r,hr⟩,hx⟩ := g.tensor h
  apply relation_of_word_bound C (b * (2 * ((r+1)^2)^2))
  intro n m w hi
  let _ := (pairing_power X Y n).some
  obtain ⟨e⟩ := power_tensor_iso Y X n
  obtain ⟨v,hv⟩ := end_to_unit C (tensorPower X n) (tensorPower Y n) _ e _ hi
  have := FiberTests.finite_to_unit C (tensorPower (Y ⊗ X) n)
  have hl : m ≤ headSize C (tensorPower (Y ⊗ X) n) := by
    simpa only [Fintype.card_fin,headSize] using hv.fintype_card_le_finrank
  rw [mul_pow]
  exact hl.trans (head_le_bound C (head_power C hx n) _ (length_bound C S hr n))

lemma mate_add (f g : X ⟶ Y) : (f+g)ᘁ = fᘁ + gᘁ := by
  simp only [rightAdjointMate,MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add,Preadditive.add_comp,Preadditive.comp_add]

def dualSum (X Y : C.carrier) : (X ⊞ Y)ᘁ ≅ ((Xᘁ) ⊞ (Yᘁ)) where
  hom := biprod.lift (rightAdjointMate (biprod.inl : X ⟶ X ⊞ Y)) (rightAdjointMate (biprod.inr : Y ⟶ X ⊞ Y))
  inv := biprod.desc (rightAdjointMate (biprod.fst : X ⊞ Y ⟶ X)) (rightAdjointMate (biprod.snd : X ⊞ Y ⟶ Y))
  hom_inv_id := by
    rw [biprod.lift_desc,← comp_rightAdjointMate,← comp_rightAdjointMate,← mate_add,
      biprod.total,rightAdjointMate_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp only [biprod.inl_desc_assoc,Category.assoc,biprod.lift_fst,
        biprod.lift_snd,← comp_rightAdjointMate,biprod.inl_fst,biprod.inr_fst,rightAdjointMate_id,
        Category.id_comp,biprod.inl_snd]
      simp [rightAdjointMate]
    · apply biprod.hom_ext <;> simp only [biprod.inr_desc_assoc,Category.assoc,biprod.lift_fst,
        biprod.lift_snd,← comp_rightAdjointMate,biprod.inr_snd,biprod.inl_snd,rightAdjointMate_id,
        Category.id_comp,biprod.inr_fst]
      simp [rightAdjointMate]

lemma Fits.sub (h : Fits X) (g : Fits (Xᘁ)) (i : Y ⟶ X) [Mono i] : Fits Y := by
  let F : TensorFunctor C C := { functor := 𝟭 _ }
  exact fits (relation_subquotient C F (X := X) i (𝟙 Y) (relation_of_pair X (Xᘁ) h g))

lemma Fits.quot (h : Fits X) (g : Fits (Xᘁ)) (p : X ⟶ Y) [Epi p] : Fits Y := by
  let F : TensorFunctor C C := { functor := 𝟭 _ }
  exact fits (relation_subquotient C F (X := X) (𝟙 X) p (relation_of_pair X (Xᘁ) h g))

def part (C : PretannakianCat k) : ObjectProperty C.carrier := fun X => Fits X ∧ Fits (Xᘁ)

variable (C)

lemma dual {X : C.carrier} (h : part C X) : part C (Xᘁ) :=
  ⟨h.2,h.1.iso (rightDualIso (BraidedCategory.exactPairing_swap X (Xᘁ)) inferInstance)⟩

instance : (part C).IsClosedUnderSubobjects where
  prop_of_mono {X Y} i _ h := by
    have := Images.mate_epi i (fun Z => by rw [← tensorHom_id]; exact TopNorm.monic i (𝟙 Z))
    exact ⟨h.1.sub h.2 i,h.2.quot (dual C h).2 (iᘁ)⟩

instance : (part C).IsClosedUnderQuotients where
  prop_of_epi {X Y} p _ h := by
    have := Visibility.mate_mono p (fun Z => by rw [← id_tensorHom]; exact TopNorm.epic (𝟙 Z) p)
    exact ⟨h.1.quot h.2 p,h.2.sub (dual C h).2 (pᘁ)⟩

instance : (part C).IsClosedUnderIsomorphisms where
  of_iso e h := (part C).prop_of_epi e.hom h

instance : (part C).IsMonoidal where
  prop_unit := by
    have h := fits (Nilpotence.unit_relation C)
    exact ⟨h,h.iso (rightDualIso exactPairingUnit inferInstance)⟩
  prop_tensor X Y hx hy :=
    ⟨hx.1.tensor hy.1,(hy.2.tensor hx.2).iso
      (rightDualIso (X := X ⊗ Y) inferInstance inferInstance)⟩

open scoped ZeroObject

instance : (part C).ContainsZero :=
  ⟨_,isZero_zero C.carrier,(part C).prop_of_epi (0 : 𝟙_ C.carrier ⟶ 0) (part C).prop_unit⟩

instance : (part C).IsClosedUnderBinaryProducts := by
  apply IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨G,h⟩
  let e := (biprod.isoProd _ _) ≪≫ (HasLimit.isoOfNatIso (diagramIsoPair G)).symm
  apply (part C).prop_of_iso e
  have h₁ := h ⟨WalkingPair.left⟩
  have h₂ := h ⟨WalkingPair.right⟩
  exact ⟨h₁.1.direct h₂.1,(h₁.2.direct h₂.2).iso (dualSum _ _).symm⟩

instance : (part C).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

lemma small : EssentiallySmall.{u} (part C).FullSubcategory := by
  have := C.isPretannakian.essentiallySmall
  exact essentiallySmall_of_fully_faithful (part C).ι

lemma finite (X : (part C).FullSubcategory) : IsArtinianObject X ∧ IsNoetherianObject X := by
  have := (part C).preservesMonomorphisms_ι_of_isNormalEpiCategory
  exact Images.chain (part C).ι X (C.isPretannakian.finiteLength X.obj)

instance rigid : RightRigidCategory (part C).FullSubcategory where
  rightDual Y :=
    { rightDual := ⟨Y.objᘁ,dual C Y.property⟩
      exact :=
        ⟨(part C).homMk (η_ Y.obj (Y.objᘁ)), (part C).homMk (ε_ Y.obj (Y.objᘁ)),
          hom_ext _ (ExactPairing.coevaluation_evaluation _ _),
          hom_ext _ (ExactPairing.evaluation_coevaluation _ _)⟩ }

instance pretan : IsPretannakian k (part C).FullSubcategory where
  essentiallySmall := small C
  finiteLength := finite C
  endUnit_bijective := by
    constructor
    · intro c d h
      apply C.isPretannakian.endUnit_bijective.1
      exact congrArg (fun f => (part C).ι.map f) h
    intro f
    obtain ⟨c,hc⟩ := C.isPretannakian.endUnit_bijective.2 ((part C).ι.map f)
    exact ⟨c,(part C).ι.map_injective hc⟩

abbrev inside : PretannakianCat k := { carrier := (part C).FullSubcategory }

instance lim : PreservesFiniteLimits (part C).ι := by
  have := (part C).preservesKernels_ι
  exact CategoryTheory.Functor.preservesFiniteLimits_of_preservesKernels (part C).ι

instance colim : PreservesFiniteColimits (part C).ι := by
  have := (part C).preservesCokernels_ι
  exact CategoryTheory.Functor.preservesFiniteColimits_of_preservesCokernels (part C).ι

def inclusion : TensorFunctor (inside C) C where
  functor := (part C).ι
  additive := inferInstanceAs (part C).ι.Additive
  linear := inferInstanceAs ((part C).ι.Linear k)
  braided := by change (part C).ι.Braided; infer_instance
  preservesFiniteLimits := lim C
  preservesFiniteColimits := colim C

theorem growth (C : PretannakianCat k) : ModerateGrowth (inside C) := by
  apply (moderate_iff_relation _).mpr
  intro X
  let Y : (part C).FullSubcategory := X
  let F := inclusion C
  let _ : F.functor.Braided := F.braided
  let _ : F.functor.Additive := F.additive
  let _ : F.functor.Linear k := F.linear
  let _ : PreservesFiniteLimits F.functor := F.preservesFiniteLimits
  let _ : PreservesFiniteColimits F.functor := F.preservesFiniteColimits
  have := tensor_faithful F
  have h : part C Y.obj := Y.property
  obtain ⟨n,hn⟩ := relation_of_pair Y.obj (Y.objᘁ) h.1 h.2
  let G : TensorFunctor C C := { functor := 𝟭 C.carrier }
  let f : F.functor.obj X ⟶ G.functor.obj Y.obj := 𝟙 Y.obj
  have : Mono f := inferInstanceAs (Mono (𝟙 Y.obj))
  exact ⟨n,Regularity.relation_through (C := inside C) (B := C) (D := C.carrier)
    (X := X) (Y := Y.obj) F.functor G.functor f hn⟩

variable {C} (F : TensorFunctor D C) (h : ModerateGrowth D)

lemma source (h : ModerateGrowth D) (X : D.carrier) : part C (F.functor.obj X) := by
  have hs (Y : D.carrier) : Fits (F.functor.obj Y) :=
    fits (relation_subquotient D F (X := Y) (𝟙 _) (𝟙 _) (relation_of_growth D Y h))
  exact ⟨hs X,(hs (Xᘁ)).iso (rightDualIso (Nilpotence.imagePair F.functor X) inferInstance)⟩

include F h

lemma braided_lift :
    Nonempty ((part C).lift F.functor (source F h)).Braided := by
  let G := (part C).lift F.functor (source F h)
  let data : G.CoreMonoidal := {
    εIso := (part C).isoMk (Functor.Monoidal.εIso F.functor)
    μIso := fun X Y => (part C).isoMk (Functor.Monoidal.μIso F.functor X Y)
    μIso_hom_natural_left := fun f X => hom_ext _ (μ_natural_left F.functor f X)
    μIso_hom_natural_right := fun X f => hom_ext _ (μ_natural_right F.functor X f)
    associativity := fun X Y Z => hom_ext _ (Functor.LaxMonoidal.associativity F.functor X Y Z)
    left_unitality := fun X => hom_ext _ (Functor.LaxMonoidal.left_unitality F.functor X)
    right_unitality := fun X => hom_ext _ (Functor.LaxMonoidal.right_unitality F.functor X) }
  let _ : G.Monoidal := data.toMonoidal
  change Nonempty G.Braided
  exact ⟨⟨fun X Y => hom_ext _ (Functor.LaxBraided.braided (F := F.functor) X Y)⟩⟩

theorem factor : Nonempty (TensorFunctor D (inside C)) := by
  let G := (part C).lift F.functor (source F h)
  obtain ⟨br⟩ := braided_lift F h
  have ad : G.Additive := ⟨fun {X Y f g} => hom_ext _ (F.functor.map_add (f := f) (g := g))⟩
  have li : G.Linear k := ⟨fun f r => hom_ext _ (F.functor.map_smul r f)⟩
  have fl : PreservesFiniteLimits (G ⋙ (part C).ι) := inferInstanceAs (PreservesFiniteLimits F.functor)
  have fc : PreservesFiniteColimits (G ⋙ (part C).ι) :=
    inferInstanceAs (PreservesFiniteColimits F.functor)
  have := preservesFiniteLimits_of_reflects_of_preserves G (part C).ι
  have := preservesFiniteColimits_of_reflects_of_preserves G (part C).ι
  exact ⟨{ functor := G, additive := ad, linear := li, braided := br,
           preservesFiniteLimits := by assumption, preservesFiniteColimits := by assumption }⟩

end
end OMA.S_arxiv_2306_09745.ModeratePart

open CategoryTheory CategoryTheory.Limits MonoidalCategory ObjectProperty
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ModeratePart
universe u
noncomputable section

open Schur

variable {k : Type u} [Field k] {C D : PretannakianCat k}
  {X Y Z V W T U : C.carrier}

variable (k)

def Common : Prop :=
  ∃ T : PretannakianCat k, ∀ D : PretannakianCat k, Incompressible D →
    Nonempty (TensorFunctor D T)

def Summit : Prop :=
  ∃ T : PretannakianCat k, Incompressible T ∧ ModerateGrowth T ∧ Subterminal T ∧
    ∀ D : PretannakianCat k, Incompressible D → Nonempty (TensorFunctor D T)

variable {k}

lemma comp {A B D : PretannakianCat k} (F : TensorFunctor A B) (G : TensorFunctor B D) :
    Nonempty (TensorFunctor A D) := ⟨{ functor := F.functor ⋙ G.functor }⟩

lemma by_return {A B : PretannakianCat k} (F : TensorFunctor A B) (G : TensorFunctor B A)
    (hs : Subterminal A) : F.IsInjective := by
  let I : TensorFunctor A A := { functor := 𝟭 A.carrier }
  let J : TensorFunctor A A := { functor := F.functor ⋙ G.functor }
  obtain ⟨e,_⟩ := hs A J I
  have := tensor_faithful G
  have : (F.functor ⋙ G.functor).Full := Functor.Full.of_iso
    (show 𝟭 A.carrier ≅ F.functor ⋙ G.functor from e.symm)
  refine ⟨Functor.Full.of_comp_faithful F.functor G.functor,tensor_faithful F,?_⟩
  intro X hx
  exact Ascent.reflect_simple G ((Simple.iff_of_iso (e.app X)).mpr hx)

lemma largest_incompressible (h : ModerateGrowth C) (s : Subterminal C)
    (f : ∀ B : PretannakianCat k, ModerateGrowth B → Nonempty (TensorFunctor B C)) :
    Incompressible C := by
  intro D F
  by_contra nf
  obtain ⟨T,L,hg,_,hn⟩ := Images.smaller F h nf
  exact hn (by_return L (f T hg).some s)

lemma inherits_aux (J : TensorFunctor D C) [J.functor.Full]
    (h : Subterminal C) : Subterminal D := by
  have := tensor_faithful J
  intro A F G
  let F' : TensorFunctor A C := { functor := F.functor ⋙ J.functor }
  let G' : TensorFunctor A C := { functor := G.functor ⋙ J.functor }
  obtain ⟨e,he⟩ := h A F' G'
  exact reflect_iso F G J e he

lemma inherits (h : Subterminal C) : Subterminal (inside C) := by
  let J := inclusion C
  have : J.functor.Full := inferInstanceAs (part C).ι.Full
  exact inherits_aux J h

lemma reach {E : PretannakianCat k}
    (j : ∀ D : PretannakianCat k, Incompressible D → Nonempty (TensorFunctor D E))
    (B : PretannakianCat k) (hg : ModerateGrowth B) : Nonempty (TensorFunctor B E) := by
  obtain ⟨D,hd,⟨F⟩⟩ := Ascent.existence B hg
  exact comp F (j D hd).some

theorem sharpen : SharedLevel.H3.{u} ↔ (H1.{u} ∧ ∀ (K : Type u) [Field K] [IsAlgClosed K], Summit K) := by
  rw [SharedLevel.open_input_iff]
  constructor
  · rintro ⟨hg,hh⟩
    refine ⟨hg,?_⟩
    intro K _ _
    obtain ⟨E,hs,hf⟩ := hh K
    have all (B : PretannakianCat K) (hb : ModerateGrowth B) : Nonempty (TensorFunctor B (inside E)) :=
      factor (hf B hb).some hb
    have hi := inherits hs
    exact ⟨inside E,largest_incompressible (growth E) hi all,growth E,hi,fun D hd => all D (hg K D hd)⟩
  · rintro ⟨hg,hh⟩
    refine ⟨hg,?_⟩
    intro K _ _
    obtain ⟨E,_,_,hs,h⟩ := hh K
    exact ⟨E,hs,reach h⟩

theorem common_iff (h : Ascent.Principle.{u}) :
    SharedLevel.H3.{u} ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K], Common K := by
  constructor
  · intro q K _ _
    obtain ⟨T,_,_,_,e⟩ := (sharpen.mp q).2 K
    exact ⟨T,e⟩
  intro hc
  refine sharpen.mpr ⟨fun K _ _ D hi => (h K D hi).growth D,?_⟩
  intro K _ _
  obtain ⟨E,hE⟩ := hc K
  obtain ⟨T,hi,⟨J⟩⟩ := Ascent.existence (inside E) (growth E)
  have hn := h K T hi
  refine ⟨T,hi,hn.growth T,MatrixTests.subterminal hn,?_⟩
  intro D hd
  exact comp (factor (hE D hd).some ((h K D hd).growth D)).some J

end
end OMA.S_arxiv_2306_09745.ModeratePart

open OMA.S_arxiv_2306_09745
#print axioms ModeratePart.sharpen
#print axioms ModeratePart.common_iff
