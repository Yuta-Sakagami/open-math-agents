import P7

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Nilpotence
universe u

noncomputable section

open Schur Regularity

variable {k : Type u} [Field k] (C : PretannakianCat k)

variable {C} {D : Type (u+1)} [Category.{u} D] [Abelian D]
  (F : C.carrier ⥤ D) [F.Additive] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalPreadditive D] [F.Braided]
  [Linear k D] [MonoidalLinear k D] [F.Linear k] {X Y Z : C.carrier}

def term (f : X ⟶ Y) (a : End (𝟙_ D)) : F.obj X ⟶ F.obj Y :=
  F.map f ≫ act a _

omit [SymmetricCategory D] [F.Braided] [F.Additive] [Linear k D] [MonoidalLinear k D] [F.Linear k] in
lemma term_add (f : X ⟶ Y) (a b : End (𝟙_ D)) :
    term F f (a+b) = term F f a + term F f b := by
  simp only [term,act_add,Preadditive.comp_add]

omit [SymmetricCategory D] [F.Braided] [F.Additive] [F.Linear k] in
lemma term_smul (f : X ⟶ Y) (a : End (𝟙_ D)) (c : k) :
    term F f (c • a) = c • term F f a := by
  rw [term,term,act_smul,Linear.comp_smul]

def linComb {n : ℕ} (b : Fin n → (X ⟶ Y)) :
    (Fin n → End (𝟙_ D)) →ₗ[k] (F.obj X ⟶ F.obj Y) where
  toFun a := ∑ i, term F (b i) (a i)
  map_add' a b := by simp [term_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [term_smul,Finset.smul_sum]

variable [PreservesFiniteColimits F]

omit [F.Linear k] in
lemma linComb_injective {n : ℕ} (b : Module.Basis (Fin n) k (X ⟶ 𝟙_ C.carrier)) :
    Function.Injective (linComb F b) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  have h := scaled_injective F b (fun i => act (a i) _) ha
  ext i
  exact congrArg End.asHom (act_inj (Functor.Monoidal.εIso F)
    (show act (a i) _ = act 0 _ by rw [h, act_zero]))

variable [∀ Z : D, PreservesFiniteColimits (tensorRight Z)] [F.Faithful]

omit [F.Linear k] in
lemma linComb_surjective (hn : MN C) (he : EpicScalars F)
    {n : ℕ} (b : Module.Basis (Fin n) k (X ⟶ 𝟙_ C.carrier)) :
    Function.Surjective (linComb F b) := by
  intro t
  obtain ⟨a,ha⟩ := scaled_coordinates F b t fun _ i hi => hn.kills F he i hi t
  choose c hc using fun i => act_end (Functor.Monoidal.εIso F) (a i)
  refine ⟨c,?_⟩
  change (∑ i, F.map (b i) ≫ act (c i) _) = t
  simp only [hc,← ha]

def unitEquiv (hn : MN C) (he : EpicScalars F)
    {n : ℕ} (b : Module.Basis (Fin n) k (X ⟶ 𝟙_ C.carrier)) :
    (Fin n → End (𝟙_ D)) ≃ₗ[k] (F.obj X ⟶ F.obj (𝟙_ C.carrier)) :=
  LinearEquiv.ofBijective (linComb F b)
    ⟨linComb_injective F b, linComb_surjective F hn he b⟩

/-- A functional on the larger ring of scalars acts on all coefficients of
a map to the unit. One does not have to specialize the whole field as a ring. -/
theorem unit_specialize (hn : MN C) (he : EpicScalars F)
    (l : End (𝟙_ D) →ₗ[k] k) (X : C.carrier) :
    ∃ e : (F.obj X ⟶ F.obj (𝟙_ C.carrier)) →ₗ[k] (X ⟶ 𝟙_ C.carrier),
      ∀ f a, e (term F f a) = l a • f := by
  have := FiberTests.finite_to_unit C X
  let b := Module.finBasis k (X ⟶ 𝟙_ C.carrier)
  let E := unitEquiv F hn he b
  let p : (Fin (Module.finrank k (X ⟶ 𝟙_ C.carrier)) → End (𝟙_ D)) →ₗ[k] (X ⟶ 𝟙_ C.carrier) :=
    { toFun := fun c => ∑ i, l (c i) • b i
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,smul_smul] }
  refine ⟨p.comp E.symm.toLinearMap,fun f a => ?_⟩
  let d := fun i => b.repr f i • a
  have hd : term F f a = E d := by
    change term F f a = ∑ i, term F (b i) (b.repr f i • a)
    have h := congrArg (fun t => F.map t ≫ act a _) (b.sum_repr f)
    simpa only [act_smul,Linear.comp_smul,term,F.map_sum,F.map_smul,Preadditive.sum_comp,
      Linear.smul_comp] using h.symm
  rw [hd, LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  change ∑ i, l (b.repr f i • a) • b i = l a • f
  simp only [map_smul,smul_eq_mul,mul_comm _ (l a),← smul_smul,← Finset.smul_sum,b.sum_repr]

end
end OMA.S_arxiv_2306_09745.Nilpotence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Nilpotence
universe u

noncomputable section

open Schur Regularity

variable {k : Type u} [Field k] (C : PretannakianCat k)

variable {C} {D : Type (u+1)} [Category.{u} D] [Abelian D]
  (F : C.carrier ⥤ D) [F.Additive] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalPreadditive D] [F.Braided]
  [Linear k D] [MonoidalLinear k D] [F.Linear k] {X Y Z : C.carrier}

section General
variable {T : Type (u+1)} [Category.{u} T] [Preadditive T] [MonoidalCategory T]
  [MonoidalPreadditive T] [Linear k T] [MonoidalLinear k T]
  (U V W : T) [ExactPairing V W]

def lowerLinear (k : Type u) [Field k] [Linear k T] [MonoidalLinear k T] :
    (U ⟶ V) →ₗ[k] (W ⊗ U ⟶ 𝟙_ T) where
  toFun f := W ◁ f ≫ ε_ V W
  map_add' a b := by simp [Preadditive.add_comp]
  map_smul' a b := by simp [Linear.smul_comp]

lemma lower_bijective :
    Function.Bijective (lowerLinear U V W k) := by
  let E := ((ρ_ V).symm.homToEquiv (Z := U)).trans (tensorLeftHomEquiv U V W (𝟙_ T)).symm
  have h : (tensorLeftHomEquiv V V W (𝟙_ T)).symm (ρ_ V).inv = ε_ V W := by
    apply (tensorLeftHomEquiv V V W (𝟙_ T)).injective
    rw [Equiv.apply_symm_apply]
    change (ρ_ V).inv = (λ_ V).inv ≫ η_ V W ▷ V ≫ (α_ V W V).hom ≫ V ◁ ε_ V W
    rw [ExactPairing.evaluation_coevaluation,Iso.inv_hom_id_assoc]
  have he : (lowerLinear U V W k : (U ⟶ V) → _) = E := by
    funext f
    change W ◁ f ≫ ε_ V W = (tensorLeftHomEquiv U V W (𝟙_ T)).symm (f ≫ (ρ_ V).inv)
    rw [tensorLeftHomEquiv_symm_naturality,h]
  rw [he]
  exact E.bijective
end General

@[reducible] def imagePair (Y : C.carrier) :
    ExactPairing (F.obj Y) (F.obj (Yᘁ)) := by
  let c := ε F ≫ F.map (η_ Y (Yᘁ)) ≫ δ F _ _
  let d := μ F _ _ ≫ F.map (ε_ Y (Yᘁ)) ≫ η F
  have hd : F.map (ε_ Y (Yᘁ)) = δ F _ _ ≫ d ≫ ε F := by simp [d]
  have hc : F.map (η_ Y (Yᘁ)) = η F ≫ c ≫ μ F _ _ := by simp [c]
  refine ⟨c,d,?_,?_⟩
  · have h := congrArg F.map (ExactPairing.coevaluation_evaluation Y (Yᘁ))
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight,hd,hc] at h
    simp at h
    rw [Functor.LaxMonoidal.right_unitality F, Functor.OplaxMonoidal.oplax_left_unitality F]
    simpa using congrArg (fun a => F.obj (Yᘁ) ◁ ε F ≫ μ F (Yᘁ) _ ≫ a ≫
      δ F _ (Yᘁ) ≫ η F ▷ F.obj (Yᘁ)) h
  · have h := congrArg F.map (ExactPairing.evaluation_coevaluation Y (Yᘁ))
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight,hd,hc] at h
    simp at h
    rw [Functor.LaxMonoidal.left_unitality F, Functor.OplaxMonoidal.oplax_right_unitality F]
    simpa using congrArg (fun a => ε F ▷ F.obj Y ≫ μ F _ Y ≫ a ≫
      δ F Y _ ≫ F.obj Y ◁ η F) h

def lower (X Y : C.carrier) : (F.obj X ⟶ F.obj Y) →ₗ[k]
    (F.obj (Yᘁ ⊗ X) ⟶ F.obj (𝟙_ C.carrier)) where
  toFun t := δ F _ _ ≫ F.obj (Yᘁ) ◁ t ≫ μ F _ _ ≫ F.map (ε_ Y (Yᘁ))
  map_add' t u := by simp [Preadditive.add_comp,Preadditive.comp_add]
  map_smul' a t := by simp [Linear.comp_smul,Linear.smul_comp]

omit [F.Linear k] [F.Additive] in
lemma lower_inj (X Y : C.carrier) : Function.Injective (lower F X Y) := by
  intro f g h
  let _ := imagePair F Y
  apply (lower_bijective (k := k) (F.obj X) (F.obj Y) (F.obj (Yᘁ))).1
  apply (cancel_epi (δ F (Yᘁ) X)).mp
  have hh := congrArg (· ≫ η F) h
  change ((δ F _ _ ≫ F.obj (Yᘁ) ◁ f ≫ μ F _ _ ≫ F.map (ε_ Y (Yᘁ))) ≫ η F) =
    ((δ F _ _ ≫ F.obj (Yᘁ) ◁ g ≫ μ F _ _ ≫ F.map (ε_ Y (Yᘁ))) ≫ η F) at hh
  simp only [Category.assoc] at hh
  exact hh

omit [F.Additive] [F.Linear k] in
lemma lower_term (f : X ⟶ Y) (a : End (𝟙_ D)) :
    lower F X Y (term F f a) = term F (lowerLinear X Y (Yᘁ) k f) a := by
  change δ F _ _ ≫ F.obj (Yᘁ) ◁ (F.map f ≫ act a _) ≫ μ F _ _ ≫ F.map (ε_ Y (Yᘁ)) =
    F.map ((Yᘁ) ◁ f ≫ ε_ Y (Yᘁ)) ≫ act a _
  rw [MonoidalCategory.whiskerLeft_comp,← act_right, Category.assoc,
    Functor.map_comp,Functor.Monoidal.map_whiskerLeft]
  simp only [Category.assoc,act_natural,act_natural_assoc]

variable [PreservesFiniteColimits F] [∀ Z : D, PreservesFiniteColimits (tensorRight Z)]
  [F.Faithful]

omit [F.Linear k] in
/-- All arrows between objects of the image are finite sums with coefficients
in the possibly enlarged scalar ring. -/
theorem span (hn : MN C) (he : EpicScalars F) (t : F.obj X ⟶ F.obj Y) :
    ∃ (n : ℕ) (f : Fin n → (X ⟶ Y)) (a : Fin n → End (𝟙_ D)),
      t = ∑ i, term F (f i) (a i) := by
  have := FiberTests.finite_to_unit C (Yᘁ ⊗ X)
  let b := Module.finBasis k (Yᘁ ⊗ X ⟶ 𝟙_ C.carrier)
  obtain ⟨a,ha⟩ := linComb_surjective F hn he b (lower F X Y t)
  choose f hf using fun i => (lower_bijective (k := k) X Y (Yᘁ)).2 (b i)
  refine ⟨_,f,a,lower_inj F X Y ?_⟩
  simp only [map_sum, lower_term, hf]
  exact ha.symm

/-- Coefficientwise specialization commutes with arbitrary k-linear relations. -/
theorem specialize (hn : MN C) (he : EpicScalars F)
    (l : End (𝟙_ D) →ₗ[k] k) (X Y : C.carrier) :
    ∃ e : (F.obj X ⟶ F.obj Y) →ₗ[k] (X ⟶ Y), ∀ f a, e (term F f a) = l a • f := by
  obtain ⟨m,hm⟩ := unit_specialize F hn he l (Yᘁ ⊗ X)
  let u := LinearEquiv.ofBijective _ (lower_bijective (k := k) X Y (Yᘁ))
  refine ⟨u.symm.toLinearMap.comp (m.comp (lower F X Y)),fun f a => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,lower_term,hm,map_smul]
  exact congrArg (l a • ·) (u.symm_apply_apply f)

/-- With no change of scalar field the extension is full. The ambient
category need not be generated by the image or have finite length. -/
theorem MN.full (hn : MN C) (he : EpicScalars F)
    (h : ∀ a : F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier), ∃ c : k,
      a = c • 𝟙 (F.obj (𝟙_ C.carrier))) : F.Full := by
  constructor
  intro X Y t
  obtain ⟨n,f,a,rfl⟩ := span F hn he t
  choose c hc using fun i => h (act (a i) _)
  have ha (i : Fin n) : a i = c i • (1 : End (𝟙_ D)) := by
    apply act_inj (Functor.Monoidal.εIso F)
    change act (a i) _ = act (c i • 1) _
    rw [hc,act_smul,act_one]
  refine ⟨∑ i, c i • f i,?_⟩
  simp only [F.map_sum,F.map_smul, ha,term,act_smul,act_one,
    Linear.comp_smul,Category.comp_id]

theorem MN.outgoing (hn : MN C) {B : PretannakianCat k} (J : TensorFunctor C B) :
    J.functor.Full := by
  have : ∀ X : B.carrier, PreservesFiniteColimits (tensorRight X) := fun X => by
    have := (tensorRightAdjunction X (Xᘁ)).isLeftAdjoint
    infer_instance
  have := tensor_faithful J
  let e := Functor.Monoidal.εIso J.functor
  have : Simple (J.functor.obj (𝟙_ C.carrier)) := by
    have := simple_unit B
    exact Simple.of_iso e.symm
  refine hn.full J.functor (fun _ _ h => epi_of_nonzero_to_simple h) ?_
  intro a
  obtain ⟨c,hc⟩ := B.isPretannakian.endUnit_bijective.2 (e.hom ≫ a ≫ e.inv)
  change c • 𝟙 (𝟙_ B.carrier) = _ at hc
  refine ⟨c,(cancel_epi e.hom).mp ((cancel_mono e.inv).mp ?_)⟩
  rw [Category.assoc, ← hc,Linear.comp_smul,Category.comp_id,
    Linear.smul_comp,Iso.hom_inv_id]

end
end OMA.S_arxiv_2306_09745.Nilpotence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Nilpotence
universe u

noncomputable section

open Schur Regularity

variable {k : Type u} [Field k] (C : PretannakianCat k)

variable {C} {D : Type (u+1)} [Category.{u} D] [Abelian D]
  (F : C.carrier ⥤ D) [F.Additive] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalPreadditive D] [F.Braided]
  [Linear k D] [MonoidalLinear k D] [F.Linear k] {X Y Z : C.carrier}

variable {U V : C.carrier}

omit [Abelian D] [F.Additive] [F.Linear k] [SymmetricCategory D] [F.Braided] [MonoidalPreadditive D]
  [Linear k D] [MonoidalLinear k D] in
lemma term_one (f : X ⟶ Y) : term F f 1 = F.map f := by rw [term,act_one,Category.comp_id]

omit [Abelian D] [F.Additive] [F.Linear k] [SymmetricCategory D] [F.Braided] [MonoidalPreadditive D]
  [Linear k D] [MonoidalLinear k D] in
lemma term_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a b : End (𝟙_ D)) :
    term F f a ≫ term F g b = term F (f ≫ g) (b*a) := by
  rw [term,term,term,F.map_comp,act_mul,Category.assoc,Category.assoc,act_natural_assoc a (F.map g)]

def pair (t : F.obj X ⟶ F.obj Y) (w : F.obj U ⟶ F.obj V) :
    F.obj (X ⊗ U) ⟶ F.obj (Y ⊗ V) :=
  δ F X U ≫ (t ⊗ₘ w) ≫ μ F Y V

omit [Abelian D] [F.Additive] [F.Linear k] [Linear k D] [MonoidalLinear k D] [MonoidalPreadditive D] in
lemma term_pair (f : X ⟶ Y) (g : U ⟶ V) (a b : End (𝟙_ D)) :
    pair F (term F f a) (term F g b) = term F (f ⊗ₘ g) (b*a) := by
  rw [pair,term,term,← tensorHom_comp_tensorHom,Category.assoc, MonoidalCategory.tensorHom_def
    (act a _),← act_left,← act_right, ← act_mul,term,Functor.Monoidal.map_tensor]
  simp only [act_natural,act_natural_assoc]

variable [PreservesFiniteColimits F] [∀ Z : D, PreservesFiniteColimits (tensorRight Z)]
  [F.Faithful]

/-- A simultaneous specialization, linear on each hom space. -/
structure Reading (l : End (𝟙_ D) →ₗ[k] k) where
  read : ∀ (X Y : C.carrier), (F.obj X ⟶ F.obj Y) →ₗ[k] (X ⟶ Y)
  pure : ∀ {X Y : C.carrier} (f : X ⟶ Y) (a : End (𝟙_ D)), read X Y (term F f a) = l a • f
  unit : l 1 = 1

variable {F} {l : End (𝟙_ D) →ₗ[k] k}
namespace Reading

variable (R : Reading F l)

omit [F.Additive] [SymmetricCategory D] [MonoidalPreadditive D] [F.Braided]
    [MonoidalLinear k D] [F.Linear k] [PreservesFiniteColimits F]
    [∀ (Z : D), PreservesFiniteColimits (tensorRight Z)] [F.Faithful] in
lemma ground (f : X ⟶ Y) : R.read _ _ (F.map f) = f := by
  rw [← term_one F f, R.pure,R.unit,one_smul]

omit [F.Linear k] in
lemma precomp (hn : MN C) (he : EpicScalars F) (f : X ⟶ Y) (u : F.obj Y ⟶ F.obj Z) :
    R.read X Z (F.map f ≫ u) = f ≫ R.read Y Z u := by
  obtain ⟨n,p,a,rfl⟩ := span F hn he u
  rw [← term_one F f]
  simp only [Preadditive.comp_sum, map_sum, term_comp, mul_one, R.pure, Linear.comp_smul]

omit [F.Linear k] in
lemma postcomp (hn : MN C) (he : EpicScalars F) (u : F.obj X ⟶ F.obj Y) (g : Y ⟶ Z) :
    R.read X Z (u ≫ F.map g) = R.read X Y u ≫ g := by
  obtain ⟨n,p,a,rfl⟩ := span F hn he u
  rw [← term_one F g]
  simp only [Preadditive.sum_comp, map_sum, term_comp, one_mul, R.pure, Linear.smul_comp]

variable {n m : ℕ} (a : Fin n → End (𝟙_ D)) (b : Fin m → End (𝟙_ D))

omit [F.Additive] [SymmetricCategory D] [MonoidalPreadditive D] [F.Braided]
    [MonoidalLinear k D] [F.Linear k] [PreservesFiniteColimits F]
    [∀ (Z : D), PreservesFiniteColimits (tensorRight Z)] [F.Faithful] in
lemma read_comp (h : ∀ i j, l (b j * a i) = l (b j) * l (a i))
    (f : Fin n → (X ⟶ Y)) (g : Fin m → (Y ⟶ Z)) :
    R.read X Z ((∑ i, term F (f i) (a i)) ≫ (∑ j, term F (g j) (b j))) =
      R.read X Y (∑ i, term F (f i) (a i)) ≫ R.read Y Z (∑ j, term F (g j) (b j)) := by
  simp only [Preadditive.comp_sum,Preadditive.sum_comp,map_sum,term_comp,R.pure,
    h,Linear.comp_smul,Linear.smul_comp,Finset.smul_sum,smul_smul]

omit [F.Additive] [MonoidalLinear k D] [F.Linear k] [PreservesFiniteColimits F]
    [∀ (Z : D), PreservesFiniteColimits (tensorRight Z)] [F.Faithful] in
lemma read_pair (h : ∀ i j, l (b j * a i) = l (b j) * l (a i))
    (f : Fin n → (X ⟶ Y)) (g : Fin m → (U ⟶ V)) :
    R.read _ _ (pair F (∑ i, term F (f i) (a i)) (∑ j, term F (g j) (b j))) =
      (R.read X Y (∑ i, term F (f i) (a i)) ⊗ₘ R.read U V (∑ j, term F (g j) (b j))) := by
  have e : pair F (∑ i, term F (f i) (a i)) (∑ j, term F (g j) (b j)) =
      ∑ j, ∑ i, pair F (term F (f i) (a i)) (term F (g j) (b j)) := by
    simp only [pair,CategoryTheory.sum_tensor,tensor_sum,Preadditive.comp_sum,Preadditive.sum_comp]
  rw [e]
  simp only [map_sum,term_pair,R.pure,h,CategoryTheory.sum_tensor,tensor_sum]
  simp only [MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul,Linear.comp_smul,Linear.smul_comp,smul_smul,mul_comm]
end Reading

variable (F) [IsAlgClosed k]

theorem finite_reading (hn : MN C) (he : EpicScalars F)
    (u : F.obj X ⟶ F.obj Y) (v : F.obj Y ⟶ F.obj X) :
    ∃ (l : End (𝟙_ D) →ₗ[k] k) (R : Reading F l),
      R.read _ _ (u ≫ v) = R.read _ _ u ≫ R.read _ _ v ∧
      R.read _ _ (v ≫ u) = R.read _ _ v ≫ R.read _ _ u ∧
      R.read _ _ (pair F u u) = R.read _ _ u ⊗ₘ R.read _ _ u := by
  classical
  have : Nontrivial (End (𝟙_ D)) :=
    ⟨1,0,fun h => one_nonzero F (congrArg End.asHom h)⟩
  obtain ⟨n,f,a,rfl⟩ := span F hn he u
  obtain ⟨m,g,b,rfl⟩ := span F hn he v
  let t := Finset.univ.image a ∪ Finset.univ.image b
  have ha (i) : a i ∈ t := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hb (j) : b j ∈ t := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨l,hl,h⟩ := Coefficients.finite_character k t
  choose e he' using specialize F hn he l
  let R : Reading F l := ⟨e,fun f a => he' _ _ f a,hl⟩
  exact ⟨l,R,R.read_comp a b (fun i j => h _ (hb j) _ (ha i)) f g,
    R.read_comp b a (fun i j => h _ (ha j) _ (hb i)) g f,
    R.read_pair a a (fun i j => h _ (ha j) _ (ha i)) f f⟩

/-- A single matching over an ambient category descends, even when the
endomorphism ring of the new tensor unit strictly contains the base field. -/
theorem descend_operation (hn : MN C) (he : EpicScalars F)
    (p : X ⊗ X ⟶ X) (q : Y ⊗ Y ⟶ Y)
    (u : F.obj X ≅ F.obj Y) (h : F.map p ≫ u.hom = pair F u.hom u.hom ≫ F.map q) :
    ∃ e : X ≅ Y, p ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ q := by
  obtain ⟨l,R,hu,hv,ht⟩ := finite_reading F hn he u.hom u.inv
  rw [Iso.hom_inv_id,← F.map_id, R.ground] at hu
  rw [Iso.inv_hom_id,← F.map_id, R.ground] at hv
  refine ⟨⟨R.read _ _ u.hom,R.read _ _ u.inv,hu.symm,hv.symm⟩,?_⟩
  have hh := congrArg (R.read _ _) h
  rw [R.precomp hn he,R.postcomp hn he,ht] at hh
  exact hh

end
end OMA.S_arxiv_2306_09745.Nilpotence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Nilpotence
universe u

noncomputable section

open Schur Regularity

variable {k : Type u} [Field k] (C : PretannakianCat k)

/-- Existence of a comparison after scalar extension, a separate one
for each multiplication. No restriction on the new scalar field, no
faithful flatness or generation condition, and no rigidity in D. -/
def External : Prop :=
  ∀ (A : PretannakianCat k) (J L : TensorFunctor A C)
    (M : A.carrier) (p : M ⊗ M ⟶ M),
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : Abelian D) (_ : Linear k D)
      (_ : MonoidalCategory D) (_ : SymmetricCategory D)
      (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D)
      (_ : ∀ T : D, PreservesFiniteColimits (tensorRight T))
      (F : C.carrier ⥤ D) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
      (_ : PreservesFiniteColimits F) (_ : Simple (F.obj (𝟙_ C.carrier)))
      (u : F.obj (J.functor.obj M) ≅ F.obj (L.functor.obj M)),
        F.map (Binary.image J p) ≫ u.hom = pair F u.hom u.hom ≫ F.map (Binary.image L p)

theorem external_iff [IsAlgClosed k] (hn : MN C) : External C ↔ Subterminal C := by
  rw [Binary.subterminal_iff_one_operation]
  constructor
  · intro h A J L M p
    obtain ⟨D,cd,ab,li,mo,sy,mp,ml,tr,F,br,ad,lin,col,si,u,hu⟩ := h A J L M p
    have := Regularity.faithful_to_ambient F (Simple.not_isZero _)
    exact descend_operation F hn (fun _ _ h => epi_of_nonzero_to_simple h)
      (Binary.image J p) (Binary.image L p) u hu
  · intro h A J L M p
    have tr : ∀ T : C.carrier, PreservesFiniteColimits (tensorRight T) := fun T => by
      have := (tensorRightAdjunction T (Tᘁ)).isLeftAdjoint
      infer_instance
    obtain ⟨u,hu⟩ := h A J L M p
    let F := 𝟭 C.carrier
    refine ⟨C.carrier,C.category,C.abelian,C.linear,C.monoidal,C.symmetric,
      C.monoidalPreadditive,C.monoidalLinear,tr,F,inferInstance,inferInstance,
      inferInstance,inferInstance,simple_unit C,F.mapIso u,?_⟩
    unfold Binary.Preserves at hu
    have h' := congrArg F.map hu
    rw [F.map_comp,F.map_comp,Functor.Monoidal.map_tensor] at h'
    exact h'

/-- A new sufficient criterion without a global recipient. The two
existence hypotheses concern one binary operation or one span each. -/
theorem consequences [IsAlgClosed k] (hi : Incompressible C)
    (hn : MN C) (hx : External C)
    (hp : ∀ (A B : PretannakianCat k) (P : TensorFunctor A B), P.IsSurjective →
      TensorFunctor A C → Partner C B) : Subterminal C ∧ Bezrukavnikov C := by
  have hg := hn.growth C
  refine ⟨(external_iff C hn).mp hx,?_⟩
  intro A B P hP J
  exact (partner_iff hi hg (growth_quotient P hP (growth_of_functor J hg))).mp
    (hp A B P hP J)

end
end OMA.S_arxiv_2306_09745.Nilpotence


#print axioms OMA.S_arxiv_2306_09745.Nilpotence.MN.full
#print axioms OMA.S_arxiv_2306_09745.Nilpotence.MN.outgoing
#print axioms OMA.S_arxiv_2306_09745.Nilpotence.descend_operation
#print axioms OMA.S_arxiv_2306_09745.Nilpotence.external_iff
#print axioms OMA.S_arxiv_2306_09745.Nilpotence.consequences
