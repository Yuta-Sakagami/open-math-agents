import P8
open CategoryTheory
namespace OMA.S_arxiv_2306_09745.QuotientScalars
universe u
variable {D : Type (u+1)} [Category.{u} D] {Q : D}
lemma mul_h (a b : End Q) : (a*b).asHom = b.asHom ≫ a.asHom := rfl
lemma one_h : (1 : End Q).asHom = 𝟙 Q := rfl
variable [Preadditive D]
lemma add_h (a b : End Q) : (a+b).asHom = a.asHom + b.asHom := rfl
lemma smul_h {k : Type u} [Field k] [Linear k D] (c : k) (a : End Q) :
    (c • a).asHom = c • a.asHom := rfl
end OMA.S_arxiv_2306_09745.QuotientScalars


open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.QuotientScalars
universe u

noncomputable section

open Schur Regularity Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}

variable {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D]
  [∀ T : D, PreservesFiniteColimits (tensorRight T)]
  [∀ T : D, PreservesFiniteColimits (tensorLeft T)]
  {P Q S T : D}

omit [Abelian D] [SymmetricCategory D] [MonoidalPreadditive D] in
lemma tensor_epi (f : P ⟶ Q) (g : S ⟶ T) [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  have : Epi (f ▷ S) := (tensorRight S).map_epi f
  have : Epi (Q ◁ g) := (tensorLeft Q).map_epi g
  infer_instance

omit [Abelian D] [SymmetricCategory D] [MonoidalPreadditive D] in
lemma tensor_power_epi (f : P ⟶ Q) [Epi f] (n : ℕ) : Epi (powerMap f n) := by
  induction n with
  | zero => change Epi (𝟙 (𝟙_ D)); infer_instance
  | succ n ih =>
    change Epi (powerMap f n ⊗ₘ f)
    exact tensor_epi _ _

omit [Abelian D] [SymmetricCategory D] [MonoidalPreadditive D] [∀ T : D, PreservesFiniteColimits (tensorRight T)]
  [∀ T : D, PreservesFiniteColimits (tensorLeft T)] in
lemma power_iso (e : Q ≅ 𝟙_ D) (n : ℕ) : Nonempty (tensorPower Q n ≅ 𝟙_ D) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih => exact ⟨(ih.some ⊗ᵢ e) ≪≫ λ_ _⟩

variable (F : C.carrier ⥤ D) [F.Braided] [F.Additive] [PreservesFiniteColimits F]
  {X Y Z W : C.carrier}

omit [MonoidalPreadditive D] [∀ T : D, PreservesFiniteColimits (tensorRight T)]
  [∀ T : D, PreservesFiniteColimits (tensorLeft T)] in
lemma obstruction_nil (h : MN C)
    (i : W ⟶ X) (hi : ∀ v : X ⟶ 𝟙_ C.carrier, i ≫ v = 0)
    (f : F.obj X ⟶ F.obj (𝟙_ C.carrier)) :
    ∃ n, powerMap (F.map i ≫ f) n = 0 := by
  obtain ⟨r,hr⟩ := h X W i hi
  let n := r+1
  let z := (powerComparison F X n).inv ≫ powerMap f n
  have hz (σ : Equiv.Perm (Fin n)) : F.map (action C X σ) ≫ z = z := by
    apply (cancel_epi (powerComparison F X n).hom).mp
    dsimp only [z]
    rw [← Category.assoc,transport, Category.assoc,Iso.hom_inv_id_assoc,← op_natural,
      op_unit, Category.comp_id]
  have hv := map_fixed F i hr z hz
  refine ⟨n,?_⟩
  rw [power_comp, ← Category.comp_id (powerMap (F.map i) n),
    ← Iso.hom_inv_id (powerComparison F X n), ← Category.assoc, ← compare_power,
    Category.assoc,Category.assoc]
  exact (congrArg ((powerComparison F W n).hom ≫ ·) hv).trans comp_zero

omit [MonoidalPreadditive D] [F.Additive] [PreservesFiniteColimits F] in
lemma not_epi_of_nil (h1 : ¬ IsZero (𝟙_ D)) (f : S ⟶ F.obj (𝟙_ C.carrier))
    (h : ∃ n, powerMap f n = 0) : ¬ Epi f := by
  rintro ep
  obtain ⟨n,hn⟩ := h
  have := tensor_power_epi f n
  exact h1 ((IsZero.of_epi_eq_zero _ hn).of_iso
    (power_iso (Functor.Monoidal.εIso F).symm n).some.symm)

omit [MonoidalPreadditive D] [SymmetricCategory D] [∀ T : D, PreservesFiniteColimits (tensorRight T)] in
lemma quotient_annihilates (r : S ⟶ 𝟙_ D) (q : 𝟙_ D ⟶ Q) [Epi q] (h : r ≫ q = 0) :
    r ▷ Q = 0 := by
  have : Epi (S ◁ q) := (tensorLeft S).map_epi _
  apply (cancel_epi (S ◁ q)).mp
  apply (cancel_mono (λ_ Q).hom).mp
  rw [comp_zero,zero_comp,whisker_exchange,Category.assoc,leftUnitor_naturality,
    unitors_equal, rightUnitor_naturality_assoc,h,comp_zero]

omit [SymmetricCategory D] in
lemma quotient_iso (r : S ⟶ 𝟙_ D) :
    IsIso (cokernel.π r ▷ cokernel r) := by
  let G := tensorRight (cokernel r)
  have hz : G.map r = 0 := quotient_annihilates r _ (cokernel.condition r)
  have h := CokernelCofork.mapIsColimit _ (cokernelIsCokernel r) G
  have he : Epi (G.map (cokernel.π r)) := by infer_instance
  have hf : G.map r ≫ 𝟙 _ = 0 := by rw [hz,zero_comp]
  let g := h.desc (CokernelCofork.ofπ _ hf)
  have ht : G.map (cokernel.π r) ≫ g = 𝟙 _ :=
    h.fac (CokernelCofork.ofπ _ hf) WalkingParallelPair.one
  have := mono_of_mono_fac ht
  exact isIso_of_mono_of_epi (G.map (cokernel.π r))

omit [Abelian D] [MonoidalPreadditive D] in
lemma trivial_swap (q : 𝟙_ D ⟶ Q) [Epi q] : (β_ Q Q).hom = 𝟙 _ := by
  have := tensor_epi q q
  apply (cancel_epi (q ⊗ₘ q)).mp
  rw [BraidedCategory.braiding_naturality,braiding_tensorUnit_left,unitors_equal,
    Iso.hom_inv_id, Category.id_comp,Category.comp_id]

omit [Abelian D] [MonoidalPreadditive D] in
lemma quotient_comm (q : 𝟙_ D ⟶ Q) [Epi q] [IsIso (q ▷ Q)] (a b : End Q) : a * b = b * a := by
  have h (f : Q ⟶ Q) : Q ◁ f = f ▷ Q := by
    have hn := BraidedCategory.braiding_naturality (𝟙 Q) f
    rwa [trivial_swap q,id_tensorHom,tensorHom_id,Category.comp_id,Category.id_comp] at hn
  have m : 𝟙_ D ◁ (b.asHom ≫ a.asHom) = 𝟙_ D ◁ (a.asHom ≫ b.asHom) := by
    apply (cancel_mono (q ▷ Q)).mp
    rw [whisker_exchange,whisker_exchange q (a.asHom ≫ b.asHom),
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      h a.asHom,whisker_exchange a.asHom]
  apply End.ext
  apply (cancel_epi (λ_ Q).hom).mp
  change (λ_ Q).hom ≫ (b.asHom ≫ a.asHom) = (λ_ Q).hom ≫ (a.asHom ≫ b.asHom)
  rw [← leftUnitor_naturality,← leftUnitor_naturality (a.asHom ≫ b.asHom),m]

@[reducible] def quotientRing (q : 𝟙_ D ⟶ Q) [Epi q] [IsIso (q ▷ Q)] : CommRing (End Q) where
  mul_comm := quotient_comm q
  __ := (inferInstance : Ring (End Q))

end
end OMA.S_arxiv_2306_09745.QuotientScalars

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.QuotientScalars
universe u

noncomputable section

open Schur Regularity Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}

variable {D : Type (u+1)} [Category.{u} D] [MonoidalCategory D]
  {P Q S T : D}

variable (F : C.carrier ⥤ D) [F.Monoidal] {X Y Z W : C.carrier}

def fromUnit (Q : D) : (F.obj (𝟙_ C.carrier) ⊗ Q) ≅ Q :=
  ((Functor.Monoidal.εIso F).symm ⊗ᵢ Iso.refl Q) ≪≫ λ_ Q

lemma unit_action (a : End Q) :
    F.obj (𝟙_ C.carrier) ◁ a.asHom ≫ (fromUnit F Q).hom = (fromUnit F Q).hom ≫ a.asHom := by
  change F.obj (𝟙_ C.carrier) ◁ a.asHom ≫ (η F ⊗ₘ 𝟙 Q) ≫ (λ_ Q).hom =
    ((η F ⊗ₘ 𝟙 Q) ≫ (λ_ Q).hom) ≫ a.asHom
  rw [tensorHom_id, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

lemma unit_action_surjective (f : F.obj (𝟙_ C.carrier) ⊗ Q ⟶ F.obj (𝟙_ C.carrier) ⊗ Q) :
    ∃ a : End Q, F.obj (𝟙_ C.carrier) ◁ a.asHom = f := by
  refine ⟨End.of ((fromUnit F Q).inv ≫ f ≫ (fromUnit F Q).hom),?_⟩
  apply (cancel_mono (fromUnit F Q).hom).mp
  rw [unit_action]
  exact Iso.hom_inv_id_assoc _ _

variable [Abelian D] [MonoidalPreadditive D]

omit [MonoidalPreadditive D] in
lemma act_zero (a : End Q) (h : F.obj (𝟙_ C.carrier) ◁ a.asHom = 0) : a = 0 := by
  apply End.ext
  apply (cancel_epi (fromUnit F Q).hom).mp
  change (fromUnit F Q).hom ≫ a.asHom = (fromUnit F Q).hom ≫ 0
  rw [← unit_action,h,zero_comp,comp_zero]

variable [F.Additive] [PreservesFiniteColimits F]
  [∀ T : D, PreservesFiniteColimits (tensorRight T)]

lemma diagonal {n : ℕ} (b : Module.Basis (Fin n) k (X ⟶ 𝟙_ C.carrier)) (a : Fin n → End Q)
    (h : ∑ i, F.map (b i) ⊗ₘ (a i).asHom = 0) : ∀ i, a i = 0 := by
  let H := F ⋙ tensorRight Q
  have ht : ∑ i, H.map (b i) ≫ (F.obj (𝟙_ C.carrier) ◁ (a i).asHom) = 0 := by
    simp only [MonoidalCategory.tensorHom_def] at h
    exact h
  exact fun i => act_zero F _ (scaled_injective H b _ ht i)

lemma covered {U : C.carrier} {n : ℕ}
    (p : X ⟶ U) (e : Fin n → (𝟙_ C.carrier ⟶ U)) (s : Fin n → (U ⟶ 𝟙_ C.carrier))
    [Epi p] (ht : (∑ i, s i ≫ e i) = 𝟙 U)
    (t : F.obj X ⟶ F.obj (𝟙_ C.carrier)) (Q : D) (hz : (F.map (kernel.ι p) ≫ t) ▷ Q = 0) :
    ∃ a : Fin n → End Q, t ▷ Q = ∑ i, F.map (p ≫ s i) ⊗ₘ (a i).asHom := by
  let H := F ⋙ tensorRight Q
  have hv : H.map (kernel.ι p) ≫ t ▷ Q = 0 := by
    rw [comp_whiskerRight] at hz
    exact hz
  have hc := Abelian.epiIsCokernelOfKernel (f := p) _ (kernelIsKernel p)
  let hm := CokernelCofork.mapIsColimit _ hc H
  let g : H.obj U ⟶ H.obj (𝟙_ C.carrier) := hm.desc (CokernelCofork.ofπ (t ▷ Q) hv)
  have hg : H.map p ≫ g = t ▷ Q := hm.fac (CokernelCofork.ofπ _ hv) WalkingParallelPair.one
  choose a ha using fun i => unit_action_surjective F (Q := Q) (H.map (e i) ≫ g)
  refine ⟨a,?_⟩
  have hw := congrArg (fun z => H.map p ≫ H.map z ≫ g) ht
  simp only [H.map_sum,H.map_comp,Preadditive.comp_sum,Preadditive.sum_comp,Category.assoc,
    H.map_id,Category.id_comp] at hw
  rw [← hg, ← hw]
  apply Finset.sum_congr rfl
  intro i _
  rw [MonoidalCategory.tensorHom_def, ha,← Functor.map_comp_assoc]
  rfl

end
end OMA.S_arxiv_2306_09745.QuotientScalars

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.QuotientScalars
universe u

noncomputable section

open Schur Regularity Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}

variable {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D]
  [∀ T : D, PreservesFiniteColimits (tensorRight T)]
  [∀ T : D, PreservesFiniteColimits (tensorLeft T)]
  {P Q S T : D}

variable (F : C.carrier ⥤ D) [F.Braided] [F.Additive] [PreservesFiniteColimits F]
  {X Y Z W : C.carrier}

lemma obstruction_quotient (h : MN C) (h1 : ¬ IsZero (𝟙_ D))
    (i : W ⟶ X) (hi : ∀ v : X ⟶ 𝟙_ C.carrier, i ≫ v = 0)
    (t : F.obj X ⟶ F.obj (𝟙_ C.carrier)) :
    ∃ (Q : D) (q : 𝟙_ D ⟶ Q), Epi q ∧ IsIso (q ▷ Q) ∧ ¬ IsZero Q ∧
      (F.map i ≫ t) ▷ Q = 0 := by
  let r := (F.map i ≫ t) ≫ η F
  have hn : ¬ Epi r := by
    intro er
    apply not_epi_of_nil F h1 _ (obstruction_nil F h i hi t)
    have hh : r ≫ ε F = F.map i ≫ t := by simp [r]
    rw [← hh]
    infer_instance
  refine ⟨_,cokernel.π r,inferInstance, quotient_iso r,?_,?_⟩
  · exact fun hz => hn (Preadditive.epi_of_isZero_cokernel r hz)
  · have hz := quotient_annihilates r _ (cokernel.condition r)
    unfold r at hz
    rw [comp_whiskerRight] at hz
    apply (cancel_mono (η F ▷ cokernel r)).mp
    rw [hz,zero_comp]

def Written (Q : D) (u : F.obj X ⟶ F.obj Y) : Prop :=
  ∃ (n : ℕ) (f : Fin n → (X ⟶ Y)) (a : Fin n → End Q),
    u ▷ Q = ∑ i, F.map (f i) ⊗ₘ (a i).asHom

/-- A single map to the unit, including a block of arbitrarily many maps,
admits a scalar expansion after passing to a nonzero quotient of the unit. -/
theorem local_coordinates (h : MN C) (h1 : ¬ IsZero (𝟙_ D))
    (t : F.obj X ⟶ F.obj (𝟙_ C.carrier)) :
    ∃ (Q : D) (q : 𝟙_ D ⟶ Q), Epi q ∧ IsIso (q ▷ Q) ∧ ¬ IsZero Q ∧ Written F Q t := by
  have := FiberTests.finite_to_unit C X
  let b := Module.finBasis k (X ⟶ 𝟙_ C.carrier)
  obtain ⟨U,p,e,s,ep,hp,ht,_,_⟩ := coordinates C b
  have hi (v : X ⟶ 𝟙_ C.carrier) : kernel.ι p ≫ v = 0 := by
    rw [← b.sum_repr v, Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Linear.comp_smul, ← hp i,kernel.condition_assoc,zero_comp,smul_zero]
  obtain ⟨Q,q,hq,hq',hn,hz⟩ := obstruction_quotient F h h1 _ hi t
  obtain ⟨a,ha⟩ := covered F p e s ht t Q hz
  exact ⟨Q,q,hq,hq',hn,_,fun i => p ≫ s i,a,ha⟩

omit [F.Additive] [F.Braided] [SymmetricCategory D] [MonoidalPreadditive D]
  [∀ T : D, PreservesFiniteColimits (tensorRight T)]
  [∀ T : D, PreservesFiniteColimits (tensorLeft T)] [PreservesFiniteColimits F] in
lemma restrict (i : W ⟶ X) {t : F.obj X ⟶ F.obj Y} (h : Written F Q t) :
    Written F Q (F.map i ≫ t) := by
  obtain ⟨n,f,a,ha⟩ := h
  refine ⟨n,fun j => i ≫ f j,a,?_⟩
  rw [comp_whiskerRight,ha,Preadditive.comp_sum]
  simp only [Functor.map_comp,whiskerRight_comp_tensorHom]

theorem local_two (h : MN C) (h1 : ¬ IsZero (𝟙_ D))
    (t : F.obj X ⟶ F.obj (𝟙_ C.carrier)) (v : F.obj Y ⟶ F.obj (𝟙_ C.carrier)) :
    ∃ (Q : D) (q : 𝟙_ D ⟶ Q), Epi q ∧ IsIso (q ▷ Q) ∧ ¬ IsZero Q ∧
      Written F Q t ∧ Written F Q v := by
  let f : F.obj (X ⊞ Y) ⟶ F.obj (𝟙_ C.carrier) :=
    F.map biprod.fst ≫ t + F.map biprod.snd ≫ v
  obtain ⟨Q,q,ep,iso,nz,hf⟩ := local_coordinates F h h1 f
  refine ⟨Q,q,ep,iso,nz,?_,?_⟩
  · simpa [f,Preadditive.comp_add,← Functor.map_comp_assoc] using
      restrict F biprod.inl hf
  · simpa [f,Preadditive.comp_add,← Functor.map_comp_assoc] using
      restrict F biprod.inr hf

end
end OMA.S_arxiv_2306_09745.QuotientScalars

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.QuotientScalars
universe u

noncomputable section

open Schur Regularity Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}

variable {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y Z U V : C.carrier} {Q : D}

def dualRead (Q : D) (X Y : C.carrier) :
    (F.obj X ⊗ Q ⟶ F.obj Y ⊗ Q) →ₗ[k] (F.obj (Yᘁ ⊗ X) ⊗ Q ⟶ F.obj (𝟙_ C.carrier) ⊗ Q) where
  toFun t := (δ F _ _ ▷ Q) ≫ (α_ _ _ _).hom ≫
    F.obj (Yᘁ) ◁ t ≫ (α_ _ _ _).inv ≫ (μ F _ _ ≫ F.map (ε_ Y (Yᘁ))) ▷ Q
  map_add' a b := by simp [Preadditive.add_comp,Preadditive.comp_add]
  map_smul' a b := by simp [Linear.smul_comp,Linear.comp_smul]

lemma dualRead_inj (Q : D) (X Y : C.carrier) : Function.Injective (dualRead F Q X Y) := by
  intro t u h
  let _ := imagePair F Y
  apply (tensorLeftHomEquiv (F.obj X ⊗ Q) (F.obj Y) (F.obj (Yᘁ)) Q).symm.injective
  apply (cancel_epi ((δ F (Yᘁ) X ▷ Q) ≫ (α_ _ _ _).hom)).mp
  have hh := congrArg (· ≫ (η F ▷ Q) ≫ (λ_ Q).hom) h
  dsimp only [dualRead, LinearMap.coe_mk, AddHom.coe_mk] at hh
  simp only [Category.assoc,← comp_whiskerRight_assoc] at hh
  rw [Category.assoc,Category.assoc]
  exact hh

omit [Abelian D] [SymmetricCategory D] [MonoidalPreadditive D] in
lemma moving_pair {A B E : D} (t : A ⟶ B) (a : End Q) :
    (α_ E A Q).hom ≫ E ◁ (t ⊗ₘ a.asHom) ≫ (α_ E B Q).inv =
      (E ◁ t) ⊗ₘ a.asHom := by
  have h := associator_naturality (𝟙 E) t a.asHom
  rw [id_tensorHom, id_tensorHom] at h
  rw [← Category.assoc, ← h, Category.assoc,Iso.hom_inv_id,Category.comp_id]

lemma dualRead_pure (t : F.obj X ⟶ F.obj Y) (a : End Q) :
    dualRead F Q X Y (t ⊗ₘ a.asHom) = lower F X Y t ⊗ₘ a.asHom := by
  change (δ F _ _ ▷ Q) ≫ (α_ _ _ _).hom ≫ F.obj (Yᘁ) ◁ (t ⊗ₘ a.asHom) ≫
    (α_ _ _ _).inv ≫ (μ F _ _ ≫ F.map (ε_ Y (Yᘁ))) ▷ Q = _
  rw [← Category.assoc (F.obj (Yᘁ) ◁ _), ← Category.assoc (α_ _ _ _).hom,
    moving_pair,tensorHom_comp_whiskerRight,
    whiskerRight_comp_tensorHom]
  rfl

lemma dualRead_map (f : X ⟶ Y) (a : End Q) :
    dualRead F Q X Y (F.map f ⊗ₘ a.asHom) = F.map (lowerLinear X Y (Yᘁ) k f) ⊗ₘ a.asHom := by
  have h := lower_term F f 1
  rw [term_one,term_one] at h
  rw [dualRead_pure, h]

lemma of_lower (u : F.obj X ⟶ F.obj Y) (h : Written F Q (lower F X Y u)) :
    Written F Q u := by
  obtain ⟨n,g,a,ha⟩ := h
  choose f hf using fun i => (lower_bijective (k := k) X Y (Yᘁ)).2 (g i)
  refine ⟨n,f,a,dualRead_inj F Q X Y ?_⟩
  have h1 : dualRead F Q X Y (u ▷ Q) = lower F X Y u ▷ Q := by
    simpa only [one_h,tensorHom_id] using dualRead_pure F u (1 : End Q)
  rw [h1,ha,map_sum]
  simp only [dualRead_map,hf]

end
end OMA.S_arxiv_2306_09745.QuotientScalars

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.QuotientScalars
universe u

noncomputable section

open Schur Regularity Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}

variable {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y Z U V : C.carrier} {Q : D}

variable [F.Additive] [PreservesFiniteColimits F]
  [∀ T : D, PreservesFiniteColimits (tensorRight T)]

def expression {n : ℕ} (Q : D) (b : Fin n → (X ⟶ Y)) :
    (Fin n → End Q) →ₗ[k] (F.obj X ⊗ Q ⟶ F.obj Y ⊗ Q) where
  toFun a := ∑ i, F.map (b i) ⊗ₘ (a i).asHom
  map_add' a b := by
    simp only [Pi.add_apply, add_h, MonoidalPreadditive.tensor_add,Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_h, MonoidalCategory.tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, RingHom.id_apply, Finset.smul_sum]

variable [F.Linear k]

lemma unit_reading (l : End Q →ₗ[k] k) (X : C.carrier) :
    ∃ e : (F.obj X ⊗ Q ⟶ F.obj (𝟙_ C.carrier) ⊗ Q) →ₗ[k] (X ⟶ 𝟙_ C.carrier),
      ∀ f a, e (F.map f ⊗ₘ a.asHom) = l a • f := by
  have := FiberTests.finite_to_unit C X
  let b := Module.finBasis k (X ⟶ 𝟙_ C.carrier)
  let E := expression F Q b
  have hi : LinearMap.ker E = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    exact funext (diagonal F b a ha)
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective E hi
  let p : (Fin (Module.finrank k (X ⟶ 𝟙_ C.carrier)) → End Q) →ₗ[k] (X ⟶ 𝟙_ C.carrier) :=
    { toFun := fun c => ∑ i, l (c i) • b i
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,smul_smul] }
  refine ⟨p.comp L,fun f a => ?_⟩
  let d := fun i => b.repr f i • a
  have hd : F.map f ⊗ₘ a.asHom = E d := by
    change F.map f ⊗ₘ a.asHom = ∑ i, F.map (b i) ⊗ₘ (b.repr f i • a).asHom
    have h := congrArg (fun t => F.map t ⊗ₘ a.asHom) (b.sum_repr f)
    simp only [F.map_sum,F.map_smul,CategoryTheory.sum_tensor] at h
    simpa only [smul_h, MonoidalCategory.tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp,Linear.comp_smul] using h.symm
  have hLd : L (E d) = d := LinearMap.congr_fun hL d
  rw [hd,LinearMap.comp_apply,hLd]
  change ∑ i, l (b.repr f i • a) • b i = l a • f
  simp only [map_smul,smul_eq_mul,mul_comm _ (l a),← smul_smul,← Finset.smul_sum,b.sum_repr]

/-- A linear reading is only prescribed on sums of pure tensors.
It is arbitrary on a complementary subspace. -/
theorem reading (l : End Q →ₗ[k] k) (X Y : C.carrier) :
    ∃ e : (F.obj X ⊗ Q ⟶ F.obj Y ⊗ Q) →ₗ[k] (X ⟶ Y),
      ∀ f a, e (F.map f ⊗ₘ a.asHom) = l a • f := by
  obtain ⟨m,hm⟩ := unit_reading F l (Yᘁ ⊗ X)
  let u := LinearEquiv.ofBijective _ (lower_bijective (k := k) X Y (Yᘁ))
  refine ⟨u.symm.toLinearMap.comp (m.comp (dualRead F Q X Y)),fun f a => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,dualRead_map,hm,map_smul]
  exact congrArg (l a • ·) (u.symm_apply_apply f)

end
end OMA.S_arxiv_2306_09745.QuotientScalars

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.QuotientScalars
universe u

noncomputable section

open Schur Regularity Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}

variable {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y Z U V : C.carrier} {Q : D}

variable {W : C.carrier} {n : ℕ}

def Decomp (t : F.obj X ⟶ F.obj Y) (f : Fin n → (X ⟶ Y)) (a : Fin n → End Q) : Prop :=
  t ▷ Q = ∑ i, F.map (f i) ⊗ₘ (a i).asHom

variable {F} {t : F.obj X ⟶ F.obj Y} {f : Fin n → (X ⟶ Y)} {a : Fin n → End Q}
namespace Decomp

omit [MonoidalPreadditive D] [SymmetricCategory D] [F.Braided] in
lemma pre (h : Decomp F t f a) (p : W ⟶ X) :
    Decomp F (F.map p ≫ t) (fun i => p ≫ f i) a := by
  unfold Decomp at *
  rw [comp_whiskerRight,h,Preadditive.comp_sum]
  simp only [Functor.map_comp,whiskerRight_comp_tensorHom]

omit [MonoidalPreadditive D] [SymmetricCategory D] [F.Braided] in
lemma post (h : Decomp F t f a) (p : Y ⟶ Z) :
    Decomp F (t ≫ F.map p) (fun i => f i ≫ p) a := by
  unfold Decomp at *
  rw [comp_whiskerRight,h,Preadditive.sum_comp]
  simp only [Functor.map_comp,tensorHom_comp_whiskerRight]

lemma left (h : Decomp F t f a) (W : C.carrier) :
    Decomp F (δ F W X ≫ F.obj W ◁ t ≫ μ F W Y) (fun i => W ◁ f i) a := by
  unfold Decomp at *
  have ht : (F.obj W ◁ t) ▷ Q =
      (α_ _ _ _).hom ≫ F.obj W ◁ (t ▷ Q) ≫ (α_ _ _ _).inv := by
    rw [← associator_naturality_middle_assoc,Iso.hom_inv_id,Category.comp_id]
  rw [comp_whiskerRight,comp_whiskerRight,ht,h]
  simp only [whiskerLeft_sum,Preadditive.comp_sum,Preadditive.sum_comp,
    moving_pair,tensorHom_comp_whiskerRight,whiskerRight_comp_tensorHom,
    Functor.Monoidal.map_whiskerLeft]

lemma right (h : Decomp F t f a) (W : C.carrier) :
    Decomp F (δ F X W ≫ t ▷ F.obj W ≫ μ F Y W) (fun i => f i ▷ W) a := by
  have hh := ((h.left W).pre (β_ X W).hom).post (β_ W Y).hom
  have e (i : Fin n) : ((β_ X W).hom ≫ W ◁ f i) ≫ (β_ W Y).hom = f i ▷ W := by
    simp
  simp only [e,Functor.map_braiding,Category.assoc,Functor.Monoidal.μ_δ_assoc] at hh
  simpa using hh

variable [Linear k D]
omit [MonoidalPreadditive D] [SymmetricCategory D] [F.Braided] in
lemma read {l : End Q →ₗ[k] k} (h : Decomp F t f a)
    (r : (F.obj X ⊗ Q ⟶ F.obj Y ⊗ Q) →ₗ[k] (X ⟶ Y))
    (hr : ∀ (p : X ⟶ Y) (c : End Q), r (F.map p ⊗ₘ c.asHom) = l c • p) :
    r (t ▷ Q) = ∑ i, l (a i) • f i := by
  simp only [show t ▷ Q = _ from h,map_sum,hr]

omit [MonoidalPreadditive D] [SymmetricCategory D] [F.Braided] in
lemma compose {m : ℕ} {u : F.obj Y ⟶ F.obj Z} {g : Fin m → (Y ⟶ Z)} {b : Fin m → End Q}
    (h : Decomp F t f a) (j : Decomp F u g b)
    (l : End Q →ₗ[k] k) (hm : ∀ i j, l (b j * a i) = l (b j) * l (a i))
    (r : (F.obj X ⊗ Q ⟶ F.obj Z ⊗ Q) →ₗ[k] (X ⟶ Z))
    (hr : ∀ (p : X ⟶ Z) (c : End Q), r (F.map p ⊗ₘ c.asHom) = l c • p) :
    r ((t ≫ u) ▷ Q) = (∑ i, l (a i) • f i) ≫ (∑ j, l (b j) • g j) := by
  unfold Decomp at h j
  rw [comp_whiskerRight,h,j]
  simp only [Preadditive.comp_sum,Preadditive.sum_comp,map_sum,tensorHom_comp_tensorHom,
    ← mul_h,← Functor.map_comp,hr,hm,Linear.comp_smul,Linear.smul_comp,
    Finset.smul_sum,smul_smul]

end Decomp

end
end OMA.S_arxiv_2306_09745.QuotientScalars

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.QuotientScalars
universe u

noncomputable section

open Schur Regularity Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}

variable {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y Z U V : C.carrier} {Q : D}

variable [F.Additive] [PreservesFiniteColimits F]
  [∀ T : D, PreservesFiniteColimits (tensorRight T)]

variable [∀ T : D, PreservesFiniteColimits (tensorLeft T)] [F.Linear k] [IsAlgClosed k]

/-- Descend a comparison through an arbitrary right exact ambient category.
Its tensor unit need only be nonzero. -/
theorem descend (hn : MN C) (h1 : ¬ IsZero (𝟙_ D))
    (p : X ⊗ X ⟶ X) (w : Y ⊗ Y ⟶ Y)
    (u : F.obj X ≅ F.obj Y)
    (h : F.map p ≫ u.hom = Nilpotence.pair F u.hom u.hom ≫ F.map w) :
    ∃ e : X ≅ Y, p ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ w := by
  classical
  obtain ⟨Q,q,hq,hq',nz,ht,hv⟩ := local_two F hn h1
    (lower F X Y u.hom) (lower F Y X u.inv)
  obtain ⟨n,f,a,hf⟩ := of_lower F u.hom ht
  obtain ⟨m,g,b,hg⟩ := of_lower F u.inv hv
  change Decomp F u.hom f a at hf
  change Decomp F u.inv g b at hg
  let _ := quotientRing q
  have : Nontrivial (End Q) :=
    ⟨1,0,fun he => nz ((IsZero.iff_id_eq_zero Q).mpr (congrArg End.asHom he))⟩
  let t := Finset.univ.image a ∪ Finset.univ.image b
  have ha (i) : a i ∈ t := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hb (j) : b j ∈ t := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨l,hl,hm⟩ := Coefficients.finite_character k t
  choose R hR using reading F l
  have hid (T : C.carrier) : R T T (𝟙 (F.obj T) ▷ Q) = 𝟙 _ := by
    have ht := hR T T (𝟙 T) 1
    rw [hl] at ht
    simpa only [one_smul,one_h,F.map_id,tensorHom_id] using ht
  have hfg := hf.compose hg l (fun i j => hm _ (hb j) _ (ha i)) _ (hR X X)
  have hgf := hg.compose hf l (fun i j => hm _ (ha j) _ (hb i)) _ (hR Y Y)
  rw [Iso.hom_inv_id,hid] at hfg
  rw [Iso.inv_hom_id,hid] at hgf
  refine ⟨⟨_,_,hfg.symm,hgf.symm⟩,?_⟩
  have he : F.map p ≫ u.hom =
      (δ F X X ≫ u.hom ▷ F.obj X ≫ μ F Y X) ≫
        (δ F Y X ≫ F.obj Y ◁ u.hom ≫ μ F Y Y) ≫ F.map w := by
    rw [h,Nilpotence.pair,MonoidalCategory.tensorHom_def]
    simp only [Category.assoc,Functor.Monoidal.μ_δ_assoc]
  have hleft := (hf.pre p).read _ (hR _ _) (l := l)
  have hright := (hf.right X).compose ((hf.left Y).post w) l
    (fun i j => hm _ (ha j) _ (ha i)) _ (hR _ _)
  rw [he,hright] at hleft
  dsimp only
  rw [MonoidalCategory.tensorHom_def]
  simpa only [Preadditive.comp_sum,Preadditive.sum_comp,Linear.comp_smul,Linear.smul_comp,
    sum_whiskerRight,whiskerLeft_sum,MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight,Category.assoc, Finset.smul_sum] using hleft.symm

end
end OMA.S_arxiv_2306_09745.QuotientScalars

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.QuotientScalars
universe u

noncomputable section

open Schur Regularity Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}

variable (C)

/-- A nonzero extension suffices. The ambient unit need not be simple,
the scalar extension need not be algebraic, and no generation, local
lifting or finite length assumption is made on the ambient category. -/
def WeakExtension : Prop :=
  ∀ (A : PretannakianCat k) (J L : TensorFunctor A C)
    (M : A.carrier) (p : M ⊗ M ⟶ M),
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : Abelian D) (_ : Linear k D)
      (_ : MonoidalCategory D) (_ : SymmetricCategory D)
      (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D)
      (_ : ∀ T : D, PreservesFiniteColimits (tensorRight T))
      (_ : ∀ T : D, PreservesFiniteColimits (tensorLeft T))
      (F : C.carrier ⥤ D) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
      (_ : PreservesFiniteColimits F) (_ : ¬ IsZero (𝟙_ D))
      (u : F.obj (J.functor.obj M) ≅ F.obj (L.functor.obj M)),
        F.map (Binary.image J p) ≫ u.hom = Nilpotence.pair F u.hom u.hom ≫ F.map (Binary.image L p)

theorem weak_iff [IsAlgClosed k] (hn : MN C) : WeakExtension C ↔ Subterminal C := by
  rw [Binary.subterminal_iff_one_operation]
  constructor
  · intro h A J L M p
    obtain ⟨D,cd,ab,li,mo,sy,mp,ml,tr,tl,F,br,ad,lin,col,si,u,hu⟩ := h A J L M p
    exact descend F hn si
      (Binary.image J p) (Binary.image L p) u hu
  · intro h A J L M p
    have tr : ∀ T : C.carrier, PreservesFiniteColimits (tensorRight T) := fun T => by
      have := (tensorRightAdjunction T (Tᘁ)).isLeftAdjoint
      infer_instance
    have tl : ∀ T : C.carrier, PreservesFiniteColimits (tensorLeft T) := fun T => by
      let _ : HasLeftDual T := BraidedCategory.hasLeftDualOfHasRightDual
      have := (tensorLeftAdjunction (ᘁT) T).isLeftAdjoint
      infer_instance
    obtain ⟨u,hu⟩ := h A J L M p
    let F := 𝟭 C.carrier
    refine ⟨C.carrier,C.category,C.abelian,C.linear,C.monoidal,C.symmetric,
      C.monoidalPreadditive,C.monoidalLinear,tr,tl,F,inferInstance,inferInstance,
      inferInstance,inferInstance,nonzero_unit C,F.mapIso u,?_⟩
    unfold Binary.Preserves at hu
    have h' := congrArg F.map hu
    rw [F.map_comp,F.map_comp,Functor.Monoidal.map_tensor] at h'
    exact h'

theorem of_weak_extensions
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (E : PretannakianCat K),
      Incompressible E → MN E ∧ WeakExtension E ∧
      ∀ (A B : PretannakianCat K) (P : TensorFunctor A B), P.IsSurjective →
        TensorFunctor A E → Partner E B) : Conjecture.{u} := by
  intro K _ _ E hi
  obtain ⟨hn,hw,hp⟩ := h K E hi
  exact Nilpotence.consequences E hi hn
    ((external_iff E hn).mpr ((weak_iff E hn).mp hw)) hp

end
end OMA.S_arxiv_2306_09745.QuotientScalars


#print axioms OMA.S_arxiv_2306_09745.QuotientScalars.quotient_comm
#print axioms OMA.S_arxiv_2306_09745.QuotientScalars.local_two
#print axioms OMA.S_arxiv_2306_09745.QuotientScalars.descend
#print axioms OMA.S_arxiv_2306_09745.QuotientScalars.weak_iff
#print axioms OMA.S_arxiv_2306_09745.QuotientScalars.of_weak_extensions
