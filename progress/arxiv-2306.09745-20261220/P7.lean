import P6

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Nilpotence
universe u

noncomputable section

open Schur Regularity

variable {k : Type u} [Field k] (C : PretannakianCat k)

variable {X W : C.carrier}

/-- Universal-property formulation of nilpotence of the degree-one
part invisible to all maps to the tensor unit. -/
def MN : Prop :=
  ∀ (X W : C.carrier) (i : W ⟶ X), (∀ v : X ⟶ 𝟙_ C.carrier, i ≫ v = 0) →
    ∃ r : ℕ, ∀ (Y : C.carrier) (t : tensorPower X (r+1) ⟶ Y),
      (∀ σ : Equiv.Perm (Fin (r+1)), action C X σ ≫ t = t) →
      powerMap i (r+1) ≫ t = 0

/-- A weaker condition testing only simples without maps to the unit.
The vanishing of a norm makes sense in all characteristics. -/
def SimpleNorm : Prop :=
  ∀ X : C.carrier, Simple X → (∀ v : X ⟶ 𝟙_ C.carrier, v = 0) →
    ∃ r : ℕ, ∑ σ : Equiv.Perm (Fin (r+1)), action C X σ = 0

lemma power_id (X : C.carrier) (n : ℕ) : powerMap (𝟙 X) n = 𝟙 _ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powerMap,ih,id_tensorHom_id]; rfl

lemma norm_fixed (X : C.carrier) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    action C X σ ≫ (∑ τ : Equiv.Perm (Fin n), action C X τ) =
      ∑ τ : Equiv.Perm (Fin n), action C X τ := by
  rw [Preadditive.comp_sum]
  simp only [← action_mul]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (action C X)

theorem MN.norm (h : MN C) : SimpleNorm C := by
  intro X _ hx
  obtain ⟨r,hr⟩ := h X X (𝟙 X) fun v => by rw [hx v,comp_zero]
  exact ⟨r, by simpa only [power_id, Category.id_comp] using hr _ _ (norm_fixed C X)⟩

lemma unit_word (n : ℕ) (w : List ℕ) : wordMap (𝟙_ C.carrier) n w = 𝟙 _ := by
  have ha (m j : ℕ) : adjacent (𝟙_ C.carrier) m j = 𝟙 _ := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero => rfl
      | succ m =>
        cases j with
        | zero =>
          rw [adjacent,lastSwap,braiding_tensorUnit_left,unitors_equal,
            Iso.hom_inv_id, whiskerLeft_id,Category.id_comp,Iso.hom_inv_id]
          rfl
        | succ j => rw [adjacent,ih,id_whiskerRight]; rfl
  induction w with
  | nil => rfl
  | cons j w ih => rw [wordMap,ha,Category.id_comp,ih]

lemma unit_relation : HasRelation C (𝟙_ C.carrier) := by
  refine ⟨1,fun h => ?_⟩
  have e : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = 1 :=
    h.injective (by unfold action; rw [unit_word,unit_word])
  have := DFunLike.congr_fun e 0
  simp at this

theorem SimpleNorm.growth (h : SimpleNorm C) : ModerateGrowth C := by
  apply (moderate_iff_simple C).mpr
  intro X hx
  by_cases ht : ∀ v : X ⟶ 𝟙_ C.carrier, v = 0
  · obtain ⟨r,hr⟩ := h X hx ht
    refine ⟨r,fun hi => ?_⟩
    have hm := Fintype.linearIndependent_iff.mp hi (fun _ => (1 : k))
      (by simpa only [one_smul] using hr) 1
    exact one_ne_zero hm
  · push Not at ht
    obtain ⟨v,hv⟩ := ht
    have := mono_of_nonzero_from_simple hv
    let I : TensorFunctor C C := { functor := 𝟭 _ }
    exact relation_subquotient C I (X := 𝟙_ C.carrier) v (𝟙 X) (unit_relation C)

theorem MN.growth (h : MN C) : ModerateGrowth C := SimpleNorm.growth C (h.norm C)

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
  (F : C.carrier ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  {X Y W : C.carrier}

/-- A relation true after quotienting by all the permutation differences
is still true after any right exact extension. -/
lemma map_fixed {n : ℕ} (i : W ⟶ X) (h : ∀ (Y : C.carrier)
    (t : tensorPower X n ⟶ Y), (∀ σ, action C X σ ≫ t = t) → powerMap i n ≫ t = 0)
    {T : D} (v : F.obj (tensorPower X n) ⟶ T)
    (hv : ∀ σ, F.map (action C X σ) ≫ v = v) :
    F.map (powerMap i n) ≫ v = 0 := by
  have : HasFiniteBiproducts C.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  let S := fun _ : Equiv.Perm (Fin n) => tensorPower X n
  let q : (⨁ S) ⟶ tensorPower X n :=
    biproduct.desc (fun σ => action C X σ - 𝟙 _)
  have hq (σ : Equiv.Perm (Fin n)) : biproduct.ι S σ ≫ q = action C X σ - 𝟙 _ :=
    biproduct.ι_desc _ _
  have hz : powerMap i n ≫ cokernel.π q = 0 := by
    apply h
    intro σ
    have he := congrArg (fun z => biproduct.ι S σ ≫ z) (cokernel.condition q)
    rwa [← Category.assoc,hq,Preadditive.sub_comp,Category.id_comp,comp_zero,
      sub_eq_zero] at he
  have hk : F.map q ≫ v = 0 := by
    rw [← Category.id_comp (F.map q), ← F.map_id, ← biproduct.total, F.map_sum,
      Preadditive.sum_comp, Preadditive.sum_comp]
    apply Finset.sum_eq_zero
    intro σ _
    rw [Functor.map_comp,Category.assoc (F.map (biproduct.π S σ)),← Functor.map_comp, hq,F.map_sub,F.map_id,
      Category.assoc,Preadditive.sub_comp, hv,Category.id_comp,sub_self,comp_zero]
  let hc := CokernelCofork.mapIsColimit _ (cokernelIsCokernel q) F
  let g : F.obj (cokernel q) ⟶ T := hc.desc (CokernelCofork.ofπ v hk)
  have he : F.map (cokernel.π q) ≫ g = v :=
    hc.fac (CokernelCofork.ofπ v hk) WalkingParallelPair.one
  rw [← he,← Functor.map_comp_assoc,hz,F.map_zero,zero_comp]

variable [MonoidalCategory D] [SymmetricCategory D] [F.Braided]

omit [F.Additive] [PreservesFiniteColimits F] [Abelian D] in
lemma compare_power (i : W ⟶ X) (n : ℕ) :
    (powerComparison F W n).hom ≫ F.map (powerMap i n) =
      powerMap (F.map i) n ≫ (powerComparison F X n).hom := by
  induction n with
  | zero =>
    change ε F ≫ F.map (𝟙 (𝟙_ C.carrier)) = 𝟙 (𝟙_ D) ≫ ε F
    rw [F.map_id,Category.id_comp,Category.comp_id]
  | succ n ih =>
    change (((powerComparison F W n).hom ⊗ₘ 𝟙 _) ≫ μ F _ _) ≫ F.map (powerMap i n ⊗ₘ i) =
      (powerMap (F.map i) n ⊗ₘ F.map i) ≫ ((powerComparison F X n).hom ⊗ₘ 𝟙 _) ≫ μ F _ _
    rw [Category.assoc,← μ_natural,tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,
      ih, Category.id_comp, Category.comp_id]

omit [F.Additive] [PreservesFiniteColimits F] [Abelian D] in
lemma op_unit {n : ℕ} (σ : Equiv.Perm (Fin n)) : op F (𝟙_ C.carrier) σ = 𝟙 _ := by
  apply (cancel_mono (powerComparison F (𝟙_ C.carrier) n).hom).mp
  rw [← transport,action,unit_word,F.map_id,Category.comp_id,Category.id_comp]

variable [MonoidalPreadditive D] [∀ Z : D, PreservesFiniteColimits (tensorRight Z)]
  [F.Faithful]

omit [PreservesFiniteColimits F] in
lemma power_ne (he : EpicScalars F) (f : F.obj X ⟶ F.obj Y) (hf : f ≠ 0) :
    ∀ n, powerMap f n ≠ 0 := by
  intro n
  induction n with
  | zero => exact one_nonzero F
  | succ n ih =>
    change powerMap f n ⊗ₘ f ≠ 0
    intro hh
    apply tensor_nonzero F he f (powerMap f n) hf ih
    apply (cancel_epi (β_ _ _).hom).mp
    rw [← BraidedCategory.braiding_naturality,hh,zero_comp,comp_zero]

omit [Abelian D] [SymmetricCategory D] [MonoidalPreadditive D]
    [∀ Z : D, PreservesFiniteColimits (tensorRight Z)] in
lemma power_comp {U V T : D} (f : U ⟶ V) (g : V ⟶ T) (n : ℕ) :
    powerMap (f ≫ g) n = powerMap f n ≫ powerMap g n := by
  induction n with
  | zero => change 𝟙 (𝟙_ D) = 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D); simp
  | succ n ih =>
    change powerMap (f ≫ g) n ⊗ₘ (f ≫ g) =
      (powerMap f n ⊗ₘ f) ≫ (powerMap g n ⊗ₘ g)
    rw [tensorHom_comp_tensorHom,ih]

theorem MN.kills (h : MN C) (he : EpicScalars F)
    (i : W ⟶ X) (hi : ∀ v : X ⟶ 𝟙_ C.carrier, i ≫ v = 0)
    (f : F.obj X ⟶ F.obj (𝟙_ C.carrier)) :
    F.map i ≫ f = 0 := by
  obtain ⟨r,hr⟩ := h X W i hi
  let n := r+1
  let z := (powerComparison F X n).inv ≫ powerMap f n
  have hz (σ : Equiv.Perm (Fin n)) : F.map (action C X σ) ≫ z = z := by
    apply (cancel_epi (powerComparison F X n).hom).mp
    dsimp only [z]
    rw [← Category.assoc,transport, Category.assoc,Iso.hom_inv_id_assoc,← op_natural,
      op_unit, Category.comp_id]
  have hv := map_fixed F i hr z hz
  by_contra hn
  apply power_ne F he (F.map i ≫ f) hn n
  rw [power_comp, ← Category.comp_id (powerMap (F.map i) n),
    ← Iso.hom_inv_id (powerComparison F X n), ← Category.assoc, ← compare_power,
    Category.assoc,Category.assoc]
  exact (congrArg ((powerComparison F W n).hom ≫ ·) hv).trans comp_zero

end
end OMA.S_arxiv_2306_09745.Nilpotence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Nilpotence
universe u

noncomputable section

open Schur Regularity

variable {k : Type u} [Field k] (C : PretannakianCat k)

variable {X : C.carrier} {n : ℕ}

lemma coordinates (b : Module.Basis (Fin n) k (X ⟶ 𝟙_ C.carrier)) :
    ∃ (U : C.carrier) (p : X ⟶ U) (e : Fin n → (𝟙_ C.carrier ⟶ U))
      (q : Fin n → (U ⟶ 𝟙_ C.carrier)),
      Epi p ∧ (∀ i, p ≫ q i = b i) ∧ (∑ i, q i ≫ e i) = 𝟙 U ∧
      (∀ i, e i ≫ q i = 𝟙 _) ∧ (∀ i j, i ≠ j → e i ≫ q j = 0) := by
  classical
  have : HasFiniteBiproducts C.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  let S := fun _ : Fin n => 𝟙_ C.carrier
  let p : X ⟶ ⨁ S := biproduct.lift (fun i => b i)
  have hp (i : Fin n) : p ≫ biproduct.π S i = b i := biproduct.lift_π _ _
  refine ⟨⨁ S,p,biproduct.ι S,biproduct.π S,?_,hp,biproduct.total,
    fun i => biproduct.ι_π_self S i,?_⟩
  case refine_2 =>
    intro i j h
    rw [biproduct.ι_π, dif_neg h]
  by_contra hn
  have hz : ¬ IsZero (cokernel p) := by
    intro h
    apply hn
    exact Preadditive.epi_of_isZero_cokernel p h
  have := (C.isPretannakian.finiteLength (cokernel p)).2
  obtain ⟨Y,s,ep,hs⟩ := simple_quotient (cokernel p) hz
  have ht : ∃ i, biproduct.ι S i ≫ cokernel.π p ≫ s ≠ 0 := by
    by_contra! h
    have he : cokernel.π p ≫ s = 0 := by
      apply biproduct.hom_ext'
      intro i
      rw [h,comp_zero]
    exact Simple.not_isZero Y (IsZero.of_epi_eq_zero _ he)
  obtain ⟨j,hj⟩ := ht
  let w := biproduct.ι S j ≫ cokernel.π p ≫ s
  have := simple_unit C
  have : IsIso w := isIso_of_hom_simple (X := 𝟙_ C.carrier) hj
  let v := cokernel.π p ≫ s ≫ inv w
  have nz : v ≠ 0 := fun h => nonzero_unit C (IsZero.of_epi_eq_zero _ h)
  choose c hc using fun i => C.isPretannakian.endUnit_bijective.2 (biproduct.ι S i ≫ v)
  change ∀ i, c i • 𝟙 (S i) = biproduct.ι S i ≫ v at hc
  have hv : ∑ i, c i • b i = 0 := by
    have he : (p ≫ (∑ i, biproduct.π S i ≫ biproduct.ι S i)) ≫ v = 0 := by
      rw [biproduct.total,Category.comp_id]
      simp [v]
    rw [Preadditive.comp_sum,Preadditive.sum_comp] at he
    have h (i : Fin n) :
        (p ≫ biproduct.π S i ≫ biproduct.ι S i) ≫ v = c i • b i := by
      rw [Category.assoc,Category.assoc,← hc,Linear.comp_smul,Category.comp_id,
        Linear.comp_smul,hp]
    simpa only [h] using he
  have hh := Fintype.linearIndependent_iff.mp b.linearIndependent c hv
  apply nz
  apply biproduct.hom_ext'
  intro i
  rw [← hc,hh,zero_smul,comp_zero]

variable {C} {D : Type (u+1)} [Category.{u} D] [Abelian D]
  (F : C.carrier ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  {Y W : C.carrier}

lemma scaled_coordinates (b : Module.Basis (Fin n) k (X ⟶ 𝟙_ C.carrier))
    (t : F.obj X ⟶ F.obj (𝟙_ C.carrier))
    (h : ∀ (W : C.carrier) (i : W ⟶ X), (∀ v : X ⟶ 𝟙_ C.carrier, i ≫ v = 0) →
      F.map i ≫ t = 0) :
    ∃ a : Fin n → (F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier)),
      t = ∑ i, F.map (b i) ≫ a i := by
  obtain ⟨U,p,e,q,ep,hp,hq,_,_⟩ := coordinates C b
  have hz : F.map (kernel.ι p) ≫ t = 0 := by
    apply h
    intro v
    rw [← b.sum_repr v,Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Linear.comp_smul, ← hp i, kernel.condition_assoc,zero_comp,smul_zero]
  have hc := Abelian.epiIsCokernelOfKernel (f := p) _ (kernelIsKernel p)
  let hm := CokernelCofork.mapIsColimit _ hc F
  let g : F.obj U ⟶ F.obj (𝟙_ C.carrier) := hm.desc (CokernelCofork.ofπ t hz)
  have hg : F.map p ≫ g = t := hm.fac (CokernelCofork.ofπ t hz) WalkingParallelPair.one
  refine ⟨fun i => F.map (e i) ≫ g,?_⟩
  have he := congrArg (fun z => F.map p ≫ F.map z ≫ g) hq
  simp only [F.map_sum,F.map_comp,Preadditive.comp_sum,Preadditive.sum_comp,Category.assoc,
    F.map_id,Category.id_comp] at he
  rw [← hg, ← he]
  simp only [← hp,Functor.map_comp,Category.assoc]

lemma scaled_injective (b : Module.Basis (Fin n) k (X ⟶ 𝟙_ C.carrier))
    (a : Fin n → (F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier)))
    (h : ∑ i, F.map (b i) ≫ a i = 0) : ∀ i, a i = 0 := by
  classical
  obtain ⟨U,p,e,r,ep,hp,_,hs,ht⟩ := coordinates C b
  have ha : ∑ l, F.map (r l) ≫ a l = 0 := by
    apply (cancel_epi (F.map p)).mp
    simpa only [Preadditive.comp_sum,← Functor.map_comp_assoc,hp,comp_zero] using h
  intro i
  have hv := congrArg (F.map (e i) ≫ ·) ha
  rw [Preadditive.comp_sum,Finset.sum_eq_single i,← Functor.map_comp_assoc,hs,F.map_id,
    Category.id_comp,comp_zero] at hv
  · exact hv
  · intro j _ hj
    rw [← Functor.map_comp_assoc,ht i j (Ne.symm hj),F.map_zero,zero_comp]
  · simp

end
end OMA.S_arxiv_2306_09745.Nilpotence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Nilpotence
universe u

noncomputable section

open Schur Regularity

variable {D : Type (u+1)} [Category.{u} D] [MonoidalCategory D]

/-- Transport an endomorphism of the unit to any object. -/
def act (a : End (𝟙_ D)) (T : D) : T ⟶ T :=
  (λ_ T).inv ≫ a.asHom ▷ T ≫ (λ_ T).hom

@[reassoc]
lemma act_natural (a : End (𝟙_ D)) {T U : D} (f : T ⟶ U) :
    f ≫ act a U = act a T ≫ f := by
  rw [act,act,leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    leftUnitor_naturality,Category.assoc,Category.assoc]

lemma act_unit (a : End (𝟙_ D)) : act a (𝟙_ D) = a.asHom := by
  rw [act,unitors_equal,rightUnitor_naturality, ← unitors_equal,Iso.inv_hom_id_assoc]

@[simp] lemma act_one (T : D) : act (1 : End (𝟙_ D)) T = 𝟙 T := by
  simp [act]

lemma act_mul (a b : End (𝟙_ D)) (T : D) :
    act (a*b) T = act b T ≫ act a T := by
  simp [act]

lemma act_left (a : End (𝟙_ D)) (T U : D) :
    act a (T ⊗ U) = act a T ▷ U := by
  rw [act, act, leftUnitor_tensor_hom, leftUnitor_tensor_inv, whiskerRight_tensor]
  simp

lemma act_right [BraidedCategory D] (a : End (𝟙_ D)) (T U : D) :
    act a (T ⊗ U) = T ◁ act a U := by
  apply (cancel_mono (β_ T U).hom).mp
  rw [← act_natural,act_left a U T]
  simpa only [id_tensorHom,tensorHom_id] using
    (BraidedCategory.braiding_naturality (𝟙 T) (act a U)).symm

lemma unit_mul_comm (a b : End (𝟙_ D)) : a * b = b * a := by
  have h := act_natural a b.asHom
  rw [act_unit] at h
  exact End.ext h

variable [Preadditive D] [MonoidalPreadditive D]

instance scalars : CommRing (End (𝟙_ D)) where
  mul_comm := unit_mul_comm
  __ := (inferInstance : Ring (End (𝟙_ D)))

@[simp] lemma act_zero (T : D) : act (0 : End (𝟙_ D)) T = 0 := by simp [act]

lemma act_add (a b : End (𝟙_ D)) (T : D) : act (a+b) T = act a T + act b T := by
  rw [act, show (a+b).asHom = a.asHom + b.asHom from rfl]
  simp [act,Preadditive.comp_add,Preadditive.add_comp]

lemma act_smul {k : Type u} [Field k] [Linear k D] [MonoidalLinear k D]
    (c : k) (a : End (𝟙_ D)) (T : D) : act (c • a) T = c • act a T := by
  rw [act, show (c • a).asHom = c • a.asHom from rfl]
  simp [act, Linear.smul_comp, Linear.comp_smul]

omit [Preadditive D] [MonoidalPreadditive D] in
lemma act_end {U : D} (e : 𝟙_ D ≅ U) (f : U ⟶ U) :
    ∃ a : End (𝟙_ D), act a U = f := by
  refine ⟨End.of (e.hom ≫ f ≫ e.inv),?_⟩
  apply (cancel_epi e.hom).mp
  rw [act_natural,act_unit]
  simp

omit [Preadditive D] [MonoidalPreadditive D] in
lemma act_inj {U : D} (e : 𝟙_ D ≅ U) : Function.Injective (fun a : End (𝟙_ D) => act a U) := by
  intro a b h
  change act a U = act b U at h
  apply End.ext
  apply (cancel_mono e.hom).mp
  rw [← act_unit, ← act_unit, ← act_natural, ← act_natural, h]

end
end OMA.S_arxiv_2306_09745.Nilpotence

#print axioms OMA.S_arxiv_2306_09745.Nilpotence.MN.growth
#print axioms OMA.S_arxiv_2306_09745.Nilpotence.MN.kills
#print axioms OMA.S_arxiv_2306_09745.Nilpotence.scaled_injective
