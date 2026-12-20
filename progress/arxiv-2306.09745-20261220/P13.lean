import P12

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.MatrixTests
universe u

noncomputable section

variable {C E : Type (u+1)} [Category.{u} C] [MonoidalCategory C]
  [Category.{u} E] [MonoidalCategory E]

scoped instance prod_braiding [BraidedCategory C] : BraidedCategory (C × C) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_left := by intros; ext <;> apply BraidedCategory.braiding_naturality_left
  braiding_naturality_right := by intros; ext <;> apply BraidedCategory.braiding_naturality_right
  hexagon_forward := by intros; ext <;> apply BraidedCategory.hexagon_forward
  hexagon_reverse := by intros; ext <;> apply BraidedCategory.hexagon_reverse

scoped instance prod_braided [BraidedCategory C] [BraidedCategory E]
    (F G : C ⥤ E) [F.Braided] [G.Braided] : (F.prod G).Braided where
  braided := by intros; ext <;> apply Functor.LaxBraided.braided

scoped instance tensor_braided [SymmetricCategory C] : (tensor C).Braided where
  braided X Y := by
    change tensorμ X.1 X.2 Y.1 Y.2 ≫ ((β_ X.1 Y.1).hom ⊗ₘ (β_ X.2 Y.2).hom) =
      (β_ (X.1 ⊗ X.2) (Y.1 ⊗ Y.2)).hom ≫ tensorμ Y.1 Y.2 X.1 X.2
    simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y.2 X.1,
      MonoidalCategory.tensorHom_def]

end
end OMA.S_arxiv_2306_09745.MatrixTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.MatrixTests
universe u

noncomputable section

variable {C E : Type (u+1)} [Category.{u} C] [MonoidalCategory C] [BraidedCategory C]
  [Category.{u} E] [MonoidalCategory E] [SymmetricCategory E]
  (L : C ⥤ E) [L.Braided]

abbrev Tests := CostructuredArrow L (𝟙_ E)

def forget : Tests L ⥤ C := CostructuredArrow.proj _ _

instance : (forget L).Faithful := inferInstanceAs (CostructuredArrow.proj L (𝟙_ E)).Faithful

variable {L}

def testProd (X Y : Tests L) : Tests L :=
  CostructuredArrow.mk (δ L X.left Y.left ≫ (X.hom ⊗ₘ Y.hom) ≫ (λ_ _).hom)

def testUnit (L : C ⥤ E) [L.Braided] : Tests L := CostructuredArrow.mk (η L)

lemma test_map {X Y Z W : Tests L} (f : X ⟶ Y) (g : Z ⟶ W) :
    L.map (f.left ⊗ₘ g.left) ≫ (testProd Y W).hom = (testProd X Z).hom := by
  change _ ≫ δ L _ _ ≫ (Y.hom ⊗ₘ W.hom) ≫ _ = δ L _ _ ≫ (X.hom ⊗ₘ Z.hom) ≫ _
  rw [← δ_natural_assoc,tensorHom_comp_tensorHom_assoc,
    CostructuredArrow.w,CostructuredArrow.w]

lemma test_assoc (X Y Z : Tests L) :
    L.map (α_ X.left Y.left Z.left).hom ≫ (testProd X (testProd Y Z)).hom =
      (testProd (testProd X Y) Z).hom := by
  dsimp only [testProd,CostructuredArrow.mk_left,CostructuredArrow.mk_hom_eq_self]
  rw [← whiskerLeft_comp_tensorHom,← whiskerRight_comp_tensorHom,
      ← tensorHom_comp_whiskerLeft,← tensorHom_comp_whiskerRight]
  simp only [Category.assoc,← Functor.OplaxMonoidal.associativity_assoc,
    ← associator_naturality_assoc]
  congr 1
  congr 1
  congr 1
  monoidal_coherence

lemma test_left (X : Tests L) :
    L.map (λ_ X.left).hom ≫ X.hom = (testProd (testUnit L) X).hom := by
  dsimp only [testProd,testUnit,CostructuredArrow.mk_hom_eq_self,CostructuredArrow.mk_left]
  rw [MonoidalCategory.tensorHom_def,Category.assoc _ _ (λ_ _).hom,
    leftUnitor_naturality,← left_unitality_hom]
  simp only [Category.assoc]

lemma test_right (X : Tests L) :
    L.map (ρ_ X.left).hom ≫ X.hom = (testProd X (testUnit L)).hom := by
  dsimp only [testProd,testUnit,CostructuredArrow.mk_hom_eq_self,CostructuredArrow.mk_left]
  have he : (λ_ (𝟙_ E)).hom = (ρ_ (𝟙_ E)).hom := by monoidal_coherence
  rw [he,MonoidalCategory.tensorHom_def,Category.assoc _ _ (ρ_ _).hom,
    ← whisker_exchange_assoc,rightUnitor_naturality,← right_unitality_hom]
  simp only [Category.assoc]

lemma test_swap (X Y : Tests L) :
    L.map (β_ X.left Y.left).hom ≫ (testProd Y X).hom = (testProd X Y).hom := by
  dsimp only [testProd,CostructuredArrow.mk_hom_eq_self,CostructuredArrow.mk_left]
  rw [Functor.map_braiding,Category.assoc,Category.assoc,Functor.Monoidal.μ_δ_assoc,
    ← BraidedCategory.braiding_naturality_assoc]
  simp
  congr 2
  monoidal_coherence

variable (L)

scoped instance testStruct : MonoidalCategoryStruct (Tests L) where
  tensorObj := testProd
  tensorHom f g := CostructuredArrow.homMk (f.left ⊗ₘ g.left) (test_map f g)
  whiskerLeft X _ _ f := CostructuredArrow.homMk (X.left ◁ f.left) (by
    rw [← id_tensorHom]; exact test_map (𝟙 X) f)
  whiskerRight f Y := CostructuredArrow.homMk (f.left ▷ Y.left) (by
    rw [← tensorHom_id]; exact test_map f (𝟙 Y))
  tensorUnit := testUnit L
  associator X Y Z := CostructuredArrow.isoMk (α_ X.left Y.left Z.left) (test_assoc X Y Z)
  leftUnitor X := CostructuredArrow.isoMk (λ_ X.left) (test_left X)
  rightUnitor X := CostructuredArrow.isoMk (ρ_ X.left) (test_right X)

set_option backward.isDefEq.respectTransparency false in
def testData : Monoidal.InducingFunctorData (forget L) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by intros; simp; exact (Category.id_comp _).symm
  whiskerRight_eq := by intros; simp; exact (Category.id_comp _).symm
  tensorHom_eq := by intros; simp; exact (Category.id_comp _).symm
  associator_eq := by 
    intros
    simp
    erw [Category.id_comp,id_whiskerRight,Category.id_comp]
    rfl
  leftUnitor_eq := by 
    intros
    simp
    erw [Category.id_comp,id_whiskerRight,Category.id_comp]
    rfl
  rightUnitor_eq := by 
    intros
    simp
    erw [Category.id_comp,whiskerLeft_id,Category.id_comp]
    rfl

scoped instance testMonoidal : MonoidalCategory (Tests L) :=
  Monoidal.induced (forget L) (testData L)

scoped instance forgetMonoidal : (forget L).Monoidal :=
  Monoidal.fromInducedMonoidal (forget L) (testData L)

scoped instance testBraiding : BraidedCategory (Tests L) :=
  .ofFaithful (forget L)
    (fun X Y => CostructuredArrow.isoMk (β_ X.left Y.left) (test_swap X Y))
    (fun X Y => by
      change 𝟙 _ ≫ (β_ X.left Y.left).hom = (β_ X.left Y.left).hom ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id])

scoped instance forgetBraided : (forget L).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.left Y.left).hom = (β_ X.left Y.left).hom ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]

end
end OMA.S_arxiv_2306_09745.MatrixTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.MatrixTests
universe u

noncomputable section

open ConeTests
variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D) {X Y Z : A.carrier}

theorem parameters (S : Set A.carrier) (hs : 𝟙_ A.carrier ∈ S) (fin : S.Finite) :
    ∃ (T : D.carrier) (t : ∀ X ∈ S, F.functor.obj X ⟶ G.functor.obj X ⊗ T),
      t _ hs ≠ 0 ∧ ∀ X Y (hx : X ∈ S) (hy : Y ∈ S) (f : X ⟶ Y),
        F.functor.map f ≫ t Y hy = t X hx ≫ G.functor.map f ▷ T := by
  obtain ⟨c⟩ := LocalCover.finite_family F G S hs fin
  let P := G.functor.obj c.P
  let J := F.functor.obj c.J
  let g := fun X h => c.t X h ≫ (β_ J (G.functor.obj X)).hom
  let s := fun X h => tensorRightHomEquiv (F.functor.obj X) P (Pᘁ) _ (g X h)
  refine ⟨J ⊗ Pᘁ,fun X h => s X h ≫ (α_ _ _ _).hom,?_,?_⟩
  · intro hz
    have h1 : s _ hs = 0 := (cancel_mono (α_ _ _ _).hom).mp (by rw [zero_comp]; exact hz)
    have h2 : g _ hs = 0 := by
      apply (tensorRightHomEquiv _ P (Pᘁ) _).injective
      rw [show tensorRightHomEquiv _ P (Pᘁ) _ (g _ hs) = 0 from h1]
      simp [tensorRightHomEquiv]
    have h3 : c.t _ hs = 0 := (cancel_mono (β_ _ _).hom).mp (by rw [zero_comp]; exact h2)
    rw [c.normalize] at h3
    have := c.ep
    have := c.mj
    apply tensor_ne_zero D (f := F.functor.map c.j) (g := G.functor.map c.p) _ _ h3
    · intro h
      exact nonzero_unit D (IsZero.of_mono_eq_zero (ε F.functor ≫ F.functor.map c.j)
        (by rw [h,comp_zero]))
    · intro h
      exact nonzero_unit D (IsZero.of_epi_eq_zero (G.functor.map c.p ≫ η G.functor)
        (by rw [h,zero_comp]))
  intro X Y hx hy f
  have he : F.functor.map f ▷ P ≫ g Y hy = g X hx ≫ G.functor.map f ▷ J := by
    unfold g
    rw [← Category.assoc,c.natural hx hy f,Category.assoc,
      BraidedCategory.braiding_naturality_right,Category.assoc]
  have h : F.functor.map f ≫ s Y hy = s X hx ≫ (G.functor.map f ▷ J) ▷ (Pᘁ) := by
    apply (tensorRightHomEquiv _ P (Pᘁ) _).symm.injective
    unfold s
    rw [tensorRightHomEquiv_symm_naturality,Equiv.symm_apply_apply,
      ← tensorRightHomEquiv_naturality,Equiv.symm_apply_apply,he]
  rw [← Category.assoc,h,Category.assoc,associator_naturality_left,← Category.assoc]

abbrev Pairs (A : PretannakianCat k) := Tests (tensor A.carrier)

abbrev R : Pairs A ⥤ D.carrier :=
  forget (tensor A.carrier) ⋙ (G.functor.prod F.functor) ⋙ tensor D.carrier

def value (h : Y ⊗ X ⟶ 𝟙_ A.carrier) :
    G.functor.obj Y ⊗ G.functor.obj X ⟶ 𝟙_ D.carrier :=
  μ G.functor Y X ≫ G.functor.map h ≫ η G.functor

lemma value_nat {X' Y' : A.carrier} (f : Y ⟶ Y') (g : X ⟶ X')
    (h : Y' ⊗ X' ⟶ 𝟙_ A.carrier) :
    (G.functor.map f ⊗ₘ G.functor.map g) ≫ value G h =
      value G ((f ⊗ₘ g) ≫ h) := by
  rw [value,value,μ_natural_assoc,Functor.map_comp,Category.assoc]

variable {T : D.carrier}

def entry (h : Y ⊗ X ⟶ 𝟙_ A.carrier)
    (u : F.functor.obj X ⟶ G.functor.obj X ⊗ T) :
    G.functor.obj Y ⊗ F.functor.obj X ⟶ T :=
  G.functor.obj Y ◁ u ≫ (α_ _ _ _).inv ≫ value G h ▷ T ≫ (λ_ _).hom

lemma entry_nat {X' Y' : A.carrier} (f : Y ⟶ Y') (g : X ⟶ X')
    (h : Y' ⊗ X' ⟶ 𝟙_ A.carrier) (u : F.functor.obj X ⟶ G.functor.obj X ⊗ T)
    (v : F.functor.obj X' ⟶ G.functor.obj X' ⊗ T)
    (he : F.functor.map g ≫ v = u ≫ G.functor.map g ▷ T) :
    (G.functor.map f ⊗ₘ F.functor.map g) ≫ entry F G h v =
      entry F G ((f ⊗ₘ g) ≫ h) u := by
  rw [entry, entry,tensorHom_comp_whiskerLeft_assoc,he,← whiskerLeft_comp_tensorHom_assoc,
    ← tensorHom_id (G.functor.map g),associator_inv_naturality_assoc,
    tensorHom_id,← comp_whiskerRight_assoc,value_nat]

lemma entry_unit (u : F.functor.obj (𝟙_ A.carrier) ⟶ G.functor.obj (𝟙_ A.carrier) ⊗ T)
    (hu : u ≠ 0) : entry F G (λ_ (𝟙_ A.carrier)).hom u ≠ 0 := by
  have h : IsIso (value G (λ_ (𝟙_ A.carrier)).hom) := by unfold value; infer_instance
  intro e
  apply hu
  let W := G.functor.obj (𝟙_ A.carrier)
  have he : W ◁ u = 0 := by
    apply (cancel_mono ((α_ W W T).inv ≫ value G (λ_ _).hom ▷ T ≫ (λ_ _).hom)).mp
    rw [zero_comp]
    exact e
  apply (cancel_epi (λ_ _).hom).mp
  rw [comp_zero,← leftUnitor_naturality]
  have hz : (𝟙_ D.carrier) ◁ u = 0 := by
    apply (cancel_mono (ε G.functor ▷ (W ⊗ T))).mp
    rw [whisker_exchange,zero_comp,he,comp_zero]
  rw [hz,zero_comp]

theorem finite_point : FinitePoint (R F G) := by
  classical
  intro S hs
  let K := insert (𝟙_ A.carrier) ((fun a : Pairs A => a.left.2) '' S)
  have hk : 𝟙_ A.carrier ∈ K := Set.mem_insert _ _
  obtain ⟨T,t,ht,hn⟩ := parameters F G K hk ((hs.image _).insert _)
  let u := fun X => if h : X ∈ K then t X h else 0
  refine ⟨T,fun a => entry F G (X := a.left.2) (Y := a.left.1) a.hom (u a.left.2),?_,?_⟩
  · intro a ha b hb f
    have h : F.functor.map f.left.2 ≫ u b.left.2 = u a.left.2 ≫ G.functor.map f.left.2 ▷ T := by
      have h1 : a.left.2 ∈ K := Set.mem_insert_of_mem _ ⟨a,ha,rfl⟩
      have h2 : b.left.2 ∈ K := Set.mem_insert_of_mem _ ⟨b,hb,rfl⟩
      unfold u
      rw [dif_pos h1,dif_pos h2]
      exact hn _ _ h1 h2 _
    have he : (f.left.1 ⊗ₘ f.left.2) ≫ b.hom = a.hom := CostructuredArrow.w f
    exact (entry_nat F G f.left.1 f.left.2 b.hom _ _ h).trans
      (congrArg (fun x => entry F G (X := a.left.2) (Y := a.left.1) x (u a.left.2)) he)
  intro hz
  apply entry_unit F G (T := T) (u (𝟙_ A.carrier)) (by unfold u; rw [dif_pos hk]; exact ht)
  apply (cancel_epi (ε (R F G))).mp
  exact hz.trans comp_zero.symm

end
end OMA.S_arxiv_2306_09745.MatrixTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.MatrixTests
universe u

noncomputable section

open ConeTests
variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D) {X Y Z : A.carrier}

def box (h : Y ⊗ X ⟶ 𝟙_ A.carrier) : Pairs A :=
  CostructuredArrow.mk (Y := (Y,X)) h

def canon (X : A.carrier) : Pairs A := box (ε_ X (Xᘁ))

def form (t : ∀ a, (R F G).obj a ⟶ 𝟙_ D.carrier) (h : Y ⊗ X ⟶ 𝟙_ A.carrier) :
    G.functor.obj Y ⊗ F.functor.obj X ⟶ 𝟙_ D.carrier :=
  t (box h)

lemma form_nat (t : ∀ a, (R F G).obj a ⟶ 𝟙_ D.carrier)
    (ht : ∀ a b (f : a ⟶ b), (R F G).map f ≫ t b = t a)
    {X' Y' : A.carrier} (f : Y ⟶ Y') (g : X ⟶ X') (h : Y' ⊗ X' ⟶ 𝟙_ A.carrier) :
    (G.functor.map f ⊗ₘ F.functor.map g) ≫ form F G t h =
      form F G t ((f ⊗ₘ g) ≫ h) := by
  let a : box ((f ⊗ₘ g) ≫ h) ⟶ box h := CostructuredArrow.homMk ⟨f,g⟩ rfl
  exact ht _ _ a

lemma evaluate_bijective (U : D.carrier) (X : A.carrier) :
    Function.Bijective (fun f : U ⟶ G.functor.obj X =>
      G.functor.obj (Xᘁ) ◁ f ≫ value G (ε_ X (Xᘁ))) := by
  let _ := Nilpotence.imagePair G.functor X
  exact Nilpotence.lower_bijective (k := k) U (G.functor.obj X) (G.functor.obj (Xᘁ))

lemma factor_form (h : Y ⊗ X ⟶ 𝟙_ A.carrier) :
    ∃ f : Y ⟶ Xᘁ, h = f ▷ X ≫ ε_ X (Xᘁ) := by
  let e := tensorRightHomEquiv Y X (Xᘁ) (𝟙_ A.carrier)
  refine ⟨e h ≫ (λ_ _).hom,e.injective ?_⟩
  dsimp only [e]
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

lemma decode (t : ∀ a, (R F G).obj a ⟶ 𝟙_ D.carrier)
    (ht : ∀ a b (f : a ⟶ b), (R F G).map f ≫ t b = t a) :
    ∃ e : ∀ X, F.functor.obj X ⟶ G.functor.obj X,
      (∀ X Y (h : Y ⊗ X ⟶ 𝟙_ A.carrier), form F G t h = G.functor.obj Y ◁ e X ≫ value G h) ∧
      ∀ X Y (f : X ⟶ Y), F.functor.map f ≫ e Y = e X ≫ G.functor.map f := by
  choose e he using fun X => (evaluate_bijective G (F.functor.obj X) X).2
    (form F G t (ε_ X (Xᘁ)))
  have hm (X Y) (h : Y ⊗ X ⟶ 𝟙_ A.carrier) :
      form F G t h = G.functor.obj Y ◁ e X ≫ value G h := by
    obtain ⟨f,rfl⟩ := factor_form h
    rw [← tensorHom_id,← form_nat F G t ht,← value_nat G,F.functor.map_id,G.functor.map_id,
      tensorHom_id,tensorHom_id,← he,whisker_exchange_assoc]
  refine ⟨e,hm,fun X Y f => ?_⟩
  apply (evaluate_bijective G _ Y).1
  have h := form_nat F G t ht (𝟙 (Yᘁ)) f (ε_ Y (Yᘁ))
  rw [hm,hm,← value_nat,G.functor.map_id,id_tensorHom,id_tensorHom] at h
  simpa only [MonoidalCategory.whiskerLeft_comp,Category.assoc] using h

end
end OMA.S_arxiv_2306_09745.MatrixTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.MatrixTests
universe u

noncomputable section

open ConeTests
variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D) {X Y Z : A.carrier}

variable {X' Y' : A.carrier}

def joinForm (h : Y ⊗ X ⟶ 𝟙_ A.carrier) (g : Y' ⊗ X' ⟶ 𝟙_ A.carrier) :=
  tensorδ Y X Y' X' ≫ (h ⊗ₘ g) ≫ (λ_ _).hom

def joinMap (Y X Y' X' : A.carrier) :=
  tensorμ (G.functor.obj Y) (F.functor.obj X) (G.functor.obj Y') (F.functor.obj X') ≫
    (μ G.functor Y Y' ⊗ₘ μ F.functor X X')

lemma form_times (t : ∀ a, (R F G).obj a ⟶ 𝟙_ D.carrier)
    (h : Y ⊗ X ⟶ 𝟙_ A.carrier) (g : Y' ⊗ X' ⟶ 𝟙_ A.carrier)
    (e : μ (R F G) (box h) (box g) ≫ t (box h ⊗ box g) =
      (t (box h) ⊗ₘ t (box g)) ≫ (λ_ _).hom) :
    joinMap F G Y X Y' X' ≫ form F G t (joinForm h g) =
      (form F G t h ⊗ₘ form F G t g) ≫ (λ_ _).hom := by
  let K := (G.functor.prod F.functor) ⋙ tensor D.carrier
  have hm : μ (R F G) (box h) (box g) = joinMap F G Y X Y' X' := by
    change joinMap F G Y X Y' X' ≫ K.map (𝟙 ((Y,X) ⊗ (Y',X'))) = _
    rw [K.map_id]
    exact Category.comp_id _
  rw [hm] at e
  exact e

lemma form_unit (t : ∀ a, (R F G).obj a ⟶ 𝟙_ D.carrier)
    (ht : ε (R F G) ≫ t (𝟙_ _) = 𝟙 _) :
    (ε G.functor ⊗ₘ ε F.functor) ≫ form F G t (λ_ (𝟙_ A.carrier)).hom =
      (λ_ (𝟙_ D.carrier)).hom := by
  let K := (G.functor.prod F.functor) ⋙ tensor D.carrier
  have he : ε (R F G) = (λ_ _).inv ≫ (ε G.functor ⊗ₘ ε F.functor) := by
    change ((λ_ _).inv ≫ (ε G.functor ⊗ₘ ε F.functor)) ≫ K.map (𝟙 (𝟙_ _)) = _
    rw [K.map_id]
    exact Category.comp_id _
  rw [he] at ht
  apply (cancel_epi (λ_ (𝟙_ D.carrier)).inv).mp
  rw [Iso.inv_hom_id,← Category.assoc]
  exact ht

lemma value_unit :
    (ε G.functor ⊗ₘ ε G.functor) ≫ value G (λ_ (𝟙_ A.carrier)).hom =
      (λ_ (𝟙_ D.carrier)).hom := by
  rw [value,← Category.assoc,ε_tensorHom_comp_μ]
  simp only [Category.assoc,← G.functor.map_comp_assoc,Iso.inv_hom_id,G.functor.map_id,
    Category.id_comp,leftUnitor_naturality_assoc,Functor.Monoidal.ε_η,Category.comp_id]

lemma decode_unit (e : F.functor.obj (𝟙_ A.carrier) ⟶ G.functor.obj (𝟙_ A.carrier))
    (h : (ε G.functor ⊗ₘ ε F.functor) ≫ G.functor.obj (𝟙_ A.carrier) ◁ e ≫
      value G (λ_ _).hom = (λ_ _).hom) :
    ε F.functor ≫ e = ε G.functor := by
  rw [tensorHom_comp_whiskerLeft_assoc,← value_unit G] at h
  have hv : IsIso (value G (λ_ (𝟙_ A.carrier)).hom) := by unfold value; infer_instance
  have he := (cancel_mono _).mp h
  rw [MonoidalCategory.tensorHom_def',MonoidalCategory.tensorHom_def'] at he
  have ht := (cancel_mono _).mp he
  apply (cancel_epi (λ_ _).hom).mp
  rw [← leftUnitor_naturality,ht,leftUnitor_naturality]

lemma value_times (h : Y ⊗ X ⟶ 𝟙_ A.carrier) (g : Y' ⊗ X' ⟶ 𝟙_ A.carrier) :
    joinMap G G Y X Y' X' ≫ value G (joinForm h g) =
      (value G h ⊗ₘ value G g) ≫ (λ_ _).hom := by
  have hh : μ G.functor _ _ ≫ G.functor.map (λ_ (𝟙_ A.carrier)).hom ≫ η G.functor =
      (η G.functor ⊗ₘ η G.functor) ≫ (λ_ _).hom := by
    apply (cancel_epi (ε G.functor ⊗ₘ ε G.functor)).mp
    rw [tensorHom_comp_tensorHom_assoc,Functor.Monoidal.ε_η,id_tensorHom_id,
      Category.id_comp]
    exact value_unit G
  unfold joinMap value joinForm
  rw [Category.assoc,tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc,
    ← G.functor.map_comp_assoc,tensorμ_tensorδ_assoc,G.functor.map_comp,
    Category.assoc,← μ_natural_assoc,hh]
  simp only [tensorHom_comp_tensorHom_assoc]

lemma join_pair (X X' : A.carrier) :
    (β_ (X'ᘁ : A.carrier) (Xᘁ : A.carrier)).hom ▷ (X ⊗ X') ≫ joinForm (ε_ X (Xᘁ : A.carrier)) (ε_ X' (X'ᘁ : A.carrier)) =
      ε_ (X ⊗ X') ((X'ᘁ : A.carrier) ⊗ (Xᘁ : A.carrier)) := by
  rw [joinForm,ExactPairing.tensor_evaluation,MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 (((X'ᘁ : A.carrier) ⊗ (Xᘁ : A.carrier)) ⊗ X ⊗ X') ⊗≫ (β_ (X'ᘁ : A.carrier) ((Xᘁ : A.carrier) ⊗ X)).hom ▷ X' ⊗≫
        (ε_ X (Xᘁ : A.carrier) ▷ (X'ᘁ : A.carrier)) ▷ X' ⊗≫ ε_ X' (X'ᘁ : A.carrier) := by
      rw [tensorδ,BraidedCategory.braiding_tensor_right_hom,
        SymmetricCategory.braiding_swap_eq_inv_braiding X (X'ᘁ : A.carrier)]
      monoidal
    _ = 𝟙 (((X'ᘁ : A.carrier) ⊗ (Xᘁ : A.carrier)) ⊗ X ⊗ X') ⊗≫ ((β_ (X'ᘁ : A.carrier) ((Xᘁ : A.carrier) ⊗ X)).hom ≫ ε_ X (Xᘁ : A.carrier) ▷ (X'ᘁ : A.carrier)) ▷ X' ⊗≫
        ε_ X' (X'ᘁ : A.carrier) := by monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_naturality_right]
      simp only [braiding_tensorUnit_right]
      monoidal

lemma dual_cover (X Y : A.carrier) [ExactPairing X Y] :
    ∃ f : (Xᘁ) ⟶ Y, f ▷ X ≫ ε_ X Y = ε_ X (Xᘁ) := by
  let e := tensorRightHomEquiv (Xᘁ) X Y (𝟙_ A.carrier)
  have ht : (tensorRightHomEquiv Y X Y (𝟙_ A.carrier)).symm (λ_ Y).inv = ε_ X Y := by
    apply (tensorRightHomEquiv Y X Y (𝟙_ A.carrier)).injective
    rw [Equiv.apply_symm_apply]
    change _ = (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ _ _ _).inv ≫ ε_ X Y ▷ Y
    rw [ExactPairing.coevaluation_evaluation,Iso.inv_hom_id_assoc]
  let f := e (ε_ X (Xᘁ)) ≫ (λ_ Y).hom
  have hh : e.symm (f ≫ (λ_ Y).inv) = ε_ X (Xᘁ) := by
    unfold f
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,Equiv.symm_apply_apply]
  refine ⟨f,?_⟩
  dsimp only [e] at hh
  rw [tensorRightHomEquiv_symm_naturality,ht] at hh
  exact hh

lemma join_cover (X X' : A.carrier) :
    ∃ f : ((X ⊗ X')ᘁ) ⟶ (Xᘁ) ⊗ (X'ᘁ),
      f ▷ (X ⊗ X') ≫ joinForm (ε_ X (Xᘁ)) (ε_ X' (X'ᘁ)) = ε_ (X ⊗ X') ((X ⊗ X')ᘁ) := by
  obtain ⟨f,hf⟩ := dual_cover (X ⊗ X') ((X'ᘁ : A.carrier) ⊗ (Xᘁ : A.carrier))
  refine ⟨f ≫ (β_ _ _).hom,?_⟩
  rw [comp_whiskerRight_assoc,join_pair,hf]

end
end OMA.S_arxiv_2306_09745.MatrixTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.MatrixTests
universe u

noncomputable section

open ConeTests
variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D) {X Y Z : A.carrier}

variable {X' Y' : A.carrier}

lemma test_equal (v : Y ⊗ X ⟶ 𝟙_ A.carrier)
    (hv : ∃ f : (Xᘁ) ⟶ Y, f ▷ X ≫ v = ε_ X (Xᘁ)) {U : D.carrier}
    {p q : U ⟶ G.functor.obj X}
    (h : G.functor.obj Y ◁ p ≫ value G v = G.functor.obj Y ◁ q ≫ value G v) :
    p = q := by
  obtain ⟨f,hf⟩ := hv
  apply (evaluate_bijective G U X).1
  change G.functor.obj (Xᘁ) ◁ p ≫ _ = G.functor.obj (Xᘁ) ◁ q ≫ _
  rw [← hf,← tensorHom_id,← value_nat,G.functor.map_id,tensorHom_id,
    whisker_exchange_assoc,whisker_exchange_assoc,h]

lemma detect_product (h : Y ⊗ X ⟶ 𝟙_ A.carrier) (g : Y' ⊗ X' ⟶ 𝟙_ A.carrier)
    (a : F.functor.obj X ⟶ G.functor.obj X)
    (b : F.functor.obj X' ⟶ G.functor.obj X')
    (c : F.functor.obj (X ⊗ X') ⟶ G.functor.obj (X ⊗ X'))
    (hc : joinMap F G Y X Y' X' ≫ G.functor.obj (Y ⊗ Y') ◁ c ≫ value G (joinForm h g) =
      ((G.functor.obj Y ◁ a ≫ value G h) ⊗ₘ (G.functor.obj Y' ◁ b ≫ value G g)) ≫ (λ_ _).hom) :
    G.functor.obj (Y ⊗ Y') ◁ (μ F.functor X X' ≫ c) ≫ value G (joinForm h g) =
    G.functor.obj (Y ⊗ Y') ◁ ((a ⊗ₘ b) ≫ μ G.functor X X') ≫ value G (joinForm h g) := by
  rw [← tensorHom_comp_tensorHom_assoc,← value_times] at hc
  unfold joinMap at hc
  rw [Category.assoc,tensorHom_comp_whiskerLeft_assoc,← id_tensorHom,← id_tensorHom,
    Category.assoc (tensorμ _ _ _ _),tensorμ_natural_assoc,id_tensorHom_id,
    tensorHom_comp_tensorHom_assoc,Category.id_comp] at hc
  have ep : Epi (tensorμ (G.functor.obj Y) (F.functor.obj X)
      (G.functor.obj Y') (F.functor.obj X')) :=
    inferInstanceAs (Epi (μ (tensor D.carrier)
      (G.functor.obj Y,F.functor.obj X) (G.functor.obj Y',F.functor.obj X')))
  have e := (cancel_epi _).mp hc
  rw [MonoidalCategory.tensorHom_def_assoc (μ G.functor Y Y'),
    MonoidalCategory.tensorHom_def_assoc (μ G.functor Y Y')] at e
  exact (cancel_epi _).mp e

lemma decode_times (t : ∀ a, (R F G).obj a ⟶ 𝟙_ D.carrier)
    (e : ∀ X, F.functor.obj X ⟶ G.functor.obj X)
    (he : ∀ X Y (h : Y ⊗ X ⟶ 𝟙_ A.carrier), form F G t h = G.functor.obj Y ◁ e X ≫ value G h)
    (hm : μ (R F G) (canon X) (canon Y) ≫ t (canon X ⊗ canon Y) =
      (t (canon X) ⊗ₘ t (canon Y)) ≫ (λ_ _).hom) :
    μ F.functor X Y ≫ e (X ⊗ Y) = (e X ⊗ₘ e Y) ≫ μ G.functor X Y := by
  have h := form_times F G t (ε_ X (Xᘁ)) (ε_ Y (Yᘁ)) hm
  rw [he,he,he] at h
  exact test_equal G _ (join_cover X Y) (detect_product F G _ _ _ _ _ h)

end
end OMA.S_arxiv_2306_09745.MatrixTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.MatrixTests
universe u

noncomputable section

open ConeTests
variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D) {X Y Z : A.carrier}

theorem finite_transformation [IsAlgClosed k] (hn : Nilpotence.MN D)
    (S : Set A.carrier) (hs : S.Finite) :
    ∃ e : ∀ X, F.functor.obj X ⟶ G.functor.obj X,
      ε F.functor ≫ e (𝟙_ A.carrier) = ε G.functor ∧
      (∀ X Y (f : X ⟶ Y), F.functor.map f ≫ e Y = e X ≫ G.functor.map f) ∧
      ∀ X ∈ S, ∀ Y ∈ S, μ F.functor X Y ≫ e (X ⊗ Y) = (e X ⊗ₘ e Y) ≫ μ G.functor X Y := by
  obtain ⟨t,ht,h1,hm⟩ := finite_monoidal hn (finite_point F G) _ (hs.image canon)
  obtain ⟨e,he,hf⟩ := decode F G t ht
  have hu := form_unit F G t h1
  rw [he] at hu
  exact ⟨e,decode_unit F G _ hu,hf,fun X hx Y hy =>
    decode_times F G t e he (hm _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩)⟩

open Coefficients

theorem one_operation [IsAlgClosed k] (hn : Nilpotence.MN D) : Binary.OneOperation F G := by
  intro M p
  obtain ⟨e,he,hf,hm⟩ := finite_transformation F G hn _
    ((Set.finite_singleton M).insert (Mᘁ : A.carrier))
  have h : M ∈ ({(Mᘁ : A.carrier),M} : Set A.carrier) := by simp
  have hd : (Mᘁ : A.carrier) ∈ ({(Mᘁ : A.carrier),M} : Set A.carrier) := by simp
  have hc : cup F M ≫ (e M ⊗ₘ e (Mᘁ)) = cup G M := by
    apply (cancel_mono (μ G.functor M (Mᘁ))).mp
    unfold cup
    simp only [Category.assoc,← hm M h _ hd,Functor.Monoidal.δ_μ,
      Functor.Monoidal.δ_μ_assoc,Category.comp_id,hf]
    rw [← Category.assoc,he]
  have ha : (e (Mᘁ) ⊗ₘ e M) ≫ cap G M = cap F M := by
    apply (cancel_mono (ε G.functor)).mp
    unfold cap
    simp only [Category.assoc,Functor.Monoidal.η_ε,Category.comp_id]
    rw [← Category.assoc,← hm _ hd M h,Category.assoc,← hf,← he,Functor.Monoidal.η_ε_assoc]
  have hi := paired_iso F G (e M) (e (Mᘁ)) hc ha
  refine ⟨asIso (e M),?_⟩
  change (μ F.functor M M ≫ F.functor.map p) ≫ e M =
      (e M ⊗ₘ e M) ≫ μ G.functor M M ≫ G.functor.map p
  rw [Category.assoc,hf,← Category.assoc,hm M h M h,Category.assoc]

theorem subterminal [IsAlgClosed k] (hn : Nilpotence.MN D) : Subterminal D := by
  intro A F G
  exact (Binary.iso_iff_one_operation F G).mpr (one_operation F G hn)

end
end OMA.S_arxiv_2306_09745.MatrixTests

#print axioms OMA.S_arxiv_2306_09745.MatrixTests.subterminal
