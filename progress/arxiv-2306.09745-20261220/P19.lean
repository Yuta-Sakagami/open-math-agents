import P18

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur Coefficients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

structure Matching (P : TensorFunctor A B) (G : TensorFunctor A D) where
  e : ∀ X, Link P G X
  he : Coherent P G Set.univ e

variable (M : Matching P G)

def Matching.symm : Matching G P := ⟨fun X => (M.e X).symm,M.he.inverse⟩

lemma Matching.natural (f : X ⟶ Y) (a : Form P Y) :
    M.e _ (P.functor.map f ≫ a) = G.functor.map f ≫ M.e _ a :=
  M.he.1 X trivial Y trivial f a

lemma Matching.unit : M.e _ (η P.functor) = η G.functor := M.he.2.1 trivial

lemma Matching.mul (a : Form P X) (b : Form P Y) :
    M.e _ (mix P a b) = mix G (M.e _ a) (M.e _ b) :=
  M.he.2.2 X trivial Y trivial trivial a b

abbrev left (P : TensorFunctor A B) (T : A.carrier) (f : P.functor.obj X ⟶ P.functor.obj Y) :
    P.functor.obj (T ⊗ X) ⟶ P.functor.obj (T ⊗ Y) :=
  δ P.functor T X ≫ P.functor.obj T ◁ f ≫ μ P.functor T Y

def Good (f : P.functor.obj X ⟶ P.functor.obj Y) (g : G.functor.obj X ⟶ G.functor.obj Y) :
    Prop := ∀ (T : A.carrier) (a : Form P (T ⊗ Y)),
  M.e _ (left P T f ≫ a) = left G T g ≫ M.e _ a

lemma good_map (f : X ⟶ Y) : Good M (P.functor.map f) (G.functor.map f) := by
  intro T a
  have h := M.natural (T ◁ f) a
  simp only [Functor.Monoidal.map_whiskerLeft] at h
  exact h

lemma left_comp (T : A.carrier) (f : P.functor.obj X ⟶ P.functor.obj Y)
    (g : P.functor.obj Y ⟶ P.functor.obj Z) :
    left P T (f ≫ g) = left P T f ≫ left P T g := by
  simp [left]

variable {M} {f : P.functor.obj X ⟶ P.functor.obj Y} {g : G.functor.obj X ⟶ G.functor.obj Y}

lemma Good.inverse (h : Good M f g) : Good M.symm g f := by
  intro T a
  apply (M.e _).injective
  change M.e _ ((M.e _).symm _) = M.e _ (left P T f ≫ (M.e _).symm a)
  rw [LinearEquiv.apply_symm_apply,h,LinearEquiv.apply_symm_apply]

lemma Good.comp {f' : P.functor.obj Y ⟶ P.functor.obj Z}
    {g' : G.functor.obj Y ⟶ G.functor.obj Z} (h : Good M f g) (h' : Good M f' g') :
    Good M (f ≫ f') (g ≫ g') := by
  intro T a
  rw [left_comp,left_comp,Category.assoc,h,h']
  simp only [Category.assoc]

lemma Good.add {f' : P.functor.obj X ⟶ P.functor.obj Y}
    {g' : G.functor.obj X ⟶ G.functor.obj Y} (h : Good M f g) (h' : Good M f' g') :
    Good M (f + f') (g + g') := by
  intro T a
  have hh := h T a
  have h' := h' T a
  simp only [left,MonoidalPreadditive.whiskerLeft_add,Preadditive.add_comp,
    Preadditive.comp_add,map_add] at *
  rw [hh,h']

lemma Good.smul (h : Good M f g) (c : k) : Good M (c • f) (c • g) := by
  intro T a
  have hh := h T a
  simp only [left,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,
    Linear.comp_smul,map_smul] at *
  rw [hh]

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur Coefficients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

lemma left_twice (T U : A.carrier) (f : P.functor.obj X ⟶ P.functor.obj Y) :
    left P T (left P U f) =
      P.functor.map (α_ T U X).inv ≫ left P (T ⊗ U) f ≫ P.functor.map (α_ T U Y).hom := by
  unfold left
  simp only [MonoidalCategory.whiskerLeft_comp,Category.assoc]
  rw [Functor.Monoidal.map_associator]
  simp only [Functor.Monoidal.μ_δ_assoc]
  rw [whisker_exchange_assoc,← Functor.OplaxMonoidal.associativity_inv_assoc,
    associator_naturality_right_assoc,Iso.inv_hom_id_assoc]

lemma left_scalar (T : A.carrier) (a : Form P X) (b : Form P (T ⊗ 𝟙_ A.carrier)) :
    left P T (a ≫ ε P.functor) ≫ b = mix P (P.functor.map (ρ_ T).inv ≫ b) a := by
  unfold left mix
  rw [MonoidalCategory.whiskerLeft_comp,MonoidalCategory.tensorHom_def',
    Category.assoc,Category.assoc,Category.assoc]
  rw [Category.assoc,unitors_equal,rightUnitor_naturality,← Functor.LaxMonoidal.right_unitality_inv]
  simp

variable (M : Matching P G)

lemma good_scalar (a : Form P X) : Good M (a ≫ ε P.functor) (M.e X a ≫ ε G.functor) := by
  intro T b
  rw [left_scalar,left_scalar,M.mul,M.natural]

variable {M} {f : P.functor.obj X ⟶ P.functor.obj Y} {g : G.functor.obj X ⟶ G.functor.obj Y}

lemma Good.left (h : Good M f g) (U : A.carrier) :
    Good M (left P U f) (left G U g) := by
  intro T a
  rw [left_twice,left_twice,Category.assoc,Category.assoc,M.natural,h,M.natural]
  simp only [Category.assoc]

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur Coefficients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

def wrap (X Y : A.carrier) : X ⟶ Y ⊗ (Yᘁ ⊗ X) :=
  (λ_ X).inv ≫ (η_ Y (Yᘁ)) ▷ X ≫ (α_ Y (Yᘁ) X).hom

def assemble (P : TensorFunctor A B) (a : Form P (Yᘁ ⊗ X)) :
    P.functor.obj X ⟶ P.functor.obj Y :=
  P.functor.map (wrap X Y) ≫ left P Y (a ≫ ε P.functor) ≫ P.functor.map (ρ_ Y).hom

def encode (P : TensorFunctor A B) (f : P.functor.obj X ⟶ P.functor.obj Y) :
    Form P (Yᘁ ⊗ X) :=
  left P (Yᘁ) f ≫ P.functor.map (ε_ Y (Yᘁ)) ≫ η P.functor

lemma map_wrap (P : TensorFunctor A B) (X Y : A.carrier) :
    P.functor.map (wrap X Y) ≫ δ P.functor Y (Yᘁ ⊗ X) =
    (λ_ (P.functor.obj X)).inv ≫ cup P Y ▷ P.functor.obj X ≫ (α_ _ _ _).hom ≫
      P.functor.obj Y ◁ μ P.functor (Yᘁ) X := by
  simp only [wrap,cup,Functor.map_comp,← Functor.LaxMonoidal.left_unitality_inv,
    Functor.Monoidal.map_whiskerRight,Functor.Monoidal.map_associator,comp_whiskerRight,
    Category.assoc,Functor.Monoidal.μ_δ_assoc,Functor.Monoidal.μ_δ,Category.comp_id]

lemma assemble_encode (P : TensorFunctor A B) (f : P.functor.obj X ⟶ P.functor.obj Y) :
    assemble P (encode P f) = f := by
  have he : encode P f = δ P.functor (Yᘁ) X ≫ P.functor.obj (Yᘁ) ◁ f ≫ cap P Y := by
    simp only [encode,left,cap,Category.assoc]
  rw [assemble,he]
  unfold left
  simp only [Category.assoc,MonoidalCategory.whiskerLeft_comp]
  rw [← Category.assoc (P.functor.map (wrap X Y)),map_wrap]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,Functor.Monoidal.μ_δ,whiskerLeft_id,Category.id_comp,
    ← associator_naturality_right_assoc,← whisker_exchange_assoc,snake_assoc]
  simp

variable (M : Matching P G)

lemma Good.encode_eq {f : P.functor.obj X ⟶ P.functor.obj Y}
    {g : G.functor.obj X ⟶ G.functor.obj Y} (h : Good M f g) :
    M.e _ (encode P f) = encode G g := by
  rw [encode,encode,h,M.natural,M.unit]

def transport (f : P.functor.obj X ⟶ P.functor.obj Y) : G.functor.obj X ⟶ G.functor.obj Y :=
  assemble G (M.e _ (encode P f))

lemma transport_good (f : P.functor.obj X ⟶ P.functor.obj Y) : Good M f (transport M f) := by
  have h := (good_map M (wrap X Y)).comp
    (((good_scalar M (encode P f)).left Y).comp (good_map M (ρ_ Y).hom))
  change Good M (assemble P (encode P f)) (transport M f) at h
  rwa [assemble_encode] at h

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur Coefficients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

lemma Good.apply {M : Matching P G}
    {f : P.functor.obj X ⟶ P.functor.obj Y} {g : G.functor.obj X ⟶ G.functor.obj Y}
    (h : Good M f g) : transport M f = g := by
  rw [transport,h.encode_eq M,assemble_encode]

variable (M : Matching P G)

def Matching.phi (X Y : A.carrier) :
    (P.functor.obj X ⟶ P.functor.obj Y) ≃ₗ[k] (G.functor.obj X ⟶ G.functor.obj Y) where
  toFun := transport M
  invFun := transport M.symm
  left_inv f := (transport_good M f).inverse.apply
  right_inv g := (transport_good M.symm g).inverse.apply
  map_add' f g := ((transport_good M f).add (transport_good M g)).apply
  map_smul' c f := ((transport_good M f).smul c).apply

lemma Matching.map (f : X ⟶ Y) : M.phi _ _ (P.functor.map f) = G.functor.map f :=
  (good_map M f).apply

lemma Matching.id (X : A.carrier) : M.phi X X (𝟙 _) = 𝟙 _ := by
  simpa only [P.functor.map_id,G.functor.map_id] using M.map (𝟙 X)

lemma Matching.comp (f : P.functor.obj X ⟶ P.functor.obj Y)
    (g : P.functor.obj Y ⟶ P.functor.obj Z) :
    M.phi _ _ (f ≫ g) = M.phi _ _ f ≫ M.phi _ _ g :=
  ((transport_good M f).comp (transport_good M g)).apply

lemma Matching.left (T : A.carrier) (f : P.functor.obj X ⟶ P.functor.obj Y) :
    M.phi _ _ (left P T f) = left G T (M.phi _ _ f) :=
  ((transport_good M f).left T).apply

abbrev right (P : TensorFunctor A B) (f : P.functor.obj X ⟶ P.functor.obj Y) (T : A.carrier) :
    P.functor.obj (X ⊗ T) ⟶ P.functor.obj (Y ⊗ T) :=
  δ P.functor X T ≫ f ▷ P.functor.obj T ≫ μ P.functor Y T

lemma swap_right (f : P.functor.obj X ⟶ P.functor.obj Y) (T : A.carrier) :
    right P f T =
      P.functor.map (β_ X T).hom ≫ left P T f ≫ P.functor.map (β_ T Y).hom := by
  simp only [right,left,Functor.map_braiding,Category.assoc,Functor.Monoidal.μ_δ_assoc]
  rw [← BraidedCategory.braiding_naturality_left_assoc,SymmetricCategory.symmetry_assoc]

lemma Matching.right (f : P.functor.obj X ⟶ P.functor.obj Y) (T : A.carrier) :
    M.phi _ _ (right P f T) = right G (M.phi _ _ f) T := by
  rw [swap_right,swap_right,M.comp,M.comp,M.map,M.map,M.left]

abbrev box (P : TensorFunctor A B) {T : A.carrier} (f : P.functor.obj X ⟶ P.functor.obj Y)
    (g : P.functor.obj Z ⟶ P.functor.obj T) :
    P.functor.obj (X ⊗ Z) ⟶ P.functor.obj (Y ⊗ T) :=
  δ P.functor X Z ≫ (f ⊗ₘ g) ≫ μ P.functor Y T

lemma box_eq {T : A.carrier} (f : P.functor.obj X ⟶ P.functor.obj Y)
    (g : P.functor.obj Z ⟶ P.functor.obj T) :
    box P f g = right P f Z ≫ left P Y g := by
  simp [box,right,left,MonoidalCategory.tensorHom_def]

lemma Matching.box {T : A.carrier} (f : P.functor.obj X ⟶ P.functor.obj Y)
    (g : P.functor.obj Z ⟶ P.functor.obj T) :
    M.phi _ _ (box P f g) = box G (M.phi _ _ f) (M.phi _ _ g) := by
  rw [box_eq,box_eq,M.comp,M.left,M.right]

end
end OMA.S_arxiv_2306_09745.Correspondence

open OMA.S_arxiv_2306_09745
#print axioms Correspondence.Matching.phi
#print axioms Correspondence.Matching.box
