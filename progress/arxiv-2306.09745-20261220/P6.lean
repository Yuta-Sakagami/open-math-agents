import P5

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Coefficients
universe u

noncomputable section

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

/-- A formal coefficient. No choice of coordinates or exactness of Hom from
the unit is part of its definition. -/
structure Entry where
  X : A.carrier
  x : 𝟙_ D.carrier ⟶ F.functor.obj X
  y : G.functor.obj X ⟶ 𝟙_ D.carrier

variable {F G}
def Rel (a b : Entry F G) : Prop :=
  ∃ (Z : A.carrier) (z : 𝟙_ D.carrier ⟶ F.functor.obj Z)
    (p : Z ⟶ a.X) (q : Z ⟶ b.X),
    z ≫ F.functor.map p = a.x ∧ z ≫ F.functor.map q = b.x ∧
    G.functor.map p ≫ a.y = G.functor.map q ≫ b.y

lemma Rel.refl (a : Entry F G) : Rel a a :=
  ⟨_,a.x,𝟙 _,𝟙 _,by simp,by simp,rfl⟩

lemma Rel.symm {a b : Entry F G} : Rel a b → Rel b a := by
  rintro ⟨Z,z,p,q,hp,hq,h⟩
  exact ⟨Z,z,q,p,hq,hp,h.symm⟩

/-- Exactness of F allows two refinements to be pulled back. -/
lemma Rel.trans {a b c : Entry F G} (hab : Rel a b) (hbc : Rel b c) : Rel a c := by
  obtain ⟨U,u,p,q,hp,hq,h⟩ := hab
  obtain ⟨V,v,r,s,hr,hs,k'⟩ := hbc
  let t := (IsPullback.of_hasPullback q r).map F.functor
  have w := hq.trans hr.symm
  refine ⟨_,t.lift u v w,pullback.fst q r ≫ p,pullback.snd q r ≫ s,?_,?_,?_⟩
  · rw [Functor.map_comp, ← Category.assoc, t.lift_fst, hp]
  · rw [Functor.map_comp, ← Category.assoc, t.lift_snd, hs]
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      h, ← k', ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, pullback.condition]

variable (F G)
def common : Setoid (Entry F G) where
  r := Rel
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

def R := Quotient (common F G)

def coeff (X : A.carrier) (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (y : G.functor.obj X ⟶ 𝟙_ D.carrier) : R F G :=
  Quotient.mk (common F G) ⟨X,x,y⟩

lemma coeff_map {X Y : A.carrier} (f : X ⟶ Y) (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (y : G.functor.obj Y ⟶ 𝟙_ D.carrier) :
    coeff F G Y (x ≫ F.functor.map f) y = coeff F G X x (G.functor.map f ≫ y) := by
  apply Quotient.sound (s := common F G)
  exact ⟨X,x,f,𝟙 X,rfl,by simp,by simp⟩

variable {F G}
lemma repr (a : R F G) : ∃ X x y, a = coeff F G X x y := by
  induction a using Quotient.inductionOn
  exact ⟨_,_,_,rfl⟩

lemma respect {W : Sort*} (f : Entry F G → W)
    (h : ∀ {X Y : A.carrier} (p : X ⟶ Y) (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
      (y : G.functor.obj Y ⟶ 𝟙_ D.carrier),
      f ⟨Y,x ≫ F.functor.map p,y⟩ = f ⟨X,x,G.functor.map p ≫ y⟩)
    (a b : Entry F G) (hab : (common F G).r a b) : f a = f b := by
  obtain ⟨Z,z,p,q,hp,hq,hg⟩ := hab
  calc
    f a = f ⟨_,z,G.functor.map p ≫ a.y⟩ := by rw [← h,hp]
    _ = f ⟨_,z,G.functor.map q ≫ b.y⟩ := by rw [hg]
    _ = f b := by rw [← h,hq]

def induced (f : Entry F G → Entry F G → R F G)
    (h : ∀ {X Y U V : A.carrier} (p : X ⟶ Y) (q : U ⟶ V)
      (x : 𝟙_ D.carrier ⟶ F.functor.obj X) (u : 𝟙_ D.carrier ⟶ F.functor.obj U)
      (y : G.functor.obj Y ⟶ 𝟙_ D.carrier) (v : G.functor.obj V ⟶ 𝟙_ D.carrier),
      f ⟨Y,x ≫ F.functor.map p,y⟩ ⟨V,u ≫ F.functor.map q,v⟩ =
      f ⟨X,x,G.functor.map p ≫ y⟩ ⟨U,u,G.functor.map q ≫ v⟩) :
    R F G → R F G → R F G := by
  refine Quotient.lift₂ f ?_
  rintro a c b d ⟨Z,z,p,q,hp,hq,hg⟩ ⟨W,w,r,s,hr,hs,hh⟩
  have h₁ := h p r z w a.y c.y
  have h₂ := h q s z w b.y d.y
  rw [hp,hr,hg,hh] at h₁
  rw [hq,hs] at h₂
  exact h₁.trans h₂.symm

def plus (a b : Entry F G) : R F G :=
  coeff F G (a.X ⊞ b.X)
    (a.x ≫ F.functor.map biprod.inl + b.x ≫ F.functor.map biprod.inr)
    (G.functor.map biprod.fst ≫ a.y + G.functor.map biprod.snd ≫ b.y)

lemma plus_map {X Y U V : A.carrier} (p : X ⟶ Y) (q : U ⟶ V)
    (x : 𝟙_ D.carrier ⟶ F.functor.obj X) (u : 𝟙_ D.carrier ⟶ F.functor.obj U)
    (y : G.functor.obj Y ⟶ 𝟙_ D.carrier) (v : G.functor.obj V ⟶ 𝟙_ D.carrier) :
    plus (F := F) (G := G) ⟨Y,x ≫ F.functor.map p,y⟩ ⟨V,u ≫ F.functor.map q,v⟩ =
    plus ⟨X,x,G.functor.map p ≫ y⟩ ⟨U,u,G.functor.map q ≫ v⟩ := by
  have h := coeff_map F G (biprod.map p q)
    (x ≫ F.functor.map biprod.inl + u ≫ F.functor.map biprod.inr)
    (G.functor.map biprod.fst ≫ y + G.functor.map biprod.snd ≫ v)
  dsimp only [plus]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp_assoc, biprod.inl_map, biprod.inr_map,
    biprod.map_fst, biprod.map_snd] at h ⊢
  exact h

instance : Add (R F G) := ⟨induced plus plus_map⟩
instance : Zero (R F G) := ⟨coeff F G (𝟙_ A.carrier) 0 0⟩

variable (F G) (X : A.carrier) (x x' : 𝟙_ D.carrier ⟶ F.functor.obj X)
  (y y' : G.functor.obj X ⟶ 𝟙_ D.carrier)

lemma coeff_zero : coeff F G X x 0 = 0 := by
  have h := coeff_map F G (0 : X ⟶ 𝟙_ A.carrier) x 0
  change coeff F G X x 0 = coeff F G (𝟙_ A.carrier) 0 0
  simpa using h.symm

lemma zero_coeff : coeff F G X 0 y = 0 := by
  have h := coeff_map F G (0 : X ⟶ X) 0 y
  simpa [coeff_zero] using h

lemma coeff_add : coeff F G X x (y + y') = coeff F G X x y + coeff F G X x y' := by
  have h := coeff_map F G (biprod.lift (𝟙 X) (𝟙 X)) x
    (G.functor.map biprod.fst ≫ y + G.functor.map biprod.snd ≫ y')
  rw [Preadditive.comp_add, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    biprod.lift_fst, biprod.lift_snd, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h
  rw [← h, biprod.lift_eq, Category.id_comp, Category.id_comp, Functor.map_add,
    Preadditive.comp_add]
  rfl

lemma add_coeff : coeff F G X (x + x') y = coeff F G X x y + coeff F G X x' y := by
  have h := coeff_map F G (biprod.desc (𝟙 X) (𝟙 X))
    (x ≫ F.functor.map biprod.inl + x' ≫ F.functor.map biprod.inr) y
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, biprod.inl_desc, biprod.inr_desc, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.comp_id] at h
  rw [h, biprod.desc_eq, Category.comp_id, Category.comp_id, Functor.map_add,
    Preadditive.add_comp]
  rfl

variable {F G}

lemma cover (s : Finset (R F G)) :
    ∃ (X : A.carrier) (x : 𝟙_ D.carrier ⟶ F.functor.obj X),
      ∀ a ∈ s, ∃ y, a = coeff F G X x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨𝟙_ A.carrier, 0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨X,x,h⟩ := ih
    obtain ⟨Y,u,v,rfl⟩ := repr a
    let z : 𝟙_ D.carrier ⟶ F.functor.obj (X ⊞ Y) :=
      x ≫ F.functor.map biprod.inl + u ≫ F.functor.map biprod.inr
    refine ⟨_,z,fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl|hb
    · refine ⟨G.functor.map biprod.snd ≫ v,?_⟩
      rw [← coeff_map]
      simp [z,Preadditive.add_comp, ← Functor.map_comp]
    · obtain ⟨y,rfl⟩ := h b hb
      refine ⟨G.functor.map biprod.fst ≫ y,?_⟩
      rw [← coeff_map]
      simp [z,Preadditive.add_comp, ← Functor.map_comp]

end
end OMA.S_arxiv_2306_09745.Coefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Coefficients
universe u

noncomputable section

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

variable {F G}

instance : SMul k (R F G) where
  smul c := Quotient.lift (fun a : Entry F G => coeff F G a.X a.x (c • a.y)) <|
    respect _ fun p x y => by
      dsimp
      rw [coeff_map, Linear.comp_smul]

lemma coeff_smul (X : A.carrier) (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (y : G.functor.obj X ⟶ 𝟙_ D.carrier) (c : k) :
    coeff F G X x (c • y) = c • coeff F G X x y := rfl

lemma smul_coeff (X : A.carrier) (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (y : G.functor.obj X ⟶ 𝟙_ D.carrier) (c : k) :
    coeff F G X (c • x) y = c • coeff F G X x y := by
  have h := coeff_map F G (c • 𝟙 X) x y
  simpa [Linear.smul_comp, Linear.comp_smul, coeff_smul] using h

instance : Neg (R F G) := ⟨fun a => (-1 : k) • a⟩

instance : AddCommGroup (R F G) where
  add_assoc a b c := by
    classical
    obtain ⟨X,x,h⟩ := cover ({a,b,c} : Finset (R F G))
    obtain ⟨y,rfl⟩ := h a (by simp)
    obtain ⟨z,rfl⟩ := h b (by simp)
    obtain ⟨t,rfl⟩ := h c (by simp)
    simp only [← coeff_add, add_assoc]
  add_comm a b := by
    classical
    obtain ⟨X,x,h⟩ := cover ({a,b} : Finset (R F G))
    obtain ⟨y,rfl⟩ := h a (by simp)
    obtain ⟨z,rfl⟩ := h b (by simp)
    rw [← coeff_add, ← coeff_add, add_comm y z]
  add_zero a := by
    obtain ⟨X,x,y,rfl⟩ := repr a
    rw [← coeff_zero F G X x, ← coeff_add, add_zero]
  zero_add a := by
    obtain ⟨X,x,y,rfl⟩ := repr a
    rw [← coeff_zero F G X x, ← coeff_add, zero_add]
  neg_add_cancel a := by
    obtain ⟨X,x,y,rfl⟩ := repr a
    change (-1 : k) • coeff F G X x y + _ = 0
    rw [← coeff_smul, ← coeff_add, neg_one_smul, neg_add_cancel, coeff_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module k (R F G) where
  smul_add c a b := by
    classical
    obtain ⟨X,x,h⟩ := cover ({a,b} : Finset (R F G))
    obtain ⟨y,rfl⟩ := h a (by simp)
    obtain ⟨z,rfl⟩ := h b (by simp)
    rw [← coeff_add, ← coeff_smul, smul_add, coeff_add, coeff_smul, coeff_smul]
  smul_zero c := by
    rw [← coeff_zero F G (𝟙_ A.carrier) 0, ← coeff_smul, smul_zero]
  one_smul a := by
    obtain ⟨X,x,y,rfl⟩ := repr a
    rw [← coeff_smul, one_smul]
  mul_smul c d a := by
    obtain ⟨X,x,y,rfl⟩ := repr a
    rw [← coeff_smul, ← coeff_smul, ← coeff_smul, mul_smul]
  add_smul c d a := by
    obtain ⟨X,x,y,rfl⟩ := repr a
    rw [← coeff_smul, add_smul, coeff_add, coeff_smul, coeff_smul]
  zero_smul a := by
    obtain ⟨X,x,y,rfl⟩ := repr a
    rw [← coeff_smul, zero_smul, coeff_zero]

end
end OMA.S_arxiv_2306_09745.Coefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Coefficients
universe u

noncomputable section

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

def vx {X Y : A.carrier} (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (u : 𝟙_ D.carrier ⟶ F.functor.obj Y) : 𝟙_ D.carrier ⟶ F.functor.obj (X ⊗ Y) :=
  (λ_ (𝟙_ D.carrier)).inv ≫ (x ⊗ₘ u) ≫ μ F.functor X Y

def vy {X Y : A.carrier} (y : G.functor.obj X ⟶ 𝟙_ D.carrier)
    (v : G.functor.obj Y ⟶ 𝟙_ D.carrier) : G.functor.obj (X ⊗ Y) ⟶ 𝟙_ D.carrier :=
  δ G.functor X Y ≫ (y ⊗ₘ v) ≫ (λ_ (𝟙_ D.carrier)).hom

variable {F G}

def prod (a b : Entry F G) : R F G :=
  coeff F G (a.X ⊗ b.X) (vx F a.x b.x) (vy G a.y b.y)

lemma prod_map {X Y U V : A.carrier} (p : X ⟶ Y) (q : U ⟶ V)
    (x : 𝟙_ D.carrier ⟶ F.functor.obj X) (u : 𝟙_ D.carrier ⟶ F.functor.obj U)
    (y : G.functor.obj Y ⟶ 𝟙_ D.carrier) (v : G.functor.obj V ⟶ 𝟙_ D.carrier) :
    prod (F := F) (G := G) ⟨Y,x ≫ F.functor.map p,y⟩ ⟨V,u ≫ F.functor.map q,v⟩ =
    prod ⟨X,x,G.functor.map p ≫ y⟩ ⟨U,u,G.functor.map q ≫ v⟩ := by
  have h := coeff_map F G (p ⊗ₘ q) (vx F x u) (vy G y v)
  dsimp only [prod]
  simpa only [vx,vy,Category.assoc, ← μ_natural, ← δ_natural_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc] using h

instance : Mul (R F G) := ⟨induced prod prod_map⟩
instance : One (R F G) := ⟨coeff F G (𝟙_ A.carrier) (ε F.functor) (η G.functor)⟩

lemma coeff_mul {X Y : A.carrier} (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (u : 𝟙_ D.carrier ⟶ F.functor.obj Y) (y : G.functor.obj X ⟶ 𝟙_ D.carrier)
    (v : G.functor.obj Y ⟶ 𝟙_ D.carrier) :
    coeff F G X x y * coeff F G Y u v = coeff F G (X ⊗ Y) (vx F x u) (vy G y v) := rfl

/-- Equality of one with zero would force a map sent to zero by G
to carry a nonzero element to the free unit under F. -/
instance nontrivial : Nontrivial (R F G) := by
  refine ⟨1,0,fun h => ?_⟩
  have h' : Rel (F := F) (G := G) ⟨_,ε F.functor,η G.functor⟩
      ⟨𝟙_ A.carrier,0,0⟩ := Quotient.exact (s := common F G) h
  obtain ⟨Z,z,p,q,hp,_,hg⟩ := h'
  dsimp at hp hg
  have := tensor_faithful G
  have hp0 : p = 0 := by
    apply G.functor.map_injective
    apply (cancel_mono (η G.functor)).mp
    simpa using hg
  rw [hp0,Functor.map_zero,comp_zero] at hp
  exact nonzero_unit D (IsZero.of_mono_eq_zero (ε F.functor) hp.symm)

variable (F G) {X Y Z : A.carrier}

lemma vx_unit (x : 𝟙_ D.carrier ⟶ F.functor.obj X) :
    vx F (ε F.functor) x ≫ F.functor.map (λ_ X).hom = x := by
  rw [vx,Category.assoc,Category.assoc,MonoidalCategory.tensorHom_def',
    Category.assoc,← Functor.LaxMonoidal.left_unitality,leftUnitor_naturality,
    Iso.inv_hom_id_assoc]

lemma vy_unit (y : G.functor.obj X ⟶ 𝟙_ D.carrier) :
    G.functor.map (λ_ X).inv ≫ vy G (η G.functor) y = y := by
  rw [vy,MonoidalCategory.tensorHom_def,Category.assoc,
    ← Functor.OplaxMonoidal.left_unitality_assoc,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]

lemma coef_one_mul (a : R F G) : 1 * a = a := by
  obtain ⟨X,x,y,rfl⟩ := repr a
  change coeff F G (𝟙_ A.carrier) (ε F.functor) (η G.functor) * _ = _
  rw [coeff_mul]
  have h := coeff_map F G (λ_ X).inv x (vy G (η G.functor) y)
  have h' : x ≫ F.functor.map (λ_ X).inv = vx F (ε F.functor) x := by
    rw [← vx_unit F x, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id, vx_unit]
  rw [h', vy_unit] at h
  exact h

lemma vx_swap (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (u : 𝟙_ D.carrier ⟶ F.functor.obj Y) :
    vx F x u ≫ F.functor.map (β_ X Y).hom = vx F u x := by
  simp only [vx, Functor.map_braiding, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    BraidedCategory.braiding_naturality_assoc,
    braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id_assoc]

lemma vy_swap (y : G.functor.obj X ⟶ 𝟙_ D.carrier)
    (v : G.functor.obj Y ⟶ 𝟙_ D.carrier) :
    G.functor.map (β_ X Y).hom ≫ vy G v y = vy G y v := by
  simp only [vy, Functor.map_braiding, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    ← BraidedCategory.braiding_naturality_assoc,
    braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id_assoc]

lemma coef_mul_comm (a b : R F G) : a * b = b * a := by
  obtain ⟨X,x,y,rfl⟩ := repr a
  obtain ⟨Y,u,v,rfl⟩ := repr b
  have h := coeff_map F G (β_ X Y).hom (vx F x u) (vy G v y)
  rw [vx_swap,vy_swap] at h
  exact h.symm

end
end OMA.S_arxiv_2306_09745.Coefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Coefficients
universe u

noncomputable section

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

variable {X Y Z : A.carrier}

lemma vx_assoc (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (u : 𝟙_ D.carrier ⟶ F.functor.obj Y) (t : 𝟙_ D.carrier ⟶ F.functor.obj Z) :
    vx F (vx F x u) t ≫ F.functor.map (α_ X Y Z).hom = vx F x (vx F u t) := by
  have l : (λ_ (𝟙_ D.carrier)).inv = (ρ_ (𝟙_ D.carrier)).inv :=
    congrArg Iso.inv (Iso.ext unitors_equal)
  unfold vx
  rw [← whiskerRight_comp_tensorHom, ← tensorHom_comp_whiskerRight,
    ← whiskerLeft_comp_tensorHom, ← tensorHom_comp_whiskerLeft]
  simp only [Category.assoc,Functor.LaxMonoidal.associativity,
    associator_naturality_assoc]
  rw [l, triangle_assoc_comp_right_inv_assoc, ← l]

lemma vy_assoc (y : G.functor.obj X ⟶ 𝟙_ D.carrier)
    (v : G.functor.obj Y ⟶ 𝟙_ D.carrier) (w : G.functor.obj Z ⟶ 𝟙_ D.carrier) :
    G.functor.map (α_ X Y Z).hom ≫ vy G y (vy G v w) = vy G (vy G y v) w := by
  unfold vy
  rw [← whiskerLeft_comp_tensorHom, ← tensorHom_comp_whiskerLeft,
    ← whiskerRight_comp_tensorHom, ← tensorHom_comp_whiskerRight]
  simp only [Category.assoc,← Functor.OplaxMonoidal.associativity_assoc,
    ← associator_naturality_assoc]
  rw [triangle_assoc, unitors_equal]

lemma coef_mul_assoc (a b c : R F G) : (a * b) * c = a * (b * c) := by
  obtain ⟨X,x,y,rfl⟩ := repr a
  obtain ⟨Y,u,v,rfl⟩ := repr b
  obtain ⟨Z,t,w,rfl⟩ := repr c
  have h := coeff_map F G (α_ X Y Z).hom (vx F (vx F x u) t) (vy G y (vy G v w))
  rw [vx_assoc,vy_assoc] at h
  exact h.symm

lemma coef_mul_add (d a b : R F G) : d * (a+b) = d * a + d * b := by
  classical
  obtain ⟨U,u,v,rfl⟩ := repr d
  obtain ⟨X,x,h⟩ := cover ({a,b} : Finset (R F G))
  obtain ⟨y,rfl⟩ := h a (by simp)
  obtain ⟨z,rfl⟩ := h b (by simp)
  rw [← coeff_add, coeff_mul, coeff_mul, coeff_mul, ← coeff_add]
  simp only [vy, MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add]

lemma coef_mul_zero (a : R F G) : a * 0 = 0 := by
  obtain ⟨X,x,y,rfl⟩ := repr a
  rw [← coeff_zero F G X x, coeff_mul]
  simp only [vy, MonoidalPreadditive.tensor_zero, zero_comp, comp_zero, coeff_zero]

variable {F G}

instance commRing : CommRing (R F G) where
  mul_assoc := coef_mul_assoc F G
  mul_comm := coef_mul_comm F G
  one_mul := coef_one_mul F G
  mul_one a := by rw [coef_mul_comm, coef_one_mul]
  left_distrib := coef_mul_add F G
  right_distrib a b c := by
    rw [coef_mul_comm, coef_mul_add, coef_mul_comm F G c a, coef_mul_comm F G c b]
  mul_zero := coef_mul_zero F G
  zero_mul a := by rw [coef_mul_comm, coef_mul_zero]
  __ := (inferInstance : AddCommGroup (R F G))

lemma scale_product (c : k) (a b : R F G) : a * (c • b) = c • (a * b) := by
  obtain ⟨X,x,y,rfl⟩ := repr a
  obtain ⟨Y,u,v,rfl⟩ := repr b
  rw [← coeff_smul, coeff_mul, coeff_mul, ← coeff_smul]
  simp only [vy, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp]

instance algebra : Algebra k (R F G) :=
  Algebra.ofModule (fun c a b => by rw [mul_comm, scale_product, mul_comm]) scale_product

end
end OMA.S_arxiv_2306_09745.Coefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Coefficients
universe u

noncomputable section

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

/-- Extend a functional across an arbitrary linear map, provided it kills
the kernel. No dimension bound on either space is used. -/
lemma extend_linear {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (f : V →ₗ[k] W) (g : V →ₗ[k] k) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ l : W →ₗ[k] k, ∀ x, l (f x) = g x := by
  have hg : LinearMap.ker f ≤ LinearMap.ker g := fun x hx => h x hx
  let m := ((LinearMap.ker f).liftQ g hg).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨l,hl⟩ := LinearMap.exists_extend m
  refine ⟨l,fun x => ?_⟩
  have ht := LinearMap.congr_fun hl (f.rangeRestrict x)
  change l (f x) = m ⟨f x, _⟩ at ht
  rw [ht]
  simp only [m,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- Specialize any finite part of a nonzero commutative algebra. The
functional is defined everywhere, but multiplication is only asserted
on the specified set. This distinction is useful over countable fields. -/
theorem finite_character (k : Type u) [Field k] [IsAlgClosed k]
    {T : Type*} [CommRing T] [Algebra k T] [Nontrivial T] (s : Finset T) :
    ∃ l : T →ₗ[k] k, l 1 = 1 ∧ ∀ a ∈ s, ∀ b ∈ s, l (a*b) = l a * l b := by
  classical
  let f : MvPolynomial s k →ₐ[k] T := MvPolynomial.aeval (fun x : s => x.val)
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨x,rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hI
  let g : MvPolynomial s k →ₐ[k] k := MvPolynomial.aeval x
  obtain ⟨l,hl⟩ := extend_linear f.toLinearMap g.toLinearMap
    (fun p h => (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mp (hle h))
  simp only [AlgHom.toLinearMap_apply] at hl
  refine ⟨l,by simpa using hl 1,?_⟩
  intro a ha b hb
  have hx (i : s) : f (MvPolynomial.X i) = i.val := MvPolynomial.aeval_X _ _
  have h := hl (MvPolynomial.X ⟨a,ha⟩ * MvPolynomial.X ⟨b,hb⟩)
  rw [map_mul f, map_mul g, ← hl, ← hl (MvPolynomial.X ⟨b,hb⟩), hx, hx] at h
  exact h

end
end OMA.S_arxiv_2306_09745.Coefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Coefficients
universe u

noncomputable section

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

/-- A finite resolution of the identity by morphisms through the unit.
No orthogonality or minimality is required. -/
structure Frame (D : PretannakianCat k) (X : D.carrier) where
  n : ℕ
  i : Fin n → (𝟙_ D.carrier ⟶ X)
  p : Fin n → (X ⟶ 𝟙_ D.carrier)
  total : ∑ a, p a ≫ i a = 𝟙 X

def SplitImage (F : TensorFunctor A D) : Prop :=
  ∀ X, Nonempty (Frame D (F.functor.obj X))

def SplitUnits (D : PretannakianCat k) : Prop :=
  ∀ X, Nonempty (Frame D X)

variable {S T : D.carrier}

lemma resolution (r : Frame D S) (s : Frame D T) (f : S ⟶ T) :
    ∑ i, ∑ j, (r.p i ≫ (r.i i ≫ f ≫ s.p j) ≫ s.i j) = f := by
  simp only [Category.assoc, ← Preadditive.comp_sum, s.total, Category.comp_id]
  simp only [← Category.assoc, ← Preadditive.sum_comp, r.total, Category.id_comp]

lemma frame_ext (r : Frame D S) (s : Frame D T) {f g : S ⟶ T}
    (h : ∀ i j, r.i i ≫ f ≫ s.p j = r.i i ≫ g ≫ s.p j) : f = g := by
  have a := resolution r s f
  simp_rw [h] at a
  exact a.symm.trans (resolution r s g)

variable {F G} {X : A.carrier}
    (l : R F G →ₗ[k] k)

def form (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (y : G.functor.obj X ⟶ 𝟙_ D.carrier) : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier :=
  l (coeff F G X x y) • 𝟙 _

lemma form_left (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (y : G.functor.obj X ⟶ 𝟙_ D.carrier) (a : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier) :
    a ≫ form l x y = form l (a ≫ x) y := by
  obtain ⟨c,rfl⟩ := D.isPretannakian.endUnit_bijective.2 a
  simp [form,Linear.smul_comp, smul_coeff, smul_smul, mul_comm]

lemma form_right (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (y : G.functor.obj X ⟶ 𝟙_ D.carrier) (a : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier) :
    form l x y ≫ a = form l x (y ≫ a) := by
  obtain ⟨c,rfl⟩ := D.isPretannakian.endUnit_bijective.2 a
  simp [form, Linear.comp_smul, coeff_smul, smul_smul]

lemma form_sum_left {n : ℕ} (x : Fin n → (𝟙_ D.carrier ⟶ F.functor.obj X))
    (y : G.functor.obj X ⟶ 𝟙_ D.carrier) :
    ∑ i, form l (x i) y = form l (∑ i, x i) y := by
  let m : (𝟙_ D.carrier ⟶ F.functor.obj X) →+ (𝟙_ D.carrier ⟶ 𝟙_ D.carrier) :=
    { toFun := fun t => form l t y
      map_add' := by intros; simp [form, add_coeff, add_smul]
      map_zero' := by simp [form, zero_coeff] }
  exact (map_sum m x _).symm

lemma form_sum_right {n : ℕ} (x : 𝟙_ D.carrier ⟶ F.functor.obj X)
    (y : Fin n → (G.functor.obj X ⟶ 𝟙_ D.carrier)) :
    ∑ j, form l x (y j) = form l x (∑ j, y j) := by
  let m : (G.functor.obj X ⟶ 𝟙_ D.carrier) →+ (𝟙_ D.carrier ⟶ 𝟙_ D.carrier) :=
    { toFun := fun t => form l x t
      map_add' := by intros; simp [form, coeff_add, add_smul]
      map_zero' := by simp [form, coeff_zero] }
  exact (map_sum m y _).symm

def app (r : Frame D (F.functor.obj X)) (s : Frame D (G.functor.obj X)) :
    F.functor.obj X ⟶ G.functor.obj X :=
  ∑ i, ∑ j, r.p i ≫ form l (r.i i) (s.p j) ≫ s.i j

lemma app_eval (r : Frame D (F.functor.obj X)) (s : Frame D (G.functor.obj X))
    (x : 𝟙_ D.carrier ⟶ F.functor.obj X) (y : G.functor.obj X ⟶ 𝟙_ D.carrier) :
    x ≫ app l r s ≫ y = form l x y := by
  have h₁ : ∑ i, ((x ≫ r.p i) ≫ r.i i) = x := by
    simp only [Category.assoc, ← Preadditive.comp_sum, r.total, Category.comp_id]
  have h₂ : ∑ j, (s.p j ≫ s.i j ≫ y) = y := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, s.total, Category.id_comp]
  calc
    _ = ∑ i, ∑ j, form l ((x ≫ r.p i) ≫ r.i i) (s.p j ≫ s.i j ≫ y) := by
      simp only [← form_left, ← form_right]
      simp only [app,Preadditive.comp_sum,Preadditive.sum_comp,
        Category.assoc]
    _ = _ := by simp only [form_sum_right, h₂, form_sum_left, h₁]

lemma app_natural {Y : A.carrier}
    (r : Frame D (F.functor.obj X)) (s : Frame D (G.functor.obj X))
    (t : Frame D (F.functor.obj Y)) (u : Frame D (G.functor.obj Y))
    (f : X ⟶ Y) :
    F.functor.map f ≫ app l t u = app l r s ≫ G.functor.map f := by
  apply frame_ext r u
  intro i j
  rw [Category.assoc, ← Category.assoc (r.i i), Category.assoc (app l r s),
    app_eval, app_eval]
  simp only [form,coeff_map]

lemma app_unit (r : Frame D (F.functor.obj (𝟙_ A.carrier)))
    (s : Frame D (G.functor.obj (𝟙_ A.carrier))) (h : l 1 = 1) :
    ε F.functor ≫ app l r s = ε G.functor := by
  apply (cancel_mono (η G.functor)).mp
  rw [Category.assoc, app_eval, Functor.Monoidal.ε_η]
  change l 1 • 𝟙 _ = _
  rw [h,one_smul]

lemma tensor_total (r : Frame D S) (t : Frame D T) :
    ∑ i, ∑ j, (r.p i ⊗ₘ t.p j) ≫ (r.i i ⊗ₘ t.i j) = 𝟙 (S ⊗ T) := by
  simp only [tensorHom_comp_tensorHom, ← tensor_sum,
    ← sum_tensor, t.total, r.total, id_tensorHom_id]

lemma tensor_ext {U V : D.carrier} (r : Frame D S) (t : Frame D T)
    (s : Frame D U) (u : Frame D V) {f g : S ⊗ T ⟶ U ⊗ V}
    (h : ∀ a b c d, (r.i a ⊗ₘ t.i b) ≫ f ≫ (s.p c ⊗ₘ u.p d) =
      (r.i a ⊗ₘ t.i b) ≫ g ≫ (s.p c ⊗ₘ u.p d)) : f = g := by
  have hn : 𝟙 _ ≫ f ≫ 𝟙 _ = 𝟙 _ ≫ g ≫ 𝟙 _ := by
    rw [← tensor_total r t, ← tensor_total s u]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simpa only [Category.assoc] using congrArg
      (fun z => (r.p a ⊗ₘ t.p b) ≫ z ≫ (s.i c ⊗ₘ u.i d)) (h a b c d)
  simpa using hn

end
end OMA.S_arxiv_2306_09745.Coefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Coefficients
universe u

noncomputable section

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

variable {F G} {X Y : A.carrier} (l : R F G →ₗ[k] k)

lemma tensor_scalar (D : PretannakianCat k) (a b : k) :
    (λ_ (𝟙_ D.carrier)).inv ≫
      ((a • 𝟙 (𝟙_ D.carrier)) ⊗ₘ (b • 𝟙 (𝟙_ D.carrier))) ≫ (λ_ _).hom =
      (a*b) • 𝟙 (𝟙_ D.carrier) := by
  simp [MonoidalCategory.tensorHom_def,Linear.smul_comp,Linear.comp_smul,smul_smul,mul_comm]

lemma app_tensor
    (r : Frame D (F.functor.obj X)) (s : Frame D (G.functor.obj X))
    (t : Frame D (F.functor.obj Y)) (u : Frame D (G.functor.obj Y))
    (v : Frame D (F.functor.obj (X ⊗ Y))) (w : Frame D (G.functor.obj (X ⊗ Y)))
    (h : ∀ a b c d,
      l (coeff F G X (r.i a) (s.p c) * coeff F G Y (t.i b) (u.p d)) =
      l (coeff F G X (r.i a) (s.p c)) * l (coeff F G Y (t.i b) (u.p d))) :
    μ F.functor X Y ≫ app l v w = (app l r s ⊗ₘ app l t u) ≫ μ G.functor X Y := by
  apply (cancel_mono (δ G.functor X Y)).mp
  rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,Category.comp_id]
  apply tensor_ext r t s u
  intro a b c d

  apply (cancel_epi (λ_ (𝟙_ D.carrier)).inv).mp
  apply (cancel_mono (λ_ (𝟙_ D.carrier)).hom).mp
  have he := app_eval l v w (vx F (r.i a) (t.i b)) (vy G (s.p c) (u.p d))
  rw [form, ← coeff_mul, h] at he
  simpa only [vx,vy,Category.assoc,tensorHom_comp_tensorHom_assoc,app_eval,
    form,tensor_scalar] using he

def entries (r : Frame D (F.functor.obj X)) (s : Frame D (G.functor.obj X)) :
    Finset (R F G) := by
  classical
  exact Finset.univ.image (fun ab : Fin r.n × Fin s.n => coeff F G X (r.i ab.1) (s.p ab.2))

lemma mem_entries (r : Frame D (F.functor.obj X)) (s : Frame D (G.functor.obj X))
    (a : Fin r.n) (c : Fin s.n) :
    coeff F G X (r.i a) (s.p c) ∈ entries r s := by
  classical
  exact Finset.mem_image.mpr ⟨(a,c),Finset.mem_univ _, rfl⟩

end
end OMA.S_arxiv_2306_09745.Coefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Coefficients
universe u

noncomputable section

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

def cup (X : A.carrier) :
    𝟙_ D.carrier ⟶ F.functor.obj X ⊗ F.functor.obj (Xᘁ) :=
  ε F.functor ≫ F.functor.map (η_ X (Xᘁ)) ≫ δ F.functor _ _

def cap (X : A.carrier) :
    F.functor.obj (Xᘁ) ⊗ F.functor.obj X ⟶ 𝟙_ D.carrier :=
  μ F.functor _ _ ≫ F.functor.map (ε_ X (Xᘁ)) ≫ η F.functor

@[reassoc]
lemma snake (X : A.carrier) :
    cup F X ▷ F.functor.obj X ≫ (α_ _ _ _).hom ≫ F.functor.obj X ◁ cap F X =
      (λ_ (F.functor.obj X)).hom ≫ (ρ_ _).inv := by
  have hd : F.functor.map (ε_ X (Xᘁ)) =
      δ F.functor _ _ ≫ cap F X ≫ ε F.functor := by simp [cap]
  have hc : F.functor.map (η_ X (Xᘁ)) =
      η F.functor ≫ cup F X ≫ μ F.functor _ _ := by simp [cup]
  have h := congrArg F.functor.map (ExactPairing.evaluation_coevaluation X (Xᘁ))
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight,hd,hc] at h
  simp at h
  rw [Functor.LaxMonoidal.left_unitality F.functor,
    Functor.OplaxMonoidal.oplax_right_unitality F.functor]
  simpa using congrArg (fun a => ε F.functor ▷ F.functor.obj X ≫
    μ F.functor _ X ≫ a ≫ δ F.functor X _ ≫ F.functor.obj X ◁ η F.functor) h

lemma paired_iso {X : A.carrier} (f : F.functor.obj X ⟶ G.functor.obj X)
    (g : F.functor.obj (Xᘁ) ⟶ G.functor.obj (Xᘁ))
    (hc : cup F X ≫ (f ⊗ₘ g) = cup G X)
    (hd : (g ⊗ₘ f) ≫ cap G X = cap F X) : IsIso f := by
  let S := F.functor.obj X
  let T := G.functor.obj X
  let B := F.functor.obj (Xᘁ)
  let z : T ⟶ S := (λ_ T).inv ≫ cup F X ▷ T ≫ (α_ S B T).hom ≫
    S ◁ (g ▷ T ≫ cap G X) ≫ (ρ_ S).hom
  refine ⟨z,?_,?_⟩
  · dsimp only [z,S,T,B]
    rw [leftUnitor_inv_naturality_assoc,whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← Category.assoc _ (g ▷ _) _, ← MonoidalCategory.tensorHom_def',
      hd, snake_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]
  · dsimp only [z,S,T,B]
    rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
      ← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc _ (f ▷ _) _,
      ← MonoidalCategory.tensorHom_def, hc, snake_assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id]

end
end OMA.S_arxiv_2306_09745.Coefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Coefficients
universe u

noncomputable section

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D)

/-- Tensor compatibility is required on a finite collection of objects.
Naturality holds on the entire category. -/
structure Patch (s : Finset A.carrier) where
  e : F.functor ⟶ G.functor
  unit : ε F.functor ≫ e.app (𝟙_ A.carrier) = ε G.functor
  tensor : ∀ X ∈ s, ∀ Y ∈ s, μ F.functor X Y ≫ e.app (X ⊗ Y) =
    (e.app X ⊗ₘ e.app Y) ≫ μ G.functor X Y

theorem patch_exists [IsAlgClosed k] (hf : SplitImage F) (hg : SplitImage G)
    (s : Finset A.carrier) : Nonempty (Patch F G s) := by
  classical
  let r := fun X => Classical.choice (hf X)
  let t := fun X => Classical.choice (hg X)
  let w := s.biUnion (fun X => entries (r X) (t X))
  obtain ⟨l,h1,h⟩ := finite_character k w
  refine ⟨⟨⟨fun X => app l (r X) (t X),fun X Y f => app_natural l _ _ _ _ f⟩,
    app_unit l _ _ h1,?_⟩⟩
  intro X hx Y hy
  apply app_tensor
  intro a b c d
  exact h _ (Finset.mem_biUnion.mpr ⟨X,hx,mem_entries _ _ a c⟩)
    _ (Finset.mem_biUnion.mpr ⟨Y,hy,mem_entries _ _ b d⟩)

variable {F G} {s : Finset A.carrier}
namespace Patch

lemma dual_iso (P : Patch F G s) {X : A.carrier} (hx : X ∈ s) (hd : (Xᘁ) ∈ s) :
    IsIso (P.e.app X) := by
  apply paired_iso F G _ (P.e.app (Xᘁ))
  · have ha : δ F.functor X (Xᘁ) ≫ (P.e.app X ⊗ₘ P.e.app (Xᘁ)) =
        P.e.app (X ⊗ Xᘁ) ≫ δ G.functor X (Xᘁ) := by
      apply (cancel_epi (μ F.functor X (Xᘁ))).mp
      rw [Functor.Monoidal.μ_δ_assoc, ← Category.assoc, P.tensor X hx _ hd,
        Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    rw [cup,cup,Category.assoc,Category.assoc,ha,P.e.naturality_assoc,← Category.assoc,P.unit]
  · have hη : P.e.app (𝟙_ A.carrier) ≫ η G.functor = η F.functor := by
      apply (cancel_epi (ε F.functor)).mp
      rw [← Category.assoc,P.unit,Functor.Monoidal.ε_η,Functor.Monoidal.ε_η]
    rw [cap,cap, ← Category.assoc, ← P.tensor _ hd _ hx, Category.assoc,
      ← P.e.naturality_assoc, hη]
end Patch

variable (F G)

/-- Individual tensor functors whose values split into units are unique
up to monoidal natural isomorphism. The whole target need not split. -/
theorem iso_of_split_image [IsAlgClosed k] (hf : SplitImage F) (hg : SplitImage G) :
    ∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom := by
  classical
  apply (Binary.iso_iff_one_operation F G).mpr
  intro X p
  obtain ⟨P⟩ := patch_exists F G hf hg {X,Xᘁ}
  have hx : X ∈ ({X,Xᘁ} : Finset A.carrier) := by simp
  have := P.dual_iso hx (by simp)
  refine ⟨asIso (P.e.app X),?_⟩
  change (μ F.functor _ _ ≫ F.functor.map p) ≫ P.e.app X =
    _ ≫ μ G.functor _ _ ≫ G.functor.map p
  rw [Category.assoc,P.e.naturality, ← Category.assoc, P.tensor _ hx _ hx, Category.assoc]
  rfl

/-- Subterminality for targets generated by finite sums and direct summands
of the tensor unit. Incompressibility is not required. -/
theorem subterminal_of_split_units [IsAlgClosed k] (h : SplitUnits D) : Subterminal D :=
  fun _ J L => iso_of_split_image J L (fun _ => h _) (fun _ => h _)

end
end OMA.S_arxiv_2306_09745.Coefficients

#print axioms OMA.S_arxiv_2306_09745.Coefficients.nontrivial
#print axioms OMA.S_arxiv_2306_09745.Coefficients.finite_character
#print axioms OMA.S_arxiv_2306_09745.Coefficients.iso_of_split_image
#print axioms OMA.S_arxiv_2306_09745.Coefficients.subterminal_of_split_units
