import P2

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace OMA.S_arxiv_2306_09745.Binary
universe u

/-! ### Recovering unary operations and constants from binary operations -/

variable {k : Type u} [Field k] {A D : PretannakianCat k}
  (F G : TensorFunctor A D) {M : A.carrier}

/-- The image of a multiplication, without any associativity or unit axiom. -/
def image (p : M ⊗ M ⟶ M) :
    F.functor.obj M ⊗ F.functor.obj M ⟶ F.functor.obj M :=
  μ F.functor M M ≫ F.functor.map p

def Preserves (e : F.functor.obj M ≅ G.functor.obj M) (p : M ⊗ M ⟶ M) : Prop :=
  image F p ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ image G p

def left (s : M ⟶ 𝟙_ A.carrier) : M ⊗ M ⟶ M :=
  (s ⊗ₘ 𝟙 M) ≫ (λ_ M).hom

def right (s : M ⟶ 𝟙_ A.carrier) : M ⊗ M ⟶ M :=
  (𝟙 M ⊗ₘ s) ≫ (ρ_ M).hom

def point (i : 𝟙_ A.carrier ⟶ M) : 𝟙_ D.carrier ⟶ F.functor.obj M :=
  ε F.functor ≫ F.functor.map i

lemma left_unit (i : 𝟙_ A.carrier ⟶ M) (s : M ⟶ 𝟙_ A.carrier) (hi : i ≫ s = 𝟙 _) :
    (point F i ⊗ₘ 𝟙 _) ≫ image F (left s) = (λ_ (F.functor.obj M)).hom := by
  rw [point, image, left, tensorHom_id, tensorHom_id, comp_whiskerRight,
    Category.assoc, μ_natural_left_assoc, ← F.functor.map_comp,
    ← Category.assoc _ (s ▷ M), ← comp_whiskerRight, hi, id_whiskerRight,
    Category.id_comp, ← Functor.LaxMonoidal.left_unitality]

lemma right_unit (i : 𝟙_ A.carrier ⟶ M) (s : M ⟶ 𝟙_ A.carrier) (hi : i ≫ s = 𝟙 _) :
    (𝟙 _ ⊗ₘ point F i) ≫ image F (right s) = (ρ_ (F.functor.obj M)).hom := by
  rw [point, image, right, id_tensorHom, id_tensorHom, whiskerLeft_comp,
    Category.assoc, μ_natural_right_assoc, ← F.functor.map_comp,
    ← Category.assoc _ (M ◁ s), ← whiskerLeft_comp, hi, whiskerLeft_id,
    Category.id_comp, ← Functor.LaxMonoidal.right_unitality]

lemma left_right (s : M ⟶ 𝟙_ A.carrier) :
    image F (left s) ≫ F.functor.map s = image F (right s) ≫ F.functor.map s := by
  have h : left s ≫ s = right s ≫ s := by
    simp only [left, right, tensorHom_id, id_tensorHom]
    rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← rightUnitor_naturality,
      ← Category.assoc, ← Category.assoc, whisker_exchange]
    monoidal
  simp only [image, Category.assoc, ← Functor.map_comp, h]

lemma binary_endos (e : F.functor.obj M ≅ G.functor.obj M)
    (h : ∀ p, Preserves F G e p)
    (i : 𝟙_ A.carrier ⟶ M) (s : M ⟶ 𝟙_ A.carrier) (hi : i ≫ s = 𝟙 _) (f : M ⟶ M) :
    F.functor.map f ≫ e.hom = e.hom ≫ G.functor.map f := by
  have hp := h (left s ≫ f)
  have hu := h (left s)
  unfold Preserves image at hp hu
  simp only [Functor.map_comp, Category.assoc] at hp hu
  have he : image F (left s) ≫ F.functor.map f ≫ e.hom =
      image F (left s) ≫ e.hom ≫ G.functor.map f := by
    unfold image
    simp only [Category.assoc, hp, reassoc_of% hu]
  apply (cancel_epi (λ_ (F.functor.obj M)).hom).mp
  rw [← left_unit F i s hi, Category.assoc, Category.assoc, he]

/-- Transport the left unit of `left s` along an isomorphism preserving it. -/
lemma left_eval (e : F.functor.obj M ≅ G.functor.obj M)
    (i : 𝟙_ A.carrier ⟶ M) (s : M ⟶ 𝟙_ A.carrier) (hi : i ≫ s = 𝟙 _)
    (h : Preserves F G e (left s)) (y : 𝟙_ D.carrier ⟶ G.functor.obj M) :
    ((point F i ≫ e.hom) ⊗ₘ y) ≫ image G (left s) = (λ_ (𝟙_ D.carrier)).hom ≫ y := by
  have hel := congrArg (fun z => (point F i ⊗ₘ (y ≫ e.inv)) ≫ z) h
  have hm : (point F i ⊗ₘ (y ≫ e.inv)) =
      (𝟙 _ ⊗ₘ (y ≫ e.inv)) ≫ (point F i ⊗ₘ 𝟙 _) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have hl : (point F i ⊗ₘ (y ≫ e.inv)) ≫ image F (left s) =
      (λ_ (𝟙_ D.carrier)).hom ≫ y ≫ e.inv := by
    rw [hm, Category.assoc, left_unit F i s hi, id_tensorHom, leftUnitor_naturality]
  rw [← Category.assoc, hl, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc _ (e.hom ⊗ₘ e.hom),
    tensorHom_comp_tensorHom, Category.assoc y, Iso.inv_hom_id, Category.comp_id] at hel
  exact hel.symm

lemma right_eval (i : 𝟙_ A.carrier ⟶ M) (s : M ⟶ 𝟙_ A.carrier) (hi : i ≫ s = 𝟙 _)
    (x : 𝟙_ D.carrier ⟶ G.functor.obj M) :
    (x ⊗ₘ point G i) ≫ image G (right s) = (ρ_ (𝟙_ D.carrier)).hom ≫ x := by
  have hm : (x ⊗ₘ point G i) = (x ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ point G i) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [hm, Category.assoc, right_unit G i s hi, tensorHom_id, rightUnitor_naturality]

/-- If the unit is a retract, compatibility with all binary operations already
recovers both the nullary and the unary operations. -/
lemma at_object (e : F.functor.obj M ≅ G.functor.obj M)
    (h : ∀ p, Preserves F G e p)
    (i : 𝟙_ A.carrier ⟶ M) (s : M ⟶ 𝟙_ A.carrier) (hi : i ≫ s = 𝟙 _) :
    FiberTests.AtObject F G M e := by
  have hu := binary_endos F G e h i s hi
  refine ⟨hu, ?_, ?_⟩
  · have hx : point F i ≫ e.hom ≫ G.functor.map s =
        point G i ≫ G.functor.map s := by
      have he := congrArg (fun z => ((point F i ≫ e.hom) ⊗ₘ point G i) ≫ z) (left_right G s)
      rw [← Category.assoc, left_eval F G e i s hi (h (left s)), ← Category.assoc _ (image G (right s)),
        right_eval G i s hi, Category.assoc, Category.assoc, Category.assoc,
        unitors_equal] at he
      exact (cancel_epi _).mp he.symm
    intro q
    have hh := congrArg (fun z => z ≫ G.functor.map q) hx
    simpa only [point, Category.assoc, ← G.functor.map_comp, ← hu,
      ← F.functor.map_comp_assoc, reassoc_of% hi] using hh
  · intro p
    simpa only [Preserves, image, Category.assoc] using h p

/-- One comparison per object, simultaneously for its binary operations.
There is no independent naturality or unit test in this formulation. -/
theorem iso_iff_binary [IsAlgClosed k] :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔
    ∀ M : A.carrier, ∃ e : F.functor.obj M ≅ G.functor.obj M, ∀ p, Preserves F G e p := by
  classical
  constructor
  · intro h M
    obtain ⟨e,he⟩ := (FiberTests.iso_iff_at_object F G).mp h M
    refine ⟨e, fun p => ?_⟩
    simpa only [Preserves, image, Category.assoc] using he.2.2 p
  · intro h
    apply (FiberTests.iso_iff_finite F G).mpr
    intro s hs
    obtain ⟨M, hm⟩ := FiberTests.common_retract (insert (𝟙_ A.carrier) s) (hs.insert _)
    obtain ⟨j,t,hj⟩ := hm _ (Set.mem_insert _ _)
    obtain ⟨e,hb⟩ := h M
    have he := at_object F G e hb j t hj
    choose i p r using fun X (hx : X ∈ s) => hm X (Set.mem_insert_of_mem _ hx)
    have ha (X) (hx : X ∈ s) := FiberTests.on_summand F G e he (i X hx) (p X hx) (r X hx)
    choose a ha using ha
    let z : ∀ X, F.functor.obj X ≅ G.functor.obj X :=
      fun X => if hx : X ∈ s then a X hx else (h X).choose
    have hz (X) (hx : X ∈ s) : (z X).hom =
        F.functor.map (i X hx) ≫ e.hom ≫ G.functor.map (p X hx) := by
      simp only [z, dif_pos hx, ha]
    refine ⟨z, ?_, ?_, ?_⟩
    · intro X hx Y hy f
      rw [hz X hx, hz Y hy]
      exact FiberTests.summand_natural F G e he _ _ (r X hx) _ _ (r Y hy) f
    · intro hu
      have hu' := congrArg (fun w => w ≫ G.functor.map (p _ hu)) (he.2.1 (i _ hu))
      rw [hz _ hu]
      rw [Category.assoc, Category.assoc, Category.assoc, ← G.functor.map_comp,
        r _ hu, G.functor.map_id, Category.comp_id] at hu'
      exact hu'
    · intro X hx Y hy hxy
      rw [hz X hx, hz Y hy, hz _ hxy]
      exact FiberTests.summand_tensor F G e he _ _ (r X hx) _ _ (r Y hy) _ _ (r _ hxy)

end OMA.S_arxiv_2306_09745.Binary

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace OMA.S_arxiv_2306_09745.Binary
universe u

/-! ### A single multiplication encoding a finite family of multiplications

Use one copy of the unit and `n+1` copies of `M`. The extra copy at position
zero will be recovered canonically. Right multiplication by the idempotent
shifts the copies. The product of two vectors in position zero records the
given operations in positions 1 through n.
-/

variable {k : Type u} [Field k] {A D : PretannakianCat k} {n : ℕ}

/-- Coordinates for a direct sum with one distinguished unit summand. -/
structure Grid (A : PretannakianCat k) (M N : A.carrier) (n : ℕ) where
  q : 𝟙_ A.carrier ⟶ N
  s : N ⟶ 𝟙_ A.carrier
  j : Fin (n+1) → (M ⟶ N)
  r : Fin (n+1) → (N ⟶ M)
  qs : q ≫ s = 𝟙 _
  qr (i) : q ≫ r i = 0
  js (i) : j i ≫ s = 0
  jr (i l) : j i ≫ r l = if i = l then 𝟙 _ else 0
  total : (s ≫ q) + ∑ i, r i ≫ j i = 𝟙 _

namespace Grid

variable {M N : A.carrier}

lemma exists_grid (A : PretannakianCat k) (M : A.carrier) (n : ℕ) :
    ∃ N : A.carrier, Nonempty (Grid A M N n) := by
  have : HasFiniteBiproducts A.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  let S := fun _ : Fin (n+1) => M
  refine ⟨(𝟙_ A.carrier) ⊞ (⨁ S), ⟨⟨biprod.inl, biprod.fst,
    fun i => biproduct.ι S i ≫ biprod.inr, fun i => biprod.snd ≫ biproduct.π S i,
    biprod.inl_fst, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro i
    simp
  · intro i
    simp
  · intro i l
    by_cases h : i = l
    · subst l
      simp [S]
    · simp [h]
  · simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp,
      biprod.total]

variable (g : Grid A M N n)

lemma ext {V : A.carrier} {f h : V ⟶ N} (hs : f ≫ g.s = h ≫ g.s)
    (hr : ∀ i, f ≫ g.r i = h ≫ g.r i) : f = h := by
  calc
    f = f ≫ (g.s ≫ g.q + ∑ i, g.r i ≫ g.j i) := by rw [g.total, Category.comp_id]
    _ = h ≫ (g.s ≫ g.q + ∑ i, g.r i ≫ g.j i) := by
      simp only [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, hs, hr]
    _ = h := by rw [g.total, Category.comp_id]

/-- One output per original operation. The other two terms distinguish the
copies of the source and transport a comparison to the next copy. -/
def component (c : k) (f : Fin n → (M ⊗ M ⟶ M)) (i : Fin n) : N ⊗ N ⟶ M :=
  c • ((g.s ⊗ₘ g.r i.succ) ≫ (λ_ M).hom) +
    ((g.r i.castSucc ⊗ₘ g.s) ≫ (ρ_ M).hom) +
    ((g.r 0 ⊗ₘ g.r 0) ≫ f i)

structure Encodes (c : k) (f : Fin n → (M ⊗ M ⟶ M)) (p : N ⊗ N ⟶ N) : Prop where
  scalar : p ≫ g.s = (g.s ⊗ₘ g.s) ≫ (λ_ (𝟙_ A.carrier)).hom
  first : p ≫ g.r 0 = 0
  next (i : Fin n) : p ≫ g.r i.succ = g.component c f i

lemma encode (c : k) (f : Fin n → (M ⊗ M ⟶ M)) : ∃ p, g.Encodes c f p := by
  refine ⟨((g.s ⊗ₘ g.s) ≫ (λ_ (𝟙_ A.carrier)).hom ≫ g.q) +
    ∑ i, g.component c f i ≫ g.j i.succ, ?_⟩
  constructor
  · simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc,
      g.qs, g.js, Category.comp_id, comp_zero, Finset.sum_const_zero, add_zero]
  · simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, g.qr, g.jr,
      Fin.succ_ne_zero, ↓reduceIte, comp_zero, Finset.sum_const_zero, add_zero]
  · intro i
    simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, g.qr, comp_zero,
      zero_add, g.jr, Fin.succ_inj]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro b _ hb; rw [if_neg hb, comp_zero]), if_pos rfl, Category.comp_id]

open CategoryTheory.Functor.OplaxMonoidal in
def map (F : TensorFunctor A D) : Grid D (F.functor.obj M) (F.functor.obj N) n where
  q := point F g.q
  s := F.functor.map g.s ≫ η F.functor
  j i := F.functor.map (g.j i)
  r i := F.functor.map (g.r i)
  qs := by
    simp only [point, Category.assoc, ← Functor.map_comp_assoc, g.qs]
    rw [F.functor.map_id, Category.id_comp, Functor.Monoidal.ε_η]
  qr i := by simp [point, ← Functor.map_comp, g.qr]
  js i := by rw [← Functor.map_comp_assoc, g.js, Functor.map_zero, zero_comp]
  jr i l := by
    rw [← Functor.map_comp, g.jr]
    split <;> simp
  total := by
    have h := congrArg F.functor.map g.total
    simp only [Functor.map_add, Functor.map_comp, Functor.map_sum] at h
    rw [F.functor.map_id] at h
    simpa only [point, Category.assoc, Functor.Monoidal.η_ε_assoc] using h

end Grid

end OMA.S_arxiv_2306_09745.Binary

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace OMA.S_arxiv_2306_09745.Binary
universe u

namespace Grid

variable {k : Type u} [Field k] {A D : PretannakianCat k} {n : ℕ}
  {M N : A.carrier} {g : Grid A M N n} {c : k}
  {f : Fin n → (M ⊗ M ⟶ M)} {p : N ⊗ N ⟶ N}

open CategoryTheory.Functor.OplaxMonoidal (η)
open CategoryTheory.Functor.Monoidal

lemma map_left (F : TensorFunctor A D) (X : A.carrier) :
    μ F.functor (𝟙_ A.carrier) X ≫ F.functor.map (λ_ X).hom =
      η F.functor ▷ F.functor.obj X ≫ (λ_ (F.functor.obj X)).hom := by
  rw [Functor.LaxMonoidal.left_unitality F.functor X, ← Category.assoc, ← comp_whiskerRight,
    η_ε, id_whiskerRight, Category.id_comp]

lemma map_right (F : TensorFunctor A D) (X : A.carrier) :
    μ F.functor X (𝟙_ A.carrier) ≫ F.functor.map (ρ_ X).hom =
      F.functor.obj X ◁ η F.functor ≫ (ρ_ (F.functor.obj X)).hom := by
  rw [Functor.LaxMonoidal.right_unitality F.functor X, ← Category.assoc, ← whiskerLeft_comp,
    η_ε, whiskerLeft_id, Category.id_comp]

lemma map_scalar (F : TensorFunctor A D) (s : N ⟶ 𝟙_ A.carrier) :
    μ F.functor N N ≫ F.functor.map ((s ⊗ₘ s) ≫ (λ_ (𝟙_ A.carrier)).hom) ≫ η F.functor =
      ((F.functor.map s ≫ η F.functor) ⊗ₘ (F.functor.map s ≫ η F.functor)) ≫
        (λ_ (𝟙_ D.carrier)).hom := by
  rw [Functor.map_comp, Category.assoc, ← μ_natural_assoc, ← Category.assoc _ _ (η F.functor),
    map_left, Category.assoc, ← leftUnitor_naturality, ← Category.assoc _ _ (λ_ _).hom,
    ← MonoidalCategory.tensorHom_def, ← Category.assoc, tensorHom_comp_tensorHom]

lemma map_component (F : TensorFunctor A D) (g : Grid A M N n)
    (c : k) (f : Fin n → (M ⊗ M ⟶ M)) (i : Fin n) :
    μ F.functor N N ≫ F.functor.map (g.component c f i) =
      (g.map F).component c (fun j => image F (f j)) i := by
  dsimp only [component, map, image]
  simp only [Functor.map_add, Functor.map_smul, Preadditive.comp_add, Linear.comp_smul,
    Functor.map_comp, ← μ_natural_assoc, map_left, map_right]
  rw [← Category.assoc _ (_ ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.comp_id, ← Category.assoc _ (_ ◁ _), ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id]

/-- This coding is preserved by every tensor functor. -/
lemma Encodes.map_image (h : g.Encodes c f p) (F : TensorFunctor A D) :
    (g.map F).Encodes c (fun j => image F (f j)) (image F p) := by
  constructor
  · change (_ ≫ F.functor.map p) ≫ F.functor.map g.s ≫ η F.functor = _
    rw [Category.assoc, ← F.functor.map_comp_assoc, h.scalar, map_scalar]
    rfl
  · change (_ ≫ F.functor.map p) ≫ F.functor.map (g.r 0) = _
    rw [Category.assoc, ← F.functor.map_comp, h.first, F.functor.map_zero, comp_zero]
  · intro i
    change (_ ≫ F.functor.map p) ≫ F.functor.map (g.r i.succ) = _
    rw [Category.assoc, ← F.functor.map_comp, h.next, map_component]

end Grid

end OMA.S_arxiv_2306_09745.Binary

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace OMA.S_arxiv_2306_09745.Binary
universe u

namespace Grid

variable {k : Type u} [Field k] {A D : PretannakianCat k} {n : ℕ}
  {M N : A.carrier} {g : Grid A M N n} {c : k}
  {f : Fin n → (M ⊗ M ⟶ M)} {p : N ⊗ N ⟶ N}

lemma zero_left {T : Type*} [Category* T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] {U V W Z : T} (a : W ⟶ Z) :
    ((0 : U ⟶ V) ⊗ₘ a) = 0 := by
  rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, zero_comp]

lemma zero_right {T : Type*} [Category* T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] {U V W Z : T} (a : U ⟶ V) :
    (a ⊗ₘ (0 : W ⟶ Z)) = 0 := by
  rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_zero, comp_zero]

variable {U V : A.carrier}

lemma Encodes.eval_scalar (h : g.Encodes c f p) (x : U ⟶ N) (y : V ⟶ N) :
    (x ⊗ₘ y) ≫ p ≫ g.s = ((x ≫ g.s) ⊗ₘ (y ≫ g.s)) ≫ (λ_ _).hom := by
  rw [h.scalar, ← Category.assoc, tensorHom_comp_tensorHom]

lemma Encodes.eval_next (h : g.Encodes c f p) (x : U ⟶ N) (y : V ⟶ N) (i : Fin n) :
    (x ⊗ₘ y) ≫ p ≫ g.r i.succ =
      c • (((x ≫ g.s) ⊗ₘ (y ≫ g.r i.succ)) ≫ (λ_ _).hom) +
        (((x ≫ g.r i.castSucc) ⊗ₘ (y ≫ g.s)) ≫ (ρ_ _).hom) +
        (((x ≫ g.r 0) ⊗ₘ (y ≫ g.r 0)) ≫ f i) := by
  rw [h.next, component]
  simp only [Preadditive.comp_add, Linear.comp_smul, ← Category.assoc,
    tensorHom_comp_tensorHom]

/-- The distinguished copy of the unit is detected by the multiplication. -/
lemma Encodes.idempotent (h : g.Encodes c f p) :
    (g.q ⊗ₘ g.q) ≫ p = (λ_ (𝟙_ A.carrier)).hom ≫ g.q := by
  apply g.ext
  · simp only [Category.assoc, h.eval_scalar, g.qs, id_tensorHom_id,
      Category.id_comp, Category.comp_id]
  · intro i
    cases i using Fin.cases with
    | zero => simp only [Category.assoc, h.first, g.qr, comp_zero]
    | succ i =>
      simp only [Category.assoc, h.eval_next, g.qr, zero_left, zero_right,
        zero_comp, comp_zero, smul_zero, zero_add]

lemma scalar_idem {T : Type*} [Category* T] [MonoidalCategory T]
    (t : 𝟙_ T ⟶ 𝟙_ T) :
    (t ⊗ₘ t) ≫ (λ_ _).hom = (λ_ _).hom ≫ t ≫ t := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
    unitors_equal, ← Category.assoc, rightUnitor_naturality, Category.assoc]

lemma Encodes.project_idem (h : g.Encodes c f p) (x : 𝟙_ A.carrier ⟶ N)
    (hx : (x ⊗ₘ x) ≫ p = (λ_ _).hom ≫ x) :
    x ≫ g.s = 0 ∨ x ≫ g.s = 𝟙 _ := by
  have he := congrArg (fun z => z ≫ g.s) hx
  rw [Category.assoc, h.eval_scalar, scalar_idem, Category.assoc (λ_ _).hom] at he
  by_cases h0 : x ≫ g.s = 0
  · exact Or.inl h0
  have := simple_unit A
  have := epi_of_nonzero_to_simple h0
  right
  apply (cancel_epi (x ≫ g.s)).mp
  rw [Category.comp_id]
  exact (cancel_epi (λ_ (𝟙_ A.carrier)).hom).mp he

lemma Encodes.unique (h : g.Encodes c f p) (hc : c ≠ 1) (x : 𝟙_ A.carrier ⟶ N)
    (hx : (x ⊗ₘ x) ≫ p = (λ_ _).hom ≫ x) (hne : x ≠ 0) : x = g.q := by
  have hproj := h.project_idem x hx
  have h0 : x ≫ g.r 0 = 0 := by
    apply (cancel_epi (λ_ (𝟙_ A.carrier)).hom).mp
    rw [← Category.assoc, ← hx, Category.assoc, h.first, comp_zero, comp_zero]
  have hr (i : Fin (n+1)) : x ≫ g.r i = 0 := by
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      have he := congrArg (fun z => z ≫ g.r i.succ) hx
      rw [Category.assoc, h.eval_next, Category.assoc (λ_ _).hom] at he
      simp only [ih, h0, zero_left, zero_comp, add_zero] at he
      apply (cancel_epi (λ_ (𝟙_ A.carrier)).hom).mp
      rw [comp_zero]
      rcases hproj with hs | hs
      · simpa only [hs, zero_left, zero_comp, smul_zero] using he.symm
      · rw [hs, id_tensorHom, leftUnitor_naturality] at he
        have hh : (c - 1) • ((λ_ _).hom ≫ x ≫ g.r i.succ) = 0 := by
          rw [sub_smul, one_smul, he, sub_self]
        exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hc)
  rcases hproj with hs | hs
  · exact False.elim (hne (g.ext (by rw [zero_comp, hs]) (fun i => by rw [zero_comp, hr])))
  · exact g.ext (hs.trans g.qs.symm) (fun i => (hr i).trans (g.qr i).symm)

lemma Encodes.zero_copy (h : g.Encodes c f p) :
    (g.q ⊗ₘ g.j 0) ≫ p = 0 := by
  apply g.ext
  · rw [Category.assoc, h.eval_scalar, g.js, zero_right, zero_comp, zero_comp]
  · intro i
    rw [Category.assoc, zero_comp]
    cases i using Fin.cases with
    | zero => rw [h.first, comp_zero]
    | succ i =>
      rw [h.eval_next, g.jr, if_neg (Fin.succ_ne_zero _).symm, zero_right,
        g.qr, g.qr, zero_left, zero_left, zero_comp, zero_comp, zero_comp,
        smul_zero, add_zero, zero_add]

/-- Left multiplication by the idempotent has kernel exactly copy zero. -/
lemma Encodes.kernel (h : g.Encodes c f p) (hc : c ≠ 0) (x : U ⟶ N)
    (hx : (g.q ⊗ₘ x) ≫ p = 0) : x = (x ≫ g.r 0) ≫ g.j 0 := by
  apply g.ext
  · have he := congrArg (fun z => z ≫ g.s) hx
    rw [Category.assoc, h.eval_scalar, g.qs, id_tensorHom, leftUnitor_naturality,
      zero_comp] at he
    rw [Category.assoc, g.js, comp_zero]
    apply (cancel_epi (λ_ U).hom).mp
    rw [he, comp_zero]
  · intro i
    rw [Category.assoc, g.jr]
    cases i using Fin.cases with
    | zero => rw [if_pos rfl, Category.comp_id]
    | succ i =>
      rw [if_neg (Fin.succ_ne_zero _).symm, comp_zero]
      have he := congrArg (fun z => z ≫ g.r i.succ) hx
      rw [Category.assoc, h.eval_next, g.qs, id_tensorHom, leftUnitor_naturality,
        g.qr, g.qr, zero_left, zero_left, zero_comp, zero_comp, zero_comp, add_zero,
        add_zero] at he
      apply (cancel_epi (λ_ U).hom).mp
      rw [comp_zero]
      exact (smul_eq_zero.mp he).resolve_left hc

lemma Encodes.shift (h : g.Encodes c f p) (i : Fin n) :
    (g.j i.castSucc ⊗ₘ g.q) ≫ p = (ρ_ M).hom ≫ g.j i.succ := by
  apply g.ext
  · rw [Category.assoc, h.eval_scalar, g.js, zero_left, zero_comp,
      Category.assoc, g.js, comp_zero]
  · intro j
    rw [Category.assoc, Category.assoc, g.jr]
    cases j using Fin.cases with
    | zero => rw [h.first, if_neg (Fin.succ_ne_zero _), comp_zero, comp_zero]
    | succ j =>
      rw [h.eval_next]
      simp only [g.js, g.qr, g.qs, zero_right, zero_comp, smul_zero, zero_add,
        add_zero, g.jr, Fin.castSucc_inj, Fin.succ_inj]
      split
      · rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
      · rw [zero_left, zero_comp, comp_zero]

lemma Encodes.read (h : g.Encodes c f p) (i : Fin n) :
    (g.j 0 ⊗ₘ g.j 0) ≫ p ≫ g.r i.succ = f i := by
  rw [h.eval_next]
  simp only [g.js, zero_left, zero_right, zero_comp, smul_zero, zero_add, g.jr,
    ↓reduceIte, id_tensorHom_id, Category.id_comp]

end Grid

end OMA.S_arxiv_2306_09745.Binary

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace OMA.S_arxiv_2306_09745.Binary
universe u

namespace Grid

variable {k : Type u} [Field k] {A D : PretannakianCat k} {n : ℕ}
  {M N : A.carrier} {g : Grid A M N n} {c : k}
  {f : Fin n → (M ⊗ M ⟶ M)} {p : N ⊗ N ⟶ N}

variable {M' N' : A.carrier} {g' : Grid A M' N' n}
  {f' : Fin n → (M' ⊗ M' ⟶ M')} {p' : N' ⊗ N' ⟶ N'} {e : N ≅ N'}

/-- An isomorphism of the two encoded multiplications. -/
def Intertwines (p : N ⊗ N ⟶ N) (p' : N' ⊗ N' ⟶ N') (e : N ≅ N') : Prop :=
  p ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ p'

lemma Intertwines.symm (he : Intertwines (A := A) p p' e) :
    Intertwines (A := A) p' p e.symm := by
  change p' ≫ e.inv = (e.inv ⊗ₘ e.inv) ≫ p
  apply (cancel_mono e.hom).mp
  unfold Intertwines at he
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, he,
    ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
    Category.id_comp]

lemma Intertwines.point (he : Intertwines (A := A) p p' e)
    (h : g.Encodes c f p) (h' : g'.Encodes c f' p') (hc : c ≠ 1) :
    g.q ≫ e.hom = g'.q := by
  apply h'.unique hc
  · unfold Intertwines at he
    rw [← tensorHom_comp_tensorHom, Category.assoc, ← he,
      ← Category.assoc, h.idempotent, Category.assoc]
  · intro hz
    apply (IsZero.iff_id_eq_zero _).not.mp (nonzero_unit A)
    have hq : g.q = 0 := by
      apply (cancel_mono e.hom).mp
      rw [hz, zero_comp]
    rw [← g.qs, hq, zero_comp]

lemma Intertwines.initial (he : Intertwines (A := A) p p' e)
    (h : g.Encodes c f p) (h' : g'.Encodes c f' p') (hc : c ≠ 1) (hc0 : c ≠ 0) :
    g.j 0 ≫ e.hom = (g.j 0 ≫ e.hom ≫ g'.r 0) ≫ g'.j 0 := by
  rw [← Category.assoc (g.j 0) e.hom]
  apply h'.kernel hc0
  rw [← he.point h h' hc, ← tensorHom_comp_tensorHom, Category.assoc]
  unfold Intertwines at he
  rw [← he, ← Category.assoc, h.zero_copy, zero_comp]

lemma Intertwines.restrict (he : Intertwines (A := A) p p' e)
    (h : g.Encodes c f p) (h' : g'.Encodes c f' p') (hc : c ≠ 1) (hc0 : c ≠ 0) :
    ∃ u : M ≅ M', g.j 0 ≫ e.hom = u.hom ≫ g'.j 0 := by
  have he₁ := he.initial h h' hc hc0
  have he₂ := he.symm.initial h' h hc hc0
  simp only [Iso.symm_hom] at he₂
  refine ⟨⟨g.j 0 ≫ e.hom ≫ g'.r 0, g'.j 0 ≫ e.inv ≫ g.r 0, ?_, ?_⟩, he₁⟩
  · rw [← Category.assoc, ← he₁, Category.assoc, Iso.hom_inv_id_assoc, g.jr, if_pos rfl]
  · rw [← Category.assoc, ← he₂, Category.assoc, Iso.inv_hom_id_assoc, g'.jr, if_pos rfl]

lemma Intertwines.copies (he : Intertwines (A := A) p p' e)
    (h : g.Encodes c f p) (h' : g'.Encodes c f' p') (hc : c ≠ 1)
    (u : M ≅ M') (hu : g.j 0 ≫ e.hom = u.hom ≫ g'.j 0) (i : Fin (n+1)) :
    g.j i ≫ e.hom = u.hom ≫ g'.j i := by
  have hq := he.point h h' hc
  unfold Intertwines at he
  induction i using Fin.induction with
  | zero => exact hu
  | succ i ih =>
    apply (cancel_epi (ρ_ M).hom).mp
    rw [← Category.assoc, ← h.shift, Category.assoc, he, ← Category.assoc,
      tensorHom_comp_tensorHom, ih, hq, ← Category.assoc (ρ_ M).hom u.hom,
      ← rightUnitor_naturality, Category.assoc, ← h'.shift, ← Category.assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

lemma Intertwines.projections (he : Intertwines (A := A) p p' e)
    (h : g.Encodes c f p) (h' : g'.Encodes c f' p') (hc : c ≠ 1)
    (u : M ≅ M') (hu : g.j 0 ≫ e.hom = u.hom ≫ g'.j 0) (i : Fin (n+1)) :
    e.hom ≫ g'.r i = g.r i ≫ u.hom := by
  have hq : g.q ≫ e.hom ≫ g'.r i = g.q ≫ g.r i ≫ u.hom := by
    rw [← Category.assoc, he.point h h' hc, g'.qr, ← Category.assoc, g.qr, zero_comp]
  have hj (j : Fin (n+1)) : g.j j ≫ e.hom ≫ g'.r i = g.j j ≫ g.r i ≫ u.hom := by
    rw [← Category.assoc, he.copies h h' hc u hu, Category.assoc, g'.jr,
      ← Category.assoc (g.j j), g.jr]
    split <;> simp
  have aux (x : N ⟶ M') : x = (g.s ≫ g.q + ∑ j, g.r j ≫ g.j j) ≫ x := by
    rw [g.total, Category.id_comp]
  rw [aux (e.hom ≫ g'.r i), aux (g.r i ≫ u.hom)]
  simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, hq, hj]

/-- An isomorphism for the one multiplication gives a *single* isomorphism
intertwining the whole family, even though no summands were marked. -/
lemma decode (he : Intertwines (A := A) p p' e)
    (h : g.Encodes c f p) (h' : g'.Encodes c f' p') (hc : c ≠ 1) (hc0 : c ≠ 0) :
    ∃ u : M ≅ M', ∀ i, f i ≫ u.hom = (u.hom ⊗ₘ u.hom) ≫ f' i := by
  obtain ⟨u,hu⟩ := he.restrict h h' hc hc0
  refine ⟨u, fun i => ?_⟩
  have hr := he.projections h h' hc u hu i.succ
  unfold Intertwines at he
  rw [← h.read i, Category.assoc, Category.assoc, ← hr, ← Category.assoc p,
    he, Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, hu,
    ← tensorHom_comp_tensorHom, Category.assoc, h'.read]

end Grid

end OMA.S_arxiv_2306_09745.Binary

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace OMA.S_arxiv_2306_09745.Binary
universe u

/-! ### A criterion using one operation at a time -/

variable {k : Type u} [Field k] {A D : PretannakianCat k}
    (F G : TensorFunctor A D)

def OneOperation : Prop :=
  ∀ (M : A.carrier) (p : M ⊗ M ⟶ M), ∃ e, Preserves F G e p

def imageLinear (M : A.carrier) :
    (M ⊗ M ⟶ M) →ₗ[k] (F.functor.obj M ⊗ F.functor.obj M ⟶ F.functor.obj M) :=
  (Linear.leftComp k _ (μ F.functor M M)).comp (F.functor.mapLinearMap k)

lemma basis_criterion {M : A.carrier} (e : F.functor.obj M ≅ G.functor.obj M)
    {ι : Type} (b : Module.Basis ι k (M ⊗ M ⟶ M))
    (h : ∀ i, Preserves F G e (b i)) : ∀ p, Preserves F G e p := by
  let L := (Linear.rightComp k _ e.hom).comp (imageLinear F M)
  let R := (Linear.leftComp k _ (e.hom ⊗ₘ e.hom)).comp (imageLinear G M)
  have he : L = R := b.ext (fun i => h i)
  exact fun p => LinearMap.congr_fun he p

lemma simultaneous (h : OneOperation F G) {n : ℕ}
    (c : k) (hc : c ≠ 1) (hc0 : c ≠ 0) (M : A.carrier)
    (f : Fin n → (M ⊗ M ⟶ M)) :
    ∃ e, ∀ i, Preserves F G e (f i) := by
  obtain ⟨N,⟨g⟩⟩ := Grid.exists_grid A M n
  obtain ⟨p, hp⟩ := g.encode c f
  obtain ⟨e, he⟩ := h N p
  exact Grid.decode (e := e) he (hp.map_image F) (hp.map_image G) hc hc0

/-- No choices for distinct objects or distinct multiplications need be
compatible. A monoidal natural isomorphism exists exactly when the two images
of every individual (possibly non-unital, non-associative) multiplication
are isomorphic. -/
theorem iso_iff_one_operation [IsAlgClosed k] :
    (∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom) ↔ OneOperation F G := by
  classical
  rw [iso_iff_binary]
  constructor
  · intro h M p
    obtain ⟨e, he⟩ := h M
    exact ⟨e, he p⟩
  · intro h M
    have := FiberTests.finite_hom A (M ⊗ M) M
    obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
    have hc1 : c ≠ 1 := by intro he; exact hc (by simp [he])
    have hc0 : c ≠ 0 := by intro he; exact hc (by simp [he])
    let b := Module.finBasis k (M ⊗ M ⟶ M)
    obtain ⟨e,he⟩ := simultaneous F G h c hc1 hc0 M b
    exact ⟨e, basis_criterion F G e b he⟩

/-- The subterminal condition can be tested solely by comparing individual
multiplications, without reference to natural transformations. -/
theorem subterminal_iff_one_operation [IsAlgClosed k] (D : PretannakianCat k) :
    Subterminal D ↔ ∀ (B : PretannakianCat k) (J L : TensorFunctor B D), OneOperation J L := by
  simp only [Subterminal, iso_iff_one_operation]

/-- The remaining input of the four-way split, with the new tests on both
growth and uniqueness. The common recipient still has to be constructed. -/
def SimpleAndBinary : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K],
    (∀ B : PretannakianCat K, Incompressible B →
      ∀ X : B.carrier, Simple X → Schur.HasRelation B X) ∧
    ∃ E : PretannakianCat K,
      (∀ B : PretannakianCat K, (∀ X : B.carrier, Simple X → Schur.HasRelation B X) →
        Nonempty (TensorFunctor B E)) ∧
      ∀ (B : PretannakianCat K) (J L : TensorFunctor B E), OneOperation J L

theorem shared_iff_simple_and_binary : SharedLevel.H3.{u} ↔ SimpleAndBinary.{u} := by
  rw [Schur.shared_iff_simples]
  unfold SimpleAndBinary
  constructor
  · intro h K _ _
    obtain ⟨hg,E,hin,ht⟩ := h K
    refine ⟨hg,E,hin,fun B J L => ?_⟩
    exact (iso_iff_one_operation J L).mp ((FiberTests.iso_iff_at_object J L).mpr (ht B J L))
  · intro h K _ _
    obtain ⟨hg,E,hin,ht⟩ := h K
    refine ⟨hg,E,hin,fun B J L => ?_⟩
    exact (FiberTests.iso_iff_at_object J L).mp ((iso_iff_one_operation J L).mpr (ht B J L))

theorem of_simple_and_binary (h : SimpleAndBinary.{u}) : Conjecture.{u} :=
  SharedLevel.of_H3 (shared_iff_simple_and_binary.mpr h)

/-- The global recipient and the growth conditions can also be bypassed.
For this reversible reduction one needs a joint recipient for just one
quotient diagram at a time, and the one-operation test in incompressible
categories. -/
theorem catalogue_iff :
    Conjecture.{u} ↔
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (E : PretannakianCat K),
        Incompressible E →
        ∀ (B : PretannakianCat K) (J L : TensorFunctor B E), OneOperation J L) ∧
      JointRecipient.{u} := by
  constructor
  · intro h
    exact ⟨fun K _ _ E hi => (subterminal_iff_one_operation E).mp (h K E hi).1,
      (conjecture_iff_diagrams.mp h).2⟩
  · rintro ⟨h,hj⟩
    refine conjecture_iff_diagrams.mpr ⟨?_,hj⟩
    intro K _ _ E B hi J L
    obtain ⟨e, he⟩ := (iso_iff_one_operation J L).mpr (h K E hi B J L)
    let I : TensorFunctor E E := { functor := 𝟭 E.carrier }
    refine ⟨E, I, Functor.isoWhiskerRight e I.functor, ?_⟩
    exact NatTrans.IsMonoidal.whiskerRight e.hom

end OMA.S_arxiv_2306_09745.Binary

namespace OMA.S_arxiv_2306_09745.Binary
#print axioms iso_iff_one_operation
#print axioms shared_iff_simple_and_binary
#print axioms catalogue_iff
end OMA.S_arxiv_2306_09745.Binary
