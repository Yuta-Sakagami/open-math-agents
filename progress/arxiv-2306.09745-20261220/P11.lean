import P10

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

/-- No cocone vertex is fixed in advance. The test concerns only
naturality on arrows between members of a finite set. -/
def Compatible (S : Set B) (t : ∀ X, R.obj X ⟶ T) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, ∀ f : X ⟶ Y, R.map f ≫ t Y = t X

def FinitePoint : Prop :=
  ∀ S : Set B, S.Finite → ∃ (T : D.carrier) (t : ∀ X, R.obj X ⟶ T),
    Compatible R S t ∧ ε R ≫ t (𝟙_ B) ≠ 0

structure Probe where
  X : B
  U : D.carrier
  f : U ⟶ R.obj X

def Vanish (a : Probe R) : Prop :=
  ∃ S : Set B, S.Finite ∧ ∀ (T : D.carrier) (t : ∀ X, R.obj X ⟶ T),
    Compatible R S t → a.f ≫ t a.X = 0

@[reducible] def first : Probe R := ⟨_,_,ε R⟩

variable {R}

@[reducible] def prod (a b : Probe R) : Probe R :=
  ⟨a.X ⊗ b.X,a.U ⊗ b.U,(a.f ⊗ₘ b.f) ≫ μ R _ _⟩

lemma start (h : FinitePoint R) : ¬ Vanish R (first R) := by
  rintro ⟨S,hs,hz⟩
  obtain ⟨T,t,ht,hn⟩ := h S hs
  exact hn (hz T t ht)

variable {a b c : Probe R}

omit [MonoidalCategory B] [BraidedCategory B] [R.Braided] in
lemma Compatible.mono {S L : Set B} {t : ∀ X, R.obj X ⟶ T}
    (h : Compatible R S t) (e : L ⊆ S) : Compatible R L t :=
  fun X hx Y hy => h X (e hx) Y (e hy)

omit [MonoidalCategory B] [BraidedCategory B] [R.Braided] in
lemma Vanish.of_triangle (h : Vanish R b) (p : a.U ⟶ b.U) (f : a.X ⟶ b.X)
    (he : a.f ≫ R.map f = p ≫ b.f) : Vanish R a := by
  obtain ⟨S,hs,hS⟩ := h
  refine ⟨insert a.X (insert b.X S),(hs.insert _).insert _,?_⟩
  intro T t ht
  rw [← ht _ (Set.mem_insert _ _) _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) f,
    ← Category.assoc, he, Category.assoc,hS T t (ht.mono (by grind)),comp_zero]

def shiftCone (t : ∀ X, R.obj X ⟶ T) (b : Probe R) :
    ∀ X, R.obj X ⟶ T ⊗ b.Uᘁ :=
  fun X => tensorRightHomEquiv _ _ _ _
    (R.obj X ◁ b.f ≫ μ R X b.X ≫ t (X ⊗ b.X))

lemma shift_iff (t : ∀ X, R.obj X ⟶ T) :
    a.f ≫ shiftCone (R := R) t b a.X = 0 ↔
    (prod a b).f ≫ t (prod a b).X = 0 := by
  let e := tensorRightHomEquiv a.U b.U (b.Uᘁ) T
  have hz : e.symm 0 = 0 := by
    simp [e,tensorRightHomEquiv]
  rw [← e.symm.injective.eq_iff,hz]
  dsimp only [e,shiftCone,prod]
  rw [tensorRightHomEquiv_symm_naturality,Equiv.symm_apply_apply,
    MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]

lemma Compatible.shift {S : Set B} {t : ∀ X, R.obj X ⟶ T} (b : Probe R)
    (h : Compatible R ((fun X => X ⊗ b.X) '' S) t) :
    Compatible R S (shiftCone (R := R) t b) := by
  intro X hx Y hy f
  let e := tensorRightHomEquiv (R.obj X) b.U (b.Uᘁ) T
  apply e.symm.injective
  dsimp only [e,shiftCone]
  rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply,← whisker_exchange_assoc, μ_natural_left_assoc,
    h _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩ (f ▷ b.X)]

lemma Vanish.prod_right (h : Vanish R a) (b : Probe R) : Vanish R (prod a b) := by
  obtain ⟨S,hs,hS⟩ := h
  refine ⟨_,hs.image (fun X => X ⊗ b.X),fun T t ht => ?_⟩
  exact (shift_iff t).mp (hS _ _ (Compatible.shift b ht))

lemma Vanish.swap (h : Vanish R (prod a b)) : Vanish R (prod b a) := by
  apply h.of_triangle (β_ b.U a.U).hom (β_ b.X a.X).hom
  dsimp only [prod]
  rw [Category.assoc,Functor.LaxBraided.braided,BraidedCategory.braiding_naturality_assoc]

lemma Vanish.prod_left (h : Vanish R a) (b : Probe R) : Vanish R (prod b a) :=
  (h.prod_right b).swap

lemma prod_assoc :
    (prod (prod a b) c).f ≫ R.map (α_ a.X b.X c.X).hom =
      (α_ a.U b.U c.U).hom ≫ (prod a (prod b c)).f := by
  dsimp only [prod]
  rw [← tensorHom_comp_whiskerRight,← tensorHom_comp_whiskerLeft]
  simp only [Category.assoc,Functor.LaxMonoidal.associativity,
    associator_naturality_assoc]

lemma Vanish.assoc (h : Vanish R (prod (prod a b) c)) : Vanish R (prod a (prod b c)) := by
  apply h.of_triangle (α_ a.U b.U c.U).inv (α_ a.X b.X c.X).inv
  apply (cancel_mono (R.map (α_ _ _ _).hom)).mp
  rw [Category.assoc,← R.map_comp,Iso.inv_hom_id,R.map_id,Category.comp_id,
    Category.assoc,prod_assoc,Iso.inv_hom_id_assoc]

lemma Vanish.unassoc (h : Vanish R (prod a (prod b c))) : Vanish R (prod (prod a b) c) :=
  h.of_triangle (α_ _ _ _).hom (α_ _ _ _).hom prod_assoc

lemma Vanish.right_unit (h : Vanish R (prod a (first R))) : Vanish R a := by
  apply h.of_triangle (ρ_ a.U).inv (ρ_ a.X).inv
  apply (cancel_mono (R.map (ρ_ a.X).hom)).mp
  dsimp only [prod,first]
  rw [Category.assoc,← R.map_comp,Iso.inv_hom_id,R.map_id,Category.comp_id,
    Category.assoc,Category.assoc,MonoidalCategory.tensorHom_def,
    Category.assoc,← Functor.LaxMonoidal.right_unitality,rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

def power (b : Probe R) (n : ℕ) : Probe R :=
  ⟨tensorPower b.X n,tensorPower b.U n,powerMap b.f n ≫ (powerComparison R b.X n).hom⟩

lemma power_zero : power b 0 = first R := by
  unfold power
  have h : powerMap b.f 0 ≫ (powerComparison R b.X 0).hom = ε R :=
    Category.id_comp (ε R)
  rw [h]
  rfl

lemma power_succ (b : Probe R) (n : ℕ) : power b (n+1) = prod (power b n) b := by
  unfold power prod
  have h : powerMap b.f (n+1) ≫ (powerComparison R b.X (n+1)).hom =
      ((powerMap b.f n ≫ (powerComparison R b.X n).hom) ⊗ₘ b.f) ≫
        μ R (tensorPower b.X n) b.X := by
    change (powerMap b.f n ⊗ₘ b.f) ≫
      ((powerComparison R b.X n).hom ⊗ₘ 𝟙 _) ≫ μ R _ _ = _
    rw [tensorHom_comp_tensorHom_assoc,Category.comp_id]
  rw [h]
  rfl

lemma Vanish.front (h : Vanish R (prod (prod a b) c)) :
    Vanish R (prod (prod b a) c) := by
  apply h.of_triangle ((β_ b.U a.U).hom ▷ c.U) ((β_ b.X a.X).hom ▷ c.X)
  dsimp only [prod]
  rw [Category.assoc, ← μ_natural_left, tensorHom_comp_whiskerRight_assoc,
    whiskerRight_comp_tensorHom_assoc, Category.assoc,Functor.LaxBraided.braided,
    BraidedCategory.braiding_naturality_assoc]

lemma Vanish.last (h : Vanish R (prod (prod a b) c)) :
    Vanish R (prod (prod a c) b) := h.swap.unassoc.front

lemma nil (hn : Nilpotence.MN D) (a : Probe R)
    (ha : ∀ v : R.obj a.X ⟶ 𝟙_ D.carrier, a.f ≫ v = 0) :
    ∃ n, Vanish R (power a n) := by
  obtain ⟨r,h⟩ := hn _ _ a.f ha
  refine ⟨r+1,_,Set.finite_singleton (tensorPower a.X (r+1)),?_⟩
  intro T t ht
  dsimp only [power]
  rw [Category.assoc]
  apply h
  intro σ
  rw [action,← Category.assoc,← compare_word,Category.assoc,
    ht _ rfl _ rfl _]

lemma improve (a b : Probe R) (n : ℕ) (ha : ¬ Vanish R a)
    (h : Vanish R (prod a (power b n))) :
    ∃ c, ¬ Vanish R c ∧ Vanish R (prod c b) ∧
      ∀ d, Vanish R (prod a d) → Vanish R (prod c d) := by
  induction n generalizing a with
  | zero =>
    rw [power_zero] at h
    exact (ha h.right_unit).elim
  | succ n ih =>
    by_cases h0 : Vanish R (prod a b)
    · exact ⟨a,ha,h0,fun _ e => e⟩
    rw [power_succ] at h
    obtain ⟨c,hc,h1,h2⟩ := ih (prod a b) h0 h.unassoc.last
    exact ⟨c,hc,h1,fun d hd => h2 d (hd.prod_right b).last⟩

lemma kill (hn : Nilpotence.MN D) (hp : FinitePoint R)
    (S : Set (Probe R)) (hs : S.Finite)
    (h : ∀ a ∈ S, ∀ v : R.obj a.X ⟶ 𝟙_ D.carrier, a.f ≫ v = 0) :
    ∃ c, ¬ Vanish R c ∧ ∀ a ∈ S, Vanish R (prod c a) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨first R,start hp,by simp⟩
  | @insert b S _ _ ih =>
    obtain ⟨a,ha,hS⟩ := ih fun x hx => h x (Set.mem_insert_of_mem _ hx)
    obtain ⟨n,hb⟩ := nil hn b (h _ (Set.mem_insert _ _))
    obtain ⟨c,hc,h1,h2⟩ := improve a b n ha (hb.prod_left a)
    refine ⟨c,hc,?_⟩
    rintro x (rfl|hx)
    · exact h1
    · exact h2 x (hS _ hx)

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

variable {R}

omit [MonoidalCategory B] [BraidedCategory B] [R.Braided] in
lemma together (L : Set (Probe R)) (hl : L.Finite) (h : ∀ b ∈ L, Vanish R b) :
    ∃ S : Set B, S.Finite ∧ ∀ (T : D.carrier) (t : ∀ X, R.obj X ⟶ T),
      Compatible R S t → ∀ b ∈ L, b.f ≫ t b.X = 0 := by
  induction L,hl using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.finite_empty,by simp⟩
  | @insert b L _ _ ih =>
    obtain ⟨S,hs,hS⟩ := ih (fun d hd => h d (Set.mem_insert_of_mem _ hd))
    obtain ⟨U,hu,hU⟩ := h b (Set.mem_insert _ _)
    refine ⟨S ∪ U, hs.union hu,fun T t ht => ?_⟩
    rintro d (rfl|hd)
    · exact hU T t (ht.mono Set.subset_union_right)
    · exact hS T t (ht.mono Set.subset_union_left) _ hd

lemma select (c : Probe R) (hc : ¬ Vanish R c) (L : Set (Probe R)) (hl : L.Finite)
    (h : ∀ b ∈ L, Vanish R (prod b c)) (S : Set B) (hs : S.Finite) :
    ∃ (T : D.carrier) (t : ∀ X, R.obj X ⟶ T), Compatible R S t ∧
      ε R ≫ t (𝟙_ B) ≠ 0 ∧ ∀ b ∈ L, b.f ≫ t b.X = 0 := by
  obtain ⟨U,hu,hU⟩ := together _ (hl.image (fun b => prod b c))
    (by rintro _ ⟨b,hb,rfl⟩; exact h b hb)
  by_contra hn
  apply hc
  apply Vanish.right_unit
  apply Vanish.swap
  refine ⟨_,hu.union (hs.image (fun X => X ⊗ c.X)),fun T t ht => ?_⟩
  apply (shift_iff t).mp
  by_contra he
  apply hn
  refine ⟨_,_,Compatible.shift c (ht.mono Set.subset_union_right),he,?_⟩
  intro b hb
  exact (shift_iff t).mpr (hU T t (ht.mono Set.subset_union_left) _ ⟨b,hb,rfl⟩)

def whole (R : B ⥤ D.carrier) (X : B) : Probe R := ⟨X,_,𝟙 _⟩

theorem select_pairs (hn : Nilpotence.MN D) (hp : FinitePoint R)
    (S : Set B) (hs : S.Finite) (a : B → Probe R)
    (h : ∀ X, ∀ v : R.obj (a X).X ⟶ 𝟙_ D.carrier, (a X).f ≫ v = 0) :
    ∃ (T : D.carrier) (t : ∀ X, R.obj X ⟶ T), Compatible R S t ∧
      ε R ≫ t (𝟙_ B) ≠ 0 ∧ (∀ X ∈ S, (a X).f ≫ t (a X).X = 0) ∧
      ∀ X ∈ S, ∀ Y ∈ S, (a X).f ▷ R.obj Y ≫ μ R (a X).X Y ≫ t ((a X).X ⊗ Y) = 0 := by
  obtain ⟨c,hc,h1⟩ := kill hn hp _ (hs.image a)
    (by rintro _ ⟨X,_,rfl⟩; exact h X)
  have hh := (hs.image a).union ((hs.prod hs).image (fun p => prod (a p.1) (whole R p.2)))
  have hz : ∀ b ∈ _, Vanish R (prod b c) :=
    show ∀ b ∈ a '' S ∪ (fun p : B × B => prod (a p.1) (whole R p.2)) '' S ×ˢ S,
      Vanish R (prod b c) from by
        rintro b (⟨X,hx,rfl⟩|⟨⟨X,Y⟩,hxy,rfl⟩)
        · exact (h1 _ ⟨X,hx,rfl⟩).swap
        · exact ((h1 _ ⟨X,hxy.1,rfl⟩).prod_right _).assoc.swap
  obtain ⟨T,t,ht,h0,ht'⟩ := select c hc _ hh hz S hs
  refine ⟨T,t,ht,h0,fun X hx => ht' _ (Or.inl ⟨X,hx,rfl⟩),?_⟩
  intro X hx Y hy
  have e := ht' _ (Or.inr ⟨(X,Y),⟨hx,hy⟩,rfl⟩)
  simp only [prod,whole,tensorHom_id,Category.assoc] at e
  exact e

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

open FiberTests

lemma unit_part (T : D.carrier) :
    ∃ (V : D.carrier) (d : V ⟶ T), Mono d ∧
      (∀ f : 𝟙_ D.carrier ⟶ T, ∃ g, g ≫ d = f) ∧
      ∀ g : 𝟙_ D.carrier ⟶ V, g ≠ 0 → ∃ v : V ⟶ 𝟙_ D.carrier, g ≫ v ≠ 0 := by
  classical
  have := finite_hom D (𝟙_ D.carrier) T
  have : HasFiniteBiproducts D.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  let n := Module.finrank k (𝟙_ D.carrier ⟶ T)
  let S := fun _ : Fin n => 𝟙_ D.carrier
  let b := Module.finBasis k (𝟙_ D.carrier ⟶ T)
  let d := biproduct.desc (f := S) (fun i => b i)
  have hd (i : Fin n) : biproduct.ι S i ≫ d = b i := biproduct.ι_desc _ _
  refine ⟨⨁ S,d,?_,?_,?_⟩
  · apply Preadditive.mono_of_isZero_kernel
    by_contra hn
    have := (D.isPretannakian.finiteLength (kernel d)).1
    let m := simpleSubobjectArrow hn ≫ kernel.ι d
    obtain ⟨j,hj⟩ : ∃ j, m ≫ biproduct.π S j ≠ 0 := by
      by_contra! hz
      have he : m = 0 := by
        apply biproduct.hom_ext
        intro j
        rw [hz,zero_comp]
      exact Simple.not_isZero (simpleSubobject hn) (IsZero.of_mono_eq_zero _ he)
    have := simple_unit D
    have : IsIso (m ≫ biproduct.π S j) := isIso_of_hom_simple hj
    let g := inv (m ≫ biproduct.π S j) ≫ m
    choose c hc using fun i => D.isPretannakian.endUnit_bijective.2 (g ≫ biproduct.π S i)
    change ∀ i, c i • 𝟙 (S i) = g ≫ biproduct.π S i at hc
    have he : g ≫ (∑ i, biproduct.π S i ≫ biproduct.ι S i) ≫ d = 0 := by
      rw [biproduct.total,Category.id_comp]
      simp [g,m]
    rw [Preadditive.sum_comp,Preadditive.comp_sum] at he
    have hi (i) : g ≫ (biproduct.π S i ≫ biproduct.ι S i) ≫ d = c i • b i := by
      rw [Category.assoc (biproduct.π S i),hd,← Category.assoc,← hc,Linear.smul_comp,Category.id_comp]
    simp only [hi] at he
    have hh := Fintype.linearIndependent_iff.mp b.linearIndependent c he
    have hz := hc j
    rw [hh,zero_smul] at hz
    unfold g at hz
    rw [Category.assoc,IsIso.inv_hom_id] at hz
    exact nonzero_unit D (IsZero.of_mono_eq_zero _ hz.symm)
  · intro f
    refine ⟨∑ i, b.repr f i • biproduct.ι S i,?_⟩
    simp only [Preadditive.sum_comp,Linear.smul_comp,hd,b.sum_repr]
  · intro g hg
    by_contra! hn
    apply hg
    apply biproduct.hom_ext
    intro j
    rw [hn,zero_comp]

structure Head (P : D.carrier) where
  U : D.carrier
  p : P ⟶ U
  epi : Epi p
  invisible : ∀ f : P ⟶ 𝟙_ D.carrier, kernel.ι p ≫ f = 0
  n : ℕ
  e : Fin n → (𝟙_ D.carrier ⟶ U)
  q : Fin n → (U ⟶ 𝟙_ D.carrier)
  total : ∑ i, q i ≫ e i = 𝟙 U

attribute [instance] Head.epi

def topPart (P : D.carrier) : Head P := by
  have : Nonempty (Head P) := by
    have := finite_to_unit D P
    let b := Module.finBasis k (P ⟶ 𝟙_ D.carrier)
    obtain ⟨U,p,e,q,ep,hp,hq,_⟩ := Nilpotence.coordinates D b
    refine ⟨U,p,ep,?_,_,e,q,hq⟩
    intro f
    rw [← b.sum_repr f,Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Linear.comp_smul,← hp,kernel.condition_assoc,zero_comp,smul_zero]
  exact this.some

lemma Head.lift {V : D.carrier} (h : Head P) (d : V ⟶ T)
    (hd : ∀ f : 𝟙_ D.carrier ⟶ T, ∃ g, g ≫ d = f) (t : P ⟶ T)
    (ht : kernel.ι h.p ≫ t = 0) : ∃ g, g ≫ d = t := by
  let a := Abelian.epiDesc h.p t ht
  choose b hb using fun i => hd (h.e i ≫ a)
  refine ⟨h.p ≫ ∑ i, h.q i ≫ b i,?_⟩
  rw [Category.assoc,Preadditive.sum_comp]
  have he (i) : (h.q i ≫ b i) ≫ d = (h.q i ≫ h.e i) ≫ a := by
    rw [Category.assoc, hb,Category.assoc]
  simp only [he,← Preadditive.sum_comp,h.total,Category.id_comp]
  exact Abelian.comp_epiDesc _ _ _

variable {R}

def Separate (t : ∀ X, R.obj X ⟶ 𝟙_ D.carrier) (X Y : B) : Prop :=
  kernel.ι (topPart (R.obj X)).p ▷ R.obj Y ≫ μ R X Y ≫ t (X ⊗ Y) = 0

theorem scalar_finite (hn : Nilpotence.MN D) (hp : FinitePoint R)
    (S : Set B) (hs : S.Finite) (hI : 𝟙_ B ∈ S) :
    ∃ t : ∀ X, R.obj X ⟶ 𝟙_ D.carrier, Compatible R S t ∧
      ε R ≫ t (𝟙_ B) ≠ 0 ∧ ∀ X ∈ S, ∀ Y ∈ S, X ⊗ Y ∈ S → Separate t X Y := by
  classical
  let a : B → Probe R := fun X => ⟨X,_,kernel.ι (topPart (R.obj X)).p⟩
  obtain ⟨T,t,ht,h0,h1,h2⟩ := select_pairs hn hp S hs a
    (fun X => (topPart (R.obj X)).invisible)
  obtain ⟨V,d,md,hd,hd'⟩ := unit_part T
  have ex (X : B) : ∃ g : R.obj X ⟶ V, X ∈ S → g ≫ d = t X := by
    by_cases hx : X ∈ S
    · obtain ⟨g,hg⟩ := (topPart (R.obj X)).lift d hd (t X) (h1 X hx)
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using ex
  obtain ⟨v,hv⟩ := hd' (ε R ≫ g (𝟙_ B)) (by
    intro h
    apply h0
    rw [← hg _ hI,← Category.assoc,h,zero_comp])
  refine ⟨fun X => g X ≫ v,?_,by rw [← Category.assoc]; exact hv,?_⟩
  · intro X hx Y hy f
    have he : R.map f ≫ g Y = g X := by
      apply (cancel_mono d).mp
      rw [Category.assoc,hg _ hy,hg _ hx,ht X hx Y hy f]
    rw [← Category.assoc,he]
  intro X hx Y hy hxy
  have hz : kernel.ι (topPart (R.obj X)).p ▷ R.obj Y ≫ μ R X Y ≫ g (X ⊗ Y) = 0 := by
    apply (cancel_mono d).mp
    rw [Category.assoc,Category.assoc,hg _ hxy,zero_comp]
    exact h2 X hx Y hy
  unfold Separate
  rw [← Category.assoc (μ R X Y),← Category.assoc,hz,zero_comp]

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

open Filter
variable {ι : Type (u+1)} (l : Filter ι) [l.NeBot]

lemma mean_exists (k : Type u) [Field k] : ∃ m : (ι → k) →ₗ[k] k,
    ∀ (v : ι → k) (c : k), (∀ᶠ i in l, v i = c) → m v = c := by
  let N : Submodule k (ι → k) :=
    { carrier := {v | ∀ᶠ i in l, v i = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := fun {v w} hv hw =>
        (Eventually.and hv hw).mono fun i h => by rw [Pi.add_apply,h.1,h.2,add_zero]
      smul_mem' := fun c v hv =>
        Eventually.mono hv fun i h => by rw [Pi.smul_apply,h,smul_zero] }
  have hn : N.mkQ (fun _ => (1 : k)) ≠ 0 := by
    intro h
    have h0 : ∀ᶠ _ in l, (1 : k) = 0 := (Submodule.Quotient.mk_eq_zero N).mp h
    exact one_ne_zero h0.exists.choose_spec
  obtain ⟨f,hf⟩ : ∃ f : Module.Dual k ((ι → k) ⧸ N), f (N.mkQ (fun _ => 1)) ≠ 0 := by
    by_contra! hz
    exact hn ((Module.forall_dual_apply_eq_zero_iff k _).mp hz)
  refine ⟨(f (N.mkQ (fun _ => 1)))⁻¹ • f.comp N.mkQ,fun v c h => ?_⟩
  have he : N.mkQ v = c • N.mkQ (fun _ => 1) := by
    rw [← map_smul,← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    exact h.mono fun i hi => by simp [hi]
  simp only [LinearMap.smul_apply,LinearMap.comp_apply,he,map_smul,smul_eq_mul]
  rw [mul_left_comm,inv_mul_cancel₀ hf,mul_one]

variable {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

def average (m : (ι → k) →ₗ[k] k) (x : ι → V) : V :=
  (Module.evalEquiv k V).symm
    { toFun := fun f => m fun i => f (x i)
      map_add' := fun f g => map_add m (fun i => f (x i)) (fun i => g (x i))
      map_smul' := fun c f => map_smul m c (fun i => f (x i)) }

lemma average_apply (m : (ι → k) →ₗ[k] k) (x : ι → V) (f : Module.Dual k V) :
    f (average m x) = m (fun i => f (x i)) := by
  change (Module.evalEquiv k V (average m x)) f = _
  rw [average, LinearEquiv.apply_symm_apply]
  rfl

omit [l.NeBot] in
lemma average_eq (m : (ι → k) →ₗ[k] k)
    (hm : ∀ v c, (∀ᶠ i in l, v i = c) → m v = c)
    (x : ι → V) (y : ι → W) {A : Type u} [AddCommGroup A] [Module k A]
    (f : V →ₗ[k] A) (g : W →ₗ[k] A) (h : ∀ᶠ i in l, f (x i) = g (y i)) :
    f (average m x) = g (average m y) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro p
  rw [map_sub,← LinearMap.comp_apply,← LinearMap.comp_apply,
    average_apply,average_apply,← map_sub]
  apply hm
  exact h.mono fun i hi => by simp [hi]

omit [l.NeBot] in
lemma average_value (m : (ι → k) →ₗ[k] k)
    (hm : ∀ v c, (∀ᶠ i in l, v i = c) → m v = c)
    (x : ι → V) {A : Type u} [AddCommGroup A] [Module k A]
    (f : V →ₗ[k] A) (a : A) (h : ∀ᶠ i in l, f (x i) = a) :
    f (average m x) = a := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro p
  rw [map_sub,← LinearMap.comp_apply,average_apply]
  exact sub_eq_zero.mpr (hm _ _ (h.mono fun i hi => by simp [hi]))

open FiberTests

def points : Submodule k (∀ X, R.obj X ⟶ 𝟙_ D.carrier) where
  carrier := {t | (∀ X Y (f : X ⟶ Y), R.map f ≫ t Y = t X) ∧ ∀ X Y, Separate t X Y}
  zero_mem' := by simp [Separate]
  add_mem' := by
    rintro x y ⟨hx,h1⟩ ⟨hy,h2⟩
    unfold Separate at h1 h2
    constructor <;> intros
    · simp [hx,hy]
    · simp only [Separate,Pi.add_apply,Preadditive.comp_add,h1,h2,add_zero]
  smul_mem' := by
    rintro c x ⟨hx,h1⟩
    unfold Separate at h1
    constructor <;> intros
    · simp [hx]
    · simp only [Separate,Pi.smul_apply,Linear.comp_smul,h1,smul_zero]

variable {R}

lemma normalized (hn : Nilpotence.MN D) (hp : FinitePoint R) (S : Finset B) :
    ∃ t : ∀ X, R.obj X ⟶ 𝟙_ D.carrier, Compatible R (↑S) t ∧
      ε R ≫ t (𝟙_ B) = 𝟙 _ ∧ ∀ X ∈ S, ∀ Y ∈ S, X ⊗ Y ∈ S → Separate t X Y := by
  obtain ⟨t,ht,h0,h1⟩ := scalar_finite hn hp _ (S.finite_toSet.insert (𝟙_ B))
    (Set.mem_insert _ _)
  have := simple_unit D
  have := isIso_of_hom_simple h0
  let g := inv (ε R ≫ t (𝟙_ B))
  refine ⟨fun X => t X ≫ g,?_,by rw [← Category.assoc,IsIso.hom_inv_id],?_⟩
  · intro X hx Y hy f
    rw [← Category.assoc,ht _ (Set.mem_insert_of_mem _ hx) _ (Set.mem_insert_of_mem _ hy) f]
  intro X hx Y hy hxy
  have he := h1 X (Set.mem_insert_of_mem _ hx) Y (Set.mem_insert_of_mem _ hy)
    (Set.mem_insert_of_mem _ hxy)
  unfold Separate at *
  rw [← Category.assoc (μ R X Y),← Category.assoc,he,zero_comp]

theorem global_point (hn : Nilpotence.MN D) (hp : FinitePoint R) :
    ∃ t : points R, ε R ≫ t.val (𝟙_ B) = 𝟙 _ := by
  classical
  choose t ht h0 h1 using normalized hn hp
  let l : Filter (Finset B) := atTop
  obtain ⟨m,hm⟩ := mean_exists l k
  have (X : B) : FiniteDimensional k (R.obj X ⟶ 𝟙_ D.carrier) :=
    finite_to_unit D _
  let y := fun X S => t S X
  let g := fun X => average m (y X)
  have he (X : B) : ∀ᶠ S in l, X ∈ S :=
    (eventually_ge_atTop ({X} : Finset B)).mono fun _ h => h (Finset.mem_singleton_self X)
  have hmem : g ∈ points R := by
    constructor
    · intro X Y f
      exact average_eq l m hm (y Y) (y X) (Linear.leftComp k _ (R.map f)) LinearMap.id
        ((he X).and (he Y) |>.mono fun S h => ht S X h.1 Y h.2 f)
    · intro X Y
      unfold Separate
      rw [← Category.assoc]
      exact average_value l m hm (y (X ⊗ Y))
        (Linear.leftComp k _ (kernel.ι (topPart (R.obj X)).p ▷ R.obj Y ≫ μ R X Y)) 0
        (((he X).and ((he Y).and (he (X ⊗ Y)))).mono fun S h => by
          change (_ ≫ _) ≫ t S _ = 0
          rw [Category.assoc]
          exact h1 S X h.1 Y h.2.1 h.2.2)
  exact ⟨⟨g,hmem⟩,average_value l m hm (y (𝟙_ B)) (Linear.leftComp k _ (ε R))
    (𝟙 _) (Eventually.of_forall h0)⟩

end
end OMA.S_arxiv_2306_09745.ConeTests

#print axioms OMA.S_arxiv_2306_09745.ConeTests.global_point
