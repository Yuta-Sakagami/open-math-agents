import P11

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

variable {R} {a b : Probe R}

def edge (t : ∀ X, R.obj X ⟶ 𝟙_ D.carrier) (a : Probe R) (Y : B) :
    a.U ⊗ R.obj Y ⟶ 𝟙_ D.carrier :=
  a.f ▷ R.obj Y ≫ μ R a.X Y ≫ t (a.X ⊗ Y)

def row (t : points R) (a : Probe R) (Y : B) := edge t.val a Y

lemma row_swap (t : points R) (a b : Probe R) (Z : B) :
    row t (prod a b) Z = (β_ a.U b.U).hom ▷ R.obj Z ≫ row t (prod b a) Z := by
  have h : (prod a b).f ≫ R.map (β_ a.X b.X).hom =
      (β_ a.U b.U).hom ≫ (prod b a).f := by
    dsimp only [prod]
    rw [Category.assoc,Functor.LaxBraided.braided,BraidedCategory.braiding_naturality_assoc]
  unfold row edge
  rw [← comp_whiskerRight_assoc,← h,comp_whiskerRight_assoc (prod a b).f,μ_natural_left_assoc,
    t.property.1]

lemma row_assoc (t : points R) (a b : Probe R) (Z : B) :
    row t (prod a b) Z =
      (α_ a.U b.U (R.obj Z)).hom ≫
        a.U ◁ (b.f ▷ R.obj Z ≫ μ R b.X Z) ≫ row t a (b.X ⊗ Z) := by
  unfold row edge
  dsimp only [prod]
  rw [comp_whiskerRight_assoc,← t.property.1 _ _ (α_ a.X b.X Z).hom,
    Functor.LaxMonoidal.associativity_assoc,← tensorHom_id (a.f ⊗ₘ b.f),
    associator_naturality_assoc,tensorHom_id b.f,tensorHom_comp_whiskerLeft_assoc,
    whisker_exchange_assoc, ← MonoidalCategory.tensorHom_def_assoc]

def dot (v : P ⟶ 𝟙_ D.carrier) (Q : D.carrier) : P ⊗ Q ⟶ Q := v ▷ Q ≫ (λ_ Q).hom

instance dot_epi (v : P ⟶ 𝟙_ D.carrier) [Epi v] (Q : D.carrier) : Epi (dot v Q) := by
  have := (tensorRightAdjunction Q (Qᘁ)).isLeftAdjoint
  have : Epi (v ▷ Q) := inferInstanceAs (Epi ((tensorRight Q).map v))
  unfold dot
  infer_instance

@[reassoc]
lemma dot_nat (v : P ⟶ 𝟙_ D.carrier) (f : Q ⟶ T) :
    P ◁ f ≫ dot v T = dot v Q ≫ f := by
  rw [dot,dot,whisker_exchange_assoc,leftUnitor_naturality,Category.assoc]

@[reassoc]
lemma dot_assoc (v : P ⟶ 𝟙_ D.carrier) :
    (α_ P Q T).hom ≫ dot v (Q ⊗ T) = dot v Q ▷ T := by
  rw [dot,dot,← associator_naturality_left_assoc,comp_whiskerRight]
  congr 1
  monoidal_coherence

def reduction (t : points R) (a : Probe R) (v : a.U ⟶ 𝟙_ D.carrier)
    (s : ∀ Z, R.obj Z ⟶ 𝟙_ D.carrier) : Prop :=
  ∀ Z, row t a Z = dot v _ ≫ s Z

variable {t : points R} {v : a.U ⟶ 𝟙_ D.carrier}
  {s : ∀ Z, R.obj Z ⟶ 𝟙_ D.carrier}

lemma reduction.tensor (h : reduction t a v s) (b : Probe R) (Z : B) :
    row t (prod a b) Z = dot v b.U ▷ R.obj Z ≫ edge s b Z := by
  rw [row_assoc,h,dot_nat_assoc,dot_assoc_assoc,Category.assoc]
  rfl

lemma reduction.nat [Epi v] (h : reduction t a v s) (f : X ⟶ Y) :
    R.map f ≫ s Y = s X := by
  apply (cancel_epi (dot v (R.obj X))).mp
  rw [← dot_nat_assoc,← h,← h]
  unfold row edge
  rw [whisker_exchange_assoc,μ_natural_right_assoc,t.property.1]

lemma reduction.mem [Epi v] (h : reduction t a v s) : s ∈ points R := by
  refine ⟨fun _ _ f => h.nat f,fun X Y => ?_⟩
  let b : Probe R := ⟨X,_,kernel.ι (topPart (R.obj X)).p⟩
  have hb (Z : B) : row t b Z = 0 := t.property.2 X Z
  change edge s b Y = 0
  have := (tensorRightAdjunction (R.obj Y) ((R.obj Y)ᘁ)).isLeftAdjoint
  have : Epi (dot v b.U ▷ R.obj Y) :=
    inferInstanceAs (Epi ((tensorRight (R.obj Y)).map (dot v b.U)))
  apply (cancel_epi (dot v b.U ▷ R.obj Y)).mp
  rw [← h.tensor,row_swap,row_assoc,hb,comp_zero,comp_zero,comp_zero,comp_zero]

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

variable {R} {a b : Probe R}

def fold (v : P ⟶ 𝟙_ D.carrier) (w : Q ⟶ 𝟙_ D.carrier) := dot v Q ≫ w

instance fold_epi (v : P ⟶ 𝟙_ D.carrier) (w : Q ⟶ 𝟙_ D.carrier) [Epi v] [Epi w] :
    Epi (fold v w) := by unfold fold; infer_instance

lemma fold_eq (v : P ⟶ 𝟙_ D.carrier) (w : Q ⟶ 𝟙_ D.carrier) :
    fold v w = (v ⊗ₘ w) ≫ (λ_ (𝟙_ D.carrier)).hom := by
  rw [fold,dot,MonoidalCategory.tensorHom_def,Category.assoc,
    Category.assoc,leftUnitor_naturality]

@[reassoc]
lemma fold_swap (v : P ⟶ 𝟙_ D.carrier) (w : Q ⟶ 𝟙_ D.carrier) :
    (β_ P Q).hom ≫ fold w v = fold v w := by
  rw [fold_eq,fold_eq,← BraidedCategory.braiding_naturality_assoc]
  simp
  congr 1
  monoidal_coherence

def Acts (a : Probe R) (v : a.U ⟶ 𝟙_ D.carrier)
    (L : Module.End k (points R)) : Prop :=
  ∀ t, reduction t a v (L t).val

variable {v : a.U ⟶ 𝟙_ D.carrier} {w : b.U ⟶ 𝟙_ D.carrier}
  {L M : Module.End k (points R)}

lemma Acts.times (h : Acts a v L) (g : Acts b w M) :
    Acts (prod a b) (fold v w) (M * L) := by
  intro t Z
  rw [(h t).tensor]
  change dot v b.U ▷ R.obj Z ≫ row (L t) b Z = dot (dot v b.U ≫ w) _ ≫ (M (L t)).val Z
  rw [g (L t) Z]
  unfold dot
  simp only [comp_whiskerRight,Category.assoc]

lemma Acts.commute [Epi v] [Epi w] (h : Acts a v L) (g : Acts b w M) : Commute L M := by
  change L * M = M * L
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  funext Z
  apply (cancel_epi (dot (fold v w) (R.obj Z))).mp
  rw [← h.times g t Z,row_swap,g.times h t Z]
  rw [dot,dot,Category.assoc,Category.assoc,← comp_whiskerRight_assoc,fold_swap]

lemma acts_of [Epi v] (s : points R → points R)
    (h : ∀ t, reduction t a v (s t).val) :
    ∃ L : Module.End k (points R), Acts a v L := by
  let L : Module.End k (points R) :=
    { toFun := s
      map_add' := by
        intro t u
        apply Subtype.ext
        funext Z
        apply (cancel_epi (dot v (R.obj Z))).mp
        change _ = _ ≫ ((s t).val Z + (s u).val Z)
        rw [Preadditive.comp_add,← h,← h,← h]
        simp [row,edge,Preadditive.comp_add]
      map_smul' := by
        intro c t
        apply Subtype.ext
        funext Z
        apply (cancel_epi (dot v (R.obj Z))).mp
        change _ = _ ≫ (c • (s t).val Z)
        rw [Linear.comp_smul,← h,← h]
        simp [row,edge,Linear.comp_smul] }
  exact ⟨L,h⟩

lemma lift_row (t : points R) (X Y : B) :
    ∃ l : (topPart (R.obj X)).U ⊗ R.obj Y ⟶ 𝟙_ D.carrier,
      (topPart (R.obj X)).p ▷ R.obj Y ≫ l = μ R X Y ≫ t.val (X ⊗ Y) := by
  let p := (topPart (R.obj X)).p
  have := (tensorRightAdjunction (R.obj Y) ((R.obj Y)ᘁ)).isLeftAdjoint
  have hc := Abelian.epiIsCokernelOfKernel (f := p) _ (kernelIsKernel p)
  have hm := CokernelCofork.mapIsColimit _ hc (tensorRight (R.obj Y))
  let g := CokernelCofork.ofπ (μ R X Y ≫ t.val (X ⊗ Y))
    (show (tensorRight (R.obj Y)).map (kernel.ι p) ≫ _ = 0 from t.property.2 X Y)
  exact ⟨hm.desc g,hm.fac g WalkingParallelPair.one⟩

lemma exists_act [Epi v] (e : 𝟙_ D.carrier ⟶ (topPart (R.obj a.X)).U)
    (ha : a.f ≫ (topPart (R.obj a.X)).p = v ≫ e) :
    ∃ L : Module.End k (points R), Acts a v L := by
  choose l hl using fun t : points R => lift_row t a.X
  let s := fun (t : points R) Y => (λ_ (R.obj Y)).inv ≫ e ▷ R.obj Y ≫ l t Y
  have h (t) : reduction t a v (s t) := by
    intro Y
    unfold row edge
    rw [← hl,← comp_whiskerRight_assoc,ha,comp_whiskerRight_assoc]
    simp [dot,s]
  exact acts_of (fun t => ⟨s t,(h t).mem⟩) h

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

def generators (R : B ⥤ D.carrier) [R.Braided] : Set (Module.End k (points R)) :=
  {L | ∃ (a : Probe R) (v : a.U ⟶ 𝟙_ D.carrier), Epi v ∧ Acts a v L}

structure Series (R : B ⥤ D.carrier) [R.Braided] (P : D.carrier) where
  I : Type
  fin : Fintype I
  f : I → (P ⟶ 𝟙_ D.carrier)
  L : I → Module.End k (points R)
  good : ∀ i, L i ∈ generators R

attribute [instance] Series.fin

def Series.run (A : Series R P) (t : points R) (Y : B) :=
  ∑ i, dot (A.f i) (R.obj Y) ≫ (A.L i t).val Y

def Series.read (A : Series R P) (l : Module.Dual k (Module.End k (points R))) :=
  ∑ i, l (A.L i) • A.f i

lemma section_act (X : B) (e : 𝟙_ D.carrier ⟶ (topPart (R.obj X)).U) :
    ∃ L ∈ generators R, ∀ (t : points R) (Y : B)
      (l : (topPart (R.obj X)).U ⊗ R.obj Y ⟶ 𝟙_ D.carrier),
      (topPart (R.obj X)).p ▷ R.obj Y ≫ l = μ R X Y ≫ t.val (X ⊗ Y) →
      e ▷ R.obj Y ≫ l = (λ_ (R.obj Y)).hom ≫ (L t).val Y := by
  let p := (topPart (R.obj X)).p
  let a : Probe R := ⟨X,_,pullback.fst p e⟩
  let v := pullback.snd p e
  have hv : Epi v := inferInstanceAs (Epi (pullback.snd p e))
  obtain ⟨L,hL⟩ := exists_act (a := a) (v := v) e pullback.condition
  refine ⟨L,⟨a,v,hv,hL⟩,fun t Y l hl => ?_⟩
  have := (tensorRightAdjunction (R.obj Y) ((R.obj Y)ᘁ)).isLeftAdjoint
  have : Epi (v ▷ R.obj Y) := inferInstanceAs (Epi ((tensorRight (R.obj Y)).map v))
  apply (cancel_epi (v ▷ R.obj Y)).mp
  have hp : a.f ≫ (topPart (R.obj X)).p = v ≫ e := pullback.condition
  rw [← comp_whiskerRight_assoc,← hp,comp_whiskerRight_assoc,hl]
  have e := hL t Y
  simp only [dot,Category.assoc] at e
  exact e

theorem expand (R : B ⥤ D.carrier) [R.Braided] (X : B) :
    ∃ A : Series R (R.obj X), ∀ (t : points R) (Y : B),
      μ R X Y ≫ t.val (X ⊗ Y) = A.run t Y := by
  let h := topPart (R.obj X)
  choose L hg hL using fun i => section_act (R := R) X (h.e i)
  let A : Series R (R.obj X) := ⟨Fin h.n,inferInstance,fun i => h.p ≫ h.q i,L,hg⟩
  refine ⟨A,fun t Y => ?_⟩
  obtain ⟨l,hl⟩ := lift_row t X Y
  rw [← hl]
  have he := congrArg (fun g => h.p ▷ R.obj Y ≫ g ▷ R.obj Y ≫ l) h.total
  simp only [sum_whiskerRight,Preadditive.sum_comp,Preadditive.comp_sum,
    id_whiskerRight,Category.id_comp] at he
  refine he.symm.trans ?_
  unfold Series.run
  apply Finset.sum_congr rfl
  intro i _
  change _ = dot (h.p ≫ h.q i) _ ≫ (L i t).val Y
  rw [comp_whiskerRight_assoc,hL i t Y l hl]
  simp only [dot,comp_whiskerRight,Category.assoc]

variable (A : Series R P) (l : Module.Dual k (Module.End k (points R)))

def Series.atUnit (i : A.I) : (topPart P).U ⟶ 𝟙_ D.carrier :=
  Abelian.epiDesc _ (A.f i) ((topPart P).invisible (A.f i))

lemma Series.atUnit_p (i : A.I) : (topPart P).p ≫ A.atUnit i = A.f i :=
  Abelian.comp_epiDesc _ _ _

def Series.onPart (t : points R) (Y : B) :=
  ∑ i, dot (A.atUnit i) (R.obj Y) ≫ (A.L i t).val Y

lemma Series.lift_run (t : points R) (Y : B) :
    (topPart P).p ▷ R.obj Y ≫ A.onPart t Y = A.run t Y := by
  simp only [onPart,run,Preadditive.comp_sum,dot,Category.assoc,
    ← comp_whiskerRight_assoc,atUnit_p]

lemma Series.coeff (s : 𝟙_ D.carrier ⟶ (topPart P).U) :
    ∃ M : Module.End k (points R),
    (∀ (t : points R) (Y : B),
      s ▷ R.obj Y ≫ A.onPart t Y = (λ_ (R.obj Y)).hom ≫ (M t).val Y) ∧
    s ≫ (∑ i, l (A.L i) • A.atUnit i) = l M • 𝟙 _ := by
  choose c hc using fun i => D.isPretannakian.endUnit_bijective.2 (s ≫ A.atUnit i)
  change ∀ i, c i • 𝟙 (𝟙_ D.carrier) = s ≫ A.atUnit i at hc
  refine ⟨∑ i, c i • A.L i,?_,?_⟩
  · intro t Y
    let E : Module.End k (points R) →ₗ[k] (R.obj Y ⟶ 𝟙_ D.carrier) :=
      { toFun := fun L => (L t).val Y
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    change _ = _ ≫ E _
    simp only [onPart,dot,Preadditive.comp_sum,Category.assoc,← comp_whiskerRight_assoc,
      ← hc,MonoidalLinear.smul_whiskerRight,id_whiskerRight,Linear.smul_comp,Category.id_comp,
      map_sum,map_smul,Linear.comp_smul]
    rfl
  simp only [Preadditive.comp_sum,Linear.comp_smul,← hc,map_sum,map_smul,Finset.sum_smul,
    smul_eq_mul,smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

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

variable {R} (A A' : Series R P) (l : Module.Dual k (Module.End k (points R)))

lemma Series.agree (h : ∀ t Y, A.run t Y = A'.run t Y) : A.read l = A'.read l := by
  have he (t : points R) (Y : B) : A.onPart t Y = A'.onPart t Y := by
    have := (tensorRightAdjunction (R.obj Y) ((R.obj Y)ᘁ)).isLeftAdjoint
    have : Epi ((topPart P).p ▷ R.obj Y) :=
      inferInstanceAs (Epi ((tensorRight (R.obj Y)).map (topPart P).p))
    apply (cancel_epi ((topPart P).p ▷ R.obj Y)).mp
    rw [A.lift_run,A'.lift_run,h]
  have hs (s : 𝟙_ D.carrier ⟶ (topPart P).U) :
      s ≫ (∑ i, l (A.L i) • A.atUnit i) = s ≫ (∑ j, l (A'.L j) • A'.atUnit j) := by
    obtain ⟨M,hM,hm⟩ := A.coeff l s
    obtain ⟨N,hN,hn⟩ := A'.coeff l s
    have eq : M = N := by
      apply LinearMap.ext
      intro t
      apply Subtype.ext
      funext Y
      apply (cancel_epi (λ_ (R.obj Y)).hom).mp
      rw [← hM,← hN,he]
    rw [hm,hn,eq]
  have hg : (∑ i, l (A.L i) • A.atUnit i) = (∑ j, l (A'.L j) • A'.atUnit j) := by
    rw [← Category.id_comp (∑ i, l (A.L i) • A.atUnit i),
        ← Category.id_comp (∑ j, l (A'.L j) • A'.atUnit j),← (topPart P).total]
    simp only [Preadditive.sum_comp,Category.assoc,hs]
  have ht := congrArg ((topPart P).p ≫ ·) hg
  simpa only [Preadditive.comp_sum,Linear.comp_smul,atUnit_p,read] using ht

def Series.pre (f : Q ⟶ P) : Series R Q := ⟨A.I,A.fin,fun i => f ≫ A.f i,A.L,A.good⟩

lemma Series.pre_read (f : Q ⟶ P) : (A.pre f).read l = f ≫ A.read l := by
  simp only [read,pre,Preadditive.comp_sum,Linear.comp_smul]
  rfl

lemma Series.pre_run (f : Q ⟶ P) (t : points R) (Y : B) :
    (A.pre f).run t Y = f ▷ R.obj Y ≫ A.run t Y := by
  simp only [run,pre,dot,Preadditive.comp_sum,comp_whiskerRight,Category.assoc]
  rfl

variable (C : Series R Q)

def Series.times : Series R (P ⊗ Q) :=
  { I := A.I × C.I
    fin := inferInstance
    f := fun i => fold (A.f i.1) (C.f i.2)
    L := fun i => C.L i.2 * A.L i.1
    good := by
      rintro ⟨i,j⟩
      obtain ⟨a,v,hv,h⟩ := A.good i
      obtain ⟨b,w,hw,g⟩ := C.good j
      exact ⟨prod a b,fold v w,inferInstance,h.times g⟩ }

lemma Series.times_run (t : points R) (Y : B) :
    (A.times C).run t Y = ∑ i, dot (A.f i) Q ▷ R.obj Y ≫ C.run (A.L i t) Y := by
  unfold run times
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [Preadditive.comp_sum,fold,dot,comp_whiskerRight,Category.assoc]
  rfl

lemma Series.times_read (h : ∀ i j, l (C.L j * A.L i) = l (C.L j) * l (A.L i)) :
    (A.times C).read l = fold (A.read l) (C.read l) := by
  unfold read times
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [fold,dot,sum_whiskerRight,MonoidalLinear.smul_whiskerRight,
    Preadditive.sum_comp,Linear.smul_comp,Preadditive.comp_sum,Linear.comp_smul,
    Finset.smul_sum,smul_smul,h,mul_comm]
  exact Finset.sum_comm

lemma acts_unit (R : B ⥤ D.carrier) [R.Braided] :
    Acts (first R) (𝟙 _) (1 : Module.End k (points R)) := by
  intro t Z
  unfold row edge dot
  dsimp only [first]
  rw [← t.property.1 _ _ (λ_ Z).hom,← Category.assoc (μ R _ _),
    ← Category.assoc,← Functor.LaxMonoidal.left_unitality,id_whiskerRight,Category.id_comp]
  rfl

def origin (R : B ⥤ D.carrier) [R.Braided] : Series R (𝟙_ D.carrier) :=
  ⟨Unit,inferInstance,fun _ => 𝟙 _,fun _ => 1,fun _ => ⟨first R,𝟙 _,inferInstance,acts_unit R⟩⟩

lemma Series.unit (A : Series R (R.obj (𝟙_ B)))
    (h : ∀ t : points R, ∀ Y, μ R (𝟙_ B) Y ≫ t.val (𝟙_ B ⊗ Y) = A.run t Y)
    (hl : l 1 = 1) : ε R ≫ A.read l = 𝟙 _ := by
  rw [← pre_read]
  have he : (A.pre (ε R)).read l = (origin R).read l := by
    apply agree
    intro t Y
    rw [pre_run,← h]
    change row t (first R) Y = _
    rw [acts_unit R t Y]
    unfold run origin
    dsimp only
    simp
  rw [he]
  unfold read origin
  dsimp only
  simp [hl]

lemma Series.naturality (A : Series R (R.obj X)) (C : Series R (R.obj Y))
    (hx : ∀ t : points R, ∀ Z, μ R X Z ≫ t.val (X ⊗ Z) = A.run t Z)
    (hy : ∀ t : points R, ∀ Z, μ R Y Z ≫ t.val (Y ⊗ Z) = C.run t Z)
    (f : X ⟶ Y) : R.map f ≫ C.read l = A.read l := by
  rw [← pre_read]
  apply agree
  intro t Z
  rw [pre_run,← hx,← hy,μ_natural_left_assoc,t.property.1]

lemma Series.monoidal (A : Series R (R.obj X)) (C : Series R (R.obj Y))
    (E : Series R (R.obj (X ⊗ Y)))
    (hx : ∀ t : points R, ∀ Z, μ R X Z ≫ t.val (X ⊗ Z) = A.run t Z)
    (hy : ∀ t : points R, ∀ Z, μ R Y Z ≫ t.val (Y ⊗ Z) = C.run t Z)
    (hxy : ∀ t : points R, ∀ Z, μ R (X ⊗ Y) Z ≫ t.val ((X ⊗ Y) ⊗ Z) = E.run t Z)
    (h : ∀ i j, l (C.L j * A.L i) = l (C.L j) * l (A.L i)) :
    μ R X Y ≫ E.read l = fold (A.read l) (C.read l) := by
  rw [← pre_read,← A.times_read l C h]
  apply agree
  intro t Z
  rw [pre_run,← hxy,← t.property.1 _ _ (α_ X Y Z).hom,
    Functor.LaxMonoidal.associativity_assoc,hx,times_run]
  unfold run
  rw [Preadditive.comp_sum,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dot_nat_assoc,dot_assoc_assoc,hy]
  rfl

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

lemma commutative : (generators R).Pairwise Commute := by
  rintro L ⟨a,v,hv,h⟩ M ⟨b,w,hw,g⟩ _
  exact h.commute g

set_option maxHeartbeats 800000 in
lemma choose_form [IsAlgClosed k] {E : Type (u+1)} [Ring E] [Algebra k E] [Nontrivial E]
    (g : Set E) (h : g.Pairwise Commute) (S : Set E) (hs : S.Finite) (hg : S ⊆ g) :
    ∃ l : Module.Dual k E, l 1 = 1 ∧
      ∀ a ∈ S, ∀ b ∈ S, l (a * b) = l a * l b := by
  classical
  let T := Algebra.adjoin k g
  have : IsMulCommutative T := Algebra.isMulCommutative_adjoin k (by
    intro x hx y hy
    by_cases e : x = y
    · rw [e]
    exact (h hx hy e).eq)
  let _ : CommRing T := { Subalgebra.toRing T with mul_comm := fun x y => mul_comm' x y }
  have hf := hs.preimage (f := fun x : T => x.val) Subtype.val_injective.injOn
  obtain ⟨m,h1,hm⟩ := Coefficients.finite_character k hf.toFinset
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (p := T.toSubmodule) m
  have he (x : T) : l x.val = m x := LinearMap.congr_fun hl x
  refine ⟨l,(he 1).trans h1,?_⟩
  intro a ha b hb
  let x : T := ⟨a,Algebra.subset_adjoin (hg ha)⟩
  let y : T := ⟨b,Algebra.subset_adjoin (hg hb)⟩
  exact (he (x * y)).trans ((hm x (hf.mem_toFinset.mpr ha) y (hf.mem_toFinset.mpr hb)).trans
    (congrArg₂ (· * ·) (he x).symm (he y).symm))

lemma character [IsAlgClosed k] (p : points R) (hp : ε R ≫ p.val (𝟙_ B) = 𝟙 _)
    (S : Set B) (hs : S.Finite) (A : ∀ X, Series R (R.obj X)) :
    ∃ l : Module.Dual k (Module.End k (points R)), l 1 = 1 ∧
      ∀ X ∈ S, ∀ Y ∈ S, ∀ (i : (A X).I) (j : (A Y).I),
        l ((A Y).L j * (A X).L i) = l ((A Y).L j) * l ((A X).L i) := by
  classical
  have pn : p ≠ 0 := by
    rintro rfl
    exact nonzero_unit D (IsZero.of_mono_eq_zero (𝟙 _) (by
      rw [← hp]; rw [Submodule.coe_zero, Pi.zero_apply, comp_zero]))
  have : Nontrivial (points R) := ⟨p,0,pn⟩
  have hf := hs.biUnion (fun X _ => Set.finite_range (A X).L)
  obtain ⟨l,h1,hl⟩ := choose_form (k := k) (generators R) commutative _ hf (by
    intro a ha
    obtain ⟨X,_,⟨j,rfl⟩⟩ := Set.mem_iUnion₂.mp ha
    exact (A X).good j)
  exact ⟨l,h1,fun X hx Y hy i j => hl _ (Set.mem_iUnion₂.mpr ⟨Y,hy,j,rfl⟩) _
    (Set.mem_iUnion₂.mpr ⟨X,hx,i,rfl⟩)⟩

/-- Natural on all arrows, multiplicative at a prescribed finite family of objects. -/
theorem finite_monoidal [IsAlgClosed k] (hn : Nilpotence.MN D) (hp : FinitePoint R)
    (S : Set B) (hs : S.Finite) :
    ∃ t : ∀ X, R.obj X ⟶ 𝟙_ D.carrier,
      (∀ X Y (f : X ⟶ Y), R.map f ≫ t Y = t X) ∧ ε R ≫ t (𝟙_ B) = 𝟙 _ ∧
      ∀ X ∈ S, ∀ Y ∈ S, μ R X Y ≫ t (X ⊗ Y) = (t X ⊗ₘ t Y) ≫ (λ_ _).hom := by
  obtain ⟨p,hp⟩ := global_point hn hp
  choose A hA using expand R
  obtain ⟨l,hl,hl'⟩ := character p hp S hs A
  refine ⟨fun X => (A X).read l,fun X Y f =>
    Series.naturality l _ _ (hA X) (hA Y) f,Series.unit l _ (hA _) hl,?_⟩
  intro X hx Y hy
  rw [Series.monoidal l _ _ _ (hA X) (hA Y) (hA _) (hl' X hx Y hy),fold_eq]

end
end OMA.S_arxiv_2306_09745.ConeTests

#print axioms OMA.S_arxiv_2306_09745.ConeTests.finite_monoidal
