import P25
open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter

namespace OMA.S_arxiv_2306_09745.Ascent

universe u
noncomputable section

variable {k : Type u} [Field k] {A B C : PretannakianCat k}

def composite (F : TensorFunctor A B) (G : TensorFunctor B C) : TensorFunctor A C :=
  { functor := F.functor ⋙ G.functor }

theorem sub_comp (F : TensorFunctor A B) (G : TensorFunctor B C) (H : TensorFunctor A C)
    (e : F.functor ⋙ G.functor ≅ H.functor) (h : F.IsSurjective)
    (Y : B.carrier) : Images.part H (G.functor.obj Y) := by
  obtain ⟨X,Z,i,p,hi,hp⟩ := h Y
  exact ⟨X,_,G.functor.map i ≫ e.hom.app X,G.functor.map p,by infer_instance,by infer_instance⟩

theorem surj_comp (F : TensorFunctor A B) (G : TensorFunctor B C)
    (h : F.IsSurjective) (g : G.IsSurjective) : (composite F G).IsSurjective := by
  intro Y
  obtain ⟨X,Z,i,p,hi,hp⟩ := g Y
  have ht := sub_comp F G (composite F G) (Iso.refl _) h X
  exact (Images.part (composite F G)).prop_of_epi p
    ((Images.part (composite F G)).prop_of_mono i ht)

end
end OMA.S_arxiv_2306_09745.Ascent

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Ascent
universe u v w z
noncomputable section

variable {k : Type u} [Field k] {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

structure Diagram (k : Type u) [Field k] (I : Type v) [LinearOrder I] where
  D : I → PretannakianCat k
  F : ∀ {i j : I}, i < j → TensorFunctor (D i) (D j)
  link : ∀ {i j l : I} (h : i < j) (g : j < l),
    (F h).functor ⋙ (F g).functor ≅ (F (h.trans g)).functor
  mon : ∀ {i j l : I} (h : i < j) (g : j < l), NatTrans.IsMonoidal (link h g).hom
  assoc : ∀ {i j l m : I} (h : i < j) (g : j < l) (p : l < m) (X : (D i).carrier),
    (F p).functor.map ((link h g).hom.app X) ≫ (link (h.trans g) p).hom.app X =
      (link g p).hom.app ((F h).functor.obj X) ≫ (link h (g.trans p)).hom.app X
  growth : ∀ i, ModerateGrowth (D i)

attribute [instance] Diagram.mon

structure Apex (S : Diagram k I) where
  V : PretannakianCat k
  hg : ModerateGrowth V
  L : ∀ i, TensorFunctor (S.D i) V
  iso : ∀ {i j : I} (h : i < j), (S.F h).functor ⋙ (L j).functor ≅ (L i).functor
  mon : ∀ {i j : I} (h : i < j), NatTrans.IsMonoidal (iso h).hom
  assoc : ∀ {i j l : I} (h : i < j) (g : j < l) (X : (S.D i).carrier),
    (L l).functor.map ((S.link h g).hom.app X) ≫ (iso (h.trans g)).hom.app X =
      (iso g).hom.app ((S.F h).functor.obj X) ≫ (iso h).hom.app X

attribute [instance] Apex.mon

def Covers {S : Diagram k I} (A : Apex S) : Prop :=
  ∀ X : A.V.carrier, ∃ i Y, Nonempty ((A.L i).functor.obj Y ≅ X)

def changeIndex (S : Diagram k I) (e : J ≃o I) : Diagram k J where
  D j := S.D (e j)
  F h := S.F (e.strictMono h)
  link h g := S.link (e.strictMono h) (e.strictMono g)
  mon _h _g := S.mon _ _
  assoc h g p := S.assoc (e.strictMono h) (e.strictMono g) (e.strictMono p)
  growth _ := S.growth _

def changeApex {S : Diagram k I} (A : Apex S) (e : J ≃o I) : Apex (changeIndex S e) where
  V := A.V
  hg := A.hg
  L j := A.L (e j)
  iso h := A.iso (e.strictMono h)
  mon _h := A.mon _
  assoc h g := A.assoc (e.strictMono h) (e.strictMono g)

lemma undo (S : Diagram k I) (e : J ≃o I) :
    changeIndex (changeIndex S e) e.symm = S := by
  have he : e.symm.trans e = OrderIso.refl I := by ext; simp
  change changeIndex S (e.symm.trans e) = S
  rw [he]
  rfl

lemma go_back (S : Diagram k I) (e : J ≃o I)
    (h : ∃ A : Apex (changeIndex S e), Covers A) : ∃ A : Apex S, Covers A := by
  rw [← undo S e]
  obtain ⟨A,ha⟩ := h
  refine ⟨changeApex A e.symm,?_⟩
  intro X
  obtain ⟨j,Y,p⟩ := ha X
  obtain ⟨i,rfl⟩ := e.symm.surjective j
  exact ⟨i,Y,p⟩

theorem with_limit {I : Type u} [LinearOrder I] [NoMaxOrder I] [Nonempty I]
    (S : Diagram k I) : ∃ A : Apex S, Covers A := by
  let T : Towers.System k I := ⟨S.D,S.F,S.link,S.mon,S.assoc⟩
  let A : Apex S := {
    V := Towers.limit T S.growth
    hg := Towers.moderate_limit T S.growth
    L := Towers.leg T S.growth
    iso := Towers.transition T
    mon := Towers.transition_mon T
    assoc := Towers.transition_assoc T }
  refine ⟨A,fun X => ?_⟩
  obtain ⟨i,hi⟩ := (Towers.cofinal (S := T) X).exists
  exact ⟨i,Towers.Thread.obj X i,hi⟩

end
end OMA.S_arxiv_2306_09745.Ascent

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Ascent
universe u v w z
noncomputable section

variable {k : Type u} [Field k] {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

open CategoryTheory.Functor

variable (S : Diagram k I) {T : PretannakianCat k} {p : I}

def legAt (top : ∀ i, i ≤ p) (U : TensorFunctor (S.D p) T) (i : I) :
    TensorFunctor (S.D i) T :=
  if h : i < p then { functor := (S.F h).functor ⋙ U.functor }
  else (le_antisymm (top i) (le_of_not_gt h)).symm ▸ U

theorem leg_top (top : ∀ i, i ≤ p) (U : TensorFunctor (S.D p) T) :
    legAt S top U p = U := by simp [legAt]

def align {A B : PretannakianCat k} {P Q : TensorFunctor A B} (h : P = Q) :
    P.functor ≅ Q.functor := eqToIso (congrArg TensorFunctor.functor h)

instance align_mon {A B : PretannakianCat k} {P Q : TensorFunctor A B} (h : P = Q) :
    NatTrans.IsMonoidal (align h).hom := by
  subst Q
  simp only [align,congrArg,eqToIso_refl,Iso.refl_hom]
  infer_instance

variable (top : ∀ i, i ≤ p) (U : TensorFunctor (S.D p) T) {i j l : I}

def coincide (h : i < p) : (S.F h).functor ⋙ U.functor ≅ (legAt S top U i).functor :=
  align (P := { functor := (S.F h).functor ⋙ U.functor }) (by
    unfold legAt
    rw [dif_pos h])

instance agree_mon (h : i < p) : NatTrans.IsMonoidal (coincide S top U h).hom := by
  unfold coincide
  apply align_mon

def byTop (h : i < j) : (S.F h).functor ⋙ (legAt S top U j).functor ≅
    (legAt S top U i).functor := by
  by_cases g : j < p
  · exact isoWhiskerLeft (S.F h).functor (coincide S top U g).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (S.link h g) U.functor ≪≫
        coincide S top U (h.trans g)
  have hj : j = p := le_antisymm (top j) (le_of_not_gt g)
  subst j
  exact isoWhiskerLeft (S.F h).functor (align (leg_top S top U)) ≪≫ coincide S top U h

instance byTop_mon (h : i < j) : NatTrans.IsMonoidal (byTop S top U h).hom := by
  by_cases g : j < p
  · simp only [byTop,dif_pos g,Iso.trans_hom,Iso.symm_hom,isoWhiskerLeft_hom,
      isoWhiskerRight_hom]
    infer_instance
  have hj : j = p := le_antisymm (top j) (le_of_not_gt g)
  subst j
  simp only [byTop,dif_neg g,Iso.trans_hom,isoWhiskerLeft_hom]
  infer_instance


lemma at_terminal (h : i < p) (X : (S.D i).carrier) :
    (byTop S top U h).hom.app X =
      (align (leg_top S top U)).hom.app ((S.F h).functor.obj X) ≫
        (coincide S top U h).hom.app X := by
  simp only [byTop,dif_neg (lt_irrefl _),Iso.trans_hom,isoWhiskerLeft_hom,
    NatTrans.comp_app,whiskerLeft_app]

lemma below_terminal (h : i < j) (g : j < p) (X : (S.D i).carrier) :
    (byTop S top U h).hom.app X =
      (coincide S top U g).inv.app ((S.F h).functor.obj X) ≫
        U.functor.map ((S.link h g).hom.app X) ≫ (coincide S top U (h.trans g)).hom.app X := by
  simp only [byTop,dif_pos g,Iso.trans_hom,Iso.symm_hom,isoWhiskerLeft_hom,
    isoWhiskerRight_hom,NatTrans.comp_app,whiskerLeft_app,whiskerRight_app,
    Functor.associator_inv_app,Category.id_comp]

lemma byTop_assoc (h : i < j) (g : j < l) (X : (S.D i).carrier) :
    (legAt S top U l).functor.map ((S.link h g).hom.app X) ≫
      (byTop S top U (h.trans g)).hom.app X =
        (byTop S top U g).hom.app ((S.F h).functor.obj X) ≫ (byTop S top U h).hom.app X := by
  by_cases q : l < p
  · have he := (coincide S top U q).inv.naturality ((S.link h g).hom.app X)
    simp only [Functor.comp_map] at he
    rw [below_terminal S top U _ q,below_terminal S top U g q,
      below_terminal S top U h (g.trans q),← Category.assoc,he]
    simp only [Category.assoc,Iso.hom_inv_id_app_assoc]
    rw [← Functor.map_comp_assoc _ ((S.F q).functor.map ((S.link h g).hom.app X)),
      S.assoc,Functor.map_comp,Category.assoc]
    rfl
  have hl : l = p := le_antisymm (top l) (le_of_not_gt q)
  subst l
  have he := (align (leg_top S top U)).hom.naturality ((S.link h g).hom.app X)
  rw [at_terminal S top U,at_terminal S top U,below_terminal S top U h g,
    ← Category.assoc,he]
  simp only [Category.assoc,Iso.hom_inv_id_app_assoc,Functor.comp_obj]

def at_successor (hg : ModerateGrowth T) : Apex S where
  V := T
  hg := hg
  L := legAt S top U
  iso := byTop S top U
  mon := byTop_mon S top U
  assoc := byTop_assoc S top U

def Proper {S : Diagram k I} (A : Apex S) : Prop :=
  (∀ p, (∀ i, i ≤ p) → ¬ (A.L p).IsInjective) ∧
    (Nonempty I → NoMaxOrder I → Covers A)

def Above (C : PretannakianCat k) (T : PretannakianCat k) : Prop :=
  ∃ F : TensorFunctor C T, F.IsSurjective

variable {S} {top} {U} (C : PretannakianCat k)

lemma covers_onto {A : Apex S} (hf : ∀ {i j : I} (u : i < j), (S.F u).IsSurjective)
    (h : Covers A) (i : I) : (A.L i).IsSurjective := by
  intro X
  obtain ⟨j,Y,⟨e⟩⟩ := h X
  apply (Images.part (A.L i)).prop_of_iso e
  rcases lt_trichotomy i j with g|g|g
  · exact sub_comp (S.F g) (A.L j) (A.L i) (A.iso g) (hf g) Y
  · subst j
    exact Images.source _ _
  exact (Images.part (A.L i)).prop_of_iso ((A.iso g).app Y) (Images.source _ _)

theorem cone_step (hc : ModerateGrowth C) (hn : ∀ T, ModerateGrowth T → Above C T → ¬ Incompressible T)
    {a : Ordinal.{u}} (S : Diagram k (Set.Iio a)) (h : ∀ i, Above C (S.D i))
    (hf : ∀ {i j} (u : i < j), (S.F u).IsSurjective) :
    ∃ A : Apex S, Above C A.V ∧ Proper A ∧ ∀ i, (A.L i).IsSurjective := by
  classical
  by_cases hi : Nonempty (Set.Iio a)
  · by_cases ht : ∃ p : Set.Iio a, ∀ i, i ≤ p
    · obtain ⟨p,hp⟩ := ht
      obtain ⟨T,U,hg,hs,hu⟩ := Images.successor (S.growth p) (hn _ (S.growth p) (h p))
      obtain ⟨G,hG⟩ := h p
      let R : TensorFunctor C T := { functor := G.functor ⋙ U.functor }
      refine ⟨at_successor S hp U hg,⟨R,surj_comp G U hG hs⟩,⟨?_,?_⟩,?_⟩
      · intro q hq
        have : q = p := le_antisymm (hp _) (hq _)
        subst q
        change ¬ (legAt S hp U p).IsInjective
        rw [leg_top]
        exact hu
      · intro _ hmax
        obtain ⟨j,hj⟩ := exists_gt p
        exact (hj.not_ge (hp j)).elim
      intro i
      change (legAt S hp U i).IsSurjective
      by_cases hlt : i < p
      · simp only [legAt,dif_pos hlt]
        exact surj_comp (S.F hlt) U (hf hlt) hs
      obtain rfl := le_antisymm (hp i) (le_of_not_gt hlt)
      rw [leg_top]
      exact hs
    have nm : NoMaxOrder (Set.Iio a) := ⟨fun i => by
      by_contra! hg
      exact ht ⟨i,hg⟩⟩
    let e := (Ordinal.ToType.mk (o := a)).symm
    let _ : Nonempty a.ToType := hi.map e.symm
    let _ : NoMaxOrder a.ToType := ⟨fun i => by
      obtain ⟨j,hj⟩ := exists_gt (e i)
      exact ⟨e.symm j,by simpa using e.symm.strictMono hj⟩⟩
    obtain ⟨A,ha⟩ := go_back S e (with_limit (changeIndex S e))
    obtain ⟨i⟩ := hi
    obtain ⟨G,hG⟩ := h i
    have hl : ∀ j, (A.L j).IsSurjective := covers_onto hf ha
    exact ⟨A,⟨composite G (A.L i),surj_comp G (A.L i) hG (hl i)⟩,
      ⟨fun p hp => (ht ⟨p,hp⟩).elim,fun _ _ => ha⟩,hl⟩
  let A : Apex S := {
    V := C
    hg := hc
    L := fun i => (hi ⟨i⟩).elim
    iso := fun {i} => (hi ⟨i⟩).elim
    mon := fun {i} => (hi ⟨i⟩).elim
    assoc := fun {i} => (hi ⟨i⟩).elim }
  let idC : TensorFunctor C C := { functor := 𝟭 C.carrier }
  exact ⟨A,⟨idC,fun Y => Images.source idC Y⟩,
    ⟨fun i => (hi ⟨i⟩).elim,fun h => (hi h).elim⟩,fun i => (hi ⟨i⟩).elim⟩

end
end OMA.S_arxiv_2306_09745.Ascent
open OMA.S_arxiv_2306_09745
#print axioms Ascent.cone_step
