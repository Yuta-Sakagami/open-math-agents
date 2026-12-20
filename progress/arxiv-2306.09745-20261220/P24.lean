import P23

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable [NoMaxOrder I] [Nonempty I]

theorem cofinal (X : Thread S) :
    ∀ᶠ i in atTop, Nonempty ((incl S i).obj (X.obj i) ≅ X) := by
  filter_upwards [X.ok] with i hi
  let a : ∀ j, i < j → ((stage S i j).obj (X.obj i) ⟶ X.obj j) :=
    fun _ h => (fibre S h).e.hom.app _ ≫ X.tr h
  have ha : Compatible (X := incObj S i (X.obj i)) (Y := X) i a := by
    intro j l h g
    rw [incTr S h]
    simp only [a,incObj,pass,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom,
      NatTrans.comp_app,Functor.whiskerRight_app,Functor.map_comp,Category.assoc,
      Iso.inv_hom_id_app_assoc,hi.2 j l h g]
  refine ⟨eventualIso i a ha ?_⟩
  intro j h
  have := hi.1 j h
  change IsIso ((fibre S h).e.hom.app (X.obj i) ≫ X.tr h)
  infer_instance

theorem small (S : System k I) : EssentiallySmall.{u} (Thread S) := by
  let _ (i : I) : EssentiallySmall.{u} (S.D i).carrier := (S.D i).isPretannakian.essentiallySmall
  let T := Σ i : I, SmallModel.{u} (S.D i).carrier
  let e (i : I) := equivSmallModel.{u} (S.D i).carrier
  let v (t : T) := (incl S t.1).obj ((e t.1).inverse.obj t.2)
  apply (essentiallySmall_iff _).mpr
  refine ⟨small_of_surjective (f := fun t => toSkeleton (v t)) ?_,inferInstance⟩
  intro s
  let X := (fromSkeleton (Thread S)).obj s
  obtain ⟨i,⟨p⟩⟩ := (cofinal X).exists
  exact ⟨⟨i,(e i).functor.obj (X.obj i)⟩,toSkeleton_eq_iff.mpr
    ⟨(incl S i).mapIso ((e i).unitIso.app _).symm ≪≫ p⟩⟩

theorem hasDual (X : Thread S) : Nonempty (HasRightDual X) := by
  obtain ⟨i,⟨p⟩⟩ := (cofinal X).exists
  let _ := Nilpotence.imagePair (incl S i) (X.obj i)
  exact ⟨{ rightDual := (incl S i).obj ((X.obj i)ᘁ), exact := exactPairingCongrLeft p.symm }⟩

instance rigid (S : System k I) : RightRigidCategory (Thread S) :=
  { rightDual := fun X => (hasDual X).some }

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable [NoMaxOrder I] [Nonempty I]

omit [Nonempty I] in
lemma nonzero_tail (f : X ⟶ Y) (h : f ≠ 0) : ∀ᶠ i in atTop, ev f i ≠ 0 := by
  filter_upwards [ev_event f,X.ok] with i he hi
  intro e
  apply h
  apply ext
  filter_upwards [eventually_gt_atTop i,At.zero X Y] with j g hz
  have := hi.1 _ g
  apply (cancel_epi (X.tr g)).mp
  rw [← he j g,e,Functor.map_zero,zero_comp,hz,comp_zero]

theorem bound_of_tail (X : Thread S) (n : ℕ∞)
    (h : ∀ᶠ i in atTop, Order.height (⊤ : Subobject (X.obj i)) ≤ n) :
    Order.height (⊤ : Subobject X) ≤ n := by
  apply Order.height_le_iff.mpr
  intro p _
  obtain ⟨A,B,v,q,d,o⟩ := chain_tests X p
  have hd : ∀ᶠ i in atTop, ∀ t, ev (v t) i ≫ ev (q t) i ≠ 0 := by
    apply eventually_all.mpr
    intro t
    filter_upwards [nonzero_tail _ (d t),at_comp (v t) (q t)] with i hi hc
    rwa [← hc]
  have ho : ∀ᶠ i in atTop, ∀ t u, t < u → ev (v t) i ≫ ev (q u) i = 0 := by
    apply eventually_all.mpr
    intro t
    apply eventually_all.mpr
    intro u
    by_cases htu : t < u
    · exact (ev_zero (o t u htu)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ hh => (htu hh).elim
  obtain ⟨i,hi,di,oi⟩ := (h.and (hd.and ho)).exists
  exact (test_length (fun t => ev (v t) i) (fun t => ev (q t) i) di oi).trans hi

open Schur Regularity

theorem degree_bound {C : PretannakianCat k} (X : C.carrier) {n : ℕ}
    (h : ¬ LinearIndependent k (action C X (n := n+1))) :
    Order.height (⊤ : Subobject X) ≤ (n : ℕ∞) := by
  have : Simple ((𝟭 C.carrier).obj (𝟙_ C.carrier)) := simple_unit C
  have : ∀ X : C.carrier, PreservesFiniteColimits (tensorRight X) := fun X => by
    have := (tensorRightAdjunction X (Xᘁ)).isLeftAdjoint
    infer_instance
  refine bound_at (C := C) (Y := X) (𝟭 C.carrier) ?_ ?_ h
  · intro V t ht
    exact epi_of_nonzero_to_simple ht
  intro A B p hp
  exact (Category.id_comp p).symm.trans (hp A (𝟙 A))

theorem finite_length (hg : ∀ i, ModerateGrowth (S.D i)) (X : Thread S) :
    IsArtinianObject X ∧ IsNoetherianObject X := by
  obtain ⟨i,hi⟩ := X.ok.exists
  obtain ⟨n,hn⟩ := relation_of_growth (S.D i) (X.obj i) (hg i)
  apply FreeTests.Quotients.chain_conditions X n
  apply bound_of_tail
  filter_upwards [eventually_gt_atTop i] with j h
  have := hi.1 j h
  exact degree_bound (X.obj j) (relation_through (C := S.D j) (X := X.obj j)
    (𝟭 (S.D j).carrier) (S.F h).functor (inv (X.tr h)) hn)

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable [NoMaxOrder I] [Nonempty I]

omit [Nonempty I] in
theorem coincide {f g : X ⟶ Y} {a b : Family X Y} (ha : At f a) (hb : At g b)
    (h : ∃ i, a i = b i ∧ (∀ j (p : i < j), IsIso (X.tr p)) ∧
      (∀ j (p : i < j), (S.F p).functor.map (a i) ≫ Y.tr p = X.tr p ≫ a j) ∧
      (∀ j (p : i < j), (S.F p).functor.map (b i) ≫ Y.tr p = X.tr p ≫ b j)) :
    f = g := by
  obtain ⟨i,hi,hx,u,v⟩ := h
  apply ext
  filter_upwards [ha,hb,eventually_gt_atTop i] with j hj hq p
  have := hx j p
  apply (cancel_epi (X.tr p)).mp
  rw [hj,hq,← u j p,hi,v]

theorem unit_end (S : System k I) :
    Function.Bijective (fun c : k => c • 𝟙 (𝟙_ (Thread S))) := by
  let X := unitThread S
  constructor
  · intro c d e
    obtain ⟨i,hc,hd⟩ := (Eventually.and ((At.ident X).smul c) ((At.ident X).smul d)).exists
    exact (S.D i).isPretannakian.endUnit_bijective.1
      (hc.symm.trans ((congrArg (fun t : X ⟶ X => ev t i) e).trans hd))
  intro f
  obtain ⟨i,hi⟩ := (ev_event f).exists
  obtain ⟨c,hc⟩ := (S.D i).isPretannakian.endUnit_bijective.2 (ev f i)
  refine ⟨c,coincide ((At.ident X).smul c) (of_ev f) ⟨i,hc,?_,?_,hi⟩⟩
  · intro j p
    change IsIso (η (S.F p).functor)
    infer_instance
  intro j p
  change (S.F p).functor.map (c • 𝟙 (𝟙_ (S.D i).carrier)) ≫ η (S.F p).functor =
    η (S.F p).functor ≫ (c • 𝟙 (𝟙_ (S.D j).carrier))
  simp

def limit (S : System k I) (h : ∀ i, ModerateGrowth (S.D i)) : PretannakianCat k where
  carrier := Thread S
  isPretannakian :=
    { essentiallySmall := small S
      endUnit_bijective := unit_end S
      finiteLength := finite_length h }

def leg (S : System k I) (h : ∀ i, ModerateGrowth (S.D i)) (i : I) :
    TensorFunctor (S.D i) (limit S h) where
  functor := incl S i
  braided := inc_braid S i
  additive := inc_add S i
  linear := inc_lin S i
  preservesFiniteLimits := inc_lim S i
  preservesFiniteColimits := inc_colim S i

theorem moderate_limit (S : System k I) (h : ∀ i, ModerateGrowth (S.D i)) :
    ModerateGrowth (limit S h) := by
  apply (Schur.moderate_iff_relation (limit S h)).mpr
  intro X
  obtain ⟨i,⟨e⟩⟩ := (cofinal (S := S) X).exists
  let G := leg S h i
  obtain ⟨n,hn⟩ := Schur.relation_of_growth (S.D i) (Thread.obj X i) (h i)
  let j : X ≅ G.functor.obj (Thread.obj X i) := e.symm
  exact ⟨n,Regularity.relation_through (C := limit S h) (X := X) (𝟭 (limit S h).carrier)
    G.functor j.hom hn⟩

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

open CategoryTheory.Functor

variable {i j l m : I} (S : System k I)

def via (h : i < j) (g : j < l) :
    (S.F h).functor ⋙ stage S j l ≅ stage S i l :=
  isoWhiskerLeft (S.F h).functor (fibre S g).e ≪≫ S.link h g ≪≫ (fibre S (h.trans g)).e.symm

lemma via_mon (h : i < j) (g : j < l) :
    letI := (fibre S g).braided
    letI := (fibre S (h.trans g)).braided
    NatTrans.IsMonoidal (via S h g).hom := by
  let _ := (fibre S g).braided
  let _ := (fibre S (h.trans g)).braided
  let _ := (fibre S g).mon
  let _ := (fibre S (h.trans g)).mon
  unfold via
  simp only [Iso.trans_hom,Iso.symm_hom,isoWhiskerLeft_hom]
  infer_instance

variable [NoMaxOrder I] [Nonempty I]

omit [Nonempty I] in
lemma via_event (h : i < j) (X : (S.D i).carrier) :
    Compatible (X := incObj S j ((S.F h).functor.obj X)) (Y := incObj S i X) j
      (fun _ g => (via S h g).hom.app X) := by
  intro l m g p
  rw [incTr S (h.trans g),incTr S g]
  simp only [via,pass,incObj,Iso.trans_hom,Iso.symm_hom,isoWhiskerLeft_hom,
    isoWhiskerRight_hom,NatTrans.comp_app,whiskerLeft_app,whiskerRight_app,
    Functor.map_comp,Category.assoc,Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp_assoc _ ((fibre S (h.trans g)).e.inv.app X),Iso.inv_hom_id_app,
    (S.F p).functor.map_id,Category.id_comp,
    ← Category.assoc _ ((S.link (h.trans g) p).hom.app X),S.assoc,Category.assoc]

def viaIso (h : i < j) (X : (S.D i).carrier) :
    incObj S j ((S.F h).functor.obj X) ≅ incObj S i X :=
  eventualIso j _ (via_event S h X) (fun _ g => by
    change IsIso ((via S h g).hom.app X)
    infer_instance)

lemma via_ev (h : i < j) (X : (S.D i).carrier) :
    After j (viaIso S h X).hom (fun _ g => (via S h g).hom.app X) :=
  at_eventualIso _ _ _ _

def transition (h : i < j) : (S.F h).functor ⋙ incl S j ≅ incl S i :=
  NatIso.ofComponents (viaIso S h) (by
    intro X Y f
    exact (((at_incl S j ((S.F h).functor.map f)).after j).comp (via_ev S h Y)).eq
      ((via_ev S h X).comp ((at_incl S i f).after j)) (fun _ g => (via S h g).hom.naturality _))

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable {i j l m : I} (S : System k I) [NoMaxOrder I] [Nonempty I]

omit [NoMaxOrder I] [Nonempty I] in
lemma After.later {f : X ⟶ Y} {a : ∀ j, i < j → (X.obj j ⟶ Y.obj j)}
    (q : After i f a) (h : i < j) : After j f (fun l g => a l (h.trans g)) :=
  Eventually.mono q fun _ e g => e (h.trans g)

instance transition_mon (h : i < j) : NatTrans.IsMonoidal (transition S h).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε,Category.assoc]
    refine ((incU S j).comp (((at_incl S j (ε (S.F h).functor)).after j).comp
      (via_ev S h _))).eq ((incU S i).later h) ?_
    intro l g
    let _ := (fibre S g).braided
    let _ := (fibre S (h.trans g)).braided
    have he := (via_mon S h g).unit
    rw [Functor.LaxMonoidal.comp_ε,Category.assoc] at he
    exact he
  tensor X Y := by
    rw [Functor.LaxMonoidal.comp_μ,Category.assoc]
    refine ((incM S j _ _).comp (((at_incl S j (μ (S.F h).functor X Y)).after j).comp
      (via_ev S h _))).eq
      (((via_ev S h X).tensor (via_ev S h Y)).comp ((incM S i X Y).later h)) ?_
    intro l g
    let _ := (fibre S g).braided
    let _ := (fibre S (h.trans g)).braided
    have he := (via_mon S h g).tensor X Y
    rw [Functor.LaxMonoidal.comp_μ,Category.assoc] at he
    exact he

lemma transition_assoc (h : i < j) (g : j < l) (X : (S.D i).carrier) :
    (incl S l).map ((S.link h g).hom.app X) ≫ (transition S (h.trans g)).hom.app X =
      (transition S g).hom.app ((S.F h).functor.obj X) ≫ (transition S h).hom.app X := by
  refine (((at_incl S l ((S.link h g).hom.app X)).after l).comp
    (via_ev S (h.trans g) X)).eq
    ((via_ev S g _).comp ((via_ev S h X).later g)) ?_
  intro m p
  have he := (fibre S p).e.hom.naturality ((S.link h g).hom.app X)
  simp only [via,incl,incObj,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerLeft_hom,
    NatTrans.comp_app,Functor.whiskerLeft_app,Category.assoc,Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((stage S l m).map ((S.link h g).hom.app X)),he,Category.assoc,← Category.assoc _ ((S.link (h.trans g) p).hom.app X),
    S.assoc,Category.assoc]
  rfl

end
end OMA.S_arxiv_2306_09745.Towers

open OMA.S_arxiv_2306_09745
#print axioms Towers.moderate_limit
#print axioms Towers.transition_assoc
#print axioms Towers.transition_mon
