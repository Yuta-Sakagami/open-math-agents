import P22

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable {i j l m : I}

open scoped ZeroObject
open CategoryTheory.Functor

def stage (S : System k I) (i j : I) : (S.D i).carrier ⥤ (S.D j).carrier :=
  if h : i < j then (S.F h).functor else (Functor.const _).obj 0

structure Fibre (S : System k I) (h : i < j)
    (P : (S.D i).carrier ⥤ (S.D j).carrier) where
  [braided : P.Braided]
  [additive : P.Additive]
  [linear : P.Linear k]
  [limits : PreservesFiniteLimits P]
  [colimits : PreservesFiniteColimits P]
  e : P ≅ (S.F h).functor
  [mon : NatTrans.IsMonoidal e.hom]

def fibre (S : System k I) (h : i < j) : Fibre S h (stage S i j) := by
  unfold stage
  rw [dif_pos h]
  exact { e := Iso.refl _, mon := by simp only [Iso.refl_hom]; infer_instance }

def pass (S : System k I) (h : i < j) (g : j < l) :
    stage S i j ⋙ (S.F g).functor ≅ stage S i l :=
  isoWhiskerRight (fibre S h).e (S.F g).functor ≪≫ S.link h g ≪≫ (fibre S (h.trans g)).e.symm

lemma pass_mon (S : System k I) (h : i < j) (g : j < l) :
    let _ := (fibre S h).braided
    let _ := (fibre S (h.trans g)).braided
    NatTrans.IsMonoidal (pass S h g).hom := by
  let _ := (fibre S h).braided
  let _ := (fibre S (h.trans g)).braided
  let _ := (fibre S h).mon
  let _ := (fibre S (h.trans g)).mon
  unfold pass
  simp only [Iso.trans_hom,Iso.symm_hom,isoWhiskerRight_hom]
  infer_instance

lemma pass_assoc (S : System k I) (h : i < j) (g : j < l) (p : l < m)
    (X : (S.D i).carrier) :
    (S.F p).functor.map ((pass S h g).hom.app X) ≫ (pass S (h.trans g) p).hom.app X =
      (S.link g p).hom.app ((stage S i j).obj X) ≫ (pass S h (g.trans p)).hom.app X := by
  simp only [pass,Iso.trans_hom,Iso.symm_hom,isoWhiskerRight_hom,
    NatTrans.comp_app,whiskerRight_app,Functor.map_comp,Category.assoc]
  rw [← Functor.map_comp_assoc _ ((fibre S (h.trans g)).e.inv.app X),Iso.inv_hom_id_app,(S.F p).functor.map_id,Category.id_comp,
    ← Category.assoc _ ((S.link (h.trans g) p).hom.app X),S.assoc,Category.assoc]
  have he := (S.link g p).hom.naturality ((fibre S h).e.hom.app X)
  simp only [Functor.comp_map] at he
  rw [← Category.assoc,he,Category.assoc]

variable [NoMaxOrder I] {i j l m : I}

def incObj (S : System k I) (i : I) (X : (S.D i).carrier) : Thread S where
  obj j := (stage S i j).obj X
  tr {j l} g := if h : i < j then (pass S h g).hom.app X else 0
  ok := by
    filter_upwards [eventually_gt_atTop i] with j h
    constructor
    · intro l g
      rw [dif_pos h]
      infer_instance
    intro l m g p
    simp only [dif_pos h,dif_pos (h.trans g)]
    exact pass_assoc S h g p X

lemma incTr (S : System k I) (h : i < j) (g : j < l) (X : (S.D i).carrier) :
    (incObj S i X).tr g = (pass S h g).hom.app X := dif_pos h

lemma map_event (S : System k I) (i : I) {X Y : (S.D i).carrier} (f : X ⟶ Y) :
    Event (X := incObj S i X) (Y := incObj S i Y) (fun j => (stage S i j).map f) := by
  filter_upwards [eventually_gt_atTop i] with j h
  intro l g
  rw [incTr S h,incTr S h]
  exact (pass S h g).hom.naturality _

def incl (S : System k I) (i : I) : (S.D i).carrier ⥤ Thread S where
  obj := incObj S i
  map f := mk _ (map_event S i f)
  map_id X := (at_mk (map_event S i (𝟙 X))).eq (At.ident _) fun _ => (stage S i _).map_id _
  map_comp f g := (at_mk (map_event S i (f ≫ g))).eq
    ((at_mk (map_event S i f)).comp (at_mk (map_event S i g))) fun _ => (stage S i _).map_comp _ _

lemma at_incl (S : System k I) (i : I) {X Y : (S.D i).carrier} (f : X ⟶ Y) :
    At ((incl S i).map f) (fun j => (stage S i j).map f) := at_mk (map_event S i f)

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable [NoMaxOrder I] [Nonempty I] (S : System k I) (i : I)

instance inc_add : (incl S i).Additive where
  map_add {X Y} f g := by
    apply ext
    filter_upwards [at_incl S i (f+g),(at_incl S i f).add (at_incl S i g),
      eventually_gt_atTop i] with j h₁ h₂ h
    let _ := (fibre S h).additive
    exact h₁.trans (((stage S i j).map_add).trans h₂.symm)

instance inc_lin : (incl S i).Linear k where
  map_smul {X Y} f c := by
    apply ext
    filter_upwards [at_incl S i (c • f),(at_incl S i f).smul c,
      eventually_gt_atTop i] with j h₁ h₂ h
    let _ := (fibre S h).additive
    let _ := (fibre S h).linear
    exact h₁.trans (((stage S i j).map_smul c f).trans h₂.symm)

instance inc_lim : PreservesFiniteLimits (incl S i) := by
  let F := incl S i
  have H {X Y : (S.D i).carrier} (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) F := by
    have he : F.map (kernel.ι f) ≫ F.map f = 0 := by
      rw [← F.map_comp,kernel.condition,F.map_zero]
    apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
    refine (KernelFork.isLimitMapConeEquiv _ F).symm ?_
    refine (from_kernel _ _ he ?_).some
    filter_upwards [at_incl S i (kernel.ι f),at_incl S i f,eventually_gt_atTop i] with j h₁ h₂ h
    let _ := (fibre S h).additive
    let _ := (fibre S h).limits
    change ev ((incl S i).map (kernel.ι f)) j = _ at h₁
    dsimp only [F]
    rw [h₁,h₂]
    have hzero : (stage S i j).map (kernel.ι f) ≫ (stage S i j).map f = 0 := by
      rw [← Functor.map_comp,kernel.condition,Functor.map_zero]
    exact ⟨hzero,
      ⟨KernelFork.mapIsLimit _ (kernelIsKernel f) (stage S i j)⟩⟩
  exact CategoryTheory.Functor.preservesFiniteLimits_of_preservesKernels F

instance inc_colim : PreservesFiniteColimits (incl S i) := by
  let F := incl S i
  have H {X Y : (S.D i).carrier} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) F := by
    have he : F.map f ≫ F.map (cokernel.π f) = 0 := by
      rw [← F.map_comp,cokernel.condition,F.map_zero]
    apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
    refine (CokernelCofork.isColimitMapCoconeEquiv _ F).symm ?_
    refine (from_cokernel _ _ he ?_).some
    filter_upwards [at_incl S i (cokernel.π f),at_incl S i f,eventually_gt_atTop i] with j h₁ h₂ h
    let _ := (fibre S h).additive
    let _ := (fibre S h).colimits
    dsimp only [F]
    rw [h₁,h₂]
    have hzero : (stage S i j).map f ≫ (stage S i j).map (cokernel.π f) = 0 := by
      rw [← Functor.map_comp,cokernel.condition,Functor.map_zero]
    exact ⟨hzero,
      ⟨CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) (stage S i j)⟩⟩
  exact CategoryTheory.Functor.preservesFiniteColimits_of_preservesCokernels F

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable [NoMaxOrder I] [Nonempty I] {i : I}

omit [NoMaxOrder I] in
lemma isIso_of_event (f : X ⟶ Y) (h : ∀ᶠ j in atTop, IsIso (ev f j)) : IsIso f := by
  have := at_mono (f := f) (h.mono fun _ hi => by infer_instance)
  have := at_epi (f := f) (h.mono fun _ hi => by infer_instance)
  exact isIso_of_mono_of_epi f

def Compatible (i : I) (a : ∀ j : I, i < j → (X.obj j ⟶ Y.obj j)) : Prop :=
  ∀ j l (h : i < j) (g : j < l), (S.F g).functor.map (a j h) ≫ Y.tr g =
      X.tr g ≫ a l (h.trans g)

omit [Nonempty I] in
lemma compat_event {a : ∀ j : I, i < j → (X.obj j ⟶ Y.obj j)} (ha : Compatible i a) :
    Event (X := X) (Y := Y) (fun j => if h : i < j then a j h else 0) := by
  filter_upwards [eventually_gt_atTop i] with j h
  intro l g
  rw [dif_pos h,dif_pos (h.trans g),ha j l h g]

def realize (i : I) (a : ∀ j : I, i < j → (X.obj j ⟶ Y.obj j)) (ha : Compatible i a) : X ⟶ Y :=
  mk _ (compat_event ha)

omit [Nonempty I] in
lemma at_realize (i : I) (a : ∀ j : I, i < j → (X.obj j ⟶ Y.obj j)) (ha : Compatible i a) :
    ∀ᶠ j in atTop, ∀ h : i < j, ev (realize i a ha) j = a j h := by
  filter_upwards [at_mk (compat_event ha)] with j hj
  intro h
  exact hj.trans (dif_pos h)

def eventualIso (i : I) (a : ∀ j : I, i < j → (X.obj j ⟶ Y.obj j)) (ha : Compatible i a)
    (hi : ∀ j h, IsIso (a j h)) : X ≅ Y := by
  have : IsIso (realize i a ha) := by
    apply isIso_of_event
    filter_upwards [at_realize i a ha,eventually_gt_atTop i] with j he h
    rw [he h]
    exact hi j h
  exact asIso (realize i a ha)

lemma at_eventualIso (i : I) (a : ∀ j : I, i < j → (X.obj j ⟶ Y.obj j)) (ha : Compatible i a)
    (hi : ∀ j h, IsIso (a j h)) :
    ∀ᶠ j in atTop, ∀ h : i < j, ev (eventualIso i a ha hi).hom j = a j h :=
  at_realize i a ha

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable {i : I}

def After (i : I) (f : X ⟶ Y) (a : ∀ j, i < j → (X.obj j ⟶ Y.obj j)) : Prop :=
  ∀ᶠ j in atTop, ∀ h : i < j, ev f j = a j h

lemma At.after {f : X ⟶ Y} {a : Family X Y} (e : At f a) (i : I) :
    After i f (fun j _ => a j) := Eventually.mono e fun j hj _ => hj

lemma After.eq [NoMaxOrder I] {f g : X ⟶ Y} {a b : ∀ j, i < j → (X.obj j ⟶ Y.obj j)}
    (h : After i f a) (q : After i g b) (e : ∀ j h, a j h = b j h) : f = g := by
  apply ext
  filter_upwards [h,q,eventually_gt_atTop i] with j h₁ h₂ hj
  exact (h₁ hj).trans ((e j hj).trans (h₂ hj).symm)

lemma After.comp {f : X ⟶ Y} {a : ∀ j, i < j → (X.obj j ⟶ Y.obj j)}
    {g : Y ⟶ Z} {b : ∀ j, i < j → (Y.obj j ⟶ Z.obj j)}
    (h : After i f a) (q : After i g b) : After i (f ≫ g) (fun j e => a j e ≫ b j e) := by
  filter_upwards [h,q,at_comp f g] with j h₁ h₂ he
  intro p
  rw [he,h₁ p,h₂ p]

lemma After.tensor {f : X ⟶ Y} {a : ∀ j, i < j → (X.obj j ⟶ Y.obj j)}
    {g : Z ⟶ W} {b : ∀ j, i < j → (Z.obj j ⟶ W.obj j)}
    (h : After i f a) (q : After i g b) : After i (tens f g) (fun j e => a j e ⊗ₘ b j e) := by
  filter_upwards [h,q,(of_ev f).tensor (of_ev g)] with j h₁ h₂ he
  intro p
  rw [he,h₁ p,h₂ p]

lemma After.wl {f : X ⟶ Y} {a : ∀ j, i < j → (X.obj j ⟶ Y.obj j)}
    (h : After i f a) (Z : Thread S) : After i (Z ◁ f) (fun j e => Z.obj j ◁ a j e) := by
  filter_upwards [h,(of_ev f).wl Z] with j h₁ he
  intro p
  rw [he,h₁ p]

lemma After.wr {f : X ⟶ Y} {a : ∀ j, i < j → (X.obj j ⟶ Y.obj j)}
    (h : After i f a) (Z : Thread S) : After i (f ▷ Z) (fun j e => a j e ▷ Z.obj j) := by
  filter_upwards [h,(of_ev f).wr Z] with j h₁ he
  intro p
  rw [he,h₁ p]

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable [NoMaxOrder I] [Nonempty I] (S : System k I) (i : I)

def stUnit {j : I} (h : i < j) : 𝟙_ (S.D j).carrier ⟶ (stage S i j).obj (𝟙_ _) :=
  let _ := (fibre S h).braided
  ε (stage S i j)

def stMul {j : I} (h : i < j) (X Y : (S.D i).carrier) :
    (stage S i j).obj X ⊗ (stage S i j).obj Y ⟶ (stage S i j).obj (X ⊗ Y) :=
  let _ := (fibre S h).braided
  μ (stage S i j) X Y

def incUnit : unitThread S ≅ incObj S i (𝟙_ _) :=
  eventualIso i (fun _ h => stUnit S i h) (by
    intro j l h g
    let _ := (fibre S h).braided
    let _ := (fibre S (h.trans g)).braided
    have he := (pass_mon S h g).unit
    rw [Functor.LaxMonoidal.comp_ε,Category.assoc] at he
    rw [incTr S h]
    change (S.F g).functor.map (ε (stage S i j)) ≫ (pass S h g).hom.app _ =
      η (S.F g).functor ≫ ε (stage S i l)
    apply (cancel_epi (ε (S.F g).functor)).mp
    rw [he,Functor.Monoidal.ε_η_assoc]) (fun j h => by let _ := (fibre S h).braided; change IsIso (ε (stage S i j)); infer_instance)

def incMul (X Y : (S.D i).carrier) :
    product (incObj S i X) (incObj S i Y) ≅ incObj S i (X ⊗ Y) :=
  eventualIso i (fun _ h => stMul S i h X Y) (by
    intro j l h g
    let _ := (fibre S h).braided
    let _ := (fibre S (h.trans g)).braided
    have he := (pass_mon S h g).tensor X Y
    rw [Functor.LaxMonoidal.comp_μ,Category.assoc] at he
    simp only [product,incTr S h]
    change (S.F g).functor.map (μ (stage S i j) X Y) ≫ (pass S h g).hom.app _ =
      (δ (S.F g).functor ((stage S i j).obj X) ((stage S i j).obj Y) ≫
        ((pass S h g).hom.app X ⊗ₘ (pass S h g).hom.app Y)) ≫ μ (stage S i l) X Y
    apply (cancel_epi (μ (S.F g).functor ((stage S i j).obj X) ((stage S i j).obj Y))).mp
    rw [he,Category.assoc,Functor.Monoidal.μ_δ_assoc])
    (fun j h => by let _ := (fibre S h).braided; change IsIso (μ (stage S i j) X Y); infer_instance)

lemma incU : After i (incUnit S i).hom (fun _ h => stUnit S i h) :=
  at_eventualIso _ _ _ _

lemma incM (X Y : (S.D i).carrier) :
    After i (incMul S i X Y).hom (fun _ h => stMul S i h X Y) :=
  at_eventualIso _ _ _ _

abbrev incCore : (incl S i).CoreMonoidal where
  εIso := incUnit S i
  μIso := incMul S i
  μIso_hom_natural_left {X Y} f Z := by
    refine ((((at_incl S i f).after i).wr (incObj S i Z)).comp (incM S i Y Z)).eq
      ((incM S i X Z).comp ((at_incl S i (f ▷ Z)).after i)) ?_
    intro j h
    let _ := (fibre S h).braided
    exact μ_natural_left (stage S i j) f Z
  μIso_hom_natural_right {X Y} Z f := by
    refine ((((at_incl S i f).after i).wl (incObj S i Z)).comp (incM S i Z Y)).eq
      ((incM S i Z X).comp ((at_incl S i (Z ◁ f)).after i)) ?_
    intro j h
    let _ := (fibre S h).braided
    exact μ_natural_right (stage S i j) Z f
  associativity X Y Z := by
    refine (((incM S i X Y).wr (incObj S i Z)).comp
      ((incM S i (X ⊗ Y) Z).comp ((at_incl S i (α_ X Y Z).hom).after i))).eq
      (((At.assoc _ _ _).after i).comp
        (((incM S i Y Z).wl (incObj S i X)).comp (incM S i X (Y ⊗ Z)))) ?_
    intro j h
    let _ := (fibre S h).braided
    exact Functor.LaxMonoidal.associativity (stage S i j) X Y Z
  left_unitality X := by
    refine ((At.left (incObj S i X)).after i).eq
      (((incU S i).wr (incObj S i X)).comp
        ((incM S i _ X).comp ((at_incl S i (λ_ X).hom).after i))) ?_
    intro j h
    let _ := (fibre S h).braided
    exact Functor.LaxMonoidal.left_unitality (stage S i j) X
  right_unitality X := by
    refine ((At.right (incObj S i X)).after i).eq
      (((incU S i).wl (incObj S i X)).comp
        ((incM S i X _).comp ((at_incl S i (ρ_ X).hom).after i))) ?_
    intro j h
    let _ := (fibre S h).braided
    exact Functor.LaxMonoidal.right_unitality (stage S i j) X

instance inc_braid : (incl S i).Braided where
  toMonoidal := (incCore S i).toMonoidal
  braided X Y := by
    refine ((incM S i X Y).comp ((at_incl S i (β_ X Y).hom).after i)).eq
      (((At.br _ _).after i).comp (incM S i Y X)) ?_
    intro j h
    let _ := (fibre S h).braided
    exact Functor.LaxBraided.braided (F := stage S i j) X Y

end
end OMA.S_arxiv_2306_09745.Towers

open OMA.S_arxiv_2306_09745
#print axioms Towers.inc_lim
#print axioms Towers.inc_braid
