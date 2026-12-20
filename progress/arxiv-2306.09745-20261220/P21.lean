import P20

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

structure System (k : Type u) [Field k] (I : Type u) [LinearOrder I] where
  D : I → PretannakianCat k
  F : ∀ {i j : I}, i < j → TensorFunctor (D i) (D j)
  link : ∀ {i j l : I} (h : i < j) (g : j < l),
    (F h).functor ⋙ (F g).functor ≅ (F (h.trans g)).functor
  mon : ∀ {i j l : I} (h : i < j) (g : j < l), NatTrans.IsMonoidal (link h g).hom
  assoc : ∀ {i j l m : I} (h : i < j) (g : j < l) (p : l < m) (X : (D i).carrier),
    (F p).functor.map ((link h g).hom.app X) ≫ (link (h.trans g) p).hom.app X =
      (link g p).hom.app ((F h).functor.obj X) ≫ (link h (g.trans p)).hom.app X

attribute [instance] System.mon

structure Thread (S : System k I) where
  obj : ∀ i, (S.D i).carrier
  tr : ∀ {i j} (h : i < j), (S.F h).functor.obj (obj i) ⟶ obj j
  ok : ∀ᶠ i in atTop, (∀ j (h : i < j), IsIso (tr h)) ∧
    ∀ j l (h : i < j) (g : j < l), (S.F g).functor.map (tr h) ≫ tr g =
      (S.link h g).hom.app (obj i) ≫ tr (h.trans g)

variable {S : System k I} {X Y Z W : Thread S}

abbrev Family (X Y : Thread S) := ∀ i, X.obj i ⟶ Y.obj i

def Event (f : Family X Y) : Prop :=
  ∀ᶠ i in atTop, ∀ j (h : i < j),
    (S.F h).functor.map (f i) ≫ Y.tr h = X.tr h ≫ f j

theorem Event.ident (X : Thread S) : Event (X := X) (Y := X) (fun i => 𝟙 (X.obj i)) :=
  Eventually.of_forall fun i j h => by simp

theorem Event.comp {f : Family X Y} {g : Family Y Z} (hf : Event f) (hg : Event g) :
    Event (X := X) (Y := Z) (fun i => f i ≫ g i) :=
  (hf.and hg).mono fun i h j p => by
    rw [Functor.map_comp,Category.assoc,h.2 j p,← Category.assoc,h.1 j p,Category.assoc]

def edgeSpace (X Y : Thread S) : Submodule k (Family X Y) where
  carrier := {f | Event f}
  zero_mem' := Eventually.of_forall fun i j p => by simp
  add_mem' := fun {f g} hf hg => (Eventually.and hf hg).mono fun i h j p => by
    simp only [Pi.add_apply,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add,h.1 j p,h.2 j p]
  smul_mem' := fun c f hf => Eventually.mono hf fun i h j p => by
    simp only [Pi.smul_apply,Functor.map_smul,Linear.comp_smul,Linear.smul_comp,h j p]

abbrev Edge (X Y : Thread S) := ↥(edgeSpace X Y)

def null (X Y : Thread S) : Submodule k (Edge X Y) where
  carrier := {f | ∀ᶠ i in atTop, f.val i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := fun {f g} hf hg => (Eventually.and hf hg).mono fun i h => by
    change f.val i + g.val i = 0; rw [h.1,h.2,add_zero]
  smul_mem' := fun c f hf => Eventually.mono hf fun i h => by
    change c • f.val i = 0; rw [h,smul_zero]

abbrev Germ (X Y : Thread S) := Edge X Y ⧸ null X Y

def mk {X Y : Thread S} (f : Family X Y) (h : Event f) : Germ X Y :=
  (null X Y).mkQ ⟨f,h⟩

def ev (f : Germ X Y) : Family X Y := ((null X Y).mkQ_surjective f).choose.val

lemma ev_event (f : Germ X Y) : Event (ev f) :=
  ((null X Y).mkQ_surjective f).choose.property

lemma mk_ev (f : Germ X Y) : mk (ev f) (ev_event f) = f :=
  ((null X Y).mkQ_surjective f).choose_spec

lemma mk_eq {f g : Family X Y} {hf : Event f} {hg : Event g} :
    mk f hf = mk g hg ↔ ∀ᶠ i in atTop, f i = g i := by
  rw [mk,mk,← sub_eq_zero,← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  change (∀ᶠ i in atTop, f i - g i = 0) ↔ _
  simp only [sub_eq_zero]

lemma ev_mk (f : Family X Y) (h : Event f) : ∀ᶠ i in atTop, ev (mk f h) i = f i :=
  mk_eq.mp (mk_ev _)

lemma ext {f g : Germ X Y} (h : ∀ᶠ i in atTop, ev f i = ev g i) : f = g :=
  (mk_ev _).symm.trans ((mk_eq.mpr h).trans (mk_ev _))

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

def ident (X : Thread S) : Germ X X := mk _ (Event.ident X)

def compose (f : Germ X Y) (g : Germ Y Z) : Germ X Z :=
  mk _ ((ev_event f).comp (ev_event g))

lemma eid (X : Thread S) : ∀ᶠ i in atTop, ev (ident X) i = 𝟙 _ := ev_mk _ _

lemma eco (f : Germ X Y) (g : Germ Y Z) :
    ∀ᶠ i in atTop, ev (compose f g) i = ev f i ≫ ev g i := ev_mk _ _

instance category (S : System k I) : Category.{u} (Thread S) where
  Hom := Germ
  id := ident
  comp := compose
  id_comp {X Y} f := by
    apply ext
    filter_upwards [eco (ident X) f,eid X] with i h hi
    rw [h,hi,Category.id_comp]
  comp_id {X Y} f := by
    apply ext
    filter_upwards [eco f (ident Y),eid Y] with i h hi
    rw [h,hi,Category.comp_id]
  assoc {W X Y Z} f g h := by
    apply ext
    filter_upwards [eco (compose f g) h,eco f (compose g h),eco f g,eco g h] with i h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,Category.assoc]

lemma at_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ᶠ i in atTop, ev (f ≫ g) i = ev f i ≫ ev g i := eco _ _

lemma at_id (X : Thread S) : ∀ᶠ i in atTop, ev (𝟙 X) i = 𝟙 _ := eid _

def At (f : X ⟶ Y) (a : Family X Y) : Prop := ∀ᶠ i in atTop, ev f i = a i

lemma of_ev (f : X ⟶ Y) : At f (ev f) := Eventually.of_forall fun _ => rfl

lemma at_mk {a : Family X Y} (h : Event a) : At (mk a h) a := ev_mk _ _

variable {f g : X ⟶ Y} {a b : Family X Y}

lemma At.comp {p : Y ⟶ Z} {c : Family Y Z} (h : At f a) (j : At p c) :
    At (f ≫ p) (fun i => a i ≫ c i) := by
  unfold At at *
  filter_upwards [at_comp f p,h,j] with i hc hf hp
  rw [hc,hf,hp]

lemma At.ident (X : Thread S) : At (𝟙 X) (fun _ => 𝟙 _) := at_id X

lemma At.eq (h : At f a) (j : At g b) (e : ∀ i, a i = b i) : f = g :=
  ext ((Eventually.and h j).mono fun i hi => hi.1.trans ((e i).trans hi.2.symm))

local instance (X Y : Thread S) : AddCommGroup (X ⟶ Y) := inferInstanceAs (AddCommGroup (Germ X Y))

lemma At.add (h : At f a) (j : At g b) : At (f+g : Germ X Y) (fun i => a i + b i) := by
  have ht : mk (ev f) (ev_event f) + mk (ev g) (ev_event g) = f + g :=
    congrArg₂ (· + ·) (mk_ev f) (mk_ev g)
  have hv : Event (X := X) (Y := Y) (fun i => ev f i + ev g i) :=
    (edgeSpace X Y).add_mem (ev_event f) (ev_event g)
  have he : mk _ hv = f + g :=
    (map_add (null X Y).mkQ ⟨_,ev_event f⟩ ⟨_,ev_event g⟩).trans ht
  unfold At at *
  rw [← he]
  filter_upwards [ev_mk _ hv,h,j] with i hh hi hj
  rw [hh,hi,hj]

instance additive (S : System k I) : Preadditive (Thread S) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Germ X Y))
  add_comp _ _ _ f g h :=
    (((of_ev f).add (of_ev g)).comp (of_ev h)).eq
      (((of_ev f).comp (of_ev h)).add ((of_ev g).comp (of_ev h))) (fun _ => Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ f g h :=
    ((of_ev f).comp ((of_ev g).add (of_ev h))).eq
      (((of_ev f).comp (of_ev g)).add ((of_ev f).comp (of_ev h))) (fun _ => Preadditive.comp_add _ _ _ _ _ _)

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

lemma At.zero (X Y : Thread S) : At (0 : X ⟶ Y) (fun _ => 0) := by
  have hz : Event (X := X) (Y := Y) 0 := (edgeSpace X Y).zero_mem
  have e : mk 0 hz = 0 := map_zero (null X Y).mkQ
  rw [show (0 : X ⟶ Y) = mk 0 hz from e.symm]
  exact at_mk hz

local instance (X Y : Thread S) : Module k (X ⟶ Y) := inferInstanceAs (Module k (Germ X Y))

lemma At.smul {f : X ⟶ Y} {a : Family X Y} (h : At f a) (c : k) :
    At (c • f) (fun i => c • a i) := by
  have hv : Event (X := X) (Y := Y) (fun i => c • ev f i) :=
    (edgeSpace X Y).smul_mem c (ev_event f)
  have he : mk _ hv = c • f :=
    (map_smul (null X Y).mkQ c ⟨_,ev_event f⟩).trans (congrArg (c • ·) (mk_ev f))
  unfold At at *
  rw [← he]
  filter_upwards [ev_mk _ hv,h] with i hh hi
  rw [hh,hi]

instance linear (S : System k I) : Linear k (Thread S) where
  homModule X Y := inferInstanceAs (Module k (Germ X Y))
  smul_comp _ _ _ c f g :=
    (((of_ev f).smul c).comp (of_ev g)).eq
      (((of_ev f).comp (of_ev g)).smul c) (fun _ => Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ f c g :=
    ((of_ev f).comp ((of_ev g).smul c)).eq
      (((of_ev f).comp (of_ev g)).smul c) (fun _ => Linear.comp_smul _ _ _ _ _ _)

lemma At.event [Nonempty I] {f : X ⟶ Y} {a : Family X Y} (h : At f a) : Event a := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 h
  filter_upwards [ev_event f,eventually_ge_atTop t] with i hi he
  intro j hj
  rw [← ht _ he,← ht _ (he.trans hj.le),hi]

lemma at_mono {f : X ⟶ Y} (h : ∀ᶠ i in atTop, Mono (ev f i)) : Mono f := by
  constructor
  intro T a b e
  apply ext
  filter_upwards [h,at_comp a f,at_comp b f] with i hi ha hb
  apply (cancel_mono (ev f i)).mp
  rw [← ha,← hb,e]

lemma at_epi {f : X ⟶ Y} (h : ∀ᶠ i in atTop, Epi (ev f i)) : Epi f := by
  constructor
  intro T a b e
  apply ext
  filter_upwards [h,at_comp f a,at_comp f b] with i hi ha hb
  apply (cancel_epi (ev f i)).mp
  rw [← ha,← hb,e]

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

lemma connect_kernel {i j : I} (h : i < j)
    (a : X.obj i ⟶ Y.obj i) (b : X.obj j ⟶ Y.obj j)
    (he : (S.F h).functor.map a ≫ Y.tr h = X.tr h ≫ b)
    [IsIso (X.tr h)] [IsIso (Y.tr h)] :
    ∃ p : (S.F h).functor.obj (kernel a) ⟶ kernel b, IsIso p ∧
      (S.F h).functor.map (kernel.ι a) ≫ X.tr h = p ≫ kernel.ι b := by
  let F := (S.F h).functor
  let m := F.map (kernel.ι a)
  let n := kernel.ι b
  have hm : m ≫ F.map a = 0 := by rw [← F.map_comp,kernel.condition,F.map_zero]
  have hn : n ≫ b = 0 := kernel.condition _
  have ec : inv (X.tr h) ≫ F.map a = b ≫ inv (Y.tr h) := by
    rw [IsIso.inv_comp_eq,← Category.assoc,← he,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  have h₁ : (m ≫ X.tr h) ≫ b = 0 := by rw [Category.assoc,← he,← Category.assoc,hm,zero_comp]
  have h₂ : (n ≫ inv (X.tr h)) ≫ F.map a = 0 := by
    rw [Category.assoc,ec,← Category.assoc,hn,zero_comp]
  let p := kernel.lift b _ h₁
  have hp : p ≫ n = m ≫ X.tr h := kernel.lift_ι _ _ _
  have hh : IsLimit (KernelFork.ofι m hm) :=
    KernelFork.mapIsLimit _ (kernelIsKernel a) F
  obtain ⟨q,hq⟩ := KernelFork.IsLimit.lift' hh _ h₂
  change kernel b ⟶ F.obj (kernel a) at q
  change q ≫ m = n ≫ inv (X.tr h) at hq
  refine ⟨p,⟨q,?_,?_⟩,hp.symm⟩
  · apply (cancel_mono m).mp
    rw [Category.assoc,hq,← Category.assoc,hp,Category.assoc,IsIso.hom_inv_id,
      Category.comp_id,Category.id_comp]
  · apply (cancel_mono n).mp
    rw [Category.assoc,hp,← Category.assoc,hq,Category.assoc,IsIso.inv_hom_id,
      Category.comp_id,Category.id_comp]

lemma kernel_thread [Nonempty I] (f : X ⟶ Y) :
    ∃ (K : Thread S) (a : K ⟶ X), ∀ᶠ i in atTop,
      (ev a i ≫ ev f i = 0) ∧ ∃ he : ev a i ≫ ev f i = 0,
      Nonempty (IsLimit (KernelFork.ofι (ev a i) he)) := by
  classical
  let d := fun i => kernel (ev f i)
  have ex : ∀ᶠ i in atTop, ∀ j (h : i < j), ∃ p : (S.F h).functor.obj (d i) ⟶ d j,
      IsIso p ∧ (S.F h).functor.map (kernel.ι (ev f i)) ≫ X.tr h =
        p ≫ kernel.ι (ev f j) := by
    filter_upwards [ev_event f,X.ok,Y.ok] with i hf hx hy
    intro j h
    have := hx.1 j h
    have := hy.1 j h
    exact connect_kernel h _ _ (hf j h)
  obtain ⟨r,hr⟩ := eventually_atTop.mp ex
  let m : ∀ {i j} (h : i < j), (S.F h).functor.obj (d i) ⟶ d j := fun {i j} h =>
    if hi : r ≤ i then (hr i hi j h).choose else 0
  have hm {i j} (hi : r ≤ i) (h : i < j) :
      IsIso (m h) ∧ (S.F h).functor.map (kernel.ι (ev f i)) ≫ X.tr h =
        m h ≫ kernel.ι (ev f j) := by
    unfold m
    rw [dif_pos hi]
    exact (hr i hi j h).choose_spec
  have hk : ∀ᶠ i in atTop, (∀ j (h : i < j), IsIso (m h)) ∧
      ∀ j l (h : i < j) (g : j < l), (S.F g).functor.map (m h) ≫ m g =
        (S.link h g).hom.app (d i) ≫ m (h.trans g) := by
    filter_upwards [eventually_ge_atTop r,X.ok] with i hi hx
    refine ⟨fun _ h => (hm hi h).1,?_⟩
    intro j l h g
    apply (cancel_mono (kernel.ι (ev f l))).mp
    rw [Category.assoc,← (hm (hi.trans h.le) g).2,← Category.assoc,← Functor.map_comp,
      ← (hm hi h).2,Functor.map_comp,Category.assoc,hx.2 j l h g,
      Category.assoc,← (hm hi (h.trans g)).2,← Category.assoc,
      ← Category.assoc ((S.link h g).hom.app _),← (S.link h g).hom.naturality]
    rfl
  let K : Thread S := ⟨d,m,hk⟩
  let a : Family K X := fun i => kernel.ι (ev f i)
  have ha : Event a := (eventually_ge_atTop r).mono fun i hi j h => (hm hi h).2
  refine ⟨K,mk a ha,(ev_mk a ha).mono fun i h => ?_⟩
  rw [h]
  exact ⟨kernel.condition _,kernel.condition _,⟨kernelIsKernel _⟩⟩

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable [Nonempty I]

lemma factor_mono (a : Z ⟶ X) (f : W ⟶ X)
    (hm : ∀ᶠ i in atTop, Mono (ev a i))
    (h : ∀ᶠ i in atTop, ∃ g, g ≫ ev a i = ev f i) :
    ∃ g, g ≫ a = f := by
  classical
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hm.and h)
  let g : Family W Z := fun i => if hi : r ≤ i then (hr i hi).2.choose else 0
  have hg (i) (hi : r ≤ i) : g i ≫ ev a i = ev f i := by
    simp only [g,dif_pos hi]
    exact (hr i hi).2.choose_spec
  have e : Event g := by
    filter_upwards [eventually_ge_atTop r,ev_event a,ev_event f] with i hi ha hf
    intro j p
    have hj := hi.trans p.le
    have := (hr j hj).1
    apply (cancel_mono (ev a j)).mp
    rw [Category.assoc,← ha j p,← Category.assoc,← Functor.map_comp,hg i hi,
      hf j p,Category.assoc,hg j hj]
  refine ⟨mk _ e,?_⟩
  apply ext
  filter_upwards [(at_mk e).comp (of_ev a),eventually_ge_atTop r] with i he hi
  exact he.trans (hg i hi)

omit [Nonempty I] in
lemma ev_zero {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) :
    ∀ᶠ i in atTop, ev f i ≫ ev g i = 0 := by
  filter_upwards [at_comp f g,At.zero X Z] with i he hz
  rw [← he,h,hz]

lemma from_kernel (a : Z ⟶ X) (f : X ⟶ Y) (h : a ≫ f = 0)
    (hh : ∀ᶠ i in atTop, ∃ he : ev a i ≫ ev f i = 0,
      Nonempty (IsLimit (KernelFork.ofι (ev a i) he))) :
    Nonempty (IsLimit (KernelFork.ofι a h)) := by
  have hm : ∀ᶠ i in atTop, Mono (ev a i) := hh.mono fun i ⟨_,⟨e⟩⟩ => Fork.IsLimit.mono e
  have := at_mono hm
  have hl (T : Thread S) (b : T ⟶ X) (hb : b ≫ f = 0) : ∃ c, c ≫ a = b := by
    apply factor_mono a b hm
    filter_upwards [hh,ev_zero hb] with i he hi
    obtain ⟨_,⟨e⟩⟩ := he
    obtain ⟨c,hc⟩ := KernelFork.IsLimit.lift' e _ hi
    exact ⟨c,hc⟩
  refine ⟨KernelFork.IsLimit.ofι a h (fun b hb => (hl _ b hb).choose)
    (fun b hb => (hl _ b hb).choose_spec) ?_⟩
  intro T b hb v hv
  exact (cancel_mono a).mp (hv.trans (hl _ b hb).choose_spec.symm)

omit [Nonempty I] in
lemma zero_of_ev {f : X ⟶ Y} {g : Y ⟶ Z} (h : ∀ᶠ i in atTop, ev f i ≫ ev g i = 0) :
    f ≫ g = 0 := by
  apply ext
  filter_upwards [at_comp f g,At.zero X Z,h] with i he hz hi
  exact he.trans (hi.trans hz.symm)

instance hasKer (S : System k I) : HasKernels (Thread S) where
  has_limit f := by
    obtain ⟨K,a,h⟩ := kernel_thread f
    have he := zero_of_ev (h.mono fun _ e => e.1)
    exact ⟨⟨_,(from_kernel a f he (h.mono fun _ e => e.2)).some⟩⟩

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

lemma connect_cokernel {i j : I} (h : i < j)
    (a : X.obj i ⟶ Y.obj i) (b : X.obj j ⟶ Y.obj j)
    (he : (S.F h).functor.map a ≫ Y.tr h = X.tr h ≫ b)
    [IsIso (X.tr h)] [IsIso (Y.tr h)] :
    ∃ p : (S.F h).functor.obj (cokernel a) ⟶ cokernel b, IsIso p ∧
      (S.F h).functor.map (cokernel.π a) ≫ p = Y.tr h ≫ cokernel.π b := by
  let F := (S.F h).functor
  let m := F.map (cokernel.π a)
  let n := cokernel.π b
  have hm : F.map a ≫ m = 0 := by rw [← F.map_comp,cokernel.condition,F.map_zero]
  have hn : b ≫ n = 0 := cokernel.condition _
  have ec : inv (X.tr h) ≫ F.map a = b ≫ inv (Y.tr h) := by
    rw [IsIso.inv_comp_eq,← Category.assoc,← he,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  have h₁ : F.map a ≫ Y.tr h ≫ n = 0 := by rw [← Category.assoc,he,Category.assoc,hn,comp_zero]
  have h₂ : b ≫ inv (Y.tr h) ≫ m = 0 := by
    rw [← Category.assoc,← ec,Category.assoc,hm,comp_zero]
  let q := cokernel.desc b _ h₂
  have hq : n ≫ q = inv (Y.tr h) ≫ m := cokernel.π_desc _ _ _
  have hh : IsColimit (CokernelCofork.ofπ m hm) :=
    CokernelCofork.mapIsColimit _ (cokernelIsCokernel a) F
  obtain ⟨p,hp⟩ := CokernelCofork.IsColimit.desc' hh _ h₁
  change F.obj (cokernel a) ⟶ cokernel b at p
  change m ≫ p = Y.tr h ≫ n at hp
  refine ⟨p,⟨q,?_,?_⟩,hp⟩
  · apply (cancel_epi m).mp
    rw [← Category.assoc,hp,Category.assoc,hq,IsIso.hom_inv_id_assoc,Category.comp_id]
  · apply (cancel_epi n).mp
    rw [← Category.assoc,hq,Category.assoc,hp,IsIso.inv_hom_id_assoc,Category.comp_id]

lemma cokernel_thread [Nonempty I] (f : X ⟶ Y) :
    ∃ (K : Thread S) (a : Y ⟶ K), ∀ᶠ i in atTop,
      (ev f i ≫ ev a i = 0) ∧ ∃ he : ev f i ≫ ev a i = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (ev a i) he)) := by
  classical
  let d := fun i => cokernel (ev f i)
  have ex : ∀ᶠ i in atTop, ∀ j (h : i < j), ∃ p : (S.F h).functor.obj (d i) ⟶ d j,
      IsIso p ∧ (S.F h).functor.map (cokernel.π (ev f i)) ≫ p =
        Y.tr h ≫ cokernel.π (ev f j) := by
    filter_upwards [ev_event f,X.ok,Y.ok] with i hf hx hy
    intro j h
    have := hx.1 j h
    have := hy.1 j h
    exact connect_cokernel h _ _ (hf j h)
  obtain ⟨r,hr⟩ := eventually_atTop.mp ex
  let m : ∀ {i j} (h : i < j), (S.F h).functor.obj (d i) ⟶ d j := fun {i j} h =>
    if hi : r ≤ i then (hr i hi j h).choose else 0
  have hm {i j} (hi : r ≤ i) (h : i < j) :
      IsIso (m h) ∧ (S.F h).functor.map (cokernel.π (ev f i)) ≫ m h =
        Y.tr h ≫ cokernel.π (ev f j) := by
    unfold m
    rw [dif_pos hi]
    exact (hr i hi j h).choose_spec
  have hk : ∀ᶠ i in atTop, (∀ j (h : i < j), IsIso (m h)) ∧
      ∀ j l (h : i < j) (g : j < l), (S.F g).functor.map (m h) ≫ m g =
        (S.link h g).hom.app (d i) ≫ m (h.trans g) := by
    filter_upwards [eventually_ge_atTop r,Y.ok] with i hi hy
    refine ⟨fun _ h => (hm hi h).1,?_⟩
    intro j l h g
    apply (cancel_epi ((S.F g).functor.map ((S.F h).functor.map (cokernel.π (ev f i))))).mp
    have e := (S.link h g).hom.naturality (cokernel.π (ev f i))
    simp only [Functor.comp_map] at e
    rw [← Category.assoc,← Functor.map_comp,(hm hi h).2,Functor.map_comp,
      Category.assoc,(hm (hi.trans h.le) g).2,← Category.assoc,hy.2 j l h g,
      ← Category.assoc _ ((S.link h g).hom.app _),e,Category.assoc,Category.assoc,
      (hm hi (h.trans g)).2]
  let K : Thread S := ⟨d,m,hk⟩
  let a : Family Y K := fun i => cokernel.π (ev f i)
  have ha : Event a := (eventually_ge_atTop r).mono fun i hi j h => (hm hi h).2
  refine ⟨K,mk a ha,(ev_mk a ha).mono fun i h => ?_⟩
  rw [h]
  exact ⟨cokernel.condition _,cokernel.condition _,⟨cokernelIsCokernel _⟩⟩

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable [Nonempty I]

lemma factor_epi (a : Y ⟶ Z) (f : Y ⟶ W)
    (hm : ∀ᶠ i in atTop, Epi (ev a i))
    (h : ∀ᶠ i in atTop, ∃ g, ev a i ≫ g = ev f i) :
    ∃ g, a ≫ g = f := by
  classical
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hm.and h)
  let g : Family Z W := fun i => if hi : r ≤ i then (hr i hi).2.choose else 0
  have hg (i) (hi : r ≤ i) : ev a i ≫ g i = ev f i := by
    simp only [g,dif_pos hi]
    exact (hr i hi).2.choose_spec
  have e : Event g := by
    filter_upwards [eventually_ge_atTop r,ev_event a,ev_event f] with i hi ha hf
    intro j p
    have hj := hi.trans p.le
    have := (hr i hi).1
    apply (cancel_epi ((S.F p).functor.map (ev a i))).mp
    rw [← Category.assoc,← Functor.map_comp,hg i hi,hf j p,
      ← Category.assoc _ (Z.tr p),ha j p,Category.assoc,hg j hj]
  refine ⟨mk _ e,?_⟩
  apply ext
  filter_upwards [(of_ev a).comp (at_mk e),eventually_ge_atTop r] with i he hi
  exact he.trans (hg i hi)

lemma from_cokernel (a : Y ⟶ Z) (f : X ⟶ Y) (h : f ≫ a = 0)
    (hh : ∀ᶠ i in atTop, ∃ he : ev f i ≫ ev a i = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (ev a i) he))) :
    Nonempty (IsColimit (CokernelCofork.ofπ a h)) := by
  have hm : ∀ᶠ i in atTop, Epi (ev a i) := hh.mono fun i ⟨_,⟨e⟩⟩ => Cofork.IsColimit.epi e
  have := at_epi hm
  have hl (T : Thread S) (b : Y ⟶ T) (hb : f ≫ b = 0) : ∃ c, a ≫ c = b := by
    apply factor_epi a b hm
    filter_upwards [hh,ev_zero hb] with i he hi
    obtain ⟨_,⟨e⟩⟩ := he
    obtain ⟨c,hc⟩ := CokernelCofork.IsColimit.desc' e _ hi
    exact ⟨c,hc⟩
  refine ⟨CokernelCofork.IsColimit.ofπ a h (fun b hb => (hl _ b hb).choose)
    (fun b hb => (hl _ b hb).choose_spec) ?_⟩
  intro T b hb v hv
  exact (cancel_epi a).mp (hv.trans (hl _ b hb).choose_spec.symm)

instance hasCoker (S : System k I) : HasCokernels (Thread S) where
  has_colimit f := by
    obtain ⟨K,a,h⟩ := cokernel_thread f
    have he := zero_of_ev (h.mono fun _ e => e.1)
    exact ⟨⟨_,(from_cokernel a f he (h.mono fun _ e => e.2)).some⟩⟩

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

variable [Nonempty I]

lemma eventually_mono (f : X ⟶ Y) [Mono f] : ∀ᶠ i in atTop, Mono (ev f i) := by
  obtain ⟨K,a,h⟩ := kernel_thread f
  have he : a = 0 := (cancel_mono f).mp
    ((zero_of_ev (h.mono fun _ e => e.1)).trans zero_comp.symm)
  filter_upwards [h,show ∀ᶠ i in atTop, ev a i = 0 by rw [he]; exact At.zero K X] with i hi hz
  obtain ⟨_,⟨t⟩⟩ := hi.2
  apply Preadditive.mono_of_cancel_zero
  intro T b hb
  obtain ⟨g,hg⟩ := KernelFork.IsLimit.lift' t _ hb
  change T ⟶ K.obj i at g
  change g ≫ ev a i = b at hg
  rw [← hg,hz,comp_zero]

lemma eventually_epi (f : X ⟶ Y) [Epi f] : ∀ᶠ i in atTop, Epi (ev f i) := by
  obtain ⟨K,a,h⟩ := cokernel_thread f
  have he : a = 0 := (cancel_epi f).mp
    ((zero_of_ev (h.mono fun _ e => e.1)).trans comp_zero.symm)
  filter_upwards [h,show ∀ᶠ i in atTop, ev a i = 0 by rw [he]; exact At.zero Y K] with i hi hz
  obtain ⟨_,⟨t⟩⟩ := hi.2
  apply Preadditive.epi_of_cancel_zero
  intro T b hb
  obtain ⟨g,hg⟩ := CokernelCofork.IsColimit.desc' t _ hb
  change K.obj i ⟶ T at g
  change ev a i ≫ g = b at hg
  rw [← hg,hz,zero_comp]

instance normals (S : System k I) : IsNormalMonoCategory (Thread S) where
  normalMonoOfMono f _ := by
    obtain ⟨K,a,h⟩ := cokernel_thread f
    have he := zero_of_ev (h.mono fun _ e => e.1)
    refine ⟨⟨K,a,he,(from_kernel f a he ?_).some⟩⟩
    filter_upwards [h,eventually_mono f] with i hi hm
    obtain ⟨e,⟨t⟩⟩ := hi.2
    exact ⟨e,⟨Abelian.monoIsKernelOfCokernel _ t⟩⟩

instance conormals (S : System k I) : IsNormalEpiCategory (Thread S) where
  normalEpiOfEpi f _ := by
    obtain ⟨K,a,h⟩ := kernel_thread f
    have he := zero_of_ev (h.mono fun _ e => e.1)
    refine ⟨⟨K,a,he,(from_cokernel f a he ?_).some⟩⟩
    filter_upwards [h,eventually_epi f] with i hi hm
    obtain ⟨e,⟨t⟩⟩ := hi.2
    exact ⟨e,⟨Abelian.epiIsCokernelOfKernel _ t⟩⟩

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

open scoped ZeroObject

abbrev nilThread (S : System k I) : Thread S where
  obj _ := 0
  tr _ := 0
  ok := Eventually.of_forall fun i =>
    ⟨fun j h => ((S.F h).functor.map_isZero (isZero_zero _)).isIso (isZero_zero _) _,
      fun _ _ _ _ => by simp⟩

instance nilObject (S : System k I) : HasZeroObject (Thread S) := by
  refine ⟨nilThread S,(IsZero.iff_id_eq_zero _).mpr ?_⟩
  exact (At.ident _).eq (At.zero _ _) (fun i => (IsZero.iff_id_eq_zero _).mp (isZero_zero _))

attribute [local instance] preservesBinaryBiproduct_of_preservesBinaryProduct

abbrev plus (X Y : Thread S) : Thread S where
  obj i := X.obj i ⊞ Y.obj i
  tr h := biprod.lift ((S.F h).functor.map biprod.fst ≫ X.tr h)
    ((S.F h).functor.map biprod.snd ≫ Y.tr h)
  ok := by
    filter_upwards [X.ok,Y.ok] with i hx hy
    constructor
    · intro j h
      have := hx.1 j h
      have := hy.1 j h
      let d := biprod.lift (biprod.fst ≫ X.tr h) (biprod.snd ≫ Y.tr h)
      have : IsIso d := by
        refine ⟨biprod.lift (biprod.fst ≫ inv (X.tr h)) (biprod.snd ≫ inv (Y.tr h)),?_,?_⟩
        · apply biprod.hom_ext <;> simp [d]
        · apply biprod.hom_ext <;> simp [d]
      have hi : IsIso (((S.F h).functor.mapBiprod (X.obj i) (Y.obj i)).hom ≫ d) :=
        by infer_instance
      have eq : ((S.F h).functor.mapBiprod (X.obj i) (Y.obj i)).hom ≫ d =
          biprod.lift ((S.F h).functor.map biprod.fst ≫ X.tr h)
            ((S.F h).functor.map biprod.snd ≫ Y.tr h) := by
        rw [CategoryTheory.Functor.mapBiprod_hom]
        apply biprod.hom_ext <;> simp [d]
      rwa [eq] at hi
    · intro j l h g
      apply biprod.hom_ext
      · have he := (S.link h g).hom.naturality (biprod.fst : X.obj i ⊞ Y.obj i ⟶ X.obj i)
        simp only [Functor.comp_map] at he
        simp only [Category.assoc,biprod.lift_fst]
        rw [← Category.assoc,← Functor.map_comp,biprod.lift_fst,Functor.map_comp,
          Category.assoc,hx.2 j l h g,← Category.assoc,he,Category.assoc]
      · have he := (S.link h g).hom.naturality (biprod.snd : X.obj i ⊞ Y.obj i ⟶ Y.obj i)
        simp only [Functor.comp_map] at he
        simp only [Category.assoc,biprod.lift_snd]
        rw [← Category.assoc,← Functor.map_comp,biprod.lift_snd,Functor.map_comp,
          Category.assoc,hy.2 j l h g,← Category.assoc,he,Category.assoc]

def fst (X Y : Thread S) : plus X Y ⟶ X :=
  mk (X := plus X Y) (Y := X) (fun _ => biprod.fst) (Eventually.of_forall
    (fun _ _ _ => (biprod.lift_fst _ _).symm))

def snd (X Y : Thread S) : plus X Y ⟶ Y :=
  mk (X := plus X Y) (Y := Y) (fun _ => biprod.snd) (Eventually.of_forall
    (fun _ _ _ => (biprod.lift_snd _ _).symm))

lemma lift_event (f : Z ⟶ X) (g : Z ⟶ Y) :
    Event (X := Z) (Y := plus X Y) (fun i => biprod.lift (ev f i) (ev g i)) := by
  filter_upwards [ev_event f,ev_event g] with i hf hg
  intro j h
  apply biprod.hom_ext
  · simp only [Category.assoc,biprod.lift_fst]
    rw [← Category.assoc,← Functor.map_comp,biprod.lift_fst,hf]
  · simp only [Category.assoc,biprod.lift_snd]
    rw [← Category.assoc,← Functor.map_comp,biprod.lift_snd,hg]

instance hasPair (X Y : Thread S) : HasLimit (pair X Y) := by
  have h : At (fst X Y) (fun _ => biprod.fst) := at_mk _
  have g : At (snd X Y) (fun _ => biprod.snd) := at_mk _
  refine ⟨⟨BinaryFan.mk (fst X Y) (snd X Y), BinaryFan.isLimitMk
    (fun s => mk _ (lift_event s.fst s.snd)) ?_ ?_ ?_⟩⟩
  · intro s
    exact ((at_mk (lift_event s.fst s.snd)).comp h).eq (of_ev s.fst)
      (fun _ => biprod.lift_fst _ _)
  · intro s
    exact ((at_mk (lift_event s.fst s.snd)).comp g).eq (of_ev s.snd)
      (fun _ => biprod.lift_snd _ _)
  intro s m hm hn
  have a := (of_ev m).comp h
  have b := (of_ev m).comp g
  rw [hm] at a
  rw [hn] at b
  apply ext
  filter_upwards [a,b,at_mk (lift_event s.fst s.snd)] with i hi hj ht
  refine Eq.trans ?_ ht.symm
  apply biprod.hom_ext
  · exact hi.symm.trans (biprod.lift_fst _ _).symm
  · exact hj.symm.trans (biprod.lift_snd _ _).symm

instance abelian [Nonempty I] (S : System k I) : Abelian (Thread S) := by
  have : HasBinaryProducts (Thread S) := hasBinaryProducts_of_hasLimit_pair _
  have : HasFiniteProducts (Thread S) := hasFiniteProducts_of_has_binary_and_terminal
  exact {}

end
end OMA.S_arxiv_2306_09745.Towers

open OMA.S_arxiv_2306_09745
#print axioms Towers.abelian
