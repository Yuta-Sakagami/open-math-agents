import P26

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Ascent
universe u v w z
noncomputable section

variable {k : Type u} [Field k] {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

abbrev Label := Σ A : Type (u+1), A

def label {A : Type (u+1)} (a : A) : Label.{u} := ⟨A,a⟩

lemma read {A : Type (u+1)} {x y : A} {z : Label.{u}} (h : z = label x) (g : z = label y) :
    x = y := eq_of_heq (Sigma.mk.inj (h.symm.trans g)).2

structure Row (k : Type u) [Field k] where
  V : PretannakianCat k
  ar : Ordinal.{u} → Label.{u}
  cell : Ordinal.{u} → Ordinal.{u} → Label.{u}

variable {r s t w : Row k} {a b c : Ordinal.{u}}

def Triangle (r s t : Row k) (a b : Ordinal.{u}) : Prop :=
  ∀ (P : TensorFunctor r.V s.V) (Q : TensorFunctor s.V t.V) (R : TensorFunctor r.V t.V),
    s.ar a = label P → t.ar b = label Q → t.ar a = label R →
      ∃ e : P.functor ⋙ Q.functor ≅ R.functor,
        t.cell a b = label e ∧ NatTrans.IsMonoidal e.hom

def Square (r s t w : Row k) (a b c : Ordinal.{u}) : Prop :=
  ∀ (P : TensorFunctor r.V s.V) (Q : TensorFunctor s.V t.V) (R : TensorFunctor r.V t.V)
    (U : TensorFunctor t.V w.V) (V : TensorFunctor s.V w.V) (W : TensorFunctor r.V w.V),
    s.ar a = label P → t.ar b = label Q → t.ar a = label R →
    w.ar c = label U → w.ar b = label V → w.ar a = label W →
    ∀ (e : P.functor ⋙ Q.functor ≅ R.functor) (f : Q.functor ⋙ U.functor ≅ V.functor)
      (g : R.functor ⋙ U.functor ≅ W.functor) (h : P.functor ⋙ V.functor ≅ W.functor),
    t.cell a b = label e → w.cell b c = label f → w.cell a c = label g →
    w.cell a b = label h → ∀ X,
      U.functor.map (e.hom.app X) ≫ g.hom.app X = f.hom.app (P.functor.obj X) ≫ h.hom.app X

def Prior (k : Type u) [Field k] (d : Ordinal.{u}) := ∀ i : Ordinal.{u}, i < d → Row k

structure Good (C : PretannakianCat k) {d : Ordinal.{u}}
    (x : ∀ i : Ordinal.{u}, i < d → Row k) (w : Row k) : Prop where
  growth : ModerateGrowth w.V
  above : Above C w.V
  arrows : ∀ (a) (ha : a < d), ∃ P : TensorFunctor (x a ha).V w.V, w.ar a = label P
  onto : ∀ (a) (ha : a < d) (F : TensorFunctor (x a ha).V w.V),
    w.ar a = label F → F.IsSurjective
  triangles : ∀ {a b} (h : a < b) (g : b < d),
    Triangle (x a (h.trans g)) (x b g) w a b
  squares : ∀ {a b c} (h : a < b) (g : b < c) (q : c < d),
    Square (x a (h.trans (g.trans q))) (x b (g.trans q)) (x c q) w a b c
  strict : ∀ (p : Set.Iio d), (∀ i, i ≤ p) →
    ∀ P : TensorFunctor (x p p.property).V w.V, w.ar p = label P → ¬ P.IsInjective
  cover : Nonempty (Set.Iio d) → NoMaxOrder (Set.Iio d) →
    ∀ X : w.V.carrier, ∃ (i : Set.Iio d) (P : TensorFunctor (x i i.property).V w.V),
      w.ar i = label P ∧ ∃ Y, Nonempty (P.functor.obj Y ≅ X)

variable {d : Ordinal.{u}} {C : PretannakianCat k}

def Ready (C : PretannakianCat k) (x : ∀ i : Ordinal.{u}, i < d → Row k) : Prop :=
  ∀ i (hi : i < d), Good C (d := i) (fun j hj => x j (hj.trans hi)) (x i hi)

end
end OMA.S_arxiv_2306_09745.Ascent

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Ascent
universe u v w z
noncomputable section

variable {k : Type u} [Field k] {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

structure Panel (x : I → Row k) (o : I → Ordinal.{u}) where
  F : ∀ {i j}, i < j → TensorFunctor (x i).V (x j).V
  ar : ∀ {i j} (h : i < j), (x j).ar (o i) = label (F h)
  link : ∀ {i j l} (h : i < j) (g : j < l),
    (F h).functor ⋙ (F g).functor ≅ (F (h.trans g)).functor
  cell : ∀ {i j l} (h : i < j) (g : j < l), (x l).cell (o i) (o j) = label (link h g)
  mon : ∀ {i j l} (h : i < j) (g : j < l), NatTrans.IsMonoidal (link h g).hom
  assoc : ∀ {i j l m} (h : i < j) (g : j < l) (p : l < m) (X : (x i).V.carrier),
    (F p).functor.map ((link h g).hom.app X) ≫ (link (h.trans g) p).hom.app X =
      (link g p).hom.app ((F h).functor.obj X) ≫ (link h (g.trans p)).hom.app X
  growth : ∀ i, ModerateGrowth (x i).V

def diagram {x : I → Row k} {o : I → Ordinal.{u}} (P : Panel x o) : Diagram k I :=
  ⟨fun i => (x i).V,P.F,P.link,P.mon,P.assoc,P.growth⟩

theorem assemble (x : I → Row k) (o : I → Ordinal.{u})
    (h : ∀ i, ModerateGrowth (x i).V)
    (a : ∀ {i j}, i < j → ∃ F : TensorFunctor (x i).V (x j).V, (x j).ar (o i) = label F)
    (b : ∀ {i j l}, i < j → j < l → Triangle (x i) (x j) (x l) (o i) (o j))
    (c : ∀ {i j l m}, i < j → j < l → l < m →
      Square (x i) (x j) (x l) (x m) (o i) (o j) (o l)) : Nonempty (Panel x o) := by
  let F {i j : I} (h : i < j) := (a h).choose
  have e {i j : I} (h : i < j) : (x j).ar (o i) = label (F h) := (a h).choose_spec
  have w {i j l : I} (h : i < j) (g : j < l) :=
    b h g (F h) (F g) (F (h.trans g)) (e h) (e g) (e (h.trans g))
  let T {i j l : I} (h : i < j) (g : j < l) := (w h g).choose
  have r {i j l : I} (h : i < j) (g : j < l) :
      (x l).cell (o i) (o j) = label (T h g) := (w h g).choose_spec.1
  refine ⟨⟨F,e,T,r,fun u v => (w u v).choose_spec.2,?_,h⟩⟩
  intro i j l m u v p X
  exact c u v p _ _ _ _ _ _ (e u) (e v) (e (u.trans v)) (e p) (e (v.trans p))
    (e (u.trans (v.trans p))) _ _ _ _ (r u v) (r v p) (r (u.trans v) p) (r u (v.trans p)) X

variable {d : Ordinal.{u}} {C : PretannakianCat k}
  {x : ∀ i : Ordinal.{u}, i < d → Row k}

lemma Ready.panel (hx : Ready C x) :
    Nonempty (Panel (fun i : Set.Iio d => x i i.property) Subtype.val) :=
  assemble _ _ (fun i => (hx _ i.property).growth)
    (fun {i j} h => (hx j j.property).arrows i h)
    (fun {_ _ l} h g => (hx l l.property).triangles h g)
    (fun {_ _ _ m} h g p => (hx m m.property).squares h g p)

variable {d : Ordinal.{u}} {C : PretannakianCat k}
  {x : ∀ i : Ordinal.{u}, i < d → Row k}

abbrev front (x : ∀ i : Ordinal.{u}, i < d → Row k) :=
  fun i : Set.Iio d => x i i.property

variable (P : Panel (front x) Subtype.val) (A : Apex (diagram P))

def putRow : Row k where
  V := A.V
  ar a := if h : a < d then label (A.L ⟨a,h⟩) else label (𝟙_ A.V.carrier)
  cell a b := if g : b < d then
    if h : a < b then label (A.iso (i := ⟨a,h.trans g⟩) (j := ⟨b,g⟩) h) else label (𝟙_ A.V.carrier)
    else label (𝟙_ A.V.carrier)

lemma row_ar (i : Set.Iio d) : (putRow P A).ar i = label (A.L i) := by
  simp only [putRow,dif_pos (show i.val < d from i.property)]

lemma row_cell {i j : Set.Iio d} (h : i < j) :
    (putRow P A).cell i j = label (A.iso h) := by
  simp only [putRow,dif_pos (show j.val < d from j.property),dif_pos (show i.val < j.val from h)]

lemma check_triangle {i j : Set.Iio d} (h : i < j) :
    Triangle (front x i) (front x j) (putRow P A) i j := by
  intro R S T hr hs ht
  obtain rfl := read hr (P.ar h)
  obtain rfl := read hs (row_ar P A j)
  obtain rfl := read ht (row_ar P A i)
  exact ⟨A.iso h,row_cell P A h,A.mon h⟩

lemma check_square {i j l : Set.Iio d} (h : i < j) (g : j < l) :
    Square (front x i) (front x j) (front x l) (putRow P A) i j l := by
  intro R S T U V W hr hs ht hu hv hw
  obtain rfl := read hr (P.ar h)
  obtain rfl := read hs (P.ar g)
  obtain rfl := read ht (P.ar (h.trans g))
  obtain rfl := read hu (row_ar P A l)
  obtain rfl := read hv (row_ar P A j)
  obtain rfl := read hw (row_ar P A i)
  intro e f t m he hf ht hm
  obtain rfl := read he (P.cell h g)
  obtain rfl := read hf (row_cell P A g)
  obtain rfl := read ht (row_cell P A (h.trans g))
  obtain rfl := read hm (row_cell P A h)
  exact A.assoc h g

lemma accept (h : Above C A.V) (q : Proper A)
    (hs : ∀ i, (A.L i).IsSurjective) : Good C x (putRow P A) where
  growth := A.hg
  above := h
  arrows a ha := ⟨A.L ⟨a,ha⟩,row_ar P A ⟨a,ha⟩⟩
  onto a ha F hf := by
    obtain rfl := read hf (row_ar P A ⟨a,ha⟩)
    exact hs _
  triangles {a b} h g :=
    check_triangle P A (i := ⟨a,h.trans g⟩) (j := ⟨b,g⟩) h
  squares {a b c} h g p :=
    check_square P A (i := ⟨a,h.trans (g.trans p)⟩) (j := ⟨b,g.trans p⟩) (l := ⟨c,p⟩) h g
  strict p hp F hf := by
    obtain rfl := read hf (row_ar P A p)
    exact q.1 p hp
  cover hi hm X := by
    obtain ⟨i,Y,he⟩ := q.2 hi hm X
    exact ⟨i,A.L i,row_ar P A i,Y,he⟩

theorem extend (hc : ModerateGrowth C) (hn : ∀ T, ModerateGrowth T → Above C T → ¬ Incompressible T)
    (hx : Ready C x) : ∃ r, Good C x r := by
  obtain ⟨P⟩ := hx.panel
  have hf : ∀ {i j} (u : i < j), ((diagram P).F u).IsSurjective := by
    intro i j u
    exact (hx j j.property).onto i u (P.F u) (P.ar u)
  obtain ⟨A,h,q,hs⟩ := cone_step C hc hn (diagram P) (fun i => (hx i i.property).above) hf
  exact ⟨putRow P A,accept P A h q hs⟩

end
end OMA.S_arxiv_2306_09745.Ascent

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Ascent
universe u v w z
noncomputable section

variable {k : Type u} [Field k] {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

variable {C : PretannakianCat k}

def Climb (S : Diagram k Ordinal.{u}) : Prop :=
  (∀ {a b} (h : a < b), (∀ i < b, i ≤ a) → ¬ (S.F h).IsInjective) ∧
    ∀ d, Nonempty (Set.Iio d) → NoMaxOrder (Set.Iio d) →
      ∀ X : (S.D d).carrier, ∃ (i : Ordinal.{u}) (h : i < d) (Y : (S.D i).carrier), Nonempty ((S.F h).functor.obj Y ≅ X)

theorem recursion (hc : ModerateGrowth C) (hn : ∀ T, ModerateGrowth T → Above C T → ¬ Incompressible T) :
    ∃ f : Ordinal.{u} → Row k, ∀ d, Good (d := d) C (fun i _ => f i) (f d) := by
  classical
  let f₀ : Row k := ⟨C,fun _ => label (𝟙_ C.carrier),fun _ _ => label (𝟙_ C.carrier)⟩
  let step (d : Ordinal.{u}) (x : ∀ i, i < d → Row k) : Row k :=
    if h : Ready C x then (extend hc hn h).choose else f₀
  let wf : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) :=
    wellFounded_lt
  let f : Ordinal.{u} → Row k := wf.fix step
  have eq (d : Ordinal.{u}) : f d = step d (fun i _ => f i) := WellFounded.fix_eq _ _ _
  refine ⟨f,?_⟩
  intro d
  induction d using wf.induction with
  | h d ih =>
    have hr : Ready C (d := d) (fun i _ => f i) := ih
    rw [eq d]
    unfold step
    rw [dif_pos hr]
    exact (extend hc hn hr).choose_spec

theorem unbounded (hc : ModerateGrowth C) (hn : ∀ T, ModerateGrowth T → Above C T → ¬ Incompressible T) :
    ∃ S : Diagram k Ordinal.{u}, Climb S := by
  obtain ⟨f,h⟩ := recursion hc hn
  obtain ⟨P⟩ := assemble f id (fun i => (h i).growth)
    (fun {i j} p => (h j).arrows i p)
    (fun {_ _ l} p q => (h l).triangles p q)
    (fun {_ _ _ m} p q r => (h m).squares p q r)
  refine ⟨diagram P,?_,?_⟩
  · intro a b lt ht
    exact (h b).strict ⟨a,lt⟩ (fun i => ht _ i.property) (P.F lt) (P.ar lt)
  intro d hi hm X
  obtain ⟨i,R,hr,Y,he⟩ := (h d).cover hi hm X
  obtain rfl := read hr (P.ar (show i.val < d from i.property))
  exact ⟨i,i.property,Y,he⟩

end
end OMA.S_arxiv_2306_09745.Ascent

open OMA.S_arxiv_2306_09745
#print axioms Ascent.unbounded
