import P21

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

abbrev unitThread (S : System k I) : Thread S where
  obj i := 𝟙_ (S.D i).carrier
  tr h := η (S.F h).functor
  ok := Eventually.of_forall fun i => by
    refine ⟨fun j h => by infer_instance,?_⟩
    intro j l h g
    have he := (S.mon h g).unit
    apply (cancel_epi (ε ((S.F h).functor ⋙ (S.F g).functor))).mp
    rw [← Category.assoc _ ((S.link h g).hom.app _),he,Functor.Monoidal.ε_η]
    simp

abbrev product (X Y : Thread S) : Thread S where
  obj i := X.obj i ⊗ Y.obj i
  tr h := δ (S.F h).functor _ _ ≫ (X.tr h ⊗ₘ Y.tr h)
  ok := by
    filter_upwards [X.ok,Y.ok] with i hx hy
    constructor
    · intro j h
      have := hx.1 j h
      have := hy.1 j h
      infer_instance
    intro j l h g
    have he := (S.mon h g).tensor (X.obj i) (Y.obj i)
    apply (cancel_epi (μ ((S.F h).functor ⋙ (S.F g).functor) (X.obj i) (Y.obj i))).mp
    rw [← Category.assoc _ ((S.link h g).hom.app _),he]
    simp only [Functor.map_comp,Category.assoc,Functor.Monoidal.μ_δ_assoc]
    rw [Functor.LaxMonoidal.comp_μ,Category.assoc,← Functor.map_comp_assoc,
      Functor.Monoidal.μ_δ,(S.F g).functor.map_id,Category.id_comp,← μ_natural_assoc,
      Functor.Monoidal.μ_δ_assoc,tensorHom_comp_tensorHom,hx.2 j l h g,hy.2 j l h g,
      tensorHom_comp_tensorHom]

lemma Event.tensor {f : Family X Y} {g : Family Z W} (hf : Event f) (hg : Event g) :
    Event (X := product X Z) (Y := product Y W) (fun i => f i ⊗ₘ g i) := by
  filter_upwards [hf,hg] with i h k
  intro j p
  rw [← δ_natural_assoc,Category.assoc,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    h j p,k j p]

def tens (f : X ⟶ Y) (g : Z ⟶ W) : product X Z ⟶ product Y W :=
  mk _ ((ev_event f).tensor (ev_event g))

lemma At.tensor {f : X ⟶ Y} {g : Z ⟶ W} {a : Family X Y} {b : Family Z W}
    (h : At f a) (j : At g b) : At (tens f g) (fun i => a i ⊗ₘ b i) := by
  unfold At tens
  filter_upwards [ev_mk _ ((ev_event f).tensor (ev_event g)),h,j] with i he hi hj
  rw [he,hi,hj]

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

lemma Event.inv {a : Family X Y} (h : Event a) [∀ i, IsIso (a i)] :
    Event (X := Y) (Y := X) (fun i => CategoryTheory.inv (a i)) := by
  filter_upwards [h] with i hi
  intro j g
  apply (cancel_epi ((S.F g).functor.map (a i))).mp
  rw [← Category.assoc,← Functor.map_comp,IsIso.hom_inv_id,(S.F g).functor.map_id,Category.id_comp,
    ← Category.assoc _ (Y.tr g),hi j g,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

def makeIso (a : ∀ i, X.obj i ≅ Y.obj i)
    (h : Event (X := X) (Y := Y) (fun i => (a i).hom)) : X ≅ Y where
  hom := mk _ h
  inv := mk _ h.inv
  hom_inv_id := ((at_mk h).comp (at_mk h.inv)).eq (At.ident _) fun _ => IsIso.hom_inv_id _
  inv_hom_id := ((at_mk h.inv).comp (at_mk h)).eq (At.ident _) fun _ => IsIso.inv_hom_id _

def assocEv (X Y Z : Thread S) : product (product X Y) Z ≅ product X (product Y Z) :=
  makeIso (fun i => α_ (X.obj i) (Y.obj i) (Z.obj i)) (Eventually.of_forall fun i j h => by
    simp only [product,Category.assoc,← whiskerLeft_comp_tensorHom,
      ← whiskerRight_comp_tensorHom,associator_naturality,
      Functor.OplaxMonoidal.associativity_assoc])

def leftEv (X : Thread S) : product (unitThread S) X ≅ X :=
  makeIso (fun i => λ_ (X.obj i)) (Eventually.of_forall fun i j h => by
    simp only [product,unitThread]
    rw [Category.assoc,MonoidalCategory.tensorHom_def,Category.assoc,
      leftUnitor_naturality,← Functor.OplaxMonoidal.left_unitality_hom,Category.assoc,Category.assoc])

def rightEv (X : Thread S) : product X (unitThread S) ≅ X :=
  makeIso (fun i => ρ_ (X.obj i)) (Eventually.of_forall fun i j h => by
    simp only [product,unitThread]
    rw [Category.assoc,MonoidalCategory.tensorHom_def',Category.assoc,
      rightUnitor_naturality,← Functor.OplaxMonoidal.right_unitality_hom,Category.assoc,Category.assoc])

def braidEv (X Y : Thread S) : product X Y ≅ product Y X :=
  makeIso (fun i => β_ (X.obj i) (Y.obj i)) (Eventually.of_forall fun i j h => by
    simp only [product,Functor.map_braiding,Category.assoc,Functor.Monoidal.μ_δ_assoc,
      BraidedCategory.braiding_naturality])

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

instance shape (S : System k I) : MonoidalCategoryStruct (Thread S) where
  tensorObj := product
  tensorHom := tens
  whiskerLeft X _ _ f := tens (𝟙 X) f
  whiskerRight f Y := tens f (𝟙 Y)
  tensorUnit := unitThread S
  associator := assocEv
  leftUnitor := leftEv
  rightUnitor := rightEv

lemma At.wl {a : Family X Y} {f : X ⟶ Y} (h : At f a) (Z : Thread S) :
    At (Z ◁ f) (fun i => Z.obj i ◁ a i) := by
  have e := (At.ident Z).tensor h
  simp only [id_tensorHom] at e
  exact e

lemma At.wr {a : Family X Y} {f : X ⟶ Y} (h : At f a) (Z : Thread S) :
    At (f ▷ Z) (fun i => a i ▷ Z.obj i) := by
  have e := h.tensor (At.ident Z)
  simp only [tensorHom_id] at e
  exact e

lemma At.assoc (X Y Z : Thread S) :
    At (α_ X Y Z).hom (fun i => (α_ (X.obj i) (Y.obj i) (Z.obj i)).hom) := at_mk _

lemma At.left (X : Thread S) :
    At (λ_ X).hom (fun i => (λ_ (X.obj i)).hom) := at_mk _

lemma At.right (X : Thread S) :
    At (ρ_ X).hom (fun i => (ρ_ (X.obj i)).hom) := at_mk _

instance mon (S : System k I) : MonoidalCategory (Thread S) where
  tensorHom_def {X Y Z W} f g :=
    ((of_ev f).tensor (of_ev g)).eq (((of_ev f).wr Z).comp ((of_ev g).wl Y))
      fun i => MonoidalCategory.tensorHom_def _ _
  id_tensorHom_id X Y :=
    ((At.ident X).tensor (At.ident Y)).eq (At.ident _) (fun i => id_tensorHom_id _ _)
  tensorHom_comp_tensorHom f g p q :=
    (((of_ev f).tensor (of_ev g)).comp ((of_ev p).tensor (of_ev q))).eq
      (((of_ev f).comp (of_ev p)).tensor ((of_ev g).comp (of_ev q)))
      fun _ => tensorHom_comp_tensorHom _ _ _ _
  whiskerLeft_id X Y := ((At.ident Y).wl X).eq (At.ident _) fun _ => whiskerLeft_id _ _
  id_whiskerRight X Y := ((At.ident X).wr Y).eq (At.ident _) fun _ => id_whiskerRight _ _
  associator_naturality {X Y Z X' Y' Z'} f g h :=
    ((((of_ev f).tensor (of_ev g)).tensor (of_ev h)).comp (At.assoc X' Y' Z')).eq
      ((At.assoc X Y Z).comp ((of_ev f).tensor ((of_ev g).tensor (of_ev h))))
      fun _ => associator_naturality _ _ _
  leftUnitor_naturality {X Y} f :=
    (((of_ev f).wl (unitThread S)).comp (At.left Y)).eq
      ((At.left X).comp (of_ev f)) fun _ => leftUnitor_naturality _
  rightUnitor_naturality {X Y} f :=
    (((of_ev f).wr (unitThread S)).comp (At.right Y)).eq
      ((At.right X).comp (of_ev f)) fun _ => rightUnitor_naturality _
  pentagon W X Y Z :=
    (((At.assoc W X Y).wr Z).comp
      ((At.assoc W (product X Y) Z).comp ((At.assoc X Y Z).wl W))).eq
      ((At.assoc (product W X) Y Z).comp (At.assoc W X (product Y Z)))
      fun _ => pentagon _ _ _ _
  triangle X Y :=
    ((At.assoc X (unitThread S) Y).comp ((At.left Y).wl X)).eq
      ((At.right X).wr Y) fun _ => triangle _ _

end
end OMA.S_arxiv_2306_09745.Towers

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Towers

universe u

noncomputable section

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

variable {S : System k I} {X Y Z W : Thread S}

lemma At.aInv [Nonempty I] (X Y Z : Thread S) :
    At (α_ X Y Z).inv (fun i => (α_ (X.obj i) (Y.obj i) (Z.obj i)).inv) := by
  change At (assocEv X Y Z).inv _
  have e := (at_mk (show Event (X := product (product X Y) Z) (Y := product X (product Y Z)) (fun i => (α_ (X.obj i) (Y.obj i) (Z.obj i)).hom) from (At.assoc X Y Z).event).inv)
  filter_upwards [e] with i hi
  exact hi.trans (by simp)

lemma At.br (X Y : Thread S) :
    At (braidEv X Y).hom (fun i => (β_ (X.obj i) (Y.obj i)).hom) := at_mk _

instance braid [Nonempty I] (S : System k I) : BraidedCategory (Thread S) where
  braiding := braidEv
  braiding_naturality_right X {Y Z} f :=
    (((of_ev f).wl X).comp (At.br X Z)).eq
      ((At.br X Y).comp ((of_ev f).wr X)) fun _ => BraidedCategory.braiding_naturality_right _ _
  braiding_naturality_left {X Y} f Z :=
    (((of_ev f).wr Z).comp (At.br Y Z)).eq
      ((At.br X Z).comp ((of_ev f).wl Z)) fun _ => BraidedCategory.braiding_naturality_left _ _
  hexagon_forward X Y Z :=
    ((At.assoc X Y Z).comp ((At.br X (product Y Z)).comp (At.assoc Y Z X))).eq
      (((At.br X Y).wr Z).comp ((At.assoc Y X Z).comp ((At.br X Z).wl Y)))
      fun _ => BraidedCategory.hexagon_forward _ _ _
  hexagon_reverse X Y Z :=
    ((At.aInv X Y Z).comp ((At.br (product X Y) Z).comp (At.aInv Z X Y))).eq
      (((At.br Y Z).wl X).comp ((At.aInv X Z Y).comp ((At.br X Z).wr Y)))
      fun _ => BraidedCategory.hexagon_reverse _ _ _

instance symmTC [Nonempty I] (S : System k I) : SymmetricCategory (Thread S) where
  symmetry X Y := ((At.br X Y).comp (At.br Y X)).eq (At.ident _)
    fun _ => SymmetricCategory.symmetry _ _

instance preaddTC (S : System k I) : MonoidalPreadditive (Thread S) where
  whiskerLeft_zero {X Y Z} := ((At.zero Y Z).wl X).eq (At.zero _ _) (fun _ => by simp)
  zero_whiskerRight {Z X Y} := ((At.zero X Y).wr Z).eq (At.zero _ _) (fun _ => by simp)
  whiskerLeft_add {X Y Z} f g :=
    (((of_ev f).add (of_ev g)).wl X).eq (((of_ev f).wl X).add ((of_ev g).wl X)) fun _ => by simp
  add_whiskerRight {Z X Y} f g :=
    (((of_ev f).add (of_ev g)).wr Z).eq (((of_ev f).wr Z).add ((of_ev g).wr Z)) fun _ => by simp

instance linTC (S : System k I) : MonoidalLinear k (Thread S) where
  whiskerLeft_smul X {_ _} r f :=
    (((of_ev f).smul r).wl X).eq (((of_ev f).wl X).smul r) fun _ => by simp
  smul_whiskerRight r {_ _} f X :=
    (((of_ev f).smul r).wr X).eq (((of_ev f).wr X).smul r) fun _ => by simp

end
end OMA.S_arxiv_2306_09745.Towers

open OMA.S_arxiv_2306_09745
#print axioms Towers.symmTC
#print axioms Towers.linTC
