import Mathlib.LinearAlgebra.Multilinear.Curry
import P16

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur MatrixTests ConeTests FreeTests.Quotients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

lemma descend (p : P.functor.obj X ⟶ 𝟙_ B.carrier) :
    ∃ (Y : A.carrier) (q : X ⟶ Y),
      ∀ (Z : A.carrier) (f : Z ⟶ X), f ≫ q = 0 ↔ P.functor.map f ≫ p = 0 := by
  have := (A.isPretannakian.finiteLength X).2
  let R : Set (Subobject X) := {s | ∃ (Y : A.carrier) (g : Y ⟶ X),
      P.functor.map g ≫ p = 0 ∧ imageSubobject g = s}
  have hr : R.Nonempty := ⟨_,X,0,by simp,rfl⟩
  obtain ⟨_,⟨Y,g,hg,rfl⟩,hm⟩ := wellFounded_gt.has_min R hr
  refine ⟨_,cokernel.π g,fun Z f => ⟨fun hf => ?_,fun hf => ?_⟩⟩
  · have h := CokernelCofork.mapIsColimit _ (cokernelIsCokernel g) P.functor
    let s := CokernelCofork.ofπ p hg
    let z : P.functor.obj (cokernel g) ⟶ 𝟙_ B.carrier := h.desc s
    have he : P.functor.map (cokernel.π g) ≫ z = p := h.fac s WalkingParallelPair.one
    rw [← he,← Category.assoc,← Functor.map_comp,hf,Functor.map_zero,zero_comp]
  let b := biprod.desc g f
  have hu : P.functor.map b ≫ p = 0 := by
    have he : b = biprod.fst ≫ g + biprod.snd ≫ f := by ext <;> simp [b]
    rw [he,Functor.map_add,Preadditive.add_comp,Functor.map_comp,Functor.map_comp,
      Category.assoc,Category.assoc,hf,hg,comp_zero,comp_zero,zero_add]
  have hle : imageSubobject g ≤ imageSubobject b := by
    apply (below_iff g b).mp
    intro T v hv
    rw [← show biprod.inl ≫ b = g from biprod.inl_desc _ _,Category.assoc,hv,comp_zero]
  have he := hle.eq_or_lt.resolve_right (hm _ (show imageSubobject b ∈ R from ⟨_,b,hu,rfl⟩))
  rw [← show biprod.inr ≫ b = f from biprod.inr_desc _ _,Category.assoc,
      (below_iff b g).mpr he.ge _ _ (cokernel.condition g),comp_zero]

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur MatrixTests ConeTests FreeTests.Quotients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

lemma lump (S : Set (Tests P.functor)) (hs : S.Finite) :
    ∃ (X : A.carrier) (p : P.functor.obj X ⟶ 𝟙_ B.carrier),
      ∀ a ∈ S, ∃ i : a.left ⟶ X, P.functor.map i ≫ p = a.hom := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨𝟙_ A.carrier,0,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨X,p,hp⟩ := ih
    refine ⟨a.left ⊞ X,P.functor.map biprod.fst ≫ a.hom + P.functor.map biprod.snd ≫ p,?_⟩
    rintro b (rfl|hb)
    · exact ⟨biprod.inl,by simp [Preadditive.comp_add,← Functor.map_comp_assoc]⟩
    obtain ⟨i,hi⟩ := hp b hb
    exact ⟨i ≫ biprod.inr,by
      rw [Functor.map_comp,Category.assoc]
      simp [Preadditive.comp_add,← Functor.map_comp_assoc,hi]⟩

abbrev comparison := forget P.functor ⋙ G.functor

lemma family (S : Set (Tests P.functor)) (hs : S.Finite) :
    ∃ (T : D.carrier) (t : ∀ a, (comparison P G).obj a ⟶ T),
      Compatible (comparison P G) S t ∧ ∀ a ∈ S, a.hom ≠ 0 → t a ≠ 0 := by
  classical
  obtain ⟨X,p,hp⟩ := lump P S hs
  obtain ⟨Y,q,hq⟩ := descend P p
  have hh (a : Tests P.functor) :
      ∃ i : a.left ⟶ X, a ∈ S → P.functor.map i ≫ p = a.hom := by
    by_cases ha : a ∈ S
    · obtain ⟨i,h⟩ := hp a ha
      exact ⟨i,fun _ => h⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose i hi using hh
  refine ⟨G.functor.obj Y,fun a => G.functor.map (i a ≫ q),?_,?_⟩
  · intro a ha b hb f
    change G.functor.map f.left ≫ G.functor.map (i b ≫ q) = G.functor.map (i a ≫ q)
    rw [← Functor.map_comp]
    apply congrArg (fun g : a.left ⟶ Y => G.functor.map g)
    rw [← Category.assoc,← sub_eq_zero,← Preadditive.sub_comp,hq]
    rw [Functor.map_sub,Preadditive.sub_comp,Functor.map_comp,Category.assoc,hi b hb,
      hi a ha,CostructuredArrow.w,sub_self]
  intro a ha h₀ h
  change G.functor.map (i a ≫ q) = 0 at h
  have := tensor_faithful G
  have he : i a ≫ q = 0 := G.functor.map_injective (by rw [h,Functor.map_zero])
  exact h₀ ((hi a ha).symm.trans ((hq _ _).mp he))

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur MatrixTests ConeTests FreeTests.Quotients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

lemma power_nonzero (W : Tests P.functor) (h : W.hom ≠ 0) (n : ℕ) :
    (tensorPower W n).hom ≠ 0 := by
  induction n with
  | zero =>
    change η P.functor ≠ 0
    exact fun e => nonzero_unit B (IsZero.of_epi_eq_zero _ e)
  | succ n ih =>
    intro he
    change δ P.functor _ _ ≫ ((tensorPower W n).hom ⊗ₘ W.hom) ≫ (λ_ _).hom = 0 at he
    apply tensor_ne_zero B ih h
    apply (cancel_mono (λ_ _).hom).mp
    apply (cancel_epi (δ P.functor _ _)).mp
    rw [he,zero_comp,comp_zero]

lemma survive (W : Tests P.functor) (h : W.hom ≠ 0) (n : ℕ) :
    ¬ Vanish (comparison P G) (power (whole (comparison P G) W) n) := by
  let L := comparison P G
  rintro ⟨S,hs,hz⟩
  obtain ⟨T,t,ht,h1⟩ := family P G _ (hs.insert (tensorPower W n))
  apply h1 _ (Set.mem_insert _ _) (power_nonzero P W h n)
  have he := hz T t (ht.mono (Set.subset_insert _ _))
  change (powerMap (𝟙 (L.obj W)) n ≫ (powerComparison L W n).hom) ≫ t (tensorPower W n) = 0 at he
  have := powerMap_epi (𝟙 (L.obj W)) n
  apply (cancel_epi (powerMap (𝟙 (L.obj W)) n ≫ (powerComparison L W n).hom)).mp
  rw [he,comp_zero]

lemma finite_live [IsAlgClosed k] (hn : Nilpotence.MN D)
    (W : Tests P.functor) (h : W.hom ≠ 0) (S : Set (Tests P.functor)) (hs : S.Finite) :
    ∃ t : ∀ X : Tests P.functor, G.functor.obj X.left ⟶ 𝟙_ D.carrier,
      (∀ (X Y : Tests P.functor) (f : X ⟶ Y), G.functor.map f.left ≫ t Y = t X) ∧
      ε G.functor ≫ t (𝟙_ (Tests P.functor)) = 𝟙 _ ∧ t W ≠ 0 ∧
      ∀ X ∈ S, ∀ Y ∈ S, μ G.functor X.left Y.left ≫ t (X ⊗ Y) =
        (t X ⊗ₘ t Y) ≫ (λ_ _).hom := by
  obtain ⟨t,ht,hu,hw,hm⟩ := preserve hn W
    (fun n => survive P G _ (power_nonzero P W h n)) S hs
  refine ⟨t,ht,?_,hw,?_⟩
  · change (ε G.functor ≫ G.functor.map (𝟙 (𝟙_ A.carrier))) ≫ _ = _ at hu
    rw [G.functor.map_id,Category.comp_id] at hu
    exact hu
  intro X hx Y hy
  have hh := hm X hx Y hy
  change (μ G.functor X.left Y.left ≫ G.functor.map (𝟙 _)) ≫ t (X ⊗ Y) = _ at hh
  rw [G.functor.map_id,Category.comp_id] at hh
  exact hh

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur MatrixTests ConeTests FreeTests.Quotients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

abbrev Form (P : TensorFunctor A B) (X : A.carrier) :=
  P.functor.obj X ⟶ 𝟙_ B.carrier

def mix (a : Form P X) (b : Form P Y) : Form P (X ⊗ Y) :=
  δ P.functor X Y ≫ (a ⊗ₘ b) ≫ (λ_ _).hom

abbrev test (a : Form P X) : Tests P.functor := CostructuredArrow.mk a

structure Family where
  app : ∀ X, Form P X →ₗ[k] Form G X
  natural : ∀ {X Y} (f : X ⟶ Y) (a : Form P Y),
    app X (P.functor.map f ≫ a) = G.functor.map f ≫ app Y a
  unit : app _ (η P.functor) = η G.functor

variable {P G}

def Family.product (t : Family P G) (a b : Tests P.functor) : Prop :=
  t.app _ (mix P a.hom b.hom) = mix G (t.app _ a.hom) (t.app _ b.hom)

def formAt (t : ∀ X : Tests P.functor, G.functor.obj X.left ⟶ 𝟙_ D.carrier)
    (X : A.carrier) (a : Form P X) : Form G X := t (test P a)

theorem as_family (t : ∀ X : Tests P.functor, G.functor.obj X.left ⟶ 𝟙_ D.carrier)
    (ht : ∀ (X Y : Tests P.functor) (f : X ⟶ Y), G.functor.map f.left ≫ t Y = t X)
    (hu : ε G.functor ≫ t (𝟙_ (Tests P.functor)) = 𝟙 _) :
    ∃ e : Family P G, ∀ X : Tests P.functor, e.app X.left X.hom = t X := by
  have h {X Y : A.carrier} (f : X ⟶ Y) (b : Form P Y) :
      formAt t X (P.functor.map f ≫ b) = G.functor.map f ≫ formAt t Y b :=
    (ht _ (test P b) (CostructuredArrow.homMk (f' := test P b)
      (f := test P (P.functor.map f ≫ b)) f rfl)).symm
  have ha (X : A.carrier) (a b : Form P X) :
      formAt t X (a+b) = formAt t X a + formAt t X b := by
    let d : Form P (X ⊞ X) := P.functor.map biprod.fst ≫ a + P.functor.map biprod.snd ≫ b
    have h₁ : P.functor.map biprod.inl ≫ d = a := by
      simp [d,Preadditive.comp_add,← Functor.map_comp_assoc]
    have h₂ : P.functor.map biprod.inr ≫ d = b := by
      simp [d,Preadditive.comp_add,← Functor.map_comp_assoc]
    have he := h (biprod.inl + biprod.inr) d
    rw [Functor.map_add,Preadditive.add_comp,h₁,h₂,Functor.map_add,Preadditive.add_comp,
      ← h,← h _ d,h₁,h₂] at he
    exact he
  have hs (X : A.carrier) (c : k) (a : Form P X) :
      formAt t X (c • a) = c • formAt t X a := by
    have he := h (c • 𝟙 X) a
    simpa using he
  have h₁ : formAt t _ (η P.functor) = η G.functor := by
    apply (cancel_epi (ε G.functor)).mp
    rw [Functor.Monoidal.ε_η]
    exact hu
  exact ⟨⟨fun X => ⟨⟨formAt t X,ha X⟩,hs X⟩,h,h₁⟩,fun X => rfl⟩

theorem family_at [IsAlgClosed k] (hn : Nilpotence.MN D)
    (W : Tests P.functor) (h : W.hom ≠ 0) (S : Set (Tests P.functor)) (hs : S.Finite) :
    ∃ t : Family P G, t.app _ W.hom ≠ 0 ∧ ∀ X ∈ S, ∀ Y ∈ S, t.product X Y := by
  obtain ⟨t,ht,hu,hw,hm⟩ := finite_live P G hn W h S hs
  obtain ⟨e,he⟩ := as_family t ht hu
  refine ⟨e,by rw [he]; exact hw,?_⟩
  intro X hx Y hy
  unfold Family.product
  change e.app (X ⊗ Y).left (X ⊗ Y).hom = _
  rw [he,he,he,mix,← hm X hx Y hy]
  exact (Functor.Monoidal.δ_μ_assoc G.functor X.left Y.left (t (X ⊗ Y))).symm

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur MatrixTests ConeTests FreeTests.Quotients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

open MonoidalPreadditive MonoidalLinear

def mixer (X Y : A.carrier) : Form P X →ₗ[k] Form P Y →ₗ[k] Form P (X ⊗ Y) where
  toFun a :=
    { toFun := mix P a
      map_add' := by
        intros
        simp only [mix,MonoidalCategory.tensorHom_def,whiskerLeft_add,
          Preadditive.add_comp,Preadditive.comp_add]
      map_smul' := by
        intros
        simp only [mix,MonoidalCategory.tensorHom_def,whiskerLeft_smul,
          Linear.smul_comp,Linear.comp_smul,RingHom.id_apply] }
  map_add' := by
    intros
    ext
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,mix,
      MonoidalCategory.tensorHom_def,add_whiskerRight,Preadditive.add_comp,Preadditive.comp_add]
  map_smul' := by
    intros
    ext
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,mix,
      MonoidalCategory.tensorHom_def,smul_whiskerRight,Linear.smul_comp,Linear.comp_smul,RingHom.id_apply]

def chain (X : A.carrier) : (n : ℕ) →
    MultilinearMap k (fun _ : Fin n => Form P X) (Form P (tensorPower X n))
  | 0 => MultilinearMap.constOfIsEmpty k (fun _ : Fin 0 => Form P X) (η P.functor)
  | n+1 => MultilinearMap.uncurryRight (M := fun _ : Fin (n+1) => Form P X)
    ((mixer P (tensorPower X n) X).compMultilinearMap (chain X n))

lemma chain_step (n : ℕ) (a : Fin (n+1) → Form P X) :
    chain P X (n+1) a =
      mix P (chain P X n (fun i => a i.castSucc)) (a (Fin.last n)) := by
  rw [chain]
  rfl

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur MatrixTests ConeTests FreeTests.Quotients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

variable {P G} {m : ℕ}

lemma one_slot (b : Module.Basis (Fin m) k (Form P X)) (i : Fin m) :
    ∃ (T : B.carrier) (f : T ⟶ P.functor.obj X), ∀ j, f ≫ b j ≠ 0 ↔ i = j := by
  obtain ⟨U,p,e,q,hp,hq,_,hd,ho⟩ := Nilpotence.coordinates B b
  refine ⟨_,pullback.fst p (e i),fun j => ?_⟩
  rw [← hq,← Category.assoc,pullback.condition,Category.assoc]
  constructor
  · exact fun h => Classical.byContradiction fun hij => h (by rw [ho i j hij,comp_zero])
  · rintro rfl
    rw [hd,Category.comp_id]
    exact fun hz => nonzero_unit B (IsZero.of_epi_eq_zero _ hz)

lemma product_test {X Y : A.carrier} {T U : B.carrier}
    (f : T ⟶ P.functor.obj X) (g : U ⟶ P.functor.obj Y)
    (a : Form P X) (b : Form P Y) :
    ((f ⊗ₘ g) ≫ μ P.functor X Y) ≫ mix P a b ≠ 0 ↔ f ≫ a ≠ 0 ∧ g ≫ b ≠ 0 := by
  rw [mix,Category.assoc,Functor.Monoidal.μ_δ_assoc,tensorHom_comp_tensorHom_assoc,
    ne_eq,← show (0 : T ⊗ U ⟶ 𝟙_ B.carrier ⊗ 𝟙_ B.carrier) ≫ (λ_ _).hom = 0 from zero_comp,cancel_mono]
  constructor
  · intro h
    constructor <;> intro e <;> apply h <;> simp [e,MonoidalCategory.tensorHom_def]
  · exact fun h => tensor_ne_zero B h.1 h.2

lemma isolate (b : Module.Basis (Fin m) k (Form P X)) (n : ℕ) (v : Fin n → Fin m) :
    ∃ (T : B.carrier) (f : T ⟶ P.functor.obj (tensorPower X n)),
      ∀ w : Fin n → Fin m, f ≫ chain P X n (b ∘ w) ≠ 0 ↔ v = w := by
  induction n with
  | zero =>
    refine ⟨_,ε P.functor,fun w => ⟨fun _ => Subsingleton.elim _ _,fun _ => ?_⟩⟩
    change ε P.functor ≫ η P.functor ≠ 0
    rw [Functor.Monoidal.ε_η]
    exact fun e => nonzero_unit B (IsZero.of_mono_eq_zero _ e)
  | succ n ih =>
    obtain ⟨T,f,hf⟩ := ih (fun i => v i.castSucc)
    obtain ⟨U,g,hg⟩ := one_slot b (v (Fin.last n))
    refine ⟨T ⊗ U,(f ⊗ₘ g) ≫ μ P.functor _ _,fun w => ?_⟩
    rw [chain_step]
    refine (product_test f g (chain P X n (b ∘ fun i => w i.castSucc)) (b (w (Fin.last n)))).trans ?_
    rw [hf,hg]
    constructor
    · intro h
      funext i
      cases i using Fin.lastCases with
      | last => exact h.2
      | cast j => exact congrFun h.1 j
    · rintro rfl; exact ⟨rfl,rfl⟩

def alternating (P : TensorFunctor A B) (X : A.carrier) (n : ℕ) :=
  (chain P X n).alternatization

theorem alt_ne (b : Module.Basis (Fin m) k (Form P X)) :
    alternating P X m b ≠ 0 := by
  obtain ⟨T,f,hf⟩ := isolate b m id
  intro hz
  have he := congrArg (f ≫ ·) hz
  rw [alternating,MultilinearMap.alternatization_apply,Preadditive.comp_sum,comp_zero,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin m))] at he
  · rw [map_one,one_smul,MultilinearMap.domDomCongr_apply] at he
    exact (hf id).mpr rfl he
  · intro σ _ hσ
    rw [MultilinearMap.domDomCongr_apply]
    have h : f ≫ chain P X m (b ∘ σ) = 0 := by
      by_contra hh
      exact hσ (Equiv.ext (fun i => congrFun ((hf σ).mp hh).symm i))
    change f ≫ (Equiv.Perm.sign σ • chain P X m (b ∘ σ)) = 0
    simp [Units.smul_def,h]
  simp

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur MatrixTests ConeTests FreeTests.Quotients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

variable {P G} {n : ℕ}

def Verified (t : Family P G) (S : Set (Tests P.functor)) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, t.product X Y

lemma Verified.mono {t : Family P G} {S T : Set (Tests P.functor)}
    (h : Verified t S) (e : T ⊆ S) : Verified t T :=
  fun X hx Y hy => h X (e hx) Y (e hy)

lemma check_chain (G : TensorFunctor A D) (b : Fin n → Form P X) :
    ∃ S : Set (Tests P.functor), S.Finite ∧ ∀ (t : Family P G), Verified t S →
      t.app _ (chain P X n b) = chain G X n (t.app X ∘ b) := by
  induction n with
  | zero =>
    refine ⟨∅,Set.finite_empty,fun t _ => ?_⟩
    rw [chain,chain]
    exact t.unit
  | succ n ih =>
    let c := fun i : Fin n => b i.castSucc
    obtain ⟨S,hs,h⟩ := ih c
    let u := test P (chain P X n c)
    let v := test P (b (Fin.last n))
    refine ⟨insert u (insert v S),(hs.insert _).insert _,fun t ht => ?_⟩
    have hm := ht u (Set.mem_insert _ _) v (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [chain_step,chain_step]
    refine Eq.trans hm ?_
    change mix G (t.app _ (chain P X n c)) (t.app X (b (Fin.last n))) = _
    rw [h t (ht.mono (by grind))]
    rfl

lemma check_alt (G : TensorFunctor A D) (b : Fin n → Form P X) :
    ∃ S : Set (Tests P.functor), S.Finite ∧ ∀ (t : Family P G), Verified t S →
      t.app _ (alternating P X n b) = alternating G X n (t.app X ∘ b) := by
  choose S hs h using fun σ : Equiv.Perm (Fin n) => check_chain G (b ∘ σ)
  refine ⟨_,Set.finite_iUnion hs,fun t ht => ?_⟩
  rw [alternating,alternating,MultilinearMap.alternatization_apply,
    MultilinearMap.alternatization_apply,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [MultilinearMap.domDomCongr_apply,MultilinearMap.domDomCongr_apply]
  simp only [Units.smul_def,map_zsmul]
  exact congrArg (fun y => (Equiv.Perm.sign σ : ℤ) • y)
    (h σ t (ht.mono (Set.subset_iUnion S σ)))

theorem detect_basis (G : TensorFunctor A D) (b : Module.Basis (Fin n) k (Form P X)) :
    ∃ (W : Tests P.functor) (S : Set (Tests P.functor)), W.hom ≠ 0 ∧ S.Finite ∧
      ∀ t : Family P G, Verified t S → t.app _ W.hom ≠ 0 → Function.Injective (t.app X) := by
  obtain ⟨S,hs,h⟩ := check_alt G (P := P) b
  refine ⟨test P (alternating P X n b),S,alt_ne b,hs,fun t ht hn => ?_⟩
  apply LinearMap.injective_of_linearIndependent b.span_eq
  by_contra h₀
  exact hn ((h t ht).trans ((alternating G X n).map_linearDependent _ h₀))

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur MatrixTests ConeTests FreeTests.Quotients
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

open FiberTests

lemma mix_ne (a : Form P X) (b : Form P Y) :
    mix P a b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  have h := product_test (P := P) (𝟙 _) (𝟙 _) a b
  rw [id_tensorHom_id,Category.id_comp,Category.id_comp,Category.id_comp] at h
  rwa [ne_eq,← cancel_epi (μ P.functor _ _),comp_zero]

lemma detect_finite (L : Set A.carrier) (hl : L.Finite) :
    ∃ (W : Tests P.functor) (S : Set (Tests P.functor)), W.hom ≠ 0 ∧ S.Finite ∧
      ∀ t : Family P G, Verified t S → t.app _ W.hom ≠ 0 →
      ∀ X ∈ L, Function.Injective (t.app X) := by
  induction L, hl using Set.Finite.induction_on with
  | empty =>
    exact ⟨testUnit P.functor,∅,fun h =>
      nonzero_unit B (IsZero.of_epi_eq_zero (η P.functor) h),Set.finite_empty,by simp⟩
  | @insert X L _ _ ih =>
    have : FiniteDimensional k (Form P X) := finite_to_unit B _
    obtain ⟨W,S,hw,hs,h⟩ := detect_basis G (P := P) (X := X) (Module.finBasis k _)
    obtain ⟨V,U,hv,hu,g⟩ := ih
    refine ⟨test P (mix P W.hom V.hom),insert W (insert V (S ∪ U)),
      (mix_ne P _ _).mpr ⟨hw,hv⟩,((hs.union hu).insert _).insert _,fun t ht he => ?_⟩
    have hm := ht W (Set.mem_insert _ _) V (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hz := (mix_ne G _ _).mp (fun e => he (Eq.trans hm e))
    rintro Y (rfl|hy)
    · exact h t (ht.mono (by grind)) hz.1
    exact g t (ht.mono (by grind)) hz.2 Y hy

theorem injective_on [IsAlgClosed k] (hn : Nilpotence.MN D)
    (L : Set A.carrier) (hl : L.Finite) (S : Set (Tests P.functor)) (hs : S.Finite) :
    ∃ t : Family P G, Verified t S ∧ ∀ X ∈ L, Function.Injective (t.app X) := by
  obtain ⟨W,U,hw,hu,h⟩ := detect_finite P G L hl
  obtain ⟨t,ht,hg⟩ := family_at (G := G) hn W hw _ (hu.union hs)
  have hh : Verified t (U ∪ S) := hg
  exact ⟨t,hh.mono Set.subset_union_right,h t (hh.mono Set.subset_union_left) ht⟩

theorem rank_le [IsAlgClosed k] (hn : Nilpotence.MN D) (X : A.carrier) :
    Module.finrank k (Form P X) ≤ Module.finrank k (Form G X) := by
  have : FiniteDimensional k (Form G X) := finite_to_unit D _
  obtain ⟨t,_,h⟩ := injective_on P G hn _ (Set.finite_singleton X) _ Set.finite_empty
  exact LinearMap.finrank_le_finrank_of_injective (h X rfl)

theorem rank_eq [IsAlgClosed k] (hb : Nilpotence.MN B) (hd : Nilpotence.MN D) (X : A.carrier) :
    Module.finrank k (Form P X) = Module.finrank k (Form G X) :=
  le_antisymm (rank_le P G hd X) (rank_le G P hb X)

end
end OMA.S_arxiv_2306_09745.Correspondence

open OMA.S_arxiv_2306_09745
#print axioms Correspondence.rank_eq
