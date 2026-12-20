import P14

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Visibility
universe u

noncomputable section

open Schur
open TopNorm Nilpotence
variable {k : Type u} [Field k] {C D : PretannakianCat k}
  {X Y : C.carrier} {U V W L : D.carrier} {n : ℕ}
  (F : TensorFunctor C D)

def Blind (p : U ⟶ W) : Prop :=
  ∀ (X : C.carrier) (g : F.functor.obj X ⟶ U), g ≫ p = 0

def Hit (U : D.carrier) : Prop :=
  ∀ (W : D.carrier) (p : U ⟶ W), Blind F p → p = 0

variable {F} {p : U ⟶ W}

lemma Blind.pre (h : Blind F p) (g : V ⟶ U) : Blind F (g ≫ p) :=
  fun X f => by rw [← Category.assoc,h]

lemma Hit.erase (h : Hit F V) (hp : Blind F p) (g : V ⟶ U) : g ≫ p = 0 :=
  h _ _ (hp.pre g)

lemma Blind.left_free (h : Blind F p) (X : C.carrier) : Blind F (F.functor.obj X ◁ p) := by
  intro Y g
  let _ := imagePair F.functor X
  let e := tensorLeftHomEquiv (F.functor.obj Y) (F.functor.obj X) (F.functor.obj (Xᘁ)) U
  let e' := tensorLeftHomEquiv (F.functor.obj Y) (F.functor.obj X) (F.functor.obj (Xᘁ)) W
  have hz : e.symm g ≫ p = 0 := by
    apply (cancel_epi (δ F.functor (Xᘁ) Y)).mp
    rw [← Category.assoc,comp_zero,h]
  have hh := congrArg e' hz
  dsimp only [e,e'] at hh
  rw [tensorLeftHomEquiv_naturality,Equiv.apply_symm_apply] at hh
  simpa [tensorLeftHomEquiv] using hh

lemma Blind.left (h : Blind F p) (i : V ⟶ F.functor.obj X) [Mono i] : Blind F (V ◁ p) := by
  intro Y g
  have := monic i (𝟙 W)
  rw [tensorHom_id] at this
  apply (cancel_mono (i ▷ W)).mp
  rw [Category.assoc,whisker_exchange,← Category.assoc,h.left_free,zero_comp]

lemma Blind.power (h : Blind F p) (i : V ⟶ F.functor.obj X) [Mono i] (n : ℕ) :
    Blind F (tensorPower V n ◁ p) := by
  have := powerMap_mono i n
  exact h.left (powerMap i n ≫ (powerComparison F.functor X n).hom)

lemma Hit.of_epi (h : Hit F V) (e : V ⟶ U) [Epi e] : Hit F U := by
  intro W p hp
  apply (cancel_epi e).mp
  rw [comp_zero,h.erase hp]

lemma unit_hit (F : TensorFunctor C D) : Hit F (𝟙_ D.carrier) := by
  intro W p hp
  apply (cancel_epi (η F.functor)).mp
  rw [comp_zero,hp]

lemma Hit.head (h : Hit F V) (H : ConeTests.Head U) : Hit F (V ⊗ H.U) := by
  have hh : Hit F (V ⊗ 𝟙_ D.carrier) := h.of_epi (ρ_ V).inv
  intro W p hp
  have he := congrArg (fun z => V ◁ z ≫ p) H.total
  simp only [whiskerLeft_sum,Preadditive.sum_comp,MonoidalCategory.whiskerLeft_comp,
    Category.assoc,hh.erase hp,comp_zero,Finset.sum_const_zero,whiskerLeft_id,Category.id_comp] at he
  exact he.symm

lemma even_iso (h : (β_ V V).hom = 𝟙 _) (q : V ⟶ W) (hq : q ≠ 0) [Epi q] : IsIso q := by
  suffices Mono q from isIso_of_mono_of_epi _
  apply Preadditive.mono_of_isZero_kernel
  apply IsZero.of_mono_eq_zero (kernel.ι q)
  by_contra hn
  apply tensor_ne_zero D hn hq
  have ht := BraidedCategory.braiding_naturality (𝟙 V) q
  rw [h,Category.id_comp] at ht
  have he := congrArg ((kernel.ι q ⊗ₘ 𝟙 V) ≫ ·) ht
  rw [tensorHom_comp_tensorHom,kernel.condition,Category.comp_id,← Category.assoc,
    tensorHom_comp_tensorHom,Category.comp_id,Category.id_comp] at he
  apply (cancel_mono (β_ V W).hom).mp
  rw [he,zero_comp]
  simp

lemma even_trivial (hn : MN D) (h : (β_ V V).hom = 𝟙 _) (hv : ¬ IsZero V) :
    Nonempty (V ≅ 𝟙_ D.carrier) := by
  have := (D.isPretannakian.finiteLength V).2
  obtain ⟨S,q,ep,hs⟩ := simple_quotient V hv
  have := even_iso h q (fun he => Simple.not_isZero S (IsZero.of_epi_eq_zero _ he))
  let I : TensorFunctor D D := { functor := 𝟭 _ }
  obtain ⟨f⟩ := @even_unit k _ D D S I S hn (𝟙 S) (inferInstanceAs (Epi (𝟙 S))) hs
    (even_quotient q h)
  exact ⟨asIso q ≪≫ f⟩

lemma hit_square (hn : MN D) (i : L ⟶ F.functor.obj X) [Mono i] (hl : ¬ IsZero L)
    (h : (β_ (L ⊗ L) (L ⊗ L)).hom = 𝟙 _) : Hit F L := by
  have hid : 𝟙 L ≠ 0 := (IsZero.iff_id_eq_zero L).not.mp hl
  have hx : ¬ IsZero (L ⊗ L) := fun hz => tensor_ne_zero D hid hid (hz.eq_of_src _ _)
  obtain ⟨e⟩ := even_trivial hn h hx
  intro W p hp
  have he := (unit_hit F).of_epi e.inv _ _ (hp.left i)
  by_contra hq
  exact tensor_ne_zero D hid hq (by rw [id_tensorHom,he])

lemma hit_top (hn : MN D) (i : U ⟶ F.functor.obj X) [Mono i]
    (ha : N D U n ≠ 0) (hz : N D U (n+1) = 0) : Hit F (imageSubobject (N D U n) : D.carrier) := by
  let f := factorThruImageSubobject (N D U n)
  let g := (imageSubobject (N D U n)).arrow
  have he : f ≫ g = N D U n := by simp [f,g]
  have h := image_swap f g ((-1 : k)^n) (by rw [he]; exact top_exchange ha hz)
  have := powerMap_mono i n
  apply hit_square hn (g ≫ powerMap i n ≫ (powerComparison F.functor X n).hom)
  · intro ho
    exact ha (by rw [← he,ho.eq_of_src g 0,comp_zero])
  exact even_square _ (by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]) h

end
end OMA.S_arxiv_2306_09745.Visibility

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Visibility
universe u

noncomputable section

open Schur
open TopNorm Nilpotence
variable {k : Type u} [Field k] {C D : PretannakianCat k}
  {X Y : C.carrier} {U V W L : D.carrier} {n : ℕ}
  (F : TensorFunctor C D)

open Regularity

def permute (x : Equiv.Perm (Fin n) × Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  shift x.1 * Equiv.swap 0 x.2

lemma permute_bijective (n : ℕ) : Function.Bijective (permute (n := n)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro σ
    let i := σ⁻¹ 0
    have h : (σ * Equiv.swap 0 i) 0 = 0 := by simp [i]
    obtain ⟨τ,hτ⟩ := lift_fixed _ h
    exact ⟨(τ,i),by simp [permute,hτ,mul_assoc]⟩
  simp [Fintype.card_perm,Nat.factorial_succ,mul_comm]

def part (U : D.carrier) (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    tensorPower U n ⊗ U ⟶ tensorPower U n ⊗ U := action D U σ

def addSlot (U : D.carrier) (n : ℕ) :
    tensorPower U n ⊗ U ⟶ tensorPower U n ⊗ U :=
  ∑ j : Fin (n+1), part U n (Equiv.swap 0 j)

lemma N_succ (U : D.carrier) (n : ℕ) :
    N D U (n+1) = N D U n ▷ U ≫ addSlot U n := by
  have he := Equiv.sum_comp (Equiv.ofBijective _ (permute_bijective n)) (action D U)
  change (∑ a : Equiv.Perm (Fin n) × Fin (n+1), action D U (permute a)) = _ at he
  unfold N
  rw [← he,Fintype.sum_prod_type]
  unfold addSlot
  simp only [permute,action_mul,action_shift,sum_whiskerRight,Preadditive.comp_sum,
    Preadditive.sum_comp]
  rw [Finset.sum_comm]
  rfl

lemma addSlot_natural (i : V ⟶ U) (n : ℕ) :
    (powerMap i n ⊗ₘ i) ≫ addSlot U n = addSlot V n ≫ (powerMap i n ⊗ₘ i) := by
  unfold addSlot
  rw [Preadditive.comp_sum,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  exact wordMap_natural i (n+1) (moves D (Equiv.swap 0 j))

lemma blind_swap {F : TensorFunctor C D} {p : U ⟶ W} (hp : Blind F p)
    (hi : U ⟶ F.functor.obj X) [Mono hi] (h : Hit F L)
    (b : L ⟶ tensorPower U n ⊗ U) :
    b ▷ U ≫ lastSwap (tensorPower U n) U ≫ (tensorPower U n ⊗ U) ◁ p = 0 := by
  have he := h.erase (hp.power hi n) b
  let T := tensorPower U n
  let k : (T ⊗ W) ⊗ U ⟶ (T ⊗ U) ⊗ W :=
    (α_ T W U).hom ≫ T ◁ (β_ W U).hom ≫ (α_ T U W).inv
  have hh : lastSwap T U ≫ (T ⊗ U) ◁ p = (T ◁ p) ▷ U ≫ k := by
    unfold k
    rw [lastSwap,associator_naturality_middle_assoc,
      Category.assoc,Category.assoc,← associator_inv_naturality_right,← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,BraidedCategory.braiding_naturality_left]
  rw [hh,← comp_whiskerRight_assoc,he,MonoidalPreadditive.zero_whiskerRight,zero_comp]

lemma blind_move {F : TensorFunctor C D} {p : U ⟶ W} (hp : Blind F p)
    (hi : U ⟶ F.functor.obj X) [Mono hi] (h : Hit F L)
    (b : L ⟶ tensorPower U n) (σ : Equiv.Perm (Fin (n+1))) (hs : σ 0 ≠ 0) :
    b ▷ U ≫ part U n σ ≫ tensorPower U n ◁ p = 0 := by
  cases n with
  | zero => exact (hs (by omega)).elim
  | succ n =>
    obtain ⟨π,τ,rfl⟩ := split_move σ hs
    have he : part U (n+1) (shift π * Equiv.swap 0 (Fin.succ 0) * shift τ) =
        action D U π ▷ U ≫ lastSwap (tensorPower U n) U ≫ action D U τ ▷ U := by
      unfold part
      rw [action_mul,action_mul,action_shift,action_shift]
      have e : action D U (Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)) =
          lastSwap (tensorPower U n) U :=
        op_first (C := D) (𝟭 D.carrier) U n
      erw [e,Category.assoc]
      rfl
    erw [he,Category.assoc,Category.assoc,← whisker_exchange,
      ← comp_whiskerRight_assoc,← Category.assoc (lastSwap _ _),← Category.assoc,
      blind_swap hp hi h,zero_comp]

lemma blind_insert {F : TensorFunctor C D} {p : U ⟶ W} (hp : Blind F p)
    (hi : U ⟶ F.functor.obj X) [Mono hi] (h : Hit F L)
    (b : L ⟶ tensorPower U n) :
    b ▷ U ≫ addSlot U n ≫ tensorPower U n ◁ p = b ⊗ₘ p := by
  classical
  rw [addSlot,Preadditive.sum_comp,Preadditive.comp_sum,Finset.sum_eq_single 0]
  · have he : part U n (Equiv.swap 0 0) = 𝟙 _ := by
      rw [Equiv.swap_self]; exact action_one D U (n+1)
    rw [he,Category.id_comp,MonoidalCategory.tensorHom_def]
  · intro j _ hj
    exact blind_move hp hi h b _ (by simpa using hj)
  · simp

lemma top_from (hz : N D V (n+1) = 0) :
    ∃ d : ℕ, N D V d ≠ 0 ∧ N D V (d+1) = 0 := by
  induction n with
  | zero =>
    refine ⟨0,?_,hz⟩
    have he : N D V 0 = 𝟙 _ := by
      rw [N,Fintype.sum_unique,Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1,action_one]
    rw [he]
    exact (IsZero.iff_id_eq_zero _).not.mp (nonzero_unit D)
  | succ n ih =>
    by_cases he : N D V (n+1) = 0
    · exact ih he
    exact ⟨n+1,he,hz⟩

lemma invisible_top (hn : MN D) (i : V ⟶ U) [Mono i]
    (hi : ∀ v : U ⟶ 𝟙_ D.carrier, i ≫ v = 0) :
    ∃ d : ℕ, N D V d ≠ 0 ∧ N D V (d+1) = 0 := by
  obtain ⟨r,h⟩ := hn _ _ i hi
  have hz := h _ (N D U (r+1)) (norm_fixed D U)
  have := powerMap_mono i (r+1)
  apply top_from (n := r)
  apply (cancel_mono (powerMap i (r+1))).mp
  rw [zero_comp,← hz,N,N,Preadditive.sum_comp,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun σ _ => (wordMap_natural i _ _).symm

lemma top_step (i : V ⟶ U) (hz : N D V (n+1) = 0) (f : tensorPower V n ⟶ L) [Epi f]
    (g : L ⟶ tensorPower V n) (he : f ≫ g = N D V n) :
    L ◁ i ≫ (g ≫ powerMap i n) ▷ U ≫ addSlot U n = 0 := by
  have ha := epic f (𝟙 V)
  rw [tensorHom_id] at ha
  apply (cancel_epi (f ▷ V)).mp
  rw [comp_zero,← MonoidalCategory.tensorHom_def_assoc,
    tensorHom_comp_whiskerRight_assoc,← Category.assoc f,he,
    ← whiskerRight_comp_tensorHom_assoc (N D V n),addSlot_natural,
    ← Category.assoc,← N_succ,hz]
  exact zero_comp

theorem hit_subobject (hn : MN D) (i : U ⟶ F.functor.obj X) [Mono i] : Hit F U := by
  let H := ConeTests.topPart U
  let j := kernel.ι H.p
  obtain ⟨n,h1,h2⟩ := invisible_top hn j H.invisible
  let L : D.carrier := imageSubobject (N D (kernel H.p) n)
  let f := factorThruImageSubobject (N D (kernel H.p) n)
  let g := (imageSubobject (N D (kernel H.p) n)).arrow
  have he : f ≫ g = N D (kernel H.p) n := by simp [f,g]
  have hL : Hit F L := hit_top hn (j ≫ i) h1 h2
  let a := g ≫ powerMap j n
  have hu : a ≠ 0 := by
    intro ha
    have := powerMap_mono j n
    apply h1
    rw [← he,(cancel_mono (powerMap j n)).mp (ha.trans zero_comp.symm),comp_zero]
  let z := a ▷ U ≫ addSlot U n
  have hz : L ◁ j ≫ z = 0 := top_step j h2 f g he
  let _ : HasLeftDual L := BraidedCategory.hasLeftDualOfHasRightDual
  have := (tensorLeftAdjunction (ᘁL) L).isLeftAdjoint
  have hc := Abelian.epiIsCokernelOfKernel (f := H.p) _ (kernelIsKernel H.p)
  have hm := CokernelCofork.mapIsColimit _ hc (tensorLeft L)
  let b : L ⊗ H.U ⟶ tensorPower U n ⊗ U := hm.desc (CokernelCofork.ofπ z hz)
  have hb : L ◁ H.p ≫ b = z := hm.fac (CokernelCofork.ofπ z hz) WalkingParallelPair.one
  intro W p hp
  by_contra hn
  apply tensor_ne_zero D hu hn
  rw [← blind_insert hp i hL a,← Category.assoc]
  change z ≫ _ = 0
  rw [← hb,Category.assoc,
    (hL.head H).erase (hp.power i n),comp_zero]

end
end OMA.S_arxiv_2306_09745.Visibility

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Visibility
universe u

noncomputable section

open Schur
open TopNorm Nilpotence
variable {k : Type u} [Field k] {C D : PretannakianCat k}
  {X Y : C.carrier} {U V W L : D.carrier} {n : ℕ}
  (F : TensorFunctor C D)

open FreeTests.Quotients
variable {F}

theorem Hit.cover (h : Hit F U) : ∃ (X : C.carrier) (p : F.functor.obj X ⟶ U), Epi p := by
  have : IsNoetherianObject U := (D.isPretannakian.finiteLength U).2
  let R : Set (Subobject U) := {a | ∃ (X : C.carrier) (p : F.functor.obj X ⟶ U),
      imageSubobject p = a}
  have hr : R.Nonempty := ⟨_,𝟙_ C.carrier,0,rfl⟩
  obtain ⟨_,⟨X,p,rfl⟩,hm⟩ := wellFounded_gt.has_min R hr
  refine ⟨X,p,Preadditive.epi_of_cancel_zero _ ?_⟩
  intro W q hq
  apply h
  intro Y g
  let b : F.functor.obj (X ⊞ Y) ⟶ U :=
    F.functor.map biprod.fst ≫ p + F.functor.map biprod.snd ≫ g
  have hb : F.functor.map biprod.inl ≫ b = p := by
    simp [b,Preadditive.comp_add,← Functor.map_comp_assoc]
  have hd : F.functor.map biprod.inr ≫ b = g := by
    simp [b,Preadditive.comp_add,← Functor.map_comp_assoc]
  have hle : imageSubobject p ≤ imageSubobject b := by
    apply (below_iff p b).mp
    intro Z f hf
    rw [← hb,Category.assoc,hf,comp_zero]
  have he := hle.eq_or_lt.resolve_right (hm _ (show imageSubobject b ∈ R from ⟨_,b,rfl⟩))
  rw [← hd,Category.assoc,(below_iff b p).mpr he.ge W q hq,comp_zero]

theorem observable (hn : MN D) (i : U ⟶ F.functor.obj X) [Mono i] :
    ∃ (Y : C.carrier) (p : F.functor.obj Y ⟶ U), Epi p :=
  (hit_subobject F hn i).cover

theorem quotient (hn : MN D) (hs : F.IsSurjective) (U : D.carrier) :
    ∃ (Y : C.carrier) (p : F.functor.obj Y ⟶ U), Epi p := by
  obtain ⟨X,V,i,p,hi,hp⟩ := hs U
  obtain ⟨Y,q,hq⟩ := observable hn i
  exact ⟨Y,q ≫ p, by infer_instance⟩

lemma mate_mono {A : Type (u+1)} [Category.{u} A] [Abelian A] [MonoidalCategory A]
    [MonoidalPreadditive A] [SymmetricCategory A] {X Y : A} [HasRightDual X]
    [HasRightDual Y] (p : X ⟶ Y) (hp : ∀ Z, Epi (Z ◁ p)) : Mono (pᘁ) := by
  apply Preadditive.mono_of_cancel_zero
  intro Z g hg
  have := hp Z
  have hz : g ▷ Y ≫ ε_ Y (Yᘁ) = 0 := by
    apply (cancel_epi (Z ◁ p)).mp
    rw [whisker_exchange_assoc,← rightAdjointMate_comp_evaluation,
      ← comp_whiskerRight_assoc,hg]
    simp
  apply (cancel_mono (λ_ (Yᘁ)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,hz]
  simp [tensorRightHomEquiv]

theorem embedding (hn : MN D) (hs : F.IsSurjective) (U : D.carrier) :
    ∃ (Y : C.carrier) (i : U ⟶ F.functor.obj Y), Mono i := by
  let _ : HasLeftDual U := BraidedCategory.hasLeftDualOfHasRightDual
  obtain ⟨X,p,hp⟩ := quotient hn hs (ᘁU)
  let _ : HasRightDual (F.functor.obj X) :=
    { rightDual := F.functor.obj (Xᘁ), exact := imagePair F.functor X }
  let _ : HasRightDual (ᘁU) := hasRightDualLeftDual
  exact ⟨Xᘁ,pᘁ,mate_mono p (fun Z => by rw [← id_tensorHom]; exact epic (𝟙 Z) p)⟩

end
end OMA.S_arxiv_2306_09745.Visibility

open OMA.S_arxiv_2306_09745
#print axioms Visibility.quotient
#print axioms Visibility.embedding
