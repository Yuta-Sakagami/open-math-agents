import P28

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.SymmetricTest

universe u

noncomputable section

open Schur Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {X Y Z V W T U : C.carrier} {n m r : ℕ}

def Fixed (t : tensorPower X n ⟶ T) : Prop := ∀ σ, action C X σ ≫ t = t

def ZeroAt (i : W ⟶ X) (n : ℕ) : Prop :=
  ∀ (T : C.carrier) (t : tensorPower X n ⟶ T), Fixed t → powerMap i n ≫ t = 0

def Nil (i : W ⟶ X) : Prop := ∃ n, ZeroAt i (n+1)

def crop (i : W ⟶ X) (t : tensorPower X (n+1) ⟶ T) :
    tensorPower X n ⟶ T ⊗ (Wᘁ) :=
  tensorRightHomEquiv (tensorPower X n) W (Wᘁ) T ((tensorPower X n ◁ i) ≫ t)

lemma map_crop (f : V ⟶ tensorPower X n) (i : W ⟶ X)
    (t : tensorPower X (n+1) ⟶ T) :
    f ≫ crop i t = tensorRightHomEquiv V W (Wᘁ) T ((f ⊗ₘ i) ≫ t) := by
  unfold crop
  apply (tensorRightHomEquiv V W (Wᘁ) T).symm.injective
  rw [tensorRightHomEquiv_symm_naturality,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change tensorPower X n ⊗ X ⟶ T at t
  rw [← Category.assoc,← MonoidalCategory.tensorHom_def]

lemma crop_zero (f : V ⟶ tensorPower X n) (i : W ⟶ X)
    (t : tensorPower X (n+1) ⟶ T) :
    f ≫ crop i t = 0 ↔ (f ⊗ₘ i) ≫ t = 0 := by
  rw [map_crop]
  have h : (tensorRightHomEquiv V W (Wᘁ) T) 0 = 0 := by simp [tensorRightHomEquiv]
  rw [← h,(tensorRightHomEquiv V W (Wᘁ) T).apply_eq_iff_eq]

lemma crop_zero' (i : W ⟶ X) (t : tensorPower X (n+1) ⟶ T) :
    crop i t = 0 ↔ (tensorPower X n ◁ i) ≫ t = 0 := by
  simpa using crop_zero (𝟙 (tensorPower X n)) i t

lemma Fixed.crop {t : tensorPower X (n+1) ⟶ T} (h : Fixed t) (i : W ⟶ X) :
    Fixed (crop i t) := by
  intro σ
  rw [map_crop]
  unfold SymmetricTest.crop
  apply congrArg
  change tensorPower X n ⊗ X ⟶ T at t
  have hh : (action C X σ ▷ X) ≫ t = t := by
    exact (congrArg (· ≫ t) (action_shift C X σ).symm).trans (h _)
  rw [MonoidalCategory.tensorHom_def',Category.assoc,hh]

lemma Fixed.swap {t : tensorPower X (n+2) ⟶ T} (h : Fixed t) :
    lastSwap (tensorPower X n) X ≫ t = t := by
  obtain ⟨σ,hs⟩ := word_as_action C (n+2) [0]
  have e := h σ
  rw [← hs,wordMap,wordMap,Category.comp_id] at e
  exact e

def Dead (f : W ⟶ X) : ℕ → {n : ℕ} → {T : C.carrier} → (tensorPower X n ⟶ T) → Prop
  | 0,_,_,t => t = 0
  | _+1,0,_,_ => False
  | r+1,_+1,_,t => Dead f r (crop f t)

lemma dead_step (f : W ⟶ X) (r : ℕ) (t : tensorPower X (n+1) ⟶ T) :
    Dead f (r+1) t ↔ Dead f r (crop f t) := by rw [Dead]

lemma dead_full (f : W ⟶ X) (t : tensorPower X n ⟶ T) :
    Dead f n t ↔ powerMap f n ≫ t = 0 := by
  induction n generalizing T with
  | zero =>
    rw [Dead]
    change (𝟙_ C.carrier) ⟶ T at t
    change t = 0 ↔ 𝟙 _ ≫ t = 0
    rw [Category.id_comp]
  | succ n ih =>
    rw [dead_step,ih,crop_zero]
    rfl

lemma dead_congr (f : W ⟶ X) (r : ℕ) {t : tensorPower X n ⟶ T} {u : tensorPower X n ⟶ U}
    (h : ∀ (A : C.carrier) (p : A ⟶ tensorPower X n), p ≫ t = 0 ↔ p ≫ u = 0) :
    Dead f r t ↔ Dead f r u := by
  induction r generalizing T U n with
  | zero =>
    simpa only [Dead, Category.id_comp] using h _ (𝟙 _)
  | succ r ih =>
    cases n with
    | zero => simp [Dead]
    | succ n =>
      rw [dead_step,dead_step]
      apply ih
      intro A p
      rw [crop_zero,crop_zero]
      exact h _ (p ⊗ₘ f)

open BraidedCategory

def turn (A V W : C.carrier) : (A ⊗ V) ⊗ W ≅ (A ⊗ W) ⊗ V :=
  (α_ A V W) ≪≫ whiskerLeftIso A (β_ V W) ≪≫ (α_ A W V).symm

lemma turn_natural {A B : C.carrier} (p : A ⟶ B) (i : V ⟶ X) (j : W ⟶ X) :
    ((p ⊗ₘ i) ⊗ₘ j) ≫ lastSwap B X =
      (turn A V W).hom ≫ ((p ⊗ₘ j) ⊗ₘ i) := by
  change _ = ((α_ A V W).hom ≫ A ◁ (β_ V W).hom ≫ (α_ A W V).inv) ≫ _
  rw [lastSwap,associator_naturality_assoc,tensorHom_comp_whiskerLeft_assoc,
    braiding_naturality,← whiskerLeft_comp_tensorHom_assoc,Category.assoc,Category.assoc,
    associator_inv_naturality]

lemma turn_zero (p : U ⟶ tensorPower X n) (i : V ⟶ X) (j : W ⟶ X)
    {t : tensorPower X (n+2) ⟶ T} (h : Fixed t) :
    p ≫ crop i (crop j t) = 0 ↔ p ≫ crop j (crop i t) = 0 := by
  rw [crop_zero,crop_zero]
  refine (crop_zero _ j t).trans (Iff.trans ?_ (crop_zero _ i t).symm)
  have eq := h.swap
  change (tensorPower X n ⊗ X) ⊗ X ⟶ T at t
  change lastSwap (tensorPower X n) X ≫ t = t at eq
  change ((p ⊗ₘ i) ⊗ₘ j) ≫ t = 0 ↔ ((p ⊗ₘ j) ⊗ₘ i) ≫ t = 0
  have heq := congrArg (· ≫ t) (turn_natural p i j)
  rw [Category.assoc,eq,Category.assoc] at heq
  rw [heq]
  exact ⟨fun he => (cancel_epi (turn U V W).hom).mp (he.trans comp_zero.symm),
    fun he => by rw [he,comp_zero]⟩

lemma commute (r : ℕ) (i : V ⟶ X) (j : W ⟶ X)
    {t : tensorPower X (n+2) ⟶ T} (h : Fixed t) :
    Dead i r (crop i (crop j t)) ↔ Dead i r (crop j (crop i t)) :=
  dead_congr i r fun _ p => turn_zero p i j h

lemma dead_id (i : V ⟶ X) (hr : r ≤ n) {t : tensorPower X (n+1) ⟶ T} (h : Fixed t) :
    Dead i r (crop (𝟙 X) t) ↔ Dead i r t := by
  induction r generalizing n T with
  | zero =>
    rw [Dead,Dead,crop_zero',whiskerLeft_id]
    exact (congrArg (· = (0 : tensorPower X (n+1) ⟶ T)) (Category.id_comp t)).to_iff
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [dead_step,commute _ _ _ h,dead_step]
      exact ih (by omega) (h.crop i)

lemma dead_survive (i : V ⟶ X) (hr : r ≤ n) {t : tensorPower X n ⟶ T}
    (h : Fixed t) (hz : ZeroAt i r) : Dead i r t := by
  induction n, hr using Nat.le_induction generalizing T with
  | base => exact (dead_full i t).mpr (hz _ _ h)
  | succ n hn ih =>
    exact (dead_id i hn h).mp (ih (h.crop _))

lemma dead_crop (i : V ⟶ X) (j : W ⟶ X) (hr : r ≤ n)
    {t : tensorPower X (n+1) ⟶ T} (h : Fixed t) (hz : Dead i r t) :
    Dead i r (crop j t) := by
  induction r generalizing n T with
  | zero =>
    rw [Dead] at hz ⊢
    rw [crop_zero',hz]
    exact comp_zero
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [dead_step,commute _ _ _ h]
      exact ih (by omega) (h.crop i) ((dead_step _ _ _).mp hz)

end
end OMA.S_arxiv_2306_09745.SymmetricTest

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.SymmetricTest

universe u

noncomputable section

open Schur Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {X Y Z V W T U : C.carrier} {n m r : ℕ}

lemma onto (p : W ⟶ X) [Epi p] (n : ℕ) : Epi (powerMap p n) := by
  induction n with
  | zero =>
    change Epi (𝟙 (𝟙_ C.carrier))
    infer_instance
  | succ n ih => exact TopNorm.epic (powerMap p n) p

lemma cancel_last (j : W ⟶ X) {A B : C.carrier} (p : A ⟶ B) [Epi p]
    (u : B ⊗ X ⟶ T) (h : A ◁ j ≫ p ▷ X ≫ u = 0) :
    ∃ v : B ⊗ cokernel j ⟶ T, B ◁ (cokernel.π j) ≫ v = u := by
  have hp : Epi (p ▷ W) := by rw [← tensorHom_id]; exact TopNorm.epic p (𝟙 W)
  have hz : B ◁ j ≫ u = 0 := by
    apply (cancel_epi (p ▷ W)).mp
    rw [← whisker_exchange_assoc,h,comp_zero]
  let _ : HasLeftDual B := BraidedCategory.hasLeftDualOfHasRightDual
  have := (tensorLeftAdjunction (ᘁB) B).isLeftAdjoint
  obtain ⟨v,hv⟩ := CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _ (cokernelIsCokernel j)
    (tensorLeft B)) u hz
  exact ⟨v,hv⟩

lemma factor_power (j : W ⟶ X) (t : tensorPower X n ⟶ T)
    (h : Fixed t) (hz : 0 < n → Dead j 1 t) :
    ∃ v : tensorPower (cokernel j) n ⟶ T, powerMap (cokernel.π j) n ≫ v = t := by
  induction n generalizing T with
  | zero => exact ⟨t,Category.id_comp t⟩
  | succ n ih =>
    let q := cokernel.π j
    have hz' := hz (Nat.succ_pos _)
    obtain ⟨v,hv⟩ := ih _ (h.crop (𝟙 X)) (fun hn => dead_crop _ _ hn h hz')
    let u := (tensorRightHomEquiv _ X (Xᘁ) T).symm v
    have hu := congrArg (tensorRightHomEquiv _ X (Xᘁ) T).symm hv
    rw [tensorRightHomEquiv_symm_naturality,crop,Equiv.symm_apply_apply,whiskerLeft_id] at hu
    have he : powerMap q n ▷ X ≫ u = t := hu.trans (Category.id_comp t)
    rw [dead_step,Dead,crop_zero'] at hz'
    have := onto q n
    obtain ⟨w,hw⟩ := cancel_last j (powerMap q n) u
      (by exact (congrArg (tensorPower X n ◁ j ≫ ·) he).trans hz')
    refine ⟨w,?_⟩
    change (powerMap q n ⊗ₘ q) ≫ w = t
    rw [MonoidalCategory.tensorHom_def,Category.assoc,hw]
    exact he

lemma fixed_down (p : W ⟶ X) [Epi p] {u : tensorPower X n ⟶ T}
    (h : Fixed (powerMap p n ≫ u)) : Fixed u := by
  intro σ
  have := onto p n
  apply (cancel_epi (powerMap p n)).mp
  rw [← Category.assoc,action,wordMap_natural,Category.assoc]
  exact h σ

lemma zero_of_quotient (i : V ⟶ X) (j : W ⟶ X)
    (hz : ZeroAt (i ≫ cokernel.π j) n) {t : tensorPower X n ⟶ T}
    (h : Fixed t) (h₁ : Dead j 1 t) : Dead i n t := by
  obtain ⟨u,hu⟩ := factor_power j t h (fun _ => h₁)
  have hu' := fixed_down (cokernel.π j) (u := u) (by rwa [hu])
  rw [dead_full,← hu,← Category.assoc,← power_comp]
  exact hz _ u hu'

end
end OMA.S_arxiv_2306_09745.SymmetricTest

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.SymmetricTest

universe u

noncomputable section

open Schur Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {X Y Z V W T U : C.carrier} {n m r : ℕ}

variable (i : V ⟶ X) (j : W ⟶ X) {s : ℕ} (hz : ZeroAt (i ≫ cokernel.π j) (s+1))

include hz

lemma one_block (hn : s+1 ≤ n) {t : tensorPower X n ⟶ T}
    (h : Fixed t) (hj : Dead j 1 t) : Dead i (s+1) t := by
  induction n, hn using Nat.le_induction generalizing T with
  | base => exact zero_of_quotient i j hz h hj
  | succ n hn ih =>
    apply (dead_id i hn h).mp
    exact ih (h.crop (𝟙 X)) (dead_crop _ _ (by omega) h hj)

lemma step (hm : m + (s+1) ≤ n+1) {t : tensorPower X (n+1) ⟶ T} (h : Fixed t)
    (hj : Dead i m (crop j t)) : Dead i (m+(s+1)) t := by
  induction m generalizing T n with
  | zero =>
    rw [zero_add] at hm ⊢
    apply one_block i j hz hm h
    exact (dead_step _ _ _).mpr hj
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_add,dead_step]
      rw [dead_step,commute _ _ _ h] at hj
      exact ih (by omega) (h.crop i) hj

theorem blocks (hn : r * (s+1) ≤ n) {t : tensorPower X n ⟶ T} (h : Fixed t) (hj : Dead j r t) :
    Dead i (r * (s+1)) t := by
  induction r generalizing n T with
  | zero => rw [zero_mul,Dead]; exact (show t = 0 by rwa [Dead] at hj)
  | succ r ih =>
    rw [Nat.succ_mul] at hn ⊢
    cases n with
    | zero => omega
    | succ n =>
      apply step i j hz hn h
      exact ih (by omega) (h.crop j) ((dead_step _ _ _).mp hj)

theorem multiply (hr : ZeroAt j (r+1)) : ZeroAt i ((r+1) * (s+1)) := by
  intro T t h
  apply (dead_full i _).mp
  refine blocks i j hz le_rfl h (dead_survive _ ?_ h hr)
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

omit hz in
theorem Nil.merge (h : Nil j) (g : Nil (i ≫ cokernel.π j)) : Nil i := by
  obtain ⟨r,h⟩ := h
  obtain ⟨s,g⟩ := g
  have e := multiply i j g h
  rw [Nat.mul_succ,Nat.add_succ] at e
  exact ⟨_,e⟩

end
end OMA.S_arxiv_2306_09745.SymmetricTest

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.SymmetricTest

universe u

noncomputable section

open Schur Nilpotence

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {X Y Z V W T U : C.carrier} {n m r : ℕ}

def Invisible (i : W ⟶ X) : Prop := ∀ f : X ⟶ 𝟙_ C.carrier, i ≫ f = 0

def OnSimple (C : PretannakianCat k) : Prop :=
  ∀ (W X : C.carrier) (i : W ⟶ X), Simple W → Mono i → Invisible i → Nil i

lemma nil_zero (W X : C.carrier) : Nil (0 : W ⟶ X) := by
  refine ⟨0,fun T t _ => ?_⟩
  change (𝟙_ C.carrier) ⊗ X ⟶ T at t
  change (𝟙 (𝟙_ C.carrier) ⊗ₘ (0 : W ⟶ X)) ≫ t = 0
  simp

lemma Invisible.post {i : W ⟶ X} (h : Invisible i) (p : X ⟶ Y) :
    Invisible (i ≫ p) := fun f => by rw [Category.assoc,h]

lemma pick {i : W ⟶ X} (h : Invisible i) (hi : i ≠ 0) :
    ∃ (S : C.carrier) (j : S ⟶ X), Simple S ∧ Mono j ∧ Invisible j := by
  have hn : ¬ IsZero (image i) := by
    intro hz
    exact hi (by rw [← image.fac i,hz.eq_of_src (image.ι i) 0,comp_zero])
  have := (C.isPretannakian.finiteLength (image i)).1
  let a := simpleSubobjectArrow hn
  refine ⟨_,a ≫ image.ι i,inferInstance,inferInstance,fun f => ?_⟩
  have hz : image.ι i ≫ f = 0 := by
    apply (cancel_epi (factorThruImage i)).mp
    rw [← Category.assoc,image.fac,h,comp_zero]
  rw [Category.assoc,hz,comp_zero]

lemma proper {S : C.carrier} [Simple S] (j : S ⟶ X) [Mono j] :
    ¬ IsIso (cokernel.π j) := by
  intro he
  apply Simple.not_isZero S
  apply IsZero.of_mono_eq_zero j
  apply (cancel_mono (cokernel.π j)).mp
  rw [cokernel.condition,zero_comp]

theorem local_iff : MN C ↔ OnSimple C := by
  refine ⟨fun h W X i _ _ hi => h X W i hi,?_⟩
  intro h X W i hi
  have := (C.isPretannakian.finiteLength X).2
  suffices aux : ∀ M : Subobject X, ∀ (Y : C.carrier) (p : X ⟶ Y), Epi p →
      kernelSubobject p = M → ∀ (f : W ⟶ Y), Invisible f → Nil f by
    exact aux _ X (𝟙 X) inferInstance rfl i hi
  intro M
  induction M using (wellFounded_gt (α := Subobject X)).induction with
  | h M ih =>
    intro Y p hp hM f hf
    by_cases hz : f = 0
    · rw [hz]; exact nil_zero _ _
    obtain ⟨S,j,hs,hj,hv⟩ := pick hf hz
    apply Nil.merge f j (h S Y j hs hj hv)
    refine ih _ ?_ _ (p ≫ cokernel.π j) inferInstance rfl _ (hf.post _)
    rw [← hM]
    exact kernel_lt_of_epi p _ (proper j)

lemma Nil.post {i : W ⟶ X} (h : Nil i) (p : X ⟶ Y) : Nil (i ≫ p) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,fun T t ht => ?_⟩
  rw [power_comp,Category.assoc]
  apply hr
  intro σ
  rw [← Category.assoc,action,← wordMap_natural,Category.assoc]
  exact congrArg (powerMap p (r+1) ≫ ·) (ht σ)

lemma Nil.pre {i : W ⟶ X} (h : Nil i) (p : Y ⟶ W) : Nil (p ≫ i) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,fun T t ht => ?_⟩
  rw [power_comp,Category.assoc,hr T t ht,comp_zero]

def SimpleTest (C : PretannakianCat k) : Prop :=
  ∀ X : C.carrier, Simple X → (¬ Nonempty (X ≅ 𝟙_ C.carrier)) → Nil (𝟙 X)

def UnitTest (C : PretannakianCat k) : Prop :=
  ∀ (X : C.carrier) (i : 𝟙_ C.carrier ⟶ X), Mono i → ¬ IsSplitMono i → Nil i

lemma blind_simple {S : C.carrier} [Simple S] (he : ¬ Nonempty (S ≅ 𝟙_ C.carrier)) :
    Invisible (𝟙 S) := by
  have := simple_unit C
  intro v
  rw [Category.id_comp]
  by_contra hv
  have := mono_of_nonzero_from_simple hv
  have := epi_of_nonzero_to_simple hv
  have := isIso_of_mono_of_epi v
  exact he ⟨asIso v⟩

lemma blind_unit {i : 𝟙_ C.carrier ⟶ X} (h : ¬ IsSplitMono i) : Invisible i := by
  have := simple_unit C
  intro f
  by_contra hf
  have := mono_of_nonzero_from_simple hf
  have := isIso_of_mono_of_nonzero hf
  apply h
  exact ⟨⟨⟨f ≫ inv (i ≫ f),by rw [← Category.assoc,IsIso.hom_inv_id]⟩⟩⟩

theorem tests_iff : MN C ↔ SimpleTest C ∧ UnitTest C := by
  constructor
  · intro h
    exact ⟨fun X _ hn => h X X (𝟙 X) (blind_simple hn),
      fun X i _ hn => h X _ i (blind_unit hn)⟩
  rintro ⟨h,g⟩
  apply local_iff.mpr
  intro S X i hs hi hv
  by_cases e : Nonempty (S ≅ 𝟙_ C.carrier)
  · obtain ⟨e⟩ := e
    have hn : ¬ IsSplitMono (e.inv ≫ i) := by
      intro h
      have hid := IsSplitMono.id (e.inv ≫ i)
      rw [Category.assoc,hv,comp_zero] at hid
      exact nonzero_unit C ((IsZero.iff_id_eq_zero _).mpr hid.symm)
    simpa using (g X (e.inv ≫ i) (by infer_instance) hn).pre e.hom
  simpa using (h S hs e).post i

end
end OMA.S_arxiv_2306_09745.SymmetricTest

open OMA.S_arxiv_2306_09745
#print axioms SymmetricTest.multiply
#print axioms SymmetricTest.tests_iff
