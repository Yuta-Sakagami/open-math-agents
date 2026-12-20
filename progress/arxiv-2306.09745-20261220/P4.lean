import P3

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur
section GeneralImages

universe w

variable {k : Type w} [Field k] {C : PretannakianCat k}
    {D : Type (w+1)} [Category.{w} D] [Abelian D]
    (F : C.carrier ⥤ D)

def Sub {X Y Z : C.carrier} (f : F.obj X ⟶ F.obj Z) (g : F.obj Y ⟶ F.obj Z) : Prop :=
  ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ g

def LocalLift : Prop :=
  ∀ (X : C.carrier) (Y Z : D) (f : F.obj X ⟶ Z) (q : Y ⟶ Z),
    Epi q → ∃ (W : C.carrier) (p : W ⟶ X), Epi p ∧ ∃ t, F.map p ≫ f = t ≫ q

def Detect : Prop :=
  ∀ (A B : D) (p : A ⟶ B), (∀ (Z : C.carrier) (t : F.obj Z ⟶ A), t ≫ p = 0) → p = 0

lemma image_le {A B : D} (f : A ⟶ B) (S : Subobject B) :
    imageSubobject f ≤ S ↔ f ≫ cokernel.π S.arrow = 0 := by
  constructor
  · intro h
    have hzero : (imageSubobject f).arrow ≫ cokernel.π S.arrow = 0 := by
      rw [← Subobject.ofLE_arrow h, Category.assoc, cokernel.condition, comp_zero]
    exact (imageSubobject_arrow_comp f ▸
      (show (factorThruImageSubobject f ≫ (imageSubobject f).arrow) ≫ cokernel.π S.arrow = 0
        by rw [Category.assoc, hzero, comp_zero]))
  · intro h
    have hz : (imageSubobject f).arrow ≫ cokernel.π S.arrow = 0 := by
      apply (cancel_epi (factorThruImageSubobject f)).mp
      rw [← Category.assoc, imageSubobject_arrow_comp, h, comp_zero]
    exact Subobject.le_of_comm (Abelian.monoLift S.arrow _ hz) (Abelian.monoLift_comp _ _ hz)

lemma sub_iff [F.PreservesEpimorphisms] (lift : LocalLift F)
    {X Y Z : C.carrier} (f : F.obj X ⟶ F.obj Z) (g : F.obj Y ⟶ F.obj Z) :
    Sub F f g ↔ imageSubobject f ≤ imageSubobject g := by
  constructor
  · rintro ⟨W, p, hp, t, ht⟩
    rw [image_le]
    apply (cancel_epi (F.map p)).mp
    rw [← Category.assoc, ht, Category.assoc,
      (image_le g _).mp le_rfl, comp_zero, comp_zero]
  · intro h
    let f' := factorThruImageSubobject f ≫ Subobject.ofLE _ _ h
    obtain ⟨W, p, hp, t, ht⟩ := lift X _ _ f' (factorThruImageSubobject g) (by infer_instance)
    refine ⟨W, p, hp, t, ?_⟩
    have eq := congrArg (fun a => a ≫ (imageSubobject g).arrow) ht
    simpa only [f', Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp] using eq

lemma test_le (gen : Detect F) {A : D} (S T : Subobject A)
    (h : ∀ (X : C.carrier) (f : F.obj X ⟶ A), imageSubobject f ≤ S → imageSubobject f ≤ T) :
    S ≤ T := by
  have hz : S.arrow ≫ cokernel.π T.arrow = 0 := by
    apply gen
    intro X f
    rw [← Category.assoc, ← image_le]
    exact h X _ ((image_le _ _).mpr (by simp))
  exact Subobject.le_of_comm (Abelian.monoLift T.arrow _ hz) (Abelian.monoLift_comp _ _ hz)

abbrev Sample (Y : D) := Σ X : C.carrier, F.obj X ⟶ Y

lemma increase [F.Additive] (gen : Detect F) {Y : D} {S T : Subobject Y} (hst : S < T)
    (a : Sample F Y) (ha : imageSubobject a.2 ≤ S) :
    ∃ b : Sample F Y, imageSubobject a.2 < imageSubobject b.2 ∧ imageSubobject b.2 ≤ T := by
  have hex : ∃ (X : C.carrier) (f : F.obj X ⟶ Y),
      imageSubobject f ≤ T ∧ ¬ imageSubobject f ≤ S := by
    by_contra! h
    exact hst.not_ge (test_le F gen T S h)
  obtain ⟨X, f, hf, hn⟩ := hex
  let b : F.obj (a.1 ⊞ X) ⟶ Y := F.map biprod.fst ≫ a.2 + F.map biprod.snd ≫ f
  have h₁ : F.map biprod.inl ≫ b = a.2 := by
    simp [b, Preadditive.comp_add, ← Functor.map_comp_assoc]
  have h₂ : F.map biprod.inr ≫ b = f := by
    simp [b, Preadditive.comp_add, ← Functor.map_comp_assoc]
  have lt : imageSubobject a.2 < imageSubobject b := by
    apply lt_of_le_not_ge
    · exact h₁ ▸ imageSubobject_comp_le (F.map biprod.inl) b
    · intro hb
      have hfb : imageSubobject f ≤ imageSubobject b := by
        rw [← h₂]
        exact imageSubobject_comp_le _ _
      exact hn (hfb.trans (hb.trans ha))
  refine ⟨⟨_, b⟩, lt, (image_le b T).mpr ?_⟩
  simp only [b, Preadditive.add_comp, Category.assoc,
    (image_le a.2 T).mp (ha.trans hst.le), (image_le f T).mp hf, comp_zero, add_zero]

lemma approximate [F.Additive] (gen : Detect F) {Y : D} (s : ℕ → Subobject Y)
    (n : ℕ) (h : ∀ i < n, s i < s (i+1)) :
    ∃ x : ℕ → Sample F Y,
      (∀ i < n, imageSubobject (x i).2 < imageSubobject (x (i+1)).2) ∧
      imageSubobject (x n).2 ≤ s n := by
  induction n with
  | zero =>
    exact ⟨fun _ => ⟨𝟙_ C.carrier, 0⟩, by simp, (image_le _ _).mpr (by simp)⟩
  | succ n ih =>
    obtain ⟨a, ha, hsn⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b, hb, hbn⟩ := increase F gen (h n (by omega)) (a n) hsn
    let x : ℕ → Sample F Y := fun i => if i ≤ n then a i else b
    have left (i : ℕ) (hi : i ≤ n) : x i = a i := by simp [x, hi]
    have right : x (n+1) = b := by simp [x]
    refine ⟨x, ?_, by rw [right]; exact hbn⟩
    intro i hi
    by_cases he : i = n
    · subst i
      rw [left n le_rfl, right]
      exact hb
    · have hl : i < n := by omega
      rw [left i hl.le, left (i+1) hl]
      exact ha i hl

lemma height_of_bound [F.Additive] [F.PreservesEpimorphisms] (gen : Detect F)
    (lift : LocalLift F) (Z : C.carrier) (b : ℕ)
    (bound : ∀ (n : ℕ) (X : ℕ → C.carrier) (f : ∀ i, F.obj (X i) ⟶ F.obj Z),
      (∀ i < n, Sub F (f i) (f (i+1)) ∧ ¬ Sub F (f (i+1)) (f i)) → n ≤ b) :
    Order.height (⊤ : Subobject (F.obj Z)) ≤ (b : ℕ∞) := by
  apply Order.height_le_iff.mpr
  intro p _
  let s : ℕ → Subobject (F.obj Z) :=
    fun i => p ⟨min i p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hs : ∀ i < p.length, s i < s (i+1) := by
    intro i hi
    apply p.strictMono
    change min i p.length < min (i + 1) p.length
    omega
  obtain ⟨a, ha, _⟩ := approximate F gen s p.length hs
  apply ENat.natCast_le_natCast.mpr
  refine bound p.length (fun i => (a i).1) (fun i => (a i).2) ?_
  intro i hi
  exact ⟨(sub_iff F lift _ _).mpr (ha i hi).le,
    fun h => (ha i hi).not_ge ((sub_iff F lift _ _).mp h)⟩

/-- A finite-height subobject is already the image of one map from a generator. -/
lemma one_image [F.Additive] (gen : Detect F) {Y : D} (S : Subobject Y)
    (b : ℕ) (hb : Order.height S ≤ (b : ℕ∞)) :
    ∃ (X : C.carrier) (f : F.obj X ⟶ Y), imageSubobject f = S := by
  by_contra! hn
  have step (n : ℕ) : ∃ a : Sample F Y,
      imageSubobject a.2 ≤ S ∧ (n : ℕ∞) ≤ Order.height (imageSubobject a.2) := by
    induction n with
    | zero =>
      refine ⟨⟨𝟙_ C.carrier, 0⟩, (image_le _ _).mpr (by simp), ?_⟩
      simp
    | succ n ih =>
      obtain ⟨a, ha, h⟩ := ih
      have lt := lt_of_le_of_ne ha (hn a.1 a.2)
      obtain ⟨c, hc, hcs⟩ := increase F gen lt a le_rfl
      refine ⟨c, hcs, ?_⟩
      rw [Nat.cast_succ]
      exact (add_le_add_left h 1).trans (Order.height_add_one_le hc)
  obtain ⟨a, ha, h⟩ := step (b+1)
  exact (Nat.not_succ_le_self b) (ENat.natCast_le_natCast.mp
    (h.trans ((Order.height_mono ha).trans hb)))

end GeneralImages

end OMA.S_arxiv_2306_09745.Regularity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur

/-! ### Permutations on free objects and the stabilizer of position zero

This argument uses the parametrized inverse idea of Lemmas 2.1 and 2.2 of
*The Benson–Etingof–Ostrik conjecture*, https://hexagonmath.org/pdf/2611.00301v2.
Here we use a minimal dependence of arbitrary permutation operators, so that
the argument does not need alternating norms or a hypothesis on characteristic.
-/

variable {n : ℕ}

lemma shift_inj : Function.Injective (shift (n := n)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have he := DFunLike.congr_fun h i.succ
  simpa using he

lemma lift_fixed (σ : Equiv.Perm (Fin (n+1))) (h : σ 0 = 0) :
    ∃ τ, shift τ = σ := by
  let e := finSuccAboveEquiv (0 : Fin (n+1))
  let g : Fin n → Fin n := fun i => e.symm ⟨σ i.succ, by
    rw [← h]
    exact σ.injective.ne (Fin.succ_ne_zero _)⟩
  have hg (i : Fin n) : (g i).succ = σ i.succ := by
    change (e (e.symm _)).val = _
    rw [e.apply_symm_apply]
  have inj : Function.Injective g := by
    intro i j he
    apply Fin.succ_injective n
    apply σ.injective
    rw [← hg i, ← hg j, he]
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  refine ⟨τ, ?_⟩
  apply Equiv.ext
  intro i
  cases i using Fin.cases with
  | zero => rw [shift_zero, h]
  | succ i => rw [shift_succ]; exact hg i

/-- The nontrivial double coset of the point stabilizer. -/
lemma split_move (σ : Equiv.Perm (Fin (n+2))) (h : σ 0 ≠ 0) :
    ∃ π τ : Equiv.Perm (Fin (n+1)),
      σ = shift π * Equiv.swap 0 (Fin.succ 0) * shift τ := by
  have hu : σ⁻¹ 0 ≠ 0 := by
    intro he
    have hh := congrArg σ he
    exact h (by simpa using hh.symm)
  obtain ⟨i, hi⟩ : ∃ i : Fin (n+1), i.succ = σ⁻¹ 0 := by
    generalize he : σ⁻¹ 0 = j at *
    cases j using Fin.cases with
    | zero => contradiction
    | succ j => exact ⟨j,rfl⟩
  let τ := Equiv.swap (0 : Fin (n+1)) i
  let r := Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)
  have h₀ : (σ * shift τ * r) 0 = 0 := by
    simp only [Equiv.Perm.mul_apply, r, Equiv.swap_apply_left, shift_succ, τ, hi]
    simp
  obtain ⟨π,hπ⟩ := lift_fixed _ h₀
  refine ⟨π, τ, ?_⟩
  rw [hπ]
  have hτ : shift τ * shift τ = 1 := by
    apply Equiv.ext
    intro a
    cases a using Fin.cases with
    | zero => simp
    | succ a => simp [τ]
  change σ = σ * shift τ * r * r * shift τ
  rw [mul_assoc (σ * _), show r * r = 1 by simp [r], mul_one, mul_assoc, hτ, mul_one]

section Transport

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {D : Type (u+1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y : C.carrier}

/-- Operate on the free objects even if the ambient category is not rigid. -/
noncomputable def op (X : C.carrier) (σ : Equiv.Perm (Fin n)) :
    tensorPower (F.obj X) n ⟶ tensorPower (F.obj X) n :=
  wordMap (F.obj X) n (moves C σ)

lemma transport (X : C.carrier) (σ : Equiv.Perm (Fin n)) :
    (powerComparison F X n).hom ≫ F.map (action C X σ) =
      op F X σ ≫ (powerComparison F X n).hom := compare_word F X n _

lemma op_one (X : C.carrier) (n : ℕ) :
    op F X (1 : Equiv.Perm (Fin n)) = 𝟙 _ := by
  apply (cancel_mono (powerComparison F X n).hom).mp
  rw [← transport, action_one, F.map_id, Category.comp_id, Category.id_comp]

lemma op_mul (X : C.carrier) (σ τ : Equiv.Perm (Fin n)) :
    op F X (σ * τ) = op F X σ ≫ op F X τ := by
  apply (cancel_mono (powerComparison F X n).hom).mp
  rw [← transport, action_mul, F.map_comp, ← Category.assoc, transport,
    Category.assoc, transport, Category.assoc]

lemma op_shift (X : C.carrier) (σ : Equiv.Perm (Fin n)) :
    op F X (shift σ) = op F X σ ▷ F.obj X := by
  unfold op
  rw [← word_shift, ← cancel_mono (powerComparison F X (n+1)).hom, ← compare_word,
    ← compare_word]
  congr 2
  rw [word_shift]
  exact action_shift C X σ

lemma op_first (X : C.carrier) (n : ℕ) :
    op F X (Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)) =
      lastSwap (tensorPower (F.obj X) n) (F.obj X) := by
  have h : Implements C (Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)) [0] := by
    intro A B v
    let σ := Equiv.swap (0 : Fin (n + 2)) (Fin.succ 0)
    have he : (fun j : Fin n => (v ∘ σ) j.succ.succ) = fun j => v j.succ.succ := by
      funext j
      exact congrArg v (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e)))
    rw [wordMap, wordMap, wordMap, wordMap, Category.comp_id, Category.comp_id]
    change _ = _ ≫ ((pack (fun j : Fin n => (v ∘ σ) j.succ.succ) ⊗ₘ (v ∘ σ) (Fin.succ 0)) ⊗ₘ
      (v ∘ σ) 0)
    rw [he]
    simp only [Function.comp_apply, σ, Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact pack_swap C.carrier (pack (fun j : Fin n => v j.succ.succ)) (v (Fin.succ 0)) (v 0)
  apply (cancel_mono (powerComparison F X (n+2)).hom).mp
  rw [← transport, action_of_implements C h, compare_word, wordMap, wordMap, Category.comp_id]
  rfl

omit [F.Braided] in
lemma op_natural (f : F.obj X ⟶ F.obj Y) (σ : Equiv.Perm (Fin n)) :
    powerMap f n ≫ op F Y σ = op F X σ ≫ powerMap f n := wordMap_natural f n _

end Transport

end OMA.S_arxiv_2306_09745.Regularity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur

/-! ### Isolating the part of a relation that fixes the final strand -/

section Factorization

variable {D : Type*} [Category* D] [MonoidalCategory D]
  {P Q A B : D} (f : P ⟶ Q)

/-- The parameter and the variable are separated by two occurrences of `f`. -/
def Mixed (z : A ⊗ P ⟶ B ⊗ Q) : Prop :=
  ∃ d : A ⊗ Q ⟶ B ⊗ P, z = A ◁ f ≫ d ≫ B ◁ f

lemma Mixed.whisker {A' B' : D} {z : A ⊗ P ⟶ B ⊗ Q}
    (hz : Mixed f z) (a : A' ⟶ A) (b : B ⟶ B') :
    Mixed f (a ▷ P ≫ z ≫ b ▷ Q) := by
  obtain ⟨d, rfl⟩ := hz
  refine ⟨a ▷ Q ≫ d ≫ b ▷ P, ?_⟩
  simp only [Category.assoc, whisker_exchange_assoc, whisker_exchange]

lemma mixed_swap [SymmetricCategory D] (b : A ⟶ B) :
    Mixed f (((b ⊗ₘ f) ⊗ₘ f) ≫ lastSwap B Q) := by
  have hn : ((𝟙 B ⊗ₘ f) ⊗ₘ 𝟙 Q) ≫ lastSwap B Q =
      cross B P Q ≫ ((𝟙 B ⊗ₘ 𝟙 Q) ⊗ₘ f) := by
    simp only [lastSwap, cross, Category.assoc, associator_naturality_assoc,
      ← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, BraidedCategory.braiding_naturality]
  have hc : ((b ⊗ₘ f) ⊗ₘ f) =
      (A ⊗ P) ◁ f ≫ ((b ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Q) ≫ ((𝟙 B ⊗ₘ f) ⊗ₘ 𝟙 Q) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, Category.id_comp,
      Category.comp_id, Category.comp_id]
  refine ⟨((b ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Q) ≫ cross B P Q, ?_⟩
  rw [hc, Category.assoc, Category.assoc, hn, id_tensorHom_id, id_tensorHom, Category.assoc]

variable [Preadditive D]

lemma Mixed.neg {z : A ⊗ P ⟶ B ⊗ Q} (h : Mixed f z) : Mixed f (-z) := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨-d, by rw [Preadditive.neg_comp, Preadditive.comp_neg]⟩

lemma mixed_sum {k : Type*} [Field k] [Linear k D]
    {ι : Type*} (s : Finset ι) (a : ι → k) (z : ι → (A ⊗ P ⟶ B ⊗ Q))
    (h : ∀ i ∈ s, Mixed f (z i)) : Mixed f (∑ i ∈ s, a i • z i) := by
  classical
  unfold Mixed at h
  choose! d hd using h
  refine ⟨∑ i ∈ s, a i • d i, ?_⟩
  simp only [Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_sum,
    Linear.comp_smul]
  exact Finset.sum_congr rfl (fun i hi => congrArg (a i • ·) (hd i hi))

end Factorization

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {D : Type (u+1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y : C.carrier}

variable {n : ℕ}

/-- The permutation family attached to a morphism of free objects. -/
noncomputable def perms (f : F.obj X ⟶ F.obj Y) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : tensorPower (F.obj X) n ⟶ tensorPower (F.obj Y) n :=
  powerMap f n ≫ op F Y σ

lemma fixed (f : F.obj X ⟶ F.obj Y) (σ : Equiv.Perm (Fin n)) :
    perms F f (n+1) (shift σ) = (perms F f n σ ⊗ₘ f) := by
  rw [perms, op_shift, perms]
  change (powerMap f n ⊗ₘ f) ≫ (op F Y σ ▷ F.obj Y) = _
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

lemma moving (f : F.obj X ⟶ F.obj Y) (σ : Equiv.Perm (Fin (n+1))) (h : σ 0 ≠ 0) :
    Mixed f (A := tensorPower (F.obj X) n) (B := tensorPower (F.obj Y) n)
      (perms F f (n+1) σ) := by
  cases n with
  | zero => exact False.elim (h (by omega))
  | succ n =>
    obtain ⟨π,τ,rfl⟩ := split_move σ h
    rw [perms, op_mul, op_mul, ← Category.assoc, ← Category.assoc, op_natural,
      op_shift, op_shift, op_first]
    erw [Category.assoc, Category.assoc]
    have hh := Mixed.whisker f (mixed_swap f (powerMap f n)) (op F X π) (op F Y τ)
    rw [Category.assoc _ (lastSwap _ _) _] at hh
    exact hh

end OMA.S_arxiv_2306_09745.Regularity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur

section Sum

variable {k : Type*} [Field k] {D : Type*} [Category* D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]

lemma sum_tensor {A B P Q : D} {ι : Type*} [Fintype ι] (a : ι → k)
    (x : ι → (A ⟶ B)) (f : P ⟶ Q) :
    (∑ i, a i • x i) ⊗ₘ f = ∑ i, a i • (x i ⊗ₘ f) := by
  let L := (tensorRight P).mapLinearMap k (X := A) (Y := B)
  simp only [MonoidalCategory.tensorHom_def]
  change L (∑ i, a i • x i) ≫ _ = _
  rw [map_sum]
  simp only [map_smul, Preadditive.sum_comp, Linear.smul_comp]
  rfl

end Sum

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {D : Type (u+1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y : C.carrier}

variable [Abelian D] [Linear k D]
  [F.Additive] [F.Faithful]

include F in
omit [Linear k D] in
lemma one_nonzero : 𝟙 (𝟙_ D) ≠ 0 := by
  intro hz
  have he : 𝟙 (F.obj (𝟙_ C.carrier)) = 0 := by
    apply (cancel_epi (ε F)).mp
    rw [Category.comp_id, comp_zero]
    rw [← Category.id_comp (ε F), hz, zero_comp]
  apply (IsZero.iff_id_eq_zero _).not.mp (nonzero_unit C)
  apply F.map_injective
  rwa [F.map_id, F.map_zero]

lemma zero_indep (f : F.obj X ⟶ F.obj Y) : LinearIndependent k (perms F f 0) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb i
  have he (a : Equiv.Perm (Fin 0)) : a = 1 := by
    apply Equiv.ext
    exact fun j => j.elim0
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ hj => False.elim (hj ((he j).trans (he i).symm))), he i, perms, op_one,
    Category.comp_id] at hb
  rw [he i]
  exact (smul_eq_zero.mp hb).resolve_right (one_nonzero F)

omit [F.Faithful] in
lemma some_dependence [F.Linear k] (f : F.obj X ⟶ F.obj Y) (h : HasRelation C Y) :
    ∃ n, ¬ LinearIndependent k (perms F f n) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r+1, fun hI => hr ?_⟩
  let e := powerComparison F Y (r+1)
  let L := (Linear.rightComp k _ e.inv).comp
    ((Linear.leftComp k _ (powerMap f (r+1) ≫ e.hom)).comp
      (F.mapLinearMap k (X := tensorPower Y (r+1)) (Y := tensorPower Y (r+1))))
  have he : L ∘ (action C Y (n := r+1)) = perms F f (r+1) := by
    funext σ
    change ((powerMap f (r+1) ≫ e.hom) ≫ F.map (action C Y σ)) ≫ e.inv = _
    rw [Category.assoc _ e.hom, show e.hom ≫ _ = _ from transport F Y σ,
      Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  exact LinearIndependent.of_comp L (he.symm ▸ hI)

omit [F.Additive] [F.Faithful] in
lemma centered (f : F.obj X ⟶ F.obj Y) (n : ℕ) (h : ¬ LinearIndependent k (perms F f n)) :
    ∃ a : Equiv.Perm (Fin n) → k, a 1 ≠ 0 ∧ ∑ τ, a τ • perms F f n τ = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨a,ha,π,hπ⟩ := h
  refine ⟨fun σ => a (π * σ), by simpa using hπ, ?_⟩
  have he := (Equiv.sum_comp (Equiv.mulLeft π) (fun τ => a τ • perms F f n τ)).trans ha
  have : IsIso (op F X π) := iso_word _ _ _
  apply (cancel_epi (op F X π)).mp
  simp only [Preadditive.comp_sum, Linear.comp_smul, perms, ← Category.assoc, ← op_natural,
    comp_zero]
  simpa only [Equiv.coe_mulLeft, perms, op_mul, ← Category.assoc] using he

lemma first_dependency [F.Linear k] (f : F.obj X ⟶ F.obj Y) (h : HasRelation C Y) :
    ∃ n, LinearIndependent k (perms F f n) ∧
      ∃ a : Equiv.Perm (Fin (n+1)) → k, a 1 ≠ 0 ∧ ∑ τ, a τ • perms F f (n+1) τ = 0 := by
  classical
  have hd := some_dependence F f h
  have hmin := Nat.find_spec hd
  have hn : Nat.find hd ≠ 0 := by
    intro he
    rw [he] at hmin
    exact hmin (zero_indep F f)
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [he] at hmin
  exact ⟨n,not_not.mp (Nat.find_min hd (by omega)), centered F f _ hmin⟩

variable [MonoidalPreadditive D] [MonoidalLinear k D]

omit [F.Additive] [F.Faithful] in
lemma sum_fixed (f : F.obj X ⟶ F.obj Y) {n : ℕ} (a : Equiv.Perm (Fin (n+1)) → k) :
    (∑ τ : Equiv.Perm (Fin n), a (shift τ) • perms F f n τ) ⊗ₘ f =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n+1)) => σ 0 = 0),
        a σ • perms F f (n+1) σ := by
  rw [sum_tensor]
  refine Finset.sum_bij (fun τ _ => shift τ) ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, shift_zero τ⟩
  · intro τ _ π _ h
    exact shift_inj h
  · intro σ h
    obtain ⟨τ,hτ⟩ := lift_fixed σ (Finset.mem_filter.mp h).2
    exact ⟨τ,Finset.mem_univ _,hτ⟩
  · intro τ _
    rw [fixed]
    rfl

/-- The minimal relation gives a nonzero coefficient morphism `x` such that
`x ⊗ f` factors through `f` on *both* sides. The coefficient need not be a
scalar. The dual objects and the simple unit will be used only for cancellation. -/
theorem parameter [F.Linear k] (f : F.obj X ⟶ F.obj Y) (h : HasRelation C Y) :
    ∃ (n : ℕ) (x : tensorPower (F.obj X) n ⟶ tensorPower (F.obj Y) n),
      x ≠ 0 ∧ Mixed f (x ⊗ₘ f) := by
  classical
  obtain ⟨n,hn,a,ha,he⟩ := first_dependency F f h
  refine ⟨n, ∑ τ : Equiv.Perm (Fin n), a (shift τ) • perms F f n τ, ?_, ?_⟩
  · intro hx
    apply ha
    simpa only [shift_one] using
      Fintype.linearIndependent_iff.mp hn (fun τ => a (shift τ)) hx 1
  · let s := Finset.univ.filter (fun σ : Equiv.Perm (Fin (n+1)) => ¬ σ 0 = 0)
    have hm : Mixed f (A := tensorPower (F.obj X) n) (B := tensorPower (F.obj Y) n)
        (∑ σ ∈ s, a σ • perms F f (n+1) σ) := by
      apply mixed_sum f s a (fun σ => perms F f (n+1) σ)
      exact fun σ hs => moving F f σ (Finset.mem_filter.mp hs).2
    have eq := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Equiv.Perm (Fin (n+1)) => σ 0 = 0)
      (fun σ => a σ • perms F f (n+1) σ)).trans he
    rw [sum_fixed F f a, eq_neg_of_add_eq_zero_left eq]
    exact Mixed.neg f hm

end OMA.S_arxiv_2306_09745.Regularity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur

open FreeTests FreeTests.Quotients

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y : C.carrier}

/-- A nonzero map to the free unit is epic. This is one of the tests in
`FreeTests.Quotients.Split.H1`. -/
def EpicScalars : Prop :=
  ∀ (V : C.carrier) (t : F.obj V ⟶ F.obj (𝟙_ C.carrier)), t ≠ 0 → Epi t

/-- A matrix coefficient with both parameter objects in the range of F. -/
def Regular {P Q : D} (f : P ⟶ Q) : Prop :=
  ∃ (V W : C.carrier) (x : F.obj V ⟶ F.obj W), x ≠ 0 ∧ Mixed f (x ⊗ₘ f)

lemma regular [Linear k D] [MonoidalLinear k D]
    [F.Additive] [F.Linear k] [F.Faithful]
    (f : F.obj X ⟶ F.obj Y) (h : HasRelation C Y) : Regular F f := by
  obtain ⟨n,x,hx,hm⟩ := parameter F f h
  let a := powerComparison F X n
  let b := powerComparison F Y n
  refine ⟨tensorPower X n, tensorPower Y n, a.inv ≫ x ≫ b.hom, ?_, ?_⟩
  · intro hz
    apply hx
    apply (cancel_mono b.hom).mp
    apply (cancel_epi a.inv).mp
    rw [hz, zero_comp, comp_zero]
  · have ht := Mixed.whisker f hm a.inv b.hom
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp] at ht
    exact ht

omit [MonoidalPreadditive D] in
lemma epi_to_unit (he : EpicScalars F) (t : (F.obj X) ⊗ (F.obj Y) ⟶ 𝟙_ D)
    (ht : t ≠ 0) : Epi t := by
  have hn : δ F X Y ≫ t ≫ ε F ≠ 0 := by
    intro hz
    apply ht
    apply (cancel_mono (ε F)).mp
    apply (cancel_epi (δ F X Y)).mp
    rw [hz, zero_comp, comp_zero]
  have := he _ _ hn
  have : Epi (t ≫ ε F) := epi_of_epi_fac (show δ F X Y ≫ (t ≫ ε F) = _ from rfl)
  have : Epi ((t ≫ ε F) ≫ η F) := by infer_instance
  rw [Category.assoc, Functor.Monoidal.ε_η, Category.comp_id] at this
  exact this

variable [∀ Z : D, PreservesFiniteColimits (tensorRight Z)]

/-- A nonzero free-to-free arrow can be cancelled against *any* tensor
factor, even if that factor is not dualizable. -/
lemma tensor_nonzero (he : EpicScalars F) {T U : D} (f : F.obj X ⟶ F.obj Y)
    (g : T ⟶ U) (hf : f ≠ 0) (hg : g ≠ 0) : f ⊗ₘ g ≠ 0 := by
  intro h
  let Y' := F.obj (Yᘁ)
  let _ := (free_pair F Y).some
  let t := (tensorLeftHomEquiv (F.obj X) (F.obj Y) Y' (𝟙_ D)).symm
  let d := (tensorLeftHomEquiv (F.obj Y) (F.obj Y) Y' (𝟙_ D)).symm (ρ_ _).inv
  let p := (Y' ◁ f) ≫ d
  have hp : p ≠ 0 := by
    intro hh
    apply hf
    apply (cancel_mono (ρ_ (F.obj Y)).inv).mp
    apply t.injective
    dsimp only [t]
    rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    exact hh
  have := epi_to_unit F he p hp
  have : Epi (p ▷ T) := (tensorRight T).map_epi _
  have hz : ((Y' ◁ f) ⊗ₘ g) = 0 := by
    apply (cancel_mono (α_ Y' (F.obj Y) U).hom).mp
    rw [← id_tensorHom, associator_naturality, h, id_tensorHom,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero, zero_comp]
  have hpz : p ⊗ₘ g = 0 := by
    have hh := congrArg (fun a => a ≫ (d ▷ U)) hz
    simpa only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, zero_comp, p] using hh
  rw [MonoidalCategory.tensorHom_def] at hpz
  have hh : 𝟙_ D ◁ g = 0 := (cancel_epi (p ▷ T)).mp (by rw [hpz, comp_zero])
  apply hg
  apply (cancel_epi (λ_ T).hom).mp
  rw [← leftUnitor_naturality, hh, zero_comp, comp_zero]

/-- An obstruction to lifting a subobject can be detected with a free target.
No finiteness of the length in the ambient category is assumed. -/
lemma test_with_parameter (he : EpicScalars F) {P Q U : D} (f : P ⟶ Q) (hf : Regular F f)
    (v : U ⟶ Q) (hv : ¬ Below v f) :
    ∃ (V W : C.carrier) (z : F.obj V ⊗ Q ⟶ F.obj W ⊗ Q),
      F.obj V ◁ f ≫ z = 0 ∧ F.obj V ◁ v ≫ z ≠ 0 := by
  obtain ⟨V,W,x,hx,d,hd⟩ := hf
  unfold Below at hv
  push Not at hv
  obtain ⟨T,t,ht,hne⟩ := hv
  refine ⟨V,W, x ▷ Q - d ≫ F.obj W ◁ f, ?_, ?_⟩
  · rw [Preadditive.comp_sub, ← hd, sub_eq_zero, MonoidalCategory.tensorHom_def']
  · intro hz
    have hh := congrArg (fun b => b ≫ (F.obj W ◁ t)) hz
    rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Category.assoc,
      Category.assoc d, ← whiskerLeft_comp, ht, MonoidalPreadditive.whiskerLeft_zero, comp_zero,
      comp_zero, sub_zero, zero_comp] at hh
    apply tensor_nonzero F he x (v ≫ t) hx hne
    rw [MonoidalCategory.tensorHom_def', whiskerLeft_comp, Category.assoc,
      whisker_exchange]
    exact hh

omit [∀ Z : D, PreservesFiniteColimits (tensorRight Z)] [SymmetricCategory D] [F.Braided] in
lemma transpose_zero {V H : C.carrier} {U T : D} [ExactPairing (F.obj H) (F.obj V)]
    (z : F.obj V ⊗ U ⟶ T) {P : D} (a : P ⟶ U) :
    a ≫ (tensorLeftHomEquiv U (F.obj H) (F.obj V) T) z = 0 ↔ F.obj V ◁ a ≫ z = 0 := by
  let l := tensorLeftHomEquiv P (F.obj H) (F.obj V) T
  rw [← l.symm.injective.eq_iff, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  have hz : l.symm 0 = 0 := by
    dsimp only [l, tensorLeftHomEquiv]
    simp
  rw [hz]

lemma free_test (he : EpicScalars F) {P U : D}
    (f : P ⟶ F.obj Y) (hf : Regular F f)
    (v : U ⟶ F.obj Y) (hv : ¬ Below v f) :
    ∃ (Z : C.carrier) (q : F.obj Y ⟶ F.obj Z), f ≫ q = 0 ∧ v ≫ q ≠ 0 := by
  obtain ⟨V,W,z,hf,hv⟩ := test_with_parameter F he f hf v hv
  let _ : HasLeftDual V := BraidedCategory.hasLeftDualOfHasRightDual
  let H := ᘁV
  let _ : ExactPairing (F.obj H) (F.obj V) :=
    (map_pair_aux F H V (μ F _ _ ≫ F.map (ε_ H V) ≫ η F)
      (ε F ≫ F.map (η_ H V) ≫ δ F _ _) (by simp) (by simp)).some
  let L := tensorLeftHomEquiv (F.obj Y) (F.obj H) (F.obj V) (F.obj W ⊗ F.obj Y)
  let e := F.obj H ◁ μ F W Y ≫ μ F H (W ⊗ Y)
  have : IsIso e := by unfold e; infer_instance
  refine ⟨H ⊗ W ⊗ Y, L z ≫ e, ?_, ?_⟩
  · rw [← Category.assoc, (transpose_zero F (H := H) z f).mpr hf, zero_comp]
  · intro h
    apply hv
    apply (transpose_zero F (H := H) z v).mp
    apply (cancel_mono e).mp
    rw [zero_comp, Category.assoc]
    exact h

end OMA.S_arxiv_2306_09745.Regularity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur

/-! ### Intersections without assuming flatness of arbitrary objects -/

open FreeTests.Quotients

section Carry

variable {D : Type*} [Category* D] [MonoidalCategory D]
  {V W P Q A B T : D}

def carry (a : V ⊗ Q ⟶ W ⊗ Q) (t : T ⟶ Q ⊗ B) : V ⊗ T ⟶ W ⊗ Q ⊗ B :=
  V ◁ t ≫ (α_ V Q B).inv ≫ a ▷ B ≫ (α_ W Q B).hom

lemma carry_pre (a : V ⊗ Q ⟶ W ⊗ Q) (t : T ⟶ Q ⊗ B) {U : D} (p : U ⟶ T) :
    V ◁ p ≫ carry a t = carry a (p ≫ t) := by
  rw [carry, carry, whiskerLeft_comp, Category.assoc]

lemma carry_scalar (x : V ⟶ W) (t : T ⟶ Q ⊗ B) :
    carry (x ▷ Q) t = x ⊗ₘ t := by
  rw [carry, MonoidalCategory.tensorHom_def']
  monoidal

lemma carry_left (f : P ⟶ Q) (s : T ⟶ P ⊗ B) (a : V ⊗ Q ⟶ W ⊗ Q) :
    carry a (s ≫ f ▷ B) =
      V ◁ s ≫ (α_ V P B).inv ≫ (V ◁ f ≫ a) ▷ B ≫ (α_ W Q B).hom := by
  rw [carry, whiskerLeft_comp, comp_whiskerRight]
  monoidal

lemma carry_right (f : P ⟶ Q) (g : A ⟶ B) (s : T ⟶ Q ⊗ A) (d : V ⊗ Q ⟶ W ⊗ P) :
    carry (d ≫ W ◁ f) (s ≫ Q ◁ g) =
      V ◁ s ≫ (α_ V Q A).inv ≫ d ▷ A ≫ (α_ W P A).hom ≫ W ◁ (f ⊗ₘ g) := by
  rw [carry, whiskerLeft_comp, comp_whiskerRight, MonoidalCategory.tensorHom_def',
    whiskerLeft_comp]
  calc
    _ = V ◁ s ≫ (α_ V Q A).inv ≫ (V ⊗ Q) ◁ g ≫ d ▷ B ≫
        (W ◁ f) ▷ B ≫ (α_ W Q B).hom := by monoidal
    _ = _ := by rw [whisker_exchange_assoc]; monoidal

end Carry

open FreeTests FreeTests.Quotients

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y : C.carrier}

variable [∀ Z : D, PreservesFiniteColimits (tensorRight Z)]
  [∀ Z : D, PreservesFiniteColimits (tensorLeft Z)]

lemma below_both (he : EpicScalars F) {P Q A B T : D}
    (f : P ⟶ Q) (hf : Regular F f) (g : A ⟶ B) (t : T ⟶ Q ⊗ B)
    (hl : Below t (f ▷ B)) (hr : Below t (Q ◁ g)) : Below t (f ⊗ₘ g) := by
  obtain ⟨V,W,x,hx,d,hd⟩ := hf
  let v := F.obj V
  let w := F.obj W
  have heq : x ⊗ₘ t = carry (d ≫ w ◁ f) t := by
    obtain ⟨_,p,ep,s,hp⟩ := below_lift _ _ hl
    have : Epi (v ◁ p) := (tensorLeft v).map_epi _
    apply (cancel_epi (v ◁ p)).mp
    rw [← carry_scalar, carry_pre, carry_pre, hp, carry_left, carry_left,
      ← MonoidalCategory.tensorHom_def', hd]
  intro R q hq
  by_contra hn
  apply tensor_nonzero F he x (t ≫ q) hx hn
  have heq' : x ⊗ₘ (t ≫ q) = (x ⊗ₘ t) ≫ w ◁ q := by
    rw [MonoidalCategory.tensorHom_def, whiskerLeft_comp, MonoidalCategory.tensorHom_def,
      Category.assoc]
  rw [heq', heq]
  obtain ⟨_,p,ep,s,hp⟩ := below_lift _ _ hr
  have : Epi (v ◁ p) := (tensorLeft v).map_epi _
  apply (cancel_epi (v ◁ p)).mp
  rw [← Category.assoc, carry_pre, hp, carry_right]
  simp only [Category.assoc, ← whiskerLeft_comp, hq, MonoidalPreadditive.whiskerLeft_zero,
    comp_zero]

/-- It suffices that the maps on the left have parametrized inverses. -/
lemma meet_of_regular (he : EpicScalars F)
    (reg : ∀ (X Y : C.carrier) (f : F.obj X ⟶ F.obj Y), Regular F f) : Meet F := by
  intro X Y Z W f g
  rw [imageSubobject_iso_comp (δ F X Z), imageSubobject_iso_comp (δ F X W),
    imageSubobject_iso_comp (δ F Y Z),
    tensorHom_id, id_tensorHom]
  apply le_antisymm
  · apply le_inf
    · apply (below_iff _ _).mp
      intro T q hq
      rw [Category.assoc] at hq
      rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, hq, comp_zero]
    · apply (below_iff _ _).mp
      intro T q hq
      rw [Category.assoc] at hq
      rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, hq, comp_zero]
  · let S := imageSubobject (f ▷ F.obj W ≫ μ F Y W) ⊓
      imageSubobject (F.obj Y ◁ g ≫ μ F Y W)
    have hs : imageSubobject S.arrow = S := by
      rw [imageSubobject_mono, Subobject.mk_arrow]
    have hl : Below S.arrow (f ▷ F.obj W ≫ μ F Y W) :=
      (below_iff _ _).mpr (hs.le.trans inf_le_left)
    have hr : Below S.arrow (F.obj Y ◁ g ≫ μ F Y W) :=
      (below_iff _ _).mpr (hs.le.trans inf_le_right)
    have h₁ : Below (S.arrow ≫ δ F Y W) (f ▷ F.obj W) := by
      intro R q hq
      rw [Category.assoc]
      apply hl
      rw [Category.assoc, Functor.Monoidal.μ_δ_assoc, hq]
    have h₂ : Below (S.arrow ≫ δ F Y W) (F.obj Y ◁ g) := by
      intro R q hq
      rw [Category.assoc]
      apply hr
      rw [Category.assoc, Functor.Monoidal.μ_δ_assoc, hq]
    have h := below_both F he f (reg X Y f) g _ h₁ h₂
    refine hs.ge.trans ((below_iff _ _).mp ?_)
    intro R q hq
    rw [Category.assoc] at hq
    simpa only [Category.assoc, Functor.Monoidal.δ_μ_assoc] using h R _ hq

/-- A first unconditional part of the earlier flatness test, for sources
satisfying the finite-degree tests. No generation assumption is used here. -/
theorem meet_of_moderate [Linear k D] [MonoidalLinear k D]
    [F.Additive] [F.Linear k] [F.Faithful]
    (he : EpicScalars F) (h : ModerateGrowth C) : Meet F :=
  meet_of_regular F he fun _ Y f => regular F f (Schur.relation_of_growth C Y h)

end OMA.S_arxiv_2306_09745.Regularity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur

/-! ### Finite length of the free objects -/

open FreeTests FreeTests.Quotients

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y : C.carrier}

variable [∀ Z : D, PreservesFiniteColimits (tensorRight Z)]

lemma pack_nonzero_free [F.Additive] [F.Faithful] (he : EpicScalars F)
    {n : ℕ} (v : Fin n → (F.obj X ⟶ F.obj Y)) (h : ∀ i, v i ≠ 0) : pack v ≠ 0 := by
  induction n with
  | zero => exact one_nonzero F
  | succ n ih =>
    let t := pack (fun j : Fin n => v j.succ)
    have ht : t ≠ 0 := ih (fun j => v j.succ) (fun _ => h _)
    change (t ⊗ₘ v 0) ≠ 0
    intro hz
    apply tensor_nonzero F he (v 0) t (h _) ht
    apply (cancel_epi (β_ (tensorPower (F.obj X) n) (F.obj X)).hom).mp
    rw [← BraidedCategory.braiding_naturality, hz, zero_comp, comp_zero]

/-- A strict chain of images can be tested on both sides by free objects.
Each test is on a finite direct sum in the source. -/
lemma free_tests (he : EpicScalars F) (reg : ∀ (Z : C.carrier)
    (f : F.obj Z ⟶ F.obj Y), Regular F f) (n : ℕ) (a : ℕ → Sample F (F.obj Y))
    (ha : ∀ i < n, imageSubobject (a i).2 < imageSubobject (a (i+1)).2) :
    ∃ (A B : C.carrier) (v : Fin n → (F.obj A ⟶ F.obj Y))
      (q : Fin n → (F.obj Y ⟶ F.obj B)),
      (∀ i, v i ≫ q i ≠ 0) ∧ ∀ i j, i < j → v i ≫ q j = 0 := by
  have sep (i : Fin n) := free_test F he (a i).2 (reg _ _) (a (i.val+1)).2
    (fun h => (ha i i.isLt).not_ge ((below_iff _ _).mp h))
  choose Z f hf hh using sep
  let P := fun i : Fin n => (a (i.val+1)).1
  let x : ∀ i, F.obj (P i) ⟶ F.obj Y := fun i => (a (i.val+1)).2
  obtain ⟨A,hA⟩ := FiberTests.common_retract (Set.range P) (Set.finite_range P)
  obtain ⟨B,hB⟩ := FiberTests.common_retract (Set.range Z) (Set.finite_range Z)
  choose j p hp using fun i => hA (P i) (Set.mem_range_self i)
  choose l u hu using fun i => hB (Z i) (Set.mem_range_self i)
  refine ⟨A,B,fun i => F.map (p i) ≫ x i, fun i => f i ≫ F.map (l i), ?_, ?_⟩
  · intro i hz
    have h := congrArg (fun t => F.map (j i) ≫ t ≫ F.map (u i)) hz
    apply hh i
    simpa only [Category.assoc, ← F.map_comp_assoc, ← F.map_comp, hp, hu, F.map_id,
      Category.id_comp, Category.comp_id, zero_comp, comp_zero] using h
  · intro i k hik
    have hm : StrictMono (fun j : Fin (n+1) => imageSubobject (a j).2) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      exact fun t => ha t t.isLt
    have hle : imageSubobject (x i) ≤ imageSubobject (a k).2 :=
      hm.monotone (show i.succ ≤ k.castSucc from (show i.val + 1 ≤ k.val from hik))
    have hz := (below_iff _ _).mpr hle _ _ (hf k)
    rw [Category.assoc, ← Category.assoc (x i), hz, zero_comp, comp_zero]

variable [Linear k D] [F.Additive] [F.Linear k] [F.Faithful]

/-- A chain of length n already implies independence of all n! operators
upstairs in the original category. -/
lemma force_independence (he : EpicScalars F) (reg : ∀ (Z : C.carrier)
    (f : F.obj Z ⟶ F.obj Y), Regular F f) (n : ℕ) (a : ℕ → Sample F (F.obj Y))
    (ha : ∀ i < n, imageSubobject (a i).2 < imageSubobject (a (i+1)).2) :
    LinearIndependent k (action C Y (n := n)) := by
  obtain ⟨A, B, v, q, diag, off⟩ := free_tests F he reg n a ha
  choose w hw using fun σ : Equiv.Perm (Fin n) => realizes_all D σ
  have hD : LinearIndependent k (fun σ => wordMap (F.obj Y) n (w σ)) := by
    refine independent_tests (pack v) _ (fun σ => pack (q ∘ σ)) ?_ ?_
    · intro σ
      rw [← Category.assoc, hw, Category.assoc, pack_comp]
      intro hz
      have := iso_word (F.obj A) n (w σ)
      apply pack_nonzero_free F he (fun i => v (σ i) ≫ q (σ i)) (fun _ => diag _)
      apply (cancel_epi (wordMap (F.obj A) n (w σ))).mp
      rw [comp_zero]
      exact hz
    · intro σ τ hστ
      obtain ⟨i, hi⟩ := perm_lt_at hστ
      rw [← Category.assoc, hw, Category.assoc, pack_comp, pack_zero _ i (off _ _ hi), comp_zero]
  choose b hb using fun σ => word_as_action C n (w σ)
  let e := powerComparison F Y n
  let L := (Linear.rightComp k _ e.inv).comp
    ((Linear.leftComp k _ e.hom).comp
      (F.mapLinearMap k (X := tensorPower Y n) (Y := tensorPower Y n)))
  have heq : L ∘ (action C Y ∘ b) = fun σ => wordMap (F.obj Y) n (w σ) := by
    funext σ
    change (e.hom ≫ F.map (action C Y (b σ))) ≫ e.inv = _
    rw [← hb σ Y, compare_word, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hC : LinearIndependent k (action C Y ∘ b) := LinearIndependent.of_comp L (heq.symm ▸ hD)
  have hinj : Function.Injective b := fun _ _ h => hC.injective (congrArg (action C Y) h)
  let π := Equiv.ofBijective b (Finite.injective_iff_bijective.mp hinj)
  have ht := hC.comp π.symm π.symm.injective
  change LinearIndependent k (action C Y ∘ π ∘ π.symm) at ht
  simpa only [Equiv.self_comp_symm, Function.comp_id] using ht

/-- Sharp elementary length test. A linear relation in degree `n+1` excludes
any strict chain of length `n+1` in the free object. -/
theorem length_test (he : EpicScalars F) (gen : Detect F)
    (reg : ∀ (Z : C.carrier) (f : F.obj Z ⟶ F.obj Y), Regular F f)
    {n : ℕ} (h : ¬ LinearIndependent k (action C Y (n := n+1))) :
    Order.height (⊤ : Subobject (F.obj Y)) ≤ (n : ℕ∞) := by
  by_contra! hn
  have hb : ((n+1 : ℕ) : ℕ∞) ≤ Order.height (⊤ : Subobject (F.obj Y)) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ENat.natCast_add_one_le_iff.mpr hn
  obtain ⟨p,_,hp⟩ := Order.exists_series_of_le_height (⊤ : Subobject (F.obj Y)) hb
  let s : ℕ → Subobject (F.obj Y) :=
    fun i => p ⟨min i p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hs : ∀ i < n+1, s i < s (i+1) := by
    intro i hi
    apply p.strictMono
    change min i p.length < min (i+1) p.length
    omega
  obtain ⟨a,ha,_⟩ := approximate F gen s (n+1) hs
  exact h (force_independence F he reg (n+1) a ha)

variable [MonoidalLinear k D]

lemma bound_at (he : EpicScalars F) (gen : Detect F) {n : ℕ}
    (h : ¬ LinearIndependent k (action C Y (n := n+1))) :
    Order.height (⊤ : Subobject (F.obj Y)) ≤ (n : ℕ∞) :=
  length_test F he gen (fun _ f => regular F f ⟨n,h⟩) h

theorem bounded (he : EpicScalars F) (gen : Detect F) (h : ModerateGrowth C) :
    Bounded F := by
  intro Y
  obtain ⟨n,hn⟩ := Schur.relation_of_growth C Y h
  exact ⟨n,bound_at F he gen hn⟩

theorem covers (he : EpicScalars F) (gen : Detect F) (h : ModerateGrowth C) :
    Covers F := by
  intro Y S
  obtain ⟨n,hn⟩ := bounded F he gen h Y
  exact one_image F gen S n ((Order.height_mono le_top).trans hn)

end OMA.S_arxiv_2306_09745.Regularity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur

/-! ### Compression for a source of moderate growth -/

open FreeTests FreeTests.Quotients

variable {k : Type u} [Field k] {C : PretannakianCat k}
  {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalPreadditive D]
  (F : C.carrier ⥤ D) [F.Braided] {X Y : C.carrier}

variable [∀ Z : D, PreservesFiniteColimits (tensorRight Z)]

variable [∀ Z : D, PreservesFiniteColimits (tensorLeft Z)]
  [Linear k D] [MonoidalLinear k D] [F.Additive] [F.Linear k] [F.Faithful]

/-- The conclusion of the old free-image test on a moderate source.
Neither local lifts nor finite generation of the extension is needed. -/
theorem free_image_tests (he : EpicScalars F) (gen : Detect F) (h : ModerateGrowth C) :
    Bounded F ∧ Covers F ∧ Meet F :=
  ⟨bounded F he gen h, covers F he gen h, meet_of_moderate F he h⟩

/-- Every such extension of a moderate incompressible category is full, even
when the ambient category is not assumed rigid, finite length or small. -/
theorem full [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (he : EpicScalars F) (gen : Detect F) (h : ModerateGrowth C)
    (scalar : ∀ f : F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier), ∃ a : k,
      f = a • 𝟙 (F.obj (𝟙_ C.carrier))) (hi : Incompressible C) : F.Full := by
  obtain ⟨bnd,cv,meet⟩ := free_image_tests F he gen h
  by_contra nf
  exact compression_of_meet F cv bnd meet scalar nf hi

/-- The extension part of the older split now implies subterminality in the
moderate case on its own. Its H1, H2 and H3 need not be assumed here. -/
theorem subterminal_of_extension (ext : FreeTests.Quotients.Split.H4.{u})
    [IsAlgClosed k] (hi : Incompressible C) (hg : ModerateGrowth C) : Subterminal C := by
  intro A J L
  by_contra hn
  obtain ⟨E, ce, ab, ld, md, sd, mp, ml, tl, tr, T, br, ad, li, fa, lim, col,
    ⟨Z, f, hf⟩, scalar, gen, _, epi, _⟩ := ext k C (Or.inr ⟨A,J,L,hn⟩)
  have := full T epi gen hg scalar hi
  exact hf (T.preimage f) (T.map_preimage f)

end OMA.S_arxiv_2306_09745.Regularity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur

/-! ### Comparing two functors into the same abelian category -/

open FreeTests FreeTests.Quotients

variable {k : Type u} [Field k] {C B : PretannakianCat k}
  {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D]
  (F : C.carrier ⥤ D) [F.Braided] (G : B.carrier ⥤ D) [G.Braided]
  {X : C.carrier} {Y : B.carrier}

omit [Abelian D] in
lemma left_power {P Q : D} (i : P ⟶ Q) [Mono i] (n : ℕ) :
    Mono (tensorPower (G.obj Y) n ◁ i) := by
  induction n generalizing P Q with
  | zero =>
    change Mono ((𝟙_ D) ◁ i)
    exact mono_of_mono_fac (leftUnitor_naturality i)
  | succ n ih =>
    let _ := (free_pair G Y).some
    have := (tensorLeftAdjunction (G.obj Y) (G.obj (Yᘁ))).isRightAdjoint
    have : Mono (G.obj Y ◁ i) := (tensorLeft (G.obj Y)).map_mono _
    have := ih (G.obj Y ◁ i)
    let A := tensorPower (G.obj Y) n
    change Mono ((A ⊗ G.obj Y) ◁ i)
    have h : (A ⊗ G.obj Y) ◁ i ≫ (α_ A (G.obj Y) Q).hom =
        (α_ A (G.obj Y) P).hom ≫ A ◁ G.obj Y ◁ i := by monoidal
    exact mono_of_mono_fac h

omit [Abelian D] in
lemma mixed_mono (i : F.obj X ⟶ G.obj Y) [Mono i] (n : ℕ) : Mono (powerMap i n) := by
  induction n with
  | zero => exact inferInstanceAs (Mono (𝟙 (𝟙_ D)))
  | succ n ih =>
    let _ : HasLeftDual X := BraidedCategory.hasLeftDualOfHasRightDual
    let H := ᘁX
    let _ : ExactPairing (F.obj H) (F.obj X) :=
      (map_pair_aux F H X (μ F _ _ ≫ F.map (ε_ H X) ≫ η F)
        (ε F ≫ F.map (η_ H X) ≫ δ F _ _) (by simp) (by simp)).some
    have := (tensorRightAdjunction (F.obj H) (F.obj X)).isRightAdjoint
    have : Mono (powerMap i n ▷ F.obj X) := (tensorRight (F.obj X)).map_mono _
    have := left_power G (Y := Y) i n
    change Mono (powerMap i n ⊗ₘ i)
    rw [MonoidalCategory.tensorHom_def]
    infer_instance

variable [Linear k D] [F.Additive] [F.Linear k] [F.Faithful] [G.Additive] [G.Linear k]

lemma to_target_word (n m : ℕ) (w : Fin m → List ℕ)
    (hi : LinearIndependent k (fun j => wordMap X n (w j))) :
    LinearIndependent k (fun j => wordMap (F.obj X) n (w j)) := by
  let L := F.mapLinearMap k (X := tensorPower X n) (Y := tensorPower X n)
  have hj := hi.map' L (LinearMap.ker_eq_bot.mpr (fun _ _ h => F.map_injective h))
  exact independent_mono (powerComparison F X n).inv _
    (fun j => wordMap (F.obj X) n (w j))
    (fun j => by
      apply (cancel_epi (powerComparison F X n).hom).mp
      change _ = _ ≫ F.map (wordMap X n (w j)) ≫ _
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, compare_word, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]) hj

lemma independent_through (i : F.obj X ⟶ G.obj Y) [Mono i] (n m : ℕ) (w : Fin m → List ℕ)
    (hi : LinearIndependent k (fun j => wordMap X n (w j))) :
    LinearIndependent k (fun j => wordMap Y n (w j)) := by
  have := mixed_mono F G i n
  have hG := independent_mono (powerMap i n) _ (fun j => wordMap (G.obj Y) n (w j))
    (fun j => wordMap_natural i n (w j)) (to_target_word F _ _ w hi)
  have hT := independent_mono (powerComparison G Y n).hom _
    (fun j => G.map (wordMap Y n (w j))) (fun j => compare_word G Y n (w j)) hG
  exact LinearIndependent.of_comp (G.mapLinearMap k) hT

lemma relation_through (i : F.obj X ⟶ G.obj Y) [Mono i] {n : ℕ}
    (hn : ¬ LinearIndependent k (action B Y (n := n))) :
    ¬ LinearIndependent k (action C X (n := n)) := by
  intro hi
  let a : Fin n.factorial ≃ Equiv.Perm (Fin n) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
  have hY := independent_through F G i n n.factorial (fun j => moves C (a j))
    (hi.comp a a.injective)
  choose b hb using fun j => word_as_action B n (moves C (a j))
  have ht : LinearIndependent k (action B Y ∘ b) := by
    have heq : action B Y ∘ b = fun j => wordMap Y n (moves C (a j)) :=
      funext fun j => (hb j Y).symm
    rwa [heq]
  have hinj : Function.Injective b := fun _ _ h => ht.injective (congrArg (action B Y) h)
  let π := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr
    ⟨hinj,Fintype.card_congr a⟩)
  have h' := ht.comp π.symm π.symm.injective
  change LinearIndependent k (action B Y ∘ π ∘ π.symm) at h'
  apply hn
  simpa only [Equiv.self_comp_symm, Function.comp_id] using h'

end OMA.S_arxiv_2306_09745.Regularity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Regularity
universe u

open Schur

/-! ### An essential image theorem -/

open FreeTests FreeTests.Quotients

variable {k : Type u} [Field k] {C B : PretannakianCat k}
  {D : Type (u+1)} [Category.{u} D] [Abelian D] [MonoidalCategory D]
  [SymmetricCategory D]
  (F : C.carrier ⥤ D) [F.Braided] (G : B.carrier ⥤ D) [G.Braided]
  {X : C.carrier} {Y : B.carrier}

omit [Abelian D] [MonoidalCategory D] [SymmetricCategory D] in
lemma height_subobject {T : D} (S : Subobject T) :
    Order.height S = Order.height (⊤ : Subobject (S : D)) := by
  apply WithBot.coe_injective
  rw [Order.height_eq_krullDim_Iic, Order.height_top_eq_krullDim]
  exact (Order.krullDim_eq_of_orderIso (Subobject.subobjectOrderIso S)).symm

omit [MonoidalCategory D] [SymmetricCategory D] [F.Braided] in
lemma from_quotient [F.Full] [PreservesFiniteColimits F] (cv : Covers F)
    {T : D} (ht : Quot F T) : F.essImage T := by
  obtain ⟨X,p,ep⟩ := ht
  obtain ⟨Z,q,eq⟩ := by_mono F cv (kernel.ι p)
  let f := F.preimage (q ≫ kernel.ι p)
  have h : F.map f = q ≫ kernel.ι p := F.map_preimage _
  obtain ⟨e⟩ := two_stage p q
  exact ⟨cokernel f, ⟨PreservesCokernel.iso F f ≪≫ cokernelIsoOfEq h ≪≫ e⟩⟩

omit [MonoidalCategory D] [SymmetricCategory D] [F.Braided] in
lemma eventually_whole [F.Additive] (gen : Detect F) {T : D} (n : ℕ)
    (h : ∀ (X : C.carrier) (p : F.obj X ⟶ T),
      Order.height (imageSubobject p) ≤ (n : ℕ∞)) : Quot F T := by
  by_contra hn
  have step (m : ℕ) : ∃ a : Sample F T, (m : ℕ∞) ≤ Order.height (imageSubobject a.2) := by
    induction m with
    | zero => exact ⟨⟨𝟙_ C.carrier, 0⟩,by simp⟩
    | succ m ih =>
      obtain ⟨a,ha⟩ := ih
      have lt : imageSubobject a.2 < ⊤ := by
        apply lt_of_le_of_ne le_top
        intro ht
        have : IsIso (imageSubobject a.2).arrow :=
          (Subobject.isIso_iff_mk_eq_top _).mpr (by rw [Subobject.mk_arrow, ht])
        exact hn ⟨a.1,a.2,by
          have he := imageSubobject_arrow_comp a.2
          rw [← he]
          infer_instance⟩
      obtain ⟨b,hb,_⟩ := increase F gen lt a le_rfl
      refine ⟨b,?_⟩
      rw [Nat.cast_succ]
      exact (add_le_add_left ha 1).trans (Order.height_add_one_le hb)
  obtain ⟨a,ha⟩ := step (n+1)
  exact (Nat.not_succ_le_self n) (ENat.natCast_le_natCast.mp (ha.trans (h a.1 a.2)))

variable [MonoidalPreadditive D] [∀ Z : D, PreservesFiniteColimits (tensorRight Z)]
  [∀ Z : D, PreservesFiniteColimits (tensorLeft Z)]
  [Linear k D] [MonoidalLinear k D] [F.Additive] [F.Linear k] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [G.Linear k]

/-- The images of free objects from the first source need not be known to
cover the second source. A finite relation on Y uniformly bounds the lengths
of all their images in G(Y), so the generating property supplies a cover. -/
theorem absorb (he : EpicScalars F) (gen : Detect F) (hg : ModerateGrowth C)
    (scalar : ∀ f : F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier), ∃ a : k,
      f = a • 𝟙 (F.obj (𝟙_ C.carrier))) (hi : Incompressible C)
    (hy : HasRelation B Y) : F.essImage (G.obj Y) := by
  have := full F he gen hg scalar hi
  have cv := covers F he gen hg
  obtain ⟨n,hn⟩ := hy
  apply from_quotient F cv
  apply eventually_whole F gen n
  intro Z p
  obtain ⟨T,⟨e⟩⟩ := from_quotient F cv
    (T := (imageSubobject p : D)) ⟨Z,factorThruImageSubobject p,by infer_instance⟩
  let j := e.hom ≫ (imageSubobject p).arrow
  have hj : Mono j := by unfold j; infer_instance
  rw [height_subobject]
  exact (length_le_mono e.inv).trans (bound_at F he gen (relation_through F G j hn))

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

omit [MonoidalPreadditive D] [∀ Z : D, PreservesFiniteColimits (tensorRight Z)]
  [∀ Z : D, PreservesFiniteColimits (tensorLeft Z)] [MonoidalLinear k D] in
lemma lift_with_ambient [F.Full] (h : ∀ Y, F.essImage (G.obj Y)) :
    Nonempty (TensorFunctor B C) := by
  have : F.essImage.IsMonoidal := {
    prop_unit := ⟨_, ⟨(Functor.Monoidal.εIso F).symm⟩⟩
    prop_tensor := by
      rintro _ _ ⟨X, ⟨i⟩⟩ ⟨Y, ⟨j⟩⟩
      exact ⟨X ⊗ Y, ⟨(Functor.Monoidal.μIso F X Y).symm ≪≫ (i ⊗ᵢ j)⟩⟩ }
  let e := F.toEssImage.asEquivalence
  let K := F.essImage.lift G h
  let _ : K.Braided := (OMA.S_arxiv_2306_09745.braided_lift _ G h).some
  let _ : e.functor.Braided :=
    (OMA.S_arxiv_2306_09745.braided_lift F.essImage F F.obj_mem_essImage).some
  let _ : e.inverse.Braided := (braided_inverse e).some
  let L := K ⋙ e.inverse
  let i : L ⋙ F ≅ G := Functor.isoWhiskerRight (Functor.isoWhiskerLeft K e.counitIso) F.essImage.ι
  have : (L ⋙ F).Additive := Functor.additive_of_iso i.symm
  have : L.Additive := Functor.additive_of_comp_faithful L F
  have : (L ⋙ F).Linear k := Functor.linear_of_iso k i.symm
  have : L.Linear k := by
    constructor
    intro X Y f r
    apply F.map_injective
    rw [F.map_smul]
    exact (L ⋙ F).map_smul r f
  have : PreservesFiniteLimits (L ⋙ F) := preservesFiniteLimits_of_natIso i.symm
  have : PreservesFiniteColimits (L ⋙ F) := preservesFiniteColimits_of_natIso i.symm
  exact ⟨{ functor := L
           preservesFiniteLimits := preservesFiniteLimits_of_reflects_of_preserves L F
           preservesFiniteColimits := preservesFiniteColimits_of_reflects_of_preserves L F }⟩

include G in
/-- A common ambient category generated by the first image is enough.
No commutative square and no agreement on individual objects are requested. -/
theorem lift_second (he : EpicScalars F) (gen : Detect F) (hg : ModerateGrowth C)
    (scalar : ∀ f : F.obj (𝟙_ C.carrier) ⟶ F.obj (𝟙_ C.carrier), ∃ a : k,
      f = a • 𝟙 (F.obj (𝟙_ C.carrier))) (hi : Incompressible C)
    (hb : ModerateGrowth B) : Nonempty (TensorFunctor B C) := by
  have := full F he gen hg scalar hi
  exact lift_with_ambient F G fun Y =>
    absorb F G he gen hg scalar hi (Schur.relation_of_growth B Y hb)

end OMA.S_arxiv_2306_09745.Regularity

namespace OMA.S_arxiv_2306_09745.Regularity
#print axioms parameter
#print axioms free_image_tests
#print axioms full
#print axioms subterminal_of_extension
#print axioms lift_second
end OMA.S_arxiv_2306_09745.Regularity
