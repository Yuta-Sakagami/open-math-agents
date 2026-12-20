import QuotientsProgress

/-!
## 4小問の再構成

ここからの番号は `SharedLevel` のもの。H1 と H2 は有限判定の補題、
H4 はテンソル関手の降下であり、いずれも証明済みである。
`open_input_iff` は残る H3 と元の成長条件・共通の行き先の条件を結び付ける。
`FreeTests.Quotients.Split` の H3 は別の命題である。
-/

namespace OMA.S_arxiv_2306_09745.SharedLevel
open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

/-- A polynomial test over fields in the bottom universe. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ) (p : ℕ → MvPolynomial (Fin d) K)
    (x : ℕ → Fin d → K),
    (∀ i j : ℕ, i < j → MvPolynomial.eval (x j) (p i) = 0) →
    ∃ i, MvPolynomial.eval (x i) (p i) = 0

/-- Finite separation of supports. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Set (Finset (Fin n))), R.Nonempty →
    ∃ r ∈ R, ∀ B : Set (Finset (Fin n)), Disjoint R B →
      (∃ J ⊆ r, ∀ b ∈ B, ¬ J ⊆ b) ∨
      (∃ b ∈ B, ∃ J ⊆ b, ∀ s ∈ R, ¬ J ⊆ s)

/-- Open. Over each algebraically closed field, incompressible categories
have moderate growth. There is also one recipient for all moderate-growth
categories, with the one-object test for each pair of incoming functors.
The isomorphisms at different objects need not be chosen compatibly. -/
def H3 : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    (∀ D : PretannakianCat k, Incompressible D → ModerateGrowth D) ∧
    ∃ E : PretannakianCat k,
      (∀ B : PretannakianCat k, ModerateGrowth B → Nonempty (TensorFunctor B E)) ∧
      ∀ (A : PretannakianCat k) (F G : TensorFunctor A E) (M : A.carrier),
        ∃ e, FiberTests.AtObject F G M e

/-- Descent in a square having an embedding on the right.
Agreement on objects up to isomorphism suffices. -/
def H4 : Prop :=
  ∀ (k : Type u) [Field k] (A B D E : PretannakianCat k) (J : TensorFunctor D E),
    J.IsInjective → ∀ P : TensorFunctor A B, P.IsSurjective →
    ∀ (F : TensorFunctor A D) (K : TensorFunctor B E),
    (∀ X, Nonempty (K.functor.obj (P.functor.obj X) ≅ J.functor.obj (F.functor.obj X))) →
    Nonempty (TensorFunctor B D)

/-- The finite tests turn independently chosen isomorphisms into
a monoidal natural isomorphism in the common recipient. Descent then
gives the second part of the exact catalogue conclusion. -/
theorem main : H1 → H2 → H3.{u} → H4.{u} → Conjecture.{u} := by
  intro h₁ h₂ h₃ h₄ k _ _ D hi
  obtain ⟨growth, E, into, test⟩ := h₃ k
  have hs : Subterminal E := by
    intro A F G
    exact (FiberTests.iso_iff_at_object_aux F G h₁ h₂).mpr (test A F G)
  exact moderate_case hi (growth D hi) hs into OMA.S_arxiv_2306_09745.proof_H3 h₄

/-- The following proofs use only earlier results in this file. -/
theorem proof_H1 : H1 := FiberTests.proof_H1
theorem proof_H2 : H2 := FiberTests.proof_H2
theorem proof_H4 : H4.{u} := OMA.S_arxiv_2306_09745.proof_H4.{u}

/-- All three proofs at once, with no open hypotheses. -/
theorem three_proved : H1 ∧ H2 ∧ H4.{u} :=
  ⟨proof_H1, proof_H2, proof_H4⟩

/-- The only argument here is the open H3. -/
theorem of_H3 : H3.{u} → Conjecture.{u} :=
  fun h₃ => main proof_H1 proof_H2 h₃ proof_H4

/-- The two open conditions in the earlier growth reduction are exactly
the content of the new H3, even though its comparison is local at each M. -/
theorem open_input_iff :
    H3.{u} ↔ (OMA.S_arxiv_2306_09745.H1.{u} ∧ OMA.S_arxiv_2306_09745.H2.{u}) := by
  constructor
  · intro h
    refine ⟨fun k _ _ => (h k).1, ?_⟩
    intro k _ _
    obtain ⟨E, into, test⟩ := (h k).2
    refine ⟨E, ?_, into⟩
    intro A F G
    exact (FiberTests.iso_iff_at_object F G).mpr (test A F G)
  · rintro ⟨growth, recipient⟩ k _ _
    obtain ⟨E, hs, into⟩ := recipient k
    refine ⟨growth k, E, into, ?_⟩
    intro A F G
    exact (FiberTests.iso_iff_at_object F G).mp (hs A F G)

end OMA.S_arxiv_2306_09745.SharedLevel

/-!
A separate check on the earlier compression split. Here all four hypotheses
use the same universe. Its H3 is the compression theorem above.
-/
namespace OMA.S_arxiv_2306_09745.FreeTests.Quotients.Split

universe u

theorem catalogue_of_four :
    H1.{u} → H2.{u} → H3.{u} → H4.{u} → Conjecture.{u} :=
  reduction.{u}

end OMA.S_arxiv_2306_09745.FreeTests.Quotients.Split

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### Counting permutations without a long decreasing subsequence -/

variable {n r : ℕ}

/-- A decreasing subsequence of length `r` in the list of values of `σ`. -/
def Descent (r : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin r → Fin n, StrictMono f ∧ StrictAnti (σ ∘ f)

private def EndsAt (σ : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → Fin n, StrictMono f ∧ StrictAnti (σ ∘ f) ∧ f (Fin.last m) = i

private lemma ends_zero (σ : Equiv.Perm (Fin n)) (i : Fin n) : EndsAt σ i 0 :=
  ⟨fun _ => i, fun {_ _} h => by omega, fun {_ _} h => by omega, rfl⟩

private lemma ends_succ {σ : Equiv.Perm (Fin n)} {i j : Fin n} {m : ℕ}
    (h : EndsAt σ i m) (hij : i < j) (hji : σ j < σ i) : EndsAt σ j (m + 1) := by
  obtain ⟨f, hf, hg, hi⟩ := h
  let g : Fin (m + 2) → Fin n := Fin.snoc f j
  have he (a : Fin (m + 1)) : g a.castSucc = f a := Fin.snoc_castSucc _ _ _
  have hl : g (Fin.last (m + 1)) = j := Fin.snoc_last _ _
  refine ⟨g, ?_, ?_, hl⟩
  · intro a b
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => simp
      | cast a =>
        intro _
        rw [he, hl]
        exact lt_of_le_of_lt (hf.monotone (Fin.le_last a)) (by rwa [hi])
    | cast b =>
      induction a using Fin.lastCases with
      | last => intro hlt; exact False.elim ((not_lt_of_ge (Fin.le_last _)) hlt)
      | cast a =>
        intro hab
        rw [he, he]
        exact hf (by simpa using hab)
  · intro a b
    simp only [Function.comp_apply]
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => simp
      | cast a =>
        intro _
        rw [he, hl]
        exact lt_of_lt_of_le (by simpa [hi] using hji : σ j < (σ ∘ f) (Fin.last m))
          (hg.antitone (Fin.le_last a))
    | cast b =>
      induction a using Fin.lastCases with
      | last => intro hlt; exact False.elim ((not_lt_of_ge (Fin.le_last _)) hlt)
      | cast a =>
        intro hab
        rw [he, he]
        exact hg (by simpa using hab)

/-- Colour positions by the longest decreasing subsequence ending there.
With fewer than `r` positions in any such subsequence, each colour is increasing. -/
lemma colours {σ : Equiv.Perm (Fin n)} (h : ¬ Descent (r + 1) σ) :
    ∃ c : Fin n → Fin (r + 1), ∀ i j, i < j → σ j < σ i → c i < c j := by
  classical
  have hno (i : Fin n) : ¬ EndsAt σ i r := by
    rintro ⟨f,hf,hg,-⟩
    exact h ⟨f,hf,hg⟩
  have ex (i : Fin n) : ∃ m, ¬ EndsAt σ i m := ⟨r, hno i⟩
  refine ⟨fun i => ⟨Nat.find (ex i), Nat.lt_succ_of_le (Nat.find_min' (ex i) (hno i))⟩, ?_⟩
  intro i j hij hji
  change Nat.find (ex i) < Nat.find (ex j)
  by_contra! hle
  have hj : 0 < Nat.find (ex j) := Nat.pos_of_ne_zero fun he =>
    Nat.find_spec (ex j) (he.symm ▸ ends_zero σ j)
  have hi : EndsAt σ i (Nat.find (ex j) - 1) :=
    not_not.mp (Nat.find_min (ex i) (by omega))
  apply Nat.find_spec (ex j)
  simpa [Nat.sub_add_cancel hj] using ends_succ hi hij hji

lemma first_difference {α : Type*} (f g : Fin n → α) (h : f ≠ g) :
    ∃ i, f i ≠ g i ∧ ∀ j, j < i → f j = g j := by
  classical
  let s := Finset.univ.filter fun i => f i ≠ g i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, fun j hj => ?_⟩
  by_contra hne
  exact (not_le_of_gt hj) (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

private lemma no_first_drop {σ τ : Equiv.Perm (Fin n)} {c : Fin n → Fin r}
    (hc : ∀ i j, i < j → τ j < τ i → c i < c j)
    (hd : c ∘ σ.symm = c ∘ τ.symm) (i : Fin n) (hlt : σ i < τ i)
    (hp : ∀ j, j < i → σ j = τ j) : False := by
  let j := τ.symm (σ i)
  have hj : τ j = σ i := τ.apply_symm_apply _
  have hij : i < j := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · rw [h] at hj
      exact hlt.ne hj.symm
    · exact h.ne (σ.injective ((hp j h).trans hj))
  have := hc i j hij (hj.trans_lt hlt)
  have he : c i = c j := by simpa [j] using congrFun hd (σ i)
  exact this.ne he

/-- An increasing colouring is determined on both sides of a permutation by two
strings of colours. This gives an exponential bound independent of the field. -/
lemma card_avoid [DecidablePred (Descent (n := n) (r + 1))] :
    Fintype.card {σ : Equiv.Perm (Fin n) // ¬ Descent (r + 1) σ} ≤ ((r + 1)^2)^n := by
  classical
  let A := {σ : Equiv.Perm (Fin n) // ¬ Descent (r + 1) σ}
  let c : A → Fin n → Fin (r + 1) := fun σ => (colours σ.property).choose
  have hc (σ : A) : ∀ i j, i < j → σ.val j < σ.val i → c σ i < c σ j :=
    (colours σ.property).choose_spec
  let encode := fun σ : A => (c σ, c σ ∘ σ.val.symm)
  have inj : Function.Injective encode := by
    intro σ τ he
    have he1 : c σ = c τ := congrArg Prod.fst he
    have he2 : c σ ∘ σ.val.symm = c τ ∘ τ.val.symm := congrArg Prod.snd he
    apply Subtype.ext
    apply Equiv.ext
    by_contra h
    obtain ⟨i, hi, hp⟩ := first_difference σ.val τ.val (fun e => h (congrFun e))
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · rw [he1] at he2
      exact no_first_drop (hc τ) he2 i hlt hp
    · rw [← he1] at he2
      exact no_first_drop (hc σ) he2.symm i hlt (fun j hj => (hp j hj).symm)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, mul_pow]
    using Fintype.card_le_of_injective encode inj

/-- Reordering a decreasing subsequence strictly lowers the lexicographic order
unless the reordering is trivial. -/
lemma reorder_lt {σ : Equiv.Perm (Fin n)} {f : Fin r → Fin n} (hf : StrictMono f)
    (hg : StrictAnti (σ ∘ f)) (τ : Equiv.Perm (Fin r)) (ht : τ ≠ 1)
    (ρ : Equiv.Perm (Fin n)) (hon : ∀ i, ρ (f i) = f (τ i))
    (hoff : ∀ j, (∀ i, f i ≠ j) → ρ j = j) :
    toLex (⇑(σ * ρ)) < toLex (⇑σ) := by
  have hne : (⇑τ) ≠ id := fun h => ht (Equiv.ext (congrFun h))
  obtain ⟨i, hi, hpre⟩ := first_difference τ id hne
  have hti : i < τ i := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact False.elim (hi (τ.injective (hpre (τ i) h)))
    · exact h
  refine ⟨f i, ?_, ?_⟩
  · intro j hj
    have hρ : ρ j = j := by
      by_cases hex : ∃ a, f a = j
      · obtain ⟨a, rfl⟩ := hex
        rw [hon, hpre a (hf.lt_iff_lt.mp hj)]
        rfl
      · exact hoff j (not_exists.mp hex)
    simp [hρ]
  · change σ (ρ (f i)) < σ (f i)
    rw [hon]
    exact hg hti

section Straightening

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- A relation centred at every decreasing subsequence allows straightening
over an arbitrary field. In particular division by a factorial is unnecessary. -/
lemma straighten (v : Equiv.Perm (Fin n) → M)
    (h : ∀ (σ : Equiv.Perm (Fin n)) (f : Fin r → Fin n), StrictMono f →
      ∃ (ρ : Equiv.Perm (Fin r) → Equiv.Perm (Fin n)) (a : Equiv.Perm (Fin r) → k),
        ρ 1 = 1 ∧ (∀ τ i, ρ τ (f i) = f (τ i)) ∧
        (∀ τ j, (∀ i, f i ≠ j) → ρ τ j = j) ∧ a 1 ≠ 0 ∧
        ∑ τ, a τ • v (σ * ρ τ) = 0)
    (σ : Equiv.Perm (Fin n)) :
    v σ ∈ Submodule.span k (Set.range (fun τ : {τ // ¬ Descent r τ} => v τ.val)) := by
  classical
  let U := Submodule.span k (Set.range (fun τ : {τ // ¬ Descent r τ} => v τ.val))
  induction σ using (InvImage.wf (fun x : Equiv.Perm (Fin n) => toLex (⇑x))
      wellFounded_lt).induction with
  | h σ ih =>
    by_cases hd : Descent r σ
    · obtain ⟨f, hf, hg⟩ := hd
      obtain ⟨ρ, a, hid, hon, hoff, ha, he⟩ := h σ f hf
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), hid, mul_one] at he
      apply (U.smul_mem_iff ha).mp
      rw [eq_neg_of_add_eq_zero_left he]
      apply U.neg_mem
      refine U.sum_mem fun τ hτ => U.smul_mem _ (ih (σ * ρ τ) ?_)
      exact reorder_lt hf hg τ (Finset.mem_erase.mp hτ).1 _ (hon τ) (hoff τ)
    · exact Submodule.subset_span ⟨⟨σ,hd⟩, rfl⟩

/-- A spanning family bounds the size of any independent family in its span. -/
lemma card_le_of_span {ι κ : Type*} [Fintype ι] [Fintype κ] {v : ι → M} (w : κ → M)
    (hi : LinearIndependent k v) (hs : ∀ i, v i ∈ Submodule.span k (Set.range w)) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  let U := Submodule.span k (Set.range w)
  let t : ι → U := fun i => ⟨v i, hs i⟩
  have ht : LinearIndependent k t := LinearIndependent.of_comp U.subtype hi
  have : Module.Finite k U := Module.Finite.span_of_finite k (Set.finite_range w)
  refine ht.fintype_card_le_finrank.trans ((finrank_span_le_card _).trans ?_)
  rw [Set.toFinset_card]
  exact Fintype.card_range_le w

end Straightening

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### Normal forms for words in the symmetry -/

section Symmetry
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

lemma lastSwap_sq (A X : C) : lastSwap A X ≫ lastSwap A X = 𝟙 _ := by
  simp only [lastSwap, Category.assoc, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id]

set_option maxHeartbeats 800000 in
private lemma last_braid (A X : C) :
    (lastSwap A X ▷ X) ≫ lastSwap (A ⊗ X) X ≫ (lastSwap A X ▷ X) =
    lastSwap (A ⊗ X) X ≫ (lastSwap A X ▷ X) ≫ lastSwap (A ⊗ X) X := by
  let e := (α_ (A ⊗ X) X X) ≪≫ (α_ A X (X ⊗ X))
  let f := (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom
  let g := X ◁ (β_ X X).hom
  have h₁ : (lastSwap A X ▷ X) ≫ e.hom = e.hom ≫ (A ◁ f) := by
    dsimp only [lastSwap, e, f, Iso.trans_hom]
    monoidal
  have h₂ : lastSwap (A ⊗ X) X ≫ e.hom = e.hom ≫ (A ◁ g) := by
    dsimp only [lastSwap, e, g, Iso.trans_hom]
    monoidal
  have hy : f ≫ g ≫ f = g ≫ f ≫ g := by
    simpa only [f, g, Category.assoc] using BraidedCategory.yang_baxter X X X
  apply (cancel_mono e.hom).mp
  simp only [Category.assoc]
  rw [h₁, ← Category.assoc _ e.hom, h₂, Category.assoc e.hom,
    ← Category.assoc _ e.hom, h₁, Category.assoc e.hom,
    ← Category.assoc _ e.hom, h₁, Category.assoc e.hom,
    ← Category.assoc _ e.hom, h₂, Category.assoc e.hom]
  simp only [← whiskerLeft_comp, hy]

lemma adjacent_succ (X : C) (n j : ℕ) :
    adjacent X (n+1) (j+1) = adjacent X n j ▷ X := by
  cases n with
  | zero => exact (id_whiskerRight _ _).symm
  | succ n => rfl

lemma adjacent_invalid (X : C) (n j : ℕ) (hj : n ≤ j+1) :
    adjacent X n j = 𝟙 _ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => have : n = 0 := by omega
              subst n
              rfl
    | succ j => rw [adjacent_succ, ih j (by omega), id_whiskerRight]; rfl

lemma adjacent_sq (X : C) (n j : ℕ) :
    adjacent X n j ≫ adjacent X n j = 𝟙 _ := by
  induction n generalizing j with
  | zero => exact Category.id_comp _
  | succ n ih =>
    cases j with
    | zero =>
      cases n with
      | zero => exact Category.id_comp _
      | succ n => exact lastSwap_sq (tensorPower X n) X
    | succ j => erw [adjacent_succ, ← comp_whiskerRight, ih, id_whiskerRight]; rfl

lemma adjacent_braid (X : C) (n j : ℕ) (hj : j+3 ≤ n) :
    adjacent X n (j+1) ≫ adjacent X n j ≫ adjacent X n (j+1) =
    adjacent X n j ≫ adjacent X n (j+1) ≫ adjacent X n j := by
  induction j generalizing n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact last_braid (tensorPower X n) X
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      erw [adjacent_succ X n (j+1), adjacent_succ X n j, ← comp_whiskerRight,
        ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ih n (by omega)]

lemma adjacent_far (X : C) (n i j : ℕ) (h : i+2 ≤ j) :
    adjacent X n j ≫ adjacent X n i = adjacent X n i ≫ adjacent X n j := by
  induction i generalizing n j with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    rcases n with _|_|n
    · rfl
    · rfl
    erw [adjacent_succ, adjacent_succ, ← tensorHom_id, ← tensorHom_id]
    exact lastSwap_natural (adjacent X n j) (𝟙 X)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases n with
      | zero => rfl
      | succ n =>
        erw [adjacent_succ X n i, adjacent_succ X n j, ← comp_whiskerRight,
          ← comp_whiskerRight, ih n j (by omega)]

/-- Move the rightmost position across `i` positions. -/
def route : ℕ → List ℕ
  | 0 => []
  | i+1 => i :: route i

private lemma route_far (X : C) (n i j : ℕ) (h : i < j) :
    adjacent X n j ≫ wordMap X n (route i) =
      wordMap X n (route i) ≫ adjacent X n j := by
  induction i with
  | zero => simp [route, wordMap]
  | succ i ih =>
    rw [route, wordMap, ← Category.assoc, adjacent_far X n i j (by omega),
      Category.assoc, ih (by omega), Category.assoc]

private lemma route_near (X : C) (n i j : ℕ) (hi : i < n) (h : j + 2 ≤ i) :
    adjacent X n j ≫ wordMap X n (route i) =
      wordMap X n (route i) ≫ adjacent X n (j+1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases eq_or_lt_of_le h with e | e
    · have : i = j+1 := by omega
      subst i
      rw [route, route, wordMap, wordMap, ← Category.assoc _ (adjacent X n j),
        ← Category.assoc, ← adjacent_braid X n j (by omega)]
      simp only [Category.assoc]
      rw [route_far X n j (j+1) (by omega)]
    · rw [route, wordMap, ← Category.assoc, ← adjacent_far X n j i (by omega),
        Category.assoc, ih (by omega) (by omega), Category.assoc]

/-- A word on `n+1` factors is a single route followed by a word on `n` factors.
The two words agree simultaneously at every object. -/
lemma split_word (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    (n : ℕ) (s : List ℕ) :
    ∃ (i : Fin (n+1)) (t : List ℕ), ∀ X : C,
      wordMap X (n+1) s = wordMap X (n+1) (route i) ≫ wordMap X (n+1) (t.map Nat.succ) := by
  induction s with
  | nil =>
    refine ⟨0, [], fun X => ?_⟩
    simp [route, wordMap]
  | cons j s ih =>
    obtain ⟨⟨i, hi⟩, t, ht⟩ := ih
    by_cases hj : n ≤ j
    · refine ⟨⟨i, hi⟩, t, fun X => ?_⟩
      rw [wordMap, adjacent_invalid X _ j (by omega), Category.id_comp, ht]
    rcases lt_trichotomy i j with h | rfl | h
    · cases j with
      | zero => omega
      | succ j =>
        refine ⟨⟨i,hi⟩, j::t, fun X => ?_⟩
        rw [wordMap, ht, ← Category.assoc, route_far X (n+1) i (j+1) h,
          Category.assoc, List.map_cons, wordMap]
    · refine ⟨⟨i+1,by omega⟩, t, fun X => ?_⟩
      simp only [wordMap, ht, route, Category.assoc]
    · by_cases he : i = j+1
      · subst i
        refine ⟨⟨j,by omega⟩, t, fun X => ?_⟩
        simp only [wordMap, ht, route, Category.assoc]
        rw [← Category.assoc, adjacent_sq, Category.id_comp]
      · refine ⟨⟨i,hi⟩, j::t, fun X => ?_⟩
        rw [wordMap, ht, ← Category.assoc, route_near X (n+1) i j hi (by omega),
          Category.assoc, List.map_cons, wordMap]

end Symmetry

/-- There are at most `n!` word operations, with the same list of representatives
at every object of the category. -/
lemma enumerate (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    (n : ℕ) :
    ∃ w : Fin n.factorial → List ℕ, ∀ s : List ℕ, ∃ a, ∀ X : C,
      wordMap X n s = wordMap X n (w a) := by
  induction n with
  | zero =>
    refine ⟨fun _ => [], fun s => ⟨⟨0, by decide⟩, fun X => ?_⟩⟩
    induction s with
    | nil => rfl
    | cons j s ih => exact (Category.id_comp _).trans ih
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    let e : Fin (n+1) × Fin n.factorial ≃ Fin ((n+1).factorial) :=
      finProdFinEquiv.trans (finCongr (Nat.factorial_succ n).symm)
    refine ⟨fun a => route (e.symm a).1 ++ (w (e.symm a).2).map Nat.succ, ?_⟩
    intro s
    obtain ⟨i,t,ht⟩ := split_word C n s
    obtain ⟨a,ha⟩ := hw t
    refine ⟨e (i,a), fun X => ?_⟩
    dsimp only
    rw [e.symm_apply_apply, word_append, ht, word_shift, word_shift, ha]

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### The action and the permutation determined by a word -/

variable {k : Type u} [Field k] (C : PretannakianCat k) {n : ℕ}

def Implements (σ : Equiv.Perm (Fin n)) (w : List ℕ) : Prop :=
  ∀ (A X : C.carrier) (v : Fin n → (A ⟶ X)),
    pack v ≫ wordMap X n w = wordMap A n w ≫ pack (v ∘ σ)

noncomputable def moves (σ : Equiv.Perm (Fin n)) : List ℕ :=
  (realizes_all C.carrier σ).choose

lemma moves_spec (σ : Equiv.Perm (Fin n)) : Implements C σ (moves C σ) :=
  (realizes_all C.carrier σ).choose_spec

/-- Test on the inclusions into the direct sum of `n` copies of the tensor unit. -/
lemma separate {σ τ : Equiv.Perm (Fin n)} {s t : List ℕ}
    (hs : Implements C σ s) (ht : Implements C τ t)
    (he : ∀ X : C.carrier, wordMap X n s = wordMap X n t) : σ = τ := by
  have : HasFiniteBiproducts C.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  let A := 𝟙_ C.carrier
  let S : Fin n → C.carrier := fun _ => A
  let v : Fin n → (A ⟶ ⨁ S) := biproduct.ι S
  let q : Fin n → ((⨁ S) ⟶ A) := biproduct.π S
  apply Equiv.ext
  intro i
  by_contra hi
  have diag (j : Fin n) : v j ≫ q j ≠ 0 := by
    rw [show v j ≫ q j = 𝟙 A from biproduct.ι_π_self S j]
    exact (IsZero.iff_id_eq_zero _).not.mp (nonzero_unit C)
  have ho : v (τ i) ≫ q (σ i) = 0 := by
    dsimp only [v,q]
    rw [biproduct.ι_π, dif_neg (Ne.symm hi)]
  have hz : pack v ≫ wordMap (⨁ S) n s ≫ pack (q ∘ σ) = 0 := by
    rw [he, ← Category.assoc, ht, Category.assoc, pack_comp, pack_zero _ i ho, comp_zero]
  rw [← Category.assoc, hs, Category.assoc, pack_comp] at hz
  have := iso_word A n s
  apply pack_nonzero C (fun j => v (σ j) ≫ q (σ j)) (fun j => diag _)
  apply (cancel_epi (wordMap A n s)).mp
  rw [comp_zero]
  exact hz

/-- Composition is in the order in which factors pass through the diagram. -/
noncomputable def action (X : C.carrier) (σ : Equiv.Perm (Fin n)) :
    tensorPower X n ⟶ tensorPower X n := wordMap X n (moves C σ)

lemma word_as_action (n : ℕ) (s : List ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ X : C.carrier, wordMap X n s = action C X σ := by
  obtain ⟨w, hw⟩ := enumerate C.carrier n
  choose a ha using fun σ : Equiv.Perm (Fin n) => hw (moves C σ)
  have hinj : Function.Injective a := by
    intro σ τ h
    refine separate C (moves_spec C σ) (moves_spec C τ) (fun X => ?_)
    rw [ha σ, ha τ, h]
  have hb := (Fintype.bijective_iff_injective_and_card a).mpr
    ⟨hinj, by rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]⟩
  obtain ⟨i,hi⟩ := hw s
  obtain ⟨σ, rfl⟩ := hb.surjective i
  exact ⟨σ, fun X => (hi X).trans (ha σ X).symm⟩

lemma action_of_implements {σ : Equiv.Perm (Fin n)} {s : List ℕ}
    (hs : Implements C σ s) (X : C.carrier) :
    action C X σ = wordMap X n s := by
  obtain ⟨τ,hτ⟩ := word_as_action C n s
  rw [separate C hs (moves_spec C τ) hτ, hτ]

lemma action_one (X : C.carrier) (n : ℕ) : action C X (1 : Equiv.Perm (Fin n)) = 𝟙 _ := by
  apply action_of_implements C (s := []) _ X
  intro A Y v
  rw [wordMap, wordMap, Category.id_comp, Category.comp_id]
  rfl

lemma action_mul (X : C.carrier) (σ τ : Equiv.Perm (Fin n)) :
    action C X (σ * τ) = action C X σ ≫ action C X τ := by
  have hs : Implements C (σ * τ) (moves C σ ++ moves C τ) := by
    intro A Y v
    rw [word_append, word_append, ← Category.assoc, moves_spec, Category.assoc,
      moves_spec, Category.assoc]
    rfl
  rw [action_of_implements C hs, word_append]
  rfl

def shift (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  σ.extendDomain (finSuccAboveEquiv 0)

@[simp] lemma shift_one : shift (1 : Equiv.Perm (Fin n)) = 1 :=
  Equiv.Perm.extendDomain_one _

@[simp] lemma shift_zero (σ : Equiv.Perm (Fin n)) : shift σ 0 = 0 :=
  Equiv.Perm.extendDomain_apply_not_subtype σ _ (not_not.mpr rfl)

@[simp] lemma shift_succ (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    shift σ i.succ = (σ i).succ := by
  exact Equiv.Perm.extendDomain_apply_image σ (finSuccAboveEquiv 0) i

lemma action_shift (X : C.carrier) (σ : Equiv.Perm (Fin n)) :
    action C X (shift σ) = action C X σ ▷ X := by
  have h : Implements C (shift σ) ((moves C σ).map Nat.succ) := by
    intro A Y v
    have he : (fun j : Fin n => (v ∘ shift σ) j.succ) =
        (fun i : Fin n => v i.succ) ∘ σ := by
      funext j
      simp
    have hz : (v ∘ shift σ) 0 = v 0 := by simp
    rw [word_shift, word_shift]
    change (pack (fun i : Fin n => v i.succ) ⊗ₘ v 0) ≫ (wordMap Y n (moves C σ) ▷ Y) =
      (wordMap A n (moves C σ) ▷ A) ≫
        (pack (fun j : Fin n => (v ∘ shift σ) j.succ) ⊗ₘ (v ∘ shift σ) 0)
    rw [he, hz, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, moves_spec]
  rw [action_of_implements C h, word_shift]
  rfl

section Relations

variable (X : C.carrier)

lemma centre_relation (h : ¬ LinearIndependent k (action C X (n := n))) :
    ∃ a : Equiv.Perm (Fin n) → k, a 1 ≠ 0 ∧ ∑ τ, a τ • action C X τ = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,hc,π,hπ⟩ := h
  refine ⟨fun τ => c (π * τ), by simpa using hπ, ?_⟩
  have hh := (Equiv.sum_comp (Equiv.mulLeft π) (fun τ => c τ • action C X τ)).trans hc
  have := iso_word X n (moves C π)
  apply (cancel_epi (wordMap X n (moves C π))).mp
  change action C X π ≫ _ = action C X π ≫ 0
  simp only [Preadditive.comp_sum, Linear.comp_smul, ← action_mul, comp_zero]
  exact hh

variable {r : ℕ}

/-- Place a linear relation on a block of factors of any larger power. -/
lemma enlarge (a : Equiv.Perm (Fin r) → k) (ha : ∑ τ, a τ • action C X τ = 0)
    (h : r ≤ n) :
    ∃ (g : Fin r → Fin n) (ρ : Equiv.Perm (Fin r) → Equiv.Perm (Fin n)),
      Function.Injective g ∧ ρ 1 = 1 ∧ (∀ τ i, ρ τ (g i) = g (τ i)) ∧
      (∀ τ j, (∀ i, g i ≠ j) → ρ τ j = j) ∧ ∑ τ, a τ • action C X (ρ τ) = 0 := by
  induction n, h using Nat.le_induction with
  | base =>
    exact ⟨id, id, Function.injective_id, rfl, fun _ _ => rfl,
      fun _ j h => False.elim (h j rfl), ha⟩
  | succ n h ih =>
    obtain ⟨g,ρ,hg,hid,hon,hoff,hρ⟩ := ih
    refine ⟨fun i => (g i).succ, fun τ => shift (ρ τ), (Fin.succ_injective _).comp hg,
      by simp [hid], fun τ i => by simp [hon], ?_, ?_⟩
    · intro τ j hj
      cases j using Fin.cases with
      | zero => exact shift_zero _
      | succ j =>
        have ht : ∀ i, g i ≠ j := fun i hi => hj i (congrArg Fin.succ hi)
        rw [shift_succ, hoff τ j ht]
    · have he := congrArg ((tensorRight X).mapLinearMap k) hρ
      rw [map_sum, map_zero] at he
      simp only [map_smul] at he
      simp only [action_shift]
      exact he

/-- The same coefficients work on an arbitrary ordered selection of factors,
including a common multiplication by any permutation on the left. -/
lemma place (a : Equiv.Perm (Fin r) → k) (ha : ∑ τ, a τ • action C X τ = 0)
    (σ : Equiv.Perm (Fin n)) (f : Fin r → Fin n) (hf : Function.Injective f) :
    ∃ (ρ : Equiv.Perm (Fin r) → Equiv.Perm (Fin n)),
      ρ 1 = 1 ∧ (∀ τ i, ρ τ (f i) = f (τ i)) ∧
      (∀ τ j, (∀ i, f i ≠ j) → ρ τ j = j) ∧ ∑ τ, a τ • action C X (σ * ρ τ) = 0 := by
  have h : r ≤ n := by simpa using Fintype.card_le_of_injective f hf
  obtain ⟨g,ρ,hg,hid,hon,hoff,hρ⟩ := enlarge C X a ha h
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair g f hg hf
  refine ⟨fun τ => π * ρ τ * π⁻¹, by simp [hid], ?_, ?_, ?_⟩
  · intro τ i
    rw [← hπ i, ← hπ (τ i)]
    simp [hon]
  · intro τ j hj
    have ht : ∀ i, g i ≠ π⁻¹ j := by
      intro i he
      apply hj i
      rw [← hπ, he]
      simp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hoff _ _ ht]
    simp
  · have he := congrArg (fun b => action C X σ ≫ (action C X π ≫ b) ≫ action C X π⁻¹) hρ
    simpa only [Preadditive.comp_sum, Linear.comp_smul, Preadditive.sum_comp, Linear.smul_comp,
      comp_zero, zero_comp, action_mul] using he

end Relations

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### Exponential bounds from a single linear relation -/

variable {k : Type u} [Field k] (C : PretannakianCat k) (X : C.carrier)

def HasRelation : Prop :=
  ∃ r : ℕ, ¬ LinearIndependent k (action C X (n := r+1))

/-- A single dependence in degree `r+1` gives a uniform exponential bound
with base `(r+1)^2`, for all word operators in every degree. -/
theorem word_bound {r : ℕ} (h : ¬ LinearIndependent k (action C X (n := r+1)))
    (n m : ℕ) (w : Fin m → List ℕ)
    (hi : LinearIndependent k (fun j => wordMap X n (w j))) :
    m ≤ ((r+1)^2)^n := by
  classical
  obtain ⟨a, ha, he⟩ := centre_relation C X h
  let A := {τ : Equiv.Perm (Fin n) // ¬ Descent (r+1) τ}
  let v := fun τ : A => action C X τ.val
  have hs (j : Fin m) : wordMap X n (w j) ∈ Submodule.span k (Set.range v) := by
    obtain ⟨σ, hσ⟩ := word_as_action C n (w j)
    rw [hσ]
    apply straighten (action C X) _ σ
    intro π f hf
    obtain ⟨ρ, hid, hon, hoff, he'⟩ := place C X a he π f hf.injective
    exact ⟨ρ,a,hid,hon,hoff,ha,he'⟩
  simpa only [Fintype.card_fin] using
    (card_le_of_span v hi hs).trans (card_avoid (n := n) (r := r))

lemma relation_of_growth (h : ModerateGrowth C) : HasRelation C X := by
  obtain ⟨b, hb⟩ := end_growth (unit_growth h) X
  let n := 2 * (b + 1) ^ 2
  have hn : 0 < n := by unfold n; positivity
  have hi : ¬ LinearIndependent k (action C X (n := n)) := by
    intro hli
    let e : Fin n.factorial ≃ Equiv.Perm (Fin n) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
    have hle := hb n n.factorial _ (hli.comp e e.injective)
    exact (factorial_gt_exp (b+1) (Nat.succ_pos _)).not_ge
      (hle.trans (Nat.pow_le_pow_left (Nat.le_succ b) n))
  refine ⟨n-1, ?_⟩
  rwa [Nat.sub_add_cancel hn]

/-- No relation of any degree forces superexponential growth. -/
theorem not_moderate_of_independent
    (h : ∀ n : ℕ, LinearIndependent k (action C X (n := n+1))) :
    ¬ ModerateGrowth C := by
  intro hm
  obtain ⟨r, hr⟩ := relation_of_growth C X hm
  exact hr (h r)

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### Flattening a tensor power of a tensor power

A coordinate system consists of a number of copies of `X` and a chosen
reassociation isomorphism. Carrying both data together avoids transporting
morphisms through arithmetic identities on tensor exponents.
-/

section Flatten

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {X A B D : C}

structure Mark (X A : C) where
  width : ℕ
  iso : A ≅ tensorPower X width

/-- In the chosen coordinates, the arrow is a word in adjacent exchanges. -/
inductive Routed {X : C} : {A B : C} → Mark X A → Mark X B → (A ⟶ B) → Prop
  | mk {A B : C} {n : ℕ} {a : A ≅ tensorPower X n} {b : B ≅ tensorPower X n}
      {f : A ⟶ B} (w : List ℕ) (h : f ≫ b.hom = a.hom ≫ wordMap X n w) :
      Routed ⟨n,a⟩ ⟨n,b⟩ f

namespace Mark

def pull (a : Mark X A) (i : B ≅ A) : Mark X B := ⟨a.width, i ≪≫ a.iso⟩

def step (a : Mark X A) : Mark X (A ⊗ X) :=
  ⟨a.width + 1, a.iso ⊗ᵢ Iso.refl X⟩

def block (a : Mark X A) : (n : ℕ) → Mark X (A ⊗ tensorPower X n)
  | 0 => a.pull (ρ_ A)
  | n+1 => (a.block n).step.pull (α_ A (tensorPower X n) X).symm

omit [SymmetricCategory C] in
lemma width_block (a : Mark X A) (n : ℕ) : (a.block n).width = a.width + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

def layers (X : C) (n : ℕ) : (m : ℕ) → Mark X (tensorPower (tensorPower X n) m)
  | 0 => ⟨0, Iso.refl _⟩
  | m+1 => (layers X n m).block n

omit [SymmetricCategory C] in
lemma width_layers (X : C) (n m : ℕ) : (layers X n m).width = n * m := by
  induction m with
  | zero => rw [Nat.mul_zero]; rfl
  | succ m ih =>
    change ((layers X n m).block n).width = _
    rw [width_block, ih, Nat.mul_succ]

end Mark

namespace Routed

variable {a : Mark X A} {b : Mark X B} {d : Mark X D} {f : A ⟶ B} {g : B ⟶ D}

lemma witness {t : A ⟶ A} (h : Routed a a t) :
    ∃ w, t ≫ a.iso.hom = a.iso.hom ≫ wordMap X a.width w := by
  cases h with
  | mk w hw => exact ⟨w, hw⟩

lemma identity (a : Mark X A) : Routed a a (𝟙 A) := by
  cases a
  exact .mk [] (by simp [wordMap])

lemma comp (hf : Routed a b f) (hg : Routed b d g) : Routed a d (f ≫ g) := by
  cases hf with
  | mk w hw =>
    cases hg with
    | mk v hv =>
      exact .mk (w ++ v) (by rw [word_append, Category.assoc, hv, ← Category.assoc,
        hw, Category.assoc])

lemma pull_hom (a : Mark X A) (i : B ≅ A) : Routed (a.pull i) a i.hom := by
  cases a
  exact .mk [] (by simp [wordMap])

lemma pull_inv (a : Mark X A) (i : B ≅ A) : Routed a (a.pull i) i.inv := by
  cases a
  exact .mk [] (by simp [wordMap])

lemma step (hf : Routed a b f) : Routed a.step b.step (f ▷ X) := by
  cases hf with
  | mk w hw =>
    refine .mk (w.map Nat.succ) ?_
    simp only [tensorIso_hom, Iso.refl_hom, tensorHom_id, word_shift]
    erw [← comp_whiskerRight, ← comp_whiskerRight, hw]

lemma congr {f' : A ⟶ B} (hf : Routed a b f) (he : f' = f) : Routed a b f' :=
  he.symm ▸ hf

lemma block (hf : Routed a b f) (n : ℕ) : Routed (a.block n) (b.block n) (f ▷ tensorPower X n) := by
  induction n with
  | zero =>
    have h := ((pull_hom a (ρ_ A)).comp hf).comp (pull_inv b (ρ_ B))
    refine h.congr ?_
    change f ▷ (𝟙_ C) = _
    monoidal
  | succ n ih =>
    let e := (α_ A (tensorPower X n) X).symm
    let e' := (α_ B (tensorPower X n) X).symm
    have h := ((pull_hom (a.block n).step e).comp ih.step).comp (pull_inv (b.block n).step e')
    refine h.congr ?_
    dsimp only [e, e', Iso.symm_hom, Iso.symm_inv]
    change f ▷ (tensorPower X n ⊗ X) = _
    monoidal

lemma swap (a : Mark X A) : Routed a.step.step a.step.step (lastSwap A X) := by
  obtain ⟨n,e⟩ := a
  refine .mk [0] ?_
  change lastSwap A X ≫ ((e.hom ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X) =
    ((e.hom ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X) ≫ lastSwap (tensorPower X n) X ≫ 𝟙 _
  rw [Category.comp_id, lastSwap_natural]

end Routed
end Flatten

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

section Cross

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {X A : C}

/-- Exchange adjacent blocks over a fixed prefix. -/
def cross (A B D : C) : (A ⊗ B) ⊗ D ⟶ (A ⊗ D) ⊗ B :=
  (α_ A B D).hom ≫ A ◁ (β_ B D).hom ≫ (α_ A D B).inv

namespace Routed

set_option maxHeartbeats 800000 in
lemma cross_step (a : Mark X A) (m : ℕ) :
    Routed (a.step.block m) (a.block m).step (cross A X (tensorPower X m)) := by
  induction m with
  | zero =>
    refine ((pull_hom a.step (ρ_ (A ⊗ X))).comp (pull_inv a (ρ_ A)).step).congr ?_
    change cross A X (𝟙_ C) = _
    rw [cross, braiding_tensorUnit_right]
    monoidal
  | succ m ih =>
    let B := tensorPower X m
    have h₁ := pull_hom (a.step.block m).step (α_ (A ⊗ X) B X).symm
    have h₂ := (pull_inv (a.block m).step (α_ A B X).symm).step
    refine (((h₁.comp ih.step).comp (swap (a.block m))).comp h₂).congr ?_
    change cross A X (B ⊗ X) = _
    dsimp only [Iso.symm_hom, Iso.symm_inv, cross, lastSwap, B]
    rw [BraidedCategory.braiding_tensor_right_hom]
    monoidal

set_option maxHeartbeats 1200000 in
lemma cross_block (a : Mark X A) (n m : ℕ) :
    Routed ((a.block n).block m) ((a.block m).block n)
      (cross A (tensorPower X n) (tensorPower X m)) := by
  induction n with
  | zero =>
    refine (((pull_hom a (ρ_ A)).block m).comp (pull_inv (a.block m)
      (ρ_ (A ⊗ tensorPower X m)))).congr ?_
    change cross A (𝟙_ C) (tensorPower X m) = _
    rw [cross, braiding_tensorUnit_left]
    monoidal
  | succ n ih =>
    let B := tensorPower X n
    let D := tensorPower X m
    have h₁ := (pull_hom (a.block n).step (α_ A B X).symm).block m
    have h₂ := pull_inv ((a.block m).block n).step (α_ (A ⊗ D) B X).symm
    refine (((h₁.comp (cross_step (a.block n) m)).comp ih.step).comp h₂).congr ?_
    change cross A (B ⊗ X) D = _
    dsimp only [Iso.symm_hom, Iso.symm_inv, cross, D, B]
    rw [BraidedCategory.braiding_tensor_left_hom]
    monoidal

lemma adjacent_block (X : C) (n m j : ℕ) :
    Routed (Mark.layers X n m) (Mark.layers X n m) (adjacent (tensorPower X n) m j) := by
  induction m generalizing j with
  | zero => exact identity _
  | succ m ih =>
    cases m with
    | zero => exact identity _
    | succ m =>
      cases j with
      | zero => exact cross_block (Mark.layers X n m) n n
      | succ j => exact (ih j).block n

lemma word_block (X : C) (n m : ℕ) (w : List ℕ) :
    Routed (Mark.layers X n m) (Mark.layers X n m) (wordMap (tensorPower X n) m w) := by
  induction w with
  | nil => exact identity _
  | cons j t ih => exact (adjacent_block X n m j).comp ih

end Routed

/-- Every word on the blocks of a tensor power is a word on the individual
factors, with one fixed change of coordinates independent of the word. -/
theorem flatten_words (X : C) (n m : ℕ) :
    ∃ e : tensorPower (tensorPower X n) m ≅ tensorPower X (n*m),
      ∀ w, ∃ t, e.hom ≫ wordMap X (n*m) t = wordMap (tensorPower X n) m w ≫ e.hom := by
  rw [← Mark.width_layers X n m]
  refine ⟨(Mark.layers X n m).iso, fun w => ?_⟩
  obtain ⟨t,ht⟩ := (Routed.word_block X n m w).witness
  exact ⟨t,ht.symm⟩

end Cross

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### A finite-degree test for moderate growth -/

variable {k : Type u} [Field k] (C : PretannakianCat k) (X : C.carrier)

/-- Explicit objectwise bound from a single degree of linear dependence. -/
theorem length_bound {r : ℕ} (h : ¬ LinearIndependent k (action C X (n := r+1)))
    (n : ℕ) : Order.height (⊤ : Subobject (tensorPower X n)) ≤
      (↑((2 * ((r+1)^2)^2)^n : ℕ) : ℕ∞) := by
  by_cases hz : n = 0
  · subst n
    rw [pow_zero, Nat.cast_one]
    exact (unit_length C).le
  let b := (r+1)^2
  have hw (d m : ℕ) (w : Fin m → List ℕ)
      (hi : LinearIndependent k (fun j => wordMap (tensorPower X n) d (w j))) :
      m ≤ (b^n)^d := by
    obtain ⟨e, he⟩ := flatten_words X n d
    choose t ht using fun j => he (w j)
    have ht' := independent_mono e.hom _ (fun j => wordMap X (n*d) (t j)) ht hi
    rw [← pow_mul]
    exact word_bound C X h (n*d) m t ht'
  have hb : 0 < b := pow_pos (Nat.succ_pos r) _
  refine (length_of_word_bound C _ _ (pow_pos hb n) hw).trans ?_
  apply Nat.cast_le.mpr
  change 2 * (b ^ n)^2 ≤ (2 * b^2)^n
  rw [mul_pow, ← pow_mul b n 2, ← pow_mul b 2 n, Nat.mul_comm n 2]
  exact Nat.mul_le_mul_right _ (by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n from Nat.pos_of_ne_zero hz)))

/-- Moderate growth is equivalent to a nonzero kernel for the permutation
algebra in just one positive degree per object. No bound on those degrees,
no dimension estimate and no restriction on the characteristic are assumed. -/
theorem moderate_iff_relation :
    ModerateGrowth C ↔ ∀ Y : C.carrier, HasRelation C Y := by
  refine ⟨fun h Y => relation_of_growth C Y h, ?_⟩
  intro h Y
  obtain ⟨r,hr⟩ := h Y
  exact ⟨_, length_bound C Y hr⟩

theorem fails_iff_full_actions :
    ¬ ModerateGrowth C ↔ ∃ Y : C.carrier,
      ∀ r : ℕ, LinearIndependent k (action C Y (n := r+1)) := by
  rw [moderate_iff_relation]
  simp only [HasRelation, not_forall, not_exists, not_not]

/-- In the shared-universe split the growth clauses on *both* sides can be
replaced by single-degree tests on individual objects. -/
theorem shared_iff :
    SharedLevel.H3.{u} ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K],
      (∀ D : PretannakianCat K, Incompressible D → ∀ Y : D.carrier, HasRelation D Y) ∧
      ∃ E : PretannakianCat K,
        (∀ B : PretannakianCat K, (∀ Y : B.carrier, HasRelation B Y) →
          Nonempty (TensorFunctor B E)) ∧
        ∀ (A : PretannakianCat K) (F G : TensorFunctor A E) (M : A.carrier),
          ∃ e, FiberTests.AtObject F G M e := by
  simp only [SharedLevel.H3, moderate_iff_relation]

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### Simultaneous permutation of two tensor powers -/

section Pair

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

open BraidedCategory

set_option maxHeartbeats 1200000 in
lemma exchange_pairs (A B D E : C) :
    tensorμ A B D E ≫ ((β_ A D).hom ⊗ₘ (β_ B E).hom) =
      (β_ (A ⊗ B) (D ⊗ E)).hom ≫ tensorμ D E A B := by
  have h : (β_ (A ⊗ B) (D ⊗ E)).hom =
      tensorμ A B D E ≫ ((β_ A D).hom ⊗ₘ (β_ B E).hom) ≫ tensorδ D E A B := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom,
      tensorμ, tensorδ, ← SymmetricCategory.braiding_swap_eq_inv_braiding,
      MonoidalCategory.tensorHom_def']
    monoidal
  rw [h, Category.assoc, Category.assoc, tensorδ_tensorμ, Category.comp_id]

local instance braidedPairs : BraidedCategory (C × C) where
  braiding X Y :=
    { hom := ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom)
      inv := ((β_ X.1 Y.1).inv, (β_ X.2 Y.2).inv)
      hom_inv_id := Prod.ext (Iso.hom_inv_id _) (Iso.hom_inv_id _)
      inv_hom_id := Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _) }
  braiding_naturality_right X _ _ f :=
    Prod.ext (braiding_naturality_right X.1 f.1) (braiding_naturality_right X.2 f.2)
  braiding_naturality_left f X :=
    Prod.ext (braiding_naturality_left f.1 X.1) (braiding_naturality_left f.2 X.2)
  hexagon_forward X Y Z :=
    Prod.ext (hexagon_forward X.1 Y.1 Z.1) (hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z :=
    Prod.ext (hexagon_reverse X.1 Y.1 Z.1) (hexagon_reverse X.2 Y.2 Z.2)

local instance tensorBraided : (tensor C).Braided where
  braided X Y := exchange_pairs X.1 X.2 Y.1 Y.2

local instance fstBraided : (CategoryTheory.Prod.fst C C).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by intros; simp
      μIso_hom_natural_right := by intros; simp
      associativity := by intros; simp
      left_unitality := by intros; simp
      right_unitality := by intros; simp }
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.1 Y.1).hom = (β_ X.1 Y.1).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

local instance sndBraided : (CategoryTheory.Prod.snd C C).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by intros; simp
      μIso_hom_natural_right := by intros; simp
      associativity := by intros; simp
      left_unitality := by intros; simp
      right_unitality := by intros; simp }
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.2 Y.2).hom = (β_ X.2 Y.2).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

private lemma compare_inv {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (F : D ⥤ C) [F.Braided] (A : D) (n : ℕ) (w : List ℕ) :
    F.map (wordMap A n w) ≫ (powerComparison F A n).inv =
      (powerComparison F A n).inv ≫ wordMap (F.obj A) n w := by
  apply (cancel_epi (powerComparison F A n).hom).mp
  rw [← Category.assoc, compare_word, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

/-- Tensoring pairs preserves the symmetry. Thus a single word on a tensor
product acts by that same word on each of the two factors, simultaneously. -/
lemma diagonal (X Y : C) (n : ℕ) :
    ∃ e : tensorPower (X ⊗ Y) n ≅ tensorPower X n ⊗ tensorPower Y n,
      ∀ w, e.hom ≫ (wordMap X n w ⊗ₘ wordMap Y n w) =
        wordMap (X ⊗ Y) n w ≫ e.hom := by
  let P := CategoryTheory.Prod.fst C C
  let Q := CategoryTheory.Prod.snd C C
  let a := powerComparison P (X,Y) n
  let b := powerComparison Q (X,Y) n
  let c := powerComparison (tensor C) (X,Y) n
  refine ⟨c ≪≫ (a.symm ⊗ᵢ b.symm), fun w => ?_⟩
  have hp : P.map (wordMap (X,Y) n w) ≫ a.inv = a.inv ≫ wordMap X n w :=
    compare_inv P (X,Y) n w
  have hq : Q.map (wordMap (X,Y) n w) ≫ b.inv = b.inv ≫ wordMap Y n w :=
    compare_inv Q (X,Y) n w
  have ht : c.hom ≫ (P.map (wordMap (X,Y) n w) ⊗ₘ Q.map (wordMap (X,Y) n w)) =
      wordMap (X ⊗ Y) n w ≫ c.hom := compare_word (tensor C) (X,Y) n w
  change (c.hom ≫ (a.inv ⊗ₘ b.inv)) ≫ _ = _ ≫ c.hom ≫ (a.inv ⊗ₘ b.inv)
  erw [Category.assoc, tensorHom_comp_tensorHom, ← hp, ← hq, ← tensorHom_comp_tensorHom,
    ← Category.assoc, ht, Category.assoc]

end Pair

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### Tensor products and subquotients -/

section Bilinear

variable {k M N P : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] [AddCommGroup P] [Module k P] {ι κ : Type*}

lemma in_span (F : M →ₗ[k] P) (a : ι → M) (U : Submodule k P)
    (h : ∀ i, F (a i) ∈ U) {x : M} (hx : x ∈ Submodule.span k (Set.range a)) :
    F x ∈ U := by
  have hle : Submodule.span k (Set.range a) ≤ U.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact hle hx

lemma in_span₂ (F : M →ₗ[k] N →ₗ[k] P) (a : ι → M) (b : κ → N) {x : M} {y : N}
    (hx : x ∈ Submodule.span k (Set.range a)) (hy : y ∈ Submodule.span k (Set.range b)) :
    F x y ∈ Submodule.span k (Set.range (fun t : ι × κ => F (a t.1) (b t.2))) := by
  refine in_span (F.flip y) a _ (fun i => in_span (F (a i)) b _ (fun j => ?_) hy) hx
  exact Submodule.subset_span ⟨(i,j), rfl⟩

end Bilinear

variable {k : Type u} [Field k] (C : PretannakianCat k) {X Y Z : C.carrier}

/-- The number of spanning words can be bounded independently in each degree. -/
def Spanned (X : C.carrier) (b : ℕ) : Prop :=
  ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (a : ι → (tensorPower X n ⟶ tensorPower X n)),
    Fintype.card ι ≤ b^n ∧ ∀ w, wordMap X n w ∈ Submodule.span k (Set.range a)

lemma spanned (h : HasRelation C X) : ∃ b, Spanned C X b := by
  classical
  obtain ⟨r, hr⟩ := h
  obtain ⟨a, ha, he⟩ := centre_relation C X hr
  refine ⟨(r+1)^2, fun n => ?_⟩
  let A := {τ : Equiv.Perm (Fin n) // ¬ Descent (r+1) τ}
  refine ⟨A, inferInstance, (fun τ => action C X τ.val), card_avoid, fun w => ?_⟩
  obtain ⟨σ, hσ⟩ := word_as_action C n w
  rw [hσ]
  apply straighten (action C X) _ σ
  intro π f hf
  obtain ⟨ρ, hid, hon, hoff, he'⟩ := place C X a he π f hf.injective
  exact ⟨ρ,a,hid,hon,hoff,ha,he'⟩

lemma relation_of_word_bound (b : ℕ)
    (h : ∀ (n m : ℕ) (w : Fin m → List ℕ),
      LinearIndependent k (fun j => wordMap X n (w j)) → m ≤ b ^ n) :
    HasRelation C X := by
  let n := 2 * (b+1)^2
  have hn : 0 < n := by unfold n; positivity
  refine ⟨n-1, ?_⟩
  rw [Nat.sub_add_cancel hn]
  intro hi
  let e : Fin n.factorial ≃ Equiv.Perm (Fin n) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
  have hle := h n n.factorial (fun i => moves C (e i)) (hi.comp e e.injective)
  exact (factorial_gt_exp (b+1) (Nat.succ_pos _)).not_ge
    (hle.trans (Nat.pow_le_pow_left (Nat.le_succ b) n))

lemma spanned_bound {b : ℕ} (h : Spanned C X b) (n m : ℕ) (w : Fin m → List ℕ)
    (hi : LinearIndependent k (fun j => wordMap X n (w j))) : m ≤ b ^ n := by
  obtain ⟨ι, fi, a, ha, ht⟩ := h n
  simpa only [Fintype.card_fin] using (card_le_of_span a hi (fun j => ht (w j))).trans ha

theorem relation_iff_spanned : HasRelation C X ↔ ∃ b, Spanned C X b := by
  refine ⟨spanned C, ?_⟩
  rintro ⟨b,hb⟩
  exact relation_of_word_bound C b (spanned_bound C hb)

/-- Tensor closure follows from a product bound on the two spaces of words.
It is enough to span the images of the permutation algebras. -/
theorem relation_tensor (hx : HasRelation C X) (hy : HasRelation C Y) :
    HasRelation C (X ⊗ Y) := by
  obtain ⟨b, hb⟩ := spanned C hx
  obtain ⟨d, hd⟩ := spanned C hy
  apply relation_of_word_bound C (b*d)
  intro n m w hi
  obtain ⟨ι, fi, a, ha, ht⟩ := hb n
  obtain ⟨κ, fk, c, hc, hu⟩ := hd n
  obtain ⟨e, he⟩ := diagonal X Y n
  have hind := independent_mono e.hom _ (fun j => wordMap X n (w j) ⊗ₘ wordMap Y n (w j))
    (fun j => he (w j)) hi
  let F := FiberTests.tensorBilin k (tensorPower X n) (tensorPower X n)
    (tensorPower Y n) (tensorPower Y n)
  have hle := card_le_of_span (fun t : ι × κ => F (a t.1) (c t.2)) hind
    (fun j => in_span₂ F a c (ht (w j)) (hu (w j)))
  rw [Fintype.card_fin, Fintype.card_prod] at hle
  rw [mul_pow]
  exact hle.trans (Nat.mul_le_mul ha hc)

/-- The property passes to any subquotient of the image under a tensor functor. -/
theorem relation_subquotient {D : PretannakianCat k} (F : TensorFunctor C D)
    {T V : D.carrier} (i : T ⟶ F.functor.obj X) (p : T ⟶ V) [Mono i] [Epi p]
    (hx : HasRelation C X) : HasRelation D V := by
  obtain ⟨b, hb⟩ := spanned C hx
  apply relation_of_word_bound D b
  intro n m w hi
  exact spanned_bound C hb n m w (word_independent_source F i p n m w hi)

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### Simple quotients and estimates for morphisms into the tensor unit -/

lemma simple_quotient {D : Type*} [Category* D] [Abelian D] (X : D)
    [IsNoetherianObject X] (hx : ¬ IsZero X) :
    ∃ (Y : D) (p : X ⟶ Y), Epi p ∧ Simple Y := by
  suffices aux : ∀ P : Subobject X, ∀ (Z : D) (p : X ⟶ Z) [Epi p], p ≠ 0 →
      Subobject.mk (kernel.ι p) = P → ∃ (Y : D) (q : X ⟶ Y), Epi q ∧ Simple Y by
    exact aux _ X (𝟙 X) ((IsZero.iff_id_eq_zero X).not.mp hx) rfl
  intro P
  induction P using (wellFounded_gt (α := Subobject X)).induction with
  | h P ih =>
    intro Z p ep hp hP
    by_cases hs : Simple Z
    · exact ⟨Z,p,ep,hs⟩
    have hm : ∃ (T : D) (i : T ⟶ Z), Mono i ∧ i ≠ 0 ∧ ¬ IsIso i := by
      by_contra! h
      apply hs
      constructor
      intro T i hi
      refine ⟨fun e he => hp ?_, h T i hi⟩
      have hid : 𝟙 Z = 0 := by
        apply (cancel_epi i).mp
        rw [he, zero_comp, zero_comp]
      rw [← Category.comp_id p, hid, comp_zero]
    obtain ⟨T,i,mi,hi,ni⟩ := hm
    let q := p ≫ cokernel.π i
    have hq : q ≠ 0 := by
      intro hz
      have he : cokernel.π i = 0 := by
        apply (cancel_epi p).mp
        rw [comp_zero]
        exact hz
      have := Abelian.epi_of_cokernel_π_eq_zero i he
      exact ni (isIso_of_mono_of_epi i)
    refine ih (Subobject.mk (kernel.ι q)) ?_ _ q hq rfl
    rw [← hP]
    have hz : kernel.ι p ≫ q = 0 := by simp [q]
    refine lt_of_le_not_ge (Subobject.mk_le_mk_of_comm (kernel.lift q (kernel.ι p) hz)
      (kernel.lift_ι _ _ _)) ?_
    intro hle
    have hker : kernel.ι q ≫ p = 0 := by
      rw [← Subobject.ofMkLEMk_comp hle, Category.assoc, kernel.condition, comp_zero]
    let d := Abelian.epiDesc q p hker
    have hd : cokernel.π i ≫ d = 𝟙 Z := by
      apply (cancel_epi p).mp
      rw [← Category.assoc, Category.comp_id]
      exact Abelian.comp_epiDesc _ _ _
    apply hi
    rw [← Category.comp_id i, ← hd, ← Category.assoc, cokernel.condition, zero_comp]

variable {k : Type u} [Field k] (C : PretannakianCat k) {X Y : C.carrier}

/-- Multiplicity of the unit in the head. -/
noncomputable def headSize (X : C.carrier) : ℕ :=
  Module.finrank k (X ⟶ 𝟙_ C.carrier)

lemma head_le_height (X : C.carrier) :
    (headSize C X : ℕ∞) ≤ Order.height (⊤ : Subobject X) := by
  have := FiberTests.finite_to_unit C X
  exact maps_to_unit_le_length C _ (Module.finBasis k (X ⟶ 𝟙_ C.carrier)).linearIndependent

lemma head_le_iso (e : X ≅ Y) : headSize C X ≤ headSize C Y := by
  have := FiberTests.finite_to_unit C Y
  have hinj : Function.Injective (Linear.leftComp k (𝟙_ C.carrier) e.inv) :=
    fun _ _ h => (cancel_epi e.inv).mp h
  exact LinearMap.finrank_le_finrank_of_injective hinj

lemma head_iso (e : X ≅ Y) : headSize C X = headSize C Y :=
  le_antisymm (head_le_iso C e) (head_le_iso C e.symm)

lemma head_extension (A : C.carrier) (p : X ⟶ Y) [Epi p] :
    headSize C (A ⊗ X) ≤ headSize C (A ⊗ kernel p) + headSize C (A ⊗ Y) := by
  have := FiberTests.finite_to_unit C (A ⊗ X)
  have := FiberTests.finite_to_unit C (A ⊗ Y)
  have := FiberTests.finite_to_unit C (A ⊗ kernel p)
  let I := 𝟙_ C.carrier
  let r := Linear.leftComp k I (A ◁ kernel.ι p)
  let s := Linear.leftComp k I (A ◁ p)
  have hle : LinearMap.ker r ≤ LinearMap.range s := by
    intro f hf
    have hz : (A ◁ kernel.ι p) ≫ f = 0 := LinearMap.mem_ker.mp hf
    let _ : HasLeftDual A := BraidedCategory.hasLeftDualOfHasRightDual
    have := (tensorLeftAdjunction (ᘁA) A).isLeftAdjoint
    have hc := Abelian.epiIsCokernelOfKernel (f := p) _ (kernelIsKernel p)
    have hm := CokernelCofork.mapIsColimit _ hc (tensorLeft A)
    let g := hm.desc (CokernelCofork.ofπ f hz)
    refine ⟨g, ?_⟩
    exact hm.fac (CokernelCofork.ofπ f hz) WalkingParallelPair.one
  unfold headSize
  rw [← r.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_le _) ((Submodule.finrank_mono hle).trans
    (LinearMap.finrank_range_le s))

end OMA.S_arxiv_2306_09745.Schur

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_arxiv_2306_09745.Schur
universe u

/-! ### Reducing the growth test to simple objects -/

variable {k : Type u} [Field k] (C : PretannakianCat k) {X Y S T : C.carrier}

lemma nonzero_tensor (hx : ¬ IsZero X) (hy : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) := by
  apply (IsZero.iff_id_eq_zero _).not.mpr
  simpa only [id_tensorHom, whiskerLeft_id] using tensor_ne_zero C
    ((IsZero.iff_id_eq_zero _).not.mp hx) ((IsZero.iff_id_eq_zero _).not.mp hy)

/-- Control the number of maps into the unit after tensoring with any prefix.
The chosen test factor may depend on the prefix. Multiplying it by a nonzero
complement always gives the same object `S`. -/
def HeadBound (X S : C.carrier) (b : ℕ) : Prop :=
  ∀ A : C.carrier, ∃ Y R : C.carrier, ¬ IsZero R ∧ Nonempty (Y ⊗ R ≅ S) ∧
    headSize C (A ⊗ X) ≤ b * headSize C (A ⊗ Y)

lemma head_self (X : C.carrier) : HeadBound C X X 1 := by
  intro A
  exact ⟨X, 𝟙_ C.carrier, nonzero_unit C, ⟨ρ_ X⟩, by simp⟩

lemma head_zero (hx : IsZero X) : HeadBound C X (𝟙_ C.carrier) 0 := by
  intro A
  refine ⟨𝟙_ C.carrier, 𝟙_ C.carrier, nonzero_unit C, ⟨ρ_ _⟩, ?_⟩
  have ha : IsZero (A ⊗ X) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← whiskerLeft_id, (IsZero.iff_id_eq_zero _).mp hx, MonoidalPreadditive.whiskerLeft_zero]
  have : Subsingleton (A ⊗ X ⟶ 𝟙_ C.carrier) := ⟨ha.eq_of_src⟩
  simp [headSize, Module.finrank_zero_of_subsingleton]

lemma head_combine {b d : ℕ} (p : X ⟶ Y) [Epi p]
    (hs : ¬ IsZero S) (ht : ¬ IsZero T)
    (hk : HeadBound C (kernel p) S b) (hy : HeadBound C Y T d) :
    HeadBound C X (S ⊗ T) (b+d) := by
  intro A
  obtain ⟨U,R,hR,⟨e⟩,hu⟩ := hk A
  obtain ⟨V,Q,hQ,⟨f⟩,hv⟩ := hy A
  have hl := (head_extension C A p).trans (Nat.add_le_add hu hv)
  rcases le_total (headSize C (A ⊗ U)) (headSize C (A ⊗ V)) with h | h
  · refine ⟨V,Q ⊗ S,nonzero_tensor C hQ hs,
      ⟨(α_ V Q S).symm ≪≫ (f ⊗ᵢ Iso.refl S) ≪≫ (β_ T S)⟩, ?_⟩
    rw [Nat.add_mul]
    exact hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  · refine ⟨U,R ⊗ T,nonzero_tensor C hR ht,
      ⟨(α_ U R T).symm ≪≫ (e ⊗ᵢ Iso.refl T)⟩, ?_⟩
    rw [Nat.add_mul]
    exact hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

/-- Each nonzero step removes a simple quotient. Tensor together the simple
quotients to obtain one fixed comparison object, without assuming semisimplicity. -/
theorem head_from_simples (hs : ∀ Y : C.carrier, Simple Y → HasRelation C Y) (X : C.carrier) :
    ∃ (S : C.carrier) (b : ℕ), ¬ IsZero S ∧ HasRelation C S ∧ HeadBound C X S b := by
  have := (C.isPretannakian.finiteLength X).1
  suffices aux : ∀ P : Subobject X, ∀ (V : C.carrier) (i : V ⟶ X) [Mono i],
      Subobject.mk i = P →
      ∃ (S : C.carrier) (b : ℕ), ¬ IsZero S ∧ HasRelation C S ∧ HeadBound C V S b by
    exact aux _ X (𝟙 X) rfl
  intro P
  induction P using (wellFounded_lt (α := Subobject X)).induction with
  | h P ih =>
    intro V i mi hP
    by_cases hz : IsZero V
    · exact ⟨_,0,nonzero_unit C,hs _ (simple_unit C),head_zero C hz⟩
    have := (C.isPretannakian.finiteLength V).2
    obtain ⟨Y,p,ep,sy⟩ := simple_quotient V hz
    have ny := Simple.not_isZero Y
    have hp : p ≠ 0 := by
      intro he
      apply (IsZero.iff_id_eq_zero _).not.mp ny
      apply (cancel_epi p).mp
      rw [he, zero_comp, zero_comp]
    have hl : Subobject.mk (kernel.ι p ≫ i) < P := by
      rw [← hP]
      exact Subobject.mk_lt_mk_of_comm _ rfl (kernel_not_iso_of_nonzero hp)
    obtain ⟨S,b,hS,hg,hk⟩ := ih _ hl _ (kernel.ι p ≫ i) rfl
    exact ⟨S ⊗ Y,b+1,nonzero_tensor C hS ny,relation_tensor C hg (hs Y sy),
      head_combine C p hS ny hk (head_self C Y)⟩

/-- Combine two bounds by interchanging their test factors and complements. -/
lemma head_tensor {b d : ℕ} (hx : HeadBound C X S b) (hy : HeadBound C Y T d) :
    HeadBound C (X ⊗ Y) (S ⊗ T) (b*d) := by
  intro A
  obtain ⟨V,Q,hQ,⟨f⟩,hv⟩ := hy (A ⊗ X)
  obtain ⟨U,R,hR,⟨e⟩,hu⟩ := hx (A ⊗ V)
  let t : (U ⊗ V) ⊗ (R ⊗ Q) ≅ (U ⊗ R) ⊗ (V ⊗ Q) :=
    ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  refine ⟨U ⊗ V,R ⊗ Q, nonzero_tensor C hR hQ, ⟨t ≪≫ (e ⊗ᵢ f)⟩, ?_⟩
  rw [head_iso C (α_ A X Y).symm, head_iso C (α_ A U V).symm,
    head_iso C ((α_ A U V) ≪≫ (Iso.refl A ⊗ᵢ β_ U V) ≪≫ (α_ A V U).symm)]
  rw [head_iso C ((α_ A X V) ≪≫ (Iso.refl A ⊗ᵢ β_ X V) ≪≫ (α_ A V X).symm)] at hv
  rw [Nat.mul_comm b d,Nat.mul_assoc]
  exact hv.trans (Nat.mul_le_mul_left d hu)

lemma head_power {b : ℕ} (hx : HeadBound C X S b) (n : ℕ) :
    HeadBound C (tensorPower X n) (tensorPower S n) (b^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact head_self C _
  | succ n ih =>
    rw [pow_succ]
    exact head_tensor C ih hx

lemma head_le_bound {b : ℕ} (hx : HeadBound C X S b) (m : ℕ)
    (hm : Order.height (⊤ : Subobject S) ≤ (m : ℕ∞)) :
    headSize C X ≤ b * m := by
  obtain ⟨U,R,hR,⟨e⟩,hu⟩ := hx (𝟙_ C.carrier)
  rw [head_iso C (λ_ X), head_iso C (λ_ U)] at hu
  have h := length_mul_le C U R (head_le_height C U) (positive_length C R hR)
  rw [Nat.mul_one] at h
  exact hu.trans (Nat.mul_le_mul_left b
    (Nat.cast_le.mp (h.trans ((length_le_mono e.hom).trans hm))))

/-- The finite-degree tests need only be imposed on simple objects.
This implication does not assume that the tensor category is semisimple. -/
theorem moderate_iff_simple :
    ModerateGrowth C ↔ ∀ Y : C.carrier, Simple Y → HasRelation C Y := by
  refine ⟨fun h Y _ => relation_of_growth C Y h, fun h => (moderate_iff_unit C).mpr ?_⟩
  intro X
  obtain ⟨S,b,_,⟨r,hr⟩,hx⟩ := head_from_simples C h X
  refine ⟨b * (2 * ((r+1)^2)^2), fun n m v hv => ?_⟩
  have := FiberTests.finite_to_unit C (tensorPower X n)
  have hl : m ≤ headSize C (tensorPower X n) := by
    simpa only [Fintype.card_fin, headSize] using hv.fintype_card_le_finrank
  rw [mul_pow]
  exact hl.trans (head_le_bound C (head_power C hx n) _ (length_bound C S hr n))

theorem fails_iff_simple_full_actions :
    ¬ ModerateGrowth C ↔ ∃ Y : C.carrier, Simple Y ∧
      ∀ r : ℕ, LinearIndependent k (action C Y (n := r+1)) := by
  rw [moderate_iff_simple]
  simp only [HasRelation, not_forall, not_exists, not_not, exists_prop]

/-- Simple tests in the two growth clauses of the remaining input. -/
theorem shared_iff_simples :
    SharedLevel.H3.{u} ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K],
      (∀ D : PretannakianCat K, Incompressible D →
        ∀ Y : D.carrier, Simple Y → HasRelation D Y) ∧
      ∃ E : PretannakianCat K,
        (∀ B : PretannakianCat K, (∀ Y : B.carrier, Simple Y → HasRelation B Y) →
          Nonempty (TensorFunctor B E)) ∧
        ∀ (A : PretannakianCat K) (F G : TensorFunctor A E) (M : A.carrier),
          ∃ e, FiberTests.AtObject F G M e := by
  simp only [SharedLevel.H3, moderate_iff_simple]

end OMA.S_arxiv_2306_09745.Schur

namespace OMA.S_arxiv_2306_09745.Schur
#print axioms moderate_iff_relation
#print axioms moderate_iff_simple
#print axioms shared_iff_simples
end OMA.S_arxiv_2306_09745.Schur
