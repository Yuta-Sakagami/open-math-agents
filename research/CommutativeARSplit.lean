module

public import FormalConjectures.Paper.AuslanderReiten
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Regular.LinearMap
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Regular.Free
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.LocalRing.Module

@[expose] public section

namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-- The open commutative Auslander–Reiten conjecture, stated for a fixed pair `R`, `M`.
The general conjecture asserts this proposition for every such pair.
Source: `AuslanderReiten.auslander_reiten.variants.commutative` in
`FormalConjectures.Paper.AuslanderReiten`. -/
def CommutativeAuslanderReiten (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] : Prop :=
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
  Module.Projective R M

/-- In a projective presentation `0 → K → P → M → 0`, the class of the
presentation in `Ext¹(M, K)` vanishes exactly when `M` is projective. -/
theorem projective_iff_extClass_eq_zero {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂] :
    Module.Projective R S.X₃ ↔ hS.extClass = 0 := by
  constructor
  · intro h
    let : Projective S.X₃ := S.X₃.projective_of_categoryTheory_projective
    exact Ext.eq_zero_of_projective hS.extClass
  · intro h
    obtain ⟨s, hs⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃))
      (zero_add 1) (by simp [h])
    -- Exactness lifts the identity of M to a section of P → M.
    have section_id : CategoryStruct.comp (Ext.homEquiv₀ s) S.g = 𝟙 S.X₃ := by
      apply (Ext.mk₀_bijective _ _).injective
      simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hs
    let retract : Retract S.X₃ S.X₂ := ⟨Ext.homEquiv₀ s, S.g, section_id⟩
    let : Projective S.X₃ := retract.projective
    exact S.X₃.projective_of_module_projective

/-- Direct summands of finite direct sums of copies of `Y`. -/
def summandsOfFiniteSums {R : Type u} [Ring R] (Y : ModuleCat.{u} R) :
    ObjectProperty (ModuleCat.{u} R) :=
  fun K => ∃ n : ℕ, Nonempty (Retract K (biproduct (fun _ : Fin n => Y)))

private theorem subsingleton_ext_of_summandsOfFiniteSums {R : Type u} [Ring R]
    (M : ModuleCat.{u} R) {Y K : ModuleCat.{u} R} (hK : summandsOfFiniteSums Y K) (i : ℕ)
    (hY : Subsingleton (Ext M Y i)) : Subsingleton (Ext M K i) := by
  obtain ⟨n, ⟨k⟩⟩ := hK
  let : Subsingleton (Ext M (biproduct (fun _ : Fin n => Y)) i) :=
    (Ext.addEquivBiproduct M (biproduct.isBilimit (fun _ : Fin n => Y)) i).injective.subsingleton
  apply subsingleton_of_forall_eq 0
  intro x
  have hz : x.comp (Ext.mk₀ k.i) (add_zero i) = 0 := Subsingleton.elim _ _
  calc
    x = (x.comp (Ext.mk₀ k.i) (add_zero i)).comp (Ext.mk₀ k.r) (add_zero i) := by
      simp [Ext.comp_assoc_of_second_deg_zero]
    _ = 0 := by rw [hz, Ext.zero_comp]

private theorem subsingleton_ext_fin_power {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {i : ℕ} (h : Subsingleton (Ext M (ModuleCat.of R R) i)) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (Fin n → R)) i) := by
  let F := fun _ : Fin n => ModuleCat.of R R
  let e := ModuleCat.biproductIsoPi F
  let : Subsingleton (Ext M (biproduct F) i) :=
    (Ext.addEquivBiproduct M (biproduct.isBilimit F) i).injective.subsingleton
  let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e.symm)
  exact iso.toEquiv.subsingleton_congr.2 (inferInstanceAs (Subsingleton (Ext M (biproduct F) i)))

/-- Dimension shifting in the target along a finite free presentation.
In every positive degree, vanishing for the quotient is equivalent to vanishing
one degree higher for the kernel. -/
theorem subsingleton_ext_kernel_succ_iff {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    {n : ℕ} (f : (Fin n → R) →ₗ[R] N) (hf : Function.Surjective f) {i : ℕ} (hi : 0 < i) :
    Subsingleton (Ext M (ModuleCat.of R (LinearMap.ker f)) (i + 1)) ↔
      Subsingleton (Ext M N i) := by
  have hS := LinearMap.shortExact_shortComplexKer hf
  constructor
  · intro h
    let := subsingleton_ext_fin_power M (hMR i hi) n
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ M hS x rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  · intro h
    let := subsingleton_ext_fin_power M (hMR (i + 1) (Nat.zero_lt_succ i)) n
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ M hS x (Subsingleton.elim _ _) rfl
    rw [Subsingleton.elim y 0, Ext.zero_comp]

/-- A syzygy obtained by taking the kernel of a finite free cover `d` times.
The isomorphism in each step allows arbitrary representatives of the kernel. -/
inductive IsFiniteFreeSyzygy {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    ℕ → ModuleCat.{u} R → Prop where
  | zero : IsFiniteFreeSyzygy M 0 M
  | step {d n : ℕ} {Y K : ModuleCat.{u} R} (prev : IsFiniteFreeSyzygy M d Y)
      (f : (Fin n → R) →ₗ[R] Y) (hf : Function.Surjective f)
      (e : K ≅ ModuleCat.of R (LinearMap.ker f)) : IsFiniteFreeSyzygy M (d + 1) K

theorem exists_finiteFreeSyzygy {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    ∃ K : ModuleCat.{u} R, Module.Finite R K ∧ IsFiniteFreeSyzygy M d K := by
  induction d with
  | zero => exact ⟨M, inferInstance, .zero⟩
  | succ d ih =>
    obtain ⟨Y, hfin, hY⟩ := ih
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R Y
    exact ⟨ModuleCat.of R (LinearMap.ker f), inferInstance, .step hY f hf (Iso.refl _)⟩

private theorem subsingleton_ext_iso_iff {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) {Y Z : ModuleCat.{u} R} (e : Y ≅ Z) (i : ℕ) :
    Subsingleton (Ext M Y i) ↔ Subsingleton (Ext M Z i) :=
  ((forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e)).toEquiv.subsingleton_congr

/-- For a degree-`d` syzygy `K`, the two Ext hypotheses imply vanishing above
`d`. In degree `d > 0`, vanishing is equivalent to projectivity of `M`. -/
theorem IsFiniteFreeSyzygy.ext_vanishing {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Ext M M i)) :
    (∀ i > d, Subsingleton (Ext M K i)) ∧
      (0 < d → (Subsingleton (Ext M K d) ↔ Module.Projective R M)) := by
  induction hK with
  | zero => exact ⟨hMM, fun h => (Nat.lt_irrefl _ h).elim⟩
  | @step d n Y K prev f hf e ih =>
    constructor
    · intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      apply (subsingleton_ext_iso_iff M e _).2
      exact (subsingleton_ext_kernel_succ_iff M Y hMR f hf (by omega)).2 (ih.1 j (by omega))
    · intro _
      rw [subsingleton_ext_iso_iff M e]
      cases d with
      | zero =>
        cases prev
        constructor
        · intro h
          exact (projective_iff_extClass_eq_zero (LinearMap.shortExact_shortComplexKer hf)).2
            (Subsingleton.elim _ _)
        · intro h
          let : Projective M := M.projective_of_categoryTheory_projective
          exact Ext.subsingleton_of_projective M _ 0
      | succ j =>
        exact (subsingleton_ext_kernel_succ_iff M Y hMR f hf (Nat.zero_lt_succ j)).trans
          (ih.2 (Nat.zero_lt_succ j))

/-- If a later syzygy is a summand of a finite sum of copies of an earlier
one, then the commutative Auslander–Reiten conclusion holds. -/
theorem commutative_of_syzygy_summand {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] {A B : ModuleCat.{u} R} {a b : ℕ}
    (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M b B) (hab : a < b)
    (hBA : summandsOfFiniteSums A B) : CommutativeAuslanderReiten R M := by
  intro hMR hMM
  have h := (hA.ext_vanishing hMR hMM).1 b hab
  exact ((hB.ext_vanishing hMR hMM).2 (by omega)).1
    (subsingleton_ext_of_summandsOfFiniteSums M hBA b h)

/-- Under the Ext hypotheses, projectivity is equivalent to occurring as one's
own second syzygy in some finite free resolution. For the forward direction,
split a finite free cover and project the same free module onto its kernel. -/
theorem projective_iff_self_second_syzygy {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Ext M M i)) :
    Module.Projective R M ↔ IsFiniteFreeSyzygy M 2 M := by
  constructor
  · intro h
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f (LinearMap.id : M →ₗ[R] M) hf
    have hfs (x : M) : f (s x) = x := DFunLike.congr_fun hs x
    let g : (Fin n → R) →ₗ[R] LinearMap.ker f :=
      (LinearMap.id - s.comp f).codRestrict (LinearMap.ker f) fun v => by
        change f (v - s (f v)) = 0
        simp [hfs]
    have hg (v : Fin n → R) : (g v : Fin n → R) = v - s (f v) := rfl
    have hsurj : Function.Surjective g := by
      intro y
      exact ⟨y, Subtype.ext (by rw [hg, y.property, map_zero, sub_zero])⟩
    let sectionToKer := s.codRestrict (LinearMap.ker g) fun x =>
      Subtype.ext (by simp [hg, hfs] : (g (s x) : Fin n → R) = 0)
    have hbij : Function.Bijective sectionToKer := by
      constructor
      · intro x y he
        have eq : s x = s y := congrArg Subtype.val he
        simpa only [hfs] using congrArg f eq
      · intro z
        refine ⟨f z, Subtype.ext ?_⟩
        have hz : (z : Fin n → R) - s (f z) = 0 := congrArg Subtype.val z.property
        exact (sub_eq_zero.mp hz).symm
    exact .step (.step .zero f hf (Iso.refl _)) g hsurj
      (LinearEquiv.ofBijective sectionToKer hbij).toModuleIso
  · intro hK
    exact ((hK.ext_vanishing hMR hMM).2 (by decide)).1 (hMM 2 (by decide))

/-- A counterexample would realize every positive integer as the last nonzero
Ext degree against a finitely generated target, namely its syzygy of that degree. -/
theorem exists_syzygy_with_last_nonzero_ext {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Ext M M i)) (hnp : ¬ Module.Projective R M)
    (d : ℕ) (hd : 0 < d) :
    ∃ K : ModuleCat.{u} R, Module.Finite R K ∧ IsFiniteFreeSyzygy M d K ∧
      Nontrivial (Ext M K d) ∧ ∀ i > d, Subsingleton (Ext M K i) := by
  obtain ⟨K, hfin, hK⟩ := exists_finiteFreeSyzygy M d
  obtain ⟨hhigh, htop⟩ := hK.ext_vanishing hMR hMM
  exact ⟨K, hfin, hK, not_subsingleton_iff_nontrivial.mp (fun h => hnp ((htop hd).1 h)), hhigh⟩

end AuslanderReitenSyzygy

namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open IsLocalRing TensorProduct

universe u

/-- Lift a basis of the residue vector space to generators. If the maximal ideal
squares to zero, it annihilates every relation among these generators. -/
private theorem exists_cover_torsion_kernel {R : Type u} [CommRing R] [IsLocalRing R]
    (hm : maximalIdeal R ^ 2 = ⊥) (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f ∧
      Module.IsTorsionBySet R (LinearMap.ker f) (maximalIdeal R) := by
  classical
  let k := ResidueField R
  letI : Module.Free k (k ⊗[R] M) := Module.Free.of_divisionRing k (k ⊗[R] M)
  let b := Module.finBasis k (k ⊗[R] M)
  let q := TensorProduct.mk R k M 1
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice
    (fun i => TensorProduct.mk_surjective R M k (residue_surjective) (b i))
  let f := Fintype.linearCombination R v
  have hf : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    change (Fintype.linearCombination R v).range = ⊤
    rw [Fintype.range_linearCombination]
    exact span_eq_top_of_tmul_eq_basis _ b hv
  refine ⟨_, f, hf, ?_⟩
  intro x a
  have hx : ∑ i, (x.val i) • v i = 0 := x.property
  have hsum : Fintype.linearCombination k (fun i => b i) (fun i => residue R (x.val i)) = 0 := by
    change ∑ i, (algebraMap R k (x.val i)) • b i = 0
    simpa only [map_sum, map_smul, map_zero, q, hv, algebraMap_smul] using congrArg q hx
  have hcoeff := (linearIndependent_iff_injective_fintypeLinearCombination.mp b.linearIndependent)
    (hsum.trans (map_zero _).symm)
  apply Subtype.ext
  funext i
  have hmem : x.val i ∈ maximalIdeal R :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hcoeff i)
  have hprod := Ideal.mul_mem_mul a.property hmem
  rw [← pow_two, hm] at hprod
  exact hprod

/-- Over the residue field, any finite module killed by the maximal ideal embeds
as a direct summand of a finite sum of copies of any nonzero such module. -/
private theorem summands_of_residue_modules {R : Type u} [CommRing R] [IsLocalRing R]
    (A B : ModuleCat.{u} R) [Nontrivial A] [Module.Finite R B]
    (hA : Module.IsTorsionBySet R A (maximalIdeal R))
    (hB : Module.IsTorsionBySet R B (maximalIdeal R)) : summandsOfFiniteSums A B := by
  classical
  let k := ResidueField R
  let : Module k A := hA.module
  let : Module k B := hB.module
  let : IsScalarTower R k A := hA.isScalarTower
  let : IsScalarTower R k B := hB.isScalarTower
  let : Module.Finite k B := Module.Finite.of_restrictScalars_finite R k B
  let b := Module.finBasis k B
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  let j := LinearMap.pi (fun i => (LinearMap.toSpanSingleton k A a).comp (b.coord i))
  have hj : Function.Injective j := by
    intro x y h
    apply b.equivFun.injective
    funext i
    exact smul_left_injective k ha (congrFun h i)
  obtain ⟨p, hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let r : Retract B (ModuleCat.of R (Fin (Module.finrank k B) → A)) :=
    ⟨ModuleCat.ofHom (j.restrictScalars R), ModuleCat.ofHom (p.restrictScalars R),
      ModuleCat.hom_ext (LinearMap.ext (fun x => DFunLike.congr_fun hp x))⟩
  exact ⟨_, ⟨r.trans (.ofIso (ModuleCat.biproductIsoPi (fun _ => A)).symm)⟩⟩

/-- The commutative Auslander–Reiten conjecture holds for all finite modules
over a Noetherian local ring whose maximal ideal squares to zero. -/
theorem commutative_of_maximalIdeal_sq_zero {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hm : maximalIdeal R ^ 2 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  obtain ⟨n, f, hf, hK⟩ := exists_cover_torsion_kernel hm M
  let K := ModuleCat.of R (LinearMap.ker f)
  rcases subsingleton_or_nontrivial K with h | h
  · have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp <| by
      apply eq_bot_iff.mpr
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0)
    exact fun _ _ => Module.Projective.of_equiv' (LinearEquiv.ofBijective f ⟨hinj, hf⟩)
  · obtain ⟨m, g, hg, hL⟩ := exists_cover_torsion_kernel hm K
    have h₁ : IsFiniteFreeSyzygy M 1 K := .step .zero f hf (Iso.refl _)
    have h₂ : IsFiniteFreeSyzygy M 2 (ModuleCat.of R (LinearMap.ker g)) :=
      .step h₁ g hg (Iso.refl _)
    exact commutative_of_syzygy_summand M h₁ h₂ (by decide) (summands_of_residue_modules K _ hK hL)

end AuslanderReitenSyzygy



namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-- In a projective presentation, vanishing of Ext¹ is the extension property
for maps from the kernel into the target. -/
private theorem ext_one_iff_extend {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] :
    Subsingleton (Ext T.X₃ N 1) ↔ ∀ f : T.X₁ ⟶ N, ∃ g : T.X₂ ⟶ N, CategoryStruct.comp T.f g = f := by
  constructor
  · intro h f
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hT N (Ext.mk₀ f) (add_zero 1)
      (Subsingleton.elim _ _)
    refine ⟨Ext.homEquiv₀ v, (Ext.mk₀_bijective _ _).injective ?_⟩
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Ext.eq_zero_of_projective _)
      (add_zero 1)
    obtain ⟨g, hg⟩ := h (Ext.homEquiv₀ v)
    have hv : v = (Ext.mk₀ T.f).comp (Ext.mk₀ g) (add_zero 0) := by
      rw [Ext.mk₀_comp_mk₀, hg, Ext.mk₀_homEquiv₀_apply]
    rw [hv]
    exact hT.extClass_comp_assoc _

private theorem ext_succ_iff_kernel {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] (n : ℕ) :
    Subsingleton (Ext T.X₃ N (n + 2)) ↔ Subsingleton (Ext T.X₁ N (n + 1)) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N x (add_comm 1 (n + 1))
      (Subsingleton.elim _ _)
    rw [Ext.eq_zero_of_projective v, Ext.comp_zero]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Ext.eq_zero_of_projective _)
      (add_comm 1 (n + 1))
    rw [Subsingleton.elim v 0, Ext.comp_zero]

/-- Clear one common denominator in a map out of a finitely presented module,
extend the resulting map over the original ring, and divide by the denominator. -/
private theorem extend_after_localizing {R : Type u} [CommRing R] (S : Submonoid R)
    {K P N : ModuleCat.{u} R} [Module.FinitePresentation R K] (f : K ⟶ P)
    (h : ∀ a : K ⟶ N, ∃ b : P ⟶ N, CategoryStruct.comp f b = a)
    (a : K.localizedModule S ⟶ N.localizedModule S) :
    ∃ b : P.localizedModule S ⟶ N.localizedModule S, CategoryStruct.comp (ModuleCat.localizedModuleMap S f) b = a := by
  let F := ModuleCat.localizedModuleFunctor S
  obtain ⟨⟨g, s⟩, hs⟩ := IsLocalizedModule.surj S (IsLocalizedModule.mapExtendScalars S
    (K.localizedModuleMkLinearMap S) (N.localizedModuleMkLinearMap S) (Localization S)) a.hom
  obtain ⟨b, hb⟩ := h (ModuleCat.ofHom g)
  have he : (CategoryStruct.comp (F.map f) (F.map b)).hom = (s : R) • a.hom := by
    rw [← F.map_comp, hb]
    exact hs.symm
  refine ⟨ModuleCat.ofHom (IsLocalization.mk' (Localization S) 1 s • (F.map b).hom), ?_⟩
  apply ModuleCat.hom_ext
  ext x
  change IsLocalization.mk' (Localization S) 1 s • ((CategoryStruct.comp (F.map f) (F.map b)).hom x) = a.hom x
  rw [he]
  change IsLocalization.mk' (Localization S) 1 s • ((s : R) • a.hom x) = a.hom x
  rw [← algebraMap_smul (Localization S) (s : R), ← mul_smul, IsLocalization.mk'_spec,
    map_one, one_smul]

/-- Vanishing in any positive Ext degree with finite source over a Noetherian
ring persists after localizing at an arbitrary submonoid. -/
theorem subsingleton_ext_localized {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Submonoid R) (M N : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (h : Subsingleton (Ext M N (n + 1))) :
    Subsingleton (Ext (M.localizedModule S) (N.localizedModule S) (n + 1)) := by
  revert M
  refine Nat.strong_induction_on n ?_
  intro n ih M _ h
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let T := f.shortComplexKer
  have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
  let F := ModuleCat.localizedModuleFunctor S
  let : IsLocalizedModule S (T.X₂.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule _ _
  let : Module.Projective (Localization S) (T.X₂.localizedModule S) :=
    Module.projective_of_isLocalizedModule S (T.X₂.localizedModuleMkLinearMap S)
  let : Projective (T.map F).X₂ := (T.X₂.localizedModule S).projective_of_categoryTheory_projective
  cases n with
  | zero =>
    let : Module.FinitePresentation R T.X₁ := Module.finitePresentation_of_finite R T.X₁
    apply (ext_one_iff_extend _ (hT.map_of_exact F)).2
    exact extend_after_localizing S T.f ((ext_one_iff_extend N hT).1 h)
  | succ n =>
    apply (ext_succ_iff_kernel _ (hT.map_of_exact F) n).2
    exact ih n (Nat.lt_succ_self n) T.X₁ ((ext_succ_iff_kernel N hT n).1 h)

/-- It suffices to establish the conjecture over the localizations at maximal ideals. -/
theorem commutative_of_localizations {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (H : ∀ (p : MaximalSpectrum R) (X : ModuleCat.{u} (Localization.AtPrime p.asIdeal))
      [Module.Finite (Localization.AtPrime p.asIdeal) X],
      CommutativeAuslanderReiten (Localization.AtPrime p.asIdeal) X) :
    CommutativeAuslanderReiten R M := by
  intro hMR hMM
  let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  apply Module.projective_of_localization_maximal' (fun p _ => Localization.AtPrime p)
    (fun p _ => M.localizedModule p.primeCompl) (fun p _ => M.localizedModuleMkLinearMap p.primeCompl)
  intro p hp
  let S := p.primeCompl
  let X := M.localizedModule S
  let : Module.Finite (Localization S) X := Module.Finite.of_isLocalizedModule S
    (M.localizedModuleMkLinearMap S)
  apply H ⟨p, hp⟩ X
  · intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    let A := ModuleCat.of R R
    let : IsLocalizedModule S (A.localizedModuleMkLinearMap S) :=
      ModuleCat.localizedModule_isLocalizedModule _ _
    let e : A.localizedModule S ≅ ModuleCat.of (Localization S) (Localization S) :=
      (LinearEquiv.extendScalarsOfIsLocalization S (Localization S) (IsLocalizedModule.linearEquiv S
        (A.localizedModuleMkLinearMap S) (Algebra.linearMap R (Localization S)))).toModuleIso
    let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj X (n + 1)).mapIso e)
    exact iso.toEquiv.subsingleton_congr.1 (subsingleton_ext_localized S M A n (hMR _ (by omega)))
  · intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact subsingleton_ext_localized S M M n (hMM _ (by omega))

/-- The universal commutative conjecture is equivalent to the local free-module
formulation, with the same two Ext assumptions as in the original problem. -/
theorem commutative_iff_local_free :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
      (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
      Module.Free R M) := by
  constructor
  · intro h R _ _ _ M _ _ _ hMR hMM
    let : Module.Projective R M := h R M hMR hMM
    exact Module.free_of_flat_of_isLocalRing
  · intro h R _ _ M _ _ _
    apply commutative_of_localizations (ModuleCat.of R M)
    intro p X _ hXR hXX
    let : Module.Free (Localization.AtPrime p.asIdeal) X := h _ X hXR hXX
    infer_instance

/-- The conjecture holds if every maximal localization has square-zero maximal ideal. -/
theorem commutative_of_locally_maximalIdeal_sq_zero {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (H : ∀ p : MaximalSpectrum R, IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) ^ 2 = ⊥) :
    CommutativeAuslanderReiten R M :=
  commutative_of_localizations M (fun p X _ => commutative_of_maximalIdeal_sq_zero (H p) X)

end AuslanderReitenSyzygy

namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-- A kernel in a reflexive module is reflexive if the dual of the target
separates points and every linear form on the kernel extends. -/
private theorem isReflexive_kernel_of_extend {R P N : Type u} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.IsReflexive R P] [AddCommGroup N] [Module R N]
    (f : P →ₗ[R] N) (hN : Function.Injective (Module.Dual.eval R N))
    (hext : Function.Surjective (LinearMap.ker f).subtype.dualMap) :
    Module.IsReflexive R (LinearMap.ker f) := by
  let i := (LinearMap.ker f).subtype
  constructor
  constructor
  · intro x y h
    apply Subtype.ext
    apply (Module.bijective_dual_eval R P).1
    exact LinearMap.ext fun φ => DFunLike.congr_fun h (i.dualMap φ)
  · intro z
    obtain ⟨x, hx⟩ := (Module.bijective_dual_eval R P).2 (z.comp i.dualMap)
    have hx' (φ : Module.Dual R P) : φ x = z (i.dualMap φ) := DFunLike.congr_fun hx φ
    have hker : f x = 0 := by
      apply hN
      apply LinearMap.ext
      intro ψ
      change ψ (f x) = ψ 0
      have hz : i.dualMap (ψ.comp f) = 0 := by
        apply LinearMap.ext
        intro k
        change ψ (f k) = 0
        rw [k.property, map_zero]
      simpa only [hz, map_zero, LinearMap.comp_apply] using hx' (ψ.comp f)
    refine ⟨⟨x, hker⟩, LinearMap.ext fun φ => ?_⟩
    obtain ⟨ψ, rfl⟩ := hext φ
    exact hx' ψ

/-- If Ext²(M,R) vanishes, the kernel in a two-step finite free presentation
of M is reflexive. Forms on that kernel extend by dimension shifting. -/
theorem second_syzygy_isReflexive_of_ext_two {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {a b : ℕ} (f : (Fin a → R) →ₗ[R] M) (hf : Function.Surjective f)
    (g : (Fin b → R) →ₗ[R] LinearMap.ker f) (hg : Function.Surjective g)
    (h₂ : Subsingleton (Ext M (ModuleCat.of R R) 2)) : Module.IsReflexive R (LinearMap.ker g) := by
  apply isReflexive_kernel_of_extend g
  · intro x y h
    apply Subtype.ext
    funext j
    exact DFunLike.congr_fun h ((LinearMap.proj j).comp (LinearMap.ker f).subtype)
  · have hK := (ext_succ_iff_kernel (ModuleCat.of R R)
      (LinearMap.shortExact_shortComplexKer hf) 0).1 h₂
    intro φ
    obtain ⟨ψ, hψ⟩ := (ext_one_iff_extend (ModuleCat.of R R)
      (LinearMap.shortExact_shortComplexKer hg)).1 hK (ModuleCat.ofHom φ)
    exact ⟨ψ.hom, congrArg (fun a => a.hom) hψ⟩

/-- The two Auslander–Reiten vanishing conditions pass to a finite free
presentation kernel, by shifting in the source and in the target. -/
theorem ext_vanishing_for_syzygy {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Ext M M i)) :
    let K := ModuleCat.of R (LinearMap.ker f)
    (∀ i > 0, Subsingleton (Ext K (ModuleCat.of R R) i)) ∧
      (∀ i > 0, Subsingleton (Ext K K i)) := by
  let K := ModuleCat.of R (LinearMap.ker f)
  have hT := LinearMap.shortExact_shortComplexKer hf
  constructor
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact (ext_succ_iff_kernel _ hT j).1 (hMR _ (by omega))
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    apply (ext_succ_iff_kernel K hT j).1
    exact (subsingleton_ext_kernel_succ_iff M M hMR f hf (Nat.zero_lt_succ j)).2
      (hMM _ (Nat.zero_lt_succ j))

/-- If the finite kernel of a finite free cover is projective, Ext¹(M,R) = 0
forces the original cover to split. -/
private theorem projective_of_projective_kernel {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f)
    [Module.Finite R (LinearMap.ker f)] (hp : Module.Projective R (LinearMap.ker f))
    (hR : Subsingleton (Ext M (ModuleCat.of R R) 1)) : Module.Projective R M := by
  let K := ModuleCat.of R (LinearMap.ker f)
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R K
  have hF := LinearMap.shortExact_shortComplexKer hf
  have hG := LinearMap.shortExact_shortComplexKer hg
  have hz := (projective_iff_extClass_eq_zero hG).1 hp
  let := subsingleton_ext_fin_power M hR m
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ M hG hF.extClass rfl (by rw [hz, Ext.comp_zero])
  apply (projective_iff_extClass_eq_zero hF).2
  rw [← hy, Subsingleton.elim y 0, Ext.zero_comp]

/-- For a fixed commutative Noetherian ring, it suffices to test the conjecture
on its finite reflexive modules. -/
theorem commutative_of_reflexive_modules {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (H : ∀ (X : ModuleCat.{u} R) [Module.Finite R X] [Module.IsReflexive R X],
      CommutativeAuslanderReiten R X) : CommutativeAuslanderReiten R M := by
  intro hMR hMM
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let K := ModuleCat.of R (LinearMap.ker f)
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R K
  let L := ModuleCat.of R (LinearMap.ker g)
  let : Module.IsReflexive R L := second_syzygy_isReflexive_of_ext_two M f hf g hg (hMR 2 (by decide))
  obtain ⟨hKR, hKK⟩ := ext_vanishing_for_syzygy M f hf hMR hMM
  obtain ⟨hLR, hLL⟩ := ext_vanishing_for_syzygy K g hg hKR hKK
  have hK := projective_of_projective_kernel K g hg (H L hLR hLL) (hKR 1 (by decide))
  exact projective_of_projective_kernel M f hf hK (hMR 1 (by decide))

/-- The full commutative conjecture is equivalent to freeness for finite
reflexive modules over local rings subject to the two original Ext vanishings. -/
theorem commutative_iff_reflexive_local_free :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsReflexive R M],
      (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
      (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
      Module.Free R M) := by
  constructor
  · intro h R _ _ _ M _ _ _ _
    exact commutative_iff_local_free.1 h R M
  · intro h
    apply commutative_iff_local_free.2
    intro R _ _ _ M _ _ _ hMR hMM
    have hp : CommutativeAuslanderReiten R M := by
      apply commutative_of_reflexive_modules (ModuleCat.of R M)
      intro X _ _ hXR hXX
      let : Module.Free R X := h R X hXR hXX
      infer_instance
    let : Module.Projective R M := hp hMR hMM
    exact Module.free_of_flat_of_isLocalRing

/-- For a rigid cyclic quotient, its defining ideal has an annihilator element
that acts injectively on the quotient. -/
theorem exists_regular_annihilator_of_ext_one_quotient {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R)
    (h : Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (R ⧸ I)) 1)) :
    ∃ r ∈ Module.annihilator R I, IsSMulRegular (R ⧸ I) r := by
  let T := ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ
    (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T (LinearMap.exact_subtype_mkQ I)
    I.injective_subtype I.mkQ_surjective
  apply IsSMulRegular.subsingleton_linearMap_iff.mp
  apply subsingleton_of_forall_eq 0
  intro φ
  obtain ⟨g, hg⟩ := (ext_one_iff_extend (ModuleCat.of R (R ⧸ I)) hT).1 h (ModuleCat.ofHom φ)
  apply LinearMap.ext
  intro x
  have hx : g.hom (x : R) = φ x := DFunLike.congr_fun (congrArg (fun a => a.hom) hg) x
  calc
    φ x = g.hom (x : R) := hx.symm
    _ = (x : R) • g.hom 1 := by simpa only [smul_eq_mul, mul_one] using g.hom.map_smul (x : R) 1
    _ = 0 := by
      change Ideal.Quotient.mk I (x : R) * g.hom 1 = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr x.property, zero_mul]

/-- An Artinian cyclic module over a commutative Noetherian ring is projective
as soon as its first self-Ext group vanishes. -/
theorem projective_artinian_quotient_of_ext_one {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [IsArtinian R (R ⧸ I)]
    (h : Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (R ⧸ I)) 1)) :
    Module.Projective R (R ⧸ I) := by
  obtain ⟨r, hr, hreg⟩ := exists_regular_annihilator_of_ext_one_quotient I h
  let u : (R ⧸ I) →ₗ[R] (R ⧸ I) := r • LinearMap.id
  let e := LinearEquiv.ofBijective u (IsArtinian.bijective_of_injective_endomorphism u hreg)
  have hkill : I ≤ (r • LinearMap.id : R →ₗ[R] R).ker := by
    intro x hx
    exact congrArg Subtype.val (Module.mem_annihilator.mp hr (⟨x, hx⟩ : I))
  let l := I.liftQ (r • LinearMap.id : R →ₗ[R] R) hkill
  have hl : I.mkQ.comp l = u := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := I.mkQ_surjective x
    exact I.mkQ.map_smul r a
  apply Module.Projective.of_split (l.comp e.symm.toLinearMap) I.mkQ
  apply LinearMap.ext
  intro x
  exact (DFunLike.congr_fun hl (e.symm x)).trans (e.apply_symm_apply x)

/-- The same criterion for a cyclic module given by any surjection from the ring. -/
theorem projective_artinian_cyclic_of_ext_one {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [IsArtinian R M] (f : R →ₗ[R] M) (hf : Function.Surjective f)
    (h : Subsingleton (Ext M M 1)) : Module.Projective R M := by
  let X := ModuleCat.of R (R ⧸ LinearMap.ker f)
  let e := f.quotKerEquivOfSurjective hf
  let i : X ≅ M := e.toModuleIso
  let : IsArtinian R X := e.isArtinian_iff.2 inferInstance
  let j := ((extFunctor (C := ModuleCat.{u} R) 1).mapIso i.symm.op).app X ≪≫
    (extFunctorObj M 1).mapIso i
  have hX : Subsingleton (Ext X X 1) :=
    ((forget AddCommGrpCat).mapIso j).toEquiv.subsingleton_congr.2 h
  let : Module.Projective R X := projective_artinian_quotient_of_ext_one (LinearMap.ker f) hX
  exact Module.Projective.of_equiv' e

end AuslanderReitenSyzygy

namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-- A module over a local ring is free on its punctured spectrum if it is
free after localizing at each prime other than the maximal ideal. -/
def FreeOnPuncturedSpectrum (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ q : PrimeSpectrum R, q.asIdeal ≠ IsLocalRing.maximalIdeal R → q ∈ Module.freeLocus R M

/-- Every finitely presented nonprojective module has a prime minimal among
the primes where it is not free. No finite-dimensionality assumption is needed. -/
theorem exists_minimal_nonfree_prime {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] (h : ¬ Module.Projective R M) :
    ∃ p : PrimeSpectrum R, p ∉ Module.freeLocus R M ∧
      ∀ q : PrimeSpectrum R, q.asIdeal < p.asIdeal → q ∈ Module.freeLocus R M := by
  classical
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (Module.isOpen_freeLocus (R := R) (M := M)).isClosed_compl
  have hmem (q : PrimeSpectrum R) : q ∉ Module.freeLocus R M ↔ I ≤ q.asIdeal := by
    change q ∈ (Module.freeLocus R M)ᶜ ↔ _
    rw [hI]
    rfl
  obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem _).mp (fun eq => h (Module.freeLocus_eq_univ_iff.mp eq))
  obtain ⟨P, hP, _⟩ := Ideal.exists_minimalPrimes_le ((hmem q).mp hq)
  refine ⟨⟨P, hP.isPrime⟩, (hmem _).mpr hP.le, ?_⟩
  intro z hz
  by_contra hn
  exact hz.not_ge (hP.2 ⟨z.isPrime, (hmem z).mp hn⟩ hz.le)

/-- A finite free presentation preserves freeness of the kernel at every
prime where its cokernel is free. -/
theorem freeLocus_subset_kernel {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f) :
    Module.freeLocus R M ⊆ Module.freeLocus R (LinearMap.ker f) := by
  intro q hq
  let S := q.asIdeal.primeCompl
  let A := Localization.AtPrime q.asIdeal
  let T := f.shortComplexKer
  let F := ModuleCat.localizedModuleFunctor S
  have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
  let : Module.Free (Localization S) (M.localizedModule S) :=
    (Module.mem_freeLocus_of_isLocalization q A _ (M.localizedModuleMkLinearMap S)).mp hq
  let : Module.Projective (Localization S) (M.localizedModule S) := Module.Projective.of_free
  let : Projective (T.map F).X₃ := (M.localizedModule S).projective_of_categoryTheory_projective
  let : IsLocalizedModule S (T.X₂.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule _ _
  let : Module.Projective A (T.X₂.localizedModule S) :=
    Module.projective_of_isLocalizedModule S (T.X₂.localizedModuleMkLinearMap S)
  let : Projective (T.map F).X₂ := (T.X₂.localizedModule S).projective_of_categoryTheory_projective
  let spl := (hT.map_of_exact F).splittingOfProjective
  let ret : Retract (T.map F).X₁ (T.map F).X₂ := ⟨(T.map F).f, spl.r, spl.f_r⟩
  let : Projective (T.map F).X₁ := ret.projective
  let : Module.Projective A (T.X₁.localizedModule S) := (T.map F).X₁.projective_of_module_projective
  let : IsLocalizedModule S (T.X₁.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule _ _
  let : Module.Finite A (T.X₁.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (T.X₁.localizedModuleMkLinearMap S)
  apply (Module.mem_freeLocus_of_isLocalization q A _ (T.X₁.localizedModuleMkLinearMap S)).mpr
  exact Module.free_of_flat_of_isLocalRing

/-- A counterexample gives a localization that still satisfies both Ext
conditions, is nonfree, and is free on the punctured spectrum. -/
theorem exists_localized_counterexample {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hn : ¬ Module.Projective R M)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Ext M M i)) :
    ∃ p : PrimeSpectrum R, let A := Localization.AtPrime p.asIdeal
      let X := M.localizedModule p.asIdeal.primeCompl
      ¬ Module.Free A X ∧ FreeOnPuncturedSpectrum A X ∧
        (∀ i > 0, Subsingleton (Ext X (ModuleCat.of A A) i)) ∧
        (∀ i > 0, Subsingleton (Ext X X i)) := by
  let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨p, hp, hmin⟩ := exists_minimal_nonfree_prime hn
  let S := p.asIdeal.primeCompl
  let A := Localization.AtPrime p.asIdeal
  let X := M.localizedModule S
  refine ⟨p, fun hf => hp ((Module.mem_freeLocus_of_isLocalization p A X
    (M.localizedModuleMkLinearMap S)).mpr hf), ?_, ?_, ?_⟩
  · intro q hq
    change q ∈ Module.freeLocus A (Shrink.{u} (LocalizedModule S M))
    rw [Module.freeLocus_congr (Shrink.linearEquiv A (LocalizedModule S M)), Module.freeLocus_localization]
    apply hmin
    have hle : q.asIdeal.under R ≤ p.asIdeal := calc
      q.asIdeal.under R ≤ (IsLocalRing.maximalIdeal A).under R :=
        Ideal.comap_mono (IsLocalRing.le_maximalIdeal q.isPrime.ne_top)
      _ = p.asIdeal := Localization.AtPrime.under_maximalIdeal
    exact lt_of_le_of_ne hle (fun he => hq (Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp he))
  · intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    let N := ModuleCat.of R R
    let : IsLocalizedModule S (N.localizedModuleMkLinearMap S) :=
      ModuleCat.localizedModule_isLocalizedModule _ _
    let e : N.localizedModule S ≅ ModuleCat.of A A :=
      (LinearEquiv.extendScalarsOfIsLocalization S A (IsLocalizedModule.linearEquiv S
        (N.localizedModuleMkLinearMap S) (Algebra.linearMap R A))).toModuleIso
    let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj X (n + 1)).mapIso e)
    exact iso.toEquiv.subsingleton_congr.1 (subsingleton_ext_localized S M N n (hMR _ (by omega)))
  · intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact subsingleton_ext_localized S M M n (hMM _ (by omega))

/-- The unrestricted commutative conjecture is equivalent to the local case
of finite reflexive modules that are free on the punctured spectrum. -/
theorem commutative_iff_reflexive_free_on_puncturedSpectrum :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsReflexive R M],
      FreeOnPuncturedSpectrum R M →
      (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
      (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
      Module.Free R M) := by
  constructor
  · intro h R _ _ _ M _ _ _ _ _
    exact commutative_iff_local_free.1 h R M
  · intro H R _ _ M _ _ _ hMR hMM
    by_contra hn
    obtain ⟨p, hnf, hpun, hXR, hXX⟩ := exists_localized_counterexample (ModuleCat.of R M) hn hMR hMM
    let A := Localization.AtPrime p.asIdeal
    let X := (ModuleCat.of R M).localizedModule p.asIdeal.primeCompl
    let : IsLocalizedModule p.asIdeal.primeCompl ((ModuleCat.of R M).localizedModuleMkLinearMap p.asIdeal.primeCompl) :=
      ModuleCat.localizedModule_isLocalizedModule _ _
    let : Module.Finite A X := Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl
      ((ModuleCat.of R M).localizedModuleMkLinearMap p.asIdeal.primeCompl)
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A X
    let K := ModuleCat.of A (LinearMap.ker f)
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' A K
    let L := ModuleCat.of A (LinearMap.ker g)
    have hKpun : FreeOnPuncturedSpectrum A K := fun q hq => freeLocus_subset_kernel X f hf (hpun q hq)
    have hLpun : FreeOnPuncturedSpectrum A L := fun q hq => freeLocus_subset_kernel K g hg (hKpun q hq)
    let : Module.IsReflexive A L := second_syzygy_isReflexive_of_ext_two X f hf g hg (hXR 2 (by decide))
    obtain ⟨hKR, hKK⟩ := ext_vanishing_for_syzygy X f hf hXR hXX
    obtain ⟨hLR, hLL⟩ := ext_vanishing_for_syzygy K g hg hKR hKK
    let : Module.Free A L := H A L hLpun hLR hLL
    have hK := projective_of_projective_kernel K g hg (inferInstanceAs (Module.Projective A L)) (hKR 1 (by decide))
    let : Module.Projective A X := projective_of_projective_kernel X f hf hK (hXR 1 (by decide))
    exact hnf Module.free_of_flat_of_isLocalRing

end AuslanderReitenSyzygy
namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

open scoped Pointwise

private abbrev quotientScalarMap {R : Type u} [CommRing R] (x : R)
    {U V : Type u} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (f : U →ₗ[R] V) :=
  (QuotSMulTop.map x f).extendScalarsOfSurjective (S := R ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective

/-- An R-linear map into a module over R/(x) factors through reduction modulo x. -/
private def quotientScalarLift {R : Type u} [CommRing R] (x : R)
    {U N : Type u} [AddCommGroup U] [Module R U] [AddCommGroup N] [Module R N]
    [Module (R ⧸ Ideal.span {x}) N] [IsScalarTower R (R ⧸ Ideal.span {x}) N]
    (g : U →ₗ[R] N) : QuotSMulTop x U →ₗ[R ⧸ Ideal.span {x}] N := by
  let A := R ⧸ Ideal.span {x}
  refine ((x • (⊤ : Submodule R U)).liftQ g ?_).extendScalarsOfSurjective
    (S := A) Ideal.Quotient.mk_surjective
  rintro v hv
  obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  have hx : algebraMap R A x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  change g (x • w) = 0
  rw [g.map_smul, ← algebraMap_smul A, hx, zero_smul]

/-- Change of rings for vanishing in positive degree. The source and the
ring are regular for x, and the target is already a module over R/(x). -/
theorem subsingleton_ext_reduce_source {R : Type u} [CommRing R] [IsNoetherianRing R]
    (x : R) (hx : IsSMulRegular R x) (N : Type u) [AddCommGroup N] [Module R N]
    [Module (R ⧸ Ideal.span {x}) N] [IsScalarTower R (R ⧸ Ideal.span {x}) N]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hm : IsSMulRegular M x) (n : ℕ)
    (h : Subsingleton (Ext M (ModuleCat.of R N) (n + 1))) :
    Subsingleton (Ext (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
      (ModuleCat.of (R ⧸ Ideal.span {x}) N) (n + 1)) := by
  let A := R ⧸ Ideal.span {x}
  revert M
  refine Nat.strong_induction_on n ?_
  intro n ih M _ hm h
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let P := Fin k → R
  let K := LinearMap.ker f
  let i := quotientScalarMap x K.subtype
  let p := quotientScalarMap x f
  have he : Function.Exact i p := QuotSMulTop.map_exact x (LinearMap.exact_subtype_ker_map f) hf
  have hi : Function.Injective i := by
    change Function.Injective (QuotSMulTop.map x K.subtype)
    have hz := (LinearMap.exact_zero_iff_injective K K.subtype).mpr K.injective_subtype
    have hr := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last hz
      (LinearMap.exact_subtype_ker_map f) hm
    simpa only [map_zero, LinearMap.exact_zero_iff_injective] using hr
  let T := ModuleCat.shortComplexOfCompEqZero i p he.linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T he hi (QuotSMulTop.map_surjective x hf)
  let : Module.Free A (QuotSMulTop x P) := inferInstanceAs (Module.Free (R ⧸ Ideal.span {x}) _)
  let : Projective T.X₂ := (ModuleCat.of A (QuotSMulTop x P)).projective_of_categoryTheory_projective
  have hF := LinearMap.shortExact_shortComplexKer hf
  cases n with
  | zero =>
    apply (ext_one_iff_extend (ModuleCat.of A N) hT).2
    intro a
    let qK := (x • (⊤ : Submodule R K)).mkQ
    let l := (a.hom.restrictScalars R).comp qK
    obtain ⟨g, hg⟩ := (ext_one_iff_extend (ModuleCat.of R N) hF).1 h (ModuleCat.ofHom l)
    refine ⟨ModuleCat.ofHom (quotientScalarLift x g.hom), ModuleCat.hom_ext (LinearMap.ext ?_)⟩
    intro v
    obtain ⟨w, rfl⟩ := (x • (⊤ : Submodule R K)).mkQ_surjective v
    exact DFunLike.congr_fun (congrArg (fun t => t.hom) hg) w
  | succ n =>
    apply (ext_succ_iff_kernel (ModuleCat.of A N) hT n).2
    have hp : IsSMulRegular P x := fun a b e => funext fun j => hx (congrFun e j)
    exact ih n (Nat.lt_succ_self n) (ModuleCat.of R K) (hp.submodule K x)
      ((ext_succ_iff_kernel (ModuleCat.of R N) hF n).1 h)

/-- Reducing both arguments by a common regular element preserves positive
Ext vanishing if the two consecutive Ext groups over R vanish. -/
theorem subsingleton_ext_reduce_both {R : Type u} [CommRing R] [IsNoetherianRing R]
    (x : R) (hx : IsSMulRegular R x) (M N : ModuleCat.{u} R) [Module.Finite R M]
    (hm : IsSMulRegular M x) (hn : IsSMulRegular N x) (n : ℕ)
    (h₁ : Subsingleton (Ext M N (n + 1))) (h₂ : Subsingleton (Ext M N (n + 2))) :
    Subsingleton (Ext (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
      (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x N)) (n + 1)) := by
  apply subsingleton_ext_reduce_source x hx _ M hm n
  change Subsingleton (Ext M (N.smulShortComplex x).X₃ (n + 1))
  have hT := hn.smulShortComplex_shortExact
  apply subsingleton_of_forall_eq 0
  intro a
  obtain ⟨b, rfl⟩ := Ext.covariant_sequence_exact₃ M hT a rfl (@Subsingleton.elim (Ext M N (n + 2)) h₂ _ _)
  have hz : b = 0 := @Subsingleton.elim (Ext M (N.smulShortComplex x).X₂ (n + 1)) h₁ _ _
  rw [hz, Ext.zero_comp]

private theorem commutative_of_reduced_kernel {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (x : R) (hx : IsSMulRegular R x) (hxm : x ∈ IsLocalRing.maximalIdeal R)
    (M : ModuleCat.{u} R) [Module.Finite R M] {k : ℕ} (f : (Fin k → R) →ₗ[R] M)
    (hf : Function.Surjective f)
    (H : ∀ [Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x (LinearMap.ker f))],
      CommutativeAuslanderReiten (R ⧸ Ideal.span {x}) (QuotSMulTop x (LinearMap.ker f))) :
    CommutativeAuslanderReiten R M := by
  intro hMR hMM
  let K := ModuleCat.of R (LinearMap.ker f)
  have hp : IsSMulRegular (Fin k → R) x := fun a b e => funext fun j => hx (congrFun e j)
  have hk : IsSMulRegular K x := hp.submodule (LinearMap.ker f) x
  obtain ⟨hKR, hKK⟩ := ext_vanishing_for_syzygy M f hf hMR hMM
  let A := R ⧸ Ideal.span {x}
  let X := ModuleCat.of A (QuotSMulTop x K)
  have hne : Ideal.span {x} ≠ ⊤ := ((Submodule.span_singleton_le_iff_mem _ _).mpr hxm).trans_lt
    (IsLocalRing.maximalIdeal.isMaximal R).lt_top |>.ne
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hne
  let : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let : Module.Finite A X := Module.Finite.of_restrictScalars_finite R A (QuotSMulTop x K)
  have heq : x • (⊤ : Ideal R) = Ideal.span {x} := by simp [← Submodule.ideal_span_singleton_smul]
  let e : QuotSMulTop x R ≃ₗ[A] A := (Submodule.quotEquivOfEq _ _ heq).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective
  have hX : Module.Projective A X := by
    apply H
    · intro i hi
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj X (n + 1)).mapIso e.toModuleIso)
      exact iso.toEquiv.subsingleton_congr.1 (subsingleton_ext_reduce_both x hx K (ModuleCat.of R R)
        hk hx n (hKR _ (by omega)) (hKR _ (by omega)))
    · intro i hi
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      exact subsingleton_ext_reduce_both x hx K K hk hk n (hKK _ (by omega)) (hKK _ (by omega))
  have hfree : Module.Free A X := Module.free_of_flat_of_isLocalRing
  let : Module.FinitePresentation R K := Module.finitePresentation_of_finite R K
  let : Module.Free R K := (Module.free_quotSMulTop_iff_free R K (by
    simpa only [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal] using hxm) hk).mp hfree
  exact projective_of_projective_kernel M f hf (inferInstanceAs (Module.Projective R K)) (hMR 1 (by decide))

/-- If the Auslander–Reiten conjecture holds over the quotient of a local
ring by a regular element of its maximal ideal, it holds over the ring. -/
theorem commutative_of_regular_quotient {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (x : R) (hx : IsSMulRegular R x) (hxm : x ∈ IsLocalRing.maximalIdeal R)
    (H : ∀ (Y : ModuleCat.{u} (R ⧸ Ideal.span {x})) [Module.Finite (R ⧸ Ideal.span {x}) Y],
      CommutativeAuslanderReiten (R ⧸ Ideal.span {x}) Y)
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  apply commutative_of_reduced_kernel x hx hxm M f hf
  intro _
  exact H (ModuleCat.of _ (QuotSMulTop x (LinearMap.ker f)))

/-- A regular element whose principal ideal contains the square of the maximal
ideal suffices for the conjecture for all finite modules over the local ring. -/
theorem commutative_of_maximalIdeal_sq_le_regular_principal {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (x : R) (hx : IsSMulRegular R x)
    (hxm : x ∈ IsLocalRing.maximalIdeal R) (hsq : IsLocalRing.maximalIdeal R ^ 2 ≤ Ideal.span {x})
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  let I := Ideal.span {x}
  let A := R ⧸ I
  let q := Ideal.Quotient.mk I
  have hI : I ≠ ⊤ := ((Submodule.span_singleton_le_iff_mem _ _).mpr hxm).trans_lt
    (IsLocalRing.maximalIdeal.isMaximal R).lt_top |>.ne
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI
  let : IsLocalRing A := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hmap : (IsLocalRing.maximalIdeal R).map q = IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.maximalIdeal_comap q, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  have hzero : IsLocalRing.maximalIdeal A ^ 2 = ⊥ := by
    rw [← hmap, ← Ideal.map_pow]
    apply le_bot_iff.mp
    apply Ideal.map_le_iff_le_comap.mpr
    exact hsq.trans (fun r hr => show q r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  exact commutative_of_regular_quotient x hx hxm (fun Y _ => commutative_of_maximalIdeal_sq_zero hzero Y) M

/-- A module free away from the closed point stays so after reduction modulo
an element. This part does not require the element to be regular. -/
theorem FreeOnPuncturedSpectrum.quotSMulTop {R M : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (h : FreeOnPuncturedSpectrum R M) (x : R)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    FreeOnPuncturedSpectrum (R ⧸ Ideal.span {x}) (QuotSMulTop x M) := by
  let A := R ⧸ Ideal.span {x}
  let f := Ideal.Quotient.mk (Ideal.span {x})
  let : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  let e := (QuotSMulTop.equivQuotTensor x M).extendScalarsOfSurjective (S := A) Ideal.Quotient.mk_surjective
  intro q hq
  rw [Module.freeLocus_congr e]
  apply Module.comap_freeLocus_le
  apply h
  intro he
  apply hq
  apply Ideal.comap_injective_of_surjective f Ideal.Quotient.mk_surjective
  exact he.trans (IsLocalRing.maximalIdeal_comap f).symm

/-- The full conjecture is equivalent to the case of reflexive modules free
on the punctured spectrum over local rings of depth zero. The latter condition
is expressed by the absence of a regular element in the maximal ideal.

For the remaining implication, take such a commutative Noetherian local ring R
and a finite reflexive M free at every nonmaximal prime. One must show M is free
if Ext^i_R(M,R) and Ext^i_R(M,M) vanish for all i > 0.

Two literature results delimit this question.
* OpenAI, "An explicit counterexample to the Auslander-Reiten conjecture"
  (2026), Theorem 1.1. Its triangular algebra is noncommutative and its
  radical has nonzero fourth power.
  https://www.emergentmind.com/openai-math-explorer/papers/355.pdf?v=adc7f12
* Xiaojin Zhang and Panyue Zhou, "The Auslander-Reiten Conjecture for
  Igusa-Todorov Algebras", arXiv:2609.14453v3 (2026), Theorems I-III and
  Corollary 4.4. https://arxiv.org/html/2609.14453v3
  For an Igusa-Todorov Artin algebra with witness V, let t count the distinct
  nonprojective indecomposable summands of V up to isomorphism. Vanishing
  against the ring is required in all positive degrees, and vanishing against
  the module itself in degrees 1 through 2t+1 suffices for projectivity.
  This covers representation dimension at most three. It also covers radical
  J with J^(2d+1) = 0 and A/J^d of finite representation type for some d >= 1.

In particular, a commutative Noetherian local ring with maximal ideal m
satisfying m^3 = 0 is Artinian and is covered by Corollary 4.4. Combining
the corollary with the regular-quotient theorem above also gives freeness
under the Ext hypotheses if m^3 is contained in (x) for a regular x in m,
since the maximal ideal of R/(x) then has cube zero. The cited results are
used here to describe the scope of the reduction. A counterexample in the
reduced class would have to lie outside the known positive cases. In
particular, depth zero alone allows rings of positive Krull dimension. -/
theorem commutative_iff_depth_zero_reflexive_punctured :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      (∀ x ∈ IsLocalRing.maximalIdeal R, ¬ IsSMulRegular R x) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M],
        FreeOnPuncturedSpectrum R M → CommutativeAuslanderReiten R M) := by
  constructor
  · intro H R _ _ _ _ M _ _ _
    exact H R M
  · intro H
    apply commutative_iff_reflexive_free_on_puncturedSpectrum.2
    intro R _ _ _ M _ _ _ _ hpun hMR hMM
    have aux (I : Ideal R) : ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
        (π : R →+* A), Function.Surjective π → RingHom.ker π = I →
        ∀ (X : ModuleCat.{u} A) [Module.Finite A X], FreeOnPuncturedSpectrum A X →
          CommutativeAuslanderReiten A X := by
      have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
        isNoetherian_iff.mp (inferInstance : IsNoetherian R R)
      induction I using wf.induction with
      | h I ih =>
        intro A _ _ _ π hπ hker X _ hX
        obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' A X
        let K := ModuleCat.of A (LinearMap.ker f)
        have hK : FreeOnPuncturedSpectrum A K := fun q hq => freeLocus_subset_kernel X f hf (hX q hq)
        by_cases hr : ∃ x ∈ IsLocalRing.maximalIdeal A, IsSMulRegular A x
        · obtain ⟨x, hxm, hx⟩ := hr
          let J := Ideal.span {x}
          let q := Ideal.Quotient.mk J
          have hJ : J ≠ ⊤ := ((Submodule.span_singleton_le_iff_mem _ _).mpr hxm).trans_lt
            (IsLocalRing.maximalIdeal.isMaximal A).lt_top |>.ne
          let : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
          let : IsLocalRing (A ⧸ J) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
          have hlt : I < RingHom.ker (q.comp π) := by
            rw [← hker]
            refine lt_of_le_of_ne (fun a ha => show q (π a) = 0 by rw [RingHom.mem_ker.mp ha, map_zero]) ?_
            intro eq
            obtain ⟨a, ha⟩ := hπ x
            have hm : a ∈ RingHom.ker (q.comp π) := by
              change q (π a) = 0
              exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha ▸ Ideal.subset_span (Set.mem_singleton x))
            have zero : x = 0 := ha ▸ RingHom.mem_ker.mp (eq.symm ▸ hm)
            exact one_ne_zero (hx (show x • (1 : A) = x • (0 : A) by simp [zero]))
          apply commutative_of_reduced_kernel x hx hxm X f hf
          intro _
          exact ih _ hlt (A ⧸ J) (q.comp π) (Ideal.Quotient.mk_surjective.comp hπ) rfl
            (ModuleCat.of _ (QuotSMulTop x K)) (hK.quotSMulTop x)
        · intro hXR hXX
          obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' A K
          let L := ModuleCat.of A (LinearMap.ker g)
          have hL : FreeOnPuncturedSpectrum A L := fun q hq => freeLocus_subset_kernel K g hg (hK q hq)
          let : Module.IsReflexive A L := second_syzygy_isReflexive_of_ext_two X f hf g hg (hXR 2 (by decide))
          obtain ⟨hKR, hKK⟩ := ext_vanishing_for_syzygy X f hf hXR hXX
          obtain ⟨hLR, hLL⟩ := ext_vanishing_for_syzygy K g hg hKR hKK
          have hLp := H A (fun x hxm hx => hr ⟨x, hxm, hx⟩) L hL hLR hLL
          have hKp := projective_of_projective_kernel K g hg hLp (hKR 1 (by decide))
          exact projective_of_projective_kernel X f hf hKp (hXR 1 (by decide))
    let : Module.Projective R M := aux _ R (RingHom.id R) Function.surjective_id rfl
      (ModuleCat.of R M) hpun hMR hMM
    exact Module.free_of_flat_of_isLocalRing

end AuslanderReitenSyzygy

-- Reduction of the commutative Noetherian Auslander-Reiten conjecture.
-- Credit: @Yuta-Sakagami
namespace OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1

open CategoryTheory CategoryTheory.Abelian

universe u

/-- Solved locally in Lean. Any finite counterexample gives a depth-zero local
counterexample on a finite reflexive module free away from the closed point.
This step combines localization, two syzygies and descent modulo regular elements. -/
def H1 : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
    (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
    ¬ Module.Projective R M →
    ∃ (A : CommRingCat.{u}) (loc : IsLocalRing A) (X : ModuleCat.{u} A),
      letI : IsLocalRing A := loc
      IsNoetherianRing A ∧ Module.Finite A X ∧ Module.IsReflexive A X ∧
      (∀ x ∈ IsLocalRing.maximalIdeal A, ¬ IsSMulRegular A x) ∧
      (∀ p : PrimeSpectrum A, p.asIdeal ≠ IsLocalRing.maximalIdeal A → p ∈ Module.freeLocus A X) ∧
      (∀ i > 0, Subsingleton (Ext X (ModuleCat.of A A) i)) ∧
      (∀ i > 0, Subsingleton (Ext X X i)) ∧ ¬ Module.Projective A X

/-- Solved in the literature. Apply Zhang and Zhou, Corollary 4.4, to the
local Artinian ring as an algebra over itself. Its Jacobson radical is its maximal ideal.
X. Zhang and P. Zhou, The Auslander-Reiten Conjecture for Igusa-Todorov Algebras,
arXiv:2609.14453v3 (2026), https://arxiv.org/html/2609.14453v3 -/
def H2 : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (X : ModuleCat.{u} A) [Module.Finite A X],
    IsLocalRing.maximalIdeal A ^ 3 = ⊥ →
    (∀ i > 0, Subsingleton (Ext X (ModuleCat.of A A) i)) →
    (∀ i > 0, Subsingleton (Ext X X i)) → Module.Projective A X

/-- Open in general. At depth zero, test the remaining finite reflexive modules
free on the punctured spectrum, with nonzero cube of the maximal ideal.
Other known positive cases, including complete intersections, can still occur here. -/
def H3 : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (X : ModuleCat.{u} A) [Module.Finite A X] [Module.IsReflexive A X],
    (∀ x ∈ IsLocalRing.maximalIdeal A, ¬ IsSMulRegular A x) →
    (∀ p : PrimeSpectrum A, p.asIdeal ≠ IsLocalRing.maximalIdeal A → p ∈ Module.freeLocus A X) →
    IsLocalRing.maximalIdeal A ^ 3 ≠ ⊥ →
    (∀ i > 0, Subsingleton (Ext X (ModuleCat.of A A) i)) →
    (∀ i > 0, Subsingleton (Ext X X i)) → Module.Projective A X

theorem main : H1.{u} → H2.{u} → H3.{u} →
    type_of% @AuslanderReiten.auslander_reiten.variants.commutative.{u} := by
  intro normalize cubeZero remaining R _ _ M _ _ _ hMR hMM
  by_contra hM
  obtain ⟨A, loc, X, hNoeth, hFin, hRefl, depth, punctured, hXA, hXX, hX⟩ :=
    normalize R M hMR hMM hM
  letI : IsLocalRing A := loc
  letI : IsNoetherianRing A := hNoeth
  letI : Module.Finite A X := hFin
  letI : Module.IsReflexive A X := hRefl
  apply hX
  by_cases h : IsLocalRing.maximalIdeal A ^ 3 = ⊥
  · exact cubeZero A X h hXA hXX
  · exact remaining A X depth punctured h hXA hXX


end OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1

theorem OMA.normalization_proved : OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.H1 := by
  intro R _ _ M _ _ _ hMR hMM hM
  by_contra noWitness
  apply hM
  apply (AuslanderReitenSyzygy.commutative_iff_depth_zero_reflexive_punctured.mpr ?_) R M hMR hMM
  intro A _ _ _ depth X _ _ punctured hXA hXX
  by_contra hX
  exact noWitness ⟨CommRingCat.of A, inferInstance, X, inferInstance, inferInstance, inferInstance,
    depth, punctured, hXA, hXX, hX⟩

universe v
example : _root_.OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.H1.{v} → _root_.OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.H2.{v} → _root_.OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.H3.{v} → type_of% @_root_.AuslanderReiten.auslander_reiten.variants.commutative.{v} := _root_.OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.main.{v}
#print axioms OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.main
#print axioms OMA.normalization_proved
