import FormalConjectures.Paper.AuslanderReiten
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Pure
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.Free
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Regular.LinearMap
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.Finite

/-!
# Partial results on the commutative Auslander–Reiten conjecture

Target: AuslanderReiten.auslander_reiten.variants.commutative in
FormalConjectures.Paper.AuslanderReiten. For a finite module M over a commutative
Noetherian ring R, the question asks whether vanishing of Ext^i(M,R) and Ext^i(M,M)
for every i > 0 forces M to be projective. The unrestricted implication remains open.

## Executable editions in this one file

Run `lake env lean CommutativeARC-FiberProducts.lean` in the Left to Solve FormalConjectures
environment (Lean/mathlib v4.33.1) to check the official target equivalences and
the hypersurface, fiber-product, mixed Ext and Burch-submodule arguments.

The final block is the cumulative mathlib v4.36.0 edition. It contains the definitions,
proofs and bibliographic notes from RegularDimension, Basic and Try, the earlier
depth-zero reduction, and the two worked examples. To check the complete project
development independently, copy the lines strictly between the two delimiter lines
containing BEGIN-CUMULATIVE-LEAN-4.36 and END-CUMULATIVE-LEAN-4.36 into All.lean.
Run `lake env lean All.lean` in a mathlib v4.36.0 project.
Both editions include their project-specific prerequisites in dependency order.


## New results and how to locate them

The unqualified target is still open. The pinned edition directly executes
the local fiber-product ARC proof (`commutative_of_decomposable_maximalIdeal`),
the generalized bound, the two-degree Burch submodule and quotient tests,
the one-degree maximal-ideal test and the mixed-Ext implication. Its namespace
for these results is `ARCReducing`. In the complete 4.36 edition the namespace
is `MyFirstLean.AuslanderReiten`. The two editions use their own mathlib APIs.

The complete edition also proves `commutative_iff_complete_self_mod_square_test`.
This equivalence states which complete depth-zero candidates remain and
reduces the missing implication to two consecutive Ext vanishings with fixed
target M/m²M. See `projectiveDimensionLE_of_finite_algebra_decomposable_window`
for descent and `two_mixed_ext_iff_of_decomposable_maximalIdeal` for the mixed
equivalence. The final section proves finite-window tests for thick
subcategories and `generalizedAuslanderReiten_of_thick_residue_syzygies`.
The generation hypothesis in that theorem remains an explicit input.
For the fixed quotient T=M/m²M, `projective_iff_three_layer_boundaries`
identifies the exact outstanding test: for the sequence 0 → mT → T → T/mT → 0,
three consecutive boundary maps must be surjective, bijective and injective.
`betti_equality_of_two_short_target_ext` records the necessary equality of
the layer-weighted Betti numbers. Strict log-concavity in degree n+1 forces
nonzero Ext against the fixed quotient in that degree
(`nontrivial_ext_self_mod_square_of_betti_peak`). The pinned theorem
`official_iff_local_maximalIdeal_ext` connects the one-degree maximal-ideal
test directly to the exact upstream declaration.

Bibliographic entries are at the declarations where each result is used.
Nasseh–Sather-Wagstaff (arXiv:1603.05711) and Nasseh–Takahashi
(arXiv:1704.00719) treat local fiber products. Dey–Kobayashi
(arXiv:2201.01023, Propositions 3.15 and 3.16) treat Burch submodules.
Dao–Kobayashi–Takahashi (arXiv:1905.02310, Proposition 7.6) give the
residue-field syzygy generation input for Burch local rings.

## How to follow the proofs

Search for the following declarations in order. All project-specific prerequisites,
including the regular-local dimension induction, are proved in this file.

* `CommutativeAuslanderReiten` states the target for a fixed ring and module.
  `commutative_iff_local_free` relates the global problem to freeness over local rings.
* `general_iff_local_residue_field_vanishing` reduces the conjecture to vanishing in
  some positive degree with residue-field coefficients.
* `IsFiniteFreeSyzygy` records successive kernels of finite free covers.
  `IsReducingSequence` records short exact sequences between finite direct sums of
  a module and of one of its syzygies.
* `projective_iff_ext_of_reducing_sequence` and `projectiveDimensionLE_of_reducing_syzygy`
  give the finite Ext tests. `general_iff_exists_reducing_syzygy` proves the equivalence
  with the remaining local existence statement.
* `exists_hypersurface_factorization_of_presentation` constructs the matrix factorization.
  `reducingSequence_of_exact_pair` turns the resulting exact pair into a one-step reduction.
* `exists_reducing_syzygy_of_hypersurface_ambient_dimension` produces that reduction on
  a c-th syzygy over Q/(x) if x is regular and pd over Q is at most c+1.
  `exists_reducing_syzygy_of_regular_hypersurface` gives such a witness for every finite
  module when Q is regular Noetherian.

References for the two constructions: D. Eisenbud, *Homological algebra on a complete
intersection, with an application to group representations* (1980),
https://doi.org/10.1090/S0002-9947-1980-0570778-7 and T. Araya, N. Hiramatsu and
R. Takahashi, *Homological properties and finiteness of reducing invariants*,
https://arxiv.org/abs/2604.12205 . Other literature and adaptation credits accompany
the relevant lemmas below.
-/

/- Checked partial results for the commutative Auslander–Reiten conjecture.
January 2025 math.CT sources and points of contact:
* Jaklitsch–Yadav, Section 3 (Frobenius adjunctions), https://arxiv.org/html/2501.16978v3
* Gómez (joint detection), https://arxiv.org/html/2501.12711v2
* Sazeedeh, Section 2 (filtrations and support), https://arxiv.org/html/2501.02659v2
* Breaz–Rafiliu, Section 3 (products and retracts), https://arxiv.org/html/2501.08993v2
* He, Definition 3.1 and Lemma 4.5 (quasi-projectives), https://arxiv.org/html/2501.07140v1
The quadratic multiplication was motivated by Espinoza–Im–Khovanov, Section 2,
https://arxiv.org/html/2502.04502v2. For the classical projective-dimension bound
over a regular local base, see https://stacks.math.columbia.edu/tag/065U .
All implications for ordinary module Ext in this file have Lean proofs. -/

namespace ARCJanuary2025
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u

def CommutativeAuslanderReiten (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] : Prop :=
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
  Module.Projective R M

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
    have section_id : CategoryStruct.comp (Ext.homEquiv₀ s) S.g = 𝟙 S.X₃ := by
      apply (Ext.mk₀_bijective _ _).injective
      simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hs
    let retract : Retract S.X₃ S.X₂ := ⟨Ext.homEquiv₀ s, S.g, section_id⟩
    let : Projective S.X₃ := retract.projective
    exact S.X₃.projective_of_module_projective

def summandsOfFiniteSums {R : Type u} [Ring R] (Y : ModuleCat.{u} R) :
    ObjectProperty (ModuleCat.{u} R) :=
  fun K => ∃ n : ℕ, Nonempty (Retract K (biproduct (fun _ : Fin n => Y)))

theorem subsingleton_ext_of_summandsOfFiniteSums {R : Type u} [Ring R]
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

theorem subsingleton_ext_iff_of_shortExact_target {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ)
    (h₀ : Subsingleton (Ext M S.X₂ i)) (h₁ : Subsingleton (Ext M S.X₂ (i + 1))) :
    Subsingleton (Ext M S.X₁ (i + 1)) ↔ Subsingleton (Ext M S.X₃ i) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ M hS x rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ M hS x (Subsingleton.elim _ _) rfl
    rw [Subsingleton.elim y 0, Ext.zero_comp]

theorem subsingleton_ext_kernel_succ_iff_of_two_degrees {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) {i : ℕ}
    (h₀ : Subsingleton (Ext M (ModuleCat.of R R) i))
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) (i + 1)))
    {n : ℕ} (f : (Fin n → R) →ₗ[R] N) (hf : Function.Surjective f) :
    Subsingleton (Ext M (ModuleCat.of R (LinearMap.ker f)) (i + 1)) ↔
      Subsingleton (Ext M N i) :=
  subsingleton_ext_iff_of_shortExact_target M (LinearMap.shortExact_shortComplexKer hf) i
    (subsingleton_ext_fin_power M h₀ n) (subsingleton_ext_fin_power M h₁ n)

private theorem subsingleton_ext_iso_iff {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) {Y Z : ModuleCat.{u} R} (e : Y ≅ Z) (i : ℕ) :
    Subsingleton (Ext M Y i) ↔ Subsingleton (Ext M Z i) :=
  ((forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e)).toEquiv.subsingleton_congr

open IsLocalRing TensorProduct

theorem ext_one_iff_extend {R : Type u} [Ring R] (N : ModuleCat.{u} R)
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

theorem subsingleton_ext_iff_of_shortExact_source {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) (i : ℕ)
    (h₀ : Subsingleton (Ext T.X₂ N i)) (h₁ : Subsingleton (Ext T.X₂ N (i + 1))) :
    Subsingleton (Ext T.X₃ N (i + 1)) ↔ Subsingleton (Ext T.X₁ N i) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N x (add_comm 1 i)
      (Subsingleton.elim _ _)
    rw [Subsingleton.elim v 0, Ext.comp_zero]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Subsingleton.elim _ _)
      (add_comm 1 i)
    rw [Subsingleton.elim v 0, Ext.comp_zero]

theorem ext_succ_iff_kernel {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] (n : ℕ) :
    Subsingleton (Ext T.X₃ N (n + 2)) ↔ Subsingleton (Ext T.X₁ N (n + 1)) :=
  subsingleton_ext_iff_of_shortExact_source N hT (n + 1)
    (Ext.subsingleton_of_projective _ _ n) (Ext.subsingleton_of_projective _ _ (n + 1))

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

private theorem subsingleton_ext_ring_localized {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Submonoid R) (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (h : Subsingleton (Ext M (ModuleCat.of R R) (n + 1))) :
    Subsingleton (Ext (M.localizedModule S) (ModuleCat.of (Localization S) (Localization S)) (n + 1)) := by
  let A := ModuleCat.of R R
  let : IsLocalizedModule S (A.localizedModuleMkLinearMap S) := ModuleCat.localizedModule_isLocalizedModule _ _
  let e := (LinearEquiv.extendScalarsOfIsLocalization S (Localization S) (IsLocalizedModule.linearEquiv S
    (A.localizedModuleMkLinearMap S) (Algebra.linearMap R (Localization S)))).toModuleIso
  exact (subsingleton_ext_iso_iff _ e _).1 (subsingleton_ext_localized S M A n h)

theorem projective_of_projective_kernel {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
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

private theorem subsingleton_of_group_retract {G H : AddCommGrpCat.{u}} (t : Retract G H)
    (h : Subsingleton H) : Subsingleton G := by
  have inv (z : G) : t.r (t.i z) = z := ConcreteCategory.congr_hom t.retract z
  exact ⟨fun x y => (inv x).symm.trans
    ((congrArg (fun z => t.r z) (@Subsingleton.elim H h (t.i x) (t.i y))).trans (inv y))⟩

theorem subsingleton_self_ext_of_retract {A : Type u} [Ring A] {X M : ModuleCat.{u} A}
    (r : Retract X M) (n : ℕ) (h : Subsingleton (Ext M M n)) : Subsingleton (Ext X X n) := by
  let a := r.op.map (extFunctor (C := ModuleCat.{u} A) n ⋙ (evaluation _ _).obj X)
  let b := r.map (extFunctorObj M n)
  exact subsingleton_of_group_retract (a.trans b) h

open scoped Pointwise

theorem projective_iff_self_ext_two_of_exact_pair {R : Type u} [Ring R]
    {F G : Type u} [AddCommGroup F] [AddCommGroup G] [Module R F] [Module R G]
    [Module.Projective R F] [Module.Projective R G] (f : F →ₗ[R] G) (g : G →ₗ[R] F)
    (hfg : Function.Exact f g) (hgf : Function.Exact g f) :
    let M := ModuleCat.of R (G ⧸ LinearMap.range f)
    Module.Projective R M ↔ Subsingleton (Ext M M 2) := by
  let K := LinearMap.range f
  let M := ModuleCat.of R (G ⧸ K)
  let i := K.liftQ g hfg.linearMap_ker_eq.ge
  have hi : Function.Injective i := LinearMap.ker_eq_bot.mp
    (K.ker_liftQ_eq_bot g _ hfg.linearMap_ker_eq.le)
  have hex : Function.Exact i f.rangeRestrict := by
    intro y
    change f.rangeRestrict y = 0 ↔ ∃ z, i z = y
    rw [Subtype.ext_iff]
    change f y = 0 ↔ ∃ z, i z = y
    rw [hgf y]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨K.mkQ v, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨v, rfl⟩ := K.mkQ_surjective z
      exact ⟨v, rfl⟩
  let T := ModuleCat.shortComplexOfCompEqZero i f.rangeRestrict hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex hi f.surjective_rangeRestrict
  have hq := LinearMap.exact_subtype_mkQ K
  let S := ModuleCat.shortComplexOfCompEqZero K.subtype K.mkQ hq.linearMap_comp_eq_zero
  have hS := ModuleCat.shortComplex_shortExact S hq K.injective_subtype K.mkQ_surjective
  constructor
  · intro hp
    let : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M M 1
  · intro h
    have h₁ := (ext_succ_iff_kernel M hS 0).1 h
    obtain ⟨r, hr⟩ := (ext_one_iff_extend M hT).1 h₁ (𝟙 M)
    let s : Retract M (ModuleCat.of R F) := ⟨ModuleCat.ofHom i, r, hr⟩
    let : Projective M := s.projective
    exact M.projective_of_module_projective

theorem projective_iff_ext_vanishing_of_projectiveDimensionLE {R : Type u}
    [CommRing R] [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (d : ℕ) (hd : HasProjectiveDimensionLE M d) :
    Module.Projective R M ↔ ∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of R R) i) := by
  constructor
  · intro hp i hi _
    have : Projective M := M.projective_of_categoryTheory_projective
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact Ext.subsingleton_of_projective _ _ n
  · induction d generalizing M with
    | zero =>
      intro _
      have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).2 hd
      exact M.projective_of_module_projective
    | succ d ih =>
      intro h
      obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
      let K := ModuleCat.of R (LinearMap.ker f)
      have hT := LinearMap.shortExact_shortComplexKer hf
      have hK : HasProjectiveDimensionLE K d := (hT.hasProjectiveDimensionLT_X₃_iff d inferInstance).1 hd
      apply projective_of_projective_kernel M f hf _ (h 1 (by decide) (by omega))
      apply ih K hK
      intro i hi hi'
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      exact (ext_succ_iff_kernel (ModuleCat.of R R) hT n).1 (h (n + 2) (by omega) (by omega))

theorem subsingleton_ext_of_prime_quotients_in_support {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (i : ℕ)
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : ∀ p ∈ Module.support R N, Subsingleton (Ext M (ModuleCat.of R (R ⧸ p.asIdeal)) i)) :
    Subsingleton (Ext M (ModuleCat.of R N) i) := by
  induction ‹Module.Finite R N› using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    have hz : IsZero (ModuleCat.of R N) := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    let he := (extFunctorObj M i).map_isZero hz
    exact subsingleton_of_forall_eq 0 fun x =>
      ConcreteCategory.congr_hom (he.eq_of_src (𝟙 _) 0) x
  | quotient N p e =>
    apply (subsingleton_ext_iso_iff M e.toModuleIso i).2
    apply h p
    rw [e.support_eq, Module.support_of_algebra, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    exact le_rfl (α := Ideal R)
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    have := h₁ fun p hp => h p (Module.support_subset_of_injective f hf hp)
    have := h₃ fun p hp => h p (Module.support_subset_of_surjective g hg hp)
    let S := ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero
    have hS := ModuleCat.shortComplex_shortExact S hfg hf hg
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ M hS x (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]

theorem subsingleton_ext_of_prime_quotients {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (i : ℕ)
    (h : ∀ p : PrimeSpectrum R, Subsingleton (Ext M (ModuleCat.of R (R ⧸ p.asIdeal)) i))
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Subsingleton (Ext M (ModuleCat.of R N) i) :=
  subsingleton_ext_of_prime_quotients_in_support M i N fun p _ => h p

theorem projectiveDimensionLE_iff_ext_prime_quotients {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔
      ∀ p : PrimeSpectrum R, Subsingleton (Ext M (ModuleCat.of R (R ⧸ p.asIdeal)) (d + 1)) := by
  constructor
  · intro h p
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _
  · induction d generalizing M with
    | zero =>
      intro h
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
      have := subsingleton_ext_of_prime_quotients M 1 h (LinearMap.ker f)
      have hp := (projective_iff_extClass_eq_zero (LinearMap.shortExact_shortComplexKer hf)).2
        (Subsingleton.elim _ _)
      exact (projective_iff_hasProjectiveDimensionLE_zero M).1 M.projective_of_categoryTheory_projective
    | succ d ih =>
      intro h
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
      have hS := LinearMap.shortExact_shortComplexKer hf
      apply (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).2
      apply ih (ModuleCat.of R (LinearMap.ker f))
      intro p
      exact (ext_succ_iff_kernel _ hS d).1 (h p)

private theorem ext_one_iff_surjective_lcomp {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
    [Projective T.X₂] : Subsingleton (Ext T.X₃ N 1) ↔
      Function.Surjective (T.f.hom.lcomp R N) := by
  rw [ext_one_iff_extend N hT]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h (ModuleCat.ofHom a)
    exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩
  · intro h a
    obtain ⟨b, hb⟩ := h a.hom
    exact ⟨ModuleCat.ofHom b, ModuleCat.hom_ext hb⟩

section

variable {R : Type u} [CommRing R]

theorem exists_surjective_right_add_approximation [IsNoetherianRing R]
    (G X : ModuleCat.{u} R) [Module.Finite R G] [Module.Finite R X]
    (s : Retract (ModuleCat.of R R) G) :
    ∃ (k : ℕ) (p : biproduct (fun _ : Fin k => G) ⟶ X), Function.Surjective p ∧
      ∀ (Y : ModuleCat.{u} R), summandsOfFiniteSums G Y → ∀ f : Y ⟶ X,
        ∃ g, CategoryStruct.comp g p = f := by
  classical
  obtain ⟨k, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := G →ₗ[R] X)
  let F := fun _ : Fin k => G
  let p := biproduct.desc (fun i : Fin k => ModuleCat.ofHom (a i))
  have lift (f : G ⟶ X) : ∃ g, CategoryStruct.comp g p = f := by
    let post : (G →ₗ[R] (biproduct F : ModuleCat R)) →ₗ[R] (G →ₗ[R] X) :=
      { toFun := fun g => p.hom.comp g
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp }
    have htop : post.range = ⊤ := by
      apply top_unique
      rw [← ha]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨(biproduct.ι F i).hom, congrArg ModuleCat.Hom.hom (biproduct.ι_desc (f := F) (fun j => ModuleCat.ofHom (a j)) i)⟩
    obtain ⟨g, hg⟩ := LinearMap.range_eq_top.mp htop f.hom
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩
  have liftSummand {Y : ModuleCat.{u} R} (r : Retract Y G) (f : Y ⟶ X) : ∃ g, CategoryStruct.comp g p = f := by
    obtain ⟨v, hv⟩ := lift (CategoryStruct.comp r.r f)
    exact ⟨CategoryStruct.comp r.i v, by simp [Category.assoc, hv]⟩
  refine ⟨k, p, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := liftSummand s (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x))
    refine ⟨v 1, ?_⟩
    exact (ConcreteCategory.congr_hom hv (1 : R)).trans (LinearMap.toSpanSingleton_apply_one R X x)
  · intro Y hY f
    obtain ⟨m, ⟨r⟩⟩ := hY
    let H := fun _ : Fin m => G
    choose g hg using fun i : Fin m => lift (CategoryStruct.comp (biproduct.ι H i) (CategoryStruct.comp r.r f))
    have eq : CategoryStruct.comp (biproduct.desc g) p = CategoryStruct.comp r.r f := by
      apply biproduct.hom_ext'
      intro i
      simpa using hg i
    exact ⟨CategoryStruct.comp r.i (biproduct.desc g), by simp [Category.assoc, eq]⟩

theorem exists_finite_target_with_first_nonzero_ext_of_counterexample [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) (n : ℕ) :
    ∃ X : ModuleCat.{u} R, Module.Finite R X ∧
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) ∧ Nontrivial (Ext M X (n + 1)) := by
  let G := ModuleCat.of R R ⊞ M
  let s : Retract (ModuleCat.of R R) G := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  let t : Retract M G := ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
  have : Module.Finite R G := Module.Finite.of_surjective
    (ModuleCat.biprodIsoProd (ModuleCat.of R R) M).symm.toLinearEquiv.toLinearMap
    (ModuleCat.biprodIsoProd (ModuleCat.of R R) M).symm.toLinearEquiv.surjective
  induction n with
  | zero =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let K := ModuleCat.of R f.ker
    refine ⟨K, inferInstance, by omega, not_subsingleton_iff_nontrivial.mp ?_⟩
    intro h
    exact hnp ((projective_iff_extClass_eq_zero (LinearMap.shortExact_shortComplexKer hf)).2
      (@Subsingleton.elim _ h _ _))
  | succ n ih =>
    obtain ⟨X, hfin, hgap, hnon⟩ := ih
    obtain ⟨k, p, hp, lift⟩ := exists_surjective_right_add_approximation G X s
    let F := fun _ : Fin k => G
    have : Module.Finite R (biproduct F : ModuleCat.{u} R) := Module.Finite.of_surjective
      (ModuleCat.biproductIsoPi F).symm.toLinearEquiv.toLinearMap
      (ModuleCat.biproductIsoPi F).symm.toLinearEquiv.surjective
    let K := ModuleCat.of R p.hom.ker
    have hS := LinearMap.shortExact_shortComplexKer hp
    have middle (j : ℕ) (hj : 0 < j) : Subsingleton (Ext M (biproduct F) j) := by
      have := hR j hj
      have := hM j hj
      have : Subsingleton (Ext M G j) := Ext.addEquivBiprod.injective.subsingleton
      exact (Ext.addEquivBiproduct M (biproduct.isBilimit F) j).injective.subsingleton
    have shift (j : ℕ) (hj : 0 < j) : Subsingleton (Ext M K (j + 1)) ↔ Subsingleton (Ext M X j) :=
      subsingleton_ext_iff_of_shortExact_target M hS j (middle j hj) (middle _ (by omega))
    refine ⟨K, inferInstance, ?_, not_subsingleton_iff_nontrivial.mp
      (fun h => not_subsingleton _ ((shift _ (by omega)).1 h))⟩
    intro i hi hi'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    cases j with
    | succ j => exact (shift _ (by omega)).2 (hgap _ (by omega) (by omega))
    | zero =>
      apply subsingleton_of_forall_eq 0
      intro z
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ M hS z
        (@Subsingleton.elim _ (middle 1 (by decide)) _ _) (zero_add 1)
      have hAdd : summandsOfFiniteSums G M :=
        ⟨1, ⟨t.trans ⟨biproduct.ι (fun _ : Fin 1 => G) 0, biproduct.π _ 0, biproduct.ι_π_self _ 0⟩⟩⟩
      obtain ⟨g, hg⟩ := lift M hAdd (Ext.homEquiv₀ y)
      have hz : (Ext.mk₀ p).comp hS.extClass (zero_add 1) = 0 := hS.comp_extClass
      rw [← Ext.mk₀_homEquiv₀_apply y, ← hg, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
        hz, Ext.comp_zero]

open scoped Pointwise

end

section

variable {R : Type u} [CommRing R]

theorem exists_full_support_target_with_first_nonzero_ext [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) (n : ℕ) :
    ∃ X : ModuleCat.{u} R, Module.Finite R X ∧ Module.support R X = Set.univ ∧
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) ∧ Nontrivial (Ext M X (n + 1)) := by
  obtain ⟨Y, hfin, hgap, hnon⟩ :=
    exists_finite_target_with_first_nonzero_ext_of_counterexample M hnp hR hM n
  let A := ModuleCat.of R R
  let X := A ⊞ Y
  have finiteX : Module.Finite R X := Module.Finite.of_surjective
    (ModuleCat.biprodIsoProd A Y).symm.toLinearEquiv.toLinearMap
    (ModuleCat.biprodIsoProd A Y).symm.toLinearEquiv.surjective
  have hann : Module.annihilator R X = ⊥ := by
    apply le_bot_iff.mp
    intro r hr
    let i : A ⟶ X := biprod.inl
    let p : X ⟶ A := biprod.fst
    have eq : ∀ a : R, p (i a) = a := fun a => ConcreteCategory.congr_hom (biprod.inl_fst (X := A) (Y := Y)) a
    have hz := congrArg p (Module.mem_annihilator.mp hr (i (1 : R)))
    change r = 0
    simpa only [map_smul, map_zero, eq, smul_eq_mul, mul_one] using hz
  refine ⟨X, finiteX, by rw [Module.support_eq_zeroLocus, hann, PrimeSpectrum.zeroLocus_bot], ?_, ?_⟩
  · intro i hi hb
    have := hR i hi
    have := hgap i hi hb
    exact Ext.addEquivBiprod.injective.subsingleton
  · apply not_subsingleton_iff_nontrivial.mp
    intro h
    have : Subsingleton (Ext M A (n + 1) × Ext M Y (n + 1)) :=
      Ext.addEquivBiprod.surjective.subsingleton
    let p : Ext M A (n + 1) × Ext M Y (n + 1) → Ext M Y (n + 1) := Prod.snd
    have surj : Function.Surjective p := Prod.snd_surjective
    exact (not_subsingleton_iff_nontrivial.mpr hnon) surj.subsingleton

end

section

variable {R : Type u} [CommRing R]

theorem subsingleton_ext_of_finite_target_finite_pd [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (X : ModuleCat.{u} R) [Module.Finite R X] (d : ℕ) (hd : HasProjectiveDimensionLE X d)
    (j : ℕ) (hj : 0 < j) : Subsingleton (Ext M X j) := by
  induction d generalizing X j with
  | zero =>
    have : Projective X := (projective_iff_hasProjectiveDimensionLE_zero X).2 hd
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R X
    let T := f.shortComplexKer
    have : Epi T.g := (LinearMap.shortExact_shortComplexKer hf).epi_g
    let s : Retract X T.X₂ :=
      ⟨Projective.factorThru (𝟙 X) T.g, T.g, Projective.factorThru_comp (𝟙 X) T.g⟩
    let F := fun _ : Fin k => ModuleCat.of R R
    have e := ModuleCat.biproductIsoPi F
    apply subsingleton_ext_of_summandsOfFiniteSums M (Y := ModuleCat.of R R) _ j (hR j hj)
    exact ⟨k, ⟨s.trans ⟨e.inv, e.hom, e.inv_hom_id⟩⟩⟩
  | succ d ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R X
    let K := ModuleCat.of R f.ker
    have hK : HasProjectiveDimensionLE K d :=
      ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff d inferInstance).1 hd
    exact (subsingleton_ext_kernel_succ_iff_of_two_degrees M X (hR j hj) (hR _ (by omega)) f hf).1
      (ih K hK (j + 1) (by omega))

theorem exists_full_support_infinite_pd_target_with_ext_gap [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) (n : ℕ) :
    ∃ X : ModuleCat.{u} R, Module.Finite R X ∧ Module.support R X = Set.univ ∧
      (∀ d, ¬ HasProjectiveDimensionLE X d) ∧
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) ∧ Nontrivial (Ext M X (n + 1)) := by
  obtain ⟨X, hfin, hsupp, hgap, hnon⟩ :=
    exists_full_support_target_with_first_nonzero_ext M hnp hR hM n
  exact ⟨X, hfin, hsupp, fun d hd => (not_subsingleton_iff_nontrivial.mpr hnon)
    (subsingleton_ext_of_finite_target_finite_pd M hR X d hd _ (by omega)), hgap, hnon⟩

end

section

variable {R : Type u} [Ring R] {F G : Type u} [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

noncomputable def ext_addEquiv_succ_cokernel_of_exact (f : F →ₗ[R] G) (g : G →ₗ[R] F)
    (h : Function.Exact g f) [Module.Projective R G] (N : ModuleCat.{u} R) (n : ℕ) :
    Ext (ModuleCat.of R (F ⧸ g.range)) N (n + 1) ≃+
      Ext (ModuleCat.of R (G ⧸ f.range)) N (n + 2) := by
  let e := (Submodule.quotEquivOfEq g.range f.ker h.linearMap_ker_eq.symm).trans f.quotKerEquivRange
  let i := f.range.subtype.comp e.toLinearMap
  have hex : Function.Exact i f.range.mkQ := by
    intro v
    change f.range.mkQ v = 0 ↔ ∃ z, i z = v
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hv => ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩,
      fun ⟨z, hz⟩ => hz ▸ (e z).property⟩
  let T := ModuleCat.shortComplexOfCompEqZero i f.range.mkQ hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex
    (f.range.injective_subtype.comp e.injective) f.range.mkQ_surjective
  have : Projective T.X₂ := (ModuleCat.of R G).projective_of_categoryTheory_projective
  exact AddEquiv.ofBijective (hT.extClass.precomp N (add_comm 1 (n + 1))) ⟨by
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N z (add_comm 1 (n + 1)) hz
    rw [Ext.eq_zero_of_projective v, Ext.comp_zero], by
    intro z
    exact Ext.contravariant_sequence_exact₃ hT N z (Ext.eq_zero_of_projective _) (add_comm 1 (n + 1))⟩

noncomputable def ext_addEquiv_two_periodic_cokernel [Module.Projective R F] [Module.Projective R G]
    (f : F →ₗ[R] G) (g : G →ₗ[R] F) (hfg : Function.Exact f g) (hgf : Function.Exact g f)
    (N : ModuleCat.{u} R) (n : ℕ) :
    let M := ModuleCat.of R (G ⧸ f.range)
    Ext M N (n + 1) ≃+ Ext M N (n + 3) :=
  (ext_addEquiv_succ_cokernel_of_exact g f hfg N n).trans (ext_addEquiv_succ_cokernel_of_exact f g hgf N (n + 1))

theorem projective_iff_even_self_ext_of_exact_pair [Module.Projective R F] [Module.Projective R G]
    (f : F →ₗ[R] G) (g : G →ₗ[R] F) (hfg : Function.Exact f g) (hgf : Function.Exact g f) (n : ℕ) :
    let M := ModuleCat.of R (G ⧸ f.range)
    Module.Projective R M ↔ Subsingleton (Ext M M (2 * (n + 1))) := by
  let M := ModuleCat.of R (G ⧸ f.range)
  induction n with
  | zero => exact projective_iff_self_ext_two_of_exact_pair f g hfg hgf
  | succ n ih =>
    have e := ext_addEquiv_two_periodic_cokernel f g hfg hgf M (2 * n + 1)
    exact ih.trans e.toEquiv.subsingleton_congr

end

section

variable {R : Type u} [CommRing R]

noncomputable def extOne_addEquiv_cokernel_lcomp (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] :
    Ext T.X₃ N 1 ≃+ ((T.X₁ →ₗ[R] N) ⧸ (T.f.hom.lcomp R N).range) := by
  let δ : (T.X₁ →ₗ[R] N) →+ Ext T.X₃ N 1 :=
    (hT.extClass.precomp N (add_zero 1)).comp
      ((ModuleCat.homAddEquiv.symm.trans Ext.addEquiv₀.symm).toAddMonoidHom)
  have onto : Function.Surjective δ := by
    intro z
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₃ hT N z (Ext.eq_zero_of_projective _) (add_zero 1)
    refine ⟨(Ext.homEquiv₀ v).hom, ?_⟩
    change hT.extClass.comp (Ext.mk₀ (Ext.homEquiv₀ v)) (add_zero 1) = z
    rwa [Ext.mk₀_homEquiv₀_apply]
  have ker : δ.ker = (T.f.hom.lcomp R N).range.toAddSubgroup := by
    ext a
    change hT.extClass.comp (Ext.mk₀ (ModuleCat.ofHom a)) (add_zero 1) = 0 ↔ ∃ b, (T.f.hom.lcomp R N) b = a
    constructor
    · intro ha
      obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hT N (Ext.mk₀ (ModuleCat.ofHom a))
        (add_zero 1) ha
      have eq : CategoryStruct.comp T.f (Ext.homEquiv₀ v) = ModuleCat.ofHom a :=
        (Ext.mk₀_bijective _ _).injective (by
          simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv)
      exact ⟨(Ext.homEquiv₀ v).hom, congrArg ModuleCat.Hom.hom eq⟩
    · rintro ⟨b, rfl⟩
      change hT.extClass.comp (Ext.mk₀ (CategoryStruct.comp T.f (ModuleCat.ofHom b))) (add_zero 1) = 0
      rw [← Ext.mk₀_comp_mk₀]
      exact hT.extClass_comp_assoc _
  exact (QuotientAddGroup.quotientKerEquivOfSurjective δ onto).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq ker)

private theorem localized_lcomp_surjective_iff (S : Submonoid R) {K P : ModuleCat.{u} R}
    [Module.FinitePresentation R K] [Module.FinitePresentation R P] (f : K ⟶ P) (N : ModuleCat.{u} R) :
    Function.Surjective ((ModuleCat.localizedModuleMap S f).hom.lcomp (Localization S) (N.localizedModule S)) ↔
      Subsingleton (LocalizedModule S ((K →ₗ[R] N) ⧸ (f.hom.lcomp R N).range)) := by
  let H (X : ModuleCat.{u} R) := IsLocalizedModule.mapExtendScalars S (X.localizedModuleMkLinearMap S)
    (N.localizedModuleMkLinearMap S) (Localization S)
  let F := ModuleCat.localizedModuleFunctor S
  have eq : ((F.map f).hom.lcomp (Localization S) (N.localizedModule S)).restrictScalars R =
      IsLocalizedModule.map S (H P) (H K) (f.hom.lcomp R N) := by
    apply IsLocalizedModule.ext S (H P) (IsLocalizedModule.map_units (H K))
    apply LinearMap.ext
    intro a
    change (CategoryStruct.comp (F.map f) (F.map (ModuleCat.ofHom a))).hom = _
    rw [← F.map_comp]
    exact (IsLocalizedModule.map_apply S (H P) (H K) (f.hom.lcomp R N) a).symm
  change Function.Surjective (((F.map f).hom.lcomp (Localization S) (N.localizedModule S)).restrictScalars R) ↔ _
  rw [eq]
  exact (IsLocalizedModule.map_surjective_iff_localizedModuleMap_surjective (S := S) (H P) (H K)).trans
    ((f.hom.lcomp R N).localizedMap_surjective_iff_subsingleton_localized_coker S)

theorem exists_finite_module_detecting_localized_ext [IsNoetherianRing R]
    (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N] (n : ℕ) :
    ∃ E : ModuleCat.{u} R, Module.Finite R E ∧ Nonempty (Ext M N (n + 1) ≃+ E) ∧
      ∀ S : Submonoid R, Subsingleton (Ext (M.localizedModule S) (N.localizedModule S) (n + 1)) ↔
        Subsingleton (LocalizedModule S E) := by
  induction n generalizing M with
  | zero =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    have : Module.FinitePresentation R T.X₁ := Module.finitePresentation_of_finite R T.X₁
    let E := ModuleCat.of R ((T.X₁ →ₗ[R] N) ⧸ (T.f.hom.lcomp R N).range)
    refine ⟨E, inferInstance, ⟨extOne_addEquiv_cokernel_lcomp N hT⟩, fun S => ?_⟩
    let F := ModuleCat.localizedModuleFunctor.{u} S
    have : Projective (T.map F).X₂ := F.projective_obj _
    exact (ext_one_iff_surjective_lcomp _ (hT.map_of_exact F)).trans (localized_lcomp_surjective_iff S T.f N)
  | succ n ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    obtain ⟨E, hE, ⟨e⟩, hloc⟩ := ih T.X₁
    let δ := hT.extClass.precomp N (add_comm 1 (n + 1))
    have bij : Function.Bijective δ := ⟨by
      apply (injective_iff_map_eq_zero _).2
      intro z hz
      obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N z (add_comm 1 (n + 1)) hz
      rw [Ext.eq_zero_of_projective v, Ext.comp_zero], by
      intro z
      exact Ext.contravariant_sequence_exact₃ hT N z (Ext.eq_zero_of_projective _) (add_comm 1 (n + 1))⟩
    refine ⟨E, hE, ⟨(AddEquiv.ofBijective δ bij).symm.trans e⟩, fun S => ?_⟩
    let F := ModuleCat.localizedModuleFunctor.{u} S
    have : Projective (T.map F).X₂ := F.projective_obj _
    exact (ext_succ_iff_kernel _ (hT.map_of_exact F) n).trans (hloc S)

end

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem exists_finite_ext_one_with_support_nonfree_locus
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ K E : ModuleCat.{u} R, Module.Finite R K ∧ Module.Finite R E ∧
      Nonempty (Ext M K 1 ≃+ E) ∧ Module.support R E = (Module.freeLocus R M)ᶜ ∧
      ∀ p : PrimeSpectrum R, p ∈ Module.freeLocus R M ↔ Subsingleton
        (Ext (M.localizedModule p.asIdeal.primeCompl) (K.localizedModule p.asIdeal.primeCompl) 1) := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let T := f.shortComplexKer
  have hT := LinearMap.shortExact_shortComplexKer hf
  obtain ⟨E, hfin, e, hE⟩ := exists_finite_module_detecting_localized_ext M T.X₁ 0
  have detect (p : PrimeSpectrum R) : p ∈ Module.freeLocus R M ↔ Subsingleton
      (Ext (M.localizedModule p.asIdeal.primeCompl) (T.X₁.localizedModule p.asIdeal.primeCompl) 1) := by
    let S := p.asIdeal.primeCompl
    let F := ModuleCat.localizedModuleFunctor S
    let X := M.localizedModule S
    have : Projective (T.map F).X₂ := F.projective_obj _
    have : Module.Finite (Localization S) X := Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
    rw [Module.mem_freeLocus_of_isLocalization p (Localization S) X (M.localizedModuleMkLinearMap S)]
    constructor
    · intro h
      have : Projective X := X.projective_of_categoryTheory_projective
      exact Ext.subsingleton_of_projective X _ 0
    · intro h
      have : Module.Projective (Localization S) X :=
        (projective_iff_extClass_eq_zero (hT.map_of_exact F)).2 (@Subsingleton.elim _ h _ _)
      exact Module.free_of_flat_of_isLocalRing
  refine ⟨T.X₁, E, inferInstance, hfin, e, ?_, detect⟩
  ext p
  change p ∈ Module.support R E ↔ p ∉ Module.freeLocus R M
  rw [detect p, hE p.asIdeal.primeCompl, ← Module.notMem_support_iff, not_not]

end

section

open scoped TensorProduct

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

theorem exists_exact_pair_of_quadratic_basis
    (x : A) (e : A ≃ₗ[R] R × R) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module R M] [IsScalarTower R A M] :
    let P := A ⊗[R] M
    ∃ f g : P →ₗ[A] P, Function.Exact f g ∧ Function.Exact g f ∧
      Nonempty (ModuleCat.of A (P ⧸ f.range) ≅ M) := by
  let P := A ⊗[R] M
  let i (m : M) : P := 1 ⊗ₜ[R] m
  let j (m : M) : P := x ⊗ₜ[R] m
  let a := (e (x * x)).1
  let b := (e (x * x)).2
  let y := algebraMap R A b - x
  have repr (s : A) : s = (e s).1 • (1 : A) + (e s).2 • x := by
    apply e.injective
    simp [h₁, hx]
  have normal (z : P) : ∃ m n : M, z = i m + j n := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp [i, j]⟩
    | tmul s m =>
      refine ⟨(e s).1 • m, (e s).2 • m, ?_⟩
      conv_lhs => rw [repr s, TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    | add z z' hz hz' =>
      obtain ⟨m, n, rfl⟩ := hz
      obtain ⟨m', n', rfl⟩ := hz'
      exact ⟨m + m', n + n', by simp only [i, j, TensorProduct.tmul_add]; abel⟩
  let snd := (TensorProduct.lid R M).toLinearMap.comp (((LinearMap.snd R R R).comp e.toLinearMap).rTensor M)
  have snd_i (m : M) : snd (i m) = 0 := by simp [snd, i, h₁]
  have snd_j (m : M) : snd (j m) = m := by simp [snd, j, hx]
  let d (w : A) : P →ₗ[A] P := x • LinearMap.id - (Algebra.lsmul R R M w).baseChange A
  have di (w : A) (m : M) : d w (i m) = j m - i (w • m) := by
    change x • ((1 : A) ⊗ₜ[R] m) - (Algebra.lsmul R R M w).baseChange A ((1 : A) ⊗ₜ[R] m) = _
    rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  have inject (w : A) {m : M} (h : d w (i m) = 0) : m = 0 := by
    simpa only [di, map_sub, snd_j, snd_i, sub_zero, map_zero] using congrArg snd h
  have shift (w v : A) (hs : w + v = algebraMap R A b) (hp : w * v = algebraMap R A (-a))
      (m : M) : d w (j m) = d w (i (v • m)) := by
    have sq : x * x = a • (1 : A) + b • x := repr _
    have sum : b • m = w • m + v • m := by rw [← algebraMap_smul A b m, ← hs, add_smul]
    have prod : w • v • m = -(a • m) := by rw [← mul_smul, hp, algebraMap_smul, neg_smul]
    rw [di, prod]
    change x • (x ⊗ₜ[R] m) - (Algebra.lsmul R R M w).baseChange A (x ⊗ₜ[R] m) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, sq, TensorProduct.add_tmul, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul, sum, TensorProduct.tmul_add, LinearMap.baseChange_tmul]
    change _ - (x ⊗ₜ[R] (w • m)) = (x ⊗ₜ[R] (v • m)) - (1 : A) ⊗ₜ[R] (-(a • m))
    rw [TensorProduct.tmul_neg]
    abel
  have sum : x + y = algebraMap R A b := by dsimp [y]; ring
  have prod : x * y = algebraMap R A (-a) := by
    have eq := repr (x * x)
    change x * x = a • (1 : A) + b • x at eq
    simp only [Algebra.smul_def, mul_one] at eq
    dsimp [y]
    rw [map_neg]
    linear_combination -eq
  have formula (w v : A) (hs : w + v = algebraMap R A b) (hp : w * v = algebraMap R A (-a))
      (m n : M) : d w (i m + j n) = d w (i (m + v • n)) := by
    rw [map_add, shift w v hs hp]
    simp only [i, TensorProduct.tmul_add, map_add]
  have exactPair (w v : A) (hs : w + v = algebraMap R A b) (hp : w * v = algebraMap R A (-a)) :
      Function.Exact (d w) (d v) := by
    have hs' : v + w = _ := (add_comm v w).trans hs
    have hp' : v * w = _ := (mul_comm v w).trans hp
    intro z
    obtain ⟨m, n, rfl⟩ := normal z
    change d v (i m + j n) = 0 ↔ ∃ s, d w s = i m + j n
    constructor
    · intro h
      have hm := inject v ((formula v w hs' hp' m n).symm.trans h)
      refine ⟨i n, ?_⟩
      rw [di, eq_neg_of_add_eq_zero_left hm]
      simp only [i, TensorProduct.tmul_neg, sub_eq_add_neg, add_comm]
    · rintro ⟨z, hz⟩
      obtain ⟨c, k, rfl⟩ := normal z
      rw [← hz, formula w v hs hp, di, map_sub, shift v w hs' hp', sub_self]
  let p := (LinearMap.id : M →ₗ[R] M).liftBaseChange A
  have pi (m : M) : p (i m) = m := by simp [p, i]
  have pj (m : M) : p (j m) = x • m := by simp [p, j]
  have he : Function.Exact (d x) p := by
    intro z
    obtain ⟨m, n, rfl⟩ := normal z
    change p (i m + j n) = 0 ↔ ∃ s, d x s = i m + j n
    rw [map_add, pi, pj]
    constructor
    · intro h
      exact ⟨i n, by rw [di, eq_neg_of_add_eq_zero_left h]; simp only [i, TensorProduct.tmul_neg, sub_eq_add_neg, add_comm]⟩
    · rintro ⟨z, hz⟩
      obtain ⟨c, k, rfl⟩ := normal z
      have := congrArg p hz
      simpa only [formula x y sum prod, di, map_sub, pj, pi, sub_self, map_add] using this.symm
  let iso := (Submodule.quotEquivOfEq _ _ he.linearMap_ker_eq.symm).trans
    (p.quotKerEquivOfSurjective (fun m => ⟨i m, pi m⟩))
  exact ⟨d x, d y, exactPair x y sum prod, exactPair y x ((add_comm _ _).trans sum)
    ((mul_comm _ _).trans prod), ⟨iso.toModuleIso⟩⟩

theorem projective_iff_even_self_ext_of_quadratic_basis
    (x : A) (e : A ≃ₗ[R] R × R) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module R M] [IsScalarTower R A M] [Module.Projective R M] (n : ℕ) :
    Module.Projective A M ↔ Subsingleton (Ext M M (2 * (n + 1))) := by
  obtain ⟨f, g, hfg, hgf, ⟨iso⟩⟩ := exists_exact_pair_of_quadratic_basis x e h₁ hx M
  constructor
  · intro h
    have : Projective M := M.projective_of_categoryTheory_projective
    exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · intro h
    have := (projective_iff_even_self_ext_of_exact_pair f g hfg hgf n).2
      (subsingleton_self_ext_of_retract (Retract.ofIso iso) _ h)
    exact Module.Projective.of_equiv' iso.toLinearEquiv

end

section

variable {D A : Type u} [CommRing D] [CommRing A] [Algebra D A]

theorem exists_lift_quadratic_coefficient
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (X : ModuleCat.{u} A) [Module D X] [IsScalarTower D A X] (l : X →ₗ[D] D) :
    ∃ g : X →ₗ[A] A, ∀ m, (e (g m)).2 = l m := by
  let a := (e (x * x)).1
  let b := (e (x * x)).2
  have repr (s : A) : s = (e s).1 • (1 : A) + (e s).2 • x := by apply e.injective; simp [h₁, hx]
  let H : X →ₗ[D] A := e.symm.toLinearMap.comp
    (((l.comp (Algebra.lsmul D D X x)) - b • l).prod l)
  have co (m : X) : e (H m) = (l (x • m) - b * l m, l m) := e.apply_symm_apply _
  have mulx (s : A) : e (x * s) = ((e s).2 * a, (e s).1 + (e s).2 * b) := by
    conv_lhs => rw [repr s, mul_add, mul_smul_comm, mul_one, mul_smul_comm]
    simp [hx, a, b, Prod.ext_iff]
  have comm (m : X) : H (x • m) = x • H m := by
    apply e.injective
    rw [co, smul_eq_mul, mulx, co, ← mul_smul x x m, repr (x * x), add_smul, smul_assoc, smul_assoc, one_smul,
      map_add, map_smul, map_smul]
    ext <;> simp [a, b, smul_eq_mul] <;> ring
  refine ⟨{ __ := H.toAddHom
            map_smul' := fun s m => ?_ }, fun m => congrArg Prod.snd (co m)⟩
  change H (s • m) = s • H m
  rw [repr s, add_smul, add_smul, smul_assoc, smul_assoc, smul_assoc, smul_assoc, one_smul, one_smul,
    map_add, map_smul, map_smul, comm]

private theorem ext_one_restrict_quadratic
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    {T : ShortComplex (ModuleCat.{u} A)} (hT : T.ShortExact) [Projective T.X₂]
    [Projective ((ModuleCat.restrictScalars (algebraMap D A)).obj T.X₂)]
    (h : Subsingleton (Ext T.X₃ (ModuleCat.of A A) 1)) :
    Subsingleton (Ext ((ModuleCat.restrictScalars (algebraMap D A)).obj T.X₃) (ModuleCat.of D D) 1) := by
  let U := ModuleCat.restrictScalars (algebraMap D A)
  let modD : Module D T.X₁ := (U.obj T.X₁).isModule
  have tower : IsScalarTower D A T.X₁ := IsScalarTower.of_algebraMap_smul (R := D) (A := A) (M := T.X₁)
    fun _ _ => rfl
  have : Projective (T.map U).X₂ := inferInstanceAs (Projective ((ModuleCat.restrictScalars _).obj T.X₂))
  apply (ext_one_iff_extend _ (hT.map_of_exact U)).2
  intro l
  obtain ⟨g, hg⟩ := @exists_lift_quadratic_coefficient D A _ _ _ x e h₁ hx T.X₁ modD tower l.hom
  obtain ⟨L, hL⟩ := (ext_one_iff_extend (ModuleCat.of A A) hT).1 h (ModuleCat.ofHom g)
  let base : (U.obj (ModuleCat.of A A)) →ₗ[D] A :=
    { toFun := fun z => z
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => algebraMap_smul A r (show A from z) }
  let coeff := ((LinearMap.snd D D D).comp e.toLinearMap).comp base
  let c : U.obj (ModuleCat.of A A) ⟶ ModuleCat.of D D :=
    ConcreteCategory.ofHom (C := ModuleCat D) (X := U.obj (ModuleCat.of A A)) (Y := ModuleCat.of D D) coeff
  refine ⟨CategoryStruct.comp (U.map L) c, ?_⟩
  ext v
  change (e (L (T.f v))).2 = _
  have eq := ConcreteCategory.congr_hom hL v
  exact (congrArg (fun z => (e z).2) eq).trans (hg v)

end

section

theorem exists_quadratic_basis_of_local {D A : Type u} [CommRing D] [IsLocalRing D]
    [CommRing A] [Algebra D A] (E : A ≃ₗ[D] D × D) :
    ∃ (x : A) (e : A ≃ₗ[D] D × D), e 1 = (1, 0) ∧ e x = (0, 1) := by
  let s := (E 1).1
  let t := (E 1).2
  let v := E.symm (1, 0)
  let w := E.symm (0, 1)
  have h1 : (1 : A) = s • v + t • w := by
    apply E.injective
    simp [v, w, s, t]
  have eq : v = s • (v * v) + t • (v * w) := by
    calc v = v * 1 := (mul_one _).symm
         _ = _ := by conv_lhs => rw [h1, mul_add, mul_smul_comm, mul_smul_comm]
  have heq := congrArg (fun z => (E z).1) eq
  change (E v).1 = _ at heq
  simp only [v, E.apply_symm_apply, map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at heq
  have unit : IsUnit s ∨ IsUnit t := by
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (heq ▸ isUnit_one) with h | h
    · exact Or.inl (isUnit_of_mul_isUnit_left h)
    · exact Or.inr (isUnit_of_mul_isUnit_left h)
  have pivot (F : A ≃ₗ[D] D × D) (h : IsUnit (F 1).1) :
      ∃ (x : A) (e : A ≃ₗ[D] D × D), e 1 = (1, 0) ∧ e x = (0, 1) := by
    obtain ⟨c, hc⟩ := h
    let b := (F 1).2
    let changeBasis : (D × D) ≃ₗ[D] (D × D) :=
      { toFun := fun z => (↑c⁻¹ * z.1, z.2 - b * (↑c⁻¹ * z.1))
        invFun := fun z => (↑c * z.1, z.2 + b * z.1)
        left_inv := fun z => by ext <;> simp [← mul_assoc]
        right_inv := fun z => by ext <;> simp [← mul_assoc]
        map_add' := fun z w => by ext <;> simp <;> ring
        map_smul' := fun a z => by ext <;> simp [smul_eq_mul] <;> ring }
    let e := F.trans changeBasis
    refine ⟨e.symm (0, 1), e, ?_, e.apply_symm_apply _⟩
    change (↑c⁻¹ * (F 1).1, (F 1).2 - b * (↑c⁻¹ * (F 1).1)) = _
    rw [← hc]
    simp [b]
  exact unit.elim (pivot E) (pivot (E.trans (LinearEquiv.prodComm D D D)))

end

section

variable {D A : Type u} [CommRing D] [IsNoetherianRing D] [CommRing A] [Algebra D A]

theorem subsingleton_ext_restrict_quadratic
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ)
    (h : Subsingleton (Ext M (ModuleCat.of A A) (n + 1))) :
    Subsingleton (Ext ((ModuleCat.restrictScalars (algebraMap D A)).obj M)
      (ModuleCat.of D D) (n + 1)) := by
  let U := ModuleCat.restrictScalars (algebraMap D A)
  have : Module.Finite D A := Module.Finite.equiv e.symm
  have : Module.Free D A := Module.Free.of_equiv e.symm
  have : IsNoetherianRing A := IsNoetherianRing.of_finite D A
  revert M
  refine Nat.strong_induction_on n ?_
  intro n ih M _ h
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' A M
  let T := f.shortComplexKer
  have hT := LinearMap.shortExact_shortComplexKer hf
  let coords : (U.obj T.X₂) ≃ₗ[D] (Fin k → A) :=
    { toFun := fun z => z
      invFun := fun z => z
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => by funext i; exact algebraMap_smul A r (z i) }
  have : Module.Free D (U.obj T.X₂) := Module.Free.of_equiv coords.symm
  have : Projective (T.map U).X₂ := (U.obj T.X₂).projective_of_categoryTheory_projective
  cases n with
  | zero => exact ext_one_restrict_quadratic x e h₁ hx hT h
  | succ n =>
    exact (ext_succ_iff_kernel _ (hT.map_of_exact U) n).2
      (ih n (Nat.lt_succ_self n) T.X₁ ((ext_succ_iff_kernel _ hT n).1 h))

theorem projective_iff_ext_window_of_quadratic_basis
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] (d n : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (algebraMap D A)).obj M) d) :
    Module.Projective A M ↔
      (∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of A A) i)) ∧
      Subsingleton (Ext M M (2 * (n + 1))) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    have van (N : ModuleCat.{u} A) (i : ℕ) (hi : 0 < i) : Subsingleton (Ext M N i) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      exact Ext.subsingleton_of_projective M N j
    exact ⟨fun i hi _ => van _ i hi, van _ _ (by omega)⟩
  · rintro ⟨hA, hM⟩
    let U := ModuleCat.restrictScalars (algebraMap D A)
    let : Module D M := (U.obj M).isModule
    have : IsScalarTower D A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Module.Finite D A := Module.Finite.equiv e.symm
    have : Module.Finite D (U.obj M) := Module.Finite.trans A M
    have : Module.Projective D M := (projective_iff_ext_vanishing_of_projectiveDimensionLE
      (U.obj M) d hd).2 fun i hi hid => by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        exact subsingleton_ext_restrict_quadratic x e h₁ hx M j (hA _ hi hid)
    exact (projective_iff_even_self_ext_of_quadratic_basis x e h₁ hx M n).2 hM

end

section

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

theorem projective_iff_on_localization_cover {ι : Type u} (S : ι → Submonoid A)
    (cover : ∀ q : PrimeSpectrum A, ∃ i, S i ≤ q.asIdeal.primeCompl)
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Projective A M ↔ ∀ i, Module.Projective (Localization (S i)) (M.localizedModule (S i)) := by
  constructor
  · intro h i
    have : IsLocalizedModule (S i) (M.localizedModuleMkLinearMap (S i)) :=
      ModuleCat.localizedModule_isLocalizedModule _ _
    exact Module.projective_of_isLocalizedModule (S i) (M.localizedModuleMkLinearMap (S i))
  · intro h
    have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
    obtain ⟨K, _, hK, _, _, _, detect⟩ := exists_finite_ext_one_with_support_nonfree_locus M
    obtain ⟨V, _, _, localV⟩ := exists_finite_module_detecting_localized_ext M K 0
    apply Module.freeLocus_eq_univ_iff.mp
    apply Set.eq_univ_iff_forall.mpr
    intro q
    obtain ⟨i, hi⟩ := cover q
    have := h i
    have : Projective (M.localizedModule (S i)) := (M.localizedModule (S i)).projective_of_categoryTheory_projective
    have hz := (localV (S i)).1 (Ext.subsingleton_of_projective (M.localizedModule (S i)) (K.localizedModule (S i)) 0)
    apply (detect q).2
    apply (localV q.asIdeal.primeCompl).2
    rw [LocalizedModule.subsingleton_iff] at hz ⊢
    intro v
    obtain ⟨r, hr, hrv⟩ := hz v
    exact ⟨r, hi hr, hrv⟩

theorem projective_iff_ext_windows_on_quadratic_cover {ι : Type u} (S : ι → Submonoid A)
    (cover : ∀ q : PrimeSpectrum A, ∃ i, S i ≤ q.asIdeal.primeCompl)
    (D : ι → Type u) [∀ i, CommRing (D i)] [∀ i, IsNoetherianRing (D i)]
    [∀ i, Algebra (D i) (Localization (S i))]
    (basis : ∀ i, ∃ (x : Localization (S i)) (e : Localization (S i) ≃ₗ[D i] D i × D i),
      e 1 = (1, 0) ∧ e x = (0, 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] (d n : ι → ℕ)
    (hd : ∀ i, HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (algebraMap (D i) (Localization (S i)))).obj (M.localizedModule (S i))) (d i)) :
    Module.Projective A M ↔ ∀ i,
      (∀ j, 0 < j → j ≤ d i → Subsingleton (Ext (M.localizedModule (S i))
        (ModuleCat.of (Localization (S i)) (Localization (S i))) j)) ∧
      Subsingleton (Ext (M.localizedModule (S i)) (M.localizedModule (S i)) (2 * (n i + 1))) := by
  rw [projective_iff_on_localization_cover S cover M]
  apply forall_congr'
  intro i
  obtain ⟨x, e, h₁, hx⟩ := basis i
  have : Module.Finite (Localization (S i)) (M.localizedModule (S i)) :=
    Module.Finite.of_isLocalizedModule (S i) (M.localizedModuleMkLinearMap (S i))
  exact projective_iff_ext_window_of_quadratic_basis x e h₁ hx (M.localizedModule (S i)) (d i) (n i) (hd i)

end

section

open scoped TensorProduct

theorem projective_iff_ext_of_rank_two_over_locally_bounded_base
    {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A] (rank : ∀ p : PrimeSpectrum R, Module.rankAtStalk A p = 2)
    (d : PrimeSpectrum R → ℕ)
    (bound : ∀ (p : PrimeSpectrum R) (Y : ModuleCat.{u} (Localization.AtPrime p.asIdeal))
      [Module.Finite (Localization.AtPrime p.asIdeal) Y], HasProjectiveDimensionLE Y (d p))
    (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    Module.Projective A M ↔
      (∀ (p : PrimeSpectrum R) (j : ℕ), 0 < j → j ≤ d p → Subsingleton (Ext M (ModuleCat.of A A) j)) ∧
      Subsingleton (Ext M M (2 * (n + 1))) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    refine ⟨fun p j hj _ => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact Ext.subsingleton_of_projective M _ k
    · exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · rintro ⟨hA, hM⟩
    have : IsNoetherianRing A := IsNoetherianRing.of_finite R A
    let S (p : PrimeSpectrum R) := Algebra.algebraMapSubmonoid A p.asIdeal.primeCompl
    have cover (q : PrimeSpectrum A) : ∃ p, S p ≤ q.asIdeal.primeCompl := by
      refine ⟨q.comap (algebraMap R A), ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact hr
    apply (projective_iff_on_localization_cover S cover M).2
    intro p
    let D := Localization.AtPrime p.asIdeal
    let B := Localization (S p)
    let C := D ⊗[R] A
    let : Algebra A C := Algebra.TensorProduct.rightAlgebra
    let iso := (IsLocalization.algEquiv (S p) B C).toRingEquiv
    let : Algebra D B := (iso.symm.toRingHom.comp (algebraMap D C)).toAlgebra
    let lin : B ≃ₗ[D] C := (AlgEquiv.ofRingEquiv (f := iso) (R := D)
      (fun _ => iso.apply_symm_apply _)).toLinearEquiv
    have : Module.Free D C := Module.free_of_flat_of_isLocalRing
    have hr : Module.finrank D C = 2 := (Module.rankAtStalk_eq_finrank_tensorProduct (M := A) p).symm.trans (rank p)
    let coords := (Module.finBasisOfFinrankEq D C hr).equivFun.trans (LinearEquiv.finTwoArrow D D)
    obtain ⟨x, e, h₁, hx⟩ := exists_quadratic_basis_of_local (lin.trans coords)
    let X := M.localizedModule (S p)
    let U := ModuleCat.restrictScalars (algebraMap D B)
    have : Module.Finite B X := Module.Finite.of_isLocalizedModule (S p) (M.localizedModuleMkLinearMap (S p))
    have : Module.Finite D B := Module.Finite.equiv e.symm
    let : Module D X := (U.obj X).isModule
    have : IsScalarTower D B X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Module.Finite D (U.obj X) := Module.Finite.trans B X
    apply (projective_iff_ext_window_of_quadratic_basis x e h₁ hx X (d p) n (bound p (U.obj X))).2
    refine ⟨fun j hj hjd => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact subsingleton_ext_ring_localized (S p) M k (hA p _ hj hjd)
    · rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at hM ⊢
      exact subsingleton_ext_localized (S p) M M _ hM

theorem commutative_of_rank_two_over_locally_bounded_base
    {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [IsNoetherianRing A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A] (rank : ∀ p : PrimeSpectrum R, Module.rankAtStalk A p = 2)
    (bound : ∀ p : PrimeSpectrum R, ∃ d : ℕ, ∀ (Y : ModuleCat.{u} (Localization.AtPrime p.asIdeal))
      [Module.Finite (Localization.AtPrime p.asIdeal) Y], HasProjectiveDimensionLE Y d)
    (M : ModuleCat.{u} A) [Module.Finite A M] : CommutativeAuslanderReiten A M := by
  choose d hd using bound
  intro hA hM
  exact (projective_iff_ext_of_rank_two_over_locally_bounded_base rank d hd M 0).2
    ⟨fun _ j hj _ => hA j hj, hM 2 (by decide)⟩

end

section

variable {R : Type u} [CommRing R]

def HasQuasiProjectiveLifting (Q : ModuleCat.{u} R) : Prop :=
  ∀ (N : ModuleCat.{u} R) (f : Q ⟶ N), Function.Surjective f →
    ∀ g : Q ⟶ N, ∃ h : Q ⟶ Q, CategoryStruct.comp h f = g

theorem quasiProjectiveLifting_quotient (I : Ideal R) :
    HasQuasiProjectiveLifting (ModuleCat.of R (R ⧸ I)) := by
  intro N f hf g
  obtain ⟨c, hc⟩ := hf (g 1)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨ModuleCat.ofHom (r • (LinearMap.id : (R ⧸ I) →ₗ[R] R ⧸ I)), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective v
  have mk (a : R) : Ideal.Quotient.mk I a = a • (1 : R ⧸ I) := by
    simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  change f (r • (Ideal.Quotient.mk I s)) = g (Ideal.Quotient.mk I s)
  rw [mk r, map_smul] at hc
  rw [mk s, smul_comm r s, map_smul, map_smul, hc, map_smul]

theorem projectiveDimensionLE_iff_ext_finite_quasiProjectives [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ ∀ (Q : ModuleCat.{u} R) [Module.Finite R Q],
      HasQuasiProjectiveLifting Q → Subsingleton (Ext M Q (d + 1)) := by
  refine ⟨fun _ Q _ _ => HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl Q, ?_⟩
  intro h
  exact (projectiveDimensionLE_iff_ext_prime_quotients M d).2 fun p =>
    h (ModuleCat.of R (R ⧸ p.asIdeal)) (quasiProjectiveLifting_quotient p.asIdeal)

end

section

variable {R : Type u} [CommRing R]

theorem subsingleton_ext_pi_iff (M : ModuleCat.{u} R) {ι : Type u} (Y : ι → ModuleCat.{u} R)
    (n : ℕ) : Subsingleton (Ext M (ModuleCat.of R (∀ i, Y i)) (n + 1)) ↔
      ∀ i, Subsingleton (Ext M (Y i) (n + 1)) := by
  classical
  constructor
  · intro h i
    let r : Retract (Y i) (ModuleCat.of R (∀ j, Y j)) :=
      ⟨ModuleCat.ofHom (LinearMap.single R (fun j => Y j) i),
        ModuleCat.ofHom (LinearMap.proj i), by ext; simp⟩
    exact subsingleton_of_group_retract (r.map (extFunctorObj M (n + 1))) h
  · intro h
    revert M
    refine Nat.strong_induction_on n ?_
    intro n ih M h
    let f := Finsupp.linearCombination R (id : M → M)
    have hf : Function.Surjective f := fun m => ⟨Finsupp.single m 1, by simp [f]⟩
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    cases n with
    | zero =>
      apply (ext_one_iff_extend _ hT).2
      intro a
      have lifts (i : ι) := (ext_one_iff_extend (Y i) hT).1 (h i)
        (CategoryStruct.comp a (ModuleCat.ofHom (LinearMap.proj i)))
      choose b hb using lifts
      refine ⟨ModuleCat.ofHom (LinearMap.pi (fun i => (b i).hom)), ?_⟩
      ext z i
      exact ConcreteCategory.congr_hom (hb i) z
    | succ n =>
      exact (ext_succ_iff_kernel _ hT n).2 (ih n (Nat.lt_succ_self n) T.X₁
        fun i => (ext_succ_iff_kernel _ hT n).1 (h i))

theorem subsingleton_ext_prime_product_iff_on_support [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (W : Set (PrimeSpectrum R)) (hW : IsUpperSet W) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (∀ p : W, R ⧸ p.val.asIdeal)) (n + 1)) ↔
      ∀ (N : ModuleCat.{u} R) [Module.Finite R N], Module.support R N ⊆ W →
        Subsingleton (Ext M N (n + 1)) := by
  rw [subsingleton_ext_pi_iff M (fun p : W => ModuleCat.of R (R ⧸ p.val.asIdeal))]
  constructor
  · intro h N _ hN
    exact subsingleton_ext_of_prime_quotients_in_support M (n + 1) N fun p hp => h ⟨p, hN hp⟩
  · intro h p
    apply h
    rw [Module.support_of_algebra, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    exact fun q hq => hW hq p.property

theorem exists_ext_gap_outside_products_of_arc [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) (n : ℕ) :
    ∃ X : ModuleCat.{u} R, Module.Finite R X ∧ Module.support R X = Set.univ ∧
      (∀ d, ¬ HasProjectiveDimensionLE X d) ∧
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) ∧ Nontrivial (Ext M X (n + 1)) ∧
      ∀ ι : Type u, IsEmpty (Retract X (ModuleCat.of R (ι → ↥(ModuleCat.of R R ⊞ M : ModuleCat R)))) := by
  obtain ⟨X, hfin, hsupp, hpd, hgap, hne⟩ :=
    exists_full_support_infinite_pd_target_with_ext_gap M hnp hR hM n
  refine ⟨X, hfin, hsupp, hpd, hgap, hne, fun ι => ⟨fun r => ?_⟩⟩
  have := hR (n + 1) (by omega)
  have := hM (n + 1) (by omega)
  have van : Subsingleton (Ext M (ModuleCat.of R R ⊞ M) (n + 1)) :=
    Ext.addEquivBiprod.injective.subsingleton
  apply (not_subsingleton_iff_nontrivial.mpr hne)
  exact subsingleton_of_group_retract (r.map (extFunctorObj M (n + 1)))
    ((subsingleton_ext_pi_iff M (fun _ : ι => ModuleCat.of R R ⊞ M) n).2 (fun _ => van))

end

end ARCJanuary2025

section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
-- Copyright (c) 2025 Nailin Guan. All rights reserved for the adapted portions.
-- The marked adaptations are distributed under Apache-2.0.

universe u

open CategoryTheory CategoryTheory.Abelian


namespace OMA.RegularLocal

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private theorem extends_to_free_kernel (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) [Module.Finite R S.X₁] [Module.Free R S.X₁]
    (h : Subsingleton (Ext S.X₃ (ModuleCat.of R R) 1)) :
    ∃ r : S.X₂ ⟶ S.X₁, CategoryStruct.comp S.f r = 𝟙 S.X₁ := by
  classical
  letI := h
  let Z := ModuleCat.of R R
  have extend (a : S.X₁ ⟶ Z) : ∃ b : S.X₂ ⟶ Z, CategoryStruct.comp S.f b = a := by
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hS Z (Ext.mk₀ a)
      (show 1 + 0 = 1 by rfl) (Subsingleton.eq_zero _)
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective S.X₂ Z).surjective v
    rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).injective.eq_iff] at hv
    exact ⟨b, hv⟩
  let I := Module.Free.ChooseBasisIndex R S.X₁
  letI : Fintype I := Module.Free.ChooseBasisIndex.fintype R S.X₁
  let e : S.X₁ ≃ₗ[R] (I → R) := (Module.Free.chooseBasis R S.X₁).equivFun
  have point (i : I) : ∃ b : S.X₂ ⟶ Z,
      CategoryStruct.comp S.f b = ModuleCat.ofHom ((LinearMap.proj i).comp e.toLinearMap) :=
    extend _
  choose b hb using point
  let r : S.X₂ ⟶ S.X₁ := ModuleCat.ofHom
    (e.symm.toLinearMap.comp (LinearMap.pi fun i => (b i).hom))
  refine ⟨r, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply e.injective
  funext i
  change e (e.symm (fun j => b j (S.f x))) i = e x i
  rw [e.apply_symm_apply]
  exact congrArg (fun f : S.X₁ ⟶ Z => f x) (hb i)

theorem projective_of_ext_vanishing (n : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M]
    (hPd : HasProjectiveDimensionLT M (n + 1))
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) : Projective M := by
  induction n generalizing M with
  | zero =>
    exact projective_iff_hasProjectiveDimensionLT_one.mpr hPd
  | succ n ih =>
    obtain ⟨_, _, _, _, _, f, surjf⟩ := Module.exists_finite_presentation R M
    let S : ShortComplex (ModuleCat.{u} R) := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer surjf
    let Z := ModuleCat.of R R
    have hK (i : ℕ) (hi : 0 < i) : Subsingleton (Ext S.X₁ Z i) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      haveI : Subsingleton (Ext M Z (1 + (k + 1))) := hMR _ (by omega)
      haveI : Subsingleton (Ext S.X₂ Z (k + 1)) := Ext.subsingleton_of_projective _ _ _
      have zero (a : Ext S.X₁ Z (k + 1)) : a = 0 := by
        obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hS Z a rfl (Subsingleton.eq_zero _)
        simpa [Subsingleton.eq_zero b] using hb.symm
      exact ⟨fun a b => (zero a).trans (zero b).symm⟩
    have hPdK : HasProjectiveDimensionLT S.X₁ (n + 1) :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hPd
    haveI : Projective S.X₁ := ih S.X₁ hPdK hK
    haveI : Module.Projective R S.X₁ := ModuleCat.projective_of_module_projective S.X₁
    haveI : Module.Free R S.X₁ := Module.free_of_flat_of_isLocalRing
    obtain ⟨r, hr⟩ := extends_to_free_kernel S hS (hMR 1 (by decide))
    let split := ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g
    exact (Retract.mk split.s S.g split.s_g).projective

theorem free_of_ext_vanishing (M : ModuleCat.{u} R) [Module.Finite R M]
    (hPd : ∃ n, HasProjectiveDimensionLT M (n + 1))
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) : Module.Free R M := by
  obtain ⟨n, hn⟩ := hPd
  haveI : Projective M := projective_of_ext_vanishing n M hn hMR
  haveI : Module.Projective R M := inferInstance
  exact Module.free_of_flat_of_isLocalRing

end OMA.RegularLocal

open CategoryTheory Abelian IsLocalRing
open scoped Pointwise


namespace OMA.RegularLocal

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

-- Adapted from Nailin Guan, Mathlib/RingTheory/Regular/ProjectiveDimension.lean,
-- commit 2fcfef815a43b0b3da78b7493d8e286107a50a3f, Apache 2.0.
theorem lift_projective_dimension {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (regR : IsSMulRegular R x) (mem : x ∈ maximalIdeal R) (n : ℕ)
    (M : ModuleCat.{u} R) [Module.Finite R M] (regM : IsSMulRegular M x)
    (hQ : HasProjectiveDimensionLT
      (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) (n + 1)) :
    HasProjectiveDimensionLT M (n + 1) := by
  induction n generalizing M with
  | zero =>
    haveI : Projective (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hQ
    haveI : Module.Projective (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      ModuleCat.projective_of_module_projective (ModuleCat.of _ (QuotSMulTop x M))
    haveI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    haveI : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
    have hfree : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      Module.free_of_flat_of_isLocalRing
    have hmem : x ∈ (⊥ : Ideal R).jacobson :=
      maximalIdeal_le_jacobson _ mem
    haveI : Module.Free R M := (Module.free_quotSMulTop_iff_free R M hmem regM).mp hfree
    exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  | succ n ih =>
    obtain ⟨P, _, _, _, _, f, surjf⟩ := Module.exists_finite_presentation R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer surjf
    have regP : IsSMulRegular S.X₂ x := (isLeftRegular_iff_isRegular.mp regR).isSMulRegular
    have regK : IsSMulRegular S.X₁ x := regP.submodule _ _
    have surj := Ideal.Quotient.mk_surjective (I := Ideal.span {x})
    let g := (QuotSMulTop.map x (LinearMap.ker f).subtype).extendScalarsOfSurjective surj
    let h := (QuotSMulTop.map x f).extendScalarsOfSurjective surj
    have hExact : Function.Exact g h :=
      QuotSMulTop.map_exact x f.exact_subtype_ker_map surjf
    let SQ := ModuleCat.shortComplexOfCompEqZero g h hExact.linearMap_comp_eq_zero
    have inj : Function.Injective (QuotSMulTop.map x (LinearMap.ker f).subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
      simp only [LinearMap.mem_ker, QuotSMulTop.map_apply_mk, Submodule.subtype_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists,
        Submodule.mem_top, true_and] at hy
      obtain ⟨z, hz⟩ := hy
      have hzker := y'.2
      rw [← hz, LinearMap.mem_ker, map_smul] at hzker
      simp only [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists,
        Submodule.mem_top, true_and, Subtype.exists, SetLike.mk_smul_mk, LinearMap.mem_ker]
      exact ⟨z, regM.right_eq_zero_of_smul hzker, Subtype.val_inj.mp hz⟩
    have hSQ := ModuleCat.shortComplex_shortExact SQ hExact inj
      (QuotSMulTop.map_surjective x surjf)
    haveI : Module.FinitePresentation R P := Module.finitePresentation_of_finite R P
    have hQK : HasProjectiveDimensionLT SQ.X₁ (n + 1) :=
      (hSQ.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hQ
    exact (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mpr (ih S.X₁ regK hQK)

end OMA.RegularLocal

open IsLocalRing IsRegularLocalRing
open scoped Pointwise


namespace OMA.RegularLocal

variable {R : Type u} [CommRing R]

-- Adapted from Nailin Guan, Mathlib/Algebra/Module/SpanRankOperations.lean and
-- Mathlib/RingTheory/RegularLocalRing/Basic.lean, commit
-- 31de1910408b03287bf4e81c13fe16872d771ec2, Apache 2.0.
private instance residueRingHomSurjective (R : Type u) [CommRing R] [IsLocalRing R] :
    RingHomSurjective (residue R) := ⟨residue_surjective⟩

private def toCotangentSpace (R : Type u) [CommRing R] [IsLocalRing R] :
    maximalIdeal R →ₛₗ[residue R] CotangentSpace R where
  __ := (maximalIdeal R).toCotangent
  map_smul' r x := by simp [← ResidueField.algebraMap_eq]

private theorem toCotangentSpace_eq_toCotangent (R : Type u) [CommRing R] [IsLocalRing R] :
    ⇑(toCotangentSpace R) = (maximalIdeal R).toCotangent := rfl

private theorem spanFinrank_add_kernel_cotangent [IsLocalRing R] [IsNoetherianRing R]
    {S : Type u} [CommRing S] [IsLocalRing S] [Algebra R S]
    (surj : Function.Surjective (algebraMap R S)) [IsLocalHom (algebraMap R S)] :
    (maximalIdeal S).spanFinrank + Module.finrank (ResidueField R)
      ((Submodule.comap (maximalIdeal R).subtype (RingHom.ker (algebraMap R S))).map
        (toCotangentSpace R)) = (maximalIdeal R).spanFinrank := by
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S (algebraMap R S) surj
  let f := (maximalIdeal R).mapCotangent (maximalIdeal S) (Algebra.ofId R S) (fun x hx => by simpa)
  have hker : RingHom.ker (algebraMap R S) ≤ maximalIdeal R :=
    le_maximalIdeal (RingHom.ker_ne_top _)
  have eqsup : (maximalIdeal S).comap (algebraMap R S) =
      RingHom.ker (algebraMap R S) ⊔ maximalIdeal R := by
    rw [maximalIdeal_comap, sup_eq_right.mpr hker]
  let toCot := (Submodule.comap (maximalIdeal R).subtype (RingHom.ker (algebraMap R S))).map
    (toCotangentSpace R)
  let Q := CotangentSpace R ⧸ toCot
  have ker : (LinearMap.ker f : Set (maximalIdeal R).Cotangent) = toCot := by
    rw [Ideal.mapCotangent_ker_of_surjective surj eqsup, inf_eq_left.mpr hker]
    simp [toCot, toCotangentSpace]
  let f' : Q →+ CotangentSpace S :=
    QuotientAddGroup.lift _ f (fun x hx => (Set.ext_iff.mp ker x).mpr hx)
  have bij : Function.Bijective f' := by
    constructor
    · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact (QuotientAddGroup.eq_zero_iff _).mpr ((Set.ext_iff.mp ker x).mp hx)
    · apply QuotientAddGroup.lift_surjective_of_surjective
      exact Ideal.mapCotangent_surjective_of_comap_eq surj eqsup
  let e : Q ≃+ CotangentSpace S := AddEquiv.ofBijective f' bij
  have compat (r : ResidueField R) (m : Q) :
      e (r • m) = (ResidueField.map (algebraMap R S)) r • e m := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨r, rfl⟩ := residue_surjective r
    exact (map_smul f r m).trans (algebraMap_smul S r _).symm
  have bij' : Function.Bijective (ResidueField.map (algebraMap R S)) :=
    ⟨RingHom.injective _, Ideal.Quotient.lift_surjective_of_surjective _ _
      (Ideal.Quotient.mk_surjective.comp surj)⟩
  have rk := lift_rank_eq_of_equiv_equiv (ResidueField.map (algebraMap R S)) e bij' compat
  have frk : Module.finrank (ResidueField R) Q =
      Module.finrank (ResidueField S) (CotangentSpace S) := by
    simpa [Module.finrank] using congrArg Cardinal.toNat rk
  simp only [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  rw [← frk, Submodule.finrank_quotient_add_finrank]

private theorem quotient_of_independent_parameters [IsRegularLocalRing R] (S : Finset R)
    (sub : (S : Set R) ⊆ maximalIdeal R)
    (li : LinearIndependent (ResidueField R) ((maximalIdeal R).toCotangent ∘ Set.inclusion sub)) :
    IsRegularLocalRing (R ⧸ Ideal.span (S : Set R)) ∧
      ringKrullDim (R ⧸ Ideal.span (S : Set R)) + S.card = ringKrullDim R := by
  have : Nontrivial (R ⧸ Ideal.span (S : Set R)) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.span_le.mpr sub))
  have : IsLocalHom (Ideal.Quotient.mk (Ideal.span (S : Set R))) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ Ideal.span (S : Set R)) :=
    IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (R ⧸ Ideal.span (S : Set R)) :=
    isNoetherianRing_of_surjective _ _ _ Ideal.Quotient.mk_surjective
  have hspan : (maximalIdeal (R ⧸ Ideal.span (S : Set R))).spanFinrank + S.card =
      (maximalIdeal R).spanFinrank := by
    have h := spanFinrank_add_kernel_cotangent
      (R := R) (S := R ⧸ Ideal.span (S : Set R)) Ideal.Quotient.mk_surjective
    convert h using 2
    have range_val : (S : Set R) = Set.range (Subtype.val ∘ Set.inclusion sub) := by
      rw [Set.val_comp_inclusion, Subtype.range_val]
    have eqmap : Ideal.span S =
        (Submodule.span R (Set.range (Set.inclusion sub))).map (maximalIdeal R).subtype := by
      rw [Submodule.map_span, Ideal.submodule_span_eq, ← Set.range_comp]
      congr
    have eqcomap : Submodule.comap (maximalIdeal R).subtype (Ideal.span S) =
        Submodule.span R (Set.range (Set.inclusion sub)) := by
      rw [eqmap, Submodule.comap_map_eq_of_injective (maximalIdeal R).subtype_injective]
    have hmk : RingHom.ker (algebraMap R (R ⧸ Ideal.span (S : Set R))) =
        Ideal.span (S : Set R) := by
      change RingHom.ker (Ideal.Quotient.mk (Ideal.span (S : Set R))) = _
      exact Ideal.mk_ker
    rw [hmk, eqcomap, Submodule.map_span, ← Set.range_comp]
    simp only [SetLike.coe_sort_coe, toCotangentSpace_eq_toCotangent, (Fintype.card_coe S).symm]
    exact (finrank_span_eq_card li).symm
  rw [isRegularLocalRing_iff]
  have lo := ringKrullDim_le_ringKrullDim_quotient_add_card S
    (by simpa [IsLocalRing.ringJacobson_eq_maximalIdeal] using sub)
  have eq : (↑(maximalIdeal (R ⧸ Ideal.span (S : Set R))).spanFinrank : WithBot ℕ∞) +
      S.card = ringKrullDim R := by
    rw [← Nat.cast_add, hspan, IsRegularLocalRing.spanFinrank_maximalIdeal]
  have hi : ringKrullDim (R ⧸ Ideal.span (S : Set R)) + S.card ≤
      (↑(maximalIdeal (R ⧸ Ideal.span (S : Set R))).spanFinrank : WithBot ℕ∞) + S.card :=
    add_le_add_left (ringKrullDim_le_spanFinrank_maximalIdeal _) _
  exact ⟨ENat.WithBot.add_natCast_cancel.mp (le_antisymm (eq.le.trans lo) hi),
    le_antisymm (hi.trans eq.le) lo⟩

theorem quotient_parameter [IsRegularLocalRing R] {x : R} (mem : x ∈ maximalIdeal R)
    (nmem : x ∉ (maximalIdeal R) ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  rw [← Nat.cast_one, ← Finset.card_singleton x, ← Finset.coe_singleton x]
  apply quotient_of_independent_parameters {x} (by simpa)
  simpa [← LinearMap.mem_ker, Ideal.mem_toCotangent_ker] using nmem

theorem field_of_dimension_zero [IsRegularLocalRing R] (dim : ringKrullDim R = 0) : IsField R := by
  simpa [← (isRegularLocalRing_iff R).mp ‹_›, Submodule.spanFinrank_eq_zero_iff_eq_bot,
    IsNoetherian.noetherian, ← isField_iff_maximalIdeal_eq] using dim

theorem exists_parameter [IsRegularLocalRing R] (dim : ringKrullDim R ≠ 0) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  have hlt := (maximalIdeal_sq_lt_maximalIdeal R).mpr (mt ringKrullDim_eq_zero_of_isField dim)
  have fin := (minimalPrimes.finite_of_isNoetherianRing R).insert ((maximalIdeal R) ^ 2)
  suffices h : ∃ x ∈ maximalIdeal R,
      x ∉ ⋃ I ∈ (insert ((maximalIdeal R) ^ 2) (minimalPrimes R)), I by
    simpa using h
  by_contra! h
  absurd (Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite fin _ _
    (fun I hI ne _ => (Set.mem_of_mem_insert_of_ne hI ne).1.1) hlt.ne_top hlt.ne_top).mp h
  simp only [Set.mem_insert_iff, hlt.ne.symm, ← Ideal.height_eq_zero_iff, false_or]
  rwa [← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim]

theorem domain_of_dimension (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (dim : ringKrullDim R = d) : IsDomain R := by
  induction d generalizing R with
  | zero =>
    exact (field_of_dimension_zero (by simpa using dim)).isDomain
  | succ d ih =>
    have nzero : ringKrullDim R ≠ 0 := dim.trans_ne (by exact_mod_cast Nat.succ_ne_zero d)
    obtain ⟨x, mem, nmem, avoid⟩ := exists_parameter nzero
    obtain ⟨reg, dimQ⟩ := quotient_parameter mem nmem
    rw [dim, Nat.cast_succ] at dimQ
    haveI : IsRegularLocalRing (R ⧸ Ideal.span {x}) := reg
    have dom := ih (R ⧸ Ideal.span {x}) (ENat.WithBot.add_one_cancel.mp dimQ)
    have : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp dom
    obtain ⟨p, pmin, hp⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Ideal.span {x}))
    have self : Ideal.span {x} * p = p := by
      haveI : p.IsPrime := pmin.1.1
      refine Ideal.mul_le_right.antisymm ?_
      intro y hy
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hp hy)
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        ((Ideal.IsPrime.mul_mem_left_iff (avoid p pmin)).mp hy)
    suffices hpbot : p = ⊥ from @IsDomain.of_bot_isPrime R _ (hpbot ▸ pmin.1.1)
    exact Submodule.eq_bot_of_eq_ideal_smul_of_le_jacobson_annihilator (IsNoetherian.noetherian _)
      self.symm (((Ideal.span_singleton_le_iff_mem _).mpr mem).trans (maximalIdeal_le_jacobson _))

end OMA.RegularLocal

namespace OMA.RegularLocal

theorem finite_projective_dimension (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (dim : ringKrullDim R = d) (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ n, HasProjectiveDimensionLT M (n + 1) := by
  induction d generalizing R with
  | zero =>
    letI : Field R := (field_of_dimension_zero (by simpa using dim)).toField
    exact ⟨0, inferInstance⟩
  | succ d ih =>
    have nzero : ringKrullDim R ≠ 0 :=
      dim.trans_ne (by exact_mod_cast Nat.succ_ne_zero d)
    obtain ⟨x, mem, nmem, _⟩ := exists_parameter nzero
    obtain ⟨reg, dimQ⟩ := quotient_parameter mem nmem
    rw [dim, Nat.cast_succ] at dimQ
    let Q := R ⧸ Ideal.span {x}
    haveI : IsRegularLocalRing Q := reg
    haveI : IsDomain R := domain_of_dimension (d + 1) R dim
    have hx : x ≠ 0 := by
      intro h
      apply nmem
      simp [h]
    have regR : IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h
    obtain ⟨_, _, _, _, _, f, surj⟩ := Module.exists_finite_presentation R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer surj
    have regP : IsSMulRegular S.X₂ x := (isLeftRegular_iff_isRegular.mp regR).isSMulRegular
    have regK : IsSMulRegular S.X₁ x := regP.submodule _ _
    haveI : Module.Finite Q (QuotSMulTop x S.X₁) :=
      Module.Finite.of_restrictScalars_finite R Q (QuotSMulTop x S.X₁)
    obtain ⟨k, hk⟩ := ih Q (ENat.WithBot.add_one_cancel.mp dimQ)
      (ModuleCat.of Q (QuotSMulTop x S.X₁))
    have hK := lift_projective_dimension regR mem k S.X₁ regK hk
    exact ⟨k + 1, (hS.hasProjectiveDimensionLT_X₃_iff k inferInstance).mpr hK⟩

end OMA.RegularLocal
end

namespace ARCHypersurface
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits ARCJanuary2025
open scoped Pointwise TensorProduct
universe u

open OMA.RegularLocal IsLocalRing in
theorem projectiveDimensionLE_of_regularLocalRing (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (dim : ringKrullDim R = d) (M : ModuleCat.{u} R) [Module.Finite R M] :
    HasProjectiveDimensionLE M d := by
  induction d generalizing R with
  | zero =>
    let : Field R := (field_of_dimension_zero (by simpa using dim)).toField
    infer_instance
  | succ d ih =>
    have nzero : ringKrullDim R ≠ 0 :=
      dim.trans_ne (by exact_mod_cast Nat.succ_ne_zero d)
    obtain ⟨x, mem, nmem, _⟩ := exists_parameter nzero
    obtain ⟨reg, dimQ⟩ := quotient_parameter mem nmem
    rw [dim, Nat.cast_succ] at dimQ
    let Q := R ⧸ Ideal.span {x}
    have : IsRegularLocalRing Q := reg
    have : IsDomain R := domain_of_dimension (d + 1) R dim
    have hx : x ≠ 0 := by
      intro h
      apply nmem
      simp [h]
    have regR : IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h
    obtain ⟨_, _, _, _, _, f, surj⟩ := Module.exists_finite_presentation R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer surj
    have regP : IsSMulRegular S.X₂ x := (isLeftRegular_iff_isRegular.mp regR).isSMulRegular
    have regK : IsSMulRegular S.X₁ x := regP.submodule _ _
    have : Module.Finite Q (QuotSMulTop x S.X₁) :=
      Module.Finite.of_restrictScalars_finite R Q (QuotSMulTop x S.X₁)
    have hk := ih Q (ENat.WithBot.add_one_cancel.mp dimQ)
      (ModuleCat.of Q (QuotSMulTop x S.X₁))
    have hK := lift_projective_dimension regR mem d S.X₁ regK hk
    exact (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr hK

abbrev quotientScalarMap {R : Type u} [CommRing R] (x : R)
    {U V : Type u} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (f : U →ₗ[R] V) :=
  (QuotSMulTop.map x f).extendScalarsOfSurjective (S := R ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective

private theorem exact_quotientScalarMap_of_factorization {R : Type u} [CommRing R] (x : R)
    {F G : Type u} [AddCommGroup F] [AddCommGroup G] [Module R F] [Module R G]
    (f : F →ₗ[R] G) (g : G →ₗ[R] F)
    (hfg : f.comp g = x • LinearMap.id) (hgf : g.comp f = x • LinearMap.id)
    (hx : IsSMulRegular G x) :
    Function.Exact (quotientScalarMap x f) (quotientScalarMap x g) := by
  intro z
  obtain ⟨v, rfl⟩ := (x • (⊤ : Submodule R G)).mkQ_surjective z
  change Submodule.Quotient.mk (g v) = (0 : QuotSMulTop x F) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hv
    obtain ⟨a, _, ha⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    have he : f a = v := hx (calc
      x • f a = f (x • a) := (f.map_smul _ _).symm
      _ = f (g v) := congrArg f ha
      _ = x • v := DFunLike.congr_fun hfg v)
    exact ⟨Submodule.Quotient.mk a, congrArg Submodule.Quotient.mk he⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := (x • (⊤ : Submodule R F)).mkQ_surjective a
    rw [← Submodule.Quotient.mk_eq_zero]
    change quotientScalarMap x g ((x • (⊤ : Submodule R G)).mkQ v) = 0
    rw [← ha]
    change Submodule.Quotient.mk (g (f b)) = (0 : QuotSMulTop x F)
    rw [Submodule.Quotient.mk_eq_zero]
    rw [show g (f b) = x • b from DFunLike.congr_fun hgf b]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.mem_top)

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

private theorem subsingleton_ext_free_power {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {i : ℕ} (h : Subsingleton (Ext M (ModuleCat.of R R) i)) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (Fin n → R)) i) := by
  let F := fun _ : Fin n => ModuleCat.of R R
  let e := ModuleCat.biproductIsoPi F
  let : Subsingleton (Ext M (biproduct F) i) :=
    (Ext.addEquivBiproduct M (biproduct.isBilimit F) i).injective.subsingleton
  let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e.symm)
  exact iso.toEquiv.subsingleton_congr.2 (inferInstanceAs (Subsingleton (Ext M (biproduct F) i)))

private theorem ext_one_iff_surjective_lcomp {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
    [Projective T.X₂] : Subsingleton (Ext T.X₃ N 1) ↔
      Function.Surjective (T.f.hom.lcomp R N) := by
  rw [ext_one_iff_extend N hT]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h (ModuleCat.ofHom a)
    exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩
  · intro h a
    obtain ⟨b, hb⟩ := h a.hom
    exact ⟨ModuleCat.ofHom b, ModuleCat.hom_ext hb⟩

private theorem surjective_lcomp_baseChange_iff {R : Type u} [CommRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    {K P : Type u} (N : Type u) [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module R N] [Module.FinitePresentation R K]
    [Module.FinitePresentation R P] (i : K →ₗ[R] P) :
    Function.Surjective ((i.baseChange S).lcomp S (S ⊗[R] N)) ↔
      Function.Surjective (i.lcomp R N) := by
  let eP := (Module.FinitePresentation.isBaseChange_map R P N S).equiv
  let eK := (Module.FinitePresentation.isBaseChange_map R K N S).equiv
  let r := i.lcomp R N
  let rS := (i.baseChange S).lcomp S (S ⊗[R] N)
  have comm (x : S ⊗[R] (P →ₗ[R] N)) : rS (eP x) = eK (r.baseChange S x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s b =>
      simp only [eP, eK, IsBaseChange.equiv_tmul, LinearMap.baseChange_tmul]
      change (s • b.baseChange S).comp (i.baseChange S) = s • (b.comp i).baseChange S
      rw [LinearMap.smul_comp, LinearMap.baseChange_comp]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine Iff.trans ?_ (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S r)
  constructor
  · intro h y
    obtain ⟨v, hv⟩ := h (eK y)
    obtain ⟨x, rfl⟩ := eP.surjective v
    exact ⟨x, eK.injective ((comm x).symm.trans hv)⟩
  · intro h y
    obtain ⟨v, rfl⟩ := eK.surjective y
    obtain ⟨x, rfl⟩ := h v
    exact ⟨_, comm x⟩

theorem subsingleton_ext_baseChange_iff {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (M N : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of S (S ⊗[R] M)) (ModuleCat.of S (S ⊗[R] N)) (n + 1)) ↔
      Subsingleton (Ext M N (n + 1)) := by
  revert M
  refine Nat.strong_induction_on n ?_
  intro n ih M _
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let i := (LinearMap.ker f).subtype
  let T := f.shortComplexKer
  have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
  have he : Function.Exact (i.baseChange S) (f.baseChange S) :=
    Module.Flat.lTensor_exact S f.exact_subtype_ker_map
  let U := ModuleCat.shortComplexOfCompEqZero (i.baseChange S) (f.baseChange S)
    he.linearMap_comp_eq_zero
  have hU : U.ShortExact := ModuleCat.shortComplex_shortExact U he
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ (LinearMap.ker f).injective_subtype)
    (LinearMap.baseChange_surjective S hf)
  let : Projective U.X₂ := (ModuleCat.of S (S ⊗[R] (Fin k → R))).projective_of_categoryTheory_projective
  cases n with
  | zero =>
    let : Module.FinitePresentation R (LinearMap.ker f) := Module.finitePresentation_of_finite R _
    exact (ext_one_iff_surjective_lcomp _ hU).trans
      ((surjective_lcomp_baseChange_iff S N i).trans (ext_one_iff_surjective_lcomp N hT).symm)
  | succ n =>
    exact (ext_succ_iff_kernel _ hU n).trans
      ((ih n (Nat.lt_succ_self n) T.X₁).trans (ext_succ_iff_kernel N hT n).symm)

theorem commutative_baseChange_iff {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Type u) [CommRing S] [IsNoetherianRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    CommutativeAuslanderReiten S (S ⊗[R] M) ↔ CommutativeAuslanderReiten R M := by
  let X := ModuleCat.of S (S ⊗[R] M)
  let e := (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso
  have hreg (n : ℕ) : Subsingleton (Ext X (ModuleCat.of S S) (n + 1)) ↔
      Subsingleton (Ext M (ModuleCat.of R R) (n + 1)) := by
    let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj X (n + 1)).mapIso e)
    exact iso.toEquiv.subsingleton_congr.symm.trans
      (subsingleton_ext_baseChange_iff S M (ModuleCat.of R R) n)
  simp only [CommutativeAuslanderReiten, Nat.pos_iff_ne_zero, Nat.forall_ne_zero_iff]
  constructor
  · intro H hMR hMM
    have : Module.Projective S (S ⊗[R] M) := H (fun n => (hreg n).2 (hMR n))
      (fun n => (subsingleton_ext_baseChange_iff S M M n).2 (hMM n))
    let : Module.Flat S (S ⊗[R] M) := Module.Flat.of_projective
    let : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M S
    let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    exact Module.Flat.projective_of_finitePresentation
  · intro H hXS hXX
    have : Module.Projective R M := H (fun n => (hreg n).1 (hXS n))
      (fun n => (subsingleton_ext_baseChange_iff S M M n).1 (hXX n))
    infer_instance

section
variable {R : Type u} [CommRing R]

theorem isOpen_local_projectiveDimensionLE [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    IsOpen {p : PrimeSpectrum R | HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) d} := by
  induction d generalizing M with
  | zero =>
    have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    convert Module.isOpen_freeLocus (R := R) (M := M) using 1
    ext p
    let S := p.asIdeal.primeCompl
    let X := M.localizedModule S
    have : Module.Finite (Localization S) X :=
      Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
    rw [Module.mem_freeLocus_of_isLocalization p (Localization S) X (M.localizedModuleMkLinearMap S)]
    change HasProjectiveDimensionLE X 0 ↔ _
    rw [← projective_iff_hasProjectiveDimensionLE_zero X]
    exact ⟨fun h => by
      have := X.projective_of_module_projective
      exact Module.free_of_flat_of_isLocalRing,
      fun h => X.projective_of_categoryTheory_projective⟩
  | succ d ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    convert ih T.X₁ using 1
    ext p
    let F := ModuleCat.localizedModuleFunctor.{u} p.asIdeal.primeCompl
    exact (hT.map_of_exact F).hasProjectiveDimensionLT_X₃_iff d (F.projective_obj _)

theorem exists_uniform_local_finite_pd_bound [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ d : ℕ, ∀ p : PrimeSpectrum R,
      (∃ e, HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) e) ↔
        HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) d := by
  let U : ℕ →o TopologicalSpace.Opens (PrimeSpectrum R) :=
    { toFun := fun d => ⟨_, isOpen_local_projectiveDimensionLE M d⟩
      monotone' := fun a b hab p (hp : HasProjectiveDimensionLE _ a) =>
        hasProjectiveDimensionLT_of_ge _ (a + 1) (b + 1) (by omega) }
  obtain ⟨d, hd⟩ := WellFoundedGT.monotone_chain_condition U
  refine ⟨d, fun p => ⟨?_, fun hp => ⟨d, hp⟩⟩⟩
  rintro ⟨e, he⟩
  change p ∈ U d
  rw [hd (max d e) (le_max_left _ _)]
  exact U.monotone (le_max_right d e) he

end

theorem exists_hypersurface_factorization_of_presentation {R : Type u} [CommRing R]
    (x : R) {F G M : Type u}
    [AddCommGroup F] [AddCommGroup G] [AddCommGroup M] [Module R F] [Module R G] [Module R M]
    [Module (R ⧸ Ideal.span {x}) M]
    [IsScalarTower R (R ⧸ Ideal.span {x}) M] (f : F →ₗ[R] G) (hf : Function.Injective f)
    (p : G →ₗ[R] M) (he : Function.Exact f p) (hp : Function.Surjective p) :
    let A := R ⧸ Ideal.span {x}
    ∃ g : G →ₗ[R] F, f.comp g = x • LinearMap.id ∧ g.comp f = x • LinearMap.id ∧
      Nonempty ((QuotSMulTop x G ⧸ LinearMap.range (quotientScalarMap x f)) ≃ₗ[A] M) := by
  let A := R ⧸ Ideal.span {x}
  have hxA : algebraMap R A x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hxmem (y : G) : x • y ∈ LinearMap.range f := (he _).1 <| by
    rw [p.map_smul, ← algebraMap_smul A, hxA, zero_smul]
  let e := LinearEquiv.ofInjective f hf
  let g := e.symm.toLinearMap.comp ((x • LinearMap.id : G →ₗ[R] G).codRestrict _ hxmem)
  have hfg : f.comp g = x • LinearMap.id := LinearMap.ext fun y =>
    congrArg Subtype.val (e.apply_symm_apply ⟨x • y, hxmem y⟩)
  have hgf : g.comp f = x • LinearMap.id := by
    ext y
    apply hf
    exact (DFunLike.congr_fun hfg (f y)).trans (f.map_smul x y).symm
  let q := quotientScalarLift x p
  let u := quotientScalarMap x f
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := hp z
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hu : Function.Exact u q := by
    intro z
    obtain ⟨y, rfl⟩ := (x • (⊤ : Submodule R G)).mkQ_surjective z
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := (he y).1 hy
      exact ⟨Submodule.Quotient.mk a, congrArg Submodule.Quotient.mk ha⟩
    · rintro ⟨v, hv⟩
      obtain ⟨a, rfl⟩ := (x • (⊤ : Submodule R F)).mkQ_surjective v
      rw [← hv]
      exact (he (f a)).2 ⟨a, rfl⟩
  let c := Submodule.quotEquivOfEq _ _ hu.linearMap_ker_eq.symm ≪≫ₗ q.quotKerEquivOfSurjective hq
  exact ⟨g, hfg, hgf, ⟨c⟩⟩

theorem projective_iff_self_ext_two_of_hypersurface_presentation {R : Type u} [CommRing R]
    (x : R) (hx : IsRegular x) {F G M : Type u}
    [AddCommGroup F] [AddCommGroup G] [AddCommGroup M] [Module R F] [Module R G] [Module R M]
    [Module.Free R F] [Module.Free R G] [Module (R ⧸ Ideal.span {x}) M]
    [IsScalarTower R (R ⧸ Ideal.span {x}) M] (f : F →ₗ[R] G) (hf : Function.Injective f)
    (p : G →ₗ[R] M) (he : Function.Exact f p) (hp : Function.Surjective p) :
    let A := R ⧸ Ideal.span {x}
    Module.Projective A M ↔ Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A M) 2) := by
  let A := R ⧸ Ideal.span {x}
  obtain ⟨g, hfg, hgf, ⟨c⟩⟩ := exists_hypersurface_factorization_of_presentation x f hf p he hp
  constructor
  · intro h
    let : Projective (ModuleCat.of A M) := (ModuleCat.of A M).projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective _ _ 1
  · intro h
    have hC := subsingleton_self_ext_of_retract (Retract.ofIso c.toModuleIso) 2 h
    let := (projective_iff_self_ext_two_of_exact_pair (quotientScalarMap x f) (quotientScalarMap x g)
      (exact_quotientScalarMap_of_factorization x f g hfg hgf (Module.Flat.isSMulRegular_of_isRegular hx))
      (exact_quotientScalarMap_of_factorization x g f hgf hfg (Module.Flat.isSMulRegular_of_isRegular hx))).2 hC
    exact Module.Projective.of_equiv' c

section Hypersurface

open scoped TensorProduct

variable {Q : Type u} [CommRing Q]

/-- Restricting a finite free module over a principal regular quotient to its
ambient ring gives a module of projective dimension at most one. -/
private theorem hypersurface_free_cover_dimension (x : Q) (hx : IsRegular x) (r : ℕ) :
    let A := Q ⧸ Ideal.span {x}
    HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj
        (ModuleCat.of A (Fin r → A))) 1 := by
  let I : Ideal Q := Ideal.span {x}
  let A := Q ⧸ I
  let F := Fin r → Q
  let X := (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (ModuleCat.of A (Fin r → A))
  let p : F →ₗ[Q] X := LinearMap.pi fun i =>
    (Ideal.Quotient.mkₐ Q I).toLinearMap.comp (LinearMap.proj i)
  let f : F →ₗ[Q] F := x • LinearMap.id
  have hex : Function.Exact f p := by
    intro v
    constructor
    · intro hv
      have hv' (i : Fin r) : x ∣ v i :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hv i))
      choose w hw using hv'
      exact ⟨w, funext fun i => (hw i).symm⟩
    · rintro ⟨w, rfl⟩
      exact funext fun i => Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨w i, rfl⟩)
  have hinj : Function.Injective f := Module.Flat.isSMulRegular_of_isRegular hx
  have hsurj : Function.Surjective p := fun v =>
    let ⟨w, hw⟩ := Classical.axiomOfChoice (fun i => Ideal.Quotient.mk_surjective (v i))
    ⟨w, funext hw⟩
  let T := ModuleCat.shortComplexOfCompEqZero f p hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex hinj hsurj
  have : Projective T.X₂ := (ModuleCat.of Q F).projective_of_categoryTheory_projective
  have : Projective T.X₁ := (ModuleCat.of Q F).projective_of_categoryTheory_projective
  exact (hT.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).2
    ((projective_iff_hasProjectiveDimensionLE_zero T.X₁).1 inferInstance)

/-- At ambient projective dimension at most one, any prescribed positive even
self-Ext detects projectivity over the quotient by a regular element. -/
theorem projective_iff_even_self_ext_of_hypersurface_ambient_dimension_one
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] (n : ℕ)
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) 1) :
    Module.Projective (Q ⧸ Ideal.span {x}) M ↔ Subsingleton (Ext M M (2 * (n + 1))) := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module Q M := (U.obj M).isModule
  have : IsScalarTower Q A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Q M := Module.Finite.trans A M
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' Q M
  have hT := LinearMap.shortExact_shortComplexKer hf
  let K := ModuleCat.of Q f.ker
  have : Projective K := (projective_iff_hasProjectiveDimensionLE_zero K).2
    ((hT.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).1 hd)
  have : Module.Projective Q f.ker := K.projective_of_module_projective
  let i := f.ker.subtype
  obtain ⟨g, hig, hgi, ⟨e⟩⟩ := exists_hypersurface_factorization_of_presentation x i
    f.ker.injective_subtype f f.exact_subtype_ker_map hf
  have : Module.Projective A (QuotSMulTop x f.ker) := Module.Projective.of_equiv'
    ((QuotSMulTop.equivQuotTensor x f.ker).extendScalarsOfSurjective (S := A) Ideal.Quotient.mk_surjective).symm
  constructor
  · intro h
    have : Projective M := M.projective_of_categoryTheory_projective
    exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · intro h
    have := (projective_iff_even_self_ext_of_exact_pair (quotientScalarMap x i) (quotientScalarMap x g)
      (exact_quotientScalarMap_of_factorization x i g hig hgi (Module.Flat.isSMulRegular_of_isRegular hx))
      (exact_quotientScalarMap_of_factorization x g i hgi hig (Module.Flat.isSMulRegular_of_isRegular hx)) n).2
      (subsingleton_self_ext_of_retract (Retract.ofIso e.toModuleIso) _ h)
    exact Module.Projective.of_equiv' e

variable [IsNoetherianRing Q]

/-- Over Q/(x), let q be a prescribed positive even degree. If the projective
dimension over Q is at most d+1, self-Ext in degree q and ring-Ext in the two
ranges 1,...,d and q+1,...,q+d detect projectivity. -/
theorem projective_iff_ext_window_of_hypersurface_ambient_dimension
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] (d n : ℕ)
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) (d + 1)) :
    let A := Q ⧸ Ideal.span {x}
    Module.Projective A M ↔
      (∀ j < d, Subsingleton (Ext M (ModuleCat.of A A) (j + 1)) ∧
        Subsingleton (Ext M (ModuleCat.of A A) (2 * (n + 1) + j + 1))) ∧
      Subsingleton (Ext M M (2 * (n + 1))) := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    refine ⟨fun j _ => ⟨Ext.subsingleton_of_projective M _ j,
      Ext.subsingleton_of_projective M _ (2 * (n + 1) + j)⟩, ?_⟩
    exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · induction d generalizing M with
    | zero =>
      exact fun h => (projective_iff_even_self_ext_of_hypersurface_ambient_dimension_one x hx M n hd).2 h.2
    | succ d ih =>
      rintro ⟨hR, hM⟩
      obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A M
      let K := ModuleCat.of A f.ker
      have hT := LinearMap.shortExact_shortComplexKer hf
      have : HasProjectiveDimensionLT (f.shortComplexKer.map U).X₂ 2 :=
        hypersurface_free_cover_dimension x hx r
      have hK : HasProjectiveDimensionLE (U.obj K) (d + 1) := (hT.map_of_exact U).hasProjectiveDimensionLT_X₁
        (d + 2) (hasProjectiveDimensionLT_of_ge _ 2 (d + 2) (by omega)) hd
      apply projective_of_projective_kernel M f hf (ih K hK ?_) (hR 0 (by omega)).1
      constructor
      · intro j hj
        obtain ⟨h₁, h₂⟩ := hR (j + 1) (by omega)
        exact ⟨(ext_succ_iff_kernel _ hT j).1 h₁,
          (ext_succ_iff_kernel _ hT (2 * (n + 1) + j)).1 h₂⟩
      · have hF := subsingleton_ext_free_power M (hR 0 (by omega)).2 r
        have van : Subsingleton (Ext M K (2 * (n + 1) + 1)) := by
          apply subsingleton_of_forall_eq 0
          intro z
          obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₁ M hT z
            (@Subsingleton.elim _ hF _ _) (rfl : 2 * (n + 1) + 1 = _)
          rw [@Subsingleton.elim _ hM w 0, Ext.zero_comp]
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at van ⊢
        exact (ext_succ_iff_kernel K hT (2 * n + 1)).1 van

/-- The official commutative implication for a module over a principal regular
quotient, assuming finite projective dimension only over the ambient ring. -/
theorem commutative_of_hypersurface_finite_ambient_dimension
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M]
    (hd : ∃ d : ℕ, HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) d) :
    CommutativeAuslanderReiten (Q ⧸ Ideal.span {x}) M := by
  obtain ⟨d, hd⟩ := hd
  have hd' := hasProjectiveDimensionLT_of_ge
    ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) (d + 1) (d + 2) (by omega)
  intro hA hM
  exact (projective_iff_ext_window_of_hypersurface_ambient_dimension x hx M d 0 hd').2
    ⟨fun j _ => ⟨hA _ (by omega), hA _ (by omega)⟩, hM 2 (by decide)⟩

/-- The commutative ARC holds for a finite module that has finite ambient
projective dimension after a faithfully flat extension to a principal regular
quotient of a Noetherian ring. This includes codimension-one quasi-deformations. -/
theorem commutative_of_hypersurface_quasi_deformation
    {R : Type u} [CommRing R] [IsNoetherianRing R] (x : Q) (hx : IsRegular x)
    [Algebra R (Q ⧸ Ideal.span {x})] [Module.FaithfullyFlat R (Q ⧸ Ideal.span {x})]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hd : ∃ d : ℕ, HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj
        (ModuleCat.of (Q ⧸ Ideal.span {x}) ((Q ⧸ Ideal.span {x}) ⊗[R] M))) d) :
    CommutativeAuslanderReiten R M := by
  let A := Q ⧸ Ideal.span {x}
  apply (commutative_baseChange_iff A M).1
  exact commutative_of_hypersurface_finite_ambient_dimension x hx
    (ModuleCat.of A (A ⊗[R] M)) hd

end Hypersurface

/-- Finite modules over a regular Noetherian ring have finite projective
dimension. The local dimensions can be unbounded; the uniform bound here
is for the particular module. -/
theorem exists_projectiveDimensionLE_of_regularRing {R : Type u} [CommRing R] [IsRegularRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] : ∃ d : ℕ, HasProjectiveDimensionLE M d := by
  obtain ⟨d, hd⟩ := exists_uniform_local_finite_pd_bound M
  refine ⟨d, (M.hasProjectiveDimensionLE_iff_forall_primeSpectrum d).2 fun p => (hd p).1 ?_⟩
  let S := p.asIdeal.primeCompl
  let B := Localization.AtPrime p.asIdeal
  have : Module.Finite B (M.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
  exact ⟨_, projectiveDimensionLE_of_regularLocalRing _ B
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm (M.localizedModule S)⟩

/-- ARC for every finite module over a principal regular quotient of a regular
Noetherian ring, including singular quotients. -/
theorem commutative_of_regular_hypersurface {Q : Type u} [CommRing Q] [IsRegularRing Q]
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] : CommutativeAuslanderReiten (Q ⧸ Ideal.span {x}) M := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module Q M := (U.obj M).isModule
  have : IsScalarTower Q A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Q (U.obj M) := Module.Finite.trans A M
  exact commutative_of_hypersurface_finite_ambient_dimension x hx M
    (exists_projectiveDimensionLE_of_regularRing (U.obj M))

/-- Every affine hypersurface cut out by a nonzero polynomial over a field
satisfies the commutative ARC, in any finite number of variables. -/
theorem commutative_of_polynomial_hypersurface.{v} {k : Type u} {ι : Type v} [Field k] [Finite ι]
    (f : MvPolynomial ι k) (hf : f ≠ 0)
    (M : ModuleCat.{max u v} (MvPolynomial ι k ⧸ Ideal.span {f}))
    [Module.Finite (MvPolynomial ι k ⧸ Ideal.span {f}) M] :
    CommutativeAuslanderReiten (MvPolynomial ι k ⧸ Ideal.span {f}) M :=
  commutative_of_regular_hypersurface f (IsRegular.of_ne_zero hf) M

/-- ARC for finite locally free rank-two algebras over a regular Noetherian
base, with the stalk bounds in the quadratic criterion supplied by regularity. -/
theorem commutative_of_rank_two_over_regularRing {R A : Type u} [CommRing R] [IsRegularRing R]
    [CommRing A] [IsNoetherianRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
    (rank : ∀ p : PrimeSpectrum R, Module.rankAtStalk A p = 2)
    (M : ModuleCat.{u} A) [Module.Finite A M] : CommutativeAuslanderReiten A M := by
  apply commutative_of_rank_two_over_locally_bounded_base rank _ M
  intro p
  let B := Localization.AtPrime p.asIdeal
  exact ⟨_, fun Y _ => projectiveDimensionLE_of_regularLocalRing _ B
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm Y⟩

end ARCHypersurface

/-
# Finite reducing sequences for the commutative Auslander–Reiten problem

This file proves finite Ext tests for a specified reducing sequence, a bound for a syzygy
admitting such a sequence, and an equivalence with the general local existence problem.
It also checks the tests on shifts [2,5] and constructs a one-step sequence for a periodic cokernel.
The existence assertion for arbitrary local modules satisfying the ARC hypotheses remains open.

Reference: T. Araya, N. Hiramatsu, R. Takahashi, *Homological properties and finiteness
of reducing invariants*, Definition 2.1 and Theorem 1.2, https://arxiv.org/abs/2604.12205 .
-/

namespace ARCReducing
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits IsLocalRing TensorProduct
open scoped Pointwise TensorProduct
universe u

inductive IsFiniteFreeSyzygy {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    ℕ → ModuleCat.{u} R → Prop where
  | zero : IsFiniteFreeSyzygy M 0 M
  | step {d n : ℕ} {Y K : ModuleCat.{u} R} (prev : IsFiniteFreeSyzygy M d Y)
      (f : (Fin n → R) →ₗ[R] Y) (hf : Function.Surjective f)
      (e : K ≅ ModuleCat.of R (LinearMap.ker f)) : IsFiniteFreeSyzygy M (d + 1) K

theorem ext_one_iff_extend {R : Type u} [Ring R] (N : ModuleCat.{u} R)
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

theorem subsingleton_ext_iff_of_shortExact_source {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) (i : ℕ)
    (h₀ : Subsingleton (Ext T.X₂ N i)) (h₁ : Subsingleton (Ext T.X₂ N (i + 1))) :
    Subsingleton (Ext T.X₃ N (i + 1)) ↔ Subsingleton (Ext T.X₁ N i) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N x (add_comm 1 i)
      (Subsingleton.elim _ _)
    rw [Subsingleton.elim v 0, Ext.comp_zero]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Subsingleton.elim _ _)
      (add_comm 1 i)
    rw [Subsingleton.elim v 0, Ext.comp_zero]

theorem ext_succ_iff_kernel {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] (n : ℕ) :
    Subsingleton (Ext T.X₃ N (n + 2)) ↔ Subsingleton (Ext T.X₁ N (n + 1)) :=
  subsingleton_ext_iff_of_shortExact_source N hT (n + 1)
    (Ext.subsingleton_of_projective _ _ n) (Ext.subsingleton_of_projective _ _ (n + 1))

theorem IsFiniteFreeSyzygy.ext_source_shift_iff {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K) (N : ModuleCat.{u} R)
    (n : ℕ) : Subsingleton (Ext M N (d + (n + 1))) ↔ Subsingleton (Ext K N (n + 1)) := by
  induction hK generalizing n with
  | zero => simp
  | @step d m Y K prev f hf e ih =>
    rw [show d + 1 + (n + 1) = d + (n + 1 + 1) by omega]
    apply (ih (n + 1)).trans
    apply (ext_succ_iff_kernel N (LinearMap.shortExact_shortComplexKer hf) n).trans
    exact ((forget AddCommGrpCat).mapIso
      ((extFunctor (C := ModuleCat.{u} R) (n + 1) ⋙ (evaluation _ _).obj N).mapIso e.op)
      ).toEquiv.subsingleton_congr

private theorem subsingleton_of_group_retract {G H : AddCommGrpCat.{u}} (t : Retract G H)
    (h : Subsingleton H) : Subsingleton G := by
  have inv (z : G) : t.r (t.i z) = z := ConcreteCategory.congr_hom t.retract z
  exact ⟨fun x y => (inv x).symm.trans
    ((congrArg (fun z => t.r z) (@Subsingleton.elim H h (t.i x) (t.i y))).trans (inv y))⟩

def summandsOfFiniteSums {R : Type u} [Ring R] (Y : ModuleCat.{u} R) :
    ObjectProperty (ModuleCat.{u} R) :=
  fun K => ∃ n : ℕ, Nonempty (Retract K (biproduct (fun _ : Fin n => Y)))

theorem subsingleton_ext_of_source_summandsOfFiniteSums {A : Type u} [Ring A]
    (N : ModuleCat.{u} A) {Y K : ModuleCat.{u} A} (hK : summandsOfFiniteSums Y K)
    (i : ℕ) (hY : Subsingleton (Ext Y N i)) : Subsingleton (Ext K N i) := by
  obtain ⟨k, ⟨s⟩⟩ := hK
  apply subsingleton_of_group_retract
    (s.op.map (extFunctor (C := ModuleCat.{u} A) i ⋙ (evaluation _ _).obj N))
  exact (Ext.biproductAddEquiv (biproduct.isBilimit (fun _ : Fin k => Y)) N i).injective.subsingleton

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
    have section_id : CategoryStruct.comp (Ext.homEquiv₀ s) S.g = 𝟙 S.X₃ := by
      apply (Ext.mk₀_bijective _ _).injective
      simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hs
    let retract : Retract S.X₃ S.X₂ := ⟨Ext.homEquiv₀ s, S.g, section_id⟩
    let : Projective S.X₃ := retract.projective
    exact S.X₃.projective_of_module_projective

private theorem subsingleton_ext_fin_power {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {i : ℕ} (h : Subsingleton (Ext M (ModuleCat.of R R) i)) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (Fin n → R)) i) := by
  let F := fun _ : Fin n => ModuleCat.of R R
  let e := ModuleCat.biproductIsoPi F
  let : Subsingleton (Ext M (biproduct F) i) :=
    (Ext.addEquivBiproduct M (biproduct.isBilimit F) i).injective.subsingleton
  let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e.symm)
  exact iso.toEquiv.subsingleton_congr.2 (inferInstanceAs (Subsingleton (Ext M (biproduct F) i)))

theorem projective_of_projective_kernel {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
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

theorem projective_iff_ext_vanishing_of_projectiveDimensionLE {R : Type u}
    [CommRing R] [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (d : ℕ) (hd : HasProjectiveDimensionLE M d) :
    Module.Projective R M ↔ ∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of R R) i) := by
  constructor
  · intro hp i hi _
    have : Projective M := M.projective_of_categoryTheory_projective
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact Ext.subsingleton_of_projective _ _ n
  · induction d generalizing M with
    | zero =>
      intro _
      have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).2 hd
      exact M.projective_of_module_projective
    | succ d ih =>
      intro h
      obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
      let K := ModuleCat.of R (LinearMap.ker f)
      have hT := LinearMap.shortExact_shortComplexKer hf
      have hK : HasProjectiveDimensionLE K d := (hT.hasProjectiveDimensionLT_X₃_iff d inferInstance).1 hd
      apply projective_of_projective_kernel M f hf _ (h 1 (by decide) (by omega))
      apply ih K hK
      intro i hi hi'
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      exact (ext_succ_iff_kernel (ModuleCat.of R R) hT n).1 (h (n + 2) (by omega) (by omega))

def CommutativeAuslanderReiten (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] : Prop :=
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
  Module.Projective R M

private theorem subsingleton_ext_iso_iff {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) {Y Z : ModuleCat.{u} R} (e : Y ≅ Z) (i : ℕ) :
    Subsingleton (Ext M Y i) ↔ Subsingleton (Ext M Z i) :=
  ((forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e)).toEquiv.subsingleton_congr

theorem subsingleton_ext_iff_of_shortExact_target {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ)
    (h₀ : Subsingleton (Ext M S.X₂ i)) (h₁ : Subsingleton (Ext M S.X₂ (i + 1))) :
    Subsingleton (Ext M S.X₁ (i + 1)) ↔ Subsingleton (Ext M S.X₃ i) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ M hS x rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ M hS x (Subsingleton.elim _ _) rfl
    rw [Subsingleton.elim y 0, Ext.zero_comp]

theorem subsingleton_ext_kernel_succ_iff_of_two_degrees {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) {i : ℕ}
    (h₀ : Subsingleton (Ext M (ModuleCat.of R R) i))
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) (i + 1)))
    {n : ℕ} (f : (Fin n → R) →ₗ[R] N) (hf : Function.Surjective f) :
    Subsingleton (Ext M (ModuleCat.of R (LinearMap.ker f)) (i + 1)) ↔
      Subsingleton (Ext M N i) :=
  subsingleton_ext_iff_of_shortExact_target M (LinearMap.shortExact_shortComplexKer hf) i
    (subsingleton_ext_fin_power M h₀ n) (subsingleton_ext_fin_power M h₁ n)

theorem IsFiniteFreeSyzygy.ext_shift_iff {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K)
    (p : ℕ)
    (hR : ∀ i, p ≤ i → i ≤ p + d → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Subsingleton (Ext M K (p + d)) ↔ Subsingleton (Ext M M p) := by
  induction hK with
  | zero => exact Iff.rfl
  | @step d n Y K prev f hf e ih =>
    exact (subsingleton_ext_iso_iff M e _).trans <|
      (subsingleton_ext_kernel_succ_iff_of_two_degrees M Y
        (hR (p + d) (by omega) (by omega))
        (hR (p + d + 1) (by omega) (by omega)) f hf).trans
        (ih fun i hi hi' => hR i hi (by omega))

theorem self_ext_syzygy_iff {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f) (j : ℕ)
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) (j + 1)))
    (h₂ : Subsingleton (Ext M (ModuleCat.of R R) (j + 2))) :
    let K := ModuleCat.of R (LinearMap.ker f)
    Subsingleton (Ext K K (j + 1)) ↔ Subsingleton (Ext M M (j + 1)) :=
  (ext_succ_iff_kernel _ (LinearMap.shortExact_shortComplexKer hf) j).symm.trans
    (subsingleton_ext_kernel_succ_iff_of_two_degrees M M h₁ h₂ f hf)

theorem IsFiniteFreeSyzygy.self_ext_iff {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) :
    (∀ i > 0, Subsingleton (Ext K (ModuleCat.of R R) i)) ∧
      (∀ j : ℕ, Subsingleton (Ext K K (j + 1)) ↔ Subsingleton (Ext M M (j + 1))) := by
  have src {X Y : ModuleCat.{u} R} (e : X ≅ Y) (N : ModuleCat.{u} R) (i : ℕ) :
      Subsingleton (Ext X N i) ↔ Subsingleton (Ext Y N i) :=
    ((forget AddCommGrpCat).mapIso
      ((extFunctor (C := ModuleCat.{u} R) i ⋙ (evaluation _ _).obj N).mapIso e.symm.op)).toEquiv.subsingleton_congr
  induction hK with
  | zero => exact ⟨hMR, fun _ => Iff.rfl⟩
  | @step d n Y K prev f hf e ih =>
    let L := ModuleCat.of R (LinearMap.ker f)
    constructor
    · intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      exact (src e _ _).2 ((ext_succ_iff_kernel _ (LinearMap.shortExact_shortComplexKer hf) j).1
        (ih.1 _ (by omega)))
    · intro j
      exact (src e K _).trans <| (subsingleton_ext_iso_iff L e _).trans <|
        (self_ext_syzygy_iff Y f hf j (ih.1 _ (by omega)) (ih.1 _ (by omega))).trans (ih.2 j)

theorem subsingleton_self_ext_of_retract {A : Type u} [Ring A] {X M : ModuleCat.{u} A}
    (r : Retract X M) (n : ℕ) (h : Subsingleton (Ext M M n)) : Subsingleton (Ext X X n) := by
  let a := r.op.map (extFunctor (C := ModuleCat.{u} A) n ⋙ (evaluation _ _).obj X)
  let b := r.map (extFunctorObj M n)
  exact subsingleton_of_group_retract (a.trans b) h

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

private theorem subsingleton_ext_ring_localized {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Submonoid R) (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (h : Subsingleton (Ext M (ModuleCat.of R R) (n + 1))) :
    Subsingleton (Ext (M.localizedModule S) (ModuleCat.of (Localization S) (Localization S)) (n + 1)) := by
  let A := ModuleCat.of R R
  let : IsLocalizedModule S (A.localizedModuleMkLinearMap S) := ModuleCat.localizedModule_isLocalizedModule _ _
  let e := (LinearEquiv.extendScalarsOfIsLocalization S (Localization S) (IsLocalizedModule.linearEquiv S
    (A.localizedModuleMkLinearMap S) (Algebra.linearMap R (Localization S)))).toModuleIso
  exact (subsingleton_ext_iso_iff _ e _).1 (subsingleton_ext_localized S M A n h)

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
    exact subsingleton_ext_ring_localized S M n (hMR _ (by omega))
  · intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact subsingleton_ext_localized S M M n (hMM _ (by omega))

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

theorem free_of_ext_one_residueField {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (h : Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) 1)) : Module.Free R M := by
  let k := ResidueField R
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
  let j := (LinearMap.ker f).subtype
  apply Module.free_of_lTensor_residueField_injective j f hf (LinearMap.exact_subtype_ker_map f)
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply (Module.forall_dual_apply_eq_zero_iff k x).mp
  intro φ
  let ψ := (LinearMap.liftBaseChangeEquiv k).symm φ
  obtain ⟨g, hg⟩ := (ext_one_iff_extend (ModuleCat.of R k)
    (LinearMap.shortExact_shortComplexKer hf)).1 h (ModuleCat.ofHom ψ)
  have hψ : g.hom.comp j = ψ := congrArg (fun a => a.hom) hg
  have hφ : (g.hom.liftBaseChange k).comp (j.baseChange k) = φ := by
    apply (LinearMap.liftBaseChangeEquiv k).symm.injective
    ext a
    simpa [ψ] using DFunLike.congr_fun hψ a
  rw [← hφ, LinearMap.comp_apply, show j.baseChange k x = 0 from hx, map_zero]

theorem projectiveDimensionLE_iff_ext_residueField {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (d + 1)) := by
  constructor
  · intro h
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _
  · induction d generalizing M with
    | zero =>
      intro h
      let : Module.Free R M := free_of_ext_one_residueField M h
      exact (projective_iff_hasProjectiveDimensionLE_zero M).1 inferInstance
    | succ d ih =>
      intro h
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
      have hS := LinearMap.shortExact_shortComplexKer hf
      exact (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).2
        (ih (ModuleCat.of R (LinearMap.ker f)) ((ext_succ_iff_kernel _ hS d).1 h))

theorem general_iff_local_residue_field_vanishing :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (M : Type u) [AddCommGroup M]
      [Module R M] [Module.Finite R M], CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (X : ModuleCat.{u} R) [Module.Finite R X],
      (∀ i > 0, Subsingleton (Ext X (ModuleCat.of R R) i)) →
      (∀ i > 0, Subsingleton (Ext X X i)) →
      ∃ n : ℕ, Subsingleton (Ext X (ModuleCat.of R (ResidueField R)) (n + 1))) := by
  constructor
  · intro h R _ _ _ X _ hr hm
    have : Module.Projective R X := h R X hr hm
    have : Projective X := X.projective_of_categoryTheory_projective
    exact ⟨0, Ext.subsingleton_of_projective X _ 0⟩
  · intro h
    apply commutative_iff_local_free.2
    intro R _ _ _ M _ _ _ hr hm
    let X := ModuleCat.of R M
    obtain ⟨d, hd⟩ := h R X hr hm
    have hp := (projectiveDimensionLE_iff_ext_residueField X d).2 hd
    have : Module.Projective R M :=
      (projective_iff_ext_vanishing_of_projectiveDimensionLE X d hp).2 fun i hi _ => hr i hi
    exact Module.free_of_flat_of_isLocalRing

section
variable {R : Type u} [CommRing R]

/-- If V is a summand of a positive finite free syzygy of X, vanishing in that
degree against V alone makes V projective. The retraction extends over the
preceding free module by dimension shifting in the first argument. -/
theorem IsFiniteFreeSyzygy.projective_retract_of_ext_vanishing
    {X K V : ModuleCat.{u} R} {n : ℕ} (syz : IsFiniteFreeSyzygy X (n + 1) K)
    (r : Retract V K) (van : Subsingleton (Ext X V (n + 1))) : Module.Projective R V := by
  cases syz with
  | @step n m Y K prev f hf iso =>
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    let t := r.trans (Retract.ofIso iso)
    obtain ⟨g, hg⟩ := (ext_one_iff_extend V hT).1 ((prev.ext_source_shift_iff V 0).1 van) t.r
    let s : Retract V T.X₂ := ⟨CategoryStruct.comp t.i T.f, g, by rw [Category.assoc, hg, t.retract]⟩
    have : Projective V := s.projective
    exact V.projective_of_module_projective

/-- A common nonprojective summand of X and its (n+1)-st syzygy already
forces nonzero self-Ext in degree n+1, with arbitrary ring-Ext. -/
theorem nontrivial_self_ext_of_common_summand_with_syzygy
    {X K V : ModuleCat.{u} R} {n : ℕ} (syz : IsFiniteFreeSyzygy X (n + 1) K)
    (rX : Retract V X) (rK : Retract V K) (hnp : ¬ Module.Projective R V) :
    Nontrivial (Ext X X (n + 1)) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro van
  exact hnp (syz.projective_retract_of_ext_vanishing rK
    (subsingleton_of_group_retract (rX.map (extFunctorObj X (n + 1))) van))

/-- A reducing sequence with recorded syzygy orders. At each step, the middle term is an
extension of a positive finite sum of a syzygy by a positive finite sum of the current module.
The terminal module is specified separately from its projective dimension.
See Araya–Hiramatsu–Takahashi, *Homological properties and finiteness of reducing invariants*,
Definition 2.1 and Theorem 1.2 of [arXiv:2604.12205](https://arxiv.org/abs/2604.12205). -/
inductive IsReducingSequence : ModuleCat.{u} R → List ℕ → ModuleCat.{u} R → Prop
  | nil (X : ModuleCat.{u} R) : IsReducingSequence X [] X
  | cons {X K Y : ModuleCat.{u} R} {T : ShortComplex (ModuleCat.{u} R)}
      {s a b : ℕ} {ss : List ℕ} (syz : IsFiniteFreeSyzygy X s K) (exactSeq : T.ShortExact)
      (left : T.X₁ ≅ biproduct (fun _ : Fin (a + 1) => X))
      (right : T.X₃ ≅ biproduct (fun _ : Fin (b + 1) => K))
      (tail : IsReducingSequence T.X₂ ss Y) : IsReducingSequence X (s :: ss) Y

/-- A summand persists through a reducing sequence if the Ext groups into it vanish
in degree one plus each nonempty subsum of the syzygy orders. -/
theorem IsReducingSequence.retract_of_ext_vanishing {X Y V : ModuleCat.{u} R}
    {ss : List ℕ} (h : IsReducingSequence X ss Y) (r : Retract V X)
    (van : ∀ t : List ℕ, t.Sublist ss → t ≠ [] → Subsingleton (Ext X V (t.sum + 1))) :
    Nonempty (Retract V Y) := by
  induction h with
  | nil => exact ⟨r⟩
  | @cons X K Y T s a b ss syz exactSeq left right _ ih =>
    have vanRight (t : List ℕ) (ht : t.Sublist ss) : Subsingleton (Ext T.X₃ V (t.sum + 1)) := by
      apply subsingleton_ext_of_source_summandsOfFiniteSums V
        (show summandsOfFiniteSums K T.X₃ from ⟨b + 1, ⟨Retract.ofIso right⟩⟩)
      apply (syz.ext_source_shift_iff V t.sum).1
      simpa only [List.sum_cons, Nat.add_assoc] using
        van (s :: t) (ht.cons_cons s) (List.cons_ne_nil _ _)
    let copy : Retract X (biproduct (fun _ : Fin (a + 1) => X)) :=
      ⟨biproduct.ι (fun _ : Fin (a + 1) => X) 0, biproduct.π _ 0,
        biproduct.ι_π_self (fun _ : Fin (a + 1) => X) 0⟩
    let l := (r.trans copy).trans (Retract.ofIso left.symm)
    have : Subsingleton (Ext T.X₃ V 1) := vanRight [] (List.nil_sublist _)
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ exactSeq V (Ext.mk₀ l.r) (add_zero 1)
      (Subsingleton.elim _ _)
    have hl : CategoryStruct.comp T.f (Ext.homEquiv₀ v) = l.r := by
      apply (Ext.mk₀_bijective _ _).injective
      simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv
    apply ih (show Retract V T.X₂ from ⟨CategoryStruct.comp l.i T.f, Ext.homEquiv₀ v, by rw [Category.assoc, hl, l.retract]⟩)
    intro t ht hne
    have : Subsingleton (Ext T.X₁ V (t.sum + 1)) := subsingleton_ext_of_source_summandsOfFiniteSums V
      (show summandsOfFiniteSums X T.X₁ from ⟨a + 1, ⟨Retract.ofIso left⟩⟩)
      _ (van t (ht.cons s) hne)
    have := vanRight t ht
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₂ exactSeq V z (Subsingleton.elim _ _)
    rw [Subsingleton.elim w 0, Ext.comp_zero]

/-- A reducing sequence ending in projective dimension at most d gives a finite ARC test.
The ring-Ext tests stop at d; the self-Ext tests use only the nonempty subsums of the shifts. -/
theorem projective_iff_ext_of_reducing_sequence [IsNoetherianRing R] {X Y : ModuleCat.{u} R}
    [Module.Finite R X] {ss : List ℕ} (h : IsReducingSequence X ss Y)
    (d : ℕ) (hd : HasProjectiveDimensionLE Y d) :
    Module.Projective R X ↔
      (∀ i, 0 < i → i ≤ d → Subsingleton (Ext X (ModuleCat.of R R) i)) ∧
      (∀ t : List ℕ, t.Sublist ss → t ≠ [] → Subsingleton (Ext X X (t.sum + 1))) := by
  constructor
  · intro hp
    have : Projective X := X.projective_of_categoryTheory_projective
    refine ⟨?_, fun t _ _ => Ext.subsingleton_of_projective X X t.sum⟩
    intro i hi _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact Ext.subsingleton_of_projective X _ n
  · rintro ⟨hR, hM⟩
    obtain ⟨r⟩ := h.retract_of_ext_vanishing (Retract.refl X) hM
    exact (projective_iff_ext_vanishing_of_projectiveDimensionLE X d
      (r.hasProjectiveDimensionLT (d + 1))).2 hR

/-- ARC for a module admitting a finite reducing sequence to finite projective dimension. -/
theorem commutative_of_finite_reducing_projective_dimension [IsNoetherianRing R]
    {X Y : ModuleCat.{u} R} [Module.Finite R X] {ss : List ℕ}
    (h : IsReducingSequence X ss Y) (d : ℕ) (hd : HasProjectiveDimensionLE Y d) :
    CommutativeAuslanderReiten R X := fun hR hM =>
  (projective_iff_ext_of_reducing_sequence h d hd).2
    ⟨fun i hi _ => hR i hi, fun t _ _ => hM (t.sum + 1) (Nat.zero_lt_succ _)⟩

/-- For a reduction of a c-th syzygy to projective dimension at most d, the
specified finite Ext windows imply pd X ≤ c+d. Taking residue-field coefficients
then gives precisely the vanishing needed in the local formulation of ARC. -/
theorem projectiveDimensionLE_of_reducing_syzygy {X K Y : ModuleCat.{u} R}
    {c d : ℕ} {ss : List ℕ} (syz : IsFiniteFreeSyzygy X c K)
    (red : IsReducingSequence K ss Y) (hd : HasProjectiveDimensionLE Y d)
    (hM : ∀ t : List ℕ, t.Sublist ss → t ≠ [] → Subsingleton (Ext X X (t.sum + 1)))
    (hR : ∀ t : List ℕ, t.Sublist ss → t ≠ [] → ∀ i,
      t.sum + 1 ≤ i → i ≤ t.sum + 1 + c → Subsingleton (Ext X (ModuleCat.of R R) i)) :
    HasProjectiveDimensionLE X (c + d) := by
  obtain ⟨r⟩ := red.retract_of_ext_vanishing (Retract.refl K) (by
    intro t ht hne
    apply (syz.ext_source_shift_iff K t.sum).1
    rw [Nat.add_comm c (t.sum + 1)]
    exact (syz.ext_shift_iff (t.sum + 1) (hR t ht hne)).2 (hM t ht hne))
  have : HasProjectiveDimensionLE K d := r.hasProjectiveDimensionLT (d + 1)
  apply HasProjectiveDimensionLT.mk
  intro i hi N z
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hi
  have bound := HasProjectiveDimensionLT.subsingleton K (d + 1) (d + n + 1) (by omega) N
  have van := (syz.ext_source_shift_iff N (d + n)).2 bound
  have : Subsingleton (Ext X N i) := (show c + (d + n + 1) = i by omega) ▸ van
  exact Subsingleton.elim z 0

/-- A reducing sequence on any finite free syzygy gives a concrete positive
degree of residue-field Ext vanishing under the two ARC hypotheses. -/
theorem residueField_ext_vanishing_of_reducing_syzygy [IsLocalRing R]
    {X K Y : ModuleCat.{u} R} {c d : ℕ} {ss : List ℕ}
    (syz : IsFiniteFreeSyzygy X c K) (red : IsReducingSequence K ss Y)
    (hd : HasProjectiveDimensionLE Y d)
    (hR : ∀ i > 0, Subsingleton (Ext X (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext X X i)) :
    Subsingleton (Ext X (ModuleCat.of R (ResidueField R)) (c + d + 1)) := by
  have := projectiveDimensionLE_of_reducing_syzygy syz red hd
    (fun t _ _ => hM _ (by omega)) (fun t _ _ i hi _ => hR i (by omega))
  exact HasProjectiveDimensionLT.subsingleton X (c + d + 1) _ le_rfl _

/-- A summand of any syzygy of a module satisfying both ARC hypotheses is
projective whenever that summand admits a finite reduction to finite pd. -/
theorem projective_summand_of_reducing_arc_syzygy [IsNoetherianRing R]
    {X K V Y : ModuleCat.{u} R} [Module.Finite R V] {c d : ℕ} {ss : List ℕ}
    (syz : IsFiniteFreeSyzygy X c K) (r : Retract V K) (red : IsReducingSequence V ss Y)
    (hd : HasProjectiveDimensionLE Y d)
    (hR : ∀ i > 0, Subsingleton (Ext X (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext X X i)) : Module.Projective R V := by
  obtain ⟨hKR, hKK⟩ := syz.self_ext_iff hR
  apply commutative_of_finite_reducing_projective_dimension red d hd
  · intro i hi
    exact subsingleton_of_group_retract
      (r.op.map (extFunctor (C := ModuleCat.{u} R) i ⋙ (evaluation _ _).obj (ModuleCat.of R R)))
      (hKR i hi)
  · intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact subsingleton_self_ext_of_retract r _ ((hKK n).2 (hM _ hi))

/-- The general commutative ARC is equivalent to finding, for each finite local
ARC module, some syzygy with a finite reducing sequence ending in finite projective
dimension. The syzygy order, shifts, and terminal bound can depend on the module. -/
theorem general_iff_exists_reducing_syzygy :
    (∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (M : Type u) [AddCommGroup M]
      [Module A M] [Module.Finite A M], CommutativeAuslanderReiten A M) ↔
    (∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      (X : ModuleCat.{u} A) [Module.Finite A X],
      (∀ i > 0, Subsingleton (Ext X (ModuleCat.of A A) i)) →
      (∀ i > 0, Subsingleton (Ext X X i)) →
      ∃ (c d : ℕ) (ss : List ℕ) (K Y : ModuleCat.{u} A),
        IsFiniteFreeSyzygy X c K ∧ IsReducingSequence K ss Y ∧ HasProjectiveDimensionLE Y d) := by
  constructor
  · intro h A _ _ _ X _ hR hM
    have : Module.Projective A X := h A X hR hM
    have : Projective X := X.projective_of_categoryTheory_projective
    exact ⟨0, 0, [], X, X, .zero, .nil X, (projective_iff_hasProjectiveDimensionLE_zero X).1 inferInstance⟩
  · intro h
    apply general_iff_local_residue_field_vanishing.2
    intro A _ _ _ X _ hR hM
    obtain ⟨c, d, _, _, _, syz, red, hd⟩ := h A X hR hM
    exact ⟨c + d, residueField_ext_vanishing_of_reducing_syzygy syz red hd hR hM⟩

end

end ARCReducing

section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open ARCReducing

universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

-- A two-step reduction only examines self-Ext in three degrees, with no ring tests if Y is projective.
example {X Y : ModuleCat.{u} R} [Module.Finite R X] [Projective Y]
    (red : IsReducingSequence X [2, 5] Y)
    (h3 : Subsingleton (Ext X X 3)) (h6 : Subsingleton (Ext X X 6))
    (h8 : Subsingleton (Ext X X 8)) : Module.Projective R X := by
  apply (projective_iff_ext_of_reducing_sequence red 0
    ((projective_iff_hasProjectiveDimensionLE_zero Y).1 inferInstance)).2
  refine ⟨fun i hi hi' => by omega, ?_⟩
  intro t ht hne
  have mem : t ∈ [([] : List ℕ), [2], [5], [2, 5]] := List.mem_sublists.mpr ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with he | rfl | rfl | rfl
  · exact (hne he).elim
  · exact h3
  · exact h6
  · exact h8

-- Build the actual one-step reduction of the cokernel of an exact repeating endomorphism.
example (F : Type u) [AddCommGroup F] [Module R F] (f : F →ₗ[R] F)
    (hf : Function.Exact f f) :
    IsReducingSequence (ModuleCat.of R (F ⧸ f.range)) [0] (ModuleCat.of R F) := by
  let C := ModuleCat.of R (F ⧸ f.range)
  let i : C ≅ ModuleCat.of R f.range :=
    ((Submodule.quotEquivOfEq f.range f.ker hf.linearMap_ker_eq.symm).trans f.quotKerEquivRange).toModuleIso
  have hex := LinearMap.exact_subtype_mkQ f.range
  let T := ModuleCat.shortComplexOfCompEqZero (M := ↥f.range) (N := F) (L := F ⧸ f.range)
    f.range.subtype f.range.mkQ hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex f.range.injective_subtype f.range.mkQ_surjective
  let e := (biproductUniqueIso (fun _ : Fin 1 => C)).symm
  exact IsReducingSequence.cons (a := 0) (b := 0) (IsFiniteFreeSyzygy.zero (M := C)) hT
    (i.symm ≪≫ e) e (.nil _)
end

namespace ARCReducing
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open ARCHypersurface
open scoped TensorProduct Pointwise
universe u
theorem exists_finiteFreeSyzygy {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    ∃ K : ModuleCat.{u} R, Module.Finite R K ∧ IsFiniteFreeSyzygy M d K := by
  induction d with
  | zero => exact ⟨M, inferInstance, .zero⟩
  | succ d ih =>
    obtain ⟨Y, hfin, hY⟩ := ih
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R Y
    exact ⟨ModuleCat.of R (LinearMap.ker f), inferInstance, .step hY f hf (Iso.refl _)⟩


section

variable {R : Type u} [CommRing R]

/-- An exact two-periodic complex gives a one-step reducing sequence for its cokernel.
The chosen coordinates on G give the finite free cover used for its first syzygy. -/
theorem reducingSequence_of_exact_pair {F G : Type u}
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    {r : ℕ} (coords : G ≃ₗ[R] (Fin r → R)) (f : F →ₗ[R] G) (g : G →ₗ[R] F)
    (hfg : Function.Exact f g) (hgf : Function.Exact g f)
    (X : ModuleCat.{u} R) (e : (G ⧸ f.range) ≃ₗ[R] X) :
    IsReducingSequence X [1] (ModuleCat.of R F) := by
  let p := e.toLinearMap.comp (f.range.mkQ.comp coords.symm.toLinearMap)
  have hp : Function.Surjective p := e.surjective.comp (f.range.mkQ_surjective.comp coords.symm.surjective)
  have hk : p.ker = f.range.comap coords.symm.toLinearMap := by
    rw [show p.ker = (f.range.mkQ.comp coords.symm.toLinearMap).ker from e.ker_comp _,
      LinearMap.ker_comp, Submodule.ker_mkQ]
  let k := (LinearEquiv.ofEq _ _ hk).trans (coords.symm.ofSubmodule' f.range)
  have syz : IsFiniteFreeSyzygy X 1 (ModuleCat.of R f.range) := .step .zero p hp k.symm.toModuleIso
  let source := (LinearEquiv.ofEq _ _ ((LinearMap.ker_rangeRestrict f).trans hgf.linearMap_ker_eq)).trans
    (g.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hfg.linearMap_ker_eq).trans e))
  exact .cons (a := 0) (b := 0) syz (LinearMap.shortExact_shortComplexKer f.surjective_rangeRestrict)
    (source.toModuleIso ≪≫ (biproductUniqueIso (fun _ : Fin 1 => X)).symm)
    (biproductUniqueIso (fun _ : Fin 1 => ModuleCat.of R f.range)).symm (.nil _)

end

section

variable {Q : Type u} [CommRing Q]

/-- A finite module over Q/(x) of ambient projective dimension at most one admits a
single reduction of syzygy order one to a projective module. The two short exact
sequences come from Eisenbud's matrix factorization construction
([Trans. AMS 260 (1980)](https://doi.org/10.1090/S0002-9947-1980-0570778-7)). -/
theorem exists_reducingSequence_of_hypersurface_ambient_dimension_one
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M]
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) 1) :
    ∃ P : ModuleCat.{u} (Q ⧸ Ideal.span {x}), IsReducingSequence M [1] P ∧ Projective P := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module Q M := (U.obj M).isModule
  have : IsScalarTower Q A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Q M := Module.Finite.trans A M
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' Q M
  let K := ModuleCat.of Q f.ker
  have : Projective K := (projective_iff_hasProjectiveDimensionLE_zero K).2
    (((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff 0 inferInstance).1 hd)
  have : Module.Projective Q f.ker := K.projective_of_module_projective
  let i := f.ker.subtype
  obtain ⟨g, hig, hgi, ⟨e⟩⟩ := exists_hypersurface_factorization_of_presentation x i
    f.ker.injective_subtype f f.exact_subtype_ker_map hf
  let coords := ((QuotSMulTop.equivQuotTensor x (Fin r → Q)).extendScalarsOfSurjective
    (S := A) Ideal.Quotient.mk_surjective).trans (TensorProduct.piScalarRight Q A A (Fin r))
  have : Module.Projective A (QuotSMulTop x f.ker) := Module.Projective.of_equiv'
    ((QuotSMulTop.equivQuotTensor x f.ker).extendScalarsOfSurjective (S := A) Ideal.Quotient.mk_surjective).symm
  exact ⟨_, reducingSequence_of_exact_pair coords (quotientScalarMap x i) (quotientScalarMap x g)
    (exact_quotientScalarMap_of_factorization x i g hig hgi (Module.Flat.isSMulRegular_of_isRegular hx))
    (exact_quotientScalarMap_of_factorization x g i hgi hig (Module.Flat.isSMulRegular_of_isRegular hx)) M e,
    (ModuleCat.of A (QuotSMulTop x f.ker)).projective_of_categoryTheory_projective⟩

/-- For a module over Q/(x), each finite free syzygy lowers an ambient dimension
bound by one until it reaches one. -/
theorem IsFiniteFreeSyzygy.hypersurface_ambient_dimension (x : Q) (hx : IsRegular x)
    {M K : ModuleCat.{u} (Q ⧸ Ideal.span {x})} {c : ℕ} (syz : IsFiniteFreeSyzygy M c K)
    (d : ℕ) (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) (c + d + 1)) :
    HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj K) (d + 1) := by
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  induction syz generalizing d with
  | zero => simpa using hd
  | @step c r Y K prev f hf e ih =>
    have hY := ih (d + 1) ((show c + 1 + d + 1 = c + (d + 1) + 1 by omega) ▸ hd)
    have : HasProjectiveDimensionLT (f.shortComplexKer.map U).X₂ 2 := hypersurface_free_cover_dimension x hx r
    have : HasProjectiveDimensionLE (U.obj (ModuleCat.of _ f.ker)) (d + 1) :=
      ((LinearMap.shortExact_shortComplexKer hf).map_of_exact U).hasProjectiveDimensionLT_X₁
        (d + 2) (hasProjectiveDimensionLT_of_ge _ 2 (d + 2) (by omega)) hY
    exact ((Retract.ofIso e).map U).hasProjectiveDimensionLT (d + 2)

/-- If pd over Q is at most c+1, a c-th finite free syzygy over Q/(x) has a
single reduction of order one ending in a projective module. This constructs a
witness for the reducing-sequence criterion without any Ext vanishing hypothesis. -/
theorem exists_reducing_syzygy_of_hypersurface_ambient_dimension [IsNoetherianRing Q]
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] (c : ℕ)
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) (c + 1)) :
    ∃ K P : ModuleCat.{u} (Q ⧸ Ideal.span {x}),
      IsFiniteFreeSyzygy M c K ∧ IsReducingSequence K [1] P ∧ Projective P := by
  obtain ⟨K, hfin, syz⟩ := ARCReducing.exists_finiteFreeSyzygy M c
  obtain ⟨P, red, hp⟩ := exists_reducingSequence_of_hypersurface_ambient_dimension_one x hx K
    (syz.hypersurface_ambient_dimension x hx 0 (by simpa using hd))
  exact ⟨K, P, syz, red, hp⟩

/-- Every finite module over a hypersurface in a regular Noetherian ring admits a
finite free syzygy with a single reduction of order one ending in a projective module. -/
theorem exists_reducing_syzygy_of_regular_hypersurface [IsRegularRing Q]
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] :
    ∃ (c : ℕ) (K P : ModuleCat.{u} (Q ⧸ Ideal.span {x})),
      IsFiniteFreeSyzygy M c K ∧ IsReducingSequence K [1] P ∧ Projective P := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module Q M := (U.obj M).isModule
  have : IsScalarTower Q A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Q (U.obj M) := Module.Finite.trans A M
  obtain ⟨c, hd⟩ := exists_projectiveDimensionLE_of_regularRing (U.obj M)
  exact ⟨c, exists_reducing_syzygy_of_hypersurface_ambient_dimension x hx M c
    (hasProjectiveDimensionLT_of_ge _ (c + 1) (c + 2) (by omega))⟩

end


end ARCReducing

namespace SingleLemmaInquiry
open CategoryTheory CategoryTheory.Abelian ARCReducing
universe u

def LocalSequenceExists : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (X : ModuleCat.{u} A) [Module.Finite A X],
    (∀ i > 0, Subsingleton (Ext X (ModuleCat.of A A) i)) →
    (∀ i > 0, Subsingleton (Ext X X i)) →
    ∃ (c d : ℕ) (ss : List ℕ) (K Y : ModuleCat.{u} A),
      IsFiniteFreeSyzygy X c K ∧ IsReducingSequence K ss Y ∧ HasProjectiveDimensionLE Y d

theorem official_iff_localSequenceExists :
    (type_of% @AuslanderReiten.auslander_reiten.variants.commutative.{u}) ↔ LocalSequenceExists.{u} :=
  ARCReducing.general_iff_exists_reducing_syzygy

theorem sufficient (h : LocalSequenceExists.{u}) :
    type_of% @AuslanderReiten.auslander_reiten.variants.commutative.{u} :=
  official_iff_localSequenceExists.mpr h

end SingleLemmaInquiry

namespace ARCReducing
universe u
theorem official_commutative_iff_official_local_free :
    (type_of% @AuslanderReiten.auslander_reiten.variants.commutative.{u}) ↔
    (type_of% @AuslanderReiten.auslander_reiten.variants.local_free.{u}) := by
  constructor
  · intro H R _ _ M _ _ _ _ hMR hMM
    exact commutative_iff_local_free.1 H R M hMR hMM
  · intro H
    apply commutative_iff_local_free.2
    intro R _ _ _ M _ _ _ hMR hMM
    exact H R M hMR hMM
end ARCReducing


namespace ARCReducing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian IsLocalRing
open scoped TensorProduct Pointwise
universe u

section
variable {S U W Z : Type u} [CommRing S] [AddCommGroup U] [Module S U]
  [AddCommGroup W] [Module S W] [AddCommGroup Z] [Module S Z]
private noncomputable def quotientLift {f : U →ₗ[S] W} (hf : Function.Surjective f)
    (g : {g : U →ₗ[S] Z // f.ker ≤ g.ker}) : W →ₗ[S] Z :=
  (f.ker.liftQ g.val g.property).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap
private theorem quotientLift_apply {f : U →ₗ[S] W} (hf : Function.Surjective f)
    {g : U →ₗ[S] Z} (kills : f.ker ≤ g.ker) {x : U} :
    quotientLift hf ⟨g, kills⟩ (f x) = g x := by
  simp [quotientLift, LinearMap.quotKerEquivOfSurjective_symm_apply]
end

private theorem exists_cover_with_minimal_relations {R : Type u} [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f ∧
      ∀ (x : LinearMap.ker f) (i : Fin n), x.val i ∈ maximalIdeal R := by
  classical
  let k := ResidueField R
  let : Module.Free k (k ⊗[R] M) := Module.Free.of_divisionRing k _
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
  intro x i
  have hx : ∑ i, (x.val i) • v i = 0 := x.property
  have hsum : Fintype.linearCombination k (fun i => b i) (fun i => residue R (x.val i)) = 0 := by
    change ∑ i, (algebraMap R k (x.val i)) • b i = 0
    simpa only [map_sum, map_smul, map_zero, q, hv, algebraMap_smul] using congrArg q hx
  have hcoeff := (linearIndependent_iff_injective_fintypeLinearCombination.mp b.linearIndependent)
    (hsum.trans (map_zero _).symm)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hcoeff i)

private theorem finite_of_module_retract {R : Type u} [CommRing R] {X M : ModuleCat.{u} R}
    [Module.Finite R M] (s : Retract X M) : Module.Finite R X :=
  Module.Finite.of_surjective s.r.hom fun x => ⟨s.i x, ConcreteCategory.congr_hom s.retract x⟩

theorem IsFiniteFreeSyzygy.subsingleton_ext_target_shift {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K) (X : ModuleCat.{u} R) (p : ℕ)
    (hM : Subsingleton (Ext X M p))
    (hR : ∀ i, p < i → i ≤ p + d → Subsingleton (Ext X (ModuleCat.of R R) i)) :
    Subsingleton (Ext X K (p + d)) := by
  induction hK with
  | zero => exact hM
  | @step d n Y K prev f hf e ih =>
    apply (subsingleton_ext_iso_iff X e _).2
    have hY := ih fun i hi hj => hR i hi (by omega)
    have hF := subsingleton_ext_fin_power X (hR (p + d + 1) (by omega) (by omega)) n
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₁ X (LinearMap.shortExact_shortComplexKer hf)
      z (@Subsingleton.elim _ hF _ _) (rfl : (p + d) + 1 = _)
    rw [@Subsingleton.elim _ hY w 0, Ext.zero_comp]

theorem IsFiniteFreeSyzygy.subsingleton_ext_of_self_ext {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K) (p : ℕ)
    (hM : Subsingleton (Ext M M p))
    (hR : ∀ i, p < i → i ≤ p + d → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Subsingleton (Ext M K (p + d)) :=
  hK.subsingleton_ext_target_shift M p hM hR

section
variable {R : Type u} [CommRing R] 
theorem IsFiniteFreeSyzygy.projectiveDimensionLE_shift_iff {X K : ModuleCat.{u} R} {s : ℕ}
    (syz : IsFiniteFreeSyzygy X s K) (d : ℕ) :
    HasProjectiveDimensionLE X (s + d) ↔ HasProjectiveDimensionLE K d := by
  constructor
  · intro h
    apply HasProjectiveDimensionLT.mk
    intro i hi V z
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have := (syz.ext_source_shift_iff V j).1
      (HasProjectiveDimensionLT.subsingleton X (s + d + 1) _ (by omega) V)
    exact Subsingleton.elim z 0
  · intro h
    apply HasProjectiveDimensionLT.mk
    intro i hi V z
    let j := i - (s + 1)
    have eqn : s + (j + 1) = i := by dsimp [j]; omega
    have hh := (syz.ext_source_shift_iff V j).2
      (HasProjectiveDimensionLT.subsingleton K (d + 1) _ (by dsimp [j]; omega) V)
    have : Subsingleton (Ext X V i) := eqn ▸ hh
    exact Subsingleton.elim z 0
end

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private abbrev radicalLayer (R : Type u) [CommRing R] [IsLocalRing R]
    (V : Type u) [AddCommGroup V] [Module R V] : Submodule R V :=
  maximalIdeal R • ⊤

private structure MinimalPresentation (X : ModuleCat.{u} R) where
  rank : ℕ
  cover : (Fin rank → R) →ₗ[R] X
  onto : Function.Surjective cover
  minimal : LinearMap.ker cover ≤ radicalLayer R (Fin rank → R)

private noncomputable def minimalPresentation (X : ModuleCat.{u} R) [Module.Finite R X] :
    MinimalPresentation X := by
  classical
  have ex : Nonempty (MinimalPresentation X) := by
    obtain ⟨n, f, hf, hmin⟩ := exists_cover_with_minimal_relations X
    refine ⟨⟨n, f, hf, ?_⟩⟩
    intro v hv
    let b := Pi.basisFun R (Fin n)
    rw [← b.sum_repr v]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem_smul _ (show b i ∈ (⊤ : Submodule R _) from trivial)
    exact hmin ⟨v, hv⟩ i
  exact Classical.choice ex

private abbrev MinimalPresentation.syzygy {X : ModuleCat.{u} R} (P : MinimalPresentation X) :=
  ModuleCat.of R (LinearMap.ker P.cover)

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.rank_pos {X : ModuleCat.{u} R} [Nontrivial X]
    (P : MinimalPresentation X) : 0 < P.rank := by
  by_contra! hz
  have e : IsEmpty (Fin P.rank) := by rw [Nat.eq_zero_of_le_zero hz]; infer_instance
  have : Subsingleton X := P.onto.subsingleton
  exact not_subsingleton X this

private structure FiniteStage (R : Type u) [CommRing R] where
  obj : ModuleCat.{u} R
  [finite : Module.Finite R obj]

attribute [local instance] FiniteStage.finite

private noncomputable def minimalStage (M : ModuleCat.{u} R) [Module.Finite R M] : ℕ → FiniteStage R
  | 0 => ⟨M⟩
  | n + 1 => ⟨(minimalPresentation (minimalStage M n).obj).syzygy⟩

private noncomputable abbrev stageModule (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :=
  (minimalStage M n).obj

private noncomputable abbrev stageCover (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :=
  minimalPresentation (stageModule M n)

private theorem finiteFreeSyzygy_stage (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    IsFiniteFreeSyzygy M n (stageModule M n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .step ih (stageCover M n).cover (stageCover M n).onto (Iso.refl _)

private theorem MinimalPresentation.invertible_lift {X : ModuleCat.{u} R} (P : MinimalPresentation X)
    (t : (Fin P.rank → R) →ₗ[R] (Fin P.rank → R)) (ht : P.cover.comp t = P.cover) :
    Function.Bijective t := by
  apply IsNoetherian.bijective_of_surjective_endomorphism
  apply t.surjective_of_surjective_comp_mkQ (maximalIdeal R)
    (ge_of_eq ((Ideal.jacobson_bot (R := R)).trans (ringJacobson_eq_maximalIdeal R)))
  intro v
  obtain ⟨x, rfl⟩ := (radicalLayer R (Fin P.rank → R)).mkQ_surjective v
  refine ⟨x, (Submodule.Quotient.eq _).mpr (P.minimal ?_)⟩
  change P.cover (t x - x) = 0
  rw [map_sub, show P.cover (t x) = P.cover x from LinearMap.congr_fun ht x, sub_self]

private theorem MinimalPresentation.kernel_retract {X Y : ModuleCat.{u} R}
    (P : MinimalPresentation X) (r : Retract X Y) {n : ℕ}
    (f : (Fin n → R) →ₗ[R] Y) (hf : Function.Surjective f) :
    Nonempty (Retract P.syzygy (ModuleCat.of R f.ker)) := by
  obtain ⟨i, hi⟩ := Module.projective_lifting_property f (r.i.hom.comp P.cover) hf
  obtain ⟨p, hp⟩ := Module.projective_lifting_property P.cover (r.r.hom.comp f) P.onto
  have ri (v : X) : r.r.hom (r.i.hom v) = v := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) v
  let t := p.comp i
  have ht : P.cover.comp t = P.cover := by
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun hp (i x)).trans
      ((congrArg r.r.hom (LinearMap.congr_fun hi x)).trans (ri _))
  let e := LinearEquiv.ofBijective t (P.invertible_lift t ht)
  have inv (v) : P.cover (e.symm v) = P.cover v := by
    have eqn := LinearMap.congr_fun ht (e.symm v)
    change P.cover (e (e.symm v)) = _ at eqn
    simpa using eqn.symm
  let first : P.cover.ker →ₗ[R] f.ker := (i.comp P.cover.ker.subtype).codRestrict _ fun x => by
    change f (i x.val) = 0
    rw [show f (i x.val) = r.i.hom (P.cover x.val) from LinearMap.congr_fun hi _, x.property, map_zero]
  let back : f.ker →ₗ[R] P.cover.ker := ((e.symm.toLinearMap.comp p).comp f.ker.subtype).codRestrict _ fun x => by
    change P.cover (e.symm (p x.val)) = 0
    rw [inv, show P.cover (p x.val) = r.r.hom (f x.val) from LinearMap.congr_fun hp _, x.property, map_zero]
  refine ⟨⟨ModuleCat.ofHom first, ModuleCat.ofHom back, ?_⟩⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (e.symm_apply_apply x.val)

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.extend {X V : ModuleCat.{u} R} (P : MinimalPresentation X)
    (h : Subsingleton (Ext X V 1)) :
    Function.Surjective (LinearMap.lcomp R V (LinearMap.ker P.cover).subtype) := by
  intro g
  obtain ⟨v, hv⟩ := (ext_one_iff_extend V (LinearMap.shortExact_shortComplexKer P.onto)).1 h
    (ModuleCat.ofHom g)
  exact ⟨v.hom, congrArg (fun z => z.hom) hv⟩

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.image_in_radical {X V : ModuleCat.{u} R} (P : MinimalPresentation X)
    (h : Subsingleton (Ext X V 1)) (g : P.syzygy →ₗ[R] V) (x : P.syzygy) :
    g x ∈ radicalLayer R V := by
  obtain ⟨v, rfl⟩ := P.extend h g
  exact Submodule.smul_top_le_comap_smul_top (maximalIdeal R) v (P.minimal x.property)

end
def SatisfiesGeneralizedAuslanderReiten (R : Type u) [CommRing R] [IsNoetherianRing R] : Prop :=
  ∀ (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ),
    (∀ i > d, Subsingleton (Ext M (ModuleCat.of R R) i)) →
    (∀ i > d, Subsingleton (Ext M M i)) → HasProjectiveDimensionLE M d

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] FiniteStage.finite

/-- A nontrivial internal ideal decomposition of the maximal ideal. -/
structure MaximalIdealDecomposition (R : Type u) [CommRing R] [IsLocalRing R] where
  I : Ideal R
  J : Ideal R
  disjoint : Disjoint I J
  sup_eq : I ⊔ J = maximalIdeal R
  left_ne_bot : I ≠ ⊥
  right_ne_bot : J ≠ ⊥

private def MaximalIdealDecomposition.swap (D : MaximalIdealDecomposition R) : MaximalIdealDecomposition R :=
  ⟨D.J, D.I, D.disjoint.symm, (sup_comm D.J D.I).trans D.sup_eq, D.right_ne_bot, D.left_ne_bot⟩

omit [IsNoetherianRing R] in
private theorem MaximalIdealDecomposition.cross {D : MaximalIdealDecomposition R}
    {x y : R} (hx : x ∈ D.I) (hy : y ∈ D.J) : x * y = 0 :=
  (Submodule.disjoint_def.mp D.disjoint) _ (D.I.mul_mem_right y hx) (D.J.mul_mem_left x hy)

private def MaximalIdealDecomposition.addMap (D : MaximalIdealDecomposition R) :
    (D.I × D.J) →ₗ[R] maximalIdeal R :=
  (D.I.subtype.coprod D.J.subtype).codRestrict _ fun x =>
    D.sup_eq ▸ Submodule.add_mem_sup x.1.property x.2.property

private noncomputable def MaximalIdealDecomposition.parts (D : MaximalIdealDecomposition R) :
    maximalIdeal R ≃ₗ[R] (D.I × D.J) := (LinearEquiv.ofBijective D.addMap (by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h : x.1.val + x.2.val = 0 := congrArg Subtype.val hx
    have hl : x.1.val = 0 := (Submodule.disjoint_def.mp D.disjoint) _ x.1.property
      (by rw [eq_neg_of_add_eq_zero_left h]; exact D.J.neg_mem x.2.property)
    exact Prod.ext (Subtype.ext hl) (Subtype.ext (by change x.2.val = 0; simpa only [hl, zero_add] using h))
  · intro x
    have hx : x.val ∈ D.I ⊔ D.J := D.sup_eq.ge x.property
    obtain ⟨a, ha, b, hb, eqn⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext eqn⟩)).symm

omit [IsNoetherianRing R] in
private theorem MaximalIdealDecomposition.sum_parts (D : MaximalIdealDecomposition R) (x : maximalIdeal R) :
    ((D.parts x).1 : R) + (D.parts x).2 = x := congrArg Subtype.val (D.parts.symm_apply_apply x)

omit [IsNoetherianRing R] in
private theorem MaximalIdealDecomposition.parts_left (D : MaximalIdealDecomposition R) (x : maximalIdeal R)
    (hx : x.val ∈ D.I) : (D.parts x).1.val = x.val := by
  have h : D.parts.symm (⟨x.val, hx⟩, 0) = x := Subtype.ext (add_zero _)
  have he : D.parts x = (⟨x.val, hx⟩, 0) := (congrArg D.parts h).symm.trans (D.parts.apply_symm_apply _)
  exact congrArg (fun z : D.I × D.J => z.1.val) he

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.coordinate_mem {X : ModuleCat.{u} R} (P : MinimalPresentation X)
    (x : P.cover.ker) (i : Fin P.rank) : x.val i ∈ maximalIdeal R := by
  have h := Submodule.smul_top_le_comap_smul_top (maximalIdeal R) (LinearMap.proj (R := R) (φ := fun _ : Fin P.rank => R) i) (P.minimal x.property)
  change x.val i ∈ (maximalIdeal R • (⊤ : Ideal R)) at h
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using h

private def MinimalPresentation.coordRad {X : ModuleCat.{u} R} (P : MinimalPresentation X)
    (i : Fin P.rank) : P.cover.ker →ₗ[R] maximalIdeal R :=
  ((LinearMap.proj i).comp P.cover.ker.subtype).codRestrict _ fun x => P.coordinate_mem x i

omit [IsNoetherianRing R] [IsLocalRing R] in
private theorem coords_mem_of_map {n m : ℕ} (f : (Fin n → R) →ₗ[R] (Fin m → R))
    (I : Ideal R) {x : Fin n → R} (hx : ∀ i, x i ∈ I) (j : Fin m) : f x j ∈ I := by
  let b := Pi.basisFun R (Fin n)
  have h := congrArg (fun y => f y j) (b.sum_repr x)
  rw [← h, map_sum, Finset.sum_apply]
  exact I.sum_mem fun i _ => by
    rw [map_smul]
    exact I.mul_mem_right _ (hx i)

private theorem MaximalIdealDecomposition.ideal_not_projective (D : MaximalIdealDecomposition R) :
    ¬ Module.Projective R D.I := by
  intro hp
  have : Nontrivial D.I := not_subsingleton_iff_nontrivial.mp fun h => D.left_ne_bot (Submodule.subsingleton_iff_eq_bot.mp h)
  let : Module.Free R D.I := Module.free_of_flat_of_isLocalRing
  have h : D.J ≤ Module.annihilator R D.I := fun r hr => Module.mem_annihilator.mpr fun x =>
    Subtype.ext (D.swap.cross hr x.property)
  exact D.right_ne_bot (le_bot_iff.mp (h.trans_eq (Module.annihilator_eq_bot.mpr inferInstance)))

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.split_second_kernel {M : ModuleCat.{u} R}
    (D : MaximalIdealDecomposition R) (P : MinimalPresentation M) (Q : MinimalPresentation P.syzygy)
    (nzK : Nontrivial Q.syzygy) :
    ∃ W : ModuleCat.{u} R, Nontrivial W ∧ Nonempty (Retract W Q.syzygy) ∧
      (D.I ≤ Module.annihilator R W ∨ D.J ≤ Module.annihilator R W) := by
  let L : Submodule R Q.syzygy :=
    { carrier := {x | ∀ i, x.val i ∈ D.I}
      zero_mem' := fun _ => D.I.zero_mem
      add_mem' := fun hx hy i => D.I.add_mem (hx i) (hy i)
      smul_mem' := fun r _ hx i => D.I.mul_mem_left r (hx i) }
  let l : Q.syzygy →ₗ[R] (Fin Q.rank → R) := LinearMap.pi fun i =>
    D.I.subtype.comp ((LinearMap.fst R D.I D.J).comp (D.parts.toLinearMap.comp (Q.coordRad i)))
  have hl (x : Q.syzygy) (i : Fin Q.rank) : l x i ∈ D.I := (D.parts (Q.coordRad i x)).1.property
  have hr (x : Q.syzygy) (i : Fin Q.rank) : (x.val - l x) i ∈ D.J := by
    have h := D.sum_parts (Q.coordRad i x)
    change (l x i) + ((D.parts (Q.coordRad i x)).2 : R) = x.val i at h
    change x.val i - l x i ∈ D.J
    rw [← h, add_sub_cancel_left]
    exact (D.parts (Q.coordRad i x)).2.property
  let f := P.cover.ker.subtype.comp Q.cover
  have hker (x : Q.syzygy) : l x ∈ Q.cover.ker := by
    apply Subtype.ext
    funext j
    change f (l x) j = 0
    apply Submodule.disjoint_def.mp D.disjoint _ (coords_mem_of_map f D.I (hl x) j)
    have h := coords_mem_of_map f D.J (hr x) j
    have hz : f x.val = 0 := by change P.cover.ker.subtype (Q.cover x.val) = 0; rw [x.property, map_zero]
    rw [map_sub, hz, zero_sub, Pi.neg_apply, neg_mem_iff] at h
    exact h
  let proj : Q.syzygy →ₗ[R] L := (l.codRestrict Q.cover.ker hker).codRestrict L fun x => hl x
  rcases subsingleton_or_nontrivial L with zero | nz
  · refine ⟨Q.syzygy, inferInstance, ⟨Retract.ofIso (Iso.refl _)⟩, Or.inl ?_⟩
    intro a ha
    apply Module.mem_annihilator.mpr
    intro x
    apply Subtype.ext
    funext i
    have z : l x i = 0 := congrArg (fun w : L => w.val.val i) (Subsingleton.elim (proj x) 0)
    have hh := hr x i
    change x.val i - l x i ∈ D.J at hh
    rw [z, sub_zero] at hh
    exact D.cross ha hh
  · refine ⟨ModuleCat.of R L, nz, ⟨⟨ModuleCat.ofHom L.subtype, ModuleCat.ofHom proj, ?_⟩⟩, Or.inr ?_⟩
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact D.parts_left (Q.coordRad i x.val) (x.property i)
    · intro a ha
      apply Module.mem_annihilator.mpr
      intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact D.swap.cross ha (x.property i)

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.ideal_retract {W : ModuleCat.{u} R} [Nontrivial W]
    (D : MaximalIdealDecomposition R) (P : MinimalPresentation W) (ann : D.I ≤ Module.annihilator R W) :
    Nonempty (Retract (ModuleCat.of R D.I) P.syzygy) := by
  let i : Fin P.rank := ⟨0, P.rank_pos⟩
  let b := Pi.basisFun R (Fin P.rank)
  let inc := (LinearMap.toSpanSingleton R _ (b i)).comp D.I.subtype
  have hk (a : D.I) : inc a ∈ P.cover.ker := by
    change P.cover (a.val • b i) = 0
    rw [map_smul]
    exact Module.mem_annihilator.mp (ann a.property) _
  let back := (LinearMap.fst R D.I D.J).comp (D.parts.toLinearMap.comp (P.coordRad i))
  refine ⟨⟨ModuleCat.ofHom (inc.codRestrict _ hk), ModuleCat.ofHom back, ModuleCat.hom_ext (LinearMap.ext fun a => ?_)⟩⟩
  apply Subtype.ext
  have ev : (inc a) i = a.val := by simp [inc, b, LinearMap.toSpanSingleton_apply, Pi.basisFun_apply]
  have mem : (inc a) i ∈ D.I := by rw [ev]; exact a.property
  exact (D.parts_left (P.coordRad i ⟨inc a, hk a⟩) mem).trans ev

/-- A common retract of stages `a` and `a+d+1` must be projective if the
indicated self-Ext vanishes. Only degrees strictly above `d+1` against the
ring are needed. When `a=0` there is no condition on Ext against the ring. -/
theorem projective_common_retract_of_syzygies {S : Type u} [CommRing S]
    {M A B W : ModuleCat.{u} S} {a d : ℕ} (hA : IsFiniteFreeSyzygy M a A)
    (hB : IsFiniteFreeSyzygy M (a+d+1) B) (rA : Retract W A) (rB : Retract W B)
    (hM : Subsingleton (Ext M M (d+1)))
    (hR : ∀ i, d+1 < i → i ≤ a+d+1 → Subsingleton (Ext M (ModuleCat.of S S) i)) :
    Module.Projective S W := by
  have hv := hA.subsingleton_ext_of_self_ext (d+1) hM (fun i hi upper => hR i hi (by omega))
  rw [show d+1+a = a+d+1 by omega] at hv
  have hw : Subsingleton (Ext M W (a+d+1)) := subsingleton_of_group_retract (rA.map (extFunctorObj M _)) hv
  exact hB.projective_retract_of_ext_vanishing rB hw

private theorem MaximalIdealDecomposition.next_retract (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] {W : ModuleCat.{u} R} [Nontrivial W] {n : ℕ}
    (r : Retract W (stageModule M n)) (ann : D.I ≤ Module.annihilator R W) :
    Nonempty (Retract (ModuleCat.of R D.I) (stageModule M (n+1))) := by
  let : Module.Finite R W := finite_of_module_retract r
  let P := minimalPresentation W
  exact ⟨(P.ideal_retract D ann).some.trans (P.kernel_retract r (stageCover M n).cover (stageCover M n).onto).some⟩

private theorem MaximalIdealDecomposition.alternate (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] {n : ℕ}
    (r : Retract (ModuleCat.of R D.I) (stageModule M n)) :
    Nonempty (Retract (ModuleCat.of R D.J) (stageModule M (n+1))) := by
  have : Nontrivial (ModuleCat.of R D.I) := not_subsingleton_iff_nontrivial.mp
    fun h => D.left_ne_bot (Submodule.subsingleton_iff_eq_bot.mp h)
  exact D.swap.next_retract M r (fun x hx => Module.mem_annihilator.mpr fun y => Subtype.ext (D.swap.cross hx y.property))

private theorem MaximalIdealDecomposition.recurrent_ideal (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] {n : ℕ} (r : Retract (ModuleCat.of R D.I) (stageModule M n)) (t : ℕ) :
    Nonempty (Retract (ModuleCat.of R D.I) (stageModule M (n+2*t))) := by
  induction t with
  | zero => simpa using (Nonempty.intro r)
  | succ t ih =>
    rw [show n+2*(t+1) = (n+2*t+1)+1 by omega]
    exact D.swap.alternate M (D.alternate M ih.some).some

private theorem recurrent_ideal_of_second_syzygy (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial (stageModule M 2)] :
    ∃ H : MaximalIdealDecomposition R, (H = D ∨ H = D.swap) ∧
      Nonempty (Retract (ModuleCat.of R H.I) (stageModule M 3)) := by
  have : Nontrivial (stageCover M 1).syzygy := ‹Nontrivial (stageModule M 2)›
  obtain ⟨W, nz, ⟨r⟩, left | right⟩ := (stageCover M 0).split_second_kernel D (stageCover M 1) this
  · exact ⟨D, Or.inl rfl, D.next_retract M r left⟩
  · exact ⟨D.swap, Or.inr rfl, D.swap.next_retract M r right⟩

private theorem second_stage_nontrivial (M : ModuleCat.{u} R) [Module.Finite R M]
    (hn : ¬ HasProjectiveDimensionLE M 1) : Nontrivial (stageModule M 2) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  let Q := stageCover M 1
  have hz : Subsingleton Q.cover.ker := h
  let : Module.Projective R (stageModule M 1) := Module.Projective.of_equiv' (LinearEquiv.ofBijective Q.cover
    ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hz), Q.onto⟩)
  let : Projective (stageModule M 1) := (stageModule M 1).projective_of_categoryTheory_projective
  exact hn (((finiteFreeSyzygy_stage M 1).projectiveDimensionLE_shift_iff 0).2
    ((projective_iff_hasProjectiveDimensionLE_zero _).1 this))

/-- Over a local ring with maximal ideal an internal direct sum of two
nonzero ideals, the summands alternate in successive syzygies starting in
degree three for modules of projective dimension greater than one.
Compare the syzygy decompositions of Dress–Krämer as used by Nasseh and
Sather-Wagstaff, https://arxiv.org/abs/1603.05711, and the direct-summand
results of Nasseh and Takahashi, https://arxiv.org/abs/1704.00719. -/
theorem alternating_ideal_retracts_of_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M]
    (hn : ¬ HasProjectiveDimensionLE M 1) :
    ∃ A B : Ideal R, ((A = D.I ∧ B = D.J) ∨ (A = D.J ∧ B = D.I)) ∧ ¬ Module.Projective R A ∧
      ∀ t : ℕ, ∃ K L : ModuleCat.{u} R, IsFiniteFreeSyzygy M (3+2*t) K ∧
        IsFiniteFreeSyzygy M (4+2*t) L ∧ Nonempty (Retract (ModuleCat.of R A) K) ∧
        Nonempty (Retract (ModuleCat.of R B) L) := by
  let := second_stage_nontrivial M hn
  obtain ⟨H, orient, ⟨r⟩⟩ := recurrent_ideal_of_second_syzygy D M
  refine ⟨H.I, H.J, ?_, H.ideal_not_projective, fun t => ?_⟩
  · rcases orient with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rt⟩ := H.recurrent_ideal M r t
    refine ⟨_, _, finiteFreeSyzygy_stage M (3+2*t), finiteFreeSyzygy_stage M (4+2*t), ⟨rt⟩, ?_⟩
    rw [show 4+2*t = (3+2*t)+1 by omega]
    exact H.alternate M rt

/-- Over a fiber product, one even self-Ext degree and the next three
degrees against the ring detect whether the projective dimension is at most
one. The positive even degree can be chosen arbitrarily far out. -/
theorem projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M] (q : ℕ) :
    HasProjectiveDimensionLE M 1 ↔ Subsingleton (Ext M M (2*(q+1))) ∧
      (∀ i, 2*(q+1) < i → i ≤ 2*(q+1)+3 → Subsingleton (Ext M (ModuleCat.of R R) i)) := by
  constructor
  · intro pd
    exact ⟨HasProjectiveDimensionLT.subsingleton M 2 _ (by omega) _,
      fun i hi _ => HasProjectiveDimensionLT.subsingleton M 2 i (by omega) _⟩
  · rintro ⟨self, ringVan⟩
    by_contra hn
    obtain ⟨A, _, _, nonproj, occ⟩ := alternating_ideal_retracts_of_decomposable_maximalIdeal D M hn
    obtain ⟨X, _, syz, _, ⟨r⟩, _⟩ := occ 0
    obtain ⟨Y, _, rep, _, ⟨s⟩, _⟩ := occ (q+1)
    apply nonproj
    exact projective_common_retract_of_syzygies (a := 3) (d := 2*q+1) (by simpa using syz)
      rep r s
      self (fun i hi hb => ringVan i (by omega) (by omega))

/-- Ordinary ARC for a Noetherian local ring whose maximal ideal decomposes. -/
theorem commutative_of_decomposable_maximalIdeal (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  intro hR hM
  have pd := (projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal D M 0).2
    ⟨hM 2 (by decide), fun i hi _ => hR i (by omega)⟩
  exact (projective_iff_ext_vanishing_of_projectiveDimensionLE M 1 pd).2 fun i hi _ => hR i hi

/-- Generalized ARC over a local ring with decomposable maximal ideal. -/
theorem generalizedAuslanderReiten_of_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) : SatisfiesGeneralizedAuslanderReiten R := by
  intro M _ d ringVan self
  cases d with
  | zero =>
    have : Module.Projective R M := commutative_of_decomposable_maximalIdeal D M ringVan self
    exact (projective_iff_hasProjectiveDimensionLE_zero M).1 M.projective_of_categoryTheory_projective
  | succ d =>
    have := (projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal D M (d+1)).2
      ⟨self _ (by omega), fun i hi _ => ringVan i (by omega)⟩
    exact hasProjectiveDimensionLT_of_ge M 2 _ (by omega)

end


section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] FiniteStage.finite

/-- A Burch submodule has an element of the ambient module whose maximal-ideal
multiples lie in the submodule, with at least one lying outside its radical.
This is the elementwise form of the definition of Dey and Kobayashi,
*Vanishing of (co)homology of Burch and related submodules*, §3,
https://arxiv.org/abs/2201.01023. -/
def IsBurchSubmodule {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) : Prop :=
  ∃ z : V, (∀ r ∈ maximalIdeal R, r • z ∈ N) ∧
    ∃ a ∈ maximalIdeal R, a • z ∉ maximalIdeal R • N

/-- The two consecutive positive Ext groups in Dey–Kobayashi, Proposition
3.16(2), detect projectivity in degree zero. The argument extends a map on
the second kernel and then uses minimality on the first kernel. -/
private theorem projective_of_burch_ext_one_two (M : ModuleCat.{u} R) [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    (h₁ : Subsingleton (Ext M (ModuleCat.of R N) 1)) (h₂ : Subsingleton (Ext M (ModuleCat.of R N) 2)) :
    Module.Projective R M := by
  classical
  obtain ⟨z, hz, a, ha, outside⟩ := burch
  let P := stageCover M 0
  let K := stageModule M 1
  let Q := stageCover M 1
  rcases subsingleton_or_nontrivial K with zero | nz
  · have hk : Subsingleton P.cover.ker := zero
    exact Module.Projective.of_equiv' (LinearEquiv.ofBijective P.cover
      ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hk), P.onto⟩)
  exfalso
  let i : Fin Q.rank := ⟨0, Q.rank_pos⟩
  let f : (Fin Q.rank → R) →ₗ[R] V := (LinearMap.toSpanSingleton R V z).comp (LinearMap.proj i)
  let restricted : Q.cover.ker →ₗ[R] N := (f.comp Q.cover.ker.subtype).codRestrict N fun x =>
    hz _ (Q.coordinate_mem x i)
  have hK : Subsingleton (Ext K (ModuleCat.of R N) 1) := ((finiteFreeSyzygy_stage M 1).ext_source_shift_iff _ 0).1 h₂
  obtain ⟨g, hg⟩ := Q.extend hK restricted
  let diff := f - N.subtype.comp g
  have kills : Q.cover.ker ≤ diff.ker := by
    intro x hx
    change f x - (g x).val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hg ⟨x,hx⟩)).symm
  let θ : K →ₗ[R] V := quotientLift Q.onto ⟨diff,kills⟩
  have lift (v : Fin Q.rank → R) : θ (Q.cover v) = f v - (g v).val :=
    quotientLift_apply Q.onto kills
  have into (v : K) : a • θ v ∈ N := by
    obtain ⟨w, rfl⟩ := Q.onto v
    rw [lift, smul_sub]
    apply N.sub_mem _ (N.smul_mem a (g w).property)
    change a • (w i • z) ∈ N
    rw [smul_comm a (w i)]
    exact N.smul_mem (w i) (hz a ha)
  let u : K →ₗ[R] N := (a • θ).codRestrict N into
  let e := Pi.basisFun R (Fin Q.rank) i
  have hrad := P.image_in_radical h₁ u (Q.cover e)
  have hbase := (Submodule.mem_smul_top_iff (I := maximalIdeal R) N (u (Q.cover e))).1 hrad
  change a • θ (Q.cover e) ∈ maximalIdeal R • N at hbase
  have fe : f e = z := by simp [f,e, LinearMap.toSpanSingleton_apply, Pi.basisFun_apply]
  rw [lift, fe, smul_sub] at hbase
  apply outside
  simpa only [sub_add_cancel] using (maximalIdeal R • N).add_mem hbase (Submodule.smul_mem_smul ha (g e).property)

/-- Dey–Kobayashi, Proposition 3.16(2), in every degree. Two adjacent
Ext groups into a Burch submodule test the projective dimension of the
source even when the source and ambient module are unrelated. -/
theorem projectiveDimensionLE_iff_two_ext_burch (M : ModuleCat.{u} R) [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R N) (d+1)) ∧
      Subsingleton (Ext M (ModuleCat.of R N) (d+2)) := by
  constructor
  · intro hd
    exact ⟨HasProjectiveDimensionLT.subsingleton M (d+1) _ le_rfl _,
      HasProjectiveDimensionLT.subsingleton M (d+1) _ (by omega) _⟩
  · rintro ⟨first, second⟩
    let K := stageModule M d
    let syz := finiteFreeSyzygy_stage M d
    let : Module.Projective R K := projective_of_burch_ext_one_two K N burch
      ((syz.ext_source_shift_iff _ 0).1 first) ((syz.ext_source_shift_iff _ 1).1 second)
    let : Projective K := K.projective_of_categoryTheory_projective
    exact (syz.projectiveDimensionLE_shift_iff 0).2 ((projective_iff_hasProjectiveDimensionLE_zero K).1 this)

/-- A nonzero maximal-ideal multiple of a finite submodule is Burch in
the same ambient module. -/
theorem isBurchSubmodule_maximalIdeal_smul {V : Type u} [AddCommGroup V] [Module R V]
    (L : Submodule R V) (fin : L.FG) (nz : maximalIdeal R • L ≠ ⊥) :
    IsBurchSubmodule (maximalIdeal R • L) := by
  let m := maximalIdeal R
  let N := m • L
  have finite : N.FG := fin.smul (IsNoetherian.noetherian m)
  by_contra no
  apply nz
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m N finite _ (le_of_eq ((Ideal.jacobson_bot (R := R)).trans (ringJacobson_eq_maximalIdeal R)).symm)
  apply Submodule.smul_le.mpr
  intro a ha x hx
  by_contra h
  exact no ⟨x, fun r hr => Submodule.smul_mem_smul hr hx, a, ha, h⟩

/-- Dimension shifting makes a Burch summand of a syzygy a test on two
self-Ext degrees of the original module. At stage zero no ring-Ext input is
required. -/
theorem projectiveDimensionLE_of_burch_syzygy_retract {M K : ModuleCat.{u} R} [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    {s : ℕ} (syz : IsFiniteFreeSyzygy M s K) (r : Retract (ModuleCat.of R N) K) (d : ℕ)
    (hR : ∀ p, d+1 ≤ p → p ≤ d+2 → ∀ i, p < i → i ≤ p+s → Subsingleton (Ext M (ModuleCat.of R R) i))
    (h₁ : Subsingleton (Ext M M (d+1))) (h₂ : Subsingleton (Ext M M (d+2))) :
    HasProjectiveDimensionLE M (s+d) := by
  have test (p : ℕ) (lower : d+1 ≤ p) (upper : p ≤ d+2) (van : Subsingleton (Ext M M p)) :
      Subsingleton (Ext M (ModuleCat.of R N) (s+p)) := by
    rw [Nat.add_comm s]
    exact subsingleton_of_group_retract (r.map (extFunctorObj M _))
      (syz.subsingleton_ext_of_self_ext p van (hR p lower upper))
  exact (projectiveDimensionLE_iff_two_ext_burch M N burch (s+d)).2
    ⟨test (d+1) le_rfl (by omega) h₁, test (d+2) (by omega) le_rfl h₂⟩

/-- A Burch summand at an arbitrary syzygy stage gives a finite ARC test:
only degrees one and two of self-Ext are used, regardless of that stage. -/
theorem projective_of_burch_retract_of_syzygy {M K : ModuleCat.{u} R} [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    {s : ℕ} (syz : IsFiniteFreeSyzygy M s K) (r : Retract (ModuleCat.of R N) K)
    (hR : ∀ i, 0 < i → i ≤ s+2 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (h₁ : Subsingleton (Ext M M 1)) (h₂ : Subsingleton (Ext M M 2)) : Module.Projective R M := by
  have pd := projectiveDimensionLE_of_burch_syzygy_retract N burch syz r 0
    (fun p lower upper i hl hu => hR i (by omega) (by omega)) h₁ h₂
  exact (projective_iff_ext_vanishing_of_projectiveDimensionLE M s pd).2 fun i hi hl => hR i hi (by omega)

/-- With vanishing against the ambient module, two adjacent degrees into
a Burch quotient detect the projective dimension of the source. -/
theorem projectiveDimensionLE_iff_two_ext_burch_quotient (M V : ModuleCat.{u} R) [Module.Finite R M]
    (N : Submodule R V) (burch : IsBurchSubmodule N) (d : ℕ)
    (middle : ∀ i, d ≤ i → i ≤ d+2 → Subsingleton (Ext M V i)) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R (V ⧸ N)) d) ∧
      Subsingleton (Ext M (ModuleCat.of R (V ⧸ N)) (d+1)) := by
  let U := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
  have hU := ModuleCat.shortComplex_shortExact U (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective
  exact (projectiveDimensionLE_iff_two_ext_burch M N burch d).trans (and_congr
    (subsingleton_ext_iff_of_shortExact_target M hU d (middle d le_rfl (by omega)) (middle _ (by omega) (by omega)))
    (subsingleton_ext_iff_of_shortExact_target M hU (d+1) (middle _ (by omega) (by omega)) (middle _ (by omega) (by omega))))

/-- The source projective dimension is detected by the same two degrees
into every nonzero positive maximal-ideal power. -/
theorem projectiveDimensionLE_iff_two_ext_maximalIdeal_pow (M : ModuleCat.{u} R) [Module.Finite R M]
    (p : ℕ) (hn : maximalIdeal R ^ (p+1) ≠ ⊥) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R ↥(maximalIdeal R ^ (p+1) : Ideal R)) (d+1)) ∧
      Subsingleton (Ext M (ModuleCat.of R ↥(maximalIdeal R ^ (p+1) : Ideal R)) (d+2)) := by
  have eqn : maximalIdeal R • (maximalIdeal R ^ p : Ideal R) = maximalIdeal R ^ (p+1) := by
    rw [Ideal.smul_eq_mul, pow_succ']
  have burch := isBurchSubmodule_maximalIdeal_smul (R := R) (maximalIdeal R ^ p)
    (IsNoetherian.noetherian _) (eqn ▸ hn)
  rw [eqn] at burch
  exact projectiveDimensionLE_iff_two_ext_burch M _ burch d

/-- For modules satisfying Ext-vanishing against the ring, consecutive
vanishings into any nonzero infinitesimal thickening of the residue field
detect a homological dimension bound. -/
theorem projectiveDimensionLE_iff_two_ext_residue_thickening (M : ModuleCat.{u} R) [Module.Finite R M]
    (p : ℕ) (hn : maximalIdeal R ^ (p+1) ≠ ⊥) (d : ℕ)
    (hR : ∀ i, d ≤ i → i ≤ d+2 → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    HasProjectiveDimensionLE M d ↔
      Subsingleton (Ext M (ModuleCat.of R (R ⧸ maximalIdeal R ^ (p+1))) d) ∧
      Subsingleton (Ext M (ModuleCat.of R (R ⧸ maximalIdeal R ^ (p+1))) (d+1)) := by
  have eqn : maximalIdeal R • (maximalIdeal R ^ p : Ideal R) = maximalIdeal R ^ (p+1) := by
    rw [Ideal.smul_eq_mul, pow_succ']
  have burch := isBurchSubmodule_maximalIdeal_smul (R := R) (maximalIdeal R ^ p)
    (IsNoetherian.noetherian _) (eqn ▸ hn)
  rw [eqn] at burch
  exact projectiveDimensionLE_iff_two_ext_burch_quotient M (ModuleCat.of R R) _ burch d hR


end

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] FiniteStage.finite
omit [IsNoetherianRing R] in
/-- The quotient test needs a lift of maps out of the first syzygy plus
one vanishing on the second syzygy. The witness is evaluated on a minimal
generator of the latter. -/
private theorem projective_first_syzygy_of_burch_quotient {M : ModuleCat.{u} R}
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    (P : MinimalPresentation M) (Q : MinimalPresentation P.syzygy) [Module.Finite R Q.syzygy]
    (lift : ∀ g : P.syzygy →ₗ[R] V ⧸ N, ∃ h : P.syzygy →ₗ[R] V, N.mkQ.comp h = g)
    (van : Subsingleton (Ext P.syzygy (ModuleCat.of R (V ⧸ N)) 1)) : Module.Projective R P.syzygy := by
  classical
  rcases subsingleton_or_nontrivial Q.syzygy with zero | nz
  · exact Module.Projective.of_equiv' (LinearEquiv.ofBijective Q.cover
      ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp zero), Q.onto⟩)
  exfalso
  obtain ⟨z, hz, a, ha, outside⟩ := burch
  let T := minimalPresentation Q.syzygy
  let i : Fin T.rank := ⟨0,T.rank_pos⟩
  let f : (Fin T.rank → R) →ₗ[R] V := (LinearMap.toSpanSingleton R V z).comp (LinearMap.proj i)
  have kills : T.cover.ker ≤ (N.mkQ.comp f).ker := fun w hw =>
    (Submodule.Quotient.mk_eq_zero N).2 (hz _ (T.coordinate_mem ⟨w,hw⟩ i))
  let φ : Q.syzygy →ₗ[R] V ⧸ N := quotientLift T.onto ⟨N.mkQ.comp f,kills⟩
  have factor (x : Fin T.rank → R) : φ (T.cover x) = N.mkQ (f x) := quotientLift_apply T.onto kills
  obtain ⟨l, hl⟩ := Q.extend van φ
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ l N.mkQ_surjective
  have eqn (x : Q.syzygy) : N.mkQ (g x.val) = φ x :=
    (LinearMap.congr_fun hg x.val).trans (LinearMap.congr_fun hl x)
  have killed (x : Q.syzygy) : a • φ x = 0 := by
    obtain ⟨v, rfl⟩ := T.onto x
    rw [factor, ← map_smul]
    apply (Submodule.Quotient.mk_eq_zero N).2
    change a • (v i • z) ∈ N
    rw [smul_comm a (v i)]
    exact N.smul_mem _ (hz a ha)
  let ag := N.mkQ.comp (a • g)
  have kills' : Q.cover.ker ≤ ag.ker := by
    intro w hw
    change N.mkQ (a • g w) = 0
    rw [map_smul, eqn ⟨w, hw⟩, killed]
  let ψ := quotientLift Q.onto ⟨ag,kills'⟩
  obtain ⟨h, hh⟩ := lift ψ
  let diff := a • g - h.comp Q.cover
  have into (w : Fin Q.rank → R) : diff w ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).1
    change N.mkQ (a • g w - h (Q.cover w)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr ((quotientLift_apply Q.onto kills').symm.trans
      (LinearMap.congr_fun hh (Q.cover w)).symm)
  let e := Pi.basisFun R (Fin T.rank) i
  let y := T.cover e
  have hr := Submodule.smul_top_le_comap_smul_top (maximalIdeal R) (diff.codRestrict N into) (Q.minimal y.property)
  have hrad := (Submodule.mem_smul_top_iff (I := maximalIdeal R) N ((diff.codRestrict N into) y.val)).1 hr
  change a • g y.val - h (Q.cover y.val) ∈ maximalIdeal R • N at hrad
  rw [y.property, map_zero, sub_zero] at hrad
  have fe : f e = z := by simp [f,e,LinearMap.toSpanSingleton_apply,Pi.basisFun_apply]
  have eqz : N.mkQ (g y.val) = N.mkQ z := (eqn y).trans ((factor e).trans (congrArg N.mkQ fe))
  have mem : z - g y.val ∈ N := (Submodule.Quotient.mk_eq_zero N).1 (by change N.mkQ (z - g y.val) = 0; rw [map_sub, eqz, sub_self])
  apply outside
  have last := (maximalIdeal R • N).add_mem (Submodule.smul_mem_smul ha mem) hrad
  rwa [smul_sub, sub_add_cancel] at last

/-- Two consecutive positive Ext groups into a quotient by a Burch submodule
give a bound on projective dimension without any assumption on Ext against
the ambient module. This is the vanishing case of Dey–Kobayashi, Proposition 3.15. -/
theorem projectiveDimensionLE_of_two_ext_burch_quotient (M : ModuleCat.{u} R) [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N) (d : ℕ)
    (first : Subsingleton (Ext M (ModuleCat.of R (V ⧸ N)) (d+1)))
    (second : Subsingleton (Ext M (ModuleCat.of R (V ⧸ N)) (d+2))) : HasProjectiveDimensionLE M (d+1) := by
  let P := stageCover M d
  let Q := stageCover M (d+1)
  have : Module.Finite R Q.syzygy := (minimalStage M (d+2)).finite
  have : Subsingleton (Ext (stageModule M d) (ModuleCat.of R (V ⧸ N)) 1) :=
    ((finiteFreeSyzygy_stage M d).ext_source_shift_iff _ 0).1 first
  have vanish := ((finiteFreeSyzygy_stage M (d+1)).ext_source_shift_iff (ModuleCat.of R (V ⧸ N)) 0).1 second
  let : Module.Projective R (stageModule M (d+1)) := projective_first_syzygy_of_burch_quotient N burch P Q
    (fun f => by
      obtain ⟨l, hl⟩ := P.extend this f
      obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ l N.mkQ_surjective
      exact ⟨g.comp P.cover.ker.subtype, (LinearMap.ext fun x =>
        (LinearMap.congr_fun hg x.val).trans (LinearMap.congr_fun hl x))⟩) vanish
  let : Projective (stageModule M (d+1)) := (stageModule M (d+1)).projective_of_categoryTheory_projective
  exact ((finiteFreeSyzygy_stage M (d+1)).projectiveDimensionLE_shift_iff 0).2
    ((projective_iff_hasProjectiveDimensionLE_zero _).1 this)

/-- Either specified ideal branch occurs as the target of nonzero Ext in at
least one of any two adjacent degrees starting at degree three whenever
the source has projective dimension greater than one. -/
theorem nontrivial_ext_to_branch_of_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M]
    (hn : ¬ HasProjectiveDimensionLE M 1) (A : Ideal R) (ha : A = D.I ∨ A = D.J) (n : ℕ) :
    Nontrivial (Ext M (ModuleCat.of R A) (n+3)) ∨ Nontrivial (Ext M (ModuleCat.of R A) (n+4)) := by
  obtain ⟨I,J,orient,_,occ⟩ := alternating_ideal_retracts_of_decomposable_maximalIdeal D M hn
  have branch : A = I ∨ A = J := by rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact ha; exact ha.symm
  have notproj : ¬ Module.Projective R A := by rcases ha with rfl | rfl; exact D.ideal_not_projective; exact D.swap.ideal_not_projective
  have hit {k : ℕ} {K : ModuleCat.{u} R} (syz : IsFiniteFreeSyzygy M (k+1) K)
      (r : Nonempty (Retract (ModuleCat.of R A) K)) : Nontrivial (Ext M (ModuleCat.of R A) (k+1)) :=
    not_subsingleton_iff_nontrivial.mp (fun v => notproj (syz.projective_retract_of_ext_vanishing r.some v))
  let q := n / 2
  obtain ⟨_,_,s,t,r,u⟩ := occ q
  obtain ⟨_,_,s',_,r',_⟩ := occ (q+1)
  have parity : n = 2*q ∨ n = 2*q+1 := by dsimp [q]; omega
  rcases parity with even | odd
  · rcases branch with rfl | rfl
    · exact Or.inl (hit (by convert! s using 1; omega) r)
    · exact Or.inr (hit (by convert! t using 1; omega) u)
  · rcases branch with rfl | rfl
    · exact Or.inr (hit (by convert! s' using 1; omega) r')
    · exact Or.inl (hit (by convert! t using 1; omega) u)

/-- For two finite modules over a fiber product, two adjacent mixed Ext
vanishings force at least one projective dimension to be at most one under
the stated four ring-Ext vanishings for the source. -/
theorem projectiveDimensionLE_one_or_of_two_mixed_ext
    (D : MaximalIdealDecomposition R) (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N]
    (n : ℕ) (first : Subsingleton (Ext M N n)) (second : Subsingleton (Ext M N (n+1)))
    (hR : ∀ i, n < i → i ≤ n+4 → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    HasProjectiveDimensionLE M 1 ∨ HasProjectiveDimensionLE N 1 := by
  by_contra! h
  obtain ⟨A, B, orient, _, occ⟩ := alternating_ideal_retracts_of_decomposable_maximalIdeal D N h.2
  obtain ⟨K, _, syz, _, ⟨r⟩, _⟩ := occ 0
  have syz' : IsFiniteFreeSyzygy N 3 K := syz
  have branch : A = D.I ∨ A = D.J := orient.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
  have Z (i : ℕ) (lower : n ≤ i) (upper : i ≤ n+1) (van : Subsingleton (Ext M N i)) :
      Subsingleton (Ext M (ModuleCat.of R A) (i+3)) :=
    subsingleton_of_group_retract (r.map (extFunctorObj M _))
      (syz'.subsingleton_ext_target_shift M i van (fun k hi hb => hR k (by omega) (by omega)))
  rcases nontrivial_ext_to_branch_of_decomposable_maximalIdeal D M h.1 A branch n with a | b
  · exact not_subsingleton _ (Z n le_rfl (by omega) first)
  · exact not_subsingleton _ (Z (n+1) (by omega) le_rfl second)

/-- The maximal ideal is a strong test module for projectivity. For a
minimal free cover, its kernel coordinates extend to maps into the maximal
ideal. The resulting matrix vanishes on the residue field; subtracting it
from the identity gives an invertible matrix that kills the kernel. -/
private theorem projective_of_ext_one_maximalIdeal (M : ModuleCat.{u} R) [Module.Finite R M]
    (van : Subsingleton (Ext M (ModuleCat.of R (maximalIdeal R)) 1)) : Module.Projective R M := by
  classical
  let P := minimalPresentation M
  let F := Fin P.rank → R
  let m := maximalIdeal R
  choose w hw using fun i => P.extend van (P.coordRad i)
  let h : F →ₗ[R] F := LinearMap.pi fun i => m.subtype.comp (w i)
  let g : F →ₗ[R] F := LinearMap.id - h
  have small (v : F) : h v ∈ radicalLayer R F := by
    let b := Pi.basisFun R (Fin P.rank)
    rw [← b.sum_repr (h v)]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem_smul (show b.repr (h v) i ∈ m from (w i v).property) trivial
  have inj : Function.Injective g := by
    apply (IsNoetherian.bijective_of_surjective_endomorphism g ?_).injective
    apply g.surjective_of_surjective_comp_mkQ m (ge_of_eq ((Ideal.jacobson_bot (R := R)).trans (ringJacobson_eq_maximalIdeal R)))
    intro v
    obtain ⟨x,rfl⟩ := (radicalLayer R F).mkQ_surjective v
    refine ⟨x, (Submodule.Quotient.eq _).mpr ?_⟩
    change (x - h x) - x ∈ radicalLayer R F
    simpa only [sub_sub_cancel_left] using (radicalLayer R F).neg_mem (small x)
  have bot : P.cover.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply inj
    rw [map_zero]
    change x - h x = 0
    apply sub_eq_zero.mpr
    funext i
    exact (congrArg Subtype.val (LinearMap.congr_fun (hw i) ⟨x,hx⟩)).symm
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective P.cover ⟨LinearMap.ker_eq_bot.mp bot,P.onto⟩)

/-- A single Ext into the maximal ideal detects every bound on projective
dimension for finite modules over a Noetherian local ring. -/
theorem projectiveDimensionLE_iff_ext_maximalIdeal (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R (maximalIdeal R)) (d+1)) := by
  refine ⟨fun _ => HasProjectiveDimensionLT.subsingleton M (d+1) _ le_rfl _, fun van => ?_⟩
  let syz := finiteFreeSyzygy_stage M d
  let K := stageModule M d
  let : Module.Projective R K := projective_of_ext_one_maximalIdeal K ((syz.ext_source_shift_iff _ 0).1 van)
  let : Projective K := K.projective_of_categoryTheory_projective
  exact (syz.projectiveDimensionLE_shift_iff 0).2 ((projective_iff_hasProjectiveDimensionLE_zero K).1 this)

/-- A finite module of finite projective dimension over a local fiber
product has projective dimension at most one. -/
theorem projectiveDimensionLE_one_of_finite_pd_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M]
    {b : ℕ} (pd : HasProjectiveDimensionLE M b) : HasProjectiveDimensionLE M 1 := by
  apply (projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal D M b).2
  exact ⟨HasProjectiveDimensionLT.subsingleton M (b+1) _ (by omega) _,
    fun i hi _ => HasProjectiveDimensionLT.subsingleton M (b+1) _ (by omega) _⟩

/-- Over a local fiber product a single arbitrary Ext degree at least two
against the maximal ideal detects projective dimension at most one. -/
theorem projectiveDimensionLE_one_iff_ext_maximalIdeal_of_decomposable
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    HasProjectiveDimensionLE M 1 ↔ Subsingleton (Ext M (ModuleCat.of R (maximalIdeal R)) (n+2)) :=
  ⟨fun _ => HasProjectiveDimensionLT.subsingleton M 2 _ (by omega) _, fun van =>
    projectiveDimensionLE_one_of_finite_pd_decomposable_maximalIdeal D M ((projectiveDimensionLE_iff_ext_maximalIdeal M (n+1)).2 van)⟩

end

theorem subsingleton_ext_of_summandsOfFiniteSums {R : Type u} [Ring R]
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

theorem projectiveDimensionLE_iff_top_ext_ring {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) (hd : HasProjectiveDimensionLE M (d + 1)) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R R) (d + 1)) := by
  constructor
  · intro h
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _
  · induction d generalizing M with
    | zero =>
      intro h
      have hp : Module.Projective R M :=
        (projective_iff_ext_vanishing_of_projectiveDimensionLE M 1 hd).2 fun i hi hi' => by
          obtain rfl : i = 1 := by omega
          exact h
      exact (projective_iff_hasProjectiveDimensionLE_zero M).1 M.projective_of_categoryTheory_projective
    | succ d ih =>
      intro h
      obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
      have hS := LinearMap.shortExact_shortComplexKer hf
      apply (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).2
      exact ih (ModuleCat.of R (LinearMap.ker f))
        ((hS.hasProjectiveDimensionLT_X₃_iff (d + 1) inferInstance).1 hd)
        ((ext_succ_iff_kernel _ hS d).1 h)

section
variable {R : Type u} [CommRing R]
private theorem ext_target_shift {T K : ModuleCat.{u} R} {b : ℕ} (syz : IsFiniteFreeSyzygy T b K)
    (X : ModuleCat.{u} R) (i : ℕ) (van : ∀ j, i ≤ j → j ≤ i + b → Subsingleton (Ext X (ModuleCat.of R R) j)) :
    Subsingleton (Ext X K (i + b)) ↔ Subsingleton (Ext X T i) := by
  induction syz with
  | zero => rfl
  | @step b r Y L prev f hf e ih =>
    have h₀ := van (i + b) (by omega) (by omega)
    have h₁ := van (i + b + 1) (by omega) (by omega)
    exact (subsingleton_ext_iso_iff X e _).trans
      ((subsingleton_ext_kernel_succ_iff_of_two_degrees X Y h₀ h₁ f hf).trans (ih (fun j hj hb => van j hj (by omega))))
end

/-- Finite constructions in the thick subcategory of modules generated by G.
The index counts, along a longest branch, the steps that form a kernel or
cokernel. Extensions and direct summands do not shift Ext degrees.
For the unindexed two-out-of-three and summand conditions see R. Takahashi,
*Solid generators in module categories and applications*, Definition 2.1,
https://www.math.nagoya-u.ac.jp/~takahashi/thgen4.pdf . -/
inductive InThickModuleClosure {R : Type u} [Ring R] (G : ModuleCat.{u} R) :
    ℕ → ModuleCat.{u} R → Prop where
  | ofAdd {T} (h : summandsOfFiniteSums G T) : InThickModuleClosure G 0 T
  | extension {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) {a b : ℕ}
      (left : InThickModuleClosure G a S.X₁) (right : InThickModuleClosure G b S.X₃) :
      InThickModuleClosure G (max a b) S.X₂
  | kernel {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) {a b : ℕ}
      (middle : InThickModuleClosure G a S.X₂) (right : InThickModuleClosure G b S.X₃) :
      InThickModuleClosure G (max a b + 1) S.X₁
  | cokernel {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) {a b : ℕ}
      (left : InThickModuleClosure G a S.X₁) (middle : InThickModuleClosure G b S.X₂) :
      InThickModuleClosure G (max a b + 1) S.X₃
  | summand {Y Z} {a : ℕ} (r : Retract Y Z) (built : InThickModuleClosure G a Z) :
      InThickModuleClosure G a Y

/-- A finite thick construction transports a window on its generator to
the central degree on its target. The window can start in degree zero. -/
theorem InThickModuleClosure.subsingleton_ext_of_window {R : Type u} [Ring R] {G T : ModuleCat.{u} R}
    {c : ℕ} (built : InThickModuleClosure G c T) (X : ModuleCat.{u} R) (n : ℕ) (hn : c ≤ n)
    (van : ∀ j, n ≤ j+c → j ≤ n+c → Subsingleton (Ext X G j)) : Subsingleton (Ext X T n) := by
  induction built generalizing n with
  | ofAdd h => exact subsingleton_ext_of_summandsOfFiniteSums X h n (van n (by omega) (by omega))
  | extension ex _ _ left right =>
    have := left n (by omega) (fun j lo hi => van j (by omega) (by omega))
    have := right n (by omega) (fun j lo hi => van j (by omega) (by omega))
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₂ X ex x (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  | kernel ex _ _ middle right =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    apply (subsingleton_ext_iff_of_shortExact_target X ex i
      (middle i (by omega) (fun j lo hi => van j (by omega) (by omega)))
      (middle (i+1) (by omega) (fun j lo hi => van j (by omega) (by omega)))).2
    exact right i (by omega) (fun j lo hi => van j (by omega) (by omega))
  | cokernel ex _ _ left middle =>
    apply (subsingleton_ext_iff_of_shortExact_target X ex n
      (middle n (by omega) (fun j lo hi => van j (by omega) (by omega)))
      (middle (n+1) (by omega) (fun j lo hi => van j (by omega) (by omega)))).1
    exact left (n+1) (by omega) (fun j lo hi => van j (by omega) (by omega))
  | summand r _ ih => exact subsingleton_of_group_retract (r.map (extFunctorObj X n)) (ih n hn van)

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- A construction of the maximal ideal from G converts a finite window
on G into an explicit bound on the projective dimension of any finite X. -/
theorem projectiveDimensionLE_of_thick_maximalIdeal_window (X G : ModuleCat.{u} R) [Module.Finite R X]
    {c : ℕ} (built : InThickModuleClosure G c (ModuleCat.of R (maximalIdeal R))) (d : ℕ) (hd : c ≤ d+1)
    (van : ∀ j, d+1 ≤ j+c → j ≤ d+1+c → Subsingleton (Ext X G j)) : HasProjectiveDimensionLE X d :=
  (projectiveDimensionLE_iff_ext_maximalIdeal X d).2 (built.subsingleton_ext_of_window X (d+1) hd van)

/-- The same construction for a Burch submodule needs one additional degree. -/
theorem projectiveDimensionLE_of_thick_burch_window (X G : ModuleCat.{u} R) [Module.Finite R X]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    {c : ℕ} (built : InThickModuleClosure G c (ModuleCat.of R N)) (d : ℕ) (hd : c ≤ d+1)
    (van : ∀ j, d+1 ≤ j+c → j ≤ d+2+c → Subsingleton (Ext X G j)) : HasProjectiveDimensionLE X d :=
  (projectiveDimensionLE_iff_two_ext_burch X N burch d).2
    ⟨built.subsingleton_ext_of_window X (d+1) hd (fun j lo hi => van j lo (by omega)),
      built.subsingleton_ext_of_window X (d+2) (by omega) (fun j lo hi => van j (by omega) hi)⟩

/-- In a counterexample the thick subcategory generated by R and M
cannot contain the maximal ideal or any Burch submodule. -/
theorem counterexample_excludes_thick_test_modules (M : ModuleCat.{u} R) [Module.Finite R M]
    (hnp : ¬ Module.Projective R M) (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) (c : ℕ) :
    (¬ InThickModuleClosure (ModuleCat.of R R ⊞ M) c (ModuleCat.of R (maximalIdeal R))) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V), IsBurchSubmodule N →
      ¬ InThickModuleClosure (ModuleCat.of R R ⊞ M) c (ModuleCat.of R N)) := by
  have v (j : ℕ) (hj : 0 < j) : Subsingleton (Ext M (ModuleCat.of R R ⊞ M) j) := by
    have := hR j hj
    have := hM j hj
    exact Ext.addEquivBiprod.injective.subsingleton
  have bad : ¬ HasProjectiveDimensionLE M c := fun pd =>
    hnp ((projective_iff_ext_vanishing_of_projectiveDimensionLE M c pd).2 (fun i hi _ => hR i hi))
  exact ⟨fun built => bad (projectiveDimensionLE_of_thick_maximalIdeal_window M _ built c (by omega)
    (fun j lo _ => v j (by omega))), fun N burch built =>
    bad (projectiveDimensionLE_of_thick_burch_window M _ N burch built c (by omega) (fun j lo _ => v j (by omega)))⟩

/-- A high syzygy of the residue field in the thick closure of G tests
projective dimension. The choice of center d+t+1 pays for the t target
shifts; the construction of the syzygy contributes a window of radius c. -/
theorem projectiveDimensionLE_of_thick_residue_syzygy_window (M G : ModuleCat.{u} R) [Module.Finite R M]
    {K : ModuleCat.{u} R} {c t : ℕ} (syz : IsFiniteFreeSyzygy (ModuleCat.of R (ResidueField R)) t K)
    (built : InThickModuleClosure G c K) (d : ℕ) (hd : c ≤ d+1+t)
    (hR : ∀ i, d+1 ≤ i → i ≤ d+1+t → Subsingleton (Ext M (ModuleCat.of R R) i))
    (van : ∀ j, d+1+t ≤ j+c → j ≤ d+1+t+c → Subsingleton (Ext M G j)) : HasProjectiveDimensionLE M d :=
  (projectiveDimensionLE_iff_ext_residueField M d).2
    ((ext_target_shift syz M (d+1) hR).1 (built.subsingleton_ext_of_window M _ hd van))

/-- Sufficient generation condition for generalized ARC. Dao–Kobayashi–Takahashi,
*Burch ideals and Burch rings*, Proposition 7.6, https://arxiv.org/abs/1905.02310 ,
place a syzygy of the residue field in the resolving closure of any module of
infinite projective dimension over a Burch local ring. The implication below
uses only its weaker thick-closure consequence, supplied as a hypothesis. -/
theorem generalizedAuslanderReiten_of_thick_residue_syzygies
    (generation : ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
      (∀ b : ℕ, ¬ HasProjectiveDimensionLE M b) →
      ∃ (c t : ℕ) (K : ModuleCat.{u} R), IsFiniteFreeSyzygy (ModuleCat.of R (ResidueField R)) t K ∧
        InThickModuleClosure (ModuleCat.of R R ⊞ M) c K) : SatisfiesGeneralizedAuslanderReiten R := by
  intro M _ d hR hM
  have finite : ∃ b : ℕ, HasProjectiveDimensionLE M b := by
    by_contra! inf
    obtain ⟨c,t,K,syz,built⟩ := generation M inf
    apply inf (d+c)
    apply projectiveDimensionLE_of_thick_residue_syzygy_window M _ syz built (d+c) (by omega)
      (fun j lo _ => hR j (by omega))
    intro j lo _
    have := hM j (by omega)
    have := hR j (by omega)
    exact Ext.addEquivBiprod.injective.subsingleton
  obtain ⟨b, bound⟩ := finite
  have descend (k : ℕ) : HasProjectiveDimensionLE M (d+k) → HasProjectiveDimensionLE M d := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih ((projectiveDimensionLE_iff_top_ext_ring M (d+k) h).2 (hR _ (by omega)))
  exact descend b (hasProjectiveDimensionLT_of_ge M (b+1) (d+b+1) (by omega))

end

/-- In the long Ext sequence of a short exact sequence, the middle term
vanishes at n+1 precisely when the preceding boundary is onto and the
following boundary is injective. -/
theorem subsingleton_ext_middle_iff_boundary {R : Type u} [Ring R]
    (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) (n : ℕ) :
    Subsingleton (Ext X S.X₂ (n+1)) ↔
      Function.Surjective (ex.extClass.postcomp X (rfl : n+1 = n+1)) ∧
      Function.Injective (ex.extClass.postcomp X (rfl : (n+1)+1 = n+2)) := by
  let step (i : ℕ) := ex.extClass.postcomp X (rfl : i+1=i+1)
  constructor
  · intro van
    refine ⟨fun z => Ext.covariant_sequence_exact₁ X ex z (Subsingleton.elim _ _) rfl, ?_⟩
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₃ X ex z rfl hz
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  · rintro ⟨onto,inj⟩
    apply subsingleton_of_forall_eq 0
    intro x
    have zero : x.comp (Ext.mk₀ S.g) (add_zero _) = 0 := by
      apply inj
      change (x.comp (Ext.mk₀ S.g) (add_zero (n+1))).comp ex.extClass rfl = step (n+1) 0
      rw [map_zero, Ext.comp_assoc_of_second_deg_zero, ex.comp_extClass, Ext.comp_zero]
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₂ X ex x zero
    obtain ⟨z,hz⟩ := onto y
    change z.comp ex.extClass rfl = y at hz
    rw [← hz, Ext.comp_assoc_of_third_deg_zero, ex.extClass_comp, Ext.comp_zero]

/-- Paired vanishings are a three-map test: surjective, bijective, injective. -/
theorem two_ext_middle_iff_three_boundaries {R : Type u} [Ring R]
    (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) (n : ℕ) :
    (Subsingleton (Ext X S.X₂ (n+1)) ∧ Subsingleton (Ext X S.X₂ (n+2))) ↔
    (let δ (i : ℕ) := ex.extClass.postcomp X (rfl : i+1=i+1)
     Function.Surjective (δ n) ∧ Function.Bijective (δ (n+1)) ∧ Function.Injective (δ (n+2))) := by
  rw [subsingleton_ext_middle_iff_boundary X ex n, subsingleton_ext_middle_iff_boundary X ex (n+1)]
  exact ⟨fun h => ⟨h.1.1, ⟨h.1.2,h.2.1⟩,h.2.2⟩, fun h => ⟨⟨h.1,h.2.1.1⟩,h.2.1.2,h.2.2⟩⟩


theorem general_iff_local_maximalIdeal_ext :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (M : Type u) [AddCommGroup M]
      [Module R M] [Module.Finite R M], CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : ModuleCat.{u} R) [Module.Finite R M],
      (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) →
      (∀ i > 0, Subsingleton (Ext M M i)) →
      ∃ n : ℕ, Subsingleton (Ext M (ModuleCat.of R (maximalIdeal R)) (n+1))) := by
  rw [general_iff_local_residue_field_vanishing]
  constructor <;> intro H R _ _ _ M _ hR hM <;> obtain ⟨n, van⟩ := H R M hR hM
  · exact ⟨n, (projectiveDimensionLE_iff_ext_maximalIdeal M n).1 ((projectiveDimensionLE_iff_ext_residueField M n).2 van)⟩
  · exact ⟨n, (projectiveDimensionLE_iff_ext_residueField M n).1 ((projectiveDimensionLE_iff_ext_maximalIdeal M n).2 van)⟩

theorem official_iff_local_maximalIdeal_ext :
    (type_of% @AuslanderReiten.auslander_reiten.variants.commutative.{u}) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : ModuleCat.{u} R) [Module.Finite R M],
      (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) →
      (∀ i > 0, Subsingleton (Ext M M i)) →
      ∃ n : ℕ, Subsingleton (Ext M (ModuleCat.of R (maximalIdeal R)) (n+1))) :=
  general_iff_local_maximalIdeal_ext
end ARCReducing

/- BEGIN-CUMULATIVE-LEAN-4.36
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Pure
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.LeftExact
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Regular.LinearMap
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.Finite

/-!
# Partial results on the commutative Auslander–Reiten conjecture

Target: AuslanderReiten.auslander_reiten.variants.commutative in
FormalConjectures.Paper.AuslanderReiten. For a finite module M over a commutative
Noetherian ring R, the question asks whether vanishing of Ext^i(M,R) and Ext^i(M,M)
for every i > 0 forces M to be projective. The unrestricted implication remains open.

## How to follow the proofs

Search for the following declarations in order. All project-specific prerequisites,
including the regular-local dimension induction, are proved in this file.

* `CommutativeAuslanderReiten` states the target for a fixed ring and module.
  `commutative_iff_local_free` relates the global problem to freeness over local rings.
* `general_iff_local_residue_field_vanishing` reduces the conjecture to vanishing in
  some positive degree with residue-field coefficients.
* `IsFiniteFreeSyzygy` records successive kernels of finite free covers.
  `IsReducingSequence` records short exact sequences between finite direct sums of
  a module and of one of its syzygies.
* `projective_iff_ext_of_reducing_sequence` and `projectiveDimensionLE_of_reducing_syzygy`
  give the finite Ext tests. `general_iff_exists_reducing_syzygy` proves the equivalence
  with the remaining local existence statement.
* `exists_hypersurface_factorization_of_presentation` constructs the matrix factorization.
  `reducingSequence_of_exact_pair` turns the resulting exact pair into a one-step reduction.
* `exists_reducing_syzygy_of_hypersurface_ambient_dimension` produces that reduction on
  a c-th syzygy over Q/(x) if x is regular and pd over Q is at most c+1.
  `exists_reducing_syzygy_of_regular_hypersurface` gives such a witness for every finite
  module when Q is regular Noetherian.

References for the two constructions: D. Eisenbud, *Homological algebra on a complete
intersection, with an application to group representations* (1980),
https://doi.org/10.1090/S0002-9947-1980-0570778-7 and T. Araya, N. Hiramatsu and
R. Takahashi, *Homological properties and finiteness of reducing invariants*,
https://arxiv.org/abs/2604.12205 . Other literature and adaptation credits accompany
the relevant lemmas below.

## Sections added after the hypersurface construction

Search for the following declarations by name. Each special case is stated with
its full hypotheses. The unrestricted commutative conjecture remains open.

* `projective_iff_ext_of_maximalIdeal_cube_zero` treats rings with m^3 = 0.
* `projective_of_short_module_layer_window` bounds the degrees to be checked
  for modules annihilated by m^2 in terms of the lengths of their two layers.
* `commutative_iff_complete_without_short_syzygy_summands` gives the precise
  remaining complete local residue-field test after excluding short summands.
* `alternating_ideal_retracts_of_decomposable_maximalIdeal` finds alternating
  nonprojective summands of syzygies over a fiber product. Together with
  `projective_common_retract_of_syzygies` this proves
  `projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal`.
* `projectiveDimensionLE_of_finite_algebra_decomposable_window` transports
  the high-degree fiber-product test along a finite algebra of finite
  projective dimension covering the closed points of the base.

-/

section
/-
Copyright (c) 2025 Nailin Guan. All rights reserved for the adapted portions.
Released under Apache 2.0 license.
-/


/-! # A projective dimension bound over regular local rings

The geometric lemmas and the lift through a regular parameter are adapted from
the Left to Solve regular-local ARC proof (including the Mathlib adaptations
attributed below). The induction here gives the Krull dimension itself as a uniform
bound. [Upstream Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/825e1b4fb4ae59bf5e6fc7a6bc22e6eb9f3ea5f3/proofs/AuslanderReiten.auslander_reiten.variants.regular_local.lean).
-/


universe u
namespace MyFirstLean.AuslanderReiten
open CategoryTheory CategoryTheory.Abelian IsLocalRing
open scoped Pointwise

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

-- Adapted from Nailin Guan, Mathlib/RingTheory/Regular/ProjectiveDimension.lean,
-- commit 2fcfef815a43b0b3da78b7493d8e286107a50a3f, Apache 2.0.
private theorem lift_projective_dimension {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (regR : IsSMulRegular R x) (mem : x ∈ maximalIdeal R) (n : ℕ)
    (M : ModuleCat.{u} R) [Module.Finite R M] (regM : IsSMulRegular M x)
    (hQ : HasProjectiveDimensionLT
      (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) (n + 1)) :
    HasProjectiveDimensionLT M (n + 1) := by
  induction n generalizing M with
  | zero =>
    have : Projective (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hQ
    have : Module.Projective (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      ModuleCat.projective_of_module_projective (ModuleCat.of _ (QuotSMulTop x M))
    have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
    have hfree : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      Module.free_of_flat_of_isLocalRing
    have hmem : x ∈ Ring.jacobson R := (ringJacobson_eq_maximalIdeal R).ge mem
    have : Module.Free R M := (Module.free_quotSMulTop_iff_free R M hmem regM).mp hfree
    exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  | succ n ih =>
    obtain ⟨P, _, _, _, _, f, surjf⟩ := Module.exists_finite_presentation R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer surjf
    have regP : IsSMulRegular S.X₂ x := (isLeftRegular_iff_isRegular.mp regR).isSMulRegular
    have regK : IsSMulRegular S.X₁ x := regP.submodule _ _
    have surj := Ideal.Quotient.mk_surjective (I := Ideal.span {x})
    let g := (QuotSMulTop.map x (LinearMap.ker f).subtype).extendScalarsOfSurjective surj
    let h := (QuotSMulTop.map x f).extendScalarsOfSurjective surj
    have hExact : Function.Exact g h :=
      QuotSMulTop.map_exact x f.exact_subtype_ker_map surjf
    let SQ := ModuleCat.shortComplexOfCompEqZero g h hExact.linearMap_comp_eq_zero
    have inj : Function.Injective (QuotSMulTop.map x (LinearMap.ker f).subtype) := by
      have h₀ := (LinearMap.exact_zero_iff_injective (LinearMap.ker f) (LinearMap.ker f).subtype).mpr (LinearMap.ker f).injective_subtype
      have h₁ := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last h₀
        f.exact_subtype_ker_map regM
      simpa only [map_zero, LinearMap.exact_zero_iff_injective] using h₁
    have hSQ := ModuleCat.shortComplex_shortExact SQ hExact inj
      (QuotSMulTop.map_surjective x surjf)
    have : Module.FinitePresentation R P := Module.finitePresentation_of_finite R P
    have hQK : HasProjectiveDimensionLT SQ.X₁ (n + 1) :=
      (hSQ.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hQ
    exact (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mpr (ih S.X₁ regK hQK)

end

open IsLocalRing IsRegularLocalRing
open scoped Pointwise


section

variable {R : Type u} [CommRing R]

-- Adapted from Nailin Guan, Mathlib/Algebra/Module/SpanRankOperations.lean and
-- Mathlib/RingTheory/RegularLocalRing/Basic.lean, commit
-- 31de1910408b03287bf4e81c13fe16872d771ec2, Apache 2.0.
private theorem quotient_of_independent_parameters [IsRegularLocalRing R] (S : Finset R)
    (sub : (S : Set R) ⊆ maximalIdeal R)
    (li : LinearIndependent (ResidueField R) ((maximalIdeal R).toCotangent ∘ Set.inclusion sub)) :
    IsRegularLocalRing (R ⧸ Ideal.span (S : Set R)) ∧
      ringKrullDim (R ⧸ Ideal.span (S : Set R)) + S.card = ringKrullDim R := by
  have : Nontrivial (R ⧸ Ideal.span (S : Set R)) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.span_le.mpr sub))
  have : IsLocalHom (Ideal.Quotient.mk (Ideal.span (S : Set R))) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ Ideal.span (S : Set R)) :=
    IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (R ⧸ Ideal.span (S : Set R)) :=
    isNoetherianRing_of_surjective _ _ _ Ideal.Quotient.mk_surjective
  have hspan : (maximalIdeal (R ⧸ Ideal.span (S : Set R))).spanFinrank + S.card =
      (maximalIdeal R).spanFinrank := by
    have h := IsLocalRing.spanFinrank_maximalIdeal_add_finrank_eq_of_surjective
      (R := R) (S := R ⧸ Ideal.span (S : Set R)) Ideal.Quotient.mk_surjective
    convert h using 2
    have range_val : (S : Set R) = Set.range (Subtype.val ∘ Set.inclusion sub) := by
      rw [Set.val_comp_inclusion, Subtype.range_val]
    have eqmap : Ideal.span S =
        (Submodule.span R (Set.range (Set.inclusion sub))).map (maximalIdeal R).subtype := by
      rw [Submodule.map_span, Ideal.submodule_span_eq, ← Set.range_comp]
      congr
    have eqcomap : Submodule.comap (maximalIdeal R).subtype (Ideal.span S) =
        Submodule.span R (Set.range (Set.inclusion sub)) := by
      rw [eqmap, Submodule.comap_map_eq_of_injective (maximalIdeal R).subtype_injective]
    have hmk : RingHom.ker (algebraMap R (R ⧸ Ideal.span (S : Set R))) =
        Ideal.span (S : Set R) := by
      change RingHom.ker (Ideal.Quotient.mk (Ideal.span (S : Set R))) = _
      exact Ideal.mk_ker
    rw [hmk, eqcomap, Submodule.map_span, ← Set.range_comp]
    simp only [SetLike.coe_sort_coe, toCotangentSpace_eq_toCotangent, (Fintype.card_coe S).symm]
    exact (finrank_span_eq_card li).symm
  rw [isRegularLocalRing_iff]
  have lo := ringKrullDim_le_ringKrullDim_quotient_add_card S
    (by simpa [IsLocalRing.ringJacobson_eq_maximalIdeal] using sub)
  have eq : (↑(maximalIdeal (R ⧸ Ideal.span (S : Set R))).spanFinrank : WithBot ℕ∞) +
      S.card = ringKrullDim R := by
    rw [← Nat.cast_add, hspan, IsRegularLocalRing.spanFinrank_maximalIdeal]
  have hi : ringKrullDim (R ⧸ Ideal.span (S : Set R)) + S.card ≤
      (↑(maximalIdeal (R ⧸ Ideal.span (S : Set R))).spanFinrank : WithBot ℕ∞) + S.card :=
    add_le_add_left (ringKrullDim_le_spanFinrank_maximalIdeal _) _
  exact ⟨ENat.WithBot.add_natCast_cancel.mp (le_antisymm (eq.le.trans lo) hi),
    le_antisymm (hi.trans eq.le) lo⟩

private theorem quotient_parameter [IsRegularLocalRing R] {x : R} (mem : x ∈ maximalIdeal R)
    (nmem : x ∉ (maximalIdeal R) ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  rw [← Nat.cast_one, ← Finset.card_singleton x, ← Finset.coe_singleton x]
  apply quotient_of_independent_parameters {x} (by simpa)
  simpa [← LinearMap.mem_ker, Ideal.mem_toCotangent_ker] using nmem

private theorem field_of_dimension_zero [IsRegularLocalRing R] (dim : ringKrullDim R = 0) : IsField R := by
  simpa [← (isRegularLocalRing_iff R).mp ‹_›, Submodule.spanFinrank_eq_zero_iff_eq_bot,
    IsNoetherian.noetherian, ← isField_iff_maximalIdeal_eq] using dim

private theorem exists_parameter [IsRegularLocalRing R] (dim : ringKrullDim R ≠ 0) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  have hlt := (maximalIdeal_sq_lt_maximalIdeal R).mpr (mt ringKrullDim_eq_zero_of_isField dim)
  have fin := (minimalPrimes.finite_of_isNoetherianRing R).insert ((maximalIdeal R) ^ 2)
  suffices h : ∃ x ∈ maximalIdeal R,
      x ∉ ⋃ I ∈ (insert ((maximalIdeal R) ^ 2) (minimalPrimes R)), I by
    simpa using h
  by_contra! h
  absurd (Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite fin _ _
    (fun I hI ne _ => (Set.mem_of_mem_insert_of_ne hI ne).1.1) hlt.ne_top hlt.ne_top).mp h
  simp only [Set.mem_insert_iff, hlt.ne.symm, ← Ideal.height_eq_zero_iff, false_or]
  rwa [← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim]

private theorem domain_of_dimension (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (dim : ringKrullDim R = d) : IsDomain R := by
  induction d generalizing R with
  | zero =>
    exact (field_of_dimension_zero (by simpa using dim)).isDomain
  | succ d ih =>
    have nzero : ringKrullDim R ≠ 0 := dim.trans_ne (by exact_mod_cast Nat.succ_ne_zero d)
    obtain ⟨x, mem, nmem, avoid⟩ := exists_parameter nzero
    obtain ⟨reg, dimQ⟩ := quotient_parameter mem nmem
    rw [dim, Nat.cast_succ] at dimQ
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) := reg
    have dom := ih (R ⧸ Ideal.span {x}) (ENat.WithBot.add_one_cancel.mp dimQ)
    have : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp dom
    obtain ⟨p, pmin, hp⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Ideal.span {x}))
    have self : Ideal.span {x} * p = p := by
      have : p.IsPrime := pmin.1.1
      refine Ideal.mul_le_right.antisymm ?_
      intro y hy
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hp hy)
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        ((Ideal.IsPrime.mul_mem_left_iff (avoid p pmin)).mp hy)
    suffices hpbot : p = ⊥ from @IsDomain.of_bot_isPrime R _ (hpbot ▸ pmin.1.1)
    exact Submodule.eq_bot_of_eq_ideal_smul_of_le_jacobson_annihilator (IsNoetherian.noetherian _)
      self.symm (((Ideal.span_singleton_le_iff_mem _).mpr mem).trans (maximalIdeal_le_jacobson _))

end

section

/-- The dimension of a regular local ring bounds the projective dimension of each finite module. -/
theorem projectiveDimensionLE_of_regularLocalRing (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (dim : ringKrullDim R = d) (M : ModuleCat.{u} R) [Module.Finite R M] :
    HasProjectiveDimensionLE M d := by
  induction d generalizing R with
  | zero =>
    let : Field R := (field_of_dimension_zero (by simpa using dim)).toField
    infer_instance
  | succ d ih =>
    have nzero : ringKrullDim R ≠ 0 :=
      dim.trans_ne (by exact_mod_cast Nat.succ_ne_zero d)
    obtain ⟨x, mem, nmem, _⟩ := exists_parameter nzero
    obtain ⟨reg, dimQ⟩ := quotient_parameter mem nmem
    rw [dim, Nat.cast_succ] at dimQ
    let Q := R ⧸ Ideal.span {x}
    have : IsRegularLocalRing Q := reg
    have : IsDomain R := domain_of_dimension (d + 1) R dim
    have hx : x ≠ 0 := by
      intro h
      apply nmem
      simp [h]
    have regR : IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h
    obtain ⟨_, _, _, _, _, f, surj⟩ := Module.exists_finite_presentation R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer surj
    have regP : IsSMulRegular S.X₂ x := (isLeftRegular_iff_isRegular.mp regR).isSMulRegular
    have regK : IsSMulRegular S.X₁ x := regP.submodule _ _
    have : Module.Finite Q (QuotSMulTop x S.X₁) :=
      Module.Finite.of_restrictScalars_finite R Q (QuotSMulTop x S.X₁)
    have hk := ih Q (ENat.WithBot.add_one_cancel.mp dimQ)
      (ModuleCat.of Q (QuotSMulTop x S.X₁))
    have hK := lift_projective_dimension regR mem d S.X₁ regK hk
    exact (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr hK

end

end MyFirstLean.AuslanderReiten
end

section
def hello := "world"

namespace MyFirstLean.AuslanderReiten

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
    have section_id : Ext.homEquiv₀ s ≫ S.g = 𝟙 S.X₃ := by
      apply (Ext.mk₀_bijective _ _).injective
      simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hs
    let retract : Retract S.X₃ S.X₂ := ⟨Ext.homEquiv₀ s, S.g, section_id⟩
    let : Projective S.X₃ := retract.projective
    exact S.X₃.projective_of_module_projective

/-- Direct summands of finite direct sums of copies of `Y`. -/
def summandsOfFiniteSums {R : Type u} [Ring R] (Y : ModuleCat.{u} R) :
    ObjectProperty (ModuleCat.{u} R) :=
  fun K => ∃ n : ℕ, Nonempty (Retract K (biproduct (fun _ : Fin n => Y)))

/-- Vanishing in one Ext degree passes to summands of finite sums in the second argument. -/
theorem subsingleton_ext_of_summandsOfFiniteSums {R : Type u} [Ring R]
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

/-- A resolution of length d propagates vanishing in degrees i through i+d
on its terms to vanishing in degree i on its target. -/
theorem subsingleton_ext_of_resolution_length {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    {P : ObjectProperty (ModuleCat.{u} R)} {K : ModuleCat.{u} R} {d : ℕ}
    (hK : P.hasFiniteResolutionOfLength d K) (i : ℕ)
    (hP : ∀ Y, P Y → ∀ j, i ≤ j → j ≤ i + d → Subsingleton (Ext M Y j)) :
    Subsingleton (Ext M K i) := by
  induction hK generalizing i with
  | zero Y hY => exact hP Y hY i le_rfl le_rfl
  | succ T n hT h₂ _ ih =>
    let := hP T.X₂ h₂ i le_rfl (by omega)
    let := ih (i + 1) fun Y hY j hj hj' => hP Y hY j (by omega) (by omega)
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ M hT x rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]

/-- Vanishing in all positive degrees extends from the terms of a finite
resolution to the module it resolves, by the long exact sequence of Ext. -/
theorem subsingleton_ext_of_finite_resolution {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    {P : ObjectProperty (ModuleCat.{u} R)}
    (hP : ∀ Y, P Y → ∀ i > 0, Subsingleton (Ext M Y i))
    {K : ModuleCat.{u} R} (hK : P.hasFiniteResolution K) :
    ∀ i > 0, Subsingleton (Ext M K i) := by
  obtain ⟨d, hd⟩ := ObjectProperty.hasFiniteResolution_iff.mp hK
  intro i hi
  exact subsingleton_ext_of_resolution_length M hd i fun Y hY j hj _ => hP Y hY j (hi.trans_le hj)

/-- A length-d resolution of the first syzygy by summands of finite sums of
R ⊕ M reduces both Ext tests for projectivity to degrees 1 through d+1. -/
theorem projective_of_syzygy_resolution_length {R : Type u} [CommRing R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂] {d : ℕ}
    (hK : (summandsOfFiniteSums (ModuleCat.of R R ⊞ S.X₃)).hasFiniteResolutionOfLength d S.X₁)
    (hR : ∀ j, 1 ≤ j → j ≤ d + 1 → Subsingleton (Ext S.X₃ (ModuleCat.of R R) j))
    (hM : ∀ j, 1 ≤ j → j ≤ d + 1 → Subsingleton (Ext S.X₃ S.X₃ j)) :
    Module.Projective R S.X₃ := by
  have : Subsingleton (Ext S.X₃ S.X₁ 1) := by
    apply subsingleton_ext_of_resolution_length S.X₃ hK 1
    intro Y hY j hj hj'
    let := hR j hj (by omega)
    let := hM j hj (by omega)
    apply subsingleton_ext_of_summandsOfFiniteSums S.X₃ hY j
    exact Ext.addEquivBiprod.injective.subsingleton
  exact (projective_iff_extClass_eq_zero hS).2 (Subsingleton.elim _ _)

/-- The conjecture holds if the kernel of a projective presentation of `M`
has a finite resolution by direct summands of finite sums of `R ⊕ M`. -/
theorem commutative_of_syzygy_resolution {R : Type u} [CommRing R] [IsNoetherianRing R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂]
    [Module.Finite R S.X₃]
    (hK : (summandsOfFiniteSums (ModuleCat.of R R ⊞ S.X₃)).hasFiniteResolution S.X₁) :
    CommutativeAuslanderReiten R S.X₃ := by
  intro hMR hMM
  obtain ⟨d, hd⟩ := ObjectProperty.hasFiniteResolution_iff.mp hK
  exact projective_of_syzygy_resolution_length hS hd
    (fun j hj _ => hMR j hj) (fun j hj _ => hMM j hj)

/-- An Auslander bound for `M` is a cutoff independent of the finitely generated
target `N` whenever `Ext^i(M,N)` eventually vanishes. -/
def IsAuslanderBound {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (b : ℕ) : Prop :=
  ∀ (N : ModuleCat.{u} R) [Module.Finite R N],
    (∃ d : ℕ, ∀ i > d, Subsingleton (Ext M N i)) → ∀ i > b, Subsingleton (Ext M N i)

private theorem subsingleton_ext_fin_power {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {i : ℕ} (h : Subsingleton (Ext M (ModuleCat.of R R) i)) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (Fin n → R)) i) := by
  let F := fun _ : Fin n => ModuleCat.of R R
  let e := ModuleCat.biproductIsoPi F
  let : Subsingleton (Ext M (biproduct F) i) :=
    (Ext.addEquivBiproduct M (biproduct.isBilimit F) i).injective.subsingleton
  let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e.symm)
  exact iso.toEquiv.subsingleton_congr.2 (inferInstanceAs (Subsingleton (Ext M (biproduct F) i)))

/-- The one-step target-variable vanishing criterion in Divaani-Aazar–Mahin Fallah–Tousi,
Lemma 2.1(i). Only the two adjacent Ext groups against the middle term are needed. -/
theorem subsingleton_ext_iff_of_shortExact_target {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ)
    (h₀ : Subsingleton (Ext M S.X₂ i)) (h₁ : Subsingleton (Ext M S.X₂ (i + 1))) :
    Subsingleton (Ext M S.X₁ (i + 1)) ↔ Subsingleton (Ext M S.X₃ i) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ M hS x rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ M hS x (Subsingleton.elim _ _) rfl
    rw [Subsingleton.elim y 0, Ext.zero_comp]

/-- For a finite free presentation, it suffices to test the two degrees against the ring. -/
theorem subsingleton_ext_kernel_succ_iff_of_two_degrees {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) {i : ℕ}
    (h₀ : Subsingleton (Ext M (ModuleCat.of R R) i))
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) (i + 1)))
    {n : ℕ} (f : (Fin n → R) →ₗ[R] N) (hf : Function.Surjective f) :
    Subsingleton (Ext M (ModuleCat.of R (LinearMap.ker f)) (i + 1)) ↔
      Subsingleton (Ext M N i) :=
  subsingleton_ext_iff_of_shortExact_target M (LinearMap.shortExact_shortComplexKer hf) i
    (subsingleton_ext_fin_power M h₀ n) (subsingleton_ext_fin_power M h₁ n)

/-- Dimension shifting in the target under full positive orthogonality to the ring. -/
theorem subsingleton_ext_kernel_succ_iff {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    {n : ℕ} (f : (Fin n → R) →ₗ[R] N) (hf : Function.Surjective f) {i : ℕ} (hi : 0 < i) :
    Subsingleton (Ext M (ModuleCat.of R (LinearMap.ker f)) (i + 1)) ↔
      Subsingleton (Ext M N i) :=
  subsingleton_ext_kernel_succ_iff_of_two_degrees M N (hMR i hi) (hMR _ (by omega)) f hf

private theorem eventually_subsingleton_ext_kernel {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    {n : ℕ} (f : (Fin n → R) →ₗ[R] N) (hf : Function.Surjective f)
    {d : ℕ} (hN : ∀ i > d, Subsingleton (Ext M N i)) :
    ∀ i > d + 1, Subsingleton (Ext M (ModuleCat.of R (LinearMap.ker f)) i) := by
  intro i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact (subsingleton_ext_kernel_succ_iff M N hMR f hf (by omega)).2 (hN j (by omega))

/-- If the positive Ext groups from `M` to the ring vanish, a finite Auslander
bound can be lowered one step at a time to zero using finitely generated syzygies. -/
theorem isAuslanderBound_zero {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    {b : ℕ} (hb : IsAuslanderBound M b) : IsAuslanderBound M 0 := by
  induction b with
  | zero => exact hb
  | succ b ih =>
    apply ih
    intro N _ hev i hi
    obtain ⟨d, hd⟩ := hev
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R N
    apply (subsingleton_ext_kernel_succ_iff M N hMR f hf (by omega : 0 < i)).1
    apply hb (ModuleCat.of R (LinearMap.ker f)) ⟨d + 1, ?_⟩ (i + 1) (by omega)
    exact eventually_subsingleton_ext_kernel M N hMR f hf hd

/-- Under the two original Ext vanishings, projectivity is equivalent to the
existence of a finite Auslander bound for `M`. The reverse implication is the
modulewise Auslander-condition case of Christensen and Holm, arXiv:0801.0401. -/
theorem projective_iff_exists_auslander_bound (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hMR : ∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) :
    Module.Projective R M ↔ ∃ b : ℕ, IsAuslanderBound (ModuleCat.of R M) b := by
  let X := ModuleCat.of R M
  constructor
  · intro h
    let : Projective X := X.projective_of_categoryTheory_projective
    refine ⟨0, fun N _ _ i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact Ext.subsingleton_of_projective X N j
  · rintro ⟨b, hb⟩
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    have hK := eventually_subsingleton_ext_kernel X X hMR f hf hMM
    let := isAuslanderBound_zero X hMR hb (ModuleCat.of R (LinearMap.ker f))
      ⟨1, hK⟩ 1 Nat.zero_lt_one
    exact (projective_iff_extClass_eq_zero (LinearMap.shortExact_shortComplexKer hf)).2
      (Subsingleton.elim _ _)

/-- The commutative conjecture for a module satisfying Auslander's condition. -/
theorem commutative_of_auslander_bound (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] {b : ℕ}
    (hb : IsAuslanderBound (ModuleCat.of R M) b) : CommutativeAuslanderReiten R M :=
  fun hMR hMM => (projective_iff_exists_auslander_bound R M hMR hMM).2 ⟨b, hb⟩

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

/-- Shift an Ext degree along a finite free syzygy in the target.
Only the intervening degrees against the ring are needed. -/
theorem IsFiniteFreeSyzygy.ext_shift_iff {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K)
    (p : ℕ)
    (hR : ∀ i, p ≤ i → i ≤ p + d → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Subsingleton (Ext M K (p + d)) ↔ Subsingleton (Ext M M p) := by
  induction hK with
  | zero => exact Iff.rfl
  | @step d n Y K prev f hf e ih =>
    exact (subsingleton_ext_iso_iff M e _).trans <|
      (subsingleton_ext_kernel_succ_iff_of_two_degrees M Y
        (hR (p + d) (by omega) (by omega))
        (hR (p + d + 1) (by omega) (by omega)) f hf).trans
        (ih fun i hi hi' => hR i hi (by omega))

/-- In the degree of a positive syzygy, Ext detects projectivity. -/
theorem IsFiniteFreeSyzygy.ext_top_iff_projective {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K) (hd : 0 < d)
    (hR : ∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Subsingleton (Ext M K d) ↔ Module.Projective R M := by
  induction hK with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | @step d n Y K prev f hf e ih =>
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
      exact (subsingleton_ext_kernel_succ_iff_of_two_degrees M Y
        (hR (j + 1) (by omega) (by omega)) (hR (j + 2) (by omega) (by omega)) f hf).trans
        (ih (by omega) fun i hi hi' => hR i hi (by omega))

/-- For a degree-`d` syzygy `K`, the two Ext hypotheses imply vanishing above
`d`. In degree `d > 0`, vanishing is equivalent to projectivity of `M`. -/
theorem IsFiniteFreeSyzygy.ext_vanishing {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Ext M M i)) :
    (∀ i > d, Subsingleton (Ext M K i)) ∧
      (0 < d → (Subsingleton (Ext M K d) ↔ Module.Projective R M)) := by
  refine ⟨?_, fun hd => hK.ext_top_iff_projective hd (fun i hi _ => hMR i hi)⟩
  intro i hi
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hi.le
  exact (hK.ext_shift_iff p (fun i hi _ => hMR i (by omega))).2 (hMM p (by omega))

/-- If two finite free syzygies are isomorphic, a single self-extension degree
(the gap between them) tests projectivity. This is the periodicity step used
with Chen, Remark 6.6, and Honma–Usui, Proposition 4.11. -/
theorem projective_iff_self_ext_of_repeated_syzygy {R : Type u} [CommRing R]
    {M A B : ModuleCat.{u} R} {a b : ℕ}
    (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M b B)
    (hab : a < b) (e : A ≅ B)
    (hR : ∀ i, 0 < i → i ≤ b → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Projective R M ↔ Subsingleton (Ext M M (b - a)) := by
  have hb : b - a + a = b := Nat.sub_add_cancel hab.le
  have shift := hA.ext_shift_iff (b - a) (fun i hi hi' => hR i (by omega) (by omega))
  rw [hb] at shift
  exact (hB.ext_top_iff_projective (by omega) hR).symm.trans
    ((subsingleton_ext_iso_iff M e b).symm.trans shift)

/-- Over a self-injective ring, a repeat at stages `a < b` detects projectivity
by the single self-Ext degree `b - a`, as in the periodic case of Chen's Remark 6.6. -/
theorem projective_iff_self_ext_of_self_injective_repeated_syzygy {R : Type u} [CommRing R]
    [Module.Injective R R] {M A B : ModuleCat.{u} R} {a b : ℕ}
    (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M b B)
    (hab : a < b) (e : A ≅ B) :
    Module.Projective R M ↔ Subsingleton (Ext M M (b - a)) := by
  let : Injective (ModuleCat.of R R) := Module.injective_object_of_injective_module R R
  apply projective_iff_self_ext_of_repeated_syzygy hA hB hab e
  intro i hi _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact Ext.subsingleton_of_injective M _ j

private theorem subsingleton_ext_biproduct_iff {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) {n : ℕ} (Y : Fin n → ModuleCat.{u} R) (i : ℕ) :
    Subsingleton (Ext M (biproduct Y) i) ↔ ∀ j, Subsingleton (Ext M (Y j) i) := by
  let e := Ext.addEquivBiproduct M (biproduct.isBilimit Y) i
  constructor
  · intro h j
    let : Subsingleton (∀ k, Ext M (Y k) i) := e.symm.injective.subsingleton
    exact (Function.surjective_eval (β := fun k => Ext M (Y k) i) j).subsingleton
  · intro h
    exact e.injective.subsingleton

/-- If t+1 consecutive positive syzygies are sums of the same t types,
vanishing through degree t against M suffices. For a nonprojective M,
each stage would require a summand type absent from all earlier stages. -/
theorem projective_of_finite_syzygy_window {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (s t : ℕ) (Y : Fin t → ModuleCat.{u} R)
    (h : ∀ a : Fin (t + 1), ∃ (K : ModuleCat.{u} R) (n : ℕ) (f : Fin n → Fin t),
      IsFiniteFreeSyzygy M (s + 1 + a.val) K ∧ Nonempty (K ≅ biproduct (fun j => Y (f j))))
    (hR : ∀ i, 0 < i → i ≤ s + 1 + t → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i, 0 < i → i ≤ t → Subsingleton (Ext M M i)) : Module.Projective R M := by
  classical
  by_contra hnp
  choose K n f hK iso using h
  let stage (a : Fin (t + 1)) := s + 1 + a.val
  have parts (a : Fin (t + 1)) (i : ℕ) :
      Subsingleton (Ext M (K a) i) ↔ ∀ j, Subsingleton (Ext M (Y (f a j)) i) :=
    (subsingleton_ext_iso_iff M (iso a).some i).trans (subsingleton_ext_biproduct_iff _ _ _)
  have witness (a : Fin (t + 1)) : ∃ j, ¬ Subsingleton (Ext M (Y (f a j)) (stage a)) := by
    by_contra! hall
    exact hnp (((hK a).ext_top_iff_projective (by omega)
      (fun i hi hi' => hR i hi (by omega))).1 ((parts a _).2 hall))
  choose j hj using witness
  have distinct (a b : Fin (t + 1)) (hab : a < b) : f a (j a) ≠ f b (j b) := by
    intro eq
    have hv := ((hK a).ext_shift_iff (b.val - a.val)
      (fun i hi hi' => hR i (by omega) (by omega))).2 (hM _ (by omega) (by omega))
    rw [show b.val - a.val + (s + 1 + a.val) = stage b by dsimp [stage]; omega] at hv
    exact hj b (eq ▸ (parts a _ |>.1 hv (j a)))
  have hinj : Function.Injective (fun a => f a (j a)) := by
    intro a b eq
    exact le_antisymm (le_of_not_gt fun hgt => distinct b a hgt eq.symm)
      (le_of_not_gt fun hlt => distinct a b hlt eq)
  have hc := Fintype.card_le_of_injective _ hinj
  simp at hc

/-- ARC holds if all sufficiently high syzygies decompose into finite sums of modules
from one finite family. Multiplicities may grow: only the set of summand types
matters for Ext vanishing. This applies to high Gorenstein-projective syzygies
over a commutative local algebra of finite CM type. -/
theorem commutative_of_finite_syzygy_type {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] {ι : Type*} [Finite ι]
    (Y : ι → ModuleCat.{u} R) (start : ℕ)
    (h : ∀ d : ℕ, ∃ (K : ModuleCat.{u} R) (n : ℕ) (f : Fin n → ι),
      IsFiniteFreeSyzygy M (start + d) K ∧ Nonempty (K ≅ biproduct (fun j => Y (f j)))) :
    CommutativeAuslanderReiten R M := by
  obtain ⟨t, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  intro hR hM
  apply projective_of_finite_syzygy_window M start t (fun j => Y (e.symm j)) _
    (fun i hi _ => hR i hi) (fun i hi _ => hM i hi)
  intro a
  obtain ⟨K, n, f, hK, iso⟩ := h (1 + a.val)
  refine ⟨K, n, fun j => e (f j), ?_, ?_⟩
  · simpa only [Nat.add_assoc] using hK
  · simpa only [Equiv.symm_apply_apply] using iso

/-- Over a finite commutative ring, a uniform bound on the numbers of generators
of syzygies suffices for ARC. All chosen syzygies are quotients of the same
finite free module, whose finite set of submodules forces two kernels to agree. -/
theorem commutative_of_bounded_syzygies_of_finite_ring
    {R : Type u} [CommRing R] [Finite R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (h : ∀ d : ℕ, ∃ (K : ModuleCat.{u} R) (f : (Fin n → R) →ₗ[R] K),
      IsFiniteFreeSyzygy M d K ∧ Function.Surjective f) :
    CommutativeAuslanderReiten R M := by
  classical
  choose K f hK hf using h
  obtain ⟨a, b, hab, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun d => LinearMap.ker (f d)) (fun _ => Set.mem_univ _)
  let e := ((f a).quotKerEquivOfSurjective (hf a)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ heq ≪≫ₗ (f b).quotKerEquivOfSurjective (hf b)
  intro hMR hMM
  exact (projective_iff_self_ext_of_repeated_syzygy (hK a) (hK b) hab e.toModuleIso
    (fun i hi _ => hMR i hi)).2 (hMM (b - a) (by omega))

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

open IsLocalRing TensorProduct

/-- Lifting a residue-field basis gives a finite free cover in which every
coordinate of every relation belongs to the maximal ideal. -/
private theorem exists_cover_with_minimal_relations {R : Type u} [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f ∧
      ∀ (x : LinearMap.ker f) (i : Fin n), x.val i ∈ maximalIdeal R := by
  classical
  let k := ResidueField R
  let : Module.Free k (k ⊗[R] M) := Module.Free.of_divisionRing k _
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
  intro x i
  have hx : ∑ i, (x.val i) • v i = 0 := x.property
  have hsum : Fintype.linearCombination k (fun i => b i) (fun i => residue R (x.val i)) = 0 := by
    change ∑ i, (algebraMap R k (x.val i)) • b i = 0
    simpa only [map_sum, map_smul, map_zero, q, hv, algebraMap_smul] using congrArg q hx
  have hcoeff := (linearIndependent_iff_injective_fintypeLinearCombination.mp b.linearIndependent)
    (hsum.trans (map_zero _).symm)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hcoeff i)

/-- A square-zero maximal ideal annihilates the kernel of a minimal cover. -/
private theorem exists_cover_torsion_kernel {R : Type u} [CommRing R] [IsLocalRing R]
    (hm : maximalIdeal R ^ 2 = ⊥) (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f ∧
      Module.IsTorsionBySet R (LinearMap.ker f) (maximalIdeal R) := by
  obtain ⟨n, f, hf, hmin⟩ := exists_cover_with_minimal_relations M
  refine ⟨n, f, hf, fun x a => ?_⟩
  apply Subtype.ext
  funext i
  have hprod := Ideal.mul_mem_mul a.property (hmin x i)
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

/-- In a projective presentation, vanishing of Ext¹ is the extension property
for maps from the kernel into the target. -/
theorem ext_one_iff_extend {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] :
    Subsingleton (Ext T.X₃ N 1) ↔ ∀ f : T.X₁ ⟶ N, ∃ g : T.X₂ ⟶ N, T.f ≫ g = f := by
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

/-- Under first Ext vanishing against the ring, ordinary first Ext into N
vanishes exactly when every map from the first syzygy to N factors through a
finite free module. Compare the projectively trivial maps in He–Pan, §2.4. -/
theorem ext_one_iff_syzygy_maps_factor_through_free {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) {m : ℕ} (f : (Fin m → R) →ₗ[R] M) (hf : Function.Surjective f)
    (hR : Subsingleton (Ext M (ModuleCat.of R R) 1)) :
    Subsingleton (Ext M N 1) ↔ ∀ a : ModuleCat.of R (LinearMap.ker f) ⟶ N,
      ∃ (n : ℕ) (b : ModuleCat.of R (LinearMap.ker f) ⟶ ModuleCat.of R (Fin n → R))
        (c : ModuleCat.of R (Fin n → R) ⟶ N), b ≫ c = a := by
  let S := f.shortComplexKer
  have hS := LinearMap.shortExact_shortComplexKer hf
  rw [ext_one_iff_extend N hS]
  constructor
  · intro h a
    obtain ⟨g, hg⟩ := h a
    exact ⟨m, S.f, g, hg⟩
  · intro h a
    obtain ⟨n, b, c, rfl⟩ := h a
    obtain ⟨g, hg⟩ := (ext_one_iff_extend _ hS).1 (subsingleton_ext_fin_power M hR n) b
    exact ⟨g ≫ c, by rw [← Category.assoc, hg]⟩

/-- Restriction along a surjective ring map injects ordinary first extensions
(Zhang–Zhou, Lemma 3.1). A lift over the smaller ring is already linear over
the quotient because every scalar in the quotient has a preimage. -/
theorem restrictScalars_injective_ext_one {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (X Y : ModuleCat.{u} S) :
    Function.Injective ((ModuleCat.restrictScalars f).mapExtAddHom X Y 1) := by
  let F := ModuleCat.restrictScalars.{u} f
  have full {U V : ModuleCat.{u} S} (g : F.obj U ⟶ F.obj V) :
      ∃ t : U ⟶ V, F.map t = g := by
    refine ⟨ModuleCat.ofHom { toFun := g, map_add' := g.hom.map_add, map_smul' := ?_ }, ?_⟩
    · intro s x
      obtain ⟨r, rfl⟩ := hf s
      exact g.hom.map_smul r x
    · rfl
  let P : ProjectivePresentation X := Classical.arbitrary _
  let T := ShortComplex.mk _ _ (kernel.condition P.f)
  have hT : T.ShortExact := { exact := ShortComplex.exact_kernel P.f }
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT Y x
    (Ext.eq_zero_of_projective _) (add_zero 1)
  let a := Ext.homEquiv₀ v
  have hv : Ext.mk₀ a = v := Ext.mk₀_homEquiv₀_apply _
  rw [← hv] at hx ⊢
  change (hT.extClass.comp (Ext.mk₀ a) (add_zero 1)).mapExactFunctor F = 0 at hx
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_mk₀] at hx
  obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ (hT.map_of_exact F) (F.obj Y)
    (Ext.mk₀ (F.map a)) (add_zero 1) hx
  obtain ⟨t, ht⟩ := full (Ext.homEquiv₀ w)
  have hcomp : T.f ≫ t = a := by
    apply F.map_injective
    apply (Ext.mk₀_bijective _ _).injective
    rw [Functor.map_comp, ht, ← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
    exact hw
  rw [← hcomp, ← Ext.mk₀_comp_mk₀]
  exact hT.extClass_comp_assoc _

/-- Source-variable counterpart of the target shift, as in Divaani-Aazar–Mahin
Fallah–Tousi, Lemma 2.1(ii). The middle term need only be orthogonal in two degrees. -/
theorem subsingleton_ext_iff_of_shortExact_source {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) (i : ℕ)
    (h₀ : Subsingleton (Ext T.X₂ N i)) (h₁ : Subsingleton (Ext T.X₂ N (i + 1))) :
    Subsingleton (Ext T.X₃ N (i + 1)) ↔ Subsingleton (Ext T.X₁ N i) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N x (add_comm 1 i)
      (Subsingleton.elim _ _)
    rw [Subsingleton.elim v 0, Ext.comp_zero]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Subsingleton.elim _ _)
      (add_comm 1 i)
    rw [Subsingleton.elim v 0, Ext.comp_zero]

/-- Dimension shifting in the first argument of Ext along a projective presentation. -/
theorem ext_succ_iff_kernel {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] (n : ℕ) :
    Subsingleton (Ext T.X₃ N (n + 2)) ↔ Subsingleton (Ext T.X₁ N (n + 1)) :=
  subsingleton_ext_iff_of_shortExact_source N hT (n + 1)
    (Ext.subsingleton_of_projective _ _ n) (Ext.subsingleton_of_projective _ _ (n + 1))

/-- Clear one common denominator in a map out of a finitely presented module,
extend the resulting map over the original ring, and divide by the denominator. -/
private theorem extend_after_localizing {R : Type u} [CommRing R] (S : Submonoid R)
    {K P N : ModuleCat.{u} R} [Module.FinitePresentation R K] (f : K ⟶ P)
    (h : ∀ a : K ⟶ N, ∃ b : P ⟶ N, f ≫ b = a)
    (a : K.localizedModule S ⟶ N.localizedModule S) :
    ∃ b : P.localizedModule S ⟶ N.localizedModule S, ModuleCat.localizedModuleMap S f ≫ b = a := by
  let F := ModuleCat.localizedModuleFunctor S
  obtain ⟨⟨g, s⟩, hs⟩ := IsLocalizedModule.surj S (IsLocalizedModule.mapExtendScalars S
    (K.localizedModuleMkLinearMap S) (N.localizedModuleMkLinearMap S) (Localization S)) a.hom
  obtain ⟨b, hb⟩ := h (ModuleCat.ofHom g)
  have he : (F.map f ≫ F.map b).hom = (s : R) • a.hom := by
    rw [← F.map_comp, hb]
    exact hs.symm
  refine ⟨ModuleCat.ofHom (IsLocalization.mk' (Localization S) 1 s • (F.map b).hom), ?_⟩
  apply ModuleCat.hom_ext
  ext x
  change IsLocalization.mk' (Localization S) 1 s • ((F.map f ≫ F.map b).hom x) = a.hom x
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

private theorem subsingleton_ext_ring_localized {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Submonoid R) (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (h : Subsingleton (Ext M (ModuleCat.of R R) (n + 1))) :
    Subsingleton (Ext (M.localizedModule S) (ModuleCat.of (Localization S) (Localization S)) (n + 1)) := by
  let A := ModuleCat.of R R
  let : IsLocalizedModule S (A.localizedModuleMkLinearMap S) := ModuleCat.localizedModule_isLocalizedModule _ _
  let e := (LinearEquiv.extendScalarsOfIsLocalization S (Localization S) (IsLocalizedModule.linearEquiv S
    (A.localizedModuleMkLinearMap S) (Algebra.linearMap R (Localization S)))).toModuleIso
  exact (subsingleton_ext_iso_iff _ e _).1 (subsingleton_ext_localized S M A n h)

/-- A local form of the finite syzygy window. At each maximal ideal the
summand types, first positive stage and Ext bounds may be chosen independently.
Compare the Artinian local-global theorem of Luo–Liu, Theorem 5.3. -/
theorem projective_of_local_finite_syzygy_windows {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (s t : MaximalSpectrum R → ℕ)
    (h : ∀ p : MaximalSpectrum R,
      ∃ Y : Fin (t p) → ModuleCat.{u} (Localization.AtPrime p.asIdeal),
        ∀ a : Fin (t p + 1), ∃ (K : ModuleCat.{u} (Localization.AtPrime p.asIdeal))
          (n : ℕ) (f : Fin n → Fin (t p)),
          IsFiniteFreeSyzygy (M.localizedModule p.asIdeal.primeCompl) (s p + 1 + a.val) K ∧
            Nonempty (K ≅ biproduct (fun j => Y (f j))))
    (hR : ∀ p i, 0 < i → i ≤ s p + 1 + t p → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ p i, 0 < i → i ≤ t p → Subsingleton (Ext M M i)) : Module.Projective R M := by
  let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  apply Module.projective_of_localization_maximal' (fun p _ => Localization.AtPrime p)
    (fun p _ => M.localizedModule p.primeCompl) (fun p _ => M.localizedModuleMkLinearMap p.primeCompl)
  intro I hI
  let p : MaximalSpectrum R := ⟨I, hI⟩
  obtain ⟨Y, hY⟩ := h p
  apply projective_of_finite_syzygy_window _ (s p) (t p) Y hY
  · intro i hi hi'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact subsingleton_ext_ring_localized I.primeCompl M j (hR p _ hi hi')
  · intro i hi hi'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact subsingleton_ext_localized I.primeCompl M M j (hM p _ hi hi')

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
    exact subsingleton_ext_ring_localized S M n (hMR _ (by omega))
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

/-- The degreewise vanishing statement of Zhang–Zhou, Lemma 2.1, for one finite
free syzygy. Dimension shifting uses only the two displayed degrees against the ring. -/
theorem self_ext_syzygy_iff {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f) (j : ℕ)
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) (j + 1)))
    (h₂ : Subsingleton (Ext M (ModuleCat.of R R) (j + 2))) :
    let K := ModuleCat.of R (LinearMap.ker f)
    Subsingleton (Ext K K (j + 1)) ↔ Subsingleton (Ext M M (j + 1)) :=
  (ext_succ_iff_kernel _ (LinearMap.shortExact_shortComplexKer hf) j).symm.trans
    (subsingleton_ext_kernel_succ_iff_of_two_degrees M M h₁ h₂ f hf)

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
    exact (self_ext_syzygy_iff M f hf j (hMR _ (by omega)) (hMR _ (by omega))).2
      (hMM _ (Nat.zero_lt_succ j))

/-- The vanishing assertions in Zhang–Zhou, Lemma 2.1, for every finite free
syzygy. Any prescribed range of positive self-Ext degrees can be tested on it. -/
theorem IsFiniteFreeSyzygy.self_ext_iff {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) :
    (∀ i > 0, Subsingleton (Ext K (ModuleCat.of R R) i)) ∧
      (∀ j : ℕ, Subsingleton (Ext K K (j + 1)) ↔ Subsingleton (Ext M M (j + 1))) := by
  have src {X Y : ModuleCat.{u} R} (e : X ≅ Y) (N : ModuleCat.{u} R) (i : ℕ) :
      Subsingleton (Ext X N i) ↔ Subsingleton (Ext Y N i) :=
    ((forget AddCommGrpCat).mapIso
      ((extFunctor (C := ModuleCat.{u} R) i ⋙ (evaluation _ _).obj N).mapIso e.symm.op)).toEquiv.subsingleton_congr
  induction hK with
  | zero => exact ⟨hMR, fun _ => Iff.rfl⟩
  | @step d n Y K prev f hf e ih =>
    let L := ModuleCat.of R (LinearMap.ker f)
    constructor
    · intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      exact (src e _ _).2 ((ext_succ_iff_kernel _ (LinearMap.shortExact_shortComplexKer hf) j).1
        (ih.1 _ (by omega)))
    · intro j
      exact (src e K _).trans <| (subsingleton_ext_iso_iff L e _).trans <|
        (self_ext_syzygy_iff Y f hf j (ih.1 _ (by omega)) (ih.1 _ (by omega))).trans (ih.2 j)

/-- If the finite kernel of a finite free cover is projective, Ext¹(M,R) = 0
forces the original cover to split. -/
theorem projective_of_projective_kernel {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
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

/-- A finite free presentation with flat kernel detects projectivity by Ext¹ against the ring. -/
theorem projective_iff_ext_one_of_flat_kernel {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f)
    [Module.Flat R (LinearMap.ker f)] :
    Module.Projective R M ↔ Subsingleton (Ext M (ModuleCat.of R R) 1) := by
  constructor
  · intro h
    let : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M _ 0
  · let : Module.FinitePresentation R (LinearMap.ker f) := Module.finitePresentation_of_finite R _
    exact projective_of_projective_kernel M f hf Module.Flat.projective_of_finitePresentation

/-- The weak global dimension ≤ 1 case, expressed by flatness of all ideals.
The tensor square for the inclusions of an ideal and a presentation kernel
shows that the kernel is flat. -/
theorem projective_iff_ext_one_of_flat_ideals {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hflat : ∀ I : Ideal R, Module.Flat R I) (M : ModuleCat.{u} R) [Module.Finite R M] :
    Module.Projective R M ↔ Subsingleton (Ext M (ModuleCat.of R R) 1) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let K := LinearMap.ker f
  have : Module.Flat R K := by
    apply Module.Flat.iff_rTensor_injective'.2
    intro I
    let : Module.Flat R I := hflat I
    have hinj : Function.Injective (TensorProduct.map I.subtype K.subtype) := by
      rw [← LinearMap.rTensor_comp_lTensor]
      exact (Module.Flat.rTensor_preserves_injective_linearMap I.subtype I.injective_subtype).comp
        (Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype)
    rw [← LinearMap.lTensor_comp_rTensor] at hinj
    exact Function.Injective.of_comp hinj
  exact projective_iff_ext_one_of_flat_kernel M f hf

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

private theorem subsingleton_of_group_retract {G H : AddCommGrpCat.{u}} (t : Retract G H)
    (h : Subsingleton H) : Subsingleton G := by
  have inv (z : G) : t.r (t.i z) = z := ConcreteCategory.congr_hom t.retract z
  exact ⟨fun x y => (inv x).symm.trans
    ((congrArg (fun z => t.r z) (@Subsingleton.elim H h (t.i x) (t.i y))).trans (inv y))⟩

/-- Modules obtained from add(Y) by finitely many extensions and direct summands,
as in the extension filtrations of Luo–Liu, §2.2. -/
inductive InAddExtensionClosure {R : Type u} [Ring R] (Y : ModuleCat.{u} R) :
    ModuleCat.{u} R → Prop where
  | ofAdd {X} (h : summandsOfFiniteSums Y X) : InAddExtensionClosure Y X
  | extension {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
      (h₁ : InAddExtensionClosure Y S.X₁) (h₃ : InAddExtensionClosure Y S.X₃) :
      InAddExtensionClosure Y S.X₂
  | summand {X Z} (r : Retract X Z) (h : InAddExtensionClosure Y Z) : InAddExtensionClosure Y X

theorem InAddExtensionClosure.subsingleton_ext {R : Type u} [Ring R] {Y X : ModuleCat.{u} R}
    (h : InAddExtensionClosure Y X) (M : ModuleCat.{u} R) (i : ℕ)
    (hY : Subsingleton (Ext M Y i)) : Subsingleton (Ext M X i) := by
  induction h with
  | ofAdd h => exact subsingleton_ext_of_summandsOfFiniteSums M h i hY
  | extension hS _ _ ih₁ ih₃ =>
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ M hS x (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  | summand r _ ih => exact subsingleton_of_group_retract (r.map (extFunctorObj M i)) ih

/-- Once a later syzygy is generated by extensions and summands of an earlier
one, the gap b−a is the only self-Ext degree needed to test projectivity. -/
theorem projective_iff_self_ext_of_syzygy_extensions {R : Type u} [CommRing R]
    {M A B : ModuleCat.{u} R} {a b : ℕ} (hA : IsFiniteFreeSyzygy M a A)
    (hB : IsFiniteFreeSyzygy M b B) (hab : a < b) (hBA : InAddExtensionClosure A B)
    (hR : ∀ i, 0 < i → i ≤ b → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Projective R M ↔ Subsingleton (Ext M M (b - a)) := by
  constructor
  · intro hp
    let : Projective M := M.projective_of_categoryTheory_projective
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b - a ≠ 0)
    rw [hn]
    exact Ext.subsingleton_of_projective M M n
  · intro hM
    have hv := (hA.ext_shift_iff (b - a) (fun i hi hi' => hR i (by omega) (by omega))).2 hM
    rw [Nat.sub_add_cancel hab.le] at hv
    exact (hB.ext_top_iff_projective (by omega) hR).1 (hBA.subsingleton_ext M b hv)

/-- Self-Ext vanishing in a fixed degree passes to a direct summand. -/
theorem subsingleton_self_ext_of_retract {A : Type u} [Ring A] {X M : ModuleCat.{u} A}
    (r : Retract X M) (n : ℕ) (h : Subsingleton (Ext M M n)) : Subsingleton (Ext X X n) := by
  let a := r.op.map (extFunctor (C := ModuleCat.{u} A) n ⋙ (evaluation _ _).obj X)
  let b := r.map (extFunctorObj M n)
  exact subsingleton_of_group_retract (a.trans b) h

/-- A quotient of a module over a surjective algebra inherits the algebra action
even when the quotient is originally presented only over the base ring. -/
private theorem exists_module_on_surjective_image {D A : Type u} [CommRing D] [CommRing A]
    [Algebra D A] (hA : Function.Surjective (algebraMap D A)) {M V : Type u}
    [AddCommGroup M] [Module A M] [Module D M] [IsScalarTower D A M]
    [AddCommGroup V] [Module D V] (p : M →ₗ[D] V) (hp : Function.Surjective p) :
    ∃ m : Module A V, letI := m; IsScalarTower D A V := by
  let I := RingHom.ker (algebraMap D A)
  have hI : Module.IsTorsionBySet D V I := by
    intro v d
    obtain ⟨w, rfl⟩ := hp v
    have hw : (d : D) • w = 0 := by
      rw [← algebraMap_smul A, show algebraMap D A (d : D) = 0 from d.property, zero_smul]
    rw [← p.map_smul, hw, map_zero]
  let : Module (D ⧸ I) V := hI.module
  let e := RingHom.quotientKerEquivOfSurjective hA
  let m := Module.compHom V e.symm.toRingHom
  refine ⟨m, ?_⟩
  let : Module A V := m
  apply IsScalarTower.of_algebraMap_smul
  intro d v
  change e.symm (algebraMap D A d) • v = d • v
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
  exact hI.mk_smul d v

private theorem projective_over_surjective_algebra {D A V : Type u} [CommRing D] [CommRing A]
    [Algebra D A] (hA : Function.Surjective (algebraMap D A))
    [AddCommGroup V] [Module D V] [Module A V] [IsScalarTower D A V]
    [Module.Finite A V] [Module.Projective D V] : Module.Projective A V := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A V
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (f.restrictScalars D)
    (LinearMap.id : V →ₗ[D] V) hf
  exact Module.Projective.of_split (s.extendScalarsOfSurjective hA) f
    (LinearMap.ext fun x => DFunLike.congr_fun hs x)

/-- Over a homomorphic image of a principal ideal domain, a finite module is
projective if and only if its first self-Ext vanishes. -/
theorem projective_iff_self_ext_one_of_pid_cover {D A : Type u} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [CommRing A] [Algebra D A] (hA : Function.Surjective (algebraMap D A))
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Projective A M ↔ Subsingleton (Ext M M 1) := by
  constructor
  · intro hp
    let : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M M 0
  intro h
  classical
  let : Module D M := Module.compHom M (algebraMap D A)
  let : IsScalarTower D A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module.Finite D A := Module.Finite.of_surjective (Algebra.linearMap D A) hA
  let : Module.Finite D M := Module.Finite.trans A M
  let : IsNoetherianRing A := isNoetherianRing_of_surjective D A (algebraMap D A) hA
  obtain ⟨n, ι, inst, p, hp, k, ⟨e⟩⟩ := Module.equiv_free_prod_directSum D M
  let W := Fin n →₀ D
  let C := fun i : ι => D ⧸ Ideal.span {p i ^ k i}
  let E : M ≃ₗ[D] W × (∀ i, C i) :=
    e.trans ((LinearEquiv.refl D W).prodCongr (DirectSum.linearEquivFunOnFintype D ι C))
  let qW := (LinearMap.fst D W (∀ i, C i)).comp E.toLinearMap
  have hw : Function.Surjective qW := fun w => ⟨E.symm (w, 0), by simp [qW]⟩
  let q (i : ι) := (LinearMap.proj i).comp ((LinearMap.snd D W (∀ j, C j)).comp E.toLinearMap)
  have hc (i : ι) : Function.Surjective (q i) := fun x =>
    ⟨E.symm (0, Pi.single i x), by simp [q]⟩
  obtain ⟨mW, tW⟩ := exists_module_on_surjective_image hA qW hw
  let : Module A W := mW
  let : IsScalarTower D A W := tW
  choose mC tC using fun i => exists_module_on_surjective_image hA (q i) (hc i)
  let (i : ι) : Module A (C i) := mC i
  let (i : ι) : IsScalarTower D A (C i) := tC i
  let E' : M ≃ₗ[A] W × (∀ i, C i) := E.extendScalarsOfSurjective hA
  let : Module.Finite A W := Module.Finite.of_restrictScalars_finite D A W
  let : Module.Projective A W := projective_over_surjective_algebra hA
  have proj (i : ι) : Module.Projective A (C i) := by
    let ins := (LinearMap.inr A W (∀ j, C j)).comp (LinearMap.single A C i)
    let pr := (LinearMap.proj i).comp (LinearMap.snd A W (∀ j, C j))
    let r : Retract (ModuleCat.of A (C i)) M :=
      ⟨ModuleCat.ofHom (E'.symm.toLinearMap.comp ins), ModuleCat.ofHom (pr.comp E'.toLinearMap),
        ModuleCat.hom_ext (LinearMap.ext fun x => by simp [ins, pr])⟩
    have hlen := isFiniteLength_quotient_span_singleton (R := D)
      (mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero (k i) (hp i).ne_zero))
    let : IsArtinian A (C i) := isArtinian_of_tower D
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).2
    let gen := LinearMap.toSpanSingleton A (C i) 1
    have hgen : Function.Surjective gen := by
      intro y
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨algebraMap D A d, ?_⟩
      change algebraMap D A d • (1 : C i) = _
      rw [algebraMap_smul]
      change Ideal.Quotient.mk _ d * 1 = _
      rw [mul_one]
    exact projective_artinian_cyclic_of_ext_one _ gen hgen (subsingleton_self_ext_of_retract r 1 h)
  let : Module.Projective A (∀ i, C i) :=
    Module.Projective.of_equiv' (DirectSum.linearEquivFunOnFintype A ι C)
  exact Module.Projective.of_equiv' E'.symm

/-- The commutative Auslander–Reiten conjecture for every quotient of a PID,
including the zero ideal. -/
theorem commutative_of_pid_quotient {D : Type u} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    (I : Ideal D) (M : ModuleCat.{u} (D ⧸ I)) [Module.Finite (D ⧸ I) M] :
    CommutativeAuslanderReiten (D ⧸ I) M :=
  fun _ hMM => (projective_iff_self_ext_one_of_pid_cover (D := D)
    (A := D ⧸ I) Ideal.Quotient.mk_surjective M).2 (hMM 1 (by decide))

/-- The first self-Ext detects projectivity for finite modules over any
homomorphic image of a Dedekind domain. -/
theorem projective_iff_self_ext_one_of_dedekind_cover {D A : Type u} [CommRing D]
    [IsDedekindDomain D] [CommRing A] (f : D →+* A) (hf : Function.Surjective f)
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Projective A M ↔ Subsingleton (Ext M M 1) := by
  by_cases hfield : IsField D
  · let : IsPrincipalIdealRing D := hfield.isPrincipalIdealRing
    let : Algebra D A := f.toAlgebra
    exact projective_iff_self_ext_one_of_pid_cover (D := D) hf M
  constructor
  · intro hp
    let : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M M 0
  intro h
  let : IsNoetherianRing A := isNoetherianRing_of_surjective D A f hf
  let : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  apply Module.projective_of_localization_maximal' (fun q _ => Localization.AtPrime q)
    (fun q _ => M.localizedModule q.primeCompl) (fun q _ => M.localizedModuleMkLinearMap q.primeCompl)
  intro q hq
  let p := q.comap f
  have hp : p.IsMaximal := Ideal.comap_isMaximal_of_surjective f hf
  have : p.IsPrime := hp.isPrime
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp hfield
  let : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D hp0 _
  let g := Localization.localRingHom p q f rfl
  have hg : Function.Surjective g := (RingHom.surjectiveOnStalks_of_surjective hf).localRingHom_surjective p q rfl
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) := g.toAlgebra
  let X := M.localizedModule q.primeCompl
  let : Module.Finite (Localization.AtPrime q) X := Module.Finite.of_isLocalizedModule q.primeCompl
    (M.localizedModuleMkLinearMap q.primeCompl)
  apply (projective_iff_self_ext_one_of_pid_cover (D := Localization.AtPrime p) hg X).2
  exact subsingleton_ext_localized q.primeCompl M M 0 h

/-- The commutative Auslander–Reiten conjecture for an arbitrary ideal quotient
of a Dedekind domain. -/
theorem commutative_of_dedekind_quotient {D : Type u} [CommRing D] [IsDedekindDomain D]
    (I : Ideal D) (M : ModuleCat.{u} (D ⧸ I)) [Module.Finite (D ⧸ I) M] :
    CommutativeAuslanderReiten (D ⧸ I) M :=
  fun _ hMM => (projective_iff_self_ext_one_of_dedekind_cover (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective M).2 (hMM 1 (by decide))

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

private theorem commutative_of_reflexive_punctured_test {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (X : ModuleCat.{u} A) [Module.Finite A X]
    (hpun : FreeOnPuncturedSpectrum A X)
    (H : ∀ (L : ModuleCat.{u} A) [Module.Finite A L] [Module.IsReflexive A L],
      FreeOnPuncturedSpectrum A L → CommutativeAuslanderReiten A L) :
    CommutativeAuslanderReiten A X := by
  intro hXR hXX
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A X
  let K := ModuleCat.of A (LinearMap.ker f)
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' A K
  let L := ModuleCat.of A (LinearMap.ker g)
  have hKpun : FreeOnPuncturedSpectrum A K := fun q hq => freeLocus_subset_kernel X f hf (hpun q hq)
  have hLpun : FreeOnPuncturedSpectrum A L := fun q hq => freeLocus_subset_kernel K g hg (hKpun q hq)
  let : Module.IsReflexive A L := second_syzygy_isReflexive_of_ext_two X f hf g hg (hXR 2 (by decide))
  obtain ⟨hKR, hKK⟩ := ext_vanishing_for_syzygy X f hf hXR hXX
  obtain ⟨hLR, hLL⟩ := ext_vanishing_for_syzygy K g hg hKR hKK
  have hL := H L hLpun hLR hLL
  have hK := projective_of_projective_kernel K g hg hL (hKR 1 (by decide))
  exact projective_of_projective_kernel X f hf hK (hXR 1 (by decide))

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
    let : Module.Projective A X := commutative_of_reflexive_punctured_test X hpun
      (fun L _ _ hL hR hM => by
        let := H A L hL hR hM
        infer_instance) hXR hXX
    exact hnf Module.free_of_flat_of_isLocalRing

open scoped Pointwise

/-- The induced linear map after reducing both modules and the scalar ring modulo x. -/
abbrev quotientScalarMap {R : Type u} [CommRing R] (x : R)
    {U V : Type u} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (f : U →ₗ[R] V) :=
  (QuotSMulTop.map x f).extendScalarsOfSurjective (S := R ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective

/-- The cokernel in an exact two-periodic complex of projectives is projective
exactly when its second self-extension group vanishes. -/
theorem projective_iff_self_ext_two_of_exact_pair {R : Type u} [Ring R]
    {F G : Type u} [AddCommGroup F] [AddCommGroup G] [Module R F] [Module R G]
    [Module.Projective R F] [Module.Projective R G] (f : F →ₗ[R] G) (g : G →ₗ[R] F)
    (hfg : Function.Exact f g) (hgf : Function.Exact g f) :
    let M := ModuleCat.of R (G ⧸ LinearMap.range f)
    Module.Projective R M ↔ Subsingleton (Ext M M 2) := by
  let K := LinearMap.range f
  let M := ModuleCat.of R (G ⧸ K)
  let i := K.liftQ g hfg.linearMap_ker_eq.ge
  have hi : Function.Injective i := LinearMap.ker_eq_bot.mp
    (K.ker_liftQ_eq_bot g _ hfg.linearMap_ker_eq.le)
  have hex : Function.Exact i f.rangeRestrict := by
    intro y
    change f.rangeRestrict y = 0 ↔ ∃ z, i z = y
    rw [Subtype.ext_iff]
    change f y = 0 ↔ ∃ z, i z = y
    rw [hgf y]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨K.mkQ v, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨v, rfl⟩ := K.mkQ_surjective z
      exact ⟨v, rfl⟩
  let T := ModuleCat.shortComplexOfCompEqZero i f.rangeRestrict hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex hi f.surjective_rangeRestrict
  have hq := LinearMap.exact_subtype_mkQ K
  let S := ModuleCat.shortComplexOfCompEqZero K.subtype K.mkQ hq.linearMap_comp_eq_zero
  have hS := ModuleCat.shortComplex_shortExact S hq K.injective_subtype K.mkQ_surjective
  constructor
  · intro hp
    let : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M M 1
  · intro h
    have h₁ := (ext_succ_iff_kernel M hS 0).1 h
    obtain ⟨r, hr⟩ := (ext_one_iff_extend M hT).1 h₁ (𝟙 M)
    let s : Retract M (ModuleCat.of R F) := ⟨ModuleCat.ofHom i, r, hr⟩
    let : Projective M := s.projective
    exact M.projective_of_module_projective

/-- Reducing a factorization of multiplication by x gives exactness at the
middle term whenever multiplication by x on that term is injective. -/
private theorem exact_quotientScalarMap_of_factorization {R : Type u} [CommRing R] (x : R)
    {F G : Type u} [AddCommGroup F] [AddCommGroup G] [Module R F] [Module R G]
    (f : F →ₗ[R] G) (g : G →ₗ[R] F)
    (hfg : f.comp g = x • LinearMap.id) (hgf : g.comp f = x • LinearMap.id)
    (hx : IsSMulRegular G x) :
    Function.Exact (quotientScalarMap x f) (quotientScalarMap x g) := by
  intro z
  obtain ⟨v, rfl⟩ := (x • (⊤ : Submodule R G)).mkQ_surjective z
  change Submodule.Quotient.mk (g v) = (0 : QuotSMulTop x F) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hv
    obtain ⟨a, _, ha⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    have he : f a = v := hx (calc
      x • f a = f (x • a) := (f.map_smul _ _).symm
      _ = f (g v) := congrArg f ha
      _ = x • v := DFunLike.congr_fun hfg v)
    exact ⟨Submodule.Quotient.mk a, congrArg Submodule.Quotient.mk he⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := (x • (⊤ : Submodule R F)).mkQ_surjective a
    rw [← Submodule.Quotient.mk_eq_zero]
    change quotientScalarMap x g ((x • (⊤ : Submodule R G)).mkQ v) = 0
    rw [← ha]
    change Submodule.Quotient.mk (g (f b)) = (0 : QuotSMulTop x F)
    rw [Submodule.Quotient.mk_eq_zero]
    rw [show g (f b) = x • b from DFunLike.congr_fun hgf b]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.mem_top)

/-- The explicit matrix-factorization case underlying Takashima, Theorem 2.7
(Buchweitz and Eisenbud). Over R/(x), the cokernel of either reduced map is
projective exactly when its second self-Ext vanishes. -/
theorem projective_iff_self_ext_two_of_matrix_factorization {R : Type u} [CommRing R]
    (x : R) {F G : Type u} [AddCommGroup F] [AddCommGroup G] [Module R F] [Module R G]
    [Module.Free R F] [Module.Free R G] (f : F →ₗ[R] G) (g : G →ₗ[R] F)
    (hfg : f.comp g = x • LinearMap.id) (hgf : g.comp f = x • LinearMap.id)
    (hx : IsRegular x) :
    let A := R ⧸ Ideal.span {x}
    let M := ModuleCat.of A (QuotSMulTop x G ⧸ LinearMap.range (quotientScalarMap x f))
    Module.Projective A M ↔ Subsingleton (Ext M M 2) :=
  projective_iff_self_ext_two_of_exact_pair (quotientScalarMap x f) (quotientScalarMap x g)
    (exact_quotientScalarMap_of_factorization x f g hfg hgf (Module.Flat.isSMulRegular_of_isRegular hx))
    (exact_quotientScalarMap_of_factorization x g f hgf hfg (Module.Flat.isSMulRegular_of_isRegular hx))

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

/-- A length-one presentation of a module killed by x gives a factorization of
multiplication by x and identifies its reduction's cokernel with the module. -/
theorem exists_hypersurface_factorization_of_presentation {R : Type u} [CommRing R]
    (x : R) {F G M : Type u}
    [AddCommGroup F] [AddCommGroup G] [AddCommGroup M] [Module R F] [Module R G] [Module R M]
    [Module (R ⧸ Ideal.span {x}) M]
    [IsScalarTower R (R ⧸ Ideal.span {x}) M] (f : F →ₗ[R] G) (hf : Function.Injective f)
    (p : G →ₗ[R] M) (he : Function.Exact f p) (hp : Function.Surjective p) :
    let A := R ⧸ Ideal.span {x}
    ∃ g : G →ₗ[R] F, f.comp g = x • LinearMap.id ∧ g.comp f = x • LinearMap.id ∧
      Nonempty ((QuotSMulTop x G ⧸ LinearMap.range (quotientScalarMap x f)) ≃ₗ[A] M) := by
  let A := R ⧸ Ideal.span {x}
  have hxA : algebraMap R A x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hxmem (y : G) : x • y ∈ LinearMap.range f := (he _).1 <| by
    rw [p.map_smul, ← algebraMap_smul A, hxA, zero_smul]
  let e := LinearEquiv.ofInjective f hf
  let g := e.symm.toLinearMap.comp ((x • LinearMap.id : G →ₗ[R] G).codRestrict _ hxmem)
  have hfg : f.comp g = x • LinearMap.id := LinearMap.ext fun y =>
    congrArg Subtype.val (e.apply_symm_apply ⟨x • y, hxmem y⟩)
  have hgf : g.comp f = x • LinearMap.id := by
    ext y
    apply hf
    exact (DFunLike.congr_fun hfg (f y)).trans (f.map_smul x y).symm
  let q := quotientScalarLift x p
  let u := quotientScalarMap x f
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := hp z
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hu : Function.Exact u q := by
    intro z
    obtain ⟨y, rfl⟩ := (x • (⊤ : Submodule R G)).mkQ_surjective z
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := (he y).1 hy
      exact ⟨Submodule.Quotient.mk a, congrArg Submodule.Quotient.mk ha⟩
    · rintro ⟨v, hv⟩
      obtain ⟨a, rfl⟩ := (x • (⊤ : Submodule R F)).mkQ_surjective v
      rw [← hv]
      exact (he (f a)).2 ⟨a, rfl⟩
  let c := Submodule.quotEquivOfEq _ _ hu.linearMap_ker_eq.symm ≪≫ₗ q.quotKerEquivOfSurjective hq
  exact ⟨g, hfg, hgf, ⟨c⟩⟩

/-- A quotient-ring module with an injective free presentation over the
ambient ring already supplies its own matrix factorization. Thus second
self-Ext detects its projectivity over the hypersurface. -/
theorem projective_iff_self_ext_two_of_hypersurface_presentation {R : Type u} [CommRing R]
    (x : R) (hx : IsRegular x) {F G M : Type u}
    [AddCommGroup F] [AddCommGroup G] [AddCommGroup M] [Module R F] [Module R G] [Module R M]
    [Module.Free R F] [Module.Free R G] [Module (R ⧸ Ideal.span {x}) M]
    [IsScalarTower R (R ⧸ Ideal.span {x}) M] (f : F →ₗ[R] G) (hf : Function.Injective f)
    (p : G →ₗ[R] M) (he : Function.Exact f p) (hp : Function.Surjective p) :
    let A := R ⧸ Ideal.span {x}
    Module.Projective A M ↔ Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A M) 2) := by
  let A := R ⧸ Ideal.span {x}
  obtain ⟨g, hfg, hgf, ⟨c⟩⟩ := exists_hypersurface_factorization_of_presentation x f hf p he hp
  constructor
  · intro h
    let : Projective (ModuleCat.of A M) := (ModuleCat.of A M).projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective _ _ 1
  · intro h
    have hC := subsingleton_self_ext_of_retract (Retract.ofIso c.toModuleIso) 2 h
    let := (projective_iff_self_ext_two_of_matrix_factorization x f g hfg hgf hx).2 hC
    exact Module.Projective.of_equiv' c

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

private theorem nontrivial_dual_of_depth_zero {R N : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N]
    (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) : Nontrivial (Module.Dual R N) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  obtain ⟨x, hx, hreg⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp h
  have hproper : Module.annihilator R N ≠ ⊤ :=
    fun heq => not_subsingleton N (Module.annihilator_eq_top_iff.mp heq)
  exact hdepth x (le_maximalIdeal hproper hx) hreg

/-- Over a depth-zero local ring, a nonzero finite reflexive module has depth zero. -/
theorem not_isSMulRegular_of_depth_zero_reflexive {R M : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsReflexive R M] [Nontrivial M]
    (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) {x : R} (hx : x ∈ maximalIdeal R) :
    ¬ IsSMulRegular M x := by
  intro hreg
  let D := Module.Dual R M
  let : Nontrivial D := nontrivial_dual_of_depth_zero hdepth
  let Q := QuotSMulTop x D
  let q : D →ₗ[R] Q := (x • (⊤ : Submodule R D)).mkQ
  have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr <| Ne.symm <|
    Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator (maximalIdeal_le_jacobson _ hx)
  have : Nontrivial (Module.Dual R Q) := nontrivial_dual_of_depth_zero hdepth
  -- A nonzero functional on D/xD pulls back to an x-torsion element of the double dual.
  obtain ⟨f, hf⟩ := exists_ne (0 : Module.Dual R Q)
  have hd := ((Module.evalEquiv R M).isSMulRegular_congr x).mp hreg
  have hz : x • (f.comp q) = x • (0 : Module.Dual R D) := by
    ext a
    change x • f (q a) = x • (0 : R)
    rw [← f.map_smul, Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator D x) (q a),
      map_zero, smul_zero]
  have hzero := hd hz
  apply hf
  apply LinearMap.ext
  intro b
  obtain ⟨a, rfl⟩ := (x • (⊤ : Submodule R D)).mkQ_surjective b
  exact DFunLike.congr_fun hzero a

/-- A finite reflexive cyclic module over a depth-zero local ring is free if its
first self-extension group vanishes. -/
theorem free_of_depth_zero_reflexive_cyclic_of_ext_one {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M] [Module.IsPrincipal R M]
    (hMM : Subsingleton (Ext M M 1)) : Module.Free R M := by
  cases subsingleton_or_nontrivial M with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨m, hm⟩ := Submodule.IsPrincipal.principal (⊤ : Submodule R M)
    let f := LinearMap.toSpanSingleton R M m
    have hf : Function.Surjective f := fun y =>
      Submodule.mem_span_singleton.mp (hm.le (Submodule.mem_top : y ∈ ⊤))
    let I := LinearMap.ker f
    let X := ModuleCat.of R (R ⧸ I)
    let e := f.quotKerEquivOfSurjective hf
    let iso : X ≅ M := e.toModuleIso
    have hX := subsingleton_self_ext_of_retract (Retract.ofIso iso) 1 hMM
    obtain ⟨x, hx, hreg⟩ := exists_regular_annihilator_of_ext_one_quotient I hX
    have hunit : IsUnit x := by
      by_contra hn
      exact not_isSMulRegular_of_depth_zero_reflexive (M := M) hdepth hn
        ((e.isSMulRegular_congr x).mp hreg)
    have hI : Subsingleton I := Module.annihilator_eq_top_iff.mp
      ((Module.annihilator R I).eq_top_of_isUnit_mem hx hunit)
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hI)
    exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨hinj, hf⟩)

/-- It suffices to test the commutative conjecture on noncyclic finite reflexive modules
free on the punctured spectrum of a depth-zero local ring. -/
theorem commutative_iff_depth_zero_reflexive_punctured_noncyclic :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M],
        FreeOnPuncturedSpectrum R M → ¬ Module.IsPrincipal R M → CommutativeAuslanderReiten R M) := by
  constructor
  · intro H R _ _ _ _ M _ _ _ _
    exact H R M
  · intro H
    apply commutative_iff_depth_zero_reflexive_punctured.2
    intro R _ _ _ hdepth M _ _ hpun
    by_cases hcyc : Module.IsPrincipal R M
    · intro _ hMM
      let := free_of_depth_zero_reflexive_cyclic_of_ext_one hdepth M (hMM 1 Nat.zero_lt_one)
      infer_instance
    · exact H R hdepth M hpun hcyc

private theorem finite_of_module_retract {R : Type u} [CommRing R] {X M : ModuleCat.{u} R}
    [Module.Finite R M] (s : Retract X M) : Module.Finite R X :=
  Module.Finite.of_surjective s.r.hom fun x => ⟨s.i x, ConcreteCategory.congr_hom s.retract x⟩

/-- A nonprojective finite module over a local ring has an indecomposable
nonprojective direct summand. Minimize the dimension of the residue-field fiber
among nonprojective summands. Both factors of a nontrivial split have smaller fibers. -/
theorem exists_indecomposable_nonprojective_retract {R : Type u} [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M) :
    ∃ X : ModuleCat.{u} R, Nonempty (Retract X M) ∧ Indecomposable X ∧ ¬ Module.Projective R X := by
  classical
  let k := ResidueField R
  let μ (X : ModuleCat.{u} R) := Module.finrank k (k ⊗[R] X)
  let P (n : ℕ) := ∃ X : ModuleCat.{u} R, Nonempty (Retract X M) ∧ ¬ Module.Projective R X ∧ μ X = n
  have hex : ∃ n, P n := ⟨μ M, M, ⟨Retract.refl M⟩, hnp, rfl⟩
  obtain ⟨X, ⟨s⟩, hX, hμ⟩ := Nat.find_spec hex
  refine ⟨X, ⟨s⟩, ⟨?_, ?_⟩, hX⟩
  · intro hzero
    have := ModuleCat.isZero_iff_subsingleton.mp hzero
    exact hX inferInstance
  · intro Y Z e
    by_contra! hn
    let sY : Retract Y X := (⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ : Retract Y (Y ⊞ Z)).trans
      (Retract.ofIso e.symm)
    let sZ : Retract Z X := (⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ : Retract Z (Y ⊞ Z)).trans
      (Retract.ofIso e.symm)
    have : Module.Finite R Y := finite_of_module_retract (sY.trans s)
    have : Module.Finite R Z := finite_of_module_retract (sZ.trans s)
    have pos (W : ModuleCat.{u} R) [Module.Finite R W] (hw : ¬ IsZero W) : 0 < μ W := by
      let : Module.Free k (k ⊗[R] W) := Module.Free.of_divisionRing k _
      let : Module.IsTorsionFree k (k ⊗[R] W) := Module.Free.instIsTorsionFree k _
      apply Module.finrank_pos_iff.mpr
      exact not_subsingleton_iff_nontrivial.mp fun ht =>
        hw (ModuleCat.isZero_iff_subsingleton.mpr ((IsLocalRing.subsingleton_tensorProduct (R := R)).mp ht))
    let decomp := (e ≪≫ ModuleCat.biprodIsoProd Y Z).toLinearEquiv
    have hadd : μ X = μ Y + μ Z := by
      let : Module.Free k (k ⊗[R] Y) := Module.Free.of_divisionRing k _
      let : Module.Free k (k ⊗[R] Z) := Module.Free.of_divisionRing k _
      exact ((decomp.baseChange R k X (Y × Z)).trans (TensorProduct.prodRight R k k Y Z)).finrank_eq.trans
        (Module.finrank_prod ..)
    have smaller (W : ModuleCat.{u} R) (t : Retract W X) (hw : μ W < μ X) :
        Module.Projective R W := by
      by_contra hW
      exact Nat.find_min hex (hw.trans_eq hμ) ⟨W, ⟨t.trans s⟩, hW, rfl⟩
    have : Module.Projective R Y := smaller Y sY (by have := pos Z hn.2; omega)
    have : Module.Projective R Z := smaller Z sZ (by have := pos Y hn.1; omega)
    let : Module.Free R Y := Module.free_of_flat_of_isLocalRing
    let : Module.Free R Z := Module.free_of_flat_of_isLocalRing
    exact hX (Module.Projective.of_equiv' decomp.symm)

/-- Over an Artin algebra the finite representation type supplied by
Le–Zhu, Theorem 1.1, gives such a finite list via Krull–Schmidt decomposition.
For the commutative conclusion it suffices to decompose finite modules over R. -/
theorem commutative_of_finite_representation_type {R : Type u} [CommRing R] [IsNoetherianRing R]
    {ι : Type*} [Finite ι] (Y : ι → ModuleCat.{u} R)
    (h : ∀ (K : ModuleCat.{u} R) [Module.Finite R K],
      ∃ (n : ℕ) (f : Fin n → ι), Nonempty (K ≅ biproduct (fun j => Y (f j))))
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  apply commutative_of_finite_syzygy_type M Y 0
  intro d
  obtain ⟨K, hfin, hK⟩ := exists_finiteFreeSyzygy M (0 + d)
  obtain ⟨n, f, e⟩ := h K
  exact ⟨K, n, f, hK, e⟩

/-- The local Nakayama case in Le–Zhu, Example 5.8(1): finite indecomposables
are cyclic, so their first self-Ext detects projectivity. This passes to any
finite module by choosing an indecomposable nonprojective summand. -/
theorem projective_iff_self_ext_one_of_cyclic_indecomposables {R : Type u} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R]
    (hcyc : ∀ (X : ModuleCat.{u} R) [Module.Finite R X], Indecomposable X →
      ∃ f : R →ₗ[R] X, Function.Surjective f)
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    Module.Projective R M ↔ Subsingleton (Ext M M 1) := by
  constructor
  · intro hp
    let : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M M 0
  · intro h
    by_contra hnp
    obtain ⟨X, ⟨s⟩, hind, hX⟩ := exists_indecomposable_nonprojective_retract M hnp
    have : Module.Finite R X := finite_of_module_retract s
    obtain ⟨f, hf⟩ := hcyc X hind
    exact hX (projective_artinian_cyclic_of_ext_one X f hf (subsingleton_self_ext_of_retract s 1 h))

/-- At primes where a finite module is free, every direct summand is also free. -/
theorem freeLocus_subset_of_retract {R : Type u} [CommRing R] {X M : ModuleCat.{u} R}
    [Module.Finite R M] (s : Retract X M) : Module.freeLocus R M ⊆ Module.freeLocus R X := by
  have : Module.Finite R X := finite_of_module_retract s
  have split : s.r.hom.comp s.i.hom = LinearMap.id := congrArg (fun f : X ⟶ X => f.hom) s.retract
  intro p hp
  let A := Localization.AtPrime p.asIdeal
  let : Module.Free A (A ⊗[R] M) := (Module.mem_freeLocus_iff_tensor p A).mp hp
  let : Module.Projective A (A ⊗[R] M) := Module.Projective.of_free
  let : Module.Projective A (A ⊗[R] X) :=
    Module.Projective.of_split (s.i.hom.baseChange A) (s.r.hom.baseChange A)
      (by rw [← LinearMap.baseChange_comp, split, LinearMap.baseChange_id])
  let : Module.Flat A (A ⊗[R] X) := Module.Flat.of_projective
  exact (Module.mem_freeLocus_iff_tensor p A).mpr (Module.free_of_flat_of_isLocalRing (R := A))

/-- A depth-zero Noetherian local ring has nonzero socle, the annihilator of its maximal ideal. -/
theorem socle_ne_bot_of_depth_zero {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) :
    Module.annihilator R (maximalIdeal R) ≠ ⊥ := by
  have : Nontrivial (Module.Dual R (ResidueField R)) := nontrivial_dual_of_depth_zero hdepth
  obtain ⟨f, hf⟩ := exists_ne (0 : Module.Dual R (ResidueField R))
  intro heq
  apply hf
  apply LinearMap.ext
  intro z
  have hmem : f z ∈ Module.annihilator R (maximalIdeal R) := by
    apply Module.mem_annihilator.mpr
    intro a
    apply Subtype.ext
    change f z * (a : R) = 0
    have hz : (a : R) • z = 0 := by
      change residue R (a : R) * z = 0
      rw [(residue_eq_zero_iff _).mpr a.property, zero_mul]
    rw [mul_comm, ← smul_eq_mul, ← f.map_smul, hz, map_zero]
  change f z = 0
  simpa only [heq, Ideal.mem_bot] using hmem

/-- A projective quotient of an indecomposable nonprojective module is zero:
the quotient map splits. This is the summand argument behind the stable-module
criterion recalled by Zangurashvili in the introduction. -/
theorem subsingleton_of_projective_quotient_of_indecomposable {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (hind : Indecomposable M) (hnp : ¬ Module.Projective R M)
    {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (f : M →ₗ[R] P) (hf : Function.Surjective f) : Subsingleton P := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f (LinearMap.id : P →ₗ[R] P) hf
  let K := ModuleCat.of R (LinearMap.ker f)
  let e : (LinearMap.ker f × P) ≃ₗ[R] M :=
    lequivProdOfRightSplitExact (j := (LinearMap.ker f).subtype)
      (LinearMap.ker f).injective_subtype (Submodule.range_subtype _) hg
  let iso : M ≅ K ⊞ ModuleCat.of R P :=
    e.symm.toModuleIso ≪≫ (ModuleCat.biprodIsoProd K (ModuleCat.of R P)).symm
  rcases hind.2 _ _ iso with hk | hp
  · have hi := LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp
      (ModuleCat.isZero_iff_subsingleton.mp hk))
    exact (hnp (Module.Projective.of_equiv' (LinearEquiv.ofBijective f ⟨hi, hf⟩).symm)).elim
  · exact ModuleCat.isZero_iff_subsingleton.mp hp

/-- On a reflexive indecomposable nonprojective module the ring socle acts by zero.
If a linear form took a unit value it would split off a copy of the ring. -/
theorem socle_le_annihilator_of_indecomposable {R : Type u} [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.IsReflexive R M] (hind : Indecomposable M)
    (hnp : ¬ Module.Projective R M) :
    Module.annihilator R (maximalIdeal R) ≤ Module.annihilator R M := by
  have values (f : Module.Dual R M) (m : M) : f m ∈ maximalIdeal R := by
    by_contra hm
    have hf : Function.Surjective f := LinearMap.range_eq_top.mp
      (Ideal.eq_top_of_isUnit_mem _ ⟨m, rfl⟩ (notMem_maximalIdeal.mp hm))
    exact not_subsingleton R (subsingleton_of_projective_quotient_of_indecomposable M hind hnp f hf)
  intro r hr
  apply Module.mem_annihilator.mpr
  intro m
  apply (Module.bijective_dual_eval R M).injective
  apply LinearMap.ext
  intro f
  change f (r • m) = f 0
  rw [f.map_smul, map_zero]
  exact congrArg Subtype.val (Module.mem_annihilator.mp hr (⟨f m, values f m⟩ : maximalIdeal R))

/-- A faithful finite reflexive indecomposable module over a depth-zero Noetherian
local ring is free. -/
theorem free_of_faithful_reflexive_indecomposable {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M] [FaithfulSMul R M]
    (hind : Indecomposable M) : Module.Free R M := by
  have : Module.Projective R M := by
    by_contra hnp
    have h := socle_le_annihilator_of_indecomposable M hind hnp
    rw [Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R M)] at h
    exact socle_ne_bot_of_depth_zero hdepth (le_bot_iff.mp h)
  exact Module.free_of_flat_of_isLocalRing

private theorem commutative_of_indecomposable_punctured_test {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M]
    (hpun : FreeOnPuncturedSpectrum R M)
    (H : ∀ (X : ModuleCat.{u} R) [Module.Finite R X] [Module.IsReflexive R X],
      FreeOnPuncturedSpectrum R X → Indecomposable X → ¬ Module.IsPrincipal R X →
      Module.annihilator R (maximalIdeal R) ≤ Module.annihilator R X →
      CommutativeAuslanderReiten R X) : CommutativeAuslanderReiten R M := by
  intro hMR hMM
  by_contra hM
  obtain ⟨X, ⟨s⟩, hind, hX⟩ := exists_indecomposable_nonprojective_retract M hM
  have : Module.Finite R X := finite_of_module_retract s
  have : Module.IsReflexive R X := Module.IsReflexive.of_split s.i.hom s.r.hom
    (congrArg (fun f : X ⟶ X => f.hom) s.retract)
  have hXX (i : ℕ) (hi : 0 < i) : Subsingleton (Ext X X i) :=
    subsingleton_self_ext_of_retract s i (hMM i hi)
  have hnotcyc : ¬ Module.IsPrincipal R X := by
    intro hcyc
    have := free_of_depth_zero_reflexive_cyclic_of_ext_one hdepth X (hXX 1 Nat.zero_lt_one)
    exact hX inferInstance
  apply hX (H X (fun p hp => freeLocus_subset_of_retract s (hpun p hp)) hind hnotcyc
    (socle_le_annihilator_of_indecomposable X hind hX) ?_ hXX)
  intro i hi
  exact subsingleton_of_group_retract
    (s.op.map (extFunctor (C := ModuleCat.{u} R) i ⋙ (evaluation _ _).obj (ModuleCat.of R R)))
    (hMR i hi)

/-- In the depth-zero, punctured-spectrum test for the commutative Auslander–Reiten
conjecture it suffices to consider indecomposable, noncyclic modules annihilated by the ring socle. -/
theorem commutative_iff_depth_zero_indecomposable_socle :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M],
        FreeOnPuncturedSpectrum R M → Indecomposable M → ¬ Module.IsPrincipal R M →
        Module.annihilator R (maximalIdeal R) ≤ Module.annihilator R M →
        CommutativeAuslanderReiten R M) := by
  constructor
  · intro H R _ _ _ _ M _ _ _ _ _ _
    exact H R M
  · intro H
    apply commutative_iff_depth_zero_reflexive_punctured.2
    intro R _ _ _ hdepth M _ _ hpun hMR hMM
    exact commutative_of_indecomposable_punctured_test hdepth M hpun (H R hdepth) hMR hMM

/-!
## Results from the literature and their scope in the commutative reduction

* Peiru Yang, Yajun Ma and Yu-Zhe Liu, *Igusa–Todorov properties of recollements
  of abelian categories*, [arXiv:2601.12702v2](https://arxiv.org/html/2601.12702v2),
  Definitions 3.3 and 3.5 and Remark 3.7. We use their length-m resolution by
  add(V) of a high syzygy to detect projectivity in an explicit interval of
  ordinary Ext against V. Each instance below assumes the indicated resolution.
* Ganapathy Krishnamoorthy and Sarang Sane, *Derived equivalences for chain
  complexes with support*, [arXiv:2601.16729v2](https://arxiv.org/html/2601.16729v2),
  §5, especially Lemma 5.3. We use their notion of resolution dimension with respect to a resolving
  subcategory for the resolving closure of a self-orthogonal module. A
  nonprojective syzygy yields a sharp lower bound matching its given resolution.
* Juan Omar Gómez, Mauricio Medina-Barcenas, Greg Stevenson, Bernardo Villarreal
  and Ángel Zaldivar-Corichi, *Geometric purity and the frame of smashing
  ideals*, [arXiv:2601.20744v1](https://arxiv.org/html/2601.20744v1), Proposition 4.7.
  Their closed-point test concerns phantom maps. We give a module-theoretic
  counterpart for the vanishing of ordinary Ext, using localization of Hom
  out of finitely presented modules and dimension shifting.
* Sholastica Luambano and David Ssevviiri, *Locally prime modules*,
  [arXiv:2602.18804v1](https://arxiv.org/html/2602.18804v1), §1.2 and Proposition 2.1.
  We use their definition of a module prime at a fixed ideal. A nonzero socle in
  a finite reflexive module over a depth-zero local Noetherian ring turns that
  condition at any proper ideal into annihilation by the ideal.
* Anastasios Slaftsos and Jorge Vitória, *Relative Q-shaped homological algebra*,
  [arXiv:2602.22986v1](https://arxiv.org/html/2602.22986v1), §2.4 and Theorem 3.4.
  Their tests use syzygies of relative Gorenstein projectives. Inspired by those
  tests, we prove an ordinary module result by dimension shifting along finite
  free presentations. A common nonprojective summand of two syzygies detects
  self-Ext in their degree difference under explicit vanishing against the ring.
* James Gillespie, *Acyclic complexes of FP-injective modules over Ding-Chen
  rings*, [arXiv:2602.09371v1](https://arxiv.org/html/2602.09371v1), §2.4.
  We use the ordinary finite self-injective dimension recalled there for the
  Noetherian case. Beyond that dimension the ring Ext hypothesis drops out of
  the common-summand test, so a summand recurring at unbounded stages forces
  nonzero self-Ext in unbounded degrees.
* Lucrezia Bottegoni and Zhenbang Zuo, *Semiseparability of induction functors in
  a monoidal category*, [arXiv:2602.03739v1](https://arxiv.org/html/2602.03739v1),
  Proposition 2.6 (recalling their reference [5], Proposition 3.1). We apply the
  linear witness for semiseparability to a flat algebra with nonzero target over
  a local ring. It gives faithful flatness and hence the modulewise ARC equivalence.
* Zhaoyong Huang, *Generalized Gorenstein Categories*,
  [arXiv:2603.04856v2](https://arxiv.org/html/2603.04856v2), §2.1, Lemma 2.3
  and Definition 2.5. The paper uses coresolutions which remain exact under
  Hom into a given class. Here we construct the first such embedding into a
  finite free module for a finite reflexive module, using generators of its
  dual. We compare the ordinary Ext groups of the module and its cokernel.
* Marianne Lawson, Janina C. Letz and Julia Sauter, *The resolving completion
  of an exact category*, [arXiv:2603.13022v1](https://arxiv.org/html/2603.13022v1),
  §1.7 and Remark 1.8. In the module category we use the closure under
  extensions, kernels of epimorphisms and summands, with projectives included.
  A nonsplit embedding of a self-orthogonal module into a projective has
  cokernel outside that resolving closure.
* Xiaofa Chen, *Enhanced left triangulated categories*,
  [arXiv:2603.24300v1](https://arxiv.org/html/2603.24300v1), introduction
  and Theorem 3.1. The paper studies quotients by projectives. Our ordinary
  module criterion allows a syzygy retraction up to a map through a projective.
* Leonid Positselski, *Homomorphisms of topological rings and change-of-scalar
  functors*, [arXiv:2603.15048v2](https://arxiv.org/html/2603.15048v2),
  Corollary 7.8. For discrete commutative rings we use full faithfulness of
  restriction along a ring epimorphism. Flatness makes extension of scalars
  exact, so restriction also preserves injectives and compares every Ext group.
* Shunya Saito, *Atom spectra of symmetric monoidal abelian categories and
  classification of subcategories*, [arXiv:2604.25511v1](https://arxiv.org/html/2604.25511v1),
  §6.1, identifies the atom at a prime p with the class of R/p. We use
  ordinary prime filtrations to test Ext into a finite module using only
  the primes in its support, including when the target is the source itself.
* Hongxing Chen, Xiaohu Chen and Jinbi Zhang, *Finiteness of homological
  dimensions in triangulated categories*, [arXiv:2604.10478v1](https://arxiv.org/html/2604.10478v1),
  introduction before Corollary 1.4. Their little finitistic dimension counts
  modules admitting a finite resolution by finitely generated projectives.
  For a finite module over a commutative Noetherian ring we detect a drop in
  a known dimension bound by its top Ext against the ring.
* Miltiadis Karakikes and Panagiotis Kostas, *Homological Aspects of Separable
  Extensions of Triangulated Categories*, [arXiv:2604.17996v1](https://arxiv.org/html/2604.17996v1),
  Corollary 4.12(i), proves ascent of finite global dimension along flat
  separable extensions. In the commutative formally unramified, essentially
  finite type case we transfer an individual module's bound from the base
  using injectivity on Ext. Flatness suffices for this direction.
* Charalampos Verasdanis, *The singularity category of a separable extension*,
  [arXiv:2605.08868](https://arxiv.org/html/2605.08868v1), proof of Theorem 5.5,
  and Emmy Van Rooy, *Residual regularity in tensor triangular geometry*,
  [arXiv:2605.27244](https://arxiv.org/html/2605.27244v1), Recollection 3.1.
  Separability splits the counit of extension and restriction of scalars. Below
  we apply this to ordinary module Ext for flat, formally unramified algebras
  essentially of finite type. When the algebra is projective over the base,
  the same projective-dimension bounds hold before and after restriction.
* Michal Hrbek, Pat Lank, Giovanna Le Gros and Sergio Pavon, *Proxy smallness
  meets t-structures*, [arXiv:2605.26057v3](https://arxiv.org/html/2605.26057v3),
  Example 4.11 and Remark 4.13. They take q = 1 in David A. Jorgensen and
  Liana M. Şega, *Nonvanishing cohomology and classes of Gorenstein rings*,
  [Corollary 3.3(1)](https://arxiv.org/abs/math/0306001), with α of infinite
  multiplicative order. The resulting pair X,Y has positive Ext(X,R) zero
  and last nonzero Ext(X,Y) in degree one. We prove how any
  positive last degree changes along syzygies of Y and obstructs both a finite
  Auslander bound for X and generation of later syzygies by earlier ones.
  The example uses a separate target Y and supplies no self-Ext vanishing for X.
* Leovigildo Alonso, Ana Jeremías and Eduardo Loureiro, *Colocalizing subcategories
  on differentially graded algebras*, [arXiv:2606.09398](https://arxiv.org/html/2606.09398v1),
  §2 and Theorem 3.12. They study generation by residue fields in the derived
  category. For finite modules over ordinary Noetherian rings we use local
  projective dimension to obtain a single-degree residue-field test at closed
  points, and identify the nonfree locus under finite Ext vanishing against R.
* Yixia Zhang and Panyue Zhou, *Ideal n-cotorsion pairs in Frobenius
  extriangulated categories*, [arXiv:2606.29728](https://arxiv.org/html/2606.29728v1),
  §2.4 and Example 4.3. They study morphisms modulo factorizations through
  projective objects. For an ordinary finite free syzygy in degree j > 0,
  vanishing of Extʲ(M,R) gives a factorization test for Extʲ(M,N).
  This yields a one-degree ARC test when M is a summand of that syzygy.
* Miltiadis Karakikes, *Equivariant Cleft Extensions and Singular Equivalences*,
  [arXiv:2606.25560](https://arxiv.org/html/2606.25560v1), introduction and §2.1.
  We use the ring retraction in a cleft extension to prove injectivity of
  inflation on ordinary module Ext in every degree.
* Zhaotai Zhang, Yu Zhou and Bin Zhu, *From (n+1)-term subcategories to (n+1)-term
  complexes*, [arXiv:2607.06960](https://arxiv.org/html/2607.06960v1), §2.2.
  Their n-rigidity hypothesis concerns morphisms into positive shifts up to degree n.
  In ordinary module Ext we prove the degreewise vanishing on add(R ⊕ M) in both
  variables from the two ARC tests in that same degree.
* Erlend D. Børve, Daniel Horiatakis and Martin Kalck, *Magnitude of module categories*,
  [arXiv:2607.07555](https://arxiv.org/html/2607.07555v1), §1, equation (1.i).
  Their almost split sequences motivate the splitting test below. A nonsplit sequence
  with both endpoints in add(R ⊕ M) obstructs simultaneous first Ext vanishing.
* Francesco Sentieri, *Wide subcategories and brick-finiteness for length categories*,
  [arXiv:2607.15991](https://arxiv.org/html/2607.15991v1), Notation 1.3.
  We use the definition of a brick (every nonzero endomorphism is invertible).
  The local projective-dimension test for a module with a brick summand below
  follows from Nakayama's lemma and the residue-field test in this file.
* Ivan Zelich, *The Miracle of Flatness in Algebraic Geometry*,
  [arXiv:2607.17406](https://arxiv.org/html/2607.17406v1), Chapter 1, Proposition 3.4.
  A flat map covering the maximal ideals is faithfully flat. We use the commutative
  ring case to test ARC for a fixed module after scalar extension.
* Pei Luo and Zhongkui Liu, *Three results on extension dimensions of syzygy module categories*,
  [arXiv:2608.04747](https://arxiv.org/html/2608.04747v1), §2.2, Theorem 5.3 and Corollary 5.4.
  Their local-global theorem concerns extension dimension over a commutative Artin ring.
  In the syzygy-finite case our finite-window criterion uses a list of t summand types
  at t+1 consecutive positive stages. A separate criterion allows extensions and summands
  when a later syzygy is generated by an earlier one.
* Yuta Takashima, *Singularity Categories of Simple Singularities in Positive Characteristic*,
  [arXiv:2608.27738](https://arxiv.org/abs/2608.27738), Theorem 2.7, citing Buchweitz
  and Eisenbud. The hypersurface description by matrix factorizations motivates
  the ordinary self-Ext test above. We construct the exact periodic pair from two
  specified maps whose compositions are multiplication by a regular element.
  Such maps are constructed in the proof when the quotient module admits a
  length-one free presentation over the ambient ring.
* Dali Zangurashvili, *Hereditary QF-3⁺ rings*,
  [arXiv:2608.25119](https://arxiv.org/html/2608.25119v1), introduction, recalling [10, Lemma 2.6].
  The hereditary stable-module criterion relates absence of projective summands to a
  zero dual. For the depth-zero local ARC reduction we prove that each nonzero element
  of a reflexive indecomposable nonprojective module has nonzero image under a linear
  form whose image ideal has infinite projective dimension.
* Ji-Wei He and Jixing Pan, *Auslander-Reiten-Serre duality revisited*,
  [arXiv:2608.29584](https://arxiv.org/html/2608.29584v1), §2.4 (stable morphisms).
  In an ordinary finite free presentation, if first Ext against the ring vanishes,
  first Ext into N vanishes exactly when every map from the syzygy to N factors
  through a finite free module.
* Justin Lyle, *On the totally acyclic condition and the Auslander–Reiten Conjecture*,
  [arXiv:2610.00022](https://arxiv.org/pdf/2610.00022), Theorems 1.1–1.3.
  The graded theorem assumes a positively graded algebra over a field, a finite graded
  module free at every associated prime of the ring, and (tac). Reduced Gorenstein
  algebras give a graded special case. The finite-residue-field, cube-zero result is
  about total reflexivity. Below we identify the associated prime that obstructs
  generic freeness in the depth-zero local reduction.
* Weiheng Xia, *The Auslander–Reiten conjecture for quantum complete intersections*,
  [arXiv:2609.24007](https://arxiv.org/pdf/2609.24007), Theorem A. Vanishing in
  self-Ext degrees one and two suffices over a finite-dimensional quantum complete
  intersection. Taking all commutation parameters to be one gives truncated
  polynomial algebras. We prove the one-variable case using just the first degree.
* Xiaojin Zhang and Panyue Zhou, *The Auslander–Reiten conjecture for algebras with
  radical cube zero*, [arXiv:2609.08679](https://arxiv.org/pdf/2609.08679),
  Lemmas 2.1 and 3.1, Remark 3.4 and Theorem 1.1. For a split finite-dimensional algebra with radical
  cube zero and `s` simple module classes, self-Ext degrees 1 through `3s + 1`
  suffice under positive Ext vanishing against the ring. We use degreewise syzygy
  shifting, obtain a finite test for square-zero maximal ideals, and locate the
  square of a cube-zero maximal ideal in the annihilator of the reduced candidate.
  Lemma 3.1 gives injectivity of inflation on first extensions. A minimal first
  syzygy over a cube-zero local ring therefore inherits first self-Ext vanishing
  over the square-zero quotient under the two required Ext vanishings against R.
  The socle splitting argument of Remark 3.4 also gives a single-degree test
  when a socle element of a finite local module survives modulo the maximal ideal.
* Víctor Becerril and Marco A. Pérez, *Cotorsion pairs and model structures induced
  by resolution dimensions relative to Frobenius pairs*,
  [arXiv:2609.07522](https://arxiv.org/html/2609.07522v2), Lemma 2.4(2),
  relates bounded resolutions to Ext orthogonality for a Frobenius pair.
  For ordinary module Ext, the length of a resolution of the first syzygy by
  summands of finite sums of R ⊕ M gives the explicit cutoff in
  `projective_of_syzygy_resolution_length` by dimension shifting.
* Yu-Zhe Liu, *Integral coefficient rings and homological dimensions of algebras*,
  [arXiv:2609.00143](https://arxiv.org/html/2609.00143v2), Lemma 9.9 and Theorem 9.10.
  Liu uses self-Ext of the semisimple top to detect global dimension bounds for
  finite-dimensional complex quiver algebras. The commutative finite-module
  criterion below uses pairs of prime quotients and prime filtrations. Over an
  Artinian local ring it reduces to self-Ext of the residue field.
* Kamran Divaani-Aazar, Ali Mahin Fallah and Massoud Tousi, *Cotilting invariance of
  the Auslander–Reiten conjecture*, [arXiv:2507.20458](https://arxiv.org/pdf/2507.20458),
  Lemma 2.1 and Theorem 1.1. Dimension shifting in both Ext arguments gives the
  finite-free syzygy calculation above. The cotilting theorem itself passes from
  ARC for the endomorphism ring to dual ARC for the opposite of a right Artinian
  ring. Its converse assumes right co-Noetherianity and a left Artinian endomorphism ring.
* Dipankar Ghosh and Mouma Samanta, *Auslander–Reiten conjecture for modules whose
  (self) dual has finite complete intersection dimension*,
  [arXiv:2405.01497](https://arxiv.org/pdf/2405.01497), Theorems 3.8, 3.10 and
  Corollary 1.3. Finite CI-dimension of the dual suffices for ARC. For the
  endomorphism module the paper assumes finite CI-dimension and finite G-dimension
  of the module or its dual. At depth zero Theorem 3.8 needs only one positive even
  self-Ext vanishing. Below we prove finite-projective-dimension cases directly
  and incorporate them into the existing reduction.
* Hongxing Chen, *From Frobenius seeds to self-orthogonal modules over symmetric algebras*,
  [arXiv:2611.12176](https://arxiv.org/html/2611.12176v1), Remark 6.6. Over a
  finite-dimensional self-injective algebra, a finite-dimensional self-orthogonal module
  of complexity at most one is projective. Theorem 6.2 constructs noncommutative examples.
  Above we formalize the Ext test once a period is given, and obtain repetition directly
  over a finite ring when the numbers of generators of the syzygies are bounded. The
  arbitrary-field periodicity argument in Remark 6.6 uses Dugas's open-orbit criterion.
* Takahiro Honma and Satoshi Usui, *G-radical-square-zero algebras*,
  [arXiv:2611.13445](https://arxiv.org/html/2611.13445v1), Proposition 4.11. An
  Iwanaga–Gorenstein Artin algebra whose stable category of finitely generated
  Gorenstein-projectives has radical square zero is CM-finite. The paragraph preceding
  the proposition records eventual periodicity in the CM-finite Iwanaga–Gorenstein case.
  Over a commutative local algebra, isomorphic stages in a minimal free resolution give
  the inputs to `projective_iff_self_ext_of_repeated_syzygy`. Alternatively, decomposition
  of high syzygies into the finitely many indecomposable Gorenstein-projectives gives
  the hypotheses of `commutative_of_finite_syzygy_type` directly.
* Jan Šťovíček and Florian Tecklenburg, *Localisations of rings of weak global
  dimension at most one*, [arXiv:2611.05247](https://arxiv.org/abs/2611.05247).
  For the class of rings studied there, `projective_iff_ext_one_of_flat_ideals` gives
  the elementary Noetherian consequence using the flat-ideal characterization.
* Bo Le and Bin Zhu, *Composition factor algebras and finite representation type*,
  [arXiv:2610.41527](https://arxiv.org/html/2610.41527v1), Theorem 1.1 and Example 5.8(1).
  Their theorem gives finite representation type when composition factors determine each
  indecomposable finite module. Finite representation type supplies the decompositions used
  in `commutative_of_finite_representation_type`. In the local case their Nakayama
  characterization gives cyclic indecomposables and thus a test using only first self-Ext.
* Zhenggang He, Jifen Liu and Jiaqun Wei, *Relative quasi-Gorenstein homological
  dimensions in extriangulated categories*, [arXiv:2610.01483](https://arxiv.org/html/2610.01483v1),
  Lemma 5.3 and Corollary 5.5. Their complete quasi-projective resolutions test against
  cyclic coefficients. Below we use a prime filtration to prove a single-degree test for
  finite modules using all prime quotients. Their Theorem 5.13 constructs finite families
  under additional hypotheses on a chain of quotient rings. ARC supplies vanishing against
  the ring and the module itself; the prime quotient criterion requires further coefficients.
* Xiaojin Zhang and Panyue Zhou, *Self-Orthogonal τ-Tilting Modules and Tilting Modules
  III: Finitistic Dimension*, [arXiv:2610.00105](https://arxiv.org/html/2610.00105v1),
  Proposition 2.4 and Theorem A. A τ-tilting module is 1-tilting over its annihilator
  quotient. In the commutative Artinian local quotient case we use its finite projective
  dimension there to reduce projectivity over the original ring to first self-Ext there.
-/

/-- The single-generator commutative case of Xia's Theorem A. Here the PID
cover even detects projectivity by the first self-extension group alone. -/
theorem projective_iff_self_ext_one_truncated_polynomial (k : Type u) [Field k] (a : ℕ)
    (M : ModuleCat.{u} (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ a}))
    [Module.Finite (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ a}) M] :
    Module.Projective (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ a}) M ↔
      Subsingleton (Ext M M 1) :=
  projective_iff_self_ext_one_of_pid_cover (D := Polynomial k) Ideal.Quotient.mk_surjective M

/-- A finite-degree local case of the test studied by Zhang–Zhou. When the
maximal ideal squares to zero it suffices to test degrees one and two against the
ring and degree one against the module, over any commutative Noetherian local ring. -/
theorem projective_of_maximalIdeal_sq_zero_of_ext_one_two {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (hm : maximalIdeal R ^ 2 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) 1))
    (h₂ : Subsingleton (Ext M (ModuleCat.of R R) 2))
    (hMM : Subsingleton (Ext M M 1)) : Module.Projective R M := by
  obtain ⟨n, f, hf, hK⟩ := exists_cover_torsion_kernel hm M
  let K := ModuleCat.of R (LinearMap.ker f)
  apply projective_of_projective_kernel M f hf _ h₁
  change Module.Projective R K
  rcases subsingleton_or_nontrivial K with h | h
  · infer_instance
  · obtain ⟨m, g, hg, hL⟩ := exists_cover_torsion_kernel hm K
    have hKK := (self_ext_syzygy_iff M f hf 0 h₁ h₂).2 hMM
    let L := ModuleCat.of R (LinearMap.ker g)
    have := subsingleton_ext_of_summandsOfFiniteSums K (summands_of_residue_modules K L hK hL) 1 hKK
    exact (projective_iff_extClass_eq_zero (LinearMap.shortExact_shortComplexKer hg)).2
      (Subsingleton.elim _ _)

/-- First self-Ext vanishing descends to the square-zero quotient for a minimal
first syzygy over a cube-zero local ring. Only two degrees against the ring are used. -/
theorem exists_rigid_syzygy_over_quotient_square_of_cube_zero {R : Type u} [CommRing R]
    [IsLocalRing R] (hm : maximalIdeal R ^ 3 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) 1))
    (h₂ : Subsingleton (Ext M (ModuleCat.of R R) 2)) (hMM : Subsingleton (Ext M M 1)) :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f ∧
      ∃ hK : Module.IsTorsionBySet R (LinearMap.ker f) (maximalIdeal R ^ 2 : Ideal R),
        letI := hK.module
        let X := ModuleCat.of (R ⧸ maximalIdeal R ^ 2) (LinearMap.ker f)
        Subsingleton (Ext X X 1) := by
  obtain ⟨n, f, hf, hmin⟩ := exists_cover_with_minimal_relations M
  have hK : Module.IsTorsionBySet R (LinearMap.ker f) (maximalIdeal R ^ 2 : Ideal R) := by
    intro x a
    apply Subtype.ext
    funext j
    have hprod := Ideal.mul_mem_mul a.property (hmin x j)
    rw [← pow_succ, hm] at hprod
    exact hprod
  refine ⟨n, f, hf, hK, ?_⟩
  let := hK.module
  let X := ModuleCat.of (R ⧸ maximalIdeal R ^ 2) (LinearMap.ker f)
  let F := ModuleCat.restrictScalars (Ideal.Quotient.mk (maximalIdeal R ^ 2))
  have hKK := (self_ext_syzygy_iff M f hf 0 h₁ h₂).2 hMM
  let : Subsingleton (Ext (F.obj X) (F.obj X) 1) := hKK
  exact (restrictScalars_injective_ext_one _ Ideal.Quotient.mk_surjective X X).subsingleton

/-- For a cube-zero maximal ideal, its square kills every indecomposable
nonprojective reflexive module. In particular the action factors through `R / m²`. -/
theorem maximalIdeal_sq_le_annihilator_of_cube_zero {R : Type u} [CommRing R] [IsLocalRing R]
    (hm : maximalIdeal R ^ 3 = ⊥) (M : ModuleCat.{u} R) [Module.IsReflexive R M]
    (hind : Indecomposable M) (hnp : ¬ Module.Projective R M) :
    maximalIdeal R ^ 2 ≤ Module.annihilator R M := by
  refine le_trans ?_ (socle_le_annihilator_of_indecomposable M hind hnp)
  intro r hr
  apply Module.mem_annihilator.mpr
  intro x
  apply Subtype.ext
  have hx := Ideal.mul_mem_mul hr x.property
  rwa [← pow_succ, hm, Ideal.mem_bot] at hx

private theorem exists_residueField_embedding_of_depth_zero {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) :
    ∃ f : ResidueField R →ₗ[R] R, Function.Injective f := by
  have : Nontrivial (Module.Dual R (ResidueField R)) := nontrivial_dual_of_depth_zero hdepth
  have : IsSimpleModule R (ResidueField R) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R))
  obtain ⟨f, hf⟩ := exists_ne (0 : Module.Dual R (ResidueField R))
  exact ⟨f, LinearMap.injective_of_ne_zero hf⟩

/-- Lyle's generic freeness is tested at the associated primes of the ring.
At depth zero the closed point is one such prime. -/
theorem maximalIdeal_mem_associatedPrimes_of_depth_zero {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) :
    maximalIdeal R ∈ associatedPrimes R R :=
  (isAssociatedPrime_iff_exists_injective_linearMap (maximalIdeal R) R).2
    ⟨inferInstance, exists_residueField_embedding_of_depth_zero hdepth⟩

/-- Over a depth-zero local ring, generic freeness in Lyle's sense includes
freeness at the closed point, and hence implies freeness. -/
theorem free_of_depth_zero_generically_free {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x)
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hgen : ∀ p : PrimeSpectrum R, p.asIdeal ∈ associatedPrimes R R → p ∈ Module.freeLocus R M) :
    Module.Free R M := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  have : Module.Projective R M := Module.freeLocus_eq_univ_iff.mp <| Set.eq_univ_iff_forall.mpr <| by
    intro p
    exact ((PrimeSpectrum.le_iff_specializes p ⊤).mp le_top).mem_open Module.isOpen_freeLocus
      (hgen ⊤ (maximalIdeal_mem_associatedPrimes_of_depth_zero hdepth))
  exact Module.free_of_flat_of_isLocalRing

/-- At depth zero a finite module of finite projective dimension is free.
The socle embeds the residue field into the ring, so tensoring an injection of
free modules with the residue field preserves injectivity. -/
theorem free_of_depth_zero_of_finite_projectiveDimension {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x)
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) (hd : HasProjectiveDimensionLE M d) :
    Module.Free R M := by
  induction d generalizing M with
  | zero =>
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr hd
    have : Module.Projective R M := M.projective_of_module_projective
    exact Module.free_of_flat_of_isLocalRing
  | succ d ih =>
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
    let K := ModuleCat.of R (LinearMap.ker g)
    let i := (LinearMap.ker g).subtype
    have hK : HasProjectiveDimensionLE K d :=
      ((LinearMap.shortExact_shortComplexKer hg).hasProjectiveDimensionLT_X₃_iff d inferInstance).mp hd
    have : Module.Free R (LinearMap.ker g) := ih K hK
    obtain ⟨e, he⟩ := exists_residueField_embedding_of_depth_zero hdepth
    apply Module.free_of_lTensor_residueField_injective i g hg g.exact_subtype_ker_map
    -- In the tensor square for e and i, the path via R ⊗ K is injective.
    have hinj : Function.Injective (TensorProduct.map e i) := by
      rw [← LinearMap.lTensor_comp_rTensor]
      exact (Module.Flat.lTensor_preserves_injective_linearMap i (LinearMap.ker g).injective_subtype).comp
        (Module.Flat.rTensor_preserves_injective_linearMap e he)
    rw [← LinearMap.rTensor_comp_lTensor] at hinj
    exact Function.Injective.of_comp hinj

/-- Every nonzero element of a reflexive indecomposable nonprojective module
over a depth-zero Noetherian local ring is detected by a linear form whose
image ideal has infinite projective dimension. -/
theorem exists_dual_nonzero_with_infinite_pd_range {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdepth : ∀ r ∈ maximalIdeal R, ¬ IsSMulRegular R r)
    (M : ModuleCat.{u} R) [Module.IsReflexive R M] (hind : Indecomposable M)
    (hnp : ¬ Module.Projective R M) {x : M} (hx : x ≠ 0) :
    ∃ f : Module.Dual R M, f x ≠ 0 ∧
      ∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range f)) d := by
  have sep : ∃ f : Module.Dual R M, f x ≠ 0 := by
    by_contra! h
    apply hx
    apply (Module.bijective_dual_eval R M).injective
    ext f
    exact (h f).trans f.map_zero.symm
  obtain ⟨f, hf⟩ := sep
  refine ⟨f, hf, fun d hd => ?_⟩
  let : Module.Free R (LinearMap.range f) :=
    free_of_depth_zero_of_finite_projectiveDimension hdepth _ d hd
  have := subsingleton_of_projective_quotient_of_indecomposable M hind hnp
    f.rangeRestrict f.surjective_rangeRestrict
  exact hf (congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 0))

/-- The finite-projective-dimension case of the dual criterion of Ghosh–Samanta
on the reflexive depth-zero modules of the reduction. -/
theorem free_of_depth_zero_reflexive_dual_finite_pd {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M] (d : ℕ)
    (hd : HasProjectiveDimensionLE (ModuleCat.of R (Module.Dual R M)) d) : Module.Free R M := by
  have : Module.Finite R (Module.Dual R M) := Module.IsNoetherian.finite R (M →ₗ[R] R)
  have : Module.Free R (Module.Dual R M) :=
    free_of_depth_zero_of_finite_projectiveDimension hdepth _ d hd
  exact Module.Free.of_equiv (Module.evalEquiv R M).symm

/-- For the indecomposable reflexive modules in the reduction, finite projective
dimension of the endomorphism module also suffices. A nonzero free endomorphism
module is faithful, hence so is the module itself. Cf. Ghosh–Samanta, Theorem 3.10. -/
theorem free_of_depth_zero_indecomposable_end_finite_pd {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M] (hind : Indecomposable M)
    (d : ℕ) (hd : HasProjectiveDimensionLE (ModuleCat.of R (Module.End R M)) d) :
    Module.Free R M := by
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp fun h =>
    hind.1 (ModuleCat.isZero_iff_subsingleton.mpr h)
  have : Module.Free R (Module.End R M) := free_of_depth_zero_of_finite_projectiveDimension hdepth _ d hd
  have : FaithfulSMul R M := Module.annihilator_eq_bot.mp <| eq_bot_iff.mpr <| by
    intro r hr
    have h : r ∈ Module.annihilator R (Module.End R M) := Module.mem_annihilator.mpr fun f =>
      LinearMap.ext fun x => Module.mem_annihilator.mp hr (f x)
    rwa [Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R (Module.End R M))] at h
  exact free_of_faithful_reflexive_indecomposable hdepth M hind

/-- In the depth-zero local test for commutative ARC it suffices to consider
modules whose dual and endomorphism module both have infinite projective dimension. -/
theorem commutative_iff_depth_zero_indecomposable_infinite_pd :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M],
        FreeOnPuncturedSpectrum R M → Indecomposable M → ¬ Module.IsPrincipal R M →
        Module.annihilator R (maximalIdeal R) ≤ Module.annihilator R M →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.Dual R M)) d) →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.End R M)) d) →
        CommutativeAuslanderReiten R M) := by
  constructor
  · intro H R _ _ _ _ M _ _ _ _ _ _ _ _
    exact H R M
  · intro H
    apply commutative_iff_depth_zero_indecomposable_socle.2
    intro R _ _ _ hdepth M _ _ hpun hind hcyc hsoc hMR hMM
    by_contra hnp
    apply hnp
    apply H R hdepth M hpun hind hcyc hsoc _ _ hMR hMM
    · intro d hd
      have := free_of_depth_zero_reflexive_dual_finite_pd hdepth M d hd
      exact hnp inferInstance
    · intro d hd
      have := free_of_depth_zero_indecomposable_end_finite_pd hdepth M hind d hd
      exact hnp inferInstance

/-- For a finite module of projective dimension at most `d`, vanishing of
`Extⁱ(M,R)` for `1 ≤ i ≤ d` characterizes projectivity over a Noetherian ring. -/
theorem projective_iff_ext_vanishing_of_projectiveDimensionLE {R : Type u}
    [CommRing R] [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (d : ℕ) (hd : HasProjectiveDimensionLE M d) :
    Module.Projective R M ↔ ∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of R R) i) := by
  constructor
  · intro hp i hi _
    have : Projective M := M.projective_of_categoryTheory_projective
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact Ext.subsingleton_of_projective _ _ n
  · induction d generalizing M with
    | zero =>
      intro _
      have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).2 hd
      exact M.projective_of_module_projective
    | succ d ih =>
      intro h
      obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
      let K := ModuleCat.of R (LinearMap.ker f)
      have hT := LinearMap.shortExact_shortComplexKer hf
      have hK : HasProjectiveDimensionLE K d := (hT.hasProjectiveDimensionLT_X₃_iff d inferInstance).1 hd
      apply projective_of_projective_kernel M f hf _ (h 1 (by decide) (by omega))
      apply ih K hK
      intro i hi hi'
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      exact (ext_succ_iff_kernel (ModuleCat.of R R) hT n).1 (h (n + 2) (by omega) (by omega))

/-- Zhang–Zhou, Proposition 2.4, supplies finite projective dimension over the
annihilator quotient for a τ-tilting module. When that quotient is Artinian
local, its finite modules of finite projective dimension are free. Consequently
one self-Ext over the original ring detects projectivity there. -/
theorem projective_iff_self_ext_one_of_finite_pd_over_artinian_local_quotient
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    [IsArtinianRing (R ⧸ I)] [IsLocalRing (R ⧸ I)]
    (T : Type u) [AddCommGroup T] [Module R T] [Module (R ⧸ I) T] [IsScalarTower R (R ⧸ I) T]
    [Module.Finite (R ⧸ I) T] (d : ℕ) (hd : HasProjectiveDimensionLE (ModuleCat.of (R ⧸ I) T) d) :
    Module.Projective R T ↔ Subsingleton (Ext (ModuleCat.of R T) (ModuleCat.of R T) 1) := by
  let C := R ⧸ I
  constructor
  · intro hp
    let : Projective (ModuleCat.of R T) := (ModuleCat.of R T).projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective _ _ 0
  · intro h
    classical
    have depth : ∀ x ∈ maximalIdeal C, ¬ IsSMulRegular C x := by
      intro x hx hreg
      let m : C →ₗ[C] C := x • LinearMap.id
      obtain ⟨y, hy⟩ := (IsArtinian.bijective_of_injective_endomorphism m hreg).2 1
      exact hx (IsUnit.of_mul_eq_one y hy)
    let : Module.Free C T := free_of_depth_zero_of_finite_projectiveDimension depth
      (ModuleCat.of C T) d hd
    let ι := Fin (Module.finrank C T)
    let e : T ≃ₗ[R] (ι → C) := (Module.finBasis C T).equivFun.restrictScalars R
    by_cases hι : Nonempty ι
    · let j := hι.some
      let ins := LinearMap.single R (fun _ : ι => C) j
      let pr := LinearMap.proj (R := R) (φ := fun _ : ι => C) j
      let s : Retract (ModuleCat.of R C) (ModuleCat.of R T) :=
        ⟨ModuleCat.ofHom (e.symm.toLinearMap.comp ins), ModuleCat.ofHom (pr.comp e.toLinearMap),
          ModuleCat.hom_ext (LinearMap.ext fun x => by simp [pr, ins])⟩
      let : IsArtinian R C := isArtinian_of_surjective_algebraMap (R := C)
        (Ideal.Quotient.mk_surjective (I := I))
      let : Module.Projective R C := projective_artinian_quotient_of_ext_one I
        (subsingleton_self_ext_of_retract s 1 h)
      exact Module.Projective.of_equiv' e.symm
    · let : IsEmpty ι := not_nonempty_iff.mp hι
      have : Subsingleton T := e.injective.subsingleton
      infer_instance

/-- In a prime filtration of a finite target, every factor comes from its support. -/
theorem subsingleton_ext_of_prime_quotients_in_support {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (i : ℕ)
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : ∀ p ∈ Module.support R N, Subsingleton (Ext M (ModuleCat.of R (R ⧸ p.asIdeal)) i)) :
    Subsingleton (Ext M (ModuleCat.of R N) i) := by
  induction ‹Module.Finite R N› using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    have hz : IsZero (ModuleCat.of R N) := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    let he := (extFunctorObj M i).map_isZero hz
    exact subsingleton_of_forall_eq 0 fun x =>
      ConcreteCategory.congr_hom (he.eq_of_src (𝟙 _) 0) x
  | quotient N p e =>
    apply (subsingleton_ext_iso_iff M e.toModuleIso i).2
    apply h p
    rw [e.support_eq, Module.support_of_algebra, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    exact le_rfl (α := Ideal R)
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    have := h₁ fun p hp => h p (Module.support_subset_of_injective f hf hp)
    have := h₃ fun p hp => h p (Module.support_subset_of_surjective g hg hp)
    let S := ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero
    have hS := ModuleCat.shortComplex_shortExact S hfg hf hg
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ M hS x (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]

/-- Prime filtrations extend an Ext test in one degree from cyclic prime
quotients to every finite target. Compare the cyclic filtrations in
He–Liu–Wei, Lemma 5.3. -/
theorem subsingleton_ext_of_prime_quotients {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (i : ℕ)
    (h : ∀ p : PrimeSpectrum R, Subsingleton (Ext M (ModuleCat.of R (R ⧸ p.asIdeal)) i))
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Subsingleton (Ext M (ModuleCat.of R N) i) :=
  subsingleton_ext_of_prime_quotients_in_support M i N fun p _ => h p

/-- A nonzero self-extension of a finite module is detected, in the same
degree, by some prime quotient belonging to the module's support. -/
theorem exists_prime_in_support_of_nontrivial_self_ext {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (i : ℕ) (h : Nontrivial (Ext M M i)) :
    ∃ p ∈ Module.support R M, Nontrivial (Ext M (ModuleCat.of R (R ⧸ p.asIdeal)) i) := by
  by_contra hn
  apply (not_subsingleton_iff_nontrivial.mpr h)
  apply subsingleton_ext_of_prime_quotients_in_support M i M
  intro p hp
  by_contra hs
  exact hn ⟨p, hp, not_subsingleton_iff_nontrivial.mp hs⟩

/-- For finite modules over a commutative Noetherian ring, degree `d + 1`
against all prime quotients detects projective dimension at most `d`. -/
theorem projectiveDimensionLE_iff_ext_prime_quotients {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔
      ∀ p : PrimeSpectrum R, Subsingleton (Ext M (ModuleCat.of R (R ⧸ p.asIdeal)) (d + 1)) := by
  constructor
  · intro h p
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _
  · induction d generalizing M with
    | zero =>
      intro h
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
      have := subsingleton_ext_of_prime_quotients M 1 h (LinearMap.ker f)
      have hp := (projective_iff_extClass_eq_zero (LinearMap.shortExact_shortComplexKer hf)).2
        (Subsingleton.elim _ _)
      exact (projective_iff_hasProjectiveDimensionLE_zero M).1 M.projective_of_categoryTheory_projective
    | succ d ih =>
      intro h
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
      have hS := LinearMap.shortExact_shortComplexKer hf
      apply (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).2
      apply ih (ModuleCat.of R (LinearMap.ker f))
      intro p
      exact (ext_succ_iff_kernel _ hS d).1 (h p)

/-- Under orthogonality to the ring, a nonprojective module must have a
nonvanishing Ext in every positive degree against a quotient by a nonzero
prime ideal. The prime may depend on the degree. -/
theorem exists_nonzero_prime_with_nontrivial_ext_of_nonprojective
    {R : Type u} [CommRing R] [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) (hnp : ¬ Module.Projective R M)
    (d : ℕ) : ∃ p : PrimeSpectrum R, p.asIdeal ≠ ⊥ ∧
      Nontrivial (Ext M (ModuleCat.of R (R ⧸ p.asIdeal)) (d + 1)) := by
  have failure : ¬ ∀ p : PrimeSpectrum R,
      Subsingleton (Ext M (ModuleCat.of R (R ⧸ p.asIdeal)) (d + 1)) := by
    intro h
    have hd := (projectiveDimensionLE_iff_ext_prime_quotients M d).2 h
    exact hnp ((projective_iff_ext_vanishing_of_projectiveDimensionLE M d hd).2
      fun i hi _ => hR i hi)
  obtain ⟨p, hp⟩ := not_forall.mp failure
  refine ⟨p, ?_, not_subsingleton_iff_nontrivial.mp hp⟩
  intro hbot
  exact hp ((subsingleton_ext_iso_iff M (p.asIdeal.quotEquivOfEqBot hbot).toModuleIso _).2
    (hR (d + 1) (Nat.zero_lt_succ d)))

/-- A finite module over a Noetherian local ring is free if its first Ext
into the residue field vanishes. In a finite free presentation, every residue-field
functional on the kernel extends, so the kernel inclusion stays injective modulo 𝔪. -/
theorem free_of_ext_one_residueField {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (h : Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) 1)) : Module.Free R M := by
  let k := ResidueField R
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
  let j := (LinearMap.ker f).subtype
  apply Module.free_of_lTensor_residueField_injective j f hf (LinearMap.exact_subtype_ker_map f)
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply (Module.forall_dual_apply_eq_zero_iff k x).mp
  intro φ
  let ψ := (LinearMap.liftBaseChangeEquiv k).symm φ
  obtain ⟨g, hg⟩ := (ext_one_iff_extend (ModuleCat.of R k)
    (LinearMap.shortExact_shortComplexKer hf)).1 h (ModuleCat.ofHom ψ)
  have hψ : g.hom.comp j = ψ := congrArg (fun a => a.hom) hg
  have hφ : (g.hom.liftBaseChange k).comp (j.baseChange k) = φ := by
    rw [← LinearMap.liftBaseChange_comp, hψ]
    exact (LinearMap.liftBaseChangeEquiv k).apply_symm_apply φ
  rw [← hφ, LinearMap.comp_apply, show j.baseChange k x = 0 from hx, map_zero]

/-- At a local ring of any dimension a single residue-field Ext group suffices.
In particular this applies at the complete local rings of the ARC reduction. -/
theorem projectiveDimensionLE_iff_ext_residueField {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (d + 1)) := by
  constructor
  · intro h
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _
  · induction d generalizing M with
    | zero =>
      intro h
      let : Module.Free R M := free_of_ext_one_residueField M h
      exact (projective_iff_hasProjectiveDimensionLE_zero M).1 inferInstance
    | succ d ih =>
      intro h
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
      have hS := LinearMap.shortExact_shortComplexKer hf
      exact (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).2
        (ih (ModuleCat.of R (LinearMap.ker f)) ((ext_succ_iff_kernel _ hS d).1 h))

/-- Uniform projective dimension at most d for finite modules can be checked
in degree d+1 on pairs of prime quotients. This is a commutative analogue of
testing the semisimple top in Liu, Lemma 9.9 and Theorem 9.10. -/
theorem finite_projectiveDimensionLE_iff_ext_prime_pairs {R : Type u} [CommRing R]
    [IsNoetherianRing R] (d : ℕ) :
    (∀ (M : ModuleCat.{u} R) [Module.Finite R M], HasProjectiveDimensionLE M d) ↔
      ∀ p q : PrimeSpectrum R,
        Subsingleton (Ext (ModuleCat.of R (R ⧸ p.asIdeal)) (ModuleCat.of R (R ⧸ q.asIdeal)) (d + 1)) := by
  constructor
  · intro h p
    exact (projectiveDimensionLE_iff_ext_prime_quotients _ d).1 (h _)
  · intro h M hM
    suffices aux : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
        HasProjectiveDimensionLE (ModuleCat.of R N) d from aux M
    intro N _ _ hN
    induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
    | subsingleton N =>
      have hz : IsZero (ModuleCat.of R N) := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
      exact hasProjectiveDimensionLT_of_iso hz.isoZero.symm _
    | quotient N p e =>
      have := (projectiveDimensionLE_iff_ext_prime_quotients _ d).2 (h p)
      exact hasProjectiveDimensionLT_of_iso e.toModuleIso.symm _
    | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
      let S := ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero
      have hS := ModuleCat.shortComplex_shortExact S hfg hf hg
      exact hS.hasProjectiveDimensionLT_X₂ (d + 1) h₁ h₃

/-- Over a commutative Artinian local ring, a single self-Ext group of its
residue field detects a uniform dimension bound for all finite modules. -/
theorem finite_projectiveDimensionLE_iff_self_ext_residueField {R : Type u} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R] (d : ℕ) :
    (∀ (M : ModuleCat.{u} R) [Module.Finite R M], HasProjectiveDimensionLE M d) ↔
      Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R (ResidueField R)) (d + 1)) := by
  constructor
  · intro h
    exact (projectiveDimensionLE_iff_ext_residueField _ d).1 (h _)
  · intro h
    apply (finite_projectiveDimensionLE_iff_ext_prime_pairs d).2
    intro p q
    have hp := IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime p.asIdeal)
    have hq := IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime q.asIdeal)
    rw [hp, hq]
    exact h

/-- A socle element that survives modulo the maximal ideal splits off a copy
of the residue field. This is the local splitting argument in Zhang–Zhou,
Remark 3.4, and applies to modules of arbitrary Loewy length. -/
theorem residueField_retract_of_socle_outside_radical {R : Type u} [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) (x : M) (hs : ∀ a ∈ maximalIdeal R, a • x = 0)
    (hx : x ∉ maximalIdeal R • (⊤ : Submodule R M)) :
    Nonempty (Retract (ModuleCat.of R (ResidueField R)) M) := by
  let k := ResidueField R
  let q := TensorProduct.mk R k M 1
  have hv : q x ≠ 0 := by
    change x ∉ LinearMap.ker (TensorProduct.mk R (R ⧸ maximalIdeal R) M 1)
    rwa [LinearMap.ker_tensorProductMk]
  let : Module.Free k (k ⊗[R] M) := Module.Free.of_divisionRing k _
  let : Module.Projective k (k ⊗[R] M) := Module.Projective.of_free
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv
  let p := (φ.restrictScalars R).comp q
  let s : k →ₗ[R] M := (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R M x) hs
  refine ⟨⟨ModuleCat.ofHom s, ModuleCat.ofHom p, ?_⟩⟩
  ext z
  obtain ⟨a, rfl⟩ := (maximalIdeal R).mkQ_surjective z
  change p (a • x) = (maximalIdeal R).mkQ a
  rw [p.map_smul, show p x = 1 from hφ]
  exact (Algebra.smul_def a (1 : k)).trans (mul_one _)

/-- If the module has a socle element outside its radical, a single vanishing
self-Ext in degree d+1 bounds its projective dimension by d. In particular,
first self-Ext alone detects projectivity in this case. -/
theorem projectiveDimensionLE_iff_self_ext_of_socle_outside_radical {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (x : M) (hs : ∀ a ∈ maximalIdeal R, a • x = 0)
    (hx : x ∉ maximalIdeal R • (⊤ : Submodule R M)) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M M (d + 1)) := by
  constructor
  · intro h
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _
  · intro h
    obtain ⟨s⟩ := residueField_retract_of_socle_outside_radical M x hs hx
    exact (projectiveDimensionLE_iff_ext_residueField M d).2
      (subsingleton_of_group_retract (s.map (extFunctorObj M (d + 1))) h)

/-- For a nonprojective rigid finite local module killed by the square of the
maximal ideal, the socle equals the radical. This narrows the possible syzygies
in the cube-zero reduction. -/
theorem socle_eq_radical_of_rigid_of_maximalIdeal_sq_kills {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (h₂ : Module.IsTorsionBySet R M (maximalIdeal R ^ 2 : Ideal R))
    (hnp : ¬ Module.Projective R M) (hM : Subsingleton (Ext M M 1)) :
    Submodule.torsionBySet R M (maximalIdeal R) = maximalIdeal R • (⊤ : Submodule R M) := by
  apply le_antisymm
  · intro x hx
    by_contra hrad
    have hs (a : R) (ha : a ∈ maximalIdeal R) : a • x = 0 :=
      (Submodule.mem_torsionBySet_iff _ _).1 hx ⟨a, ha⟩
    have hd := (projectiveDimensionLE_iff_self_ext_of_socle_outside_radical M x hs hrad 0).2 hM
    let := (projective_iff_hasProjectiveDimensionLE_zero M).2 hd
    exact hnp M.projective_of_module_projective
  · apply Submodule.smul_le.2
    intro a ha x _
    apply (Submodule.mem_torsionBySet_iff _ _).2
    intro b
    rw [← mul_smul]
    apply @h₂ x ⟨b.val * a, ?_⟩
    change (b : R) * a ∈ (maximalIdeal R ^ 2 : Ideal R)
    rw [pow_two]
    exact Ideal.mul_mem_mul b.property ha

/-- A nonprojective candidate over a cube-zero Noetherian local ring has a
first syzygy whose socle equals its radical and which is rigid over R / m². -/
theorem exists_syzygy_socle_eq_radical_of_cube_zero {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hm : maximalIdeal R ^ 3 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) 1))
    (h₂ : Subsingleton (Ext M (ModuleCat.of R R) 2)) (hMM : Subsingleton (Ext M M 1)) :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f ∧
      Submodule.torsionBySet R (LinearMap.ker f) (maximalIdeal R) =
        maximalIdeal R • (⊤ : Submodule R (LinearMap.ker f)) ∧
      ∃ hK : Module.IsTorsionBySet R (LinearMap.ker f) (maximalIdeal R ^ 2 : Ideal R),
        letI := hK.module
        let X := ModuleCat.of (R ⧸ maximalIdeal R ^ 2) (LinearMap.ker f)
        Subsingleton (Ext X X 1) := by
  obtain ⟨n, f, hf, hK, hquot⟩ :=
    exists_rigid_syzygy_over_quotient_square_of_cube_zero hm M h₁ h₂ hMM
  have hnK : ¬ Module.Projective R (LinearMap.ker f) :=
    fun hp => hnp (projective_of_projective_kernel M f hf hp h₁)
  have hKK := (self_ext_syzygy_iff M f hf 0 h₁ h₂).2 hMM
  exact ⟨n, f, hf, socle_eq_radical_of_rigid_of_maximalIdeal_sq_kills
    (ModuleCat.of R (LinearMap.ker f)) hK hnK hKK, hK, hquot⟩

/-- A nonfree local candidate orthogonal to the ring has nonzero Ext against
the same residue field in every positive degree. -/
theorem nontrivial_ext_residueField_of_nonfree {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) (hnf : ¬ Module.Free R M)
    (d : ℕ) : Nontrivial (Ext M (ModuleCat.of R (ResidueField R)) (d + 1)) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  have hd := (projectiveDimensionLE_iff_ext_residueField M d).2 h
  let : Module.Projective R M := (projective_iff_ext_vanishing_of_projectiveDimensionLE M d hd).2
    fun i hi _ => hR i hi
  exact hnf Module.free_of_flat_of_isLocalRing

/-! ## Faithfully flat base change and reduction to complete local rings -/

private theorem ext_one_iff_surjective_lcomp {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
    [Projective T.X₂] : Subsingleton (Ext T.X₃ N 1) ↔
      Function.Surjective (T.f.hom.lcomp R N) := by
  rw [ext_one_iff_extend N hT]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h (ModuleCat.ofHom a)
    exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩
  · intro h a
    obtain ⟨b, hb⟩ := h a.hom
    exact ⟨ModuleCat.ofHom b, ModuleCat.hom_ext hb⟩

private theorem surjective_lcomp_baseChange_iff {R : Type u} [CommRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    {K P : Type u} (N : Type u) [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module R N] [Module.FinitePresentation R K]
    [Module.FinitePresentation R P] (i : K →ₗ[R] P) :
    Function.Surjective ((i.baseChange S).lcomp S (S ⊗[R] N)) ↔
      Function.Surjective (i.lcomp R N) := by
  let eP := (Module.FinitePresentation.isBaseChange_map R P N S).equiv
  let eK := (Module.FinitePresentation.isBaseChange_map R K N S).equiv
  let r := i.lcomp R N
  let rS := (i.baseChange S).lcomp S (S ⊗[R] N)
  have comm (x : S ⊗[R] (P →ₗ[R] N)) : rS (eP x) = eK (r.baseChange S x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s b =>
      simp only [eP, eK, IsBaseChange.equiv_tmul, LinearMap.baseChange_tmul]
      change (s • b.baseChange S).comp (i.baseChange S) = s • (b.comp i).baseChange S
      rw [LinearMap.smul_comp, LinearMap.baseChange_comp]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine Iff.trans ?_ (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S r)
  constructor
  · intro h y
    obtain ⟨v, hv⟩ := h (eK y)
    obtain ⟨x, rfl⟩ := eP.surjective v
    exact ⟨x, eK.injective ((comm x).symm.trans hv)⟩
  · intro h y
    obtain ⟨v, rfl⟩ := eK.surjective y
    obtain ⟨x, rfl⟩ := h v
    exact ⟨_, comm x⟩

/-- Faithfully flat scalar extension preserves and reflects vanishing in each positive
Ext degree for a finite source over a Noetherian ring. The target can be arbitrary. -/
theorem subsingleton_ext_baseChange_iff {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (M N : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of S (S ⊗[R] M)) (ModuleCat.of S (S ⊗[R] N)) (n + 1)) ↔
      Subsingleton (Ext M N (n + 1)) := by
  revert M
  refine Nat.strong_induction_on n ?_
  intro n ih M _
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let i := (LinearMap.ker f).subtype
  let T := f.shortComplexKer
  have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
  have he : Function.Exact (i.baseChange S) (f.baseChange S) :=
    Module.Flat.lTensor_exact S f.exact_subtype_ker_map
  let U := ModuleCat.shortComplexOfCompEqZero (i.baseChange S) (f.baseChange S)
    he.linearMap_comp_eq_zero
  have hU : U.ShortExact := ModuleCat.shortComplex_shortExact U he
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ (LinearMap.ker f).injective_subtype)
    (LinearMap.baseChange_surjective S hf)
  let : Projective U.X₂ := (ModuleCat.of S (S ⊗[R] (Fin k → R))).projective_of_categoryTheory_projective
  cases n with
  | zero =>
    let : Module.FinitePresentation R (LinearMap.ker f) := Module.finitePresentation_of_finite R _
    exact (ext_one_iff_surjective_lcomp _ hU).trans
      ((surjective_lcomp_baseChange_iff S N i).trans (ext_one_iff_surjective_lcomp N hT).symm)
  | succ n =>
    exact (ext_succ_iff_kernel _ hU n).trans
      ((ih n (Nat.lt_succ_self n) T.X₁).trans (ext_succ_iff_kernel N hT n).symm)

/-- The conjecture for a fixed module is equivalent to the conjecture for its
scalar extension along a faithfully flat map of Noetherian rings. -/
theorem commutative_baseChange_iff {R : Type u} [CommRing R] [IsNoetherianRing R]
    (S : Type u) [CommRing S] [IsNoetherianRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    CommutativeAuslanderReiten S (S ⊗[R] M) ↔ CommutativeAuslanderReiten R M := by
  let X := ModuleCat.of S (S ⊗[R] M)
  let e := (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso
  have hreg (n : ℕ) : Subsingleton (Ext X (ModuleCat.of S S) (n + 1)) ↔
      Subsingleton (Ext M (ModuleCat.of R R) (n + 1)) := by
    let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj X (n + 1)).mapIso e)
    exact iso.toEquiv.subsingleton_congr.symm.trans
      (subsingleton_ext_baseChange_iff S M (ModuleCat.of R R) n)
  simp only [CommutativeAuslanderReiten, Nat.pos_iff_ne_zero, Nat.forall_ne_zero_iff]
  constructor
  · intro H hMR hMM
    have : Module.Projective S (S ⊗[R] M) := H (fun n => (hreg n).2 (hMR n))
      (fun n => (subsingleton_ext_baseChange_iff S M M n).2 (hMM n))
    let : Module.Flat S (S ⊗[R] M) := Module.Flat.of_projective
    let : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M S
    let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    exact Module.Flat.projective_of_finitePresentation
  · intro H hXS hXX
    have : Module.Projective R M := H (fun n => (hreg n).1 (hXS n))
      (fun n => (subsingleton_ext_baseChange_iff S M M n).1 (hXX n))
    infer_instance


/-- A surjection carrying a finitely generated ideal onto the target ideal
induces a surjection on the corresponding completions. -/
private theorem exists_surjective_adicCompletion_map {T R : Type u} [CommRing T] [CommRing R]
    (f : T →+* R) (hf : Function.Surjective f) (J : Ideal T) (I : Ideal R)
    (hJ : J.FG) (hJI : J.map f = I) :
    ∃ F : AdicCompletion J T →+* AdicCompletion I R, Function.Surjective F := by
  let q (n : ℕ) : T ⧸ J ^ n →+* R ⧸ I ^ n := Ideal.quotientMap (I ^ n) f
    (Ideal.map_le_iff_le_comap.mp (show (J ^ n).map f ≤ I ^ n by rw [Ideal.map_pow, hJI]))
  let g (n : ℕ) := (q n).comp (AdicCompletion.evalₐ J n).toRingHom
  have compat {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (g n) = g m := by
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective J T x
    simpa [g, q, Ideal.Quotient.factorPow] using
      congrArg (q m) (AdicCompletion.Ideal.mk_eq_mk J h a)
  let F := AdicCompletion.liftRingHom I g compat
  have onRing (t : T) : F (algebraMap T _ t) = algebraMap R _ (f t) := by
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ I n (F (AdicCompletion.of J T t)) =
      AdicCompletion.evalₐ I n (AdicCompletion.of I R (f t))
    rw [AdicCompletion.evalₐ_liftRingHom I g compat]
    simp [g, q]
  let L := J.map (algebraMap T (AdicCompletion J T))
  have hL : L.map F = I.map (algebraMap R (AdicCompletion I R)) := by
    have hcomp : F.comp (algebraMap T _) = (algebraMap R _).comp f := RingHom.ext onRing
    dsimp only [L]
    rw [Ideal.map_map, hcomp, ← Ideal.map_map, hJI]
  have hI : I.FG := hJI ▸ hJ.map _
  let : IsAdicComplete L (AdicCompletion J T) := AdicCompletion.isAdicComplete_self J hJ
  let : IsHausdorff (L.map F) (AdicCompletion I R) := by
    rw [hL]
    exact (AdicCompletion.isAdicComplete_self I hI).toIsHausdorff
  refine ⟨F, surjective_of_mk_map_comp_surjective (I := L) F ?_⟩
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I y)
  obtain ⟨t, rfl⟩ := hf r
  refine ⟨algebraMap T _ t, ?_⟩
  rw [RingHom.comp_apply, onRing, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hL,
    ← AdicCompletion.ker_evalOneₐ_eq_map I hI]
  change AdicCompletion.evalOneₐ I (AdicCompletion.of I R (f t) - y) = 0
  simpa only [map_sub, AdicCompletion.evalOneₐ_of, sub_eq_zero] using hr

/-- The completion of a Noetherian ring at an ideal is Noetherian. Using finite
generators of the ideal presents the completion as a quotient of a power series ring. -/
theorem isNoetherianRing_adicCompletion {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let P := MvPolynomial (Fin n) R
  let J := MvPolynomial.idealOfVars (Fin n) R
  let f : P →+* R := (MvPolynomial.aeval x).toRingHom
  have hf : Function.Surjective f := fun r => ⟨MvPolynomial.C r, MvPolynomial.aeval_C _ _⟩
  have hJI : J.map f = I := by
    change Ideal.map f (Ideal.span (Set.range (MvPolynomial.X : Fin n → P))) = I
    rw [Ideal.map_span, ← Set.range_comp]
    have hX : f ∘ (MvPolynomial.X : Fin n → P) = x := funext (MvPolynomial.aeval_X x)
    rw [hX]
    exact hx
  obtain ⟨F, hF⟩ := exists_surjective_adicCompletion_map f hf J I
    (MvPolynomial.fg_idealOfVars (Fin n) R) hJI
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ (F.comp e.toRingHom) (hF.comp e.surjective)

/-- The universal conjecture is equivalent to its restriction to Noetherian local
rings complete for the maximal-ideal topology. A local counterexample persists
over its completion by faithfully flat base change (Stacks Project, Tag 00MC,
https://stacks.math.columbia.edu/tag/00MC). -/
theorem commutative_iff_complete_local :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [IsAdicComplete (maximalIdeal R) R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) := by
  constructor
  · intro H R _ _ _ _ M _ _ _
    exact H R M
  · intro H R _ _ M _ _ _
    apply commutative_of_localizations (ModuleCat.of R M)
    intro p X _
    let A := Localization.AtPrime p.asIdeal
    let B := AdicCompletion (maximalIdeal A) A
    let : IsNoetherianRing B := isNoetherianRing_adicCompletion (maximalIdeal A)
    let : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact (commutative_baseChange_iff B X).1 (H B (B ⊗[A] X))

/-- If the maximal ideal extends to the maximal ideal, a nonzero socle element
over the source of a faithfully flat local extension stays nonzero in the target
and is killed by its maximal ideal. -/
private theorem depth_zero_of_extended_maximalIdeal {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (hm : maximalIdeal S = (maximalIdeal R).map (algebraMap R S))
    (hd : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) :
    ∀ x ∈ maximalIdeal S, ¬ IsSMulRegular S x := by
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (socle_ne_bot_of_depth_zero hd)
  let f := algebraMap R S
  have hle : maximalIdeal S ≤ (Submodule.span S {f a}).annihilator := by
    rw [hm, Ideal.map_le_iff_le_comap]
    intro r hr
    apply (Submodule.mem_annihilator_span_singleton _ _).2
    have hz : a * r = 0 := congrArg Subtype.val ((Module.mem_annihilator.mp ha) ⟨r, hr⟩)
    change f r * f a = 0
    rw [← map_mul, mul_comm, hz, map_zero]
  intro x hx hreg
  have hz := (Submodule.mem_annihilator_span_singleton _ _).1 (hle hx)
  have hf : f a = f 0 := by simpa using hreg (hz.trans (smul_zero x).symm)
  exact hne (FaithfulSMul.algebraMap_injective R S hf)

/-- In the complete local test one may also assume that the ring has depth zero
and that the module is free away from its closed point. -/
theorem commutative_iff_complete_depth_zero_punctured :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [IsAdicComplete (maximalIdeal R) R], (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
        FreeOnPuncturedSpectrum R M → CommutativeAuslanderReiten R M) := by
  constructor
  · intro H R _ _ _ _ _ M _ _
    exact H R M
  · intro H
    apply commutative_iff_depth_zero_reflexive_punctured.2
    intro R _ _ _ hd M _ _ hpun
    let S := AdicCompletion (maximalIdeal R) R
    let : IsNoetherianRing S := isNoetherianRing_adicCompletion (maximalIdeal R)
    let : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hm : maximalIdeal S = (maximalIdeal R).map (algebraMap R S) :=
      AdicCompletion.maximalIdeal_eq_map
    apply (commutative_baseChange_iff S M).1
    apply H S (depth_zero_of_extended_maximalIdeal hm hd) (ModuleCat.of S (S ⊗[R] M))
    intro q hq
    apply Module.comap_freeLocus_le
    apply hpun
    intro heq
    apply hq
    apply le_antisymm (le_maximalIdeal q.isPrime.ne_top)
    rw [hm, Ideal.map_le_iff_le_comap]
    exact heq.ge

/-- The two ARC vanishings in degree n+1 imply rigidity in that degree for all
pairs in add(R ⊕ M), the module-category condition suggested by Zhang–Zhou–Zhu, §2.2. -/
theorem subsingleton_ext_on_add_of_arc {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {X Y : ModuleCat.{u} R} (hX : summandsOfFiniteSums (ModuleCat.of R R ⊞ M) X)
    (hY : summandsOfFiniteSums (ModuleCat.of R R ⊞ M) Y) (n : ℕ)
    (hR : Subsingleton (Ext M (ModuleCat.of R R) (n + 1)))
    (hM : Subsingleton (Ext M M (n + 1))) : Subsingleton (Ext X Y (n + 1)) := by
  let G := ModuleCat.of R R ⊞ M
  have hMY : Subsingleton (Ext M Y (n + 1)) :=
    subsingleton_ext_of_summandsOfFiniteSums M hY _ Ext.addEquivBiprod.injective.subsingleton
  have hRY := Ext.subsingleton_of_projective (ModuleCat.of R R) Y n
  have hGY : Subsingleton (Ext G Y (n + 1)) := Ext.biprodAddEquiv.injective.subsingleton
  obtain ⟨k, ⟨s⟩⟩ := hX
  apply subsingleton_of_group_retract
    (s.op.map (extFunctor (C := ModuleCat.{u} R) (n + 1) ⋙ (evaluation _ _).obj Y))
  exact (Ext.biproductAddEquiv (biproduct.isBilimit (fun _ : Fin k => G)) Y (n + 1)).injective.subsingleton

/-- If both first Ext tests vanish, any short exact sequence with endpoints in
add(R ⊕ M) splits. Its middle term can be arbitrary. -/
theorem section_of_shortExact_on_add_of_arc {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
    (h₁ : summandsOfFiniteSums (ModuleCat.of R R ⊞ M) T.X₁)
    (h₃ : summandsOfFiniteSums (ModuleCat.of R R ⊞ M) T.X₃)
    (hR : Subsingleton (Ext M (ModuleCat.of R R) 1)) (hM : Subsingleton (Ext M M 1)) :
    ∃ s : T.X₃ ⟶ T.X₂, s ≫ T.g = 𝟙 T.X₃ := by
  have := subsingleton_ext_on_add_of_arc M h₃ h₁ 0 hR hM
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ T.X₃ hT (Ext.mk₀ (𝟙 T.X₃))
    (zero_add 1) (Subsingleton.elim _ _)
  refine ⟨Ext.homEquiv₀ x, (Ext.mk₀_bijective _ _).injective ?_⟩
  simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hx

/-- Over a Noetherian local ring, a nonzero brick summand makes self-Ext in
degree d+1 detect projective dimension at most d for the entire finite module. -/
theorem projectiveDimensionLE_iff_self_ext_of_brick_summand {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    {X : ModuleCat.{u} R} [Nontrivial X] (s : Retract X M)
    (hbrick : ∀ f : X →ₗ[R] X, f ≠ 0 → Function.Bijective f) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M M (d + 1)) := by
  have : Module.Finite R X := finite_of_module_retract s
  have hproper := Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (M := X) (maximalIdeal_le_jacobson (Module.annihilator R X))
  obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top _ hproper.symm
  have hs (a : R) (ha : a ∈ maximalIdeal R) : a • x = 0 := by
    let f := LinearMap.lsmul R X a
    have hf : f = 0 := by
      by_contra hn
      obtain ⟨y, hy⟩ := (hbrick f hn).surjective x
      exact hx (hy ▸ (Submodule.smul_mem_smul ha (Submodule.mem_top (x := y))))
    exact DFunLike.congr_fun hf x
  obtain ⟨rk⟩ := residueField_retract_of_socle_outside_radical X x hs hx
  constructor
  · intro h
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _
  · intro h
    apply (projectiveDimensionLE_iff_ext_residueField M d).2
    exact subsingleton_of_group_retract ((rk.trans s).map (extFunctorObj M (d + 1))) h

/-- It suffices for a flat map to cover the closed points of Spec R to test
ARC for a fixed finite module after scalar extension (Zelich, Proposition 3.4). -/
theorem commutative_baseChange_iff_of_maximal_ideal_cover {R : Type u} [CommRing R]
    [IsNoetherianRing R] (S : Type u) [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Flat R S]
    (hcover : ∀ m : MaximalSpectrum R, ∃ q : PrimeSpectrum S,
      Ideal.comap (algebraMap R S) q.asIdeal = m.asIdeal)
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    CommutativeAuslanderReiten S (S ⊗[R] M) ↔ CommutativeAuslanderReiten R M := by
  have : Module.FaithfullyFlat R S := by
    refine ⟨fun {m} hm => ?_⟩
    obtain ⟨q, hq⟩ := hcover ⟨m, hm⟩
    change Ideal.comap (algebraMap R S) q.asIdeal = m at hq
    rw [Ideal.smul_top_eq_map, ← hq]
    exact (Submodule.restrictScalars_eq_top_iff R S S).ne.mpr
      (fun h => q.isPrime.ne_top (top_le_iff.mp (h ▸ Ideal.map_comap_le)))
  exact commutative_baseChange_iff S M

/-- For a finite module over a Noetherian ring, one local Ext degree against
the residue fields of the maximal ideals detects a global projective-dimension bound. -/
theorem projectiveDimensionLE_iff_ext_maximal_residueFields {R : Type u} [CommRing R]
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ ∀ p : MaximalSpectrum R,
      let A := Localization.AtPrime p.asIdeal
      Subsingleton (Ext (M.localizedModule p.asIdeal.primeCompl)
        (ModuleCat.of A (ResidueField A)) (d + 1)) := by
  rw [M.hasProjectiveDimensionLE_iff_forall_maximalSpectrum d]
  apply forall_congr'
  intro p
  let S := p.asIdeal.primeCompl
  have : Module.Finite (Localization S) (M.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
  exact projectiveDimensionLE_iff_ext_residueField (M.localizedModule S) d

/-- If Ext against R vanishes through degree d, the (d+1)-st residue-field
Ext at each prime detects exactly whether that prime belongs to the free locus. -/
theorem mem_freeLocus_iff_ext_residueField {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ)
    (hR : ∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of R R) i)) (p : PrimeSpectrum R) :
    p ∈ Module.freeLocus R M ↔
      let A := Localization.AtPrime p.asIdeal
      Subsingleton (Ext (M.localizedModule p.asIdeal.primeCompl)
        (ModuleCat.of A (ResidueField A)) (d + 1)) := by
  let S := p.asIdeal.primeCompl
  let A := Localization.AtPrime p.asIdeal
  let X := M.localizedModule S
  have : Module.Finite A X := Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
  rw [Module.mem_freeLocus_of_isLocalization p A X (M.localizedModuleMkLinearMap S)]
  constructor
  · intro h
    have : Projective X := X.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective _ _ d
  · intro h
    have hd := (projectiveDimensionLE_iff_ext_residueField X d).2 h
    have : Module.Projective A X := (projective_iff_ext_vanishing_of_projectiveDimensionLE X d hd).2
      fun i hi hid => by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
        exact subsingleton_ext_ring_localized S M n (hR _ hi hid)
    exact Module.free_of_flat_of_isLocalRing

/-- Dimension shifting in the source for any chosen finite free syzygy. -/
theorem IsFiniteFreeSyzygy.ext_source_shift_iff {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K) (N : ModuleCat.{u} R)
    (n : ℕ) : Subsingleton (Ext M N (d + (n + 1))) ↔ Subsingleton (Ext K N (n + 1)) := by
  induction hK generalizing n with
  | zero => simp
  | @step d m Y K prev f hf e ih =>
    rw [show d + 1 + (n + 1) = d + (n + 1 + 1) by omega]
    apply (ih (n + 1)).trans
    apply (ext_succ_iff_kernel N (LinearMap.shortExact_shortComplexKer hf) n).trans
    exact ((forget AddCommGrpCat).mapIso
      ((extFunctor (C := ModuleCat.{u} R) (n + 1) ⋙ (evaluation _ _).obj N).mapIso e.op)
      ).toEquiv.subsingleton_congr

/-- Under vanishing against R in degree d+1 alone, vanishing against N in
the same degree is equivalent to every map from the chosen (d+1)-st syzygy
to N factoring through a finite free module. -/
theorem IsFiniteFreeSyzygy.ext_iff_maps_factor_through_free {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M (d + 1) K)
    (N : ModuleCat.{u} R) (hR : Subsingleton (Ext M (ModuleCat.of R R) (d + 1))) :
    Subsingleton (Ext M N (d + 1)) ↔ ∀ a : K ⟶ N,
      ∃ (m : ℕ) (b : K ⟶ ModuleCat.of R (Fin m → R)) (c : ModuleCat.of R (Fin m → R) ⟶ N),
        b ≫ c = a := by
  cases hK with
  | step prev f hf e =>
    rw [prev.ext_source_shift_iff N 0]
    have test := ext_one_iff_syzygy_maps_factor_through_free _ N f hf
      ((prev.ext_source_shift_iff (ModuleCat.of R R) 0).1 hR)
    constructor
    · intro h a
      obtain ⟨m, b, c, hbc⟩ := test.1 h (e.inv ≫ a)
      exact ⟨m, e.hom ≫ b, c, by simp [Category.assoc, hbc]⟩
    · intro h
      apply test.2
      intro a
      obtain ⟨m, b, c, hbc⟩ := h (e.hom ≫ a)
      exact ⟨m, e.inv ≫ b, c, by simp [Category.assoc, hbc]⟩

/-- If M is a direct summand of its j-th finite free syzygy, the two ARC
tests in degree j suffice. Only a retraction is needed, and j can be any positive degree. -/
theorem projective_iff_self_ext_of_retract_of_syzygy {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M (d + 1) K)
    (s : Retract M K) (hR : Subsingleton (Ext M (ModuleCat.of R R) (d + 1))) :
    Module.Projective R M ↔ Subsingleton (Ext M M (d + 1)) := by
  constructor
  · intro h
    have : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M M d
  · intro h
    obtain ⟨n, b, c, hbc⟩ := (hK.ext_iff_maps_factor_through_free M hR).1 h s.r
    let t : Retract M (ModuleCat.of R (Fin n → R)) :=
      ⟨s.i ≫ b, c, by rw [Category.assoc, hbc, s.retract]⟩
    have : Projective M := t.projective
    exact M.projective_of_module_projective

/-- Restricting modules along a split ring epimorphism injects their ordinary
Ext groups in every degree. Restriction along the section recovers each class. -/
theorem restrictScalars_injective_ext_of_section {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (σ : R →+* S) (hs : π.comp σ = RingHom.id R)
    (X Y : ModuleCat.{u} R) (n : ℕ) :
    Function.Injective ((ModuleCat.restrictScalars π).mapExtAddHom X Y n) := by
  let F := ModuleCat.restrictScalars.{u} π
  let G := ModuleCat.restrictScalars.{u} σ
  let e : 𝟭 (ModuleCat.{u} R) ≅ F ⋙ G :=
    (ModuleCat.restrictScalarsId R).symm ≪≫ ModuleCat.restrictScalarsComp' σ π _ hs.symm
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  change x.mapExactFunctor F = 0 at hx
  have hcomp : x.mapExactFunctor (F ⋙ G) = 0 := by
    rw [Ext.comp_mapExactFunctor, hx]
    exact (G.mapExtAddHom _ _ n).map_zero
  have hnat := x.mapExactFunctor_comp_mk₀_natTransApp e.hom
  rw [Ext.id_mapExactFunctor, hcomp, Ext.comp_zero] at hnat
  calc
    x = (x.comp (Ext.mk₀ (e.hom.app Y)) (add_zero n)).comp (Ext.mk₀ (e.inv.app Y))
        (add_zero n) := by simp
    _ = 0 := by rw [hnat, Ext.zero_comp]

/-- A last nonzero positive Ext degree q against Y becomes exactly q+d
against any d-th finite free syzygy of Y, assuming positive orthogonality to R. -/
theorem IsFiniteFreeSyzygy.last_nonzero_ext {R : Type u} [CommRing R]
    (X : ModuleCat.{u} R) {Y K : ModuleCat.{u} R} {q d : ℕ}
    (hK : IsFiniteFreeSyzygy Y d K) (hq : 0 < q)
    (hR : ∀ i > 0, Subsingleton (Ext X (ModuleCat.of R R) i))
    (hlast : Nontrivial (Ext X Y q)) (hhigh : ∀ i > q, Subsingleton (Ext X Y i)) :
    Nontrivial (Ext X K (q + d)) ∧ ∀ i > q + d, Subsingleton (Ext X K i) := by
  induction hK with
  | zero => exact ⟨hlast, hhigh⟩
  | @step d n Z K prev f hf e ih =>
    refine ⟨not_subsingleton_iff_nontrivial.mp (fun h => ?_), fun i hi => ?_⟩
    · have hk := (subsingleton_ext_iso_iff X e _).1 h
      exact (not_subsingleton_iff_nontrivial.mpr ih.1)
        ((subsingleton_ext_kernel_succ_iff X Z hR f hf (by omega : 0 < q + d)).1 hk)
    · exact (subsingleton_ext_iso_iff X e i).2
        (eventually_subsingleton_ext_kernel X Z hR f hf ih.2 i hi)

/-- With a last positive Ext degree against Y, a later syzygy of Y cannot
be constructed using finite sums, summands and extensions of an earlier one. -/
theorem not_inAddExtensionClosure_of_last_nonzero_ext {R : Type u} [CommRing R]
    {X Y K L : ModuleCat.{u} R} {q a b : ℕ} (hq : 0 < q) (hab : a < b)
    (hK : IsFiniteFreeSyzygy Y a K) (hL : IsFiniteFreeSyzygy Y b L)
    (hR : ∀ i > 0, Subsingleton (Ext X (ModuleCat.of R R) i))
    (hlast : Nontrivial (Ext X Y q)) (hhigh : ∀ i > q, Subsingleton (Ext X Y i)) :
    ¬ InAddExtensionClosure K L := by
  intro h
  have hk := (hK.last_nonzero_ext X hq hR hlast hhigh).2 (q + b) (by omega)
  have hl := (hL.last_nonzero_ext X hq hR hlast hhigh).1
  exact (not_subsingleton_iff_nontrivial.mpr hl) (h.subsingleton_ext X _ hk)

/-- A finite target exhibiting a last nonzero positive Ext degree rules out
every finite Auslander bound for X under positive Ext vanishing against R. -/
theorem no_auslander_bound_of_last_nonzero_ext {R : Type u} [CommRing R] [IsNoetherianRing R]
    (X Y : ModuleCat.{u} R) [Module.Finite R Y] {q : ℕ} (hq : 0 < q)
    (hR : ∀ i > 0, Subsingleton (Ext X (ModuleCat.of R R) i))
    (hlast : Nontrivial (Ext X Y q)) (hhigh : ∀ i > q, Subsingleton (Ext X Y i)) :
    ¬ ∃ b, IsAuslanderBound X b := by
  rintro ⟨b, hb⟩
  exact (not_subsingleton_iff_nontrivial.mpr hlast)
    (isAuslanderBound_zero X hR hb Y ⟨q, hhigh⟩ q hq)

/-- Over an unramified algebra, averaging a base-linear section gives an
algebra-linear section of the same map. -/
private theorem section_of_restricted_section {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
    {A B : ModuleCat.{u} S} (f : A ⟶ B)
    (g : (ModuleCat.restrictScalars (algebraMap R S)).obj B ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj A)
    (hg : g ≫ (ModuleCat.restrictScalars (algebraMap R S)).map f = 𝟙 _) :
    ∃ s : B ⟶ A, s ≫ f = 𝟙 B := by
  let U := ModuleCat.restrictScalars.{u} (algebraMap R S)
  let : Module R A := (U.obj A).isModule
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module R B := (U.obj B).isModule
  let : IsScalarTower R S B := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let t : B →ₗ[R] A := g.hom
  have ht : (f.hom.restrictScalars R).comp t = LinearMap.id := congrArg ModuleCat.Hom.hom hg
  refine ⟨ModuleCat.ofHom (X := B) (Y := A)
    (Algebra.FormallyUnramified.extendScalars (M := B) (N := A) S t), ?_⟩
  apply ModuleCat.hom_ext
  change f.hom.comp (Algebra.FormallyUnramified.extendScalars (M := B) (N := A) S t) = _
  rw [← Algebra.FormallyUnramified.extendScalars_apply_restrictScalars_comp, ht,
    Algebra.FormallyUnramified.extendScalars_id]
  rfl

/-- Ordinary Ext classes over a flat, formally unramified algebra essentially
of finite type remain distinct after restriction to the base ring. -/
theorem restrictScalars_injective_ext_of_unramified {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S] [Module.Flat R S]
    (X Y : ModuleCat.{u} S) (n : ℕ) :
    Function.Injective ((ModuleCat.restrictScalars (algebraMap R S)).mapExtAddHom X Y n) := by
  let U := ModuleCat.restrictScalars.{u} (algebraMap R S)
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  let adj : F ⊣ U := ModuleCat.extendRestrictScalarsAdj (algebraMap R S)
  have : PreservesFiniteLimits F :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : F.Additive := F.additive_of_preserves_binary_products
  obtain ⟨s, hs⟩ := section_of_restricted_section (R := R) (adj.counit.app X)
    (adj.unit.app (U.obj X)) (adj.right_triangle_components X)
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  change x.mapExactFunctor U = 0 at hx
  have hUF : x.mapExactFunctor (U ⋙ F) = 0 := by
    rw [Ext.comp_mapExactFunctor, hx]
    exact (F.mapExtAddHom _ _ n).map_zero
  have hn := x.mapExactFunctor_comp_mk₀_natTransApp adj.counit
  rw [Ext.id_mapExactFunctor, hUF, Ext.zero_comp] at hn
  calc
    x = (Ext.mk₀ s).comp ((Ext.mk₀ (adj.counit.app X)).comp x (zero_add n)) (zero_add n) := by
      simp [Ext.mk₀_comp_mk₀_assoc, hs]
    _ = 0 := by rw [← hn, Ext.comp_zero]

/-- For a formally unramified algebra essentially of finite type that is
projective over the base, an arbitrary module has the same finite
projective-dimension bounds over either ring. This includes finite étale algebras. -/
theorem projectiveDimensionLE_restrictScalars_iff_of_unramified {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.FormallyUnramified R S]
    [Algebra.EssFiniteType R S] [Module.Projective R S] (X : ModuleCat.{u} S) (d : ℕ) :
    HasProjectiveDimensionLE X d ↔
      HasProjectiveDimensionLE ((ModuleCat.restrictScalars (algebraMap R S)).obj X) d := by
  let U := ModuleCat.restrictScalars.{u} (algebraMap R S)
  have hp (Z : ModuleCat.{u} S) : Projective Z ↔ Projective (U.obj Z) := by
    let : Module R Z := (U.obj Z).isModule
    let : IsScalarTower R S Z := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    constructor
    · intro h
      have : Module.Projective S Z := Z.projective_of_module_projective
      have : Module.Projective R (U.obj Z) := Module.Projective.trans R S Z
      exact (U.obj Z).projective_of_categoryTheory_projective
    · intro h
      have : Module.Projective R Z := (U.obj Z).projective_of_module_projective
      have : Module.Projective S Z := Algebra.FormallyUnramified.projective_of_restrictScalars R S Z
      exact Z.projective_of_categoryTheory_projective
  induction d generalizing X with
  | zero =>
    exact (projective_iff_hasProjectiveDimensionLE_zero X).symm.trans
      ((hp X).trans (projective_iff_hasProjectiveDimensionLE_zero (U.obj X)))
  | succ d ih =>
    let P : ProjectivePresentation X := Classical.arbitrary _
    let T := ShortComplex.mk (kernel.ι P.f) P.f (kernel.condition P.f)
    have hT : T.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    have hP : Projective T.X₂ := inferInstanceAs (Projective P.p)
    exact (hT.hasProjectiveDimensionLT_X₃_iff d hP).trans <| (ih T.X₁).trans
      (((hT.map_of_exact U).hasProjectiveDimensionLT_X₃_iff d ((hp T.X₂).1 hP)).symm)

/-- For a flat, formally unramified algebra essentially of finite type, a
projective-dimension bound on the restricted module also holds over the algebra. -/
theorem projectiveDimensionLE_of_restrictScalars_of_flat_unramified {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.FormallyUnramified R S]
    [Algebra.EssFiniteType R S] [Module.Flat R S] (X : ModuleCat.{u} S) (d : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (algebraMap R S)).obj X) d) :
    HasProjectiveDimensionLE X d := by
  apply HasProjectiveDimensionLT.mk
  intro i hi Y e
  apply restrictScalars_injective_ext_of_unramified (R := R) X Y i
  exact (HasProjectiveDimensionLT.subsingleton _ (d + 1) i hi _).elim _ _

/-- A finite module over S whose restriction has projective dimension at
most d is S-projective exactly when its first d Ext groups against S vanish. -/
theorem projective_iff_ext_of_restricted_projectiveDimensionLE {R S : Type u}
    [CommRing R] [CommRing S] [IsNoetherianRing S] [Algebra R S] [Algebra.FormallyUnramified R S]
    [Algebra.EssFiniteType R S] [Module.Flat R S] (X : ModuleCat.{u} S) [Module.Finite S X]
    (d : ℕ) (hd : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (algebraMap R S)).obj X) d) :
    Module.Projective S X ↔ ∀ i, 0 < i → i ≤ d → Subsingleton (Ext X (ModuleCat.of S S) i) :=
  projective_iff_ext_vanishing_of_projectiveDimensionLE X d
    (projectiveDimensionLE_of_restrictScalars_of_flat_unramified X d hd)

/-- With an upper bound of d+1, a single Ext group against the ring detects
whether a finite module has projective dimension at most d. -/
theorem projectiveDimensionLE_iff_top_ext_ring {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) (hd : HasProjectiveDimensionLE M (d + 1)) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R R) (d + 1)) := by
  constructor
  · intro h
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _
  · induction d generalizing M with
    | zero =>
      intro h
      have hp : Module.Projective R M :=
        (projective_iff_ext_vanishing_of_projectiveDimensionLE M 1 hd).2 fun i hi hi' => by
          obtain rfl : i = 1 := by omega
          exact h
      exact (projective_iff_hasProjectiveDimensionLE_zero M).1 M.projective_of_categoryTheory_projective
    | succ d ih =>
      intro h
      obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
      have hS := LinearMap.shortExact_shortComplexKer hf
      apply (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).2
      exact ih (ModuleCat.of R (LinearMap.ker f))
        ((hS.hasProjectiveDimensionLT_X₃_iff (d + 1) inferInstance).1 hd)
        ((ext_succ_iff_kernel _ hS d).1 h)

/-- The little finitistic dimension is at most d exactly when the top Ext
test vanishes on all finite modules of projective dimension at most d+1. -/
theorem finitisticDimensionLE_iff_top_ext_ring {R : Type u} [CommRing R] [IsNoetherianRing R]
    (d : ℕ) :
    (∀ (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ),
      HasProjectiveDimensionLE M n → HasProjectiveDimensionLE M d) ↔
    (∀ (M : ModuleCat.{u} R) [Module.Finite R M], HasProjectiveDimensionLE M (d + 1) →
      Subsingleton (Ext M (ModuleCat.of R R) (d + 1))) := by
  constructor
  · intro h M _ hd
    exact (projectiveDimensionLE_iff_top_ext_ring M d hd).1 (h M (d + 1) hd)
  · intro h M _ n hn
    induction n generalizing M with
    | zero => exact hasProjectiveDimensionLT_of_ge M 1 (d + 1) (by omega)
    | succ n ih =>
      obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
      have hS := LinearMap.shortExact_shortComplexKer hf
      have hK := ih (ModuleCat.of R (LinearMap.ker f))
        ((hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).1 hn)
      have hM := (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).2 hK
      exact (projectiveDimensionLE_iff_top_ext_ring M d hM).2 (h M hM)

/-- The resolving closure of a module in the module category, with summands included. -/
inductive InResolvingClosure {R : Type u} [Ring R] (M : ModuleCat.{u} R) :
    ModuleCat.{u} R → Prop where
  | generator : InResolvingClosure M M
  | projective (P : ModuleCat.{u} R) [Projective P] : InResolvingClosure M P
  | extension {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
      (left : InResolvingClosure M T.X₁) (right : InResolvingClosure M T.X₃) :
      InResolvingClosure M T.X₂
  | kernel {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
      (middle : InResolvingClosure M T.X₂) (right : InResolvingClosure M T.X₃) :
      InResolvingClosure M T.X₁
  | summand {X Z} (s : Retract X Z) (h : InResolvingClosure M Z) : InResolvingClosure M X

/-- Positive Ext vanishing in the source passes from a generator to its resolving closure. -/
theorem InResolvingClosure.subsingleton_ext {R : Type u} [Ring R] {M X : ModuleCat.{u} R}
    (hX : InResolvingClosure M X) (N : ModuleCat.{u} R) (hM : ∀ i > 0, Subsingleton (Ext M N i)) :
    ∀ i > 0, Subsingleton (Ext X N i) := by
  induction hX with
  | generator => exact hM
  | projective P =>
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact Ext.subsingleton_of_projective _ _ j
  | extension hT _ _ left right =>
    intro i hi
    have := left i hi
    have := right i hi
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ hT N x (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.comp_zero]
  | kernel hT _ _ middle right =>
    intro i hi
    exact (subsingleton_ext_iff_of_shortExact_source N hT i (middle i hi)
      (middle _ (by omega))).1 (right _ (by omega))
  | summand s _ ih =>
    intro i hi
    exact subsingleton_of_group_retract
      (s.op.map (extFunctor (C := ModuleCat.{u} R) i ⋙ (evaluation _ _).obj N)) (ih i hi)

private theorem projective_kernel_of_subsingleton_ext_one {R : Type u} [Ring R]
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂]
    (h : Subsingleton (Ext T.X₃ T.X₁ 1)) :
    Module.Projective R T.X₁ := by
  obtain ⟨r, hr⟩ := (ext_one_iff_extend _ hT).1 h (𝟙 T.X₁)
  let s : Retract T.X₁ T.X₂ := ⟨T.f, r, hr⟩
  have : Projective T.X₁ := s.projective
  exact T.X₁.projective_of_module_projective

/-- For a self-orthogonal kernel M of a projective presentation, membership of the
finite cokernel C in the resolving closure of M detects projectivity of M when
Ext¹(C,R) vanishes. The top Ext test gives the forward implication. -/
theorem projective_iff_cokernel_in_resolvingClosure {R : Type u} [CommRing R] [IsNoetherianRing R]
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] [Module.Finite R T.X₃]
    (hC : Subsingleton (Ext T.X₃ (ModuleCat.of R R) 1)) (hM : ∀ i > 0, Subsingleton (Ext T.X₁ T.X₁ i)) :
    Module.Projective R T.X₁ ↔ InResolvingClosure T.X₁ T.X₃ := by
  constructor
  · intro hp
    have h₁ := (hT.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).2
      ((projective_iff_hasProjectiveDimensionLE_zero T.X₁).1 T.X₁.projective_of_categoryTheory_projective)
    have := (projective_iff_hasProjectiveDimensionLE_zero T.X₃).2
      ((projectiveDimensionLE_iff_top_ext_ring T.X₃ 0 h₁).2 hC)
    exact .projective _
  · intro h
    exact projective_kernel_of_subsingleton_ext_one hT (h.subsingleton_ext T.X₁ hM 1 Nat.zero_lt_one)

/-- A finite reflexive module embeds into a finite free module so that every
linear form on the source extends. Choose generators of the dual and evaluate. -/
theorem exists_finiteFree_embedding_surjective_dual {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M] :
    ∃ (n : ℕ) (j : M →ₗ[R] (Fin n → R)), Function.Injective j ∧ Function.Surjective j.dualMap := by
  classical
  have : Module.Finite R (Module.Dual R M) := Module.IsNoetherian.finite R (M →ₗ[R] R)
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R (Module.Dual R M)
  let e := (Pi.basisFun R (Fin n)).dualBasis.equivFun
  let j := e.toLinearMap.comp (f.dualMap.comp (Module.Dual.eval R M))
  refine ⟨n, j, e.injective.comp ((LinearMap.dualMap_injective_of_surjective hf).comp
    (Module.bijective_dual_eval R M).1), ?_⟩
  intro φ
  obtain ⟨v, rfl⟩ := hf φ
  refine ⟨((Module.Dual.eval R (Fin n → R)) v).comp e.symm.toLinearMap, ?_⟩
  ext x
  change (e.symm (e (f.dualMap (Module.Dual.eval R M x)))) v = _
  rw [e.symm_apply_apply]
  rfl

/-- For a finite free embedding whose dual is onto, vanishing against the ring
passes to the cokernel, and positive self-Ext vanishes in exactly the same degrees. -/
theorem ext_vanishing_cosyzygy {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {n : ℕ} (j : M →ₗ[R] (Fin n → R)) (hj : Function.Injective j)
    (hdual : Function.Surjective j.dualMap) (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) :
    let C := ModuleCat.of R ((Fin n → R) ⧸ LinearMap.range j)
    (∀ i > 0, Subsingleton (Ext C (ModuleCat.of R R) i)) ∧
    (∀ i > 0, Subsingleton (Ext C C i) ↔ Subsingleton (Ext M M i)) := by
  let C := ModuleCat.of R ((Fin n → R) ⧸ LinearMap.range j)
  let T := ModuleCat.shortComplexOfCompEqZero j _ j.exact_map_mkQ_range.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T j.exact_map_mkQ_range hj (Submodule.mkQ_surjective _)
  have hC : ∀ i > 0, Subsingleton (Ext C (ModuleCat.of R R) i) := by
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    cases k with
    | zero =>
      apply (ext_one_iff_extend _ hT).2
      intro φ
      obtain ⟨g, hg⟩ := hdual φ.hom
      exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩
    | succ k => exact (ext_succ_iff_kernel _ hT k).2 (hR _ (by omega))
  refine ⟨hC, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (subsingleton_ext_iff_of_shortExact_target C hT (k + 1)
      (subsingleton_ext_fin_power C (hC _ (by omega)) n)
      (subsingleton_ext_fin_power C (hC _ (by omega)) n)).symm.trans
    (ext_succ_iff_kernel M hT k)

/-- Any finite reflexive counterexample would give a finite cokernel which
still satisfies both ARC vanishings and is outside the original module's
resolving closure. In particular that cokernel cannot be projective. -/
theorem exists_cosyzygy_outside_resolvingClosure {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) :
    ∃ (n : ℕ) (j : M →ₗ[R] (Fin n → R)), Function.Injective j ∧
      let C := ModuleCat.of R ((Fin n → R) ⧸ LinearMap.range j)
      (∀ i > 0, Subsingleton (Ext C (ModuleCat.of R R) i)) ∧
      (∀ i > 0, Subsingleton (Ext C C i)) ∧ Nontrivial (Ext C M 1) ∧ ¬ InResolvingClosure M C := by
  obtain ⟨n, j, hj, hd⟩ := exists_finiteFree_embedding_surjective_dual M
  obtain ⟨hCR, hCC⟩ := ext_vanishing_cosyzygy M j hj hd hR
  let T := ModuleCat.shortComplexOfCompEqZero j _ j.exact_map_mkQ_range.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T j.exact_map_mkQ_range hj (Submodule.mkQ_surjective _)
  have hx : ¬ Subsingleton (Ext T.X₃ M 1) := fun h => hnp (projective_kernel_of_subsingleton_ext_one hT h)
  exact ⟨n, j, hj, hCR, fun i hi => (hCC i hi).2 (hM i hi),
    not_subsingleton_iff_nontrivial.mp hx, fun h => hx (h.subsingleton_ext M hM 1 Nat.zero_lt_one)⟩

/-- A retraction from a positive syzygy modulo maps through projectives
suffices for a one-degree self-Ext test. -/
theorem projective_iff_self_ext_of_stable_retract_of_syzygy {R : Type u} [CommRing R]
    {M K P : ModuleCat.{u} R} [Projective P] {d : ℕ} (hK : IsFiniteFreeSyzygy M (d + 1) K)
    (i : M ⟶ K) (r : K ⟶ M) (a : M ⟶ P) (b : P ⟶ M) (h : i ≫ r + a ≫ b = 𝟙 M)
    (hR : Subsingleton (Ext M (ModuleCat.of R R) (d + 1))) :
    Module.Projective R M ↔ Subsingleton (Ext M M (d + 1)) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M M d
  · intro hM
    obtain ⟨n, f, g, hfg⟩ := (hK.ext_iff_maps_factor_through_free M hR).1 hM r
    let s : Retract M (ModuleCat.of R (Fin n → R) ⊞ P) :=
      ⟨biprod.lift (i ≫ f) a, biprod.desc g b, by rw [biprod.lift_desc, Category.assoc, hfg, h]⟩
    have : Projective M := s.projective
    exact M.projective_of_module_projective

/-- Along a flat epimorphism of commutative rings, ordinary Ext between two
modules over the target is unchanged by forgetting scalars in both arguments. -/
theorem restrictScalars_bijective_ext_of_flat_epi {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsEpi R S] [Module.Flat R S] (X Y : ModuleCat.{u} S) (n : ℕ) :
    Function.Bijective ((ModuleCat.restrictScalars (algebraMap R S)).mapExtAddHom X Y n) := by
  let U := ModuleCat.restrictScalars.{u} (algebraMap R S)
  let F := ModuleCat.extendScalars.{u,u,u} (algebraMap R S)
  let adj : F ⊣ U := ModuleCat.extendRestrictScalarsAdj (algebraMap R S)
  have : U.Full := by
    constructor
    intro A B f
    let : Module R A := (U.obj A).isModule
    let : IsScalarTower R S A := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let : Module R B := (U.obj B).isModule
    let : IsScalarTower R S B := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let g : A →ₗ[R] B := f.hom
    let e := TensorProduct.lid' R S A
    refine ⟨ModuleCat.ofHom (X := A) (Y := B) ((g.liftBaseChange S).comp e.symm.toLinearMap), ?_⟩
    apply ModuleCat.hom_ext
    ext x
    change g.liftBaseChange S ((TensorProduct.lid' R S A).symm x) = g x
    rw [TensorProduct.lid'_symm_apply (R := R) (A := S) (M := A) (m := (x : A))]
    exact one_smul S (g x)
  have : PreservesFiniteLimits F :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : U.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  exact U.mapExt_bijective_of_preservesInjectiveObjects X Y n

/-- In the sense of Luambano and Ssevviiri, an element killed by the whole
ideal I is zero unless I kills the entire module. -/
def IsPrimeAtIdeal {R : Type u} [CommRing R] (I : Ideal R) (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ x : M, (∀ a ∈ I, a • x = 0) → x = 0 ∨ I ≤ Module.annihilator R M

/-- A nonzero finite reflexive module over a depth-zero local Noetherian ring
has a nonzero element killed simultaneously by every element of the maximal ideal. -/
theorem exists_socle_element_of_depth_zero_reflexive {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    [Module.IsReflexive R M] [Nontrivial M]
    (hdepth : ∀ a ∈ maximalIdeal R, ¬ IsSMulRegular R a) :
    ∃ x : M, x ≠ 0 ∧ ∀ a ∈ maximalIdeal R, a • x = 0 := by
  have : Nontrivial (ResidueField R →ₗ[R] M) := by
    apply not_subsingleton_iff_nontrivial.mp
    intro h
    obtain ⟨a, ha, hreg⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp h
    have hz := Module.mem_annihilator.mp ha (1 : ResidueField R)
    change residue R a * 1 = 0 at hz
    rw [mul_one] at hz
    exact not_isSMulRegular_of_depth_zero_reflexive hdepth ((residue_eq_zero_iff _).mp hz) hreg
  have : IsSimpleModule R (ResidueField R) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R))
  obtain ⟨f, hf⟩ := exists_ne (0 : ResidueField R →ₗ[R] M)
  refine ⟨f 1, fun h => one_ne_zero (LinearMap.injective_of_ne_zero hf (h.trans f.map_zero.symm)), ?_⟩
  intro a ha
  rw [← f.map_smul]
  change f (residue R a * 1) = 0
  rw [(residue_eq_zero_iff _).mpr ha, zero_mul, map_zero]

/-- On the reduced local class, being I-prime at a proper ideal simply says
that I annihilates the module. -/
theorem isPrimeAtIdeal_iff_le_annihilator_of_depth_zero_reflexive {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    [Module.IsReflexive R M] [Nontrivial M] (I : Ideal R) (hI : I ≠ ⊤)
    (hdepth : ∀ a ∈ maximalIdeal R, ¬ IsSMulRegular R a) :
    IsPrimeAtIdeal I M ↔ I ≤ Module.annihilator R M := by
  obtain ⟨x, hx, hs⟩ := exists_socle_element_of_depth_zero_reflexive M hdepth
  exact ⟨fun h => (h x fun a ha => hs a (le_maximalIdeal hI ha)).resolve_left hx,
    fun h _ _ => Or.inr h⟩

/-- In the maximal-ideal-prime case, a single self-extension degree detects
the projective dimension of the reduced local module. -/
theorem projectiveDimensionLE_iff_self_ext_of_maximalIdeal_prime {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    [Module.IsReflexive R M] [Nontrivial M]
    (hdepth : ∀ a ∈ maximalIdeal R, ¬ IsSMulRegular R a)
    (hp : IsPrimeAtIdeal (maximalIdeal R) M) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M M (d + 1)) := by
  have hkill := (isPrimeAtIdeal_iff_le_annihilator_of_depth_zero_reflexive M _
    (maximalIdeal.isMaximal R).ne_top hdepth).1 hp
  have hrad : maximalIdeal R • (⊤ : Submodule R M) ≤ ⊥ :=
    Submodule.smul_le.2 fun a ha x _ => Module.mem_annihilator.mp (hkill ha) x
  obtain ⟨x, hx, hs⟩ := exists_socle_element_of_depth_zero_reflexive M hdepth
  exact projectiveDimensionLE_iff_self_ext_of_socle_outside_radical M x hs (fun h => hx (hrad h)) d

/-- Vanishing in the gap between two chosen finite free syzygies is equivalent
to all maps from the later syzygy to the earlier one factoring through finite free
modules. Only the indicated interval of Ext against R is used. -/
theorem self_ext_iff_maps_between_syzygies_factor {R : Type u} [CommRing R]
    {M A B : ModuleCat.{u} R} {a b : ℕ}
    (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M (b + 1) B) (hab : a < b + 1)
    (hR : ∀ i, b + 1 - a ≤ i → i ≤ b + 1 → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Subsingleton (Ext M M (b + 1 - a)) ↔ ∀ f : B ⟶ A,
      ∃ (n : ℕ) (g : B ⟶ ModuleCat.of R (Fin n → R)) (h : ModuleCat.of R (Fin n → R) ⟶ A),
        g ≫ h = f := by
  have shift := hA.ext_shift_iff (b + 1 - a) (fun i hi hj => hR i hi (by omega))
  rw [show b + 1 - a + a = b + 1 by omega] at shift
  exact shift.symm.trans (hB.ext_iff_maps_factor_through_free A (hR _ (by omega) le_rfl))

/-- A common nonprojective direct summand of distinct syzygy stages forces
nonvanishing of ordinary self-Ext in their degree difference. -/
theorem nontrivial_self_ext_of_common_syzygy_summand {R : Type u} [CommRing R]
    {M A B P : ModuleCat.{u} R} {a b : ℕ}
    (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M (b + 1) B) (hab : a < b + 1)
    (sA : Retract P A) (sB : Retract P B) (hnp : ¬ Module.Projective R P)
    (hR : ∀ i, b + 1 - a ≤ i → i ≤ b + 1 → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Nontrivial (Ext M M (b + 1 - a)) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro hM
  obtain ⟨n, g, h, hgh⟩ := (self_ext_iff_maps_between_syzygies_factor hA hB hab hR).1 hM (sB.r ≫ sA.i)
  let t : Retract P (ModuleCat.of R (Fin n → R)) :=
    ⟨sB.i ≫ g, h ≫ sA.r, by
      calc
        (sB.i ≫ g) ≫ (h ≫ sA.r) = sB.i ≫ (g ≫ h) ≫ sA.r := by simp only [Category.assoc]
        _ = 𝟙 P := by rw [hgh]; simp⟩
  have : Projective P := t.projective
  exact hnp P.projective_of_module_projective

/-- Above the self-injective dimension of the ring, the common-summand test
requires no vanishing hypothesis on the module. -/
theorem nontrivial_self_ext_of_common_summand_above_injectiveDimension {R : Type u} [CommRing R]
    {M A B P : ModuleCat.{u} R} {a b d : ℕ} [HasInjectiveDimensionLE (ModuleCat.of R R) d]
    (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M (b + 1) B)
    (hgap : d < b + 1 - a) (sA : Retract P A) (sB : Retract P B) (hnp : ¬ Module.Projective R P) :
    Nontrivial (Ext M M (b + 1 - a)) :=
  nontrivial_self_ext_of_common_syzygy_summand hA hB (by omega) sA sB hnp fun i hi _ =>
    HasInjectiveDimensionLT.subsingleton (ModuleCat.of R R) (d + 1) i (by omega) M

/-- If a fixed nonprojective summand occurs at unbounded syzygy stages over a
ring of finite self-injective dimension, ordinary self-Ext is nonzero in
unbounded degrees. -/
theorem unbounded_nontrivial_self_ext_of_recurring_syzygy_summand {R : Type u} [CommRing R]
    {M P : ModuleCat.{u} R} (d : ℕ) [HasInjectiveDimensionLE (ModuleCat.of R R) d]
    (hnp : ¬ Module.Projective R P)
    (occurs : ∀ k : ℕ, ∃ (j : ℕ) (K : ModuleCat.{u} R),
      k ≤ j ∧ IsFiniteFreeSyzygy M j K ∧ Nonempty (Retract P K)) :
    ∀ n : ℕ, ∃ i > n, Nontrivial (Ext M M i) := by
  obtain ⟨a, A, _, hA, ⟨sA⟩⟩ := occurs 0
  intro n
  obtain ⟨j, B, hj, hB, ⟨sB⟩⟩ := occurs (a + n + d + 1)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact ⟨b + 1 - a, by omega,
    nontrivial_self_ext_of_common_summand_above_injectiveDimension (d := d)
      hA hB (by omega) sA sB hnp⟩

/-- For flat algebras with nonzero target over a local ring, the witness for
semiseparability in Bottegoni–Zuo, Proposition 2.6, implies faithful flatness. -/
theorem faithfullyFlat_of_local_semiseparable {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [Nontrivial S] [Algebra R S] [Module.Flat R S]
    (E : S →ₗ[R] R) (hE : algebraMap R S (E 1) = 1) : Module.FaithfullyFlat R S := by
  have hu : IsUnit (E 1) := (isUnit_or_isUnit_one_sub_self _).resolve_right fun h => by
    have hz := h.map (algebraMap R S)
    simp [hE] at hz
  refine ⟨fun {m} hm heq => ?_⟩
  have hle : m • (⊤ : Submodule R S) ≤ Submodule.comap E (m : Submodule R R) := by
    apply Submodule.smul_le.2
    intro a ha s _
    change E (a • s) ∈ m
    rw [E.map_smul, smul_eq_mul]
    exact m.mul_mem_right _ ha
  have hmem : (1 : S) ∈ m • (⊤ : Submodule R S) := by
    rw [heq]
    exact Submodule.mem_top
  exact hm.ne_top (m.eq_top_of_isUnit_mem (hle hmem) hu)

/-- The ARC implication for a finite module is equivalent before and after this
flat semiseparable scalar extension from a local Noetherian ring. -/
theorem commutative_baseChange_iff_of_local_semiseparable {R : Type u}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (S : Type u) [CommRing S]
    [Nontrivial S] [IsNoetherianRing S] [Algebra R S] [Module.Flat R S]
    (E : S →ₗ[R] R) (hE : algebraMap R S (E 1) = 1)
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    CommutativeAuslanderReiten S (S ⊗[R] M) ↔ CommutativeAuslanderReiten R M := by
  have := faithfullyFlat_of_local_semiseparable E hE
  exact commutative_baseChange_iff S M

/-- In a length-m add(V)-resolution of an s-th syzygy, the s-th Ext into
the syzygy is detected by the degrees s through s+m against V. -/
theorem projective_iff_ext_window_of_syzygy_resolution {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} (V : ModuleCat.{u} R) {s m : ℕ}
    (hK : IsFiniteFreeSyzygy M s K) (hs : 0 < s)
    (hres : (summandsOfFiniteSums V).hasFiniteResolutionOfLength m K)
    (hR : ∀ i, 0 < i → i ≤ s → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Projective R M ↔ ∀ j, s ≤ j → j ≤ s + m → Subsingleton (Ext M V j) := by
  constructor
  · intro hP j hj _
    have : Projective M := M.projective_of_categoryTheory_projective
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact Ext.subsingleton_of_projective M V n
  · intro h
    apply (hK.ext_top_iff_projective hs hR).1
    exact subsingleton_ext_of_resolution_length M hres s fun Y hY j hj hj' =>
      subsingleton_ext_of_summandsOfFiniteSums M hY j (h j hj hj')

/-- With the same Igusa–Todorov witness in all sufficiently high syzygy
degrees, a nonprojective module orthogonal to R has no block of m+1 vanishing
Ext groups against that witness starting at or above the threshold. -/
theorem exists_nontrivial_ext_in_each_syzygy_resolution_window {R : Type u} [CommRing R]
    {M : ModuleCat.{u} R} (V : ModuleCat.{u} R) (start m : ℕ)
    (hw : ∀ s ≥ start, ∃ K, IsFiniteFreeSyzygy M s K ∧
      (summandsOfFiniteSums V).hasFiniteResolutionOfLength m K)
    (hnp : ¬ Module.Projective R M) (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (s : ℕ) (hst : start ≤ s) (hs : 0 < s) :
    ∃ j, s ≤ j ∧ j ≤ s + m ∧ Nontrivial (Ext M V j) := by
  obtain ⟨K, hK, hres⟩ := hw s hst
  by_contra! h
  exact hnp ((projective_iff_ext_window_of_syzygy_resolution V hK hs hres
    (fun i hi _ => hR i hi)).2 fun j hj hj' => h j hj hj')

/-- Suppose the witness V itself has a length-t resolution by add(R ⊕ M).
Then only the stated finite interval of self-Ext is needed for projectivity
when the ring Ext groups vanish through degree s+m+t. -/
theorem projective_iff_self_ext_window_of_resolved_witness {R : Type u} [CommRing R]
    {M K V : ModuleCat.{u} R} {s m t : ℕ}
    (hK : IsFiniteFreeSyzygy M s K) (hs : 0 < s)
    (hres : (summandsOfFiniteSums V).hasFiniteResolutionOfLength m K)
    (hV : (summandsOfFiniteSums (ModuleCat.of R R ⊞ M)).hasFiniteResolutionOfLength t V)
    (hR : ∀ i, 0 < i → i ≤ s + m + t → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Projective R M ↔ ∀ i, s ≤ i → i ≤ s + m + t → Subsingleton (Ext M M i) := by
  constructor
  · intro hP i hi _
    have : Projective M := M.projective_of_categoryTheory_projective
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact Ext.subsingleton_of_projective M M n
  · intro hM
    apply (projective_iff_ext_window_of_syzygy_resolution V hK hs hres
      (fun i hi hj => hR i hi (by omega))).2
    intro j hj hj'
    apply subsingleton_ext_of_resolution_length M hV j
    intro Y hY i hi hi'
    have := hR i (by omega) (by omega)
    have := hM i (by omega) (by omega)
    exact subsingleton_ext_of_summandsOfFiniteSums M hY i Ext.addEquivBiprod.injective.subsingleton

/-- A resolution by the resolving closure of G gives vanishing in the source
above its length, for every target right-orthogonal to G in positive degrees. -/
theorem subsingleton_ext_above_resolving_resolution {R : Type u} [Ring R]
    {G X : ModuleCat.{u} R} (N : ModuleCat.{u} R) {d : ℕ}
    (h : ObjectProperty.hasFiniteResolutionOfLength (InResolvingClosure G) d X)
    (hG : ∀ j > 0, Subsingleton (Ext G N j)) :
    ∀ i > d, Subsingleton (Ext X N i) := by
  induction h with
  | zero X hX => exact hX.subsingleton_ext N hG
  | succ T d hT hmid _ ih =>
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (subsingleton_ext_iff_of_shortExact_source N hT j
      (hmid.subsingleton_ext N hG j (by omega))
      (hmid.subsingleton_ext N hG _ (by omega))).2 (ih j (by omega))

/-- A nonprojective positive syzygy contributes nonzero Ext into itself as
the target from the original module, even without orthogonality to R. -/
theorem IsFiniteFreeSyzygy.nontrivial_ext_of_nonprojective_syzygy {R : Type u} [CommRing R]
    {C M : ModuleCat.{u} R} {s : ℕ} (h : IsFiniteFreeSyzygy C (s + 1) M)
    (hnp : ¬ Module.Projective R M) : Nontrivial (Ext C M (s + 1)) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro hv
  cases h with
  | step prev f hf e =>
    have hk := (subsingleton_ext_iso_iff _ e 1).1 ((prev.ext_source_shift_iff M 0).1 hv)
    have := projective_kernel_of_subsingleton_ext_one (LinearMap.shortExact_shortComplexKer hf) hk
    have : Projective (ModuleCat.of R (LinearMap.ker f)) :=
      (ModuleCat.of R (LinearMap.ker f)).projective_of_categoryTheory_projective
    have : Projective M := (Retract.ofIso e).projective
    exact hnp M.projective_of_module_projective

/-- If M is a nonprojective self-orthogonal s-th syzygy of C, the shortest
resolution of C by objects in the resolving closure of M has length exactly s. -/
theorem IsFiniteFreeSyzygy.min_resolving_resolution_length {R : Type u} [CommRing R]
    {C M : ModuleCat.{u} R} {s : ℕ} (h : IsFiniteFreeSyzygy C s M)
    (hnp : ¬ Module.Projective R M) (hM : ∀ i > 0, Subsingleton (Ext M M i)) :
    IsLeast {d : ℕ | ObjectProperty.hasFiniteResolutionOfLength (InResolvingClosure M) d C} s := by
  let W : ObjectProperty (ModuleCat.{u} R) := InResolvingClosure M
  have : W.IsClosedUnderIsomorphisms := ⟨fun e hX => .summand (Retract.ofIso e.symm) hX⟩
  have attach {a : ℕ} {Y : ModuleCat.{u} R} (hY : IsFiniteFreeSyzygy C a Y) :
      ∀ {b : ℕ}, W.hasFiniteResolutionOfLength b Y → W.hasFiniteResolutionOfLength (b + a) C := by
    induction hY with
    | zero => intro b h; exact h
    | @step a n Y K prev f hf e ih =>
      intro b hK
      have hF : W (ModuleCat.of R (Fin n → R)) := InResolvingClosure.projective _
      have h' := ObjectProperty.hasFiniteResolutionOfLength.succ f.shortComplexKer b
        (LinearMap.shortExact_shortComplexKer hf) hF ((W.hasFiniteResolutionOfLength b).prop_of_iso e hK)
      exact (show b + 1 + a = b + (a + 1) by omega) ▸ ih h'
  refine ⟨by simpa using attach h (.zero M (show W M from .generator)), ?_⟩
  intro d hd
  by_contra! hlt
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  exact (not_subsingleton_iff_nontrivial.mpr (h.nontrivial_ext_of_nonprojective_syzygy hnp))
    (subsingleton_ext_above_resolving_resolution M hd hM _ hlt)

private theorem extend_of_localizing_maximal {R : Type u} [CommRing R]
    {K P N : ModuleCat.{u} R} [Module.FinitePresentation R K] [Module.FinitePresentation R P]
    (f : K ⟶ P) (hloc : ∀ p : MaximalSpectrum R, ∀ a : K.localizedModule p.asIdeal.primeCompl ⟶
      N.localizedModule p.asIdeal.primeCompl, ∃ b, ModuleCat.localizedModuleMap p.asIdeal.primeCompl f ≫ b = a) :
    ∀ a : K ⟶ N, ∃ b, f ≫ b = a := by
  let H (X : ModuleCat.{u} R) (p : Ideal R) [p.IsMaximal] :=
    IsLocalizedModule.mapExtendScalars p.primeCompl (X.localizedModuleMkLinearMap p.primeCompl)
      (N.localizedModuleMkLinearMap p.primeCompl) (Localization.AtPrime p)
  have hsur : Function.Surjective (f.hom.lcomp R N) := by
    apply surjective_of_isLocalized_maximal _ (H P) _ (H K)
    intro p hp
    let S := p.primeCompl
    let F := ModuleCat.localizedModuleFunctor S
    have eq : ((F.map f).hom.lcomp (Localization S) (N.localizedModule S)).restrictScalars R =
        IsLocalizedModule.map S (H P p) (H K p) (f.hom.lcomp R N) := by
      apply IsLocalizedModule.ext S (H P p) (IsLocalizedModule.map_units (H K p))
      apply LinearMap.ext
      intro a
      change (F.map f ≫ F.map (ModuleCat.ofHom a)).hom = _
      rw [← F.map_comp]
      symm
      exact IsLocalizedModule.map_apply S (H P p) (H K p) (f.hom.lcomp R N) a
    rw [← eq]
    intro a
    obtain ⟨b, hb⟩ := hloc ⟨p, hp⟩ (ModuleCat.ofHom a)
    exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩
  intro a
  obtain ⟨b, hb⟩ := hsur a.hom
  exact ⟨ModuleCat.ofHom b, ModuleCat.hom_ext hb⟩

/-- Vanishing of an individual positive ordinary Ext group can be checked at
all closed points. The source is finite over a Noetherian ring and the target
is arbitrary. -/
theorem subsingleton_ext_iff_localized_maximal {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M N : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    Subsingleton (Ext M N (n + 1)) ↔ ∀ p : MaximalSpectrum R,
      Subsingleton (Ext (M.localizedModule p.asIdeal.primeCompl) (N.localizedModule p.asIdeal.primeCompl) (n + 1)) := by
  refine ⟨fun h p => subsingleton_ext_localized _ M N n h, ?_⟩
  revert M
  refine Nat.strong_induction_on n ?_
  intro n ih M _ h
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let T := f.shortComplexKer
  have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
  have hP (S : Submonoid R) : Projective (T.map (ModuleCat.localizedModuleFunctor S)).X₂ := by
    have : IsLocalizedModule S (T.X₂.localizedModuleMkLinearMap S) := ModuleCat.localizedModule_isLocalizedModule _ _
    have : Module.Projective (Localization S) (T.X₂.localizedModule S) :=
      Module.projective_of_isLocalizedModule S (T.X₂.localizedModuleMkLinearMap S)
    exact (T.X₂.localizedModule S).projective_of_categoryTheory_projective
  cases n with
  | zero =>
    have : Module.FinitePresentation R T.X₁ := Module.finitePresentation_of_finite R T.X₁
    apply (ext_one_iff_extend N hT).2
    apply extend_of_localizing_maximal T.f
    intro p
    let F := ModuleCat.localizedModuleFunctor p.asIdeal.primeCompl
    have : Projective (T.map F).X₂ := hP _
    exact (ext_one_iff_extend _ (hT.map_of_exact F)).1 (h p)
  | succ n =>
    apply (ext_succ_iff_kernel N hT n).2
    apply ih n (by omega) T.X₁
    intro p
    let F := ModuleCat.localizedModuleFunctor p.asIdeal.primeCompl
    have : Projective (T.map F).X₂ := hP _
    exact (ext_succ_iff_kernel _ (hT.map_of_exact F) n).1 (h p)

/-- For a nonprojective finite M, an add(V)-resolution of one positive
syzygy yields a closed point and a degree in the prescribed interval where
Ext into V is nonzero. At that point the localized source is nonprojective. -/
theorem exists_localized_nontrivial_ext_in_syzygy_resolution_window {R : Type u} [CommRing R]
    [IsNoetherianRing R] {M K : ModuleCat.{u} R} [Module.Finite R M]
    (V : ModuleCat.{u} R) {s m : ℕ} (hK : IsFiniteFreeSyzygy M s K) (hs : 0 < s)
    (hres : (summandsOfFiniteSums V).hasFiniteResolutionOfLength m K)
    (hR : ∀ i, 0 < i → i ≤ s → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hnp : ¬ Module.Projective R M) :
    ∃ (j : ℕ) (p : MaximalSpectrum R), s ≤ j ∧ j ≤ s + m ∧
      ¬ Module.Projective (Localization.AtPrime p.asIdeal) (M.localizedModule p.asIdeal.primeCompl) ∧
      Nontrivial (Ext (M.localizedModule p.asIdeal.primeCompl) (V.localizedModule p.asIdeal.primeCompl) j) := by
  have failure := mt (projective_iff_ext_window_of_syzygy_resolution V hK hs hres hR).2 hnp
  push Not at failure
  obtain ⟨j, hj, hj', hnon⟩ := failure
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have localFailure := mt (subsingleton_ext_iff_localized_maximal M V n).2
    (not_subsingleton_iff_nontrivial.mpr hnon)
  push Not at localFailure
  obtain ⟨p, hp⟩ := localFailure
  refine ⟨n + 1, p, hj, hj', ?_, hp⟩
  intro hP
  let X := M.localizedModule p.asIdeal.primeCompl
  have : Projective X := X.projective_of_categoryTheory_projective
  exact (not_subsingleton_iff_nontrivial.mpr hp)
    (Ext.subsingleton_of_projective X (V.localizedModule p.asIdeal.primeCompl) n)

/-- If the ring socle is not contained in the square of the maximal ideal, a
nonprojective finite module has a second syzygy with the residue field as a summand.
Indeed, a socle element kills the first minimal syzygy. Its multiple of a basis
vector in the next cover survives modulo the radical of the second syzygy.
See Asgharzadeh, DeBellevue, Dey, Nasseh and Takahashi, Theorem A (iv) ⇒ (i),
[arXiv:2410.12227](https://arxiv.org/abs/2410.12227). -/
theorem exists_second_syzygy_with_residueField_retract {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (hsoc : ¬ Module.annihilator R (maximalIdeal R) ≤ maximalIdeal R ^ 2)
    (hnp : ¬ Module.Projective R M) :
    ∃ L : ModuleCat.{u} R, IsFiniteFreeSyzygy M 2 L ∧
      Nonempty (Retract (ModuleCat.of R (ResidueField R)) L) := by
  classical
  obtain ⟨x, hx, hx₂⟩ := IsConcreteLE.not_le_iff_exists.mp hsoc
  obtain ⟨n, f, hf, hmin⟩ := exists_cover_with_minimal_relations M
  let K := ModuleCat.of R (LinearMap.ker f)
  have hnK : ¬ Subsingleton K := by
    intro h
    have hinj := LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp h)
    exact hnp (Module.Projective.of_equiv' (LinearEquiv.ofBijective f ⟨hinj, hf⟩))
  have kills (a : R) (ha : a ∈ maximalIdeal R) : x * a = 0 :=
    congrArg Subtype.val (Module.mem_annihilator.mp hx (⟨a, ha⟩ : maximalIdeal R))
  have killsK (y : K) : x • y = 0 := by
    apply Subtype.ext
    funext i
    exact kills _ (hmin y i)
  obtain ⟨m, g, hg, hmin'⟩ := exists_cover_with_minimal_relations K
  have hj : Nonempty (Fin m) := by
    by_contra he
    let : IsEmpty (Fin m) := not_nonempty_iff.mp he
    exact hnK hg.subsingleton
  obtain ⟨j⟩ := hj
  let L := ModuleCat.of R (LinearMap.ker g)
  let v : Fin m → R := Pi.single j 1
  let y : L := ⟨x • v, by rw [LinearMap.mem_ker, g.map_smul, killsK]⟩
  refine ⟨L, .step (.step .zero f hf (Iso.refl _)) g hg (Iso.refl _), ?_⟩
  apply residueField_retract_of_socle_outside_radical L y
  · intro a ha
    apply Subtype.ext
    change a • x • v = 0
    rw [smul_smul, mul_comm a x, kills a ha, zero_smul]
  · let coord : L →ₗ[R] R := (LinearMap.proj j).comp (LinearMap.ker g).subtype
    have bound : maximalIdeal R • (⊤ : Submodule R L) ≤
        Submodule.comap coord (maximalIdeal R ^ 2 : Ideal R) := by
      apply Submodule.smul_le.mpr
      intro a ha z _
      exact (pow_two (maximalIdeal R)) ▸ Ideal.mul_mem_mul ha (hmin' z j)
    intro hy
    have hm : coord y ∈ maximalIdeal R ^ 2 := bound hy
    apply hx₂
    change x * v j ∈ maximalIdeal R ^ 2 at hm
    simpa [v] using hm

/-- One direction of dimension shifting into a syzygy of any target.
Vanishing against the ring is needed only strictly above the starting degree. -/
theorem IsFiniteFreeSyzygy.subsingleton_ext_target_shift {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K) (X : ModuleCat.{u} R) (p : ℕ)
    (hM : Subsingleton (Ext X M p))
    (hR : ∀ i, p < i → i ≤ p + d → Subsingleton (Ext X (ModuleCat.of R R) i)) :
    Subsingleton (Ext X K (p + d)) := by
  induction hK with
  | zero => exact hM
  | @step d n Y K prev f hf e ih =>
    apply (subsingleton_ext_iso_iff X e _).2
    have hY := ih fun i hi hj => hR i hi (by omega)
    have hF := subsingleton_ext_fin_power X (hR (p + d + 1) (by omega) (by omega)) n
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₁ X (LinearMap.shortExact_shortComplexKer hf)
      z (@Subsingleton.elim _ hF _ _) (rfl : (p + d) + 1 = _)
    rw [@Subsingleton.elim _ hY w 0, Ext.zero_comp]

/-- Vanishing against the ring in the degrees strictly above `p` up to `p+d`
shifts a single self-Ext vanishing to the target syzygy in degree `p+d`. -/
theorem IsFiniteFreeSyzygy.subsingleton_ext_of_self_ext {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M d K) (p : ℕ)
    (hM : Subsingleton (Ext M M p))
    (hR : ∀ i, p < i → i ≤ p + d → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Subsingleton (Ext M K (p + d)) :=
  hK.subsingleton_ext_target_shift M p hM hR

/-- Over a local ring with a socle element outside the square of its maximal
ideal, three Ext groups suffice to test projectivity in any positive degree. -/
theorem projective_iff_three_ext_of_socle_not_le_sq {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (hsoc : ¬ Module.annihilator R (maximalIdeal R) ≤ maximalIdeal R ^ 2) (n : ℕ) :
    Module.Projective R M ↔ Subsingleton (Ext M M (n + 1)) ∧
      Subsingleton (Ext M (ModuleCat.of R R) (n + 2)) ∧
      Subsingleton (Ext M (ModuleCat.of R R) (n + 3)) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨Ext.subsingleton_of_projective M M n, Ext.subsingleton_of_projective M _ (n + 1),
      Ext.subsingleton_of_projective M _ (n + 2)⟩
  · rintro ⟨hM, h₂, h₃⟩
    by_contra hnp
    obtain ⟨L, hL, ⟨s⟩⟩ := exists_second_syzygy_with_residueField_retract M hsoc hnp
    have h := hL.subsingleton_ext_of_self_ext (n + 1) hM fun i hi hj => by
      rcases (show i = n + 2 ∨ i = n + 3 by omega) with rfl | rfl
      · exact h₂
      · exact h₃
    have hd := (projectiveDimensionLE_iff_ext_residueField M (n + 2)).2
      (subsingleton_of_group_retract (s.map (extFunctorObj M (n + 3))) h)
    obtain ⟨x, hx, hx₂⟩ := IsConcreteLE.not_le_iff_exists.mp hsoc
    have hdepth (a : R) (ha : a ∈ maximalIdeal R) : ¬ IsSMulRegular R a := by
      intro hreg
      have hx0 : x * a = 0 :=
        congrArg Subtype.val (Module.mem_annihilator.mp hx (⟨a, ha⟩ : maximalIdeal R))
      have hax : a • x = a • (0 : R) := by simpa [mul_comm] using hx0
      exact hx₂ (hreg hax ▸ (maximalIdeal R ^ 2).zero_mem)
    let : Module.Free R M := free_of_depth_zero_of_finite_projectiveDimension hdepth M _ hd
    exact hnp inferInstance

/-- The commutative Auslander-Reiten conjecture holds over any Noetherian local
ring whose socle is not contained in the square of the maximal ideal. -/
theorem commutative_of_socle_not_le_maximalIdeal_sq {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hsoc : ¬ Module.annihilator R (maximalIdeal R) ≤
      maximalIdeal R ^ 2) (M : ModuleCat.{u} R) [Module.Finite R M] :
    CommutativeAuslanderReiten R M := by
  intro hMR hMM
  exact (projective_iff_three_ext_of_socle_not_le_sq M hsoc 0).2
    ⟨hMM 1 (by decide), hMR 2 (by decide), hMR 3 (by decide)⟩

/-- The global commutative conjecture is equivalent to a single residue-field Ext
vanishing for the indicated modules over complete depth-zero local rings. Both
syzygies and direct summands are taken after completion, in the same ring.
The socle outside the square of the maximal ideal was settled above. -/
theorem commutative_iff_complete_indecomposable_residueField :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [IsAdicComplete (maximalIdeal R) R], (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      Module.annihilator R (maximalIdeal R) ≤ maximalIdeal R ^ 2 →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M],
        FreeOnPuncturedSpectrum R M → Indecomposable M → ¬ Module.IsPrincipal R M →
        Module.annihilator R (maximalIdeal R) ≤ Module.annihilator R M →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.Dual R M)) d) →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.End R M)) d) →
        (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) →
        (∀ i > 0, Subsingleton (Ext M M i)) →
        ∃ n : ℕ, Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (n + 1))) := by
  constructor
  · intro H R _ _ _ _ _ _ M _ _ _ _ _ _ _ _ hR hM
    have := H R M hR hM
    have : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, Ext.subsingleton_of_projective M _ 0⟩
  · intro H
    apply commutative_iff_complete_depth_zero_punctured.2
    intro R _ _ _ _ hd M _ hpun
    by_cases hsoc : Module.annihilator R (maximalIdeal R) ≤ maximalIdeal R ^ 2
    · apply commutative_of_reflexive_punctured_test M hpun
      intro L _ _ hL
      apply commutative_of_indecomposable_punctured_test hd L hL
      intro X _ _ hX hind hnc hann hR hM
      by_contra hnp
      have hnf : ¬ Module.Free R X := fun _ => hnp inferInstance
      have hdual d h := hnf (free_of_depth_zero_reflexive_dual_finite_pd hd X d h)
      have hend d h := hnf (free_of_depth_zero_indecomposable_end_finite_pd hd X hind d h)
      obtain ⟨n, hk⟩ := H R hd hsoc X hX hind hnc hann hdual hend hR hM
      exact (not_subsingleton_iff_nontrivial.mpr (nontrivial_ext_residueField_of_nonfree X hR hnf n)) hk
    · exact commutative_of_socle_not_le_maximalIdeal_sq hsoc M

/-! ## Ordinary Ext tests from the December 2025 category theory survey -/

/-- For a finite module over a commutative Noetherian ring, one test module
detects every bound on projective dimension. Each prime quotient is a retract
of the product. This gives an ordinary Ext test motivated by far-away orthogonality
in Kostas, Psaroudakis and Vitória, §2.3 and §3.1
[arXiv:2512.18417v1](https://arxiv.org/html/2512.18417v1). -/
theorem projectiveDimensionLE_iff_ext_prime_quotient_product {R : Type u} [CommRing R]
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔
      Subsingleton (Ext M (ModuleCat.of R (∀ p : PrimeSpectrum R, R ⧸ p.asIdeal)) (d + 1)) := by
  classical
  constructor
  · intro h
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _
  · intro h
    apply (projectiveDimensionLE_iff_ext_prime_quotients M d).2
    intro p
    let t : Retract (ModuleCat.of R (R ⧸ p.asIdeal))
        (ModuleCat.of R (∀ q : PrimeSpectrum R, R ⧸ q.asIdeal)) :=
      ⟨ModuleCat.ofHom (LinearMap.single R (fun q : PrimeSpectrum R => R ⧸ q.asIdeal) p),
        ModuleCat.ofHom (LinearMap.proj p), by ext; simp⟩
    exact subsingleton_of_group_retract (t.map (extFunctorObj M (d + 1))) h

/-- Degree-zero modules and positive shifts in the far-away orthogonality
question. The bound on Ext may depend on its target. -/
theorem finite_pd_iff_eventual_ext_vanishing {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    (∃ d : ℕ, HasProjectiveDimensionLE M d) ↔
      ∀ N : ModuleCat.{u} R, ∃ b : ℕ, ∀ i > b, Subsingleton (Ext M N i) := by
  constructor
  · rintro ⟨d, hd⟩ N
    exact ⟨d, fun i hi => HasProjectiveDimensionLT.subsingleton M (d + 1) i hi N⟩
  · intro h
    obtain ⟨d, hd⟩ := h (ModuleCat.of R (∀ p : PrimeSpectrum R, R ⧸ p.asIdeal))
    exact ⟨d, (projectiveDimensionLE_iff_ext_prime_quotient_product M d).2 (hd _ (by omega))⟩

/-- Under positive Ext vanishing against the ring, one positive degree for the
product of prime quotients tests projectivity over the original ring. -/
theorem projective_iff_exists_ext_prime_quotient_product {R : Type u} [CommRing R]
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Projective R M ↔ ∃ d : ℕ,
      Subsingleton (Ext M (ModuleCat.of R (∀ p : PrimeSpectrum R, R ⧸ p.asIdeal)) (d + 1)) := by
  constructor
  · intro h
    have : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, Ext.subsingleton_of_projective M _ 0⟩
  · rintro ⟨d, h⟩
    exact (projective_iff_ext_vanishing_of_projectiveDimensionLE M d
      ((projectiveDimensionLE_iff_ext_prime_quotient_product M d).2 h)).2 fun i hi _ => hR i hi

/-- Residue-field Ext vanishing is preserved and reflected degree by degree
when the maximal ideal extends to the maximal ideal of a faithfully flat algebra.
Maillard and Šťovíček, §1.1 and §3.4, study completion in tensor-triangulated
categories [arXiv:2512.04818v1](https://arxiv.org/html/2512.04818v1).
Here the comparison is for ordinary Ext of finite-source modules. -/
theorem subsingleton_ext_residueField_baseChange_iff {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (S : Type u) [CommRing S] [IsLocalRing S]
    [Algebra R S] [Module.FaithfullyFlat R S]
    (hm : maximalIdeal S = (maximalIdeal R).map (algebraMap R S))
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    Subsingleton (Ext (ModuleCat.of S (S ⊗[R] M)) (ModuleCat.of S (ResidueField S)) (d + 1)) ↔
      Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (d + 1)) := by
  let e : ResidueField S ≃ₗ[S] S ⊗[R] ResidueField R :=
    (Submodule.quotEquivOfEq _ _ hm).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (maximalIdeal R)).toLinearEquiv
  exact (subsingleton_ext_iso_iff _ e.toModuleIso _).trans
    (subsingleton_ext_baseChange_iff S M (ModuleCat.of R (ResidueField R)) d)

/-- A single residue-field Ext over the completion tests a specified bound on
the projective dimension of the original finite module. -/
theorem projectiveDimensionLE_iff_completed_ext_residueField {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    let S := AdicCompletion (maximalIdeal R) R
    HasProjectiveDimensionLE M d ↔
      Subsingleton (Ext (ModuleCat.of S (S ⊗[R] M)) (ModuleCat.of S (ResidueField S)) (d + 1)) := by
  let S := AdicCompletion (maximalIdeal R) R
  let : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact (projectiveDimensionLE_iff_ext_residueField M d).trans
    (subsingleton_ext_residueField_baseChange_iff S AdicCompletion.maximalIdeal_eq_map M d).symm

/-- Over a local ring the Bass evaluation at the ring itself detects freeness
of a finite indecomposable module. Compare the evaluation map in condition (b3)
of Becerril and Pérez, §1 [arXiv:2512.20764v1](https://arxiv.org/html/2512.20764v1).
The following test only uses surjectivity of this map. -/
theorem free_iff_surjective_contractRight_of_indecomposable {R : Type u} [CommRing R]
    [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M] (hind : Indecomposable M) :
    Module.Free R M ↔ Function.Surjective (contractRight R M) := by
  classical
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp fun h =>
    hind.1 (ModuleCat.isZero_iff_subsingleton.mpr h)
  constructor
  · intro hf
    let b := Module.Free.chooseBasis R M
    let i := b.index_nonempty.some
    intro r
    refine ⟨(r • b i) ⊗ₜ[R] (b.coord i), ?_⟩
    simp
  · intro he
    by_contra hnf
    have hnp : ¬ Module.Projective R M := fun _ => hnf Module.free_of_flat_of_isLocalRing
    have inside (z : M ⊗[R] Module.Dual R M) : contractRight R M z ∈ maximalIdeal R := by
      induction z using TensorProduct.inductionOn with
      | tmul x f =>
        by_contra h
        have hf := LinearMap.range_eq_top.mp <| Ideal.eq_top_of_isUnit_mem f.range
          ⟨x, rfl⟩ (notMem_maximalIdeal.mp h)
        exact not_subsingleton R (subsingleton_of_projective_quotient_of_indecomposable M hind hnp f hf)
      | add z w hz hw => simpa only [map_add] using (maximalIdeal R).add_mem hz hw
    obtain ⟨z, hz⟩ := he 1
    have h1 : (1 : R) ∈ maximalIdeal R := by simpa only [hz] using inside z
    exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- A nonzero proper quotient of a Noetherian local ring has nonzero ordinary
first Ext with the residue field, whereas the quotient is free over itself.
This is an obstruction to the Ext comparison of Caputi and Vaccarino, Lemma 4.4
and Definition 4.11 [arXiv:2512.15835v1](https://arxiv.org/html/2512.15835v1). -/
theorem nontrivial_ext_one_quotient_residueField {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hne : I ≠ ⊥) (hp : I ≠ ⊤) :
    Nontrivial (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (ResidueField R)) 1) := by
  have : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hp
  apply not_subsingleton_iff_nontrivial.mp
  intro hz
  let : Module.Free R (R ⧸ I) := free_of_ext_one_residueField _ hz
  exact hne (Ideal.annihilator_quotient.symm.trans (Module.annihilator_eq_bot.mpr inferInstance))

/-- At depth zero a nonzero annihilator forces nonvanishing against the residue
field in every positive degree for a nonzero finite module, with no Ext hypotheses. -/
theorem nontrivial_ext_residueField_of_depth_zero_annihilator {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hd : ∀ a ∈ maximalIdeal R, ¬ IsSMulRegular R a)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    (hann : Module.annihilator R M ≠ ⊥) (d : ℕ) :
    Nontrivial (Ext M (ModuleCat.of R (ResidueField R)) (d + 1)) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro hk
  let : Module.Free R M := free_of_depth_zero_of_finite_projectiveDimension hd M d
    ((projectiveDimensionLE_iff_ext_residueField M d).2 hk)
  exact hann (Module.annihilator_eq_bot.mpr inferInstance)

/-- For a rigid finite module with nonzero socle, nonfreeness produces a
nonzero square-zero endomorphism factoring through the residue field. In
particular the module cannot be a brick. The maps and their zero composite
are explicit, even when the module has infinite length. Compare the brick and
monobrick conditions in Mei, Wang and Wei, §2 and Definition 3.1
[arXiv:2512.11211v1](https://arxiv.org/html/2512.11211v1). -/
theorem exists_square_zero_endomorphism_factoring_residueField {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (x : M) (hx : x ≠ 0) (hs : ∀ a ∈ maximalIdeal R, a • x = 0)
    (hrigid : Subsingleton (Ext M M 1)) (hnf : ¬ Module.Free R M) :
    ∃ (q : M →ₗ[R] ResidueField R) (s : ResidueField R →ₗ[R] M),
      q.comp s = 0 ∧ s.comp q ≠ 0 ∧ (s.comp q) ^ 2 = 0 := by
  classical
  let k := ResidueField R
  let t := TensorProduct.mk R k M 1
  have : Nontrivial M := nontrivial_of_ne _ _ hx
  have hxrad : x ∈ maximalIdeal R • (⊤ : Submodule R M) := by
    by_contra hout
    have : HasProjectiveDimensionLE M 0 :=
      (projectiveDimensionLE_iff_self_ext_of_socle_outside_radical M x hs hout 0).2 hrigid
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).2 this
    let : Module.Projective R M := M.projective_of_module_projective
    exact hnf Module.free_of_flat_of_isLocalRing
  have ker_t : LinearMap.ker t = maximalIdeal R • (⊤ : Submodule R M) :=
    LinearMap.ker_tensorProductMk M
  have hproper := Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (M := M) (maximalIdeal_le_jacobson (Module.annihilator R M))
  obtain ⟨v, hv⟩ := SetLike.exists_notMem_of_ne_top _ hproper.symm
  have htv : t v ≠ 0 := fun h => hv (ker_t ▸ (show v ∈ LinearMap.ker t from h))
  let : Module.Free k (k ⊗[R] M) := Module.Free.of_divisionRing k _
  let : Module.Projective k (k ⊗[R] M) := Module.Projective.of_free
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k htv
  let q := (φ.restrictScalars R).comp t
  let s : k →ₗ[R] M := (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R M x) hs
  have hs1 : s 1 = x := by change (1 : R) • x = x; exact one_smul _ _
  have hqs : q.comp s = 0 := by
    ext z
    obtain ⟨a, rfl⟩ := (maximalIdeal R).mkQ_surjective z
    change q (a • x) = 0
    rw [q.map_smul]
    have htx : x ∈ LinearMap.ker t := ker_t.ge hxrad
    simp [q, show t x = 0 from htx]
  refine ⟨q, s, hqs, ?_, ?_⟩
  · intro he
    have h := LinearMap.congr_fun he v
    change s (φ (t v)) = 0 at h
    exact hx (by simpa [hφ, hs1] using h)
  · ext y
    change s ((q.comp s) (q y)) = 0
    simp [hqs]

/-- With nonzero annihilator, the reduced local problem is to force a
positive self-extension under ring-Ext vanishing. -/
theorem commutative_iff_exists_self_ext_of_nonzero_annihilator {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    (hann : Module.annihilator R M ≠ ⊥)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) :
    CommutativeAuslanderReiten R M ↔ ∃ n : ℕ, Nontrivial (Ext M M (n + 1)) := by
  constructor
  · intro h
    by_contra! hno
    have : Module.Projective R M := h hR fun i hi => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      exact hno n
    let : Module.Free R M := Module.free_of_flat_of_isLocalRing
    exact hann (Module.annihilator_eq_bot.mpr inferInstance)
  · rintro ⟨n, hn⟩ _ hM
    exact ((not_subsingleton_iff_nontrivial.mpr hn) (hM _ (by omega))).elim

/-- The subgroup of degree-n extensions generated by Yoneda products with a
positive self-extension of the source as first factor. Compare the finite generation condition
in Solberg, Vashaw and Witherspoon, §5.6,
[arXiv:2511.10531v2](https://arxiv.org/html/2511.10531v2). -/
noncomputable def positiveYonedaProducts {R : Type u} [CommRing R] (M N : ModuleCat.{u} R) (n : ℕ) :
    AddSubgroup (Ext M N n) :=
  AddSubgroup.closure {z | ∃ (p q : ℕ) (_ : 0 < p) (h : p + q = n)
    (a : Ext M M p) (b : Ext M N q), a.comp b h = z}

/-- A single degree of generation by positive Yoneda products into the residue
field gives a finite self-Ext test. No Hochschild or Hopf algebra structure is required. -/
theorem projective_iff_self_ext_of_yoneda_generation {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ)
    (hgen : positiveYonedaProducts M (ModuleCat.of R (ResidueField R)) (d + 1) = ⊤)
    (hR : ∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Projective R M ↔ ∀ i, 0 < i → i ≤ d + 1 → Subsingleton (Ext M M i) := by
  constructor
  · intro hp i hi _
    have : Projective M := M.projective_of_categoryTheory_projective
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact Ext.subsingleton_of_projective M M j
  · intro hM
    apply (projective_iff_ext_vanishing_of_projectiveDimensionLE M d
      ((projectiveDimensionLE_iff_ext_residueField M d).2 ?_)).2 hR
    apply subsingleton_of_forall_eq 0
    intro z
    have hz : z ∈ positiveYonedaProducts M (ModuleCat.of R (ResidueField R)) (d + 1) := by
      rw [hgen]; exact AddSubgroup.mem_top z
    apply (show positiveYonedaProducts M (ModuleCat.of R (ResidueField R)) (d + 1) ≤ ⊥ from ?_) hz
    apply (AddSubgroup.closure_le (K := ⊥)).2
    rintro _ ⟨p, q, hp, h, a, b, rfl⟩
    have := hM p hp (by omega)
    rw [Subsingleton.elim a 0, Ext.zero_comp]
    exact zero_mem _

/-- A local counterexample must have classes outside the subgroup generated by
positive self-extensions in every positive degree against the residue field. -/
theorem exists_ext_outside_positiveYonedaProducts_of_counterexample {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (hnp : ¬ Module.Projective R M)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) (d : ℕ) :
    ∃ z : Ext M (ModuleCat.of R (ResidueField R)) (d + 1),
      z ∉ positiveYonedaProducts M (ModuleCat.of R (ResidueField R)) (d + 1) := by
  by_contra! hall
  have hg := eq_top_iff.mpr (show ⊤ ≤ positiveYonedaProducts M
    (ModuleCat.of R (ResidueField R)) (d + 1) from fun z _ => hall z)
  exact hnp ((projective_iff_self_ext_of_yoneda_generation M d hg (fun i hi _ => hR i hi)).2
    fun i hi _ => hM i hi)

/-- Apply the ordinary exact version of the resolution of Definition 2.19
in He, Shi and Li [arXiv:2511.07039v2](https://arxiv.org/html/2511.07039v2).
Terms may be built from V by extensions and summands. Only the length of
the resolution contributes to the Ext window. -/
theorem projective_iff_ext_window_of_extension_closure_resolution {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} (V : ModuleCat.{u} R) {s m : ℕ}
    (hK : IsFiniteFreeSyzygy M s K) (hs : 0 < s)
    (hres : ObjectProperty.hasFiniteResolutionOfLength (InAddExtensionClosure V) m K)
    (hR : ∀ i, 0 < i → i ≤ s → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Projective R M ↔ ∀ j, s ≤ j → j ≤ s + m → Subsingleton (Ext M V j) := by
  constructor
  · intro hp j hj _
    have : Projective M := M.projective_of_categoryTheory_projective
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact Ext.subsingleton_of_projective M V n
  · intro h
    apply (hK.ext_top_iff_projective hs hR).1
    exact subsingleton_ext_of_resolution_length M hres s fun _ hY j hj hj' =>
      hY.subsingleton_ext M j (h j hj hj')

/-- For a nonprojective module satisfying both ARC vanishings, no positive
syzygy has a finite resolution by extensions and summands of finite sums of
R ⊕ M. This obstruction applies independently of the syzygy and resolution lengths. -/
theorem no_extension_closure_resolution_of_counterexample {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {s : ℕ} (hK : IsFiniteFreeSyzygy M s K) (hs : 0 < s)
    (hnp : ¬ Module.Projective R M)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) (m : ℕ) :
    ¬ ObjectProperty.hasFiniteResolutionOfLength (InAddExtensionClosure (ModuleCat.of R R ⊞ M)) m K := by
  intro hres
  apply hnp
  apply (projective_iff_ext_window_of_extension_closure_resolution _ hK hs hres
    (fun i hi _ => hR i hi)).2
  intro j hj _
  have := hR j (by omega)
  have := hM j (by omega)
  exact Ext.addEquivBiprod.injective.subsingleton

/-- A counterexample over a local ring has pairwise nonisomorphic
indecomposable nonprojective summands along any sequence of finite syzygies.
The syzygy viewpoint comes from Chen, §§4–5
[arXiv:2511.15387v1](https://arxiv.org/html/2511.15387v1). The proof uses
ordinary Ext in the module category. -/
theorem exists_pairwise_nonisomorphic_syzygy_summands_of_counterexample
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i))
    (K : ℕ → ModuleCat.{u} R) (hfin : ∀ n, Module.Finite R (K n))
    (hK : ∀ n, IsFiniteFreeSyzygy M n (K n)) :
    ∃ P : ℕ → ModuleCat.{u} R,
      (∀ n, Nonempty (Retract (P n) (K n)) ∧ Indecomposable (P n) ∧ ¬ Module.Projective R (P n)) ∧
      Pairwise (fun a b => IsEmpty (P a ≅ P b)) := by
  classical
  have hnpK (n : ℕ) : ¬ Module.Projective R (K n) := by
    intro hp
    have : Projective (K n) := (K n).projective_of_categoryTheory_projective
    let k := ModuleCat.of R (ResidueField R)
    have hk := ((hK n).ext_source_shift_iff k 0).2 (Ext.subsingleton_of_projective (K n) k 0)
    have hd := (projectiveDimensionLE_iff_ext_residueField M n).2 hk
    exact hnp ((projective_iff_ext_vanishing_of_projectiveDimensionLE M n hd).2 fun i hi _ => hR i hi)
  choose P r hind hnpP using fun n => exists_indecomposable_nonprojective_retract (K n) (hnpK n)
  refine ⟨P, fun n => ⟨r n, hind n, hnpP n⟩, ?_⟩
  have ordered (a b : ℕ) (hab : a < b) (e : P a ≅ P b) : False := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    have nonzero := nontrivial_self_ext_of_common_syzygy_summand (hK a) (hK (j+1)) hab
      (r a).some ((Retract.ofIso e).trans (r (j+1)).some) (hnpP a) (fun i hi _ => hR i (by omega))
    exact (not_subsingleton_iff_nontrivial.mpr nonzero) (hM _ (by omega))
  intro a b hab
  exact ⟨fun e => (lt_or_gt_of_ne hab).elim (fun h => ordered a b h e) (fun h => ordered b a h e.symm)⟩

/-- Cut a cyclic factorization of a regular scalar at any two vertices.
The reduced cokernel of the arc between them is projective exactly when
its second ordinary self-Ext vanishes. This specializes Definition 2.1 of
Zhang and Zhou [arXiv:2511.21379v1](https://arxiv.org/html/2511.21379v1)
to free modules and the identity twist. The closing edge goes from last to zero. -/
theorem projective_iff_self_ext_two_of_cyclic_factorization {R : Type u} [CommRing R]
    (x : R) (hx : IsRegular x) {n : ℕ} (D : Fin (n + 1) ⥤ ModuleCat.{u} R)
    (close : D.obj (Fin.last n) ⟶ D.obj 0)
    (cycle : ∀ i, D.map (homOfLE (Fin.le_last i)) ≫ close ≫
      D.map (homOfLE (Fin.zero_le i)) = x • 𝟙 (D.obj i))
    {i j : Fin (n + 1)} (hij : i ≤ j) [Module.Free R (D.obj i)] [Module.Free R (D.obj j)] :
    let A := R ⧸ Ideal.span {x}
    let f := (D.map (homOfLE hij)).hom
    let M := ModuleCat.of A (QuotSMulTop x (D.obj j) ⧸ LinearMap.range (quotientScalarMap x f))
    Module.Projective A M ↔ Subsingleton (Ext M M 2) := by
  let f := D.map (homOfLE hij)
  let g := D.map (homOfLE (Fin.le_last j)) ≫ close ≫ D.map (homOfLE (Fin.zero_le i))
  have fg : f ≫ g = x • 𝟙 (D.obj i) := by
    dsimp only [f, g]
    rw [← Category.assoc, ← D.map_comp]
    exact cycle i
  have gf : g ≫ f = x • 𝟙 (D.obj j) := by
    dsimp only [f, g]
    simp only [Category.assoc, ← D.map_comp]
    exact cycle j
  exact projective_iff_self_ext_two_of_matrix_factorization x f.hom g.hom
    (congrArg ModuleCat.Hom.hom gf) (congrArg ModuleCat.Hom.hom fg) hx

/-! ## Quotients and syzygy tests from the October 2025 category theory survey -/

/-- Degree one against the conormal module detects idempotence of the ideal.
This gives a single test target for the Ext comparison in Orozco Gutiérrez and
Santiago Vargas, Definition 3.3 and Proposition 3.4
[arXiv:2510.09855v1](https://arxiv.org/html/2510.09855v1). -/
theorem ext_one_conormal_iff_idempotent {R : Type u} [CommRing R] (I : Ideal R) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R I.Cotangent) 1) ↔
      IsIdempotentElem I := by
  let T := ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ
    (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T (LinearMap.exact_subtype_mkQ I)
    I.injective_subtype I.mkQ_surjective
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (ext_one_iff_extend (ModuleCat.of R I.Cotangent) hT).1 h
      (ModuleCat.ofHom I.toCotangent)
    apply I.cotangent_subsingleton_iff.mp
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨a, rfl⟩ := I.toCotangent_surjective z
    calc
      I.toCotangent a = g.hom (a : R) := (ConcreteCategory.congr_hom hg a).symm
      _ = (a : R) • g.hom 1 := by simpa only [smul_eq_mul, mul_one] using g.hom.map_smul (a : R) 1
      _ = 0 := Ideal.Cotangent.smul_eq_zero_of_mem a.property _
  · intro h
    have := I.cotangent_subsingleton_iff.mpr h
    apply (ext_one_iff_extend (ModuleCat.of R I.Cotangent) hT).2
    intro f
    exact ⟨0, ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- For a finitely generated ideal, comparison for every pair of quotient
modules in every degree is equivalent to vanishing of the single conormal Ext. -/
theorem quotient_ext_comparison_iff_conormal {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) :
    (∀ (X Y : ModuleCat.{u} (R ⧸ I)) (n : ℕ),
      Function.Bijective ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).mapExtAddHom X Y n)) ↔
    Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R I.Cotangent) 1) := by
  constructor
  · intro h
    let S := R ⧸ I
    let X := ModuleCat.of S S
    let Y := ModuleCat.of S I.Cotangent
    have := Ext.subsingleton_of_projective X Y 0
    exact (h X Y 1).surjective.subsingleton
  · intro h X Y n
    let : I.Pure := Ideal.Pure.of_isIdempotentElem hI ((ext_one_conormal_iff_idempotent I).1 h)
    let : Algebra.IsEpi R (R ⧸ I) :=
      Algebra.isEpi_of_surjective_algebraMap R (R ⧸ I) Ideal.Quotient.mk_surjective
    exact restrictScalars_bijective_ext_of_flat_epi X Y n

/-- Every proper nonzero finitely generated ideal in a local ring obstructs
full Ext comparison, with its conormal module as an explicit target. -/
theorem nontrivial_ext_one_quotient_conormal {R : Type u} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I.FG) (hne : I ≠ ⊥) (hp : I ≠ ⊤) :
    Nontrivial (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R I.Cotangent) 1) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  have : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hp
  have : Module.Flat R (R ⧸ I) :=
    Ideal.Pure.of_isIdempotentElem hI ((ext_one_conormal_iff_idempotent I).1 h)
  have : Module.Free R (R ⧸ I) := Module.free_of_flat_of_isLocalRing
  exact hne (Ideal.annihilator_quotient.symm.trans (Module.annihilator_eq_bot.mpr inferInstance))

/-- For a chosen finite free syzygy K of M there is one extension class whose
Yoneda product surjects onto all Ext groups in degrees starting at its length.
This uses the module form of the syzygy sequences in Nason, Lemma 2.3
[arXiv:2510.15230v2](https://arxiv.org/html/2510.15230v2). In the lowest
degree the class represents the Hom presentation underlying the defect of
an exact sequence in Zhou, Definition 4.10
[arXiv:2510.06626v1](https://arxiv.org/html/2510.06626v1). -/
theorem IsFiniteFreeSyzygy.exists_universal_ext {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {s : ℕ} (hK : IsFiniteFreeSyzygy M s K) :
    ∃ δ : Ext M K s, ∀ (N : ModuleCat.{u} R) (q : ℕ) {j : ℕ} (h : s + q = j) (z : Ext M N j),
      ∃ y : Ext K N q, δ.comp y h = z := by
  induction hK with
  | zero =>
    refine ⟨Ext.mk₀ (𝟙 M), ?_⟩
    intro N q j h z
    obtain rfl : j = q := by omega
    exact ⟨z, Ext.mk₀_id_comp z⟩
  | @step s n Y K prev f hf e ih =>
    obtain ⟨δ, hδ⟩ := ih
    let S := LinearMap.shortExact_shortComplexKer hf
    let β := S.extClass.comp (Ext.mk₀ e.inv) (add_zero 1)
    refine ⟨δ.comp β rfl, ?_⟩
    intro N q j hj z
    obtain ⟨v, hv⟩ := hδ N (1 + q) (by omega : s + (1 + q) = j) z
    have : Subsingleton (Ext f.shortComplexKer.X₂ N (1 + q)) := by
      rw [Nat.add_comm 1 q]
      exact Ext.subsingleton_of_projective _ _ _
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ S N v (Subsingleton.elim _ _) rfl
    refine ⟨(Ext.mk₀ e.hom).comp w (zero_add q), ?_⟩
    have hβ : β.comp ((Ext.mk₀ e.hom).comp w (zero_add q)) rfl = v := by
      rw [← hw]
      dsimp only [β]
      simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc,
        Iso.inv_hom_id, Ext.mk₀_id_comp]
    rw [Ext.comp_assoc _ _ _ rfl rfl (by omega), hβ]
    exact hv

/-- Vanishing into a single positive syzygy in its own degree detects a bound
on projective dimension, without any Ext vanishing against the ring. -/
theorem IsFiniteFreeSyzygy.projectiveDimensionLE_iff_ext {R : Type u} [CommRing R]
    {M K : ModuleCat.{u} R} {d : ℕ} (hK : IsFiniteFreeSyzygy M (d + 1) K) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M K (d + 1)) := by
  constructor
  · intro h
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) _ le_rfl K
  · intro h
    obtain ⟨δ, universal⟩ := hK.exists_universal_ext
    apply HasProjectiveDimensionLT.mk
    intro i hi N z
    obtain ⟨y, rfl⟩ := universal N (i - (d + 1)) (by omega : d + 1 + (i - (d + 1)) = i) z
    rw [Subsingleton.elim δ 0, Ext.zero_comp]

/-- Under ring-Ext vanishing a nonprojective finite local module has, at every
positive syzygy, a map to the residue field which cannot factor through any
target V for which the Ext group in that degree vanishes. -/
theorem exists_syzygy_map_to_residueField_not_factoring {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {M K : ModuleCat.{u} R} [Module.Finite R M] {d : ℕ}
    (hK : IsFiniteFreeSyzygy M (d + 1) K) (hnp : ¬ Module.Projective R M)
    (hR : ∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    ∃ f : K ⟶ ModuleCat.of R (ResidueField R), ∀ (V : ModuleCat.{u} R),
      Subsingleton (Ext M V (d + 1)) → ∀ (a : K ⟶ V) (b : V ⟶ ModuleCat.of R (ResidueField R)),
        a ≫ b ≠ f := by
  let k := ModuleCat.of R (ResidueField R)
  have hn : ¬ Subsingleton (Ext M k (d + 1)) := fun h =>
    hnp ((projective_iff_ext_vanishing_of_projectiveDimensionLE M d
      ((projectiveDimensionLE_iff_ext_residueField M d).2 h)).2 hR)
  have := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨z, hz⟩ := exists_ne (0 : Ext M k (d + 1))
  obtain ⟨δ, universal⟩ := hK.exists_universal_ext
  obtain ⟨v, hv⟩ := universal k 0 (add_zero _) z
  refine ⟨Ext.homEquiv₀ v, ?_⟩
  intro V hV a b hf
  apply hz
  rw [← hv, ← Ext.mk₀_homEquiv₀_apply v, ← hf, ← Ext.mk₀_comp_mk₀]
  rw [← Ext.comp_assoc_of_second_deg_zero δ (Ext.mk₀ a) (Ext.mk₀ b) (add_zero _),
    Subsingleton.elim (δ.comp (Ext.mk₀ a) (add_zero _)) 0, Ext.zero_comp]

/-- If both ARC vanishings hold for a local counterexample, each positive
syzygy has a map to the residue field that cannot factor through any module
built from R and M by finite sums, summands and extensions. -/
theorem exists_syzygy_map_outside_arc_extension_closure {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {M K : ModuleCat.{u} R} [Module.Finite R M] {d : ℕ}
    (hK : IsFiniteFreeSyzygy M (d + 1) K) (hnp : ¬ Module.Projective R M)
    (hR : ∀ i, 0 < i → i ≤ d + 1 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : Subsingleton (Ext M M (d + 1))) :
    ∃ f : K ⟶ ModuleCat.of R (ResidueField R), ∀ (V : ModuleCat.{u} R),
      InAddExtensionClosure (ModuleCat.of R R ⊞ M) V →
      ∀ (a : K ⟶ V) (b : V ⟶ ModuleCat.of R (ResidueField R)), a ≫ b ≠ f := by
  obtain ⟨f, hf⟩ := exists_syzygy_map_to_residueField_not_factoring hK hnp
    (fun i hi hj => hR i hi (by omega))
  have := hR (d + 1) (by omega) le_rfl
  exact ⟨f, fun V hV => hf V (hV.subsingleton_ext M _ Ext.addEquivBiprod.injective.subsingleton)⟩

/-- Lift maps from a d-th syzygy through an injective presentation
of the residue field to detect projective dimension at most d. The injective
hull of the residue field is the example in Peirce and Williamson, Example 6.8
[arXiv:2510.24415v2](https://arxiv.org/html/2510.24415v2). -/
theorem projectiveDimensionLE_iff_lift_from_syzygy_to_injective_quotient {R : Type u}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M K : ModuleCat.{u} R}
    [Module.Finite R M] {d : ℕ} (hK : IsFiniteFreeSyzygy M d K)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Injective T.X₂]
    (e : ModuleCat.of R (ResidueField R) ≅ T.X₁) :
    HasProjectiveDimensionLE M d ↔ ∀ f : K ⟶ T.X₃, ∃ g : K ⟶ T.X₂, g ≫ T.g = f := by
  rw [projectiveDimensionLE_iff_ext_residueField M d, hK.ext_source_shift_iff _ 0]
  have equiv := ((forget AddCommGrpCat).mapIso ((extFunctorObj K 1).mapIso e)).toEquiv
  refine (show Subsingleton (Ext K (ModuleCat.of R (ResidueField R)) 1) ↔
    Subsingleton (Ext K T.X₁ 1) from equiv.subsingleton_congr).trans ?_
  constructor
  · intro h f
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ K hT (Ext.mk₀ f) (zero_add 1) (Subsingleton.elim _ _)
    refine ⟨Ext.homEquiv₀ x, (Ext.mk₀_bijective _ _).injective ?_⟩
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hx
  · intro lift
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₁ K hT z (Ext.eq_zero_of_injective _) (zero_add 1)
    obtain ⟨g, hg⟩ := lift (Ext.homEquiv₀ v)
    rw [← hv]
    change v.comp hT.extClass _ = 0
    rw [← Ext.mk₀_homEquiv₀_apply v, ← hg, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hT.comp_extClass, Ext.comp_zero]

/-- Embedding the residue field as a socle ideal (x) makes the quotient R/(x)
an explicit target for the projective dimension test. The two adjacent
ring-Ext vanishings suffice to shift along the resulting short exact sequence.
Compare the residue-field embeddings in Peirce–Williamson, Example 6.8, and
the exact sequences in Nason, Lemma 2.3. -/
theorem projectiveDimensionLE_iff_ext_socle_quotient {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (x : R) (hx : x ≠ 0) (hs : ∀ a ∈ maximalIdeal R, a * x = 0) (i : ℕ)
    (h₀ : Subsingleton (Ext M (ModuleCat.of R R) i))
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) (i + 1))) :
    HasProjectiveDimensionLE M i ↔ Subsingleton (Ext M (ModuleCat.of R (R ⧸ Ideal.span {x})) i) := by
  let k := ResidueField R
  let I : Ideal R := Ideal.span {x}
  let j : k →ₗ[R] R := (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R R x) hs
  have : IsSimpleModule R k :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R))
  have hj : Function.Injective j := LinearMap.injective_of_ne_zero fun hz => hx (by
    have h := DFunLike.congr_fun hz ((maximalIdeal R).mkQ 1)
    change 1 * x = 0 at h
    simpa only [one_mul] using h)
  have he : Function.Exact j I.mkQ := by
    intro y
    change Ideal.Quotient.mk I y = 0 ↔ ∃ a, j a = y
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(maximalIdeal R).mkQ a, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨a, rfl⟩ := (maximalIdeal R).mkQ_surjective v
      exact ⟨a, rfl⟩
  let T := ModuleCat.shortComplexOfCompEqZero j I.mkQ he.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T he hj I.mkQ_surjective
  exact (projectiveDimensionLE_iff_ext_residueField M i).trans
    (subsingleton_ext_iff_of_shortExact_target M hT i h₀ h₁)

/-- If the socle quotient can be built from R and M using extensions and
summands of finite sums, a single positive self-Ext degree tests projectivity. -/
theorem projective_iff_self_ext_of_socle_quotient_in_extension_closure {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (x : R) (hx : x ≠ 0) (hs : ∀ a ∈ maximalIdeal R, a * x = 0)
    (hQ : InAddExtensionClosure (ModuleCat.of R R ⊞ M) (ModuleCat.of R (R ⧸ Ideal.span {x})))
    (d : ℕ) (hR : ∀ i, 0 < i → i ≤ d + 2 → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Projective R M ↔ Subsingleton (Ext M M (d + 1)) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M M d
  · intro hM
    have hr := hR (d + 1) (by omega) (by omega)
    have hq := hQ.subsingleton_ext M (d + 1) (Ext.addEquivBiprod.injective.subsingleton)
    have hd := (projectiveDimensionLE_iff_ext_socle_quotient M x hx hs (d + 1) hr
      (hR (d + 2) (by omega) le_rfl)).2 hq
    exact (projective_iff_ext_vanishing_of_projectiveDimensionLE M (d + 1) hd).2
      fun i hi hj => hR i hi (by omega)

section

variable {R : Type u} [CommRing R]

private abbrev incomingBoundary (S : ShortComplex (ModuleCat.{u} R)) :=
  ModuleCat.of R S.f.hom.range

private abbrev outgoingBoundary (S : ShortComplex (ModuleCat.{u} R)) :=
  ModuleCat.of R S.g.hom.range

private abbrev cyclesModule (S : ShortComplex (ModuleCat.{u} R)) :=
  ModuleCat.of R S.g.hom.ker

private def boundaryInCycles (S : ShortComplex (ModuleCat.{u} R)) :
    incomingBoundary S →ₗ[R] cyclesModule S :=
  S.f.hom.range.subtype.codRestrict S.g.hom.ker (by
    rintro ⟨_, v, rfl⟩
    exact S.moduleCat_zero_apply v)

private theorem cycles_sequences (S : ShortComplex (ModuleCat.{u} R)) :
    ∃ (b : incomingBoundary S ⟶ cyclesModule S) (q : cyclesModule S ⟶ S.homology)
      (f : cyclesModule S ⟶ S.X₂) (g : S.X₂ ⟶ outgoingBoundary S)
      (hbq : b ≫ q = 0) (hfg : f ≫ g = 0),
      (ShortComplex.mk b q hbq).ShortExact ∧ (ShortComplex.mk f g hfg).ShortExact := by
  let b := boundaryInCycles S
  let q := S.moduleCatToCycles.range.mkQ
  have h : Function.Exact b q := by
    intro y
    change S.moduleCatToCycles.range.mkQ y = 0 ↔ ∃ x, b x = y
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨v, hv⟩ => ⟨S.f.hom.rangeRestrict v, hv⟩, by
      rintro ⟨⟨_, v, rfl⟩, hv⟩
      exact ⟨v, hv⟩⟩
  let T := ModuleCat.shortComplexOfCompEqZero b q h.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T h (fun x y hxy => Subtype.ext (congrArg (fun z : S.g.hom.ker => (z : S.X₂)) hxy))
    S.moduleCatToCycles.range.mkQ_surjective
  let e := S.moduleCatHomologyIso
  let f := S.g.hom.ker.subtype
  let g := S.g.hom.rangeRestrict
  have h' : Function.Exact f g := by
    intro y
    change g y = 0 ↔ ∃ z, f z = y
    exact ⟨fun hy => ⟨⟨y, congrArg Subtype.val hy⟩, rfl⟩, by
      rintro ⟨z, rfl⟩
      exact Subtype.ext z.property⟩
  let U := ModuleCat.shortComplexOfCompEqZero f g h'.linearMap_comp_eq_zero
  have hU := ModuleCat.shortComplex_shortExact U h' S.g.hom.ker.injective_subtype
    S.g.hom.surjective_rangeRestrict
  have hz : T.f ≫ T.g ≫ e.inv = 0 := by rw [← Category.assoc, T.zero, zero_comp]
  let T' := ShortComplex.mk T.f (T.g ≫ e.inv) hz
  let iso : T ≅ T' := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e.symm (by simp [T']) (by simp [T'])
  exact ⟨_, _, _, _, hz, U.zero, ShortComplex.shortExact_of_iso iso hT, hU⟩

private abbrev windowTerm (P : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ) :=
  P.sc' (i + 2) (i + 1) i

private abbrev windowBoundary (P : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ) :=
  ModuleCat.of R (P.d (i + 1) i).hom.range

private noncomputable def windowHomologyIso (P : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ) :
    P.homology (i + 1) ≅ (windowTerm P i).homology :=
  P.homologyIsoSc' (i + 2) (i + 1) i ((ComplexShape.down ℕ).prev_eq' rfl)
    ((ComplexShape.down ℕ).next_eq' rfl)

private theorem boundary_isZero_of_d_eq_zero (P : ChainComplex (ModuleCat.{u} R) ℕ) {i : ℕ}
    (hd : P.d (i + 1) i = 0) : IsZero (windowBoundary P i) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (LinearMap.range (P.d (i + 1) i).hom)
  rw [hd]
  exact Submodule.subsingleton_iff_eq_bot.mpr LinearMap.range_zero

/-- Ext vanishing passes to summands of finite sums in the source variable. -/
theorem subsingleton_ext_of_source_summandsOfFiniteSums {A : Type u} [Ring A]
    (N : ModuleCat.{u} A) {Y K : ModuleCat.{u} A} (hK : summandsOfFiniteSums Y K)
    (i : ℕ) (hY : Subsingleton (Ext Y N i)) : Subsingleton (Ext K N i) := by
  obtain ⟨k, ⟨s⟩⟩ := hK
  apply subsingleton_of_group_retract
    (s.op.map (extFunctor (C := ModuleCat.{u} A) i ⋙ (evaluation _ _).obj N))
  exact (Ext.biproductAddEquiv (biproduct.isBilimit (fun _ : Fin k => Y)) N i).injective.subsingleton

/-- A bounded segment of finite projectives tests projectivity of a homology
summand. The homology in each degree is in add(M), and M is a retract of one
homology. Only the positive Ext degrees up to the number of terms are needed.
Compare Chen, Chen and Liu, Corollaries 2.3 and 3.5
[arXiv:2509.20137v1](https://arxiv.org/html/2509.20137v1). -/
theorem projective_of_bounded_complex_homology_summand (M : ModuleCat.{u} R)
    (P : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    (hbottom : P.d 1 0 = 0) (htop : P.d (n + 2) (n + 1) = 0)
    (hP : ∀ i ≤ n, summandsOfFiniteSums (ModuleCat.of R R) (P.X (i + 1)))
    (hH : ∀ i ≤ n, summandsOfFiniteSums M (P.homology (i + 1)))
    {w : ℕ} (hw : w ≤ n) (s : Retract M (P.homology (w + 1)))
    (hR : ∀ j, 0 < j → j ≤ n + 1 → Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j, 0 < j → j ≤ n + 1 → Subsingleton (Ext M M j)) : Module.Projective R M := by
  have proj (i : ℕ) (hi : i ≤ n) : Projective (P.X (i + 1)) := by
    obtain ⟨k, ⟨r⟩⟩ := hP i hi
    exact (r.trans (Retract.ofIso (ModuleCat.biproductIsoPi _))).projective
  have homAdd (i : ℕ) (hi : i ≤ n) : summandsOfFiniteSums M (windowTerm P i).homology := by
    obtain ⟨k, ⟨r⟩⟩ := hH i hi
    exact ⟨k, ⟨(Retract.ofIso (windowHomologyIso P i).symm).trans r⟩⟩
  -- Follow boundaries from the top to lift M into the cycles.
  have down (k : ℕ) : ∀ i, i + k = n + 1 → ∀ j,
      0 < j → j + k ≤ n + 1 → Subsingleton (Ext M (windowBoundary P i) j) := by
    induction k with
    | zero =>
      intro i hi j _ _
      have hiz : i = n + 1 := by omega
      subst i
      have z := (extFunctorObj M j).map_isZero (boundary_isZero_of_d_eq_zero P htop)
      exact subsingleton_of_forall_eq 0 fun x => ConcreteCategory.congr_hom (z.eq_of_src (𝟙 _) 0) x
    | succ k ih =>
      intro i hi j hj hbound
      have hin : i ≤ n := by omega
      obtain ⟨b, q, f, g, hb, hf, hB, hF⟩ := cycles_sequences (windowTerm P i)
      have hnext := ih (i + 1) (by omega) (j + 1) (by omega) (by omega)
      have hhom := subsingleton_ext_of_summandsOfFiniteSums M (homAdd i hin) (j + 1)
        (hM _ (by omega) (by omega))
      have hcycles : Subsingleton (Ext M (cyclesModule (windowTerm P i)) (j + 1)) := by
        apply subsingleton_of_forall_eq 0
        intro x
        obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ M hB x (@Subsingleton.elim _ hhom _ _)
        rw [@Subsingleton.elim _ hnext y 0, Ext.zero_comp]
      exact (subsingleton_ext_iff_of_shortExact_target M hF j
        (subsingleton_ext_of_summandsOfFiniteSums M (hP i hin) _ (hR _ hj (by omega)))
        (subsingleton_ext_of_summandsOfFiniteSums M (hP i hin) _ (hR _ (by omega) (by omega)))).1 hcycles
  -- Follow boundaries from the bottom to extend the projection back to M.
  have up (i : ℕ) : ∀ j, j + 1 + i ≤ n + 1 →
      Subsingleton (Ext (windowBoundary P i) M (j + 1)) := by
    induction i with
    | zero =>
      intro j _
      have : Projective (windowBoundary P 0) := (boundary_isZero_of_d_eq_zero P hbottom).projective
      exact Ext.subsingleton_of_projective _ _ j
    | succ i ih =>
      intro j hbound
      have hin : i ≤ n := by omega
      obtain ⟨b, q, f, g, hb, hf, hB, hF⟩ := cycles_sequences (windowTerm P i)
      let : Projective (ShortComplex.mk f g hf).X₂ := proj i hin
      have hcycles := (ext_succ_iff_kernel M hF j).1 (ih (j + 1) (by omega))
      have hhom := subsingleton_ext_of_source_summandsOfFiniteSums M (homAdd i hin) (j + 2)
        (hM _ (by omega) (by omega))
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hB M x (show 1 + (j + 1) = j + 2 by omega)
        (@Subsingleton.elim _ hhom _ _)
      rw [@Subsingleton.elim _ hcycles y 0, Ext.comp_zero]
  obtain ⟨b, q, f, g, hb, hf, hB, hF⟩ := cycles_sequences (windowTerm P w)
  let t := s.trans (Retract.ofIso (windowHomologyIso P w))
  have hnext := down (n - w) (w + 1) (by omega) 1 (by decide) (by omega)
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ M hB (Ext.mk₀ t.i) (zero_add 1)
    (@Subsingleton.elim _ hnext _ _)
  have lift : Ext.homEquiv₀ v ≫ q = t.i := by
    apply (Ext.mk₀_bijective _ _).injective
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv
  let : Projective (ShortComplex.mk f g hf).X₂ := proj w hw
  obtain ⟨p, hp⟩ := (ext_one_iff_extend M hF).1 (up w 0 (by omega)) (q ≫ t.r)
  let retract : Retract M (P.X (w + 1)) := ⟨Ext.homEquiv₀ v ≫ f, p, by
    change (Ext.homEquiv₀ v ≫ f) ≫ p = 𝟙 M
    change f ≫ p = q ≫ t.r at hp
    rw [Category.assoc, hp, ← Category.assoc, lift, t.retract]⟩
  have : Projective (P.X (w + 1)) := proj w hw
  have : Projective M := retract.projective
  exact M.projective_of_module_projective

/-- A finite quasi-projective resolution, indexed so that its first possible
nonzero term has degree 1. The endpoint differentials isolate the finite
segment; terms outside it can be discarded. Definition 2.1 and Corollary 2.3
of Chen–Chen–Liu give this finite-projective witness for a finitely presented
module of finite quasi-projective dimension over a coherent ring. -/
def HasFiniteQuasiProjectiveResolution (M : ModuleCat.{u} R) : Prop :=
  ∃ (P : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) (a : ℕ → ℕ),
    P.d 1 0 = 0 ∧ P.d (n + 2) (n + 1) = 0 ∧
    (∀ i ≤ n, summandsOfFiniteSums (ModuleCat.of R R) (P.X (i + 1))) ∧
    (∀ i ≤ n, Nonempty (P.homology (i + 1) ≅ biproduct (fun _ : Fin (a i) => M))) ∧
    ∃ i ≤ n, 0 < a i

/-- The commutative ARC for a module admitting a finite quasi-projective
resolution. The multiplicities of M in homology may vanish in any degree
provided one is positive. Chen–Chen–Liu, Corollary 3.5. For the stronger
commutative self-Ext test see Gheibi–Jorgensen–Takahashi, Theorem 6.20
[arXiv:1912.10421](https://arxiv.org/abs/1912.10421). -/
theorem commutative_of_finite_quasiProjective_resolution [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (h : HasFiniteQuasiProjectiveResolution M) :
    CommutativeAuslanderReiten R M := by
  obtain ⟨P, n, a, hbottom, htop, hP, hH, hpos⟩ := h
  obtain ⟨w, hw, hw'⟩ := hpos
  obtain ⟨e⟩ := hH w hw
  let j : Fin (a w) := ⟨0, hw'⟩
  let r : Retract M (biproduct (fun _ : Fin (a w) => M)) :=
    ⟨biproduct.ι (fun _ : Fin (a w) => M) j, biproduct.π _ j, biproduct.ι_π_self (fun _ : Fin (a w) => M) j⟩
  intro hR hM
  apply projective_of_bounded_complex_homology_summand M P n hbottom htop hP _ hw
    (r.trans (Retract.ofIso e.symm)) (fun i hi _ => hR i hi) (fun i hi _ => hM i hi)
  intro i hi
  obtain ⟨e'⟩ := hH i hi
  exact ⟨a i, ⟨Retract.ofIso e'⟩⟩

/-- A counterexample has a nonprojective maximal localization that also
has infinite quasi-projective dimension. No uniform bound on the lengths
of the possible local resolutions is required. -/
theorem exists_localization_without_finite_quasiProjective_resolution [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) :
    ∃ p : MaximalSpectrum R,
      ¬ Module.Projective (Localization.AtPrime p.asIdeal) (M.localizedModule p.asIdeal.primeCompl) ∧
      ¬ HasFiniteQuasiProjectiveResolution (M.localizedModule p.asIdeal.primeCompl) := by
  classical
  have bad : ∃ p : MaximalSpectrum R,
      ¬ Module.Projective (Localization.AtPrime p.asIdeal) (M.localizedModule p.asIdeal.primeCompl) := by
    by_contra! h
    apply hnp
    let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    exact Module.projective_of_localization_maximal' (fun p _ => Localization.AtPrime p)
      (fun p _ => M.localizedModule p.primeCompl) (fun p _ => M.localizedModuleMkLinearMap p.primeCompl)
      (fun p hp => h ⟨p, hp⟩)
  obtain ⟨p, hp⟩ := bad
  refine ⟨p, hp, fun h => hp ?_⟩
  let S := p.asIdeal.primeCompl
  let : Module.Finite (Localization S) (M.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
  apply commutative_of_finite_quasiProjective_resolution (M.localizedModule S) h
  · intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact subsingleton_ext_ring_localized S M n (hR _ (by omega))
  · intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact subsingleton_ext_localized S M M n (hM _ (by omega))

/-- Self-orthogonality of the generator R ⊕ M is exactly the pair of ARC
tests in each positive degree. This verifies the Ext hypothesis in
Chen–Xi, Corollary 1.4, whenever their Artin algebra hypotheses on the
generator-cogenerator, Nakayama functor and endomorphism algebra apply
[arXiv:2509.04990v1](https://arxiv.org/html/2509.04990v1). -/
theorem self_ext_generator_iff_arc_tests (M : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of R R ⊞ M) (ModuleCat.of R R ⊞ M) (n + 1)) ↔
    Subsingleton (Ext M (ModuleCat.of R R) (n + 1)) ∧ Subsingleton (Ext M M (n + 1)) := by
  let s : Retract M (ModuleCat.of R R ⊞ M) := ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
  let t : Retract (ModuleCat.of R R) (ModuleCat.of R R ⊞ M) := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  constructor
  · intro h
    have r := s.op.map (extFunctor (C := ModuleCat.{u} R) (n + 1) ⋙ (evaluation _ _).obj (ModuleCat.of R R))
    exact ⟨subsingleton_of_group_retract (r.trans (t.map (extFunctorObj _ _))) h,
      subsingleton_self_ext_of_retract s _ h⟩
  · rintro ⟨hR, hM⟩
    have : Subsingleton (Ext M (ModuleCat.of R R ⊞ M) (n + 1)) := Ext.addEquivBiprod.injective.subsingleton
    have := Ext.subsingleton_of_projective (ModuleCat.of R R) (ModuleCat.of R R ⊞ M) n
    exact Ext.biprodAddEquiv.injective.subsingleton

/-- An action by a self-extension of degree d that is injective along a
sequence of nonzero Ext classes forces nonzero self-Ext in every multiple
of that degree. This is the ordinary Ext implication of the regularity
condition of Kekkou–Letz–Stephan, Definition 4.7
[arXiv:2509.09941v1](https://arxiv.org/html/2509.09941v1). -/
theorem nontrivial_self_ext_multiples_of_injective_action (N M : ModuleCat.{u} R)
    {d q : ℕ} (a : Ext M M d) (x : Ext N M q) (hx : x ≠ 0)
    (hinj : ∀ t : ℕ, Function.Injective (fun y : Ext N M (q + t * d) => y.comp a (show q + t * d + d = q + (t * d + d) by omega))) (t : ℕ) :
    Nontrivial (Ext M M (t * d)) := by
  have power (k : ℕ) : ∃ b : Ext M M (k * d), x.comp b rfl ≠ 0 := by
    induction k with
    | zero =>
      rw [Nat.zero_mul]
      exact ⟨Ext.mk₀ (𝟙 M), by simpa using hx⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      rw [Nat.succ_mul]
      refine ⟨b.comp a rfl, ?_⟩
      intro hz
      apply hb
      apply hinj k
      dsimp only
      rw [Ext.zero_comp]
      have hassoc := Ext.comp_assoc x b a rfl rfl (show q + k * d + d = q + (k * d + d) by omega)
      exact hassoc.trans hz
  obtain ⟨b, hb⟩ := power t
  exact ⟨⟨b, 0, fun h => hb (by rw [h, Ext.comp_zero])⟩⟩

end

/-! ## Finite right approximations and cyclic Ext from the August 2025 survey -/

section

variable {R : Type u} [CommRing R]

/-- A finite sum of copies of G gives a right add(G)-approximation of each
finite module X over a Noetherian ring. If R is a summand of G, it is
surjective. Compare Ma–Zhou, Definition 3.2
[arXiv:2508.20331v1](https://arxiv.org/html/2508.20331v1). -/
theorem exists_surjective_right_add_approximation [IsNoetherianRing R]
    (G X : ModuleCat.{u} R) [Module.Finite R G] [Module.Finite R X]
    (s : Retract (ModuleCat.of R R) G) :
    ∃ (k : ℕ) (p : biproduct (fun _ : Fin k => G) ⟶ X), Function.Surjective p ∧
      ∀ (Y : ModuleCat.{u} R), summandsOfFiniteSums G Y → ∀ f : Y ⟶ X,
        ∃ g, g ≫ p = f := by
  classical
  obtain ⟨k, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := G →ₗ[R] X)
  let F := fun _ : Fin k => G
  let p := biproduct.desc (fun i : Fin k => ModuleCat.ofHom (a i))
  have lift (f : G ⟶ X) : ∃ g, g ≫ p = f := by
    let post : (G →ₗ[R] (biproduct F : ModuleCat R)) →ₗ[R] (G →ₗ[R] X) :=
      { toFun := fun g => p.hom.comp g
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp }
    have htop : post.range = ⊤ := by
      apply top_unique
      rw [← ha]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨(biproduct.ι F i).hom, congrArg ModuleCat.Hom.hom (biproduct.ι_desc (f := F) (fun j => ModuleCat.ofHom (a j)) i)⟩
    obtain ⟨g, hg⟩ := LinearMap.range_eq_top.mp htop f.hom
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩
  have liftSummand {Y : ModuleCat.{u} R} (r : Retract Y G) (f : Y ⟶ X) : ∃ g, g ≫ p = f := by
    obtain ⟨v, hv⟩ := lift (r.r ≫ f)
    exact ⟨r.i ≫ v, by simp [Category.assoc, hv]⟩
  refine ⟨k, p, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := liftSummand s (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x))
    refine ⟨v 1, ?_⟩
    exact (ConcreteCategory.congr_hom hv (1 : R)).trans (LinearMap.toSpanSingleton_apply_one R X x)
  · intro Y hY f
    obtain ⟨m, ⟨r⟩⟩ := hY
    let H := fun _ : Fin m => G
    choose g hg using fun i : Fin m => lift (biproduct.ι H i ≫ r.r ≫ f)
    have eq : biproduct.desc g ≫ p = r.r ≫ f := by
      apply biproduct.hom_ext'
      intro i
      simpa using hg i
    exact ⟨r.i ≫ biproduct.desc g, by simp [Category.assoc, eq]⟩

/-- An ARC counterexample forces arbitrarily long initial gaps in Ext against
finite targets. Starting at the first free syzygy, each right approximation
by add(R ⊕ M) increases the first nonvanishing degree by one.
This uses the approximation and higher orthogonality conditions in
Ma–Zhou, Definitions 3.2 and 3.4, in the ordinary module category. -/
theorem exists_finite_target_with_first_nonzero_ext_of_counterexample [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) (n : ℕ) :
    ∃ X : ModuleCat.{u} R, Module.Finite R X ∧
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) ∧ Nontrivial (Ext M X (n + 1)) := by
  let G := ModuleCat.of R R ⊞ M
  let s : Retract (ModuleCat.of R R) G := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  let t : Retract M G := ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
  have : Module.Finite R G := Module.Finite.of_surjective
    (ModuleCat.biprodIsoProd (ModuleCat.of R R) M).symm.toLinearEquiv.toLinearMap
    (ModuleCat.biprodIsoProd (ModuleCat.of R R) M).symm.toLinearEquiv.surjective
  induction n with
  | zero =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let K := ModuleCat.of R f.ker
    refine ⟨K, inferInstance, by omega, not_subsingleton_iff_nontrivial.mp ?_⟩
    intro h
    exact hnp ((projective_iff_extClass_eq_zero (LinearMap.shortExact_shortComplexKer hf)).2
      (@Subsingleton.elim _ h _ _))
  | succ n ih =>
    obtain ⟨X, hfin, hgap, hnon⟩ := ih
    obtain ⟨k, p, hp, lift⟩ := exists_surjective_right_add_approximation G X s
    let F := fun _ : Fin k => G
    have : Module.Finite R (biproduct F : ModuleCat.{u} R) := Module.Finite.of_surjective
      (ModuleCat.biproductIsoPi F).symm.toLinearEquiv.toLinearMap
      (ModuleCat.biproductIsoPi F).symm.toLinearEquiv.surjective
    let K := ModuleCat.of R p.hom.ker
    have hS := LinearMap.shortExact_shortComplexKer hp
    have middle (j : ℕ) (hj : 0 < j) : Subsingleton (Ext M (biproduct F) j) := by
      have := hR j hj
      have := hM j hj
      have : Subsingleton (Ext M G j) := Ext.addEquivBiprod.injective.subsingleton
      exact (Ext.addEquivBiproduct M (biproduct.isBilimit F) j).injective.subsingleton
    have shift (j : ℕ) (hj : 0 < j) : Subsingleton (Ext M K (j + 1)) ↔ Subsingleton (Ext M X j) :=
      subsingleton_ext_iff_of_shortExact_target M hS j (middle j hj) (middle _ (by omega))
    refine ⟨K, inferInstance, ?_, not_subsingleton_iff_nontrivial.mp
      (fun h => not_subsingleton _ ((shift _ (by omega)).1 h))⟩
    intro i hi hi'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    cases j with
    | succ j => exact (shift _ (by omega)).2 (hgap _ (by omega) (by omega))
    | zero =>
      apply subsingleton_of_forall_eq 0
      intro z
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ M hS z
        (@Subsingleton.elim _ (middle 1 (by decide)) _ _) (zero_add 1)
      have hAdd : summandsOfFiniteSums G M :=
        ⟨1, ⟨t.trans ⟨biproduct.ι (fun _ : Fin 1 => G) 0, biproduct.π _ 0, biproduct.ι_π_self _ 0⟩⟩⟩
      obtain ⟨g, hg⟩ := lift M hAdd (Ext.homEquiv₀ y)
      have hz : (Ext.mk₀ p).comp hS.extClass (zero_add 1) = 0 := hS.comp_extClass
      rw [← Ext.mk₀_homEquiv₀_apply y, ← hg, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
        hz, Ext.comp_zero]

/-- The finite targets witnessing strict higher Ext orthogonality admit no
finite resolution by add(R ⊕ M). In particular their stalk complexes cannot
have a two-term presentation by the rigid generator in the sense of
Dong Yang, §2.1 [arXiv:2509.08246v1](https://arxiv.org/html/2509.08246v1).
The right orthogonal condition is the one in Ma–Zhou, Definition 3.4,
Wang, Definition 5.1 [arXiv:2508.12545v4](https://arxiv.org/html/2508.12545v4),
and [arXiv:2609.34289v1, Corollary 3.4](https://arxiv.org/html/2609.34289v1). -/
theorem exists_ext_gap_outside_finite_add_resolutions [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) (n : ℕ) :
    ∃ X : ModuleCat.{u} R, Module.Finite R X ∧
      (∀ Y : ModuleCat.{u} R, summandsOfFiniteSums (ModuleCat.of R R ⊞ M) Y →
        ∀ i, 0 < i → i ≤ n → Subsingleton (Ext Y X i)) ∧ Nontrivial (Ext M X (n + 1)) ∧
      ¬ (summandsOfFiniteSums (ModuleCat.of R R ⊞ M)).hasFiniteResolution X := by
  obtain ⟨X, hfin, hgap, hnon⟩ :=
    exists_finite_target_with_first_nonzero_ext_of_counterexample M hnp hR hM n
  have gapOnAdd (Y : ModuleCat.{u} R) (hY : summandsOfFiniteSums (ModuleCat.of R R ⊞ M) Y)
      (i : ℕ) (hi : 0 < i) (hb : i ≤ n) : Subsingleton (Ext Y X i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have := hgap _ hi hb
    have := Ext.subsingleton_of_projective (ModuleCat.of R R) X j
    exact subsingleton_ext_of_source_summandsOfFiniteSums X hY _ Ext.biprodAddEquiv.injective.subsingleton
  refine ⟨X, hfin, gapOnAdd, hnon, fun hres => (not_subsingleton_iff_nontrivial.mpr hnon) ?_⟩
  apply subsingleton_ext_of_finite_resolution M _ hres (n + 1) (by omega)
  intro Y hY j hj
  have := hR j hj
  have := hM j hj
  exact subsingleton_ext_of_summandsOfFiniteSums M hY _ Ext.addEquivBiprod.injective.subsingleton

/-- Under the two ARC vanishings, one equality of consecutive right
orthogonals on finite modules detects projectivity. In the nonprojective
case every inclusion is strict, with a different first nonzero Ext degree. -/
theorem projective_iff_finite_ext_gap_closes [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) :
    Module.Projective R M ↔ ∃ n : ℕ, ∀ (X : ModuleCat.{u} R) [Module.Finite R X],
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) → Subsingleton (Ext M X (n + 1)) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, fun X _ _ => Ext.subsingleton_of_projective M X 0⟩
  · rintro ⟨n, h⟩
    by_contra hnp
    obtain ⟨X, hfin, hgap, hnon⟩ :=
      exists_finite_target_with_first_nonzero_ext_of_counterexample M hnp hR hM n
    exact (not_subsingleton_iff_nontrivial.mpr hnon) (h X hgap)

/-- Testing lifts from add(R ⊕ M) alone can miss a finite test module
even among modules right orthogonal in degrees 1 through n. A section
would lift the identity of X, as required by the finitely presented
purity test in Martini–Parra–Saorín–Virili, Proposition 3.3
[arXiv:2508.00670v2](https://arxiv.org/html/2508.00670v2). -/
theorem exists_nonsplit_right_approximation_in_ext_orthogonal [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) (n : ℕ) :
    let G := ModuleCat.of R R ⊞ M
    ∃ (X : ModuleCat.{u} R) (k : ℕ) (p : biproduct (fun _ : Fin k => G) ⟶ X),
      Module.Finite R X ∧ Function.Surjective p ∧
      (∀ Y : ModuleCat.{u} R, summandsOfFiniteSums G Y → ∀ f : Y ⟶ X, ∃ g, g ≫ p = f) ∧
      (∀ Y : ModuleCat.{u} R, summandsOfFiniteSums G Y → ∀ i, 0 < i → i ≤ n → Subsingleton (Ext Y X i)) ∧
      ¬ ∃ s, s ≫ p = 𝟙 X := by
  let G := ModuleCat.of R R ⊞ M
  have : Module.Finite R G := Module.Finite.of_surjective
    (ModuleCat.biprodIsoProd (ModuleCat.of R R) M).symm.toLinearEquiv.toLinearMap
    (ModuleCat.biprodIsoProd (ModuleCat.of R R) M).symm.toLinearEquiv.surjective
  obtain ⟨X, hfin, hgap, _, hres⟩ := exists_ext_gap_outside_finite_add_resolutions M hnp hR hM n
  obtain ⟨k, p, hp, hl⟩ := exists_surjective_right_add_approximation G X
    (⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ : Retract (ModuleCat.of R R) G)
  refine ⟨X, k, p, hfin, hp, hl, hgap, ?_⟩
  rintro ⟨s, hs⟩
  apply hres
  apply ObjectProperty.hasFiniteResolution_iff.mpr
  exact ⟨0, .zero _ ⟨k, ⟨⟨s, p, hs⟩⟩⟩⟩

open scoped Pointwise

/-- For a regular element x, the first Ext out of R/(x) is the additive
group N/xN. This computes the ordinary Ext groups for the cyclic factors
of Sanders–Zhang, Remark 7.4 and Lemma 7.5
[arXiv:2508.17603v1](https://arxiv.org/html/2508.17603v1), and for the
local cyclic factors in Matoušek, Theorem 2.21
[arXiv:2508.20283v2](https://arxiv.org/html/2508.20283v2). -/
noncomputable def extOne_regular_quotient_addEquiv (x : R) (hx : IsSMulRegular R x)
    (N : ModuleCat.{u} R) :
    Ext (ModuleCat.of R (R ⧸ Ideal.span {x})) N 1 ≃+ QuotSMulTop x N := by
  let A := ModuleCat.of R R
  let T := A.smulShortComplex x
  have hT : T.ShortExact := hx.smulShortComplex_shortExact
  have : Projective T.X₂ := inferInstanceAs (Projective (ModuleCat.of R R))
  let e : (A ⟶ N) ≃+ N := ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf R R N).toAddEquiv
  let δ : N →+ Ext T.X₃ N 1 := (hT.extClass.precomp N (add_zero 1)).comp
    ((e.symm.trans Ext.addEquiv₀.symm).toAddMonoidHom)
  have eval (f : A ⟶ N) : e (T.f ≫ f) = x • e f := by
    change f.hom (x • (1 : R)) = x • f.hom (1 : R)
    exact f.hom.map_smul x 1
  have onto : Function.Surjective δ := by
    intro z
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hT N z (Ext.eq_zero_of_projective _) (add_zero 1)
    refine ⟨e (Ext.homEquiv₀ y), ?_⟩
    change hT.extClass.comp (Ext.mk₀ (e.symm (e (Ext.homEquiv₀ y)))) (add_zero 1) = z
    rw [e.symm_apply_apply, Ext.mk₀_homEquiv₀_apply]
    exact hy
  have ker : δ.ker = (x • (⊤ : Submodule R N)).toAddSubgroup := by
    ext y
    change hT.extClass.comp (Ext.mk₀ (e.symm y)) (add_zero 1) = 0 ↔ y ∈ x • (⊤ : Submodule R N)
    rw [Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hT N (Ext.mk₀ (e.symm y)) (add_zero 1) hy
      have hcomp : T.f ≫ Ext.homEquiv₀ z = e.symm y := by
        apply (Ext.mk₀_bijective _ _).injective
        simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hz
      refine ⟨e (Ext.homEquiv₀ z), trivial, ?_⟩
      rw [← eval, hcomp, e.apply_symm_apply]
    · rintro ⟨v, _, rfl⟩
      have hcomp : T.f ≫ e.symm v = e.symm (x • v) := by
        apply e.injective
        rw [eval, e.apply_symm_apply, e.apply_symm_apply]
      rw [← hcomp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hT.extClass_comp, Ext.zero_comp]
  have heq : x • (⊤ : Ideal R) = Ideal.span {x} := by simp [← Submodule.ideal_span_singleton_smul]
  change Ext (ModuleCat.of R (R ⧸ Ideal.span {x})) N 1 ≃+ _
  rw [← heq]
  exact (QuotientAddGroup.quotientKerEquivOfSurjective δ onto).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq ker)

/-- The Ext counterpart of the cyclic tensor and Tor computations in
Sanders–Zhang, Lemma 7.5. It applies to powers of any nonzero element in a
domain, including a uniformizer of a discrete valuation ring. -/
noncomputable def extOne_cyclic_powers_addEquiv [IsDomain R] {x : R} (hx : x ≠ 0) (a b : ℕ) :
    Ext (ModuleCat.of R (R ⧸ Ideal.span {x ^ a})) (ModuleCat.of R (R ⧸ Ideal.span {x ^ b})) 1 ≃+
      R ⧸ Ideal.span {x ^ min a b} := by
  let I : Ideal R := Ideal.span {x ^ b}
  let J : Ideal R := Ideal.span {x ^ a}
  have hreg : IsSMulRegular R (x ^ a) := fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ hx) h
  have mapped : Submodule.map I.mkQ J = x ^ a • (⊤ : Submodule R (R ⧸ I)) := by
    have hJ : J = x ^ a • (⊤ : Ideal R) := by simp [J, ← Submodule.ideal_span_singleton_smul]
    rw [hJ, Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ]
  have combined : I ⊔ J = Ideal.span {x ^ min a b} := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow x h))
    · rw [min_eq_right h]
      exact sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow x h))
  exact (extOne_regular_quotient_addEquiv _ hreg (ModuleCat.of R (R ⧸ I))).trans
    (((Submodule.quotEquivOfEq _ _ mapped.symm).trans
      ((Submodule.quotientQuotientEquivQuotientSup I J).trans
        (Submodule.quotEquivOfEq _ _ combined))).toAddEquiv)

/-- For a regular principal ideal I, the October conormal Ext test computes
the entire additive group I/I². Compare Orozco Gutiérrez–Santiago Vargas,
Definition 3.3 [arXiv:2510.09855v1](https://arxiv.org/html/2510.09855v1),
and the regular cyclic presentation in Sanders–Zhang, §7. -/
noncomputable def extOne_regular_conormal_addEquiv (x : R) (hx : IsSMulRegular R x) :
    let I : Ideal R := Ideal.span {x}
    Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R I.Cotangent) 1 ≃+ I.Cotangent := by
  let I : Ideal R := Ideal.span {x}
  have zero : x • (⊤ : Submodule R I.Cotangent) = ⊥ := by
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    exact Ideal.Cotangent.smul_eq_zero_of_mem (Ideal.subset_span (Set.mem_singleton x) : x ∈ I) v
  exact (extOne_regular_quotient_addEquiv x hx (ModuleCat.of R I.Cotangent)).trans
    ((x • (⊤ : Submodule R I.Cotangent)).quotEquivOfEqBot zero).toAddEquiv

end

section

variable {R : Type u} [CommRing R]

private abbrev squareZeroTwistModule {E : Type u} [AddCommGroup E]
    [Module R E] [Module Rᵐᵒᵖ E] [IsCentralScalar R E] (M : ModuleCat.{u} R)
    (D : E →ₗ[R] (M →ₗ[R] M)) : Module (TrivSqZeroExt R E) (M × M) := by
  let act (s : TrivSqZeroExt R E) (v : M × M) : M × M := (s.fst • v.1 + D s.snd v.2, s.fst • v.2)
  exact
    { smul := act
      one_smul := by
        intro v
        change act (1 : TrivSqZeroExt R E) v = v
        simp [act]
      mul_smul := by
        intro a b v
        change act (a * b) v = act a (act b v)
        apply Prod.ext
        · simp [act, TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_add, mul_smul, add_assoc]
        · simp [act, mul_smul]
      smul_zero := by
        intro a
        change act a 0 = 0
        simp [act]
      smul_add := by
        intro a v w
        change act a (v + w) = act a v + act a w
        ext <;> simp [act, smul_add, add_add_add_comm]
      add_smul := by
        intro a b v
        change act (a + b) v = act a v + act b v
        ext <;> simp [act, add_smul, add_add_add_comm]
      zero_smul := by
        intro v
        change act (0 : TrivSqZeroExt R E) v = 0
        simp [act] }

/-- A map from the square-zero ideal to End(M) defines a self-extension
of the inflated module. A section forces this map to vanish. Compare
the trivial extensions in Qin, §4 [arXiv:2507.09109v1](https://arxiv.org/html/2507.09109v1).
All Ext groups here are ordinary module Ext. -/
theorem nontrivial_self_ext_of_square_zero_action (E : Type u) [AddCommGroup E]
    [Module R E] [Module Rᵐᵒᵖ E] [IsCentralScalar R E] (M : ModuleCat.{u} R)
    (D : E →ₗ[R] (M →ₗ[R] M)) (hD : D ≠ 0) :
    let π := (TrivSqZeroExt.fstHom R R E).toRingHom
    let X := (ModuleCat.restrictScalars π).obj M
    Nontrivial (Ext X X 1) := by
  let π := (TrivSqZeroExt.fstHom R R E).toRingHom
  let X := (ModuleCat.restrictScalars π).obj M
  let act (s : TrivSqZeroExt R E) (v : M × M) : M × M := (s.fst • v.1 + D s.snd v.2, s.fst • v.2)
  let _ := squareZeroTwistModule M D
  let V := ModuleCat.of (TrivSqZeroExt R E) (M × M)
  let i : X →ₗ[(TrivSqZeroExt R E)] V :=
    { toFun := fun m => (m, 0)
      map_add' := by intro a b; exact Prod.ext rfl (zero_add (0 : M)).symm
      map_smul' := fun (a : TrivSqZeroExt R E) (m : M) => by
        change (a.fst • m, (0 : M)) = act a (m, 0)
        simp [act] }
  let p : V →ₗ[(TrivSqZeroExt R E)] X :=
    { toFun := Prod.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hex : Function.Exact i p := by
    rintro ⟨m, y⟩
    change y = 0 ↔ ∃ z, (z, (0 : M)) = (m, y)
    exact ⟨fun h => ⟨m, by rw [h]⟩, fun ⟨_, h⟩ => (congrArg Prod.snd h).symm⟩
  let T := ModuleCat.shortComplexOfCompEqZero i p hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex (fun _ _ h => congrArg Prod.fst h)
    (fun x => ⟨(0, x), rfl⟩)
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ X hT (Ext.mk₀ (𝟙 X)) (zero_add 1)
    (@Subsingleton.elim _ h _ _)
  let s := Ext.homEquiv₀ v
  have hs : s ≫ ModuleCat.ofHom p = 𝟙 X := by
    apply (Ext.mk₀_bijective _ _).injective
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, s] using hv
  apply hD
  ext e m
  have hsnd : (s m).2 = m := ConcreteCategory.congr_hom hs m
  have hsm := s.hom.map_smul (TrivSqZeroExt.inr e : TrivSqZeroExt R E) m
  change s.hom ((0 : R) • m) = act (TrivSqZeroExt.inr e) (s m) at hsm
  rw [zero_smul] at hsm
  change s.hom (0 : X) = _ at hsm
  rw [map_zero] at hsm
  simpa [act, hsnd] using (congrArg Prod.fst hsm).symm

/-- Every nonzero module inflated to the dual numbers has nonzero
first self-Ext, even if its projective dimension over the base is infinite. -/
theorem nontrivial_self_ext_inflated_dual_numbers (M : ModuleCat.{u} R) [Nontrivial M] :
    let X := (ModuleCat.restrictScalars (TrivSqZeroExt.fstHom R R R).toRingHom).obj M
    Nontrivial (Ext X X 1) := by
  apply nontrivial_self_ext_of_square_zero_action R M (LinearMap.lsmul R M)
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (by simpa using DFunLike.congr_fun (DFunLike.congr_fun h (1 : R)) m)

/-- Even when first self-Ext vanishes over R, restriction to the dual numbers
creates a new class for every nonzero module. Compare the split-extension
injection constructed above from Karakikes, §2. -/
theorem not_surjective_inflation_ext_one_dual_numbers (M : ModuleCat.{u} R) [Nontrivial M]
    [Subsingleton (Ext M M 1)] :
    ¬ Function.Surjective
      ((ModuleCat.restrictScalars (TrivSqZeroExt.fstHom R R R).toRingHom).mapExtAddHom M M 1) := by
  let X := (ModuleCat.restrictScalars (TrivSqZeroExt.fstHom R R R).toRingHom).obj M
  have : Nontrivial (Ext X X 1) := nontrivial_self_ext_inflated_dual_numbers M
  exact fun h => not_subsingleton (Ext X X 1) h.subsingleton

/-- The first Ext from R/I into any module killed by I is the additive
group of R-linear maps from I/I². This extends the October conormal
vanishing test and the August regular-principal calculation to arbitrary
ideals. The augmentation of a trivial extension is one instance. -/
noncomputable def extOne_quotient_addEquiv_conormalHom (I : Ideal R) (N : ModuleCat.{u} R)
    (hN : ∀ a ∈ I, ∀ y : N, a • y = 0) :
    Ext (ModuleCat.of R (R ⧸ I)) N 1 ≃+ (I.Cotangent →ₗ[R] N) := by
  let T := ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ
    (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T (LinearMap.exact_subtype_mkQ I)
    I.injective_subtype I.mkQ_surjective
  have : Projective T.X₂ := inferInstanceAs (Projective (ModuleCat.of R R))
  let δ : (I.Cotangent →ₗ[R] N) →+ Ext T.X₃ N 1 :=
    { toFun := fun f => hT.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (f.comp I.toCotangent))) (add_zero 1)
      map_zero' := by simp
      map_add' := by
        intro f g
        change hT.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (f.comp I.toCotangent) +
          ModuleCat.ofHom (g.comp I.toCotangent))) _ = _
        rw [Ext.mk₀_add, Ext.comp_add] }
  refine (AddEquiv.ofBijective δ ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩).symm
  · intro f hf
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hT N
      (Ext.mk₀ (ModuleCat.ofHom (f.comp I.toCotangent))) (add_zero 1) hf
    let g := Ext.homEquiv₀ v
    have he : T.f ≫ g = ModuleCat.ofHom (f.comp I.toCotangent) := by
      apply (Ext.mk₀_bijective _ _).injective
      simpa only [g, ← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv
    ext y
    obtain ⟨a, rfl⟩ := I.toCotangent_surjective y
    have ha := ConcreteCategory.congr_hom he a
    change g.hom (a : R) = f (I.toCotangent a) at ha
    change f (I.toCotangent a) = 0
    rw [← ha]
    simpa only [smul_eq_mul, mul_one, hN _ a.property] using g.hom.map_smul (a : R) (1 : R)
  · intro z
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₃ hT N z (Ext.eq_zero_of_projective _) (add_zero 1)
    let g : I →ₗ[R] N := (Ext.homEquiv₀ v).hom
    have hk : I • (⊤ : Submodule R I) ≤ LinearMap.ker g := by
      apply Submodule.smul_le.mpr
      intro r hr a _
      change g (r • a) = 0
      rw [map_smul, hN _ hr]
    let f : I.Cotangent →ₗ[R] N := (I • (⊤ : Submodule R I)).liftQ g hk
    refine ⟨f, ?_⟩
    change hT.extClass.comp (Ext.mk₀ (Ext.homEquiv₀ v)) (add_zero 1) = z
    rwa [Ext.mk₀_homEquiv₀_apply]

/-- Taking the conormal module itself as target computes its endomorphism group. -/
noncomputable def extOne_quotient_conormal_addEquiv_end (I : Ideal R) :
    Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R I.Cotangent) 1 ≃+
      (I.Cotangent →ₗ[R] I.Cotangent) :=
  extOne_quotient_addEquiv_conormalHom I _ fun _ ha y => Ideal.Cotangent.smul_eq_zero_of_mem ha y

/-- For a cyclic module with Artinian quotient ring, its own first Ext
already detects projectivity. The conormal calculation converts self-Ext
vanishing into a regular scalar annihilating I/I². Such a scalar becomes
a unit in the Artinian quotient, forcing I/I² to vanish. -/
theorem projective_quotient_iff_self_ext_one_of_artinian [IsNoetherianRing R]
    (I : Ideal R) [IsArtinianRing (R ⧸ I)] :
    Module.Projective R (R ⧸ I) ↔
      Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (R ⧸ I)) 1) := by
  let Q := ModuleCat.of R (R ⧸ I)
  constructor
  · intro hp
    have : Projective Q := Q.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective Q Q 0
  · intro h
    let e := extOne_quotient_addEquiv_conormalHom I Q (fun a ha y => by
      change a • (y : R ⧸ I) = 0
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk I a * y = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul])
    have hom0 : Subsingleton (I.Cotangent →ₗ[R] (R ⧸ I)) := e.surjective.subsingleton
    obtain ⟨a, ha, hreg⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp hom0
    let b := Ideal.Quotient.mk I a
    have hleft : IsLeftRegular b := by
      intro x y hxy
      apply hreg
      simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, b] using hxy
    have hunit : IsUnit b := IsArtinianRing.isUnit_iff_isRegular.mpr
      ⟨hleft, hleft.right_of_commute (fun _ => Commute.all ..)⟩
    have hc : Subsingleton I.Cotangent := subsingleton_of_forall_eq 0 fun y =>
      hunit.smul_eq_zero.mp (show b • y = 0 from Module.mem_annihilator.mp ha y)
    have : Module.Flat R (R ⧸ I) :=
      Ideal.Pure.of_isIdempotentElem (IsNoetherian.noetherian I) (I.cotangent_subsingleton_iff.mp hc)
    have : Module.FinitePresentation R (R ⧸ I) := Module.finitePresentation_of_finite _ _
    exact Module.Flat.projective_of_finitePresentation

/-- For a finite generating tuple, linear independence is detected by the
annihilator of its top exterior product. This ordinary-module determinant
test is motivated by Coulembier, Example 2.1.2
[arXiv:2507.14803v3](https://arxiv.org/html/2507.14803v3). -/
theorem independent_iff_faithful_top_wedge {M : Type u} [AddCommGroup M] [Module R M]
    {n : ℕ} (v : Fin n → M) (hgen : Submodule.span R (Set.range v) = ⊤) :
    LinearIndependent R v ↔ ∀ r : R, r • exteriorPower.ιMulti R n v = 0 → r = 0 := by
  classical
  constructor
  · intro h r hr
    let b := Module.Basis.mk h (le_of_eq hgen.symm)
    let det := exteriorPower.alternatingMapLinearEquiv b.det
    have hb : b.det v = 1 := by simpa [b, Module.Basis.coe_mk] using b.det_self
    have hdet := congrArg det hr
    simpa [det, hb] using hdet
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let ω := exteriorPower.ιMulti R n (M := M)
    apply h
    have eq : ω (Function.update v i (∑ j, c j • v j)) = c i • ω v := by
      rw [ω.map_update_sum]
      rw [Finset.sum_eq_single i]
      · rw [ω.map_update_smul, Function.update_eq_self]
      · intro j _ hj
        rw [ω.map_update_smul, ω.map_update_self v hj.symm, smul_zero]
      · simp
    rw [← eq, hc, ω.map_update_zero]

/-- With n generators the whole nth exterior power is cyclic. Its
annihilator therefore tests whether the given generators are a basis,
including over rings with zero divisors. -/
theorem independent_iff_annihilator_top_exterior_eq_bot {M : Type u} [AddCommGroup M] [Module R M]
    {n : ℕ} (v : Fin n → M) (hgen : Submodule.span R (Set.range v) = ⊤) :
    LinearIndependent R v ↔ Module.annihilator R (⋀[R]^n M) = ⊥ := by
  classical
  let w := exteriorPower.ιMulti R n v
  have span : Submodule.span R {w} = ⊤ := by
    apply top_unique
    rw [← exteriorPower.ιMulti_family_span_of_span (n := n) R hgen]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let e : Fin n ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
    let σ := Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
    change exteriorPower.ιMulti R n (v ∘ σ) ∈ Submodule.span R {w}
    rw [AlternatingMap.map_perm]
    exact (Submodule.span R {w}).toAddSubgroup.zsmul_mem (Submodule.subset_span (Set.mem_singleton w))
      (Equiv.Perm.sign σ : ℤ)
  rw [independent_iff_faithful_top_wedge v hgen, ← Submodule.annihilator_top, ← span]
  exact ⟨fun h => le_bot_iff.mp fun r hr => h r ((Submodule.mem_annihilator_span_singleton w r).mp hr),
    fun h r hr => by simpa [h] using (Submodule.mem_annihilator_span_singleton w r).mpr hr⟩

/-- In any nonprojective finite ARC candidate, every generating n-tuple
has a nonzero scalar annihilating its entire nth exterior power. -/
theorem annihilator_top_exterior_ne_bot_of_nonprojective {M : Type u} [AddCommGroup M] [Module R M]
    (hnp : ¬ Module.Projective R M) {n : ℕ} (v : Fin n → M)
    (hgen : Submodule.span R (Set.range v) = ⊤) : Module.annihilator R (⋀[R]^n M) ≠ ⊥ := by
  intro h
  let b := Module.Basis.mk ((independent_iff_annihilator_top_exterior_eq_bot v hgen).2 h) hgen.ge
  let := Module.Free.of_basis b
  exact hnp inferInstance

/-- Over a hypothetical counterexample ring, full ordinary support cannot
determine even the first nonzero positive Ext degree against a fixed
counterexample M. Compare Sazeedeh, §5
[arXiv:2507.13749v4](https://arxiv.org/html/2507.13749v4), on support
classifications, and the August construction by right approximations. -/
theorem exists_full_support_target_with_first_nonzero_ext [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) (n : ℕ) :
    ∃ X : ModuleCat.{u} R, Module.Finite R X ∧ Module.support R X = Set.univ ∧
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) ∧ Nontrivial (Ext M X (n + 1)) := by
  obtain ⟨Y, hfin, hgap, hnon⟩ :=
    exists_finite_target_with_first_nonzero_ext_of_counterexample M hnp hR hM n
  let A := ModuleCat.of R R
  let X := A ⊞ Y
  have finiteX : Module.Finite R X := Module.Finite.of_surjective
    (ModuleCat.biprodIsoProd A Y).symm.toLinearEquiv.toLinearMap
    (ModuleCat.biprodIsoProd A Y).symm.toLinearEquiv.surjective
  have hann : Module.annihilator R X = ⊥ := by
    apply le_bot_iff.mp
    intro r hr
    let i : A ⟶ X := biprod.inl
    let p : X ⟶ A := biprod.fst
    have eq : ∀ a : R, p (i a) = a := fun a => ConcreteCategory.congr_hom (biprod.inl_fst (X := A) (Y := Y)) a
    have hz := congrArg p (Module.mem_annihilator.mp hr (i (1 : R)))
    change r = 0
    simpa only [map_smul, map_zero, eq, smul_eq_mul, mul_one] using hz
  refine ⟨X, finiteX, by rw [Module.support_eq_zeroLocus, hann, PrimeSpectrum.zeroLocus_bot], ?_, ?_⟩
  · intro i hi hb
    have := hR i hi
    have := hgap i hi hb
    exact Ext.addEquivBiprod.injective.subsingleton
  · apply not_subsingleton_iff_nontrivial.mp
    intro h
    have : Subsingleton (Ext M A (n + 1) × Ext M Y (n + 1)) :=
      Ext.addEquivBiprod.surjective.subsingleton
    let p : Ext M A (n + 1) × Ext M Y (n + 1) → Ext M Y (n + 1) := Prod.snd
    have surj : Function.Surjective p := Prod.snd_surjective
    exact (not_subsingleton_iff_nontrivial.mpr hnon) surj.subsingleton

/-- Under the two ARC vanishings, one finite Ext test on full-support targets
suffices, provided it holds uniformly for every such finitely generated target. -/
theorem projective_iff_ext_gap_closes_on_full_support [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) :
    Module.Projective R M ↔ ∃ n : ℕ, ∀ X : ModuleCat.{u} R, Module.Finite R X →
      Module.support R X = Set.univ →
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) → Subsingleton (Ext M X (n + 1)) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, fun X _ _ _ => Ext.subsingleton_of_projective M X 0⟩
  · rintro ⟨n, h⟩
    by_contra hnp
    obtain ⟨X, hfin, hsupp, hgap, hnon⟩ :=
      exists_full_support_target_with_first_nonzero_ext M hnp hR hM n
    exact (not_subsingleton_iff_nontrivial.mpr hnon) (h X hfin hsupp hgap)

end

/-! ## Partial results from the June 2025 math.CT survey -/

section

variable {R : Type u} [CommRing R]

private noncomputable abbrev dualInflation (M : ModuleCat.{u} R) :=
  (ModuleCat.restrictScalars (TrivSqZeroExt.fstHom R R R).toRingHom).obj M

private noncomputable abbrev dualAug (R : Type u) [CommRing R] := dualInflation (ModuleCat.of R R)

private noncomputable def dualInclusion : dualAug R →ₗ[TrivSqZeroExt R R] TrivSqZeroExt R R where
  toFun := fun (r : R) => (TrivSqZeroExt.inr r : TrivSqZeroExt R R)
  map_add' := fun (x y : R) => TrivSqZeroExt.inr_add R x y
  map_smul' := fun (s : TrivSqZeroExt R R) (r : R) => by
    change (TrivSqZeroExt.inr (s.fst * (r : R)) : TrivSqZeroExt R R) = s * TrivSqZeroExt.inr (r : R)
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, smul_eq_mul]

private noncomputable def dualProjection : TrivSqZeroExt R R →ₗ[TrivSqZeroExt R R] dualAug R where
  toFun := TrivSqZeroExt.fst
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private theorem dualAugExact : Function.Exact (dualInclusion (R := R)) dualProjection := by
  intro s
  change s.fst = (0 : R) ↔ ∃ r : R, (TrivSqZeroExt.inr r : TrivSqZeroExt R R) = s
  exact ⟨fun h => ⟨s.snd, TrivSqZeroExt.ext h.symm rfl⟩,
    fun ⟨r, hr⟩ => (congrArg TrivSqZeroExt.fst hr).symm⟩

private noncomputable abbrev dualAugSequence (R : Type u) [CommRing R] :=
  ModuleCat.shortComplexOfCompEqZero (R := TrivSqZeroExt R R) (M := dualAug R)
    (N := TrivSqZeroExt R R) (L := dualAug R) (dualInclusion (R := R)) (dualProjection (R := R))
    (dualAugExact (R := R)).linearMap_comp_eq_zero

private theorem dualAugShortExact : (dualAugSequence R).ShortExact :=
  ModuleCat.shortComplex_shortExact _ dualAugExact TrivSqZeroExt.inr_injective
    (fun r => ⟨TrivSqZeroExt.inl r, rfl⟩)

/-- Precomposition by the augmentation extension is injective in every degree
on Ext from the inflated base ring into any inflated target. -/
private theorem dualAug_connecting_detects (N : ModuleCat.{u} R) (n : ℕ)
    (z : Ext (dualAug R) (dualInflation N) n)
    (hz : (dualAugShortExact (R := R)).extClass.comp z (add_comm 1 n) = 0) : z = 0 := by
  let T := dualAugSequence R
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ dualAugShortExact _ z (add_comm 1 n) hz
  cases n with
  | succ k =>
    have : Projective T.X₂ := inferInstanceAs (Projective (ModuleCat.of (TrivSqZeroExt R R) (TrivSqZeroExt R R)))
    rw [Ext.eq_zero_of_projective y, Ext.comp_zero]
  | zero =>
    rw [← Ext.mk₀_homEquiv₀_apply y, Ext.mk₀_comp_mk₀]
    have eq : T.f ≫ Ext.homEquiv₀ y = 0 := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (r : R) => ?_
      let g := (Ext.homEquiv₀ y).hom
      have hsm := g.map_smul (TrivSqZeroExt.inr r : TrivSqZeroExt R R) (1 : TrivSqZeroExt R R)
      change g (TrivSqZeroExt.inr r * 1) = (0 : R) • (g 1 : N) at hsm
      change g (TrivSqZeroExt.inr r : TrivSqZeroExt R R) = 0
      simpa only [mul_one, zero_smul] using hsm
    rw [eq, Ext.mk₀_zero]

/-- Over the dual numbers, every ordinary Hom group embeds additively into
each Ext group between inflated modules. The input maps need no finiteness or
projectivity. Compare Liang–Ma–Yang, Example 2.9 (trivial extensions)
[arXiv:2506.02691v2](https://arxiv.org/html/2506.02691v2), and the distinct
induction functor in Theorem 3.5 of [arXiv:2506.00122v2](https://arxiv.org/html/2506.00122v2). -/
theorem exists_injective_hom_to_ext_inflated_dual_numbers (M N : ModuleCat.{u} R) (n : ℕ) :
    let F := ModuleCat.restrictScalars (TrivSqZeroExt.fstHom R R R).toRingHom
    ∃ φ : (M ⟶ N) →+ Ext (F.obj M) (F.obj N) n, Function.Injective φ := by
  let F := ModuleCat.restrictScalars (TrivSqZeroExt.fstHom R R R).toRingHom
  let X := F.obj M
  let Y := F.obj N
  let _ := squareZeroTwistModule M (LinearMap.lsmul R M)
  let V := ModuleCat.of (TrivSqZeroExt R R) (M × M)
  let i : X →ₗ[TrivSqZeroExt R R] V :=
    { toFun := fun m => (m, 0)
      map_add' := fun _ _ => Prod.ext rfl (zero_add (0 : M)).symm
      map_smul' := fun (a : TrivSqZeroExt R R) (m : M) => by
        change (a.fst • m, (0 : M)) = (a.fst • m + a.snd • (0 : M), a.fst • (0 : M))
        simp }
  let p : V →ₗ[TrivSqZeroExt R R] X :=
    { toFun := Prod.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hex : Function.Exact i p := by
    rintro ⟨m, y⟩
    change y = 0 ↔ ∃ z, (z, (0 : M)) = (m, y)
    exact ⟨fun h => ⟨m, by rw [h]⟩, fun ⟨_, h⟩ => (congrArg Prod.snd h).symm⟩
  let T := ModuleCat.shortComplexOfCompEqZero i p hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex (fun _ _ h => congrArg Prod.fst h)
    (fun x => ⟨(0, x), rfl⟩)
  let point (m : M) : dualAug R ⟶ X := F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))
  have natural (m : M) :
      (dualAugShortExact (R := R)).extClass.comp (Ext.mk₀ (point m)) (add_zero 1) =
        (Ext.mk₀ (point m)).comp hT.extClass (zero_add 1) := by
    let mid : (dualAugSequence R).X₂ ⟶ V :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton (TrivSqZeroExt R R) V ((0 : M), m))
    let f : dualAugSequence R ⟶ T :=
      { τ₁ := point m, τ₂ := mid, τ₃ := point m
        comm₁₂ := by
          apply ModuleCat.hom_ext
          refine LinearMap.ext fun (r : R) => ?_
          change (r • m, (0 : M)) = ((0 : R) • (0 : M) + r • m, (0 : R) • m)
          simp
        comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
    exact ShortComplex.ShortExact.extClass_naturality dualAugShortExact hT f
  have detected (k : ℕ) : ∃ φ : (M ⟶ N) →+ Ext X Y k,
      ∀ (g : M ⟶ N) (m : M), (Ext.mk₀ (point m)).comp (φ g) (zero_add k) = 0 → g m = 0 := by
    induction k with
    | zero =>
      refine ⟨Ext.addEquiv₀.symm.toAddMonoidHom.comp F.mapAddHom, ?_⟩
      intro g m h
      change (Ext.mk₀ (point m)).comp (Ext.mk₀ (F.map g)) _ = 0 at h
      rw [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at h
      have eq := ConcreteCategory.congr_hom h (1 : R)
      change g ((1 : R) • m) = 0 at eq
      simpa using eq
    | succ k ih =>
      obtain ⟨φ, hφ⟩ := ih
      refine ⟨(hT.extClass.precomp Y (add_comm 1 k)).comp φ, ?_⟩
      intro g m h
      apply hφ g m
      apply dualAug_connecting_detects N k
      rw [← Ext.comp_assoc_of_second_deg_zero, natural m]
      exact (Ext.comp_assoc (Ext.mk₀ (point m)) hT.extClass (φ g) (zero_add _) (add_comm 1 k)
        (by omega : 0 + 1 + k = k + 1)).trans h
  obtain ⟨φ, hφ⟩ := detected n
  refine ⟨φ, (injective_iff_map_eq_zero _).2 fun g hg => ?_⟩
  ext m
  exact hφ g m (by rw [hg, Ext.comp_zero])

/-- Every degree of self-Ext is nonzero for a nonzero inflated module over the
dual numbers, including when the base module has infinite projective dimension. -/
theorem nontrivial_self_ext_all_degrees_inflated_dual_numbers (M : ModuleCat.{u} R)
    [Nontrivial M] (n : ℕ) :
    let X := (ModuleCat.restrictScalars (TrivSqZeroExt.fstHom R R R).toRingHom).obj M
    Nontrivial (Ext X X n) := by
  obtain ⟨φ, hφ⟩ := exists_injective_hom_to_ext_inflated_dual_numbers M M n
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  have eq : 𝟙 M = 0 := hφ (h.elim _ _)
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (ConcreteCategory.congr_hom eq m)

open scoped TensorProduct in
/-- Induction to the dual numbers preserves and reflects each positive self-Ext
vanishing. For the same nonzero module, inflation along the augmentation gives
nonzero self-Ext in that degree. Compare the tensor functor in Theorem 3.5 of
[arXiv:2506.00122v2](https://arxiv.org/html/2506.00122v2). -/
theorem induced_and_inflated_dual_numbers_self_ext [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M] (n : ℕ) :
    let S := TrivSqZeroExt R R
    let P := ModuleCat.of S (S ⊗[R] M)
    let X := (ModuleCat.restrictScalars (TrivSqZeroExt.fstHom R R R).toRingHom).obj M
    (Subsingleton (Ext P P (n + 1)) ↔ Subsingleton (Ext M M (n + 1))) ∧
      Nontrivial (Ext X X (n + 1)) := by
  have : Nontrivial R := Module.nontrivial R M
  let e : (R × R) ≃ₗ[R] TrivSqZeroExt R R :=
    { toFun := fun x => x, invFun := fun x => x
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : Module.Free R (TrivSqZeroExt R R) := Module.Free.of_equiv e
  exact ⟨subsingleton_ext_baseChange_iff (TrivSqZeroExt R R) M M n,
    nontrivial_self_ext_all_degrees_inflated_dual_numbers M (n + 1)⟩

/-- Formal unramifiedness of the split augmentation coexists with failure of
surjectivity of self-Ext comparison, in any degree in which base self-Ext
vanishes. Compare Lemay–Vooys on the relative cotangent sequence
[arXiv:2506.07874v3](https://arxiv.org/html/2506.07874v3). -/
theorem dual_augmentation_unramified_and_ext_not_surjective
    (M : ModuleCat.{u} R) [Nontrivial M] (n : ℕ) [Subsingleton (Ext M M (n + 1))] :
    let π := (TrivSqZeroExt.fstHom R R R).toRingHom
    letI := π.toAlgebra
    Algebra.FormallyUnramified (TrivSqZeroExt R R) R ∧
      ¬ Function.Surjective ((ModuleCat.restrictScalars π).mapExtAddHom M M (n + 1)) := by
  let π := (TrivSqZeroExt.fstHom R R R).toRingHom
  let := π.toAlgebra
  let X := (ModuleCat.restrictScalars π).obj M
  have : Nontrivial (Ext X X (n + 1)) := nontrivial_self_ext_all_degrees_inflated_dual_numbers M _
  refine ⟨Algebra.FormallyUnramified.of_surjective (Algebra.ofId (TrivSqZeroExt R R) R)
    (fun r => ⟨TrivSqZeroExt.inl r, rfl⟩), fun h => not_subsingleton (Ext X X _) h.subsingleton⟩

/-- A map with lifting for every finitely presented module
induces a surjection on ordinary Ext from a finite module in every degree.
Compare the finitely presentable test for purity in Positselski
[arXiv:2506.13374v4](https://arxiv.org/abs/2506.13374v4). -/
theorem surjective_ext_of_finitely_presented_lifting [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] {B C : ModuleCat.{u} R} (p : B ⟶ C)
    (lift : ∀ (F : ModuleCat.{u} R) [Module.FinitePresentation R F] (f : F ⟶ C),
      ∃ g : F ⟶ B, g ≫ p = f) (n : ℕ) :
    Function.Surjective (fun z : Ext M B n => z.comp (Ext.mk₀ p) (add_zero n)) := by
  obtain ⟨K, hfin, hK⟩ := exists_finiteFreeSyzygy M n
  have : Module.FinitePresentation R K := Module.finitePresentation_of_finite _ _
  obtain ⟨δ, hδ⟩ := hK.exists_universal_ext
  intro z
  obtain ⟨v, hv⟩ := hδ C 0 (add_zero n) z
  obtain ⟨g, hg⟩ := lift K (Ext.homEquiv₀ v)
  refine ⟨δ.comp (Ext.mk₀ g) (add_zero n), ?_⟩
  dsimp only
  rwa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hg, Ext.mk₀_homEquiv₀_apply]

/-- A target sequence admitting all finite lifts has zero connecting maps
from every finite source in all degrees. -/
theorem connecting_zero_of_finitely_presented_lifting [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] {T : ShortComplex (ModuleCat.{u} R)}
    (hT : T.ShortExact)
    (lift : ∀ (F : ModuleCat.{u} R) [Module.FinitePresentation R F] (f : F ⟶ T.X₃),
      ∃ g : F ⟶ T.X₂, g ≫ T.g = f) {n : ℕ} (z : Ext M T.X₃ n) :
    z.comp hT.extClass rfl = 0 := by
  obtain ⟨y, rfl⟩ := surjective_ext_of_finitely_presented_lifting M T.g lift n z
  rw [Ext.comp_assoc_of_second_deg_zero, hT.comp_extClass, Ext.comp_zero]

/-- For a short exact sequence, all these connecting maps vanish precisely
when every map from a finitely presented module lifts across the epimorphism. -/
theorem finite_lifting_iff_all_ext_connecting_zero [IsNoetherianRing R]
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) :
    (∀ (F : ModuleCat.{u} R) [Module.FinitePresentation R F] (f : F ⟶ T.X₃),
      ∃ g : F ⟶ T.X₂, g ≫ T.g = f) ↔
    ∀ (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) (z : Ext M T.X₃ n),
      z.comp hT.extClass rfl = 0 := by
  constructor
  · intro h M _ n z
    exact connecting_zero_of_finitely_presented_lifting M hT h z
  · intro h M _ f
    obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₃ M hT (Ext.mk₀ f) (zero_add 1) (h M 0 _)
    refine ⟨Ext.homEquiv₀ w, (Ext.mk₀_bijective _ _).injective ?_⟩
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hw

/-- Positive Ext against the ring tests all finite targets of finite projective
dimension. These are precisely the finite modules defining perfect stalk
complexes over a Noetherian ring, the setting of Letz
[arXiv:2506.24038v1](https://arxiv.org/html/2506.24038v1). -/
theorem subsingleton_ext_of_finite_target_finite_pd [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (X : ModuleCat.{u} R) [Module.Finite R X] (d : ℕ) (hd : HasProjectiveDimensionLE X d)
    (j : ℕ) (hj : 0 < j) : Subsingleton (Ext M X j) := by
  induction d generalizing X j with
  | zero =>
    have : Projective X := (projective_iff_hasProjectiveDimensionLE_zero X).2 hd
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R X
    let T := f.shortComplexKer
    have : Epi T.g := (LinearMap.shortExact_shortComplexKer hf).epi_g
    let s : Retract X T.X₂ :=
      ⟨Projective.factorThru (𝟙 X) T.g, T.g, Projective.factorThru_comp (𝟙 X) T.g⟩
    let F := fun _ : Fin k => ModuleCat.of R R
    have e := ModuleCat.biproductIsoPi F
    apply subsingleton_ext_of_summandsOfFiniteSums M (Y := ModuleCat.of R R) _ j (hR j hj)
    exact ⟨k, ⟨s.trans ⟨e.inv, e.hom, e.inv_hom_id⟩⟩⟩
  | succ d ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R X
    let K := ModuleCat.of R f.ker
    have hK : HasProjectiveDimensionLE K d :=
      ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff d inferInstance).1 hd
    exact (subsingleton_ext_kernel_succ_iff_of_two_degrees M X (hR j hj) (hR _ (by omega)) f hf).1
      (ih K hK (j + 1) (by omega))

/-- The full-support targets of the July construction can all be required to
have infinite projective dimension. -/
theorem exists_full_support_infinite_pd_target_with_ext_gap [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) (n : ℕ) :
    ∃ X : ModuleCat.{u} R, Module.Finite R X ∧ Module.support R X = Set.univ ∧
      (∀ d, ¬ HasProjectiveDimensionLE X d) ∧
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) ∧ Nontrivial (Ext M X (n + 1)) := by
  obtain ⟨X, hfin, hsupp, hgap, hnon⟩ :=
    exists_full_support_target_with_first_nonzero_ext M hnp hR hM n
  exact ⟨X, hfin, hsupp, fun d hd => (not_subsingleton_iff_nontrivial.mpr hnon)
    (subsingleton_ext_of_finite_target_finite_pd M hR X d hd _ (by omega)), hgap, hnon⟩

/-- A uniform finite test in one parity on the full-support infinite-pd targets
suffices for ARC. The start and width are independent of the target.
Bergh–Jorgensen–Thompson, Theorem 6.11
[arXiv:2506.02437v1](https://arxiv.org/html/2506.02437v1), gives a high-degree
vanishing criterion for a fixed pair under multiplicity hypotheses. -/
theorem projective_iff_uniform_parity_test_on_full_support [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ j > 0, Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j > 0, Subsingleton (Ext M M j)) :
    Module.Projective R M ↔ ∃ b k : ℕ, 0 < k ∧
      ∀ (X : ModuleCat.{u} R) [Module.Finite R X], Module.support R X = Set.univ →
        (∀ d, ¬ HasProjectiveDimensionLE X d) →
        (∀ t < k, Subsingleton (Ext M X (b + 1 + 2 * t))) →
        Subsingleton (Ext M X (b + 1 + 2 * k)) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, 1, by decide, fun X _ _ _ _ => Ext.subsingleton_of_projective M X 2⟩
  · rintro ⟨b, k, _, h⟩
    by_contra hnp
    obtain ⟨X, hfin, hsupp, hinf, hgap, hnon⟩ :=
      exists_full_support_infinite_pd_target_with_ext_gap M hnp hR hM (b + 2 * k)
    apply (not_subsingleton_iff_nontrivial.mpr hnon)
    have ht := h X hsupp hinf (fun t ht => hgap _ (by omega) (by omega))
    simpa only [show b + 1 + 2 * k = b + 2 * k + 1 by omega] using ht

end

/-! ## Partial results from the May 2025 math.CT survey -/

section

variable {R : Type u} [CommRing R]

/-- The local projective-dimension bound for a finite module cuts out an open
set. Compare Dey–Liu–Shaul, Theorem 3.18, on levels of compact objects
[arXiv:2505.14353](https://arxiv.org/html/2505.14353v1). -/
theorem isOpen_local_projectiveDimensionLE [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    IsOpen {p : PrimeSpectrum R | HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) d} := by
  induction d generalizing M with
  | zero =>
    have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    convert Module.isOpen_freeLocus (R := R) (M := M) using 1
    ext p
    let S := p.asIdeal.primeCompl
    let X := M.localizedModule S
    have : Module.Finite (Localization S) X :=
      Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
    rw [Module.mem_freeLocus_of_isLocalization p (Localization S) X (M.localizedModuleMkLinearMap S)]
    change HasProjectiveDimensionLE X 0 ↔ _
    rw [← projective_iff_hasProjectiveDimensionLE_zero X]
    exact ⟨fun h => by
      have := X.projective_of_module_projective
      exact Module.free_of_flat_of_isLocalRing,
      fun h => X.projective_of_categoryTheory_projective⟩
  | succ d ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    convert ih T.X₁ using 1
    ext p
    let F := ModuleCat.localizedModuleFunctor.{u} p.asIdeal.primeCompl
    exact (hT.map_of_exact F).hasProjectiveDimensionLT_X₃_iff d (F.projective_obj _)

/-- For a fixed finite module, one bound covers all stalks of finite projective
dimension, even when the dimensions of the ambient local rings are unbounded.
Compare the ascending opens in Dey–Liu–Shaul, Corollary 3.20. -/
theorem exists_uniform_local_finite_pd_bound [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ d : ℕ, ∀ p : PrimeSpectrum R,
      (∃ e, HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) e) ↔
        HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) d := by
  let U : ℕ →o TopologicalSpace.Opens (PrimeSpectrum R) :=
    { toFun := fun d => ⟨_, isOpen_local_projectiveDimensionLE M d⟩
      monotone' := fun a b hab p (hp : HasProjectiveDimensionLE _ a) =>
        hasProjectiveDimensionLT_of_ge _ (a + 1) (b + 1) (by omega) }
  obtain ⟨d, hd⟩ := WellFoundedGT.monotone_chain_condition U
  refine ⟨d, fun p => ⟨?_, fun hp => ⟨d, hp⟩⟩⟩
  rintro ⟨e, he⟩
  change p ∈ U d
  rw [hd (max d e) (le_max_left _ _)]
  exact U.monotone (le_max_right d e) he

/-- An infinite projective dimension is already infinite at one maximal ideal.
At this same ideal every positive residue-field Ext is nonzero. -/
theorem exists_maximal_all_residueField_ext_of_infinite_pd [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (h : ∀ d, ¬ HasProjectiveDimensionLE M d) :
    ∃ m : MaximalSpectrum R, ∀ d : ℕ,
      let A := Localization.AtPrime m.asIdeal
      Nontrivial (Ext (M.localizedModule m.asIdeal.primeCompl) (ModuleCat.of A (IsLocalRing.ResidueField A)) (d + 1)) := by
  obtain ⟨b, hb⟩ := exists_uniform_local_finite_pd_bound M
  obtain ⟨m, hm⟩ : ∃ m : MaximalSpectrum R, ¬ HasProjectiveDimensionLE (M.localizedModule m.1.primeCompl) b := by
    simpa only [M.hasProjectiveDimensionLE_iff_forall_maximalSpectrum b, not_forall] using h b
  refine ⟨m, fun d => ?_⟩
  let S := m.asIdeal.primeCompl
  have : Module.Finite (Localization S) (M.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
  exact not_subsingleton_iff_nontrivial.mp fun hz =>
    hm ((hb ⟨m.asIdeal, m.isMaximal.isPrime⟩).1 ⟨d, (projectiveDimensionLE_iff_ext_residueField _ d).2 hz⟩)

/-- If a finite source is orthogonal to the ring and a positive Ext to a
finite target survives, at one closed point the same Ext group survives and both
modules have nonzero residue-field Ext there in every positive degree. -/
theorem exists_maximal_common_residueField_obstruction [IsNoetherianRing R]
    (M X : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R X]
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) (n : ℕ)
    (hn : Nontrivial (Ext M X (n + 1))) :
    ∃ m : MaximalSpectrum R,
      let S := m.asIdeal.primeCompl
      let A := Localization S
      let k := ModuleCat.of A (IsLocalRing.ResidueField A)
      Nontrivial (Ext (M.localizedModule S) (X.localizedModule S) (n + 1)) ∧
      ∀ d : ℕ, Nontrivial (Ext (M.localizedModule S) k (d + 1)) ∧
        Nontrivial (Ext (X.localizedModule S) k (d + 1)) := by
  obtain ⟨m, hm⟩ := not_forall.mp (fun h => (not_subsingleton_iff_nontrivial.mpr hn)
    ((subsingleton_ext_iff_localized_maximal M X n).2 h))
  let S := m.asIdeal.primeCompl
  let A := Localization S
  let Y := M.localizedModule S
  let Z := X.localizedModule S
  have : Module.Finite A Y := Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
  have : Module.Finite A Z := Module.Finite.of_isLocalizedModule S (X.localizedModuleMkLinearMap S)
  have hA (i : ℕ) (hi : 0 < i) : Subsingleton (Ext Y (ModuleCat.of A A) i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact subsingleton_ext_ring_localized S M j (hR _ hi)
  have hnf : ¬ Module.Free A Y := by
    intro h
    have : Projective Y := Y.projective_of_categoryTheory_projective
    exact hm (Ext.subsingleton_of_projective Y Z n)
  refine ⟨m, not_subsingleton_iff_nontrivial.mp hm, fun d => ⟨nontrivial_ext_residueField_of_nonfree Y hA hnf d, ?_⟩⟩
  exact not_subsingleton_iff_nontrivial.mp fun hz => hm
    (subsingleton_ext_of_finite_target_finite_pd Y hA Z d
      ((projectiveDimensionLE_iff_ext_residueField Z d).2 hz) _ (by omega))

/-- For a finite source, testing a single positive Ext degree against the ring
is equivalent to testing that degree against every flat module, with no
finiteness assumption on the target. See Cortés-Izurdiaga, §5
[arXiv:2505.07742](https://arxiv.org/abs/2505.07742). -/
theorem subsingleton_ext_ring_iff_all_flat_targets [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R R) (n + 1)) ↔
      ∀ (F : ModuleCat.{u} R) [Module.Flat R F], Subsingleton (Ext M F (n + 1)) := by
  refine ⟨fun h F _ => ?_, fun h => h (ModuleCat.of R R)⟩
  obtain ⟨K, hfin, hK⟩ := exists_finiteFreeSyzygy M (n + 1)
  have : Module.FinitePresentation R K := Module.finitePresentation_of_finite R K
  apply (hK.ext_iff_maps_factor_through_free F h).2
  intro a
  obtain ⟨k, b, c, hc⟩ := Module.Flat.exists_factorization_of_finitePresentation a.hom
  let e := Finsupp.linearEquivFunOnFinite R R (Fin k)
  refine ⟨k, ModuleCat.ofHom (e.toLinearMap ∘ₗ b), ModuleCat.ofHom (c ∘ₗ e.symm.toLinearMap), ?_⟩
  apply ModuleCat.hom_ext
  ext x
  simpa [e] using (DFunLike.congr_fun hc x).symm

/-- A target with a flat resolution of length d only needs d+1 consecutive
vanishings against the ring. The target and its flat resolution terms may all
be infinitely generated. -/
theorem subsingleton_ext_of_flat_resolution_window [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] {X : ModuleCat.{u} R} {d : ℕ}
    (hX : ObjectProperty.hasFiniteResolutionOfLength (fun F : ModuleCat.{u} R => Module.Flat R F) d X)
    (n : ℕ) (hR : ∀ i, n ≤ i → i ≤ n + d → Subsingleton (Ext M (ModuleCat.of R R) (i + 1))) :
    Subsingleton (Ext M X (n + 1)) := by
  induction hX generalizing n with
  | zero X flat =>
    exact (subsingleton_ext_ring_iff_all_flat_targets M n).1 (hR n le_rfl (by omega)) X
  | succ T d hT flat _ ih =>
    have : Subsingleton (Ext M T.X₂ (n + 1)) :=
      (subsingleton_ext_ring_iff_all_flat_targets M n).1 (hR n le_rfl (by omega)) T.X₂
    have : Subsingleton (Ext M T.X₁ (n + 2)) :=
      ih (n + 1) fun i h₁ h₂ => hR i (by omega) (by omega)
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.covariant_sequence_exact₃ M hT x rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim v 0, Ext.zero_comp]

/-- Positive Ext from the augmentation module of the dual numbers vanishes
exactly when multiplication by ε has kernel equal to its image on the
coefficient module. The coefficients may have nonzero ε-action.
Compare Canonaco–Neeman–Stellari on the field case
[arXiv:2505.10374](https://arxiv.org/abs/2505.10374) and the augmentation in
Lanfranchi–Lemay, Example 3.15 [arXiv:2505.09080](https://arxiv.org/html/2505.09080v2). -/
theorem subsingleton_ext_dual_augmentation_iff_exact
    (N : ModuleCat.{u} (TrivSqZeroExt R R)) (n : ℕ) :
    let S := TrivSqZeroExt R R
    let A := (ModuleCat.restrictScalars (TrivSqZeroExt.fstHom R R R).toRingHom).obj (ModuleCat.of R R)
    let ε : S := TrivSqZeroExt.inr (1 : R)
    Subsingleton (Ext A N (n + 1)) ↔ Function.Exact (fun x : N => ε • x) (fun x : N => ε • x) := by
  let S := TrivSqZeroExt R R
  let ε : S := TrivSqZeroExt.inr (1 : R)
  let T := dualAugSequence R
  have : Projective T.X₂ := inferInstanceAs (Projective (ModuleCat.of S S))
  change Subsingleton (Ext T.X₃ N (n + 1)) ↔ Function.Exact _ _
  induction n with
  | succ n ih => exact (ext_succ_iff_kernel N dualAugShortExact n).trans ih
  | zero =>
    rw [ext_one_iff_extend N dualAugShortExact]
    have hr (r : R) : ((TrivSqZeroExt.inl r : S) * ε) = TrivSqZeroExt.inr r := by
      simpa only [smul_eq_mul, mul_one] using TrivSqZeroExt.inl_mul_inr r (1 : R)
    have hε : ε * ε = 0 := TrivSqZeroExt.inr_mul_inr R _ _
    constructor
    · intro lift y
      constructor
      · intro hy
        change ε • y = 0 at hy
        have hact (s : S) : s • y = (TrivSqZeroExt.inl s.fst : S) • y := by
          calc
            _ = ((TrivSqZeroExt.inl s.fst : S) + TrivSqZeroExt.inr s.snd) • y :=
              congrArg (fun a : S => a • y) (TrivSqZeroExt.inl_fst_add_inr_snd_eq s).symm
            _ = _ := by rw [add_smul, ← hr, mul_smul, hy, smul_zero, add_zero]
        let f : dualAug R →ₗ[S] N :=
          { toFun := fun (r : R) => (TrivSqZeroExt.inl r : S) • y
            map_add' := fun (r t : R) => by
              change (TrivSqZeroExt.inl (r + t : R) : S) • y = _
              rw [TrivSqZeroExt.inl_add R r t, add_smul]
            map_smul' := fun (s : S) (r : R) => by
              change (TrivSqZeroExt.inl (s.fst * r) : S) • y =
                s • ((TrivSqZeroExt.inl r : S) • y)
              rw [smul_comm s, hact s, mul_comm s.fst r, TrivSqZeroExt.inl_mul R r s.fst, mul_smul] }
        obtain ⟨g, hg⟩ := lift (ModuleCat.ofHom f)
        refine ⟨g.hom (1 : S), ?_⟩
        have eq := ConcreteCategory.congr_hom hg (1 : R)
        change g.hom ε = (TrivSqZeroExt.inl (1 : R) : S) • y at eq
        have hs := g.hom.map_smul ε (1 : S)
        change g.hom (ε * 1) = ε • g.hom (1 : S) at hs
        rw [mul_one] at hs
        exact hs.symm.trans (by simpa only [TrivSqZeroExt.inl_one, one_smul] using eq)
      · rintro ⟨x, rfl⟩
        change ε • (ε • x) = 0
        rw [← mul_smul, hε]
        exact zero_smul S x
    · intro h f
      have eq : ε • f.hom (1 : R) = 0 := by
        have hs := f.hom.map_smul ε (1 : R)
        change f.hom ((0 : R) * 1) = ε • f.hom (1 : R) at hs
        exact hs.symm.trans ((congrArg (fun r : R => f.hom r) (zero_mul (1 : R))).trans f.hom.map_zero)
      obtain ⟨x, hx⟩ := (h _).1 eq
      change ε • x = f.hom (1 : R) at hx
      refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton S N x), ?_⟩
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (r : R) => ?_
      change (TrivSqZeroExt.inr r : S) • x = f.hom r
      rw [← hr, mul_smul, hx]
      have hs := f.hom.map_smul (TrivSqZeroExt.inl r : S) (1 : R)
      change f.hom (r * 1) = (TrivSqZeroExt.inl r : S) • f.hom (1 : R) at hs
      exact hs.symm.trans (congrArg (fun t : R => f.hom t) (mul_one r))

end

/-! ## Partial results from the April 2025 math.CT survey -/

section

variable {R : Type u} [CommRing R]

/-- Over a self-injective commutative local ring every finite faithful module
admits a surjective linear form. This is applied below over annihilator quotients. -/
theorem exists_surjective_dual_of_faithful_self_injective [IsLocalRing R] [Module.Injective R R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [FaithfulSMul R M] :
    ∃ f : M →ₗ[R] R, Function.Surjective f := by
  classical
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let j := LinearMap.toSpanSingleton R (Fin k → M) v
  have hj : Function.Injective j := (injective_iff_map_eq_zero _).2 fun a ha => by
    apply eq_of_smul_eq_smul (α := M)
    intro x
    rw [zero_smul]
    let l := LinearMap.lsmul R M a
    have hl : Submodule.span R (Set.range v) ≤ l.ker := Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact congrFun ha i
    exact hl (hv ▸ Submodule.mem_top)
  obtain ⟨p, hp⟩ := Module.Injective.out j hj (LinearMap.id : R →ₗ[R] R)
  have hsum : ∑ i, p (Pi.single i (v i)) = 1 := by
    rw [← map_sum, Finset.univ_sum_single]
    simpa [j] using hp 1
  obtain ⟨i, _, hi⟩ := IsLocalRing.exists_of_isUnit_sum (hsum ▸ isUnit_one)
  let f := p.comp (LinearMap.single R (fun _ : Fin k => M) i)
  exact ⟨f, LinearMap.range_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ ⟨v i, rfl⟩ hi)⟩

/-- If the annihilator quotient of a nonzero finite module over a local ring
is self-injective, that quotient splits off the module over the original ring. -/
theorem exists_retract_self_injective_annihilator_quotient [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    [Module.Injective (R ⧸ Module.annihilator R M) (R ⧸ Module.annihilator R M)] :
    Nonempty (Retract (ModuleCat.of R (R ⧸ Module.annihilator R M)) M) := by
  let I := Module.annihilator R M
  let A := R ⧸ I
  have hp : I ≠ ⊤ := fun h => not_subsingleton M (Module.annihilator_eq_top_iff.mp h)
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hp
  let : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let tor := Module.isTorsionBySet_annihilator R M
  let : Module A M := tor.module
  let : IsScalarTower R A M := tor.isScalarTower
  let : Module.Finite A M := Module.Finite.of_restrictScalars_finite R A M
  let : FaithfulSMul A M := Module.annihilator_eq_bot.mp <| eq_bot_iff.mpr <| by
    intro a ha
    obtain ⟨r, rfl⟩ := (Ideal.Quotient.mk_surjective (I := I)) a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Module.mem_annihilator.mpr fun x => (algebraMap_smul A r x).symm.trans (Module.mem_annihilator.mp ha x)
  obtain ⟨p, hp⟩ := exists_surjective_dual_of_faithful_self_injective (R := A) M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p (LinearMap.id : A →ₗ[A] A) hp
  exact ⟨⟨ModuleCat.ofHom (s.restrictScalars R), ModuleCat.ofHom (p.restrictScalars R),
    ModuleCat.hom_ext (LinearMap.ext fun x => DFunLike.congr_fun hs x)⟩⟩

/-- For a nonzero rigid module over a Noetherian local ring, an Artinian
self-injective annihilator quotient forces faithfulness. -/
theorem annihilator_eq_bot_of_rigid_self_injective_quotient [IsLocalRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    [IsArtinian R (R ⧸ Module.annihilator R M)]
    [Module.Injective (R ⧸ Module.annihilator R M) (R ⧸ Module.annihilator R M)]
    (h : Subsingleton (Ext M M 1)) : Module.annihilator R M = ⊥ := by
  let I := Module.annihilator R M
  obtain ⟨s⟩ := exists_retract_self_injective_annihilator_quotient M
  let : Module.Projective R (R ⧸ I) := projective_artinian_quotient_of_ext_one I
    (subsingleton_self_ext_of_retract s 1 h)
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (fun h => not_subsingleton M (Module.annihilator_eq_top_iff.mp h))
  let : Module.Free R (R ⧸ I) := Module.free_of_flat_of_isLocalRing
  exact Ideal.annihilator_quotient.symm.trans (Module.annihilator_eq_bot.mpr inferInstance)

/-- A single self-Ext detects projectivity over a commutative Artinian local
ring whose proper quotients are self-injective. This is the ring condition
in Blasco, Proposition 2.4(c) and Corollary 2.9
[arXiv:2504.18021v1](https://arxiv.org/html/2504.18021v1). -/
theorem projective_iff_self_ext_one_of_local_self_injective_quotients [IsArtinianRing R] [IsLocalRing R]
    (hQ : ∀ I : Ideal R, I ≠ ⊤ → Module.Injective (R ⧸ I) (R ⧸ I))
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    Module.Projective R M ↔ Subsingleton (Ext M M 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective _ _ 0
  · by_contra hnp
    obtain ⟨X, ⟨s⟩, hi, hX⟩ := exists_indecomposable_nonprojective_retract M hnp
    have : Module.Finite R X := Module.Finite.of_surjective s.r.hom
      (fun x => ⟨s.i x, ConcreteCategory.congr_hom s.retract x⟩)
    have : Nontrivial X := not_subsingleton_iff_nontrivial.mp
      (fun h => hi.1 (ModuleCat.isZero_iff_subsingleton.mpr h))
    let I := Module.annihilator R X
    have hI : I ≠ ⊤ := fun he => not_subsingleton X (Module.annihilator_eq_top_iff.mp he)
    let : Module.Injective (R ⧸ I) (R ⧸ I) := hQ I hI
    obtain ⟨t⟩ := exists_retract_self_injective_annihilator_quotient X
    let : Module.Projective R (R ⧸ I) := projective_artinian_quotient_of_ext_one I
      (subsingleton_self_ext_of_retract (t.trans s) 1 h)
    exact hI (Ideal.Quotient.subsingleton_iff.mp
      (subsingleton_of_projective_quotient_of_indecomposable X hi hX t.r.hom
        (fun x => ⟨t.i x, ConcreteCategory.congr_hom t.retract x⟩)))

/-- Over any commutative Artinian ring whose proper quotients are self-injective,
first self-Ext detects projectivity of every finite module. This includes the
rings classified by Blasco in Theorem 2.10. -/
theorem projective_iff_self_ext_one_of_self_injective_quotients [IsArtinianRing R]
    (hQ : ∀ I : Ideal R, I ≠ ⊤ → Module.Injective (R ⧸ I) (R ⧸ I))
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    Module.Projective R M ↔ Subsingleton (Ext M M 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective _ _ 0
  · suffices hproj : Projective M from M.projective_of_module_projective
    apply (projective_iff_hasProjectiveDimensionLE_zero M).2
    apply (M.hasProjectiveDimensionLE_iff_forall_maximalSpectrum 0).2
    intro m
    let S := m.asIdeal.primeCompl
    let A := Localization S
    have : Module.Finite A (M.localizedModule S) :=
      Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
    have localQ (J : Ideal A) (hJ : J ≠ ⊤) : Module.Injective (A ⧸ J) (A ⧸ J) := by
      let : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
      let q := (Ideal.Quotient.mk J).comp (algebraMap R A)
      have hsur : Function.Surjective q := Ideal.Quotient.mk_surjective.comp
        (IsArtinianRing.localization_surjective S A)
      let e := RingHom.quotientKerEquivOfSurjective hsur
      have := hQ (RingHom.ker q) (RingHom.ker_ne_top q)
      exact Module.Injective.of_ringEquiv e e.toSemilinearEquiv
    have : Module.Projective A (M.localizedModule S) :=
      (projective_iff_self_ext_one_of_local_self_injective_quotients localQ _).2
        (subsingleton_ext_localized S M M 0 h)
    exact (projective_iff_hasProjectiveDimensionLE_zero _).1
      (M.localizedModule S).projective_of_categoryTheory_projective

end

section

variable {R : Type u} [Ring R] {F G : Type u} [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

/-- Exactness of G → F → G at F identifies the first cokernel with the
syzygy of the second. If the middle term in the resulting presentation is
projective, its connecting map is an additive isomorphism in positive degrees. -/
noncomputable def ext_addEquiv_succ_cokernel_of_exact (f : F →ₗ[R] G) (g : G →ₗ[R] F)
    (h : Function.Exact g f) [Module.Projective R G] (N : ModuleCat.{u} R) (n : ℕ) :
    Ext (ModuleCat.of R (F ⧸ g.range)) N (n + 1) ≃+
      Ext (ModuleCat.of R (G ⧸ f.range)) N (n + 2) := by
  let e := (Submodule.quotEquivOfEq g.range f.ker h.linearMap_ker_eq.symm).trans f.quotKerEquivRange
  let i := f.range.subtype.comp e.toLinearMap
  have hex : Function.Exact i f.range.mkQ := by
    intro v
    change f.range.mkQ v = 0 ↔ ∃ z, i z = v
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hv => ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩,
      fun ⟨z, eq⟩ => eq ▸ (e z).property⟩
  let T := ModuleCat.shortComplexOfCompEqZero i f.range.mkQ hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex
    (f.range.injective_subtype.comp e.injective) f.range.mkQ_surjective
  have : Projective T.X₂ := (ModuleCat.of R G).projective_of_categoryTheory_projective
  exact AddEquiv.ofBijective (hT.extClass.precomp N (add_comm 1 (n + 1))) ⟨by
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N z (add_comm 1 (n + 1)) hz
    rw [Ext.eq_zero_of_projective v, Ext.comp_zero], by
    intro z
    exact Ext.contravariant_sequence_exact₃ hT N z (Ext.eq_zero_of_projective _) (add_comm 1 (n + 1))⟩

/-- Two successive dimension shifts in an exact alternating pair of projectives identify ordinary
positive Ext groups additively for every coefficient module. Compare the
two-periodic resolution in Frank–Schulze, introduction
[arXiv:2504.06052v2](https://arxiv.org/pdf/2504.06052v2). -/
noncomputable def ext_addEquiv_two_periodic_cokernel [Module.Projective R F] [Module.Projective R G]
    (f : F →ₗ[R] G) (g : G →ₗ[R] F) (hfg : Function.Exact f g) (hgf : Function.Exact g f)
    (N : ModuleCat.{u} R) (n : ℕ) :
    let M := ModuleCat.of R (G ⧸ f.range)
    Ext M N (n + 1) ≃+ Ext M N (n + 3) :=
  (ext_addEquiv_succ_cokernel_of_exact g f hfg N n).trans (ext_addEquiv_succ_cokernel_of_exact f g hgf N (n + 1))

/-- Any single positive even self-Ext degree detects projectivity of the
cokernel of an exact alternating pair. No vanishing against the ring is needed. -/
theorem projective_iff_even_self_ext_of_exact_pair [Module.Projective R F] [Module.Projective R G]
    (f : F →ₗ[R] G) (g : G →ₗ[R] F) (hfg : Function.Exact f g) (hgf : Function.Exact g f) (n : ℕ) :
    let M := ModuleCat.of R (G ⧸ f.range)
    Module.Projective R M ↔ Subsingleton (Ext M M (2 * (n + 1))) := by
  let M := ModuleCat.of R (G ⧸ f.range)
  induction n with
  | zero => exact projective_iff_self_ext_two_of_exact_pair f g hfg hgf
  | succ n ih =>
    have e := ext_addEquiv_two_periodic_cokernel f g hfg hgf M (2 * n + 1)
    exact ih.trans e.toEquiv.subsingleton_congr

end

section

variable {R : Type u} [CommRing R]

/-- Even self-Ext in any positive even degree detects the projectivity of
the cokernel of a matrix factorization reduced modulo its regular scalar. -/
theorem projective_iff_even_self_ext_of_matrix_factorization (x : R) {F G : Type u}
    [AddCommGroup F] [AddCommGroup G] [Module R F] [Module R G] [Module.Free R F] [Module.Free R G]
    (f : F →ₗ[R] G) (g : G →ₗ[R] F) (hfg : f.comp g = x • LinearMap.id)
    (hgf : g.comp f = x • LinearMap.id) (hx : IsRegular x) (n : ℕ) :
    let A := R ⧸ Ideal.span {x}
    let M := ModuleCat.of A (QuotSMulTop x G ⧸ LinearMap.range (quotientScalarMap x f))
    Module.Projective A M ↔ Subsingleton (Ext M M (2 * (n + 1))) :=
  projective_iff_even_self_ext_of_exact_pair (quotientScalarMap x f) (quotientScalarMap x g)
    (exact_quotientScalarMap_of_factorization x f g hfg hgf (Module.Flat.isSMulRegular_of_isRegular hx))
    (exact_quotientScalarMap_of_factorization x g f hgf hfg (Module.Flat.isSMulRegular_of_isRegular hx)) n

/-- For a hypersurface module with a length-one free presentation over the
ambient ring, restriction is injective on degree-one self-Ext. In degree two
it is injective exactly when the module is projective over the hypersurface.
Compare the degree distinction in Karakikes–Kontogeorgis–Psaroudakis, Remark 4.2
[arXiv:2504.07620v2](https://arxiv.org/html/2504.07620v2). -/
theorem hypersurface_self_ext_restriction_one_two (x : R) (hx : IsRegular x)
    (M : ModuleCat.{u} (R ⧸ Ideal.span {x})) {F G : Type u}
    [AddCommGroup F] [AddCommGroup G] [Module R F] [Module R G] [Module.Free R F] [Module.Free R G]
    (f : F →ₗ[R] G) (hf : Function.Injective f)
    (p : G →ₗ[R] (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M)
    (he : Function.Exact f p) (hp : Function.Surjective p) :
    let A := R ⧸ Ideal.span {x}
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    Function.Injective (U.mapExtAddHom M M 1) ∧
      (Function.Injective (U.mapExtAddHom M M 2) ↔ Module.Projective A M) := by
  let A := R ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module R M := (U.obj M).isModule
  let : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let T := ModuleCat.shortComplexOfCompEqZero f p he.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T he hf hp
  have : Projective T.X₂ := (ModuleCat.of R G).projective_of_categoryTheory_projective
  have : Projective T.X₁ := (ModuleCat.of R F).projective_of_categoryTheory_projective
  have : Subsingleton (Ext (U.obj M) (U.obj M) 2) :=
    (ext_succ_iff_kernel (U.obj M) hT 0).2 (Ext.subsingleton_of_projective T.X₁ _ 0)
  refine ⟨restrictScalars_injective_ext_one _ Ideal.Quotient.mk_surjective M M, ?_⟩
  refine ⟨fun hi => (projective_iff_self_ext_two_of_hypersurface_presentation x hx
    (M := M) f hf p he hp).2 hi.subsingleton, fun h => ?_⟩
  have : Projective M := M.projective_of_categoryTheory_projective
  have := Ext.subsingleton_of_projective M M 1
  exact Function.injective_of_subsingleton _

end

section

open RingTheory.Sequence

variable {R : Type u} [CommRing R]

/-- Quotienting the coefficient module by a weakly regular sequence of length
c uses c+1 consecutive Ext degrees. This is the ordinary-module consequence
of successive regular quotients underlying Bouc–Romero, Theorem 3.6
[arXiv:2504.03240](https://arxiv.org/pdf/2504.03240v1). -/
theorem subsingleton_ext_quotient_regular_sequence_of_window
    (M N : ModuleCat.{u} R) (rs : List R) (hr : IsWeaklyRegular N rs) (j : ℕ)
    (h : ∀ i, j ≤ i → i ≤ j + rs.length → Subsingleton (Ext M N i)) :
    Subsingleton (Ext M (ModuleCat.of R (N ⧸ (Ideal.ofList rs • ⊤ : Submodule R N))) j) := by
  induction rs generalizing N with
  | nil =>
    let e := Submodule.quotEquivOfEqBot (Ideal.ofList ([] : List R) • ⊤ : Submodule R N)
      (by rw [Ideal.ofList_nil, Submodule.bot_smul])
    exact (subsingleton_ext_iso_iff M e.toModuleIso j).2 (h j le_rfl (by simp))
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := (isWeaklyRegular_cons_iff N x xs).1 hr
    let e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner N x xs
    apply (subsingleton_ext_iso_iff M e.toModuleIso j).2
    apply ih (ModuleCat.of R (QuotSMulTop x N)) hxs
    intro i hji hi
    have h₀ := h i hji (by simp only [List.length_cons]; omega)
    have h₁ := h (i + 1) (by omega) (by simp only [List.length_cons]; omega)
    have hT := hx.smulShortComplex_shortExact
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨v, rfl⟩ := Ext.covariant_sequence_exact₃ M hT z rfl
      (@Subsingleton.elim (Ext M N (i + 1)) h₁ _ _)
    rw [h₀.elim v 0, Ext.zero_comp]

/-- A ring-regular sequence gives a uniform Ext test for its quotients of
all flat coefficient modules, including infinitely generated ones. -/
theorem subsingleton_ext_flat_quotient_regular_sequence [IsNoetherianRing R]
    (M F : ModuleCat.{u} R) [Module.Finite R M] [Module.Flat R F]
    (rs : List R) (hr : IsWeaklyRegular R rs) (n : ℕ)
    (hR : ∀ i, n ≤ i → i ≤ n + rs.length → Subsingleton (Ext M (ModuleCat.of R R) (i + 1))) :
    Subsingleton (Ext M (ModuleCat.of R (F ⧸ (Ideal.ofList rs • ⊤ : Submodule R F))) (n + 1)) := by
  have hF : IsWeaklyRegular F rs :=
    ((TensorProduct.lid R F).isWeaklyRegular_congr rs).1 (hr.isWeaklyRegular_rTensor (M₂ := F))
  apply subsingleton_ext_quotient_regular_sequence_of_window M F rs hF
  intro i hlo hhi
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  exact (subsingleton_ext_ring_iff_all_flat_targets M t).1 (hR t (by omega) (by omega)) F

end

/-! ## Partial results from the March 2025 math.CT survey -/

section

variable {R : Type u} [CommRing R]

/-- The cokernel of restriction of linear maps along a projective presentation
computes ordinary first Ext as an additive group. Compare Posur's use of
presentations by Hom functors [arXiv:2503.10524v2](https://arxiv.org/html/2503.10524v2). -/
noncomputable def extOne_addEquiv_cokernel_lcomp (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] :
    Ext T.X₃ N 1 ≃+ ((T.X₁ →ₗ[R] N) ⧸ (T.f.hom.lcomp R N).range) := by
  let δ : (T.X₁ →ₗ[R] N) →+ Ext T.X₃ N 1 :=
    (hT.extClass.precomp N (add_zero 1)).comp
      ((ModuleCat.homAddEquiv.symm.trans Ext.addEquiv₀.symm).toAddMonoidHom)
  have onto : Function.Surjective δ := by
    intro z
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₃ hT N z (Ext.eq_zero_of_projective _) (add_zero 1)
    refine ⟨(Ext.homEquiv₀ v).hom, ?_⟩
    change hT.extClass.comp (Ext.mk₀ (Ext.homEquiv₀ v)) (add_zero 1) = z
    rwa [Ext.mk₀_homEquiv₀_apply]
  have ker : δ.ker = (T.f.hom.lcomp R N).range.toAddSubgroup := by
    ext a
    change hT.extClass.comp (Ext.mk₀ (ModuleCat.ofHom a)) (add_zero 1) = 0 ↔ ∃ b, (T.f.hom.lcomp R N) b = a
    constructor
    · intro ha
      obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hT N (Ext.mk₀ (ModuleCat.ofHom a))
        (add_zero 1) ha
      have eq : T.f ≫ Ext.homEquiv₀ v = ModuleCat.ofHom a :=
        (Ext.mk₀_bijective _ _).injective (by
          simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv)
      exact ⟨(Ext.homEquiv₀ v).hom, congrArg ModuleCat.Hom.hom eq⟩
    · rintro ⟨b, rfl⟩
      change hT.extClass.comp (Ext.mk₀ (T.f ≫ ModuleCat.ofHom b)) (add_zero 1) = 0
      rw [← Ext.mk₀_comp_mk₀]
      exact hT.extClass_comp_assoc _
  exact (QuotientAddGroup.quotientKerEquivOfSurjective δ onto).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq ker)

private theorem localized_lcomp_surjective_iff (S : Submonoid R) {K P : ModuleCat.{u} R}
    [Module.FinitePresentation R K] [Module.FinitePresentation R P] (f : K ⟶ P) (N : ModuleCat.{u} R) :
    Function.Surjective ((ModuleCat.localizedModuleMap S f).hom.lcomp (Localization S) (N.localizedModule S)) ↔
      Subsingleton (LocalizedModule S ((K →ₗ[R] N) ⧸ (f.hom.lcomp R N).range)) := by
  let H (X : ModuleCat.{u} R) := IsLocalizedModule.mapExtendScalars S (X.localizedModuleMkLinearMap S)
    (N.localizedModuleMkLinearMap S) (Localization S)
  let F := ModuleCat.localizedModuleFunctor S
  have eq : ((F.map f).hom.lcomp (Localization S) (N.localizedModule S)).restrictScalars R =
      IsLocalizedModule.map S (H P) (H K) (f.hom.lcomp R N) := by
    apply IsLocalizedModule.ext S (H P) (IsLocalizedModule.map_units (H K))
    apply LinearMap.ext
    intro a
    change (F.map f ≫ F.map (ModuleCat.ofHom a)).hom = _
    rw [← F.map_comp]
    exact (IsLocalizedModule.map_apply S (H P) (H K) (f.hom.lcomp R N) a).symm
  change Function.Surjective (((F.map f).hom.lcomp (Localization S) (N.localizedModule S)).restrictScalars R) ↔ _
  rw [eq]
  exact (IsLocalizedModule.map_surjective_iff_localizedModuleMap_surjective (S := S) (H P) (H K)).trans
    ((f.hom.lcomp R N).localizedMap_surjective_iff_subsingleton_localized_coker S)

/-- One finite module represents a positive Ext group additively and detects
its vanishing after every localization. No projective-dimension bound on
either finite module is needed. -/
theorem exists_finite_module_detecting_localized_ext [IsNoetherianRing R]
    (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N] (n : ℕ) :
    ∃ E : ModuleCat.{u} R, Module.Finite R E ∧ Nonempty (Ext M N (n + 1) ≃+ E) ∧
      ∀ S : Submonoid R, Subsingleton (Ext (M.localizedModule S) (N.localizedModule S) (n + 1)) ↔
        Subsingleton (LocalizedModule S E) := by
  induction n generalizing M with
  | zero =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    have : Module.FinitePresentation R T.X₁ := Module.finitePresentation_of_finite R T.X₁
    let E := ModuleCat.of R ((T.X₁ →ₗ[R] N) ⧸ (T.f.hom.lcomp R N).range)
    refine ⟨E, inferInstance, ⟨extOne_addEquiv_cokernel_lcomp N hT⟩, fun S => ?_⟩
    let F := ModuleCat.localizedModuleFunctor.{u} S
    have : Projective (T.map F).X₂ := F.projective_obj _
    exact (ext_one_iff_surjective_lcomp _ (hT.map_of_exact F)).trans (localized_lcomp_surjective_iff S T.f N)
  | succ n ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    obtain ⟨E, hE, ⟨e⟩, hloc⟩ := ih T.X₁
    let δ := hT.extClass.precomp N (add_comm 1 (n + 1))
    have bij : Function.Bijective δ := ⟨by
      apply (injective_iff_map_eq_zero _).2
      intro z hz
      obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N z (add_comm 1 (n + 1)) hz
      rw [Ext.eq_zero_of_projective v, Ext.comp_zero], by
      intro z
      exact Ext.contravariant_sequence_exact₃ hT N z (Ext.eq_zero_of_projective _) (add_comm 1 (n + 1))⟩
    refine ⟨E, hE, ⟨(AddEquiv.ofBijective δ bij).symm.trans e⟩, fun S => ?_⟩
    let F := ModuleCat.localizedModuleFunctor.{u} S
    have : Projective (T.map F).X₂ := F.projective_obj _
    exact (ext_succ_iff_kernel _ (hT.map_of_exact F) n).trans (hloc S)

end

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- The degree-by-degree vanishing locus of ordinary Ext of finite modules
is Zariski open in the prime spectrum. -/
theorem isOpen_localized_ext_vanishing (M N : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Finite R N] (n : ℕ) :
    IsOpen {p : PrimeSpectrum R | Subsingleton (Ext (M.localizedModule p.asIdeal.primeCompl)
      (N.localizedModule p.asIdeal.primeCompl) (n + 1))} := by
  obtain ⟨E, hfin, _, hE⟩ := exists_finite_module_detecting_localized_ext M N n
  have eq : {p : PrimeSpectrum R | Subsingleton (Ext (M.localizedModule p.asIdeal.primeCompl)
      (N.localizedModule p.asIdeal.primeCompl) (n + 1))} = (Module.support R E)ᶜ := by
    ext p
    exact (hE p.asIdeal.primeCompl).trans Module.notMem_support_iff.symm
  rw [eq, Module.support_eq_zeroLocus]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

private theorem eq_univ_of_patch_dense_subset_open {D U : Set (PrimeSpectrum R)}
    (hd : @Dense _ (constructibleTopology _) D) (hu : IsOpen U) (h : D ⊆ U) :
    U = Set.univ := by
  have hc := (TopologicalSpace.NoetherianSpace.isCompact U).isClosed_constructibleTopology_of_isOpen hu
  exact Set.eq_univ_iff_forall.mpr fun p => (@closure_minimal _ (constructibleTopology _) D U h hc) (hd p)

/-- In a Noetherian prime spectrum every patch-dense set contains each
closed point. In particular, such a test family cannot omit a maximal ideal. -/
theorem mem_patch_dense_of_isMaximal {D : Set (PrimeSpectrum R)}
    (hd : @Dense _ (constructibleTopology _) D) (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) : p ∈ D := by
  by_contra h
  have ho := ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2 hp).isOpen_compl
  have eq := eq_univ_of_patch_dense_subset_open hd ho (Set.subset_compl_singleton_iff.mpr h)
  exact (Set.eq_univ_iff_forall.mp eq p) (Set.mem_singleton p)

/-- A patch-dense family of primes detects each positive ordinary Ext degree.
Compare Balmer–Gallauer's detection of tensor-triangular ideals by patch-dense
sets [arXiv:2503.15274v1](https://arxiv.org/html/2503.15274v1). -/
theorem subsingleton_ext_iff_on_patch_dense (M N : ModuleCat.{u} R)
    [Module.Finite R M] {D : Set (PrimeSpectrum R)}
    (hd : @Dense _ (constructibleTopology _) D) (n : ℕ) :
    Subsingleton (Ext M N (n + 1)) ↔ ∀ p ∈ D, Subsingleton
      (Ext (M.localizedModule p.asIdeal.primeCompl) (N.localizedModule p.asIdeal.primeCompl) (n + 1)) := by
  refine ⟨fun h p _ => subsingleton_ext_localized _ M N n h, fun h => ?_⟩
  apply (subsingleton_ext_iff_localized_maximal M N n).2
  intro m
  let p : PrimeSpectrum R := ⟨m.asIdeal, m.isMaximal.isPrime⟩
  exact h p (mem_patch_dense_of_isMaximal hd p m.isMaximal)

/-- A single finite coefficient module K (the first syzygy) has first Ext
nonzero at precisely the nonfree primes of M. Its Hom presentation supplies a
finite module E with exactly that support and underlying additive group Ext¹(M,K). -/
theorem exists_finite_ext_one_with_support_nonfree_locus
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ K E : ModuleCat.{u} R, Module.Finite R K ∧ Module.Finite R E ∧
      Nonempty (Ext M K 1 ≃+ E) ∧ Module.support R E = (Module.freeLocus R M)ᶜ ∧
      ∀ p : PrimeSpectrum R, p ∈ Module.freeLocus R M ↔ Subsingleton
        (Ext (M.localizedModule p.asIdeal.primeCompl) (K.localizedModule p.asIdeal.primeCompl) 1) := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let T := f.shortComplexKer
  have hT := LinearMap.shortExact_shortComplexKer hf
  obtain ⟨E, hfin, e, hE⟩ := exists_finite_module_detecting_localized_ext M T.X₁ 0
  have detect (p : PrimeSpectrum R) : p ∈ Module.freeLocus R M ↔ Subsingleton
      (Ext (M.localizedModule p.asIdeal.primeCompl) (T.X₁.localizedModule p.asIdeal.primeCompl) 1) := by
    let S := p.asIdeal.primeCompl
    let F := ModuleCat.localizedModuleFunctor S
    let X := M.localizedModule S
    have : Projective (T.map F).X₂ := F.projective_obj _
    have : Module.Finite (Localization S) X := Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
    rw [Module.mem_freeLocus_of_isLocalization p (Localization S) X (M.localizedModuleMkLinearMap S)]
    constructor
    · intro h
      have : Projective X := X.projective_of_categoryTheory_projective
      exact Ext.subsingleton_of_projective X _ 0
    · intro h
      have : Module.Projective (Localization S) X :=
        (projective_iff_extClass_eq_zero (hT.map_of_exact F)).2 (@Subsingleton.elim _ h _ _)
      exact Module.free_of_flat_of_isLocalRing
  refine ⟨T.X₁, E, inferInstance, hfin, e, ?_, detect⟩
  ext p
  change p ∈ Module.support R E ↔ p ∉ Module.freeLocus R M
  rw [detect p, hE p.asIdeal.primeCompl, ← Module.notMem_support_iff, not_not]

/-- A finite module tested on patch-dense two-periodic stalks is projective
exactly when each tested stalk has a vanishing positive even self-Ext degree.
The degree may depend on the prime. Hennion–Holstein–Robalo study local
matrix-factorization dg categories [arXiv:2503.15198v1](https://arxiv.org/html/2503.15198v1).
Here two-periodicity is an explicit hypothesis on ordinary module presentations. -/
theorem projective_iff_even_self_ext_on_patch_dense_two_periodic_stalks
    (M : ModuleCat.{u} R) [Module.Finite R M] {D : Set (PrimeSpectrum R)}
    (hd : @Dense _ (constructibleTopology _) D)
    (period : ∀ p ∈ D, let A := Localization.AtPrime p.asIdeal
      ∃ (F G : ModuleCat.{u} A) (_ : Module.Projective A F) (_ : Module.Projective A G)
        (f : F →ₗ[A] G) (g : G →ₗ[A] F), Function.Exact f g ∧ Function.Exact g f ∧
          Nonempty (ModuleCat.of A (G ⧸ f.range) ≅ M.localizedModule p.asIdeal.primeCompl)) :
    Module.Projective R M ↔ ∀ p ∈ D, ∃ n : ℕ, let X := M.localizedModule p.asIdeal.primeCompl
      Subsingleton (Ext X X (2 * (n + 1))) := by
  constructor
  · intro h p _
    have : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, subsingleton_ext_localized p.asIdeal.primeCompl M M 1 (Ext.subsingleton_of_projective M M 1)⟩
  · intro h
    have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    apply Module.freeLocus_eq_univ_iff.mp
    apply eq_univ_of_patch_dense_subset_open hd Module.isOpen_freeLocus
    intro p hp
    let A := Localization.AtPrime p.asIdeal
    let X := M.localizedModule p.asIdeal.primeCompl
    obtain ⟨F, G, hF, hG, f, g, hfg, hgf, ⟨e⟩⟩ := period p hp
    obtain ⟨n, hn⟩ := h p hp
    have : Module.Projective A (ModuleCat.of A (G ⧸ f.range)) :=
      (projective_iff_even_self_ext_of_exact_pair f g hfg hgf n).2
        (subsingleton_self_ext_of_retract (Retract.ofIso e) _ hn)
    have : Module.Projective A X := Module.Projective.of_equiv' e.toLinearEquiv
    have : Module.Finite A X := Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl (M.localizedModuleMkLinearMap _)
    apply (Module.mem_freeLocus_of_isLocalization p A X (M.localizedModuleMkLinearMap _)).2
    exact Module.free_of_flat_of_isLocalRing

end

section

variable {R : Type u} [CommRing R]

/-- The finite-sum step of the exchange argument: a summand with local
endomorphism ring already splits off one term. Compare Breaz, Section 4
[arXiv:2503.21216v2](https://arxiv.org/html/2503.21216v2). -/
theorem exists_retract_of_finite_biproduct_of_local_end {P : ModuleCat.{u} R}
    [IsLocalRing (End P)] {ι : Type*} [Fintype ι] (Y : ι → ModuleCat.{u} R)
    (s : Retract P (biproduct Y)) : ∃ i, Nonempty (Retract P (Y i)) := by
  classical
  let a (i : ι) := s.i ≫ biproduct.π Y i
  let b (i : ι) := biproduct.ι Y i ≫ s.r
  let f (i : ι) : End P := .of (a i ≫ b i)
  have total : ∑ i, f i = 1 := by
    apply End.ext
    rw [End.sum_asHom, End.one_asHom]
    calc
      _ = s.i ≫ (∑ i, biproduct.π Y i ≫ biproduct.ι Y i) ≫ s.r := by
        simp only [f, a, b, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = 𝟙 P := by rw [biproduct.total]; simp
  obtain ⟨i, _, hi⟩ := IsLocalRing.exists_of_isUnit_sum (total ▸ isUnit_one : IsUnit (∑ i, f i))
  have : IsIso (a i ≫ b i) := (isUnit_iff_isIso (f i)).mp hi
  exact ⟨i, ⟨⟨a i, b i ≫ inv (a i ≫ b i), by rw [← Category.assoc]; simp⟩⟩⟩

/-- For the Ext obstruction, a common summand of finite powers of the
two stages suffices. It need not split off either individual syzygy. -/
theorem nontrivial_self_ext_of_common_add_syzygy_summand {M A B P : ModuleCat.{u} R} {a b : ℕ}
    (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M (b + 1) B) (hab : a < b + 1)
    (hPA : summandsOfFiniteSums A P) (hPB : summandsOfFiniteSums B P) (hnp : ¬ Module.Projective R P)
    (hR : ∀ i, b + 1 - a ≤ i → i ≤ b + 1 → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Nontrivial (Ext M M (b + 1 - a)) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  have shift := hA.ext_shift_iff (b + 1 - a) (fun i hi hj => hR i hi (by omega))
  rw [show b + 1 - a + a = b + 1 by omega] at shift
  have hMP := subsingleton_ext_of_summandsOfFiniteSums M hPA _ (shift.2 h)
  have factor := (hB.ext_iff_maps_factor_through_free P (hR _ (by omega) le_rfl)).1 hMP
  obtain ⟨k, ⟨r⟩⟩ := hPB
  let F := fun _ : Fin k => B
  have lift (i : Fin k) : ∃ g : B ⟶ Projective.over P, g ≫ Projective.π P = biproduct.ι F i ≫ r.r := by
    obtain ⟨n, f, g, hfg⟩ := factor (biproduct.ι F i ≫ r.r)
    exact ⟨f ≫ Projective.factorThru g (Projective.π P), by simp [Category.assoc, hfg]⟩
  choose g hg using lift
  have eq : biproduct.desc g ≫ Projective.π P = r.r := by
    apply biproduct.hom_ext'
    intro i
    simpa only [biproduct.ι_desc_assoc] using hg i
  let t : Retract P (Projective.over P) := ⟨r.i ≫ biproduct.desc g, Projective.π P, by simp [Category.assoc, eq]⟩
  have : Projective P := t.projective
  exact hnp P.projective_of_module_projective

/-- If t+1 syzygy stages each contain, up to finite direct sums, one of t
nonprojective modules, some self-Ext in degrees
1 through t is nonzero. Only the indicated finite ring-Ext window is used. -/
theorem exists_nontrivial_self_ext_of_finite_syzygy_summand_family
    {M : ModuleCat.{u} R} (b t : ℕ) (K : Fin (t + 1) → ModuleCat.{u} R)
    (hK : ∀ i, IsFiniteFreeSyzygy M (b + i.val) (K i)) (P : Fin t → ModuleCat.{u} R)
    (hnp : ∀ j, ¬ Module.Projective R (P j))
    (hcover : ∀ i, ∃ j, summandsOfFiniteSums (K i) (P j))
    (hR : ∀ j, 0 < j → j ≤ b + t → Subsingleton (Ext M (ModuleCat.of R R) j)) :
    ∃ d, 0 < d ∧ d ≤ t ∧ Nontrivial (Ext M M d) := by
  classical
  choose idx hidx using hcover
  have ordered (i j : Fin (t + 1)) (hlt : i < j) (he : idx i = idx j) :
      ∃ d, 0 < d ∧ d ≤ t ∧ Nontrivial (Ext M M d) := by
    have hi := i.isLt
    have hj := j.isLt
    have hij : i.val < j.val := hlt
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (show b + j.val ≠ 0 by omega)
    have rj : summandsOfFiniteSums (K j) (P (idx i)) := he ▸ hidx j
    exact ⟨c + 1 - (b + i.val), by omega, by omega,
      nontrivial_self_ext_of_common_add_syzygy_summand (hK i) (show IsFiniteFreeSyzygy M (c + 1) (K j) by rw [show c + 1 = b + j.val by omega]; exact hK j) (by omega)
        (hidx i) rj (hnp (idx i)) (fun n hlo hhi => hR n (by omega) (by omega))⟩
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
  exact (lt_or_gt_of_ne hne).elim (fun h => ordered i j h he) (fun h => ordered j i h he.symm)

end

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- The right orthogonal to a finite self-orthogonal generator admits finite
right approximations whose kernels remain in that orthogonal. This is the
ordinary-module construction behind the relative projective generator in
Zhu–Wei, Section 3 [arXiv:2503.00010v1](https://arxiv.org/html/2503.00010v1). -/
theorem exists_right_approximation_preserving_ext_orthogonal
    (G X : ModuleCat.{u} R) [Module.Finite R G] [Module.Finite R X]
    (s : Retract (ModuleCat.of R R) G)
    (hG : ∀ n : ℕ, Subsingleton (Ext G G (n + 1)))
    (hX : ∀ n : ℕ, Subsingleton (Ext G X (n + 1))) :
    ∃ (k : ℕ) (p : biproduct (fun _ : Fin k => G) ⟶ X), Function.Surjective p ∧
      (∀ Y, summandsOfFiniteSums G Y → ∀ f : Y ⟶ X, ∃ g, g ≫ p = f) ∧
      Module.Finite R p.hom.ker ∧
      ∀ n : ℕ, Subsingleton (Ext G (ModuleCat.of R p.hom.ker) (n + 1)) := by
  obtain ⟨k, p, hp, lift⟩ := exists_surjective_right_add_approximation G X s
  let F := fun _ : Fin k => G
  have : Module.Finite R (biproduct F : ModuleCat.{u} R) := Module.Finite.of_surjective
    (ModuleCat.biproductIsoPi F).symm.toLinearEquiv.toLinearMap
    (ModuleCat.biproductIsoPi F).symm.toLinearEquiv.surjective
  have hS := LinearMap.shortExact_shortComplexKer hp
  have middle (n : ℕ) : Subsingleton (Ext G (biproduct F) (n + 1)) := by
    have := hG n
    exact (Ext.addEquivBiproduct G (biproduct.isBilimit F) _).injective.subsingleton
  refine ⟨k, p, hp, lift, inferInstance, ?_⟩
  intro n
  cases n with
  | succ m => exact (subsingleton_ext_iff_of_shortExact_target G hS (m + 1)
      (middle m) (middle (m + 1))).2 (hX m)
  | zero =>
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ G hS z
      (@Subsingleton.elim _ (middle 0) _ _) (zero_add 1)
    have hAdd : summandsOfFiniteSums G G :=
      ⟨1, ⟨⟨biproduct.ι (fun _ : Fin 1 => G) 0, biproduct.π _ 0, biproduct.ι_π_self _ 0⟩⟩⟩
    obtain ⟨g, hg⟩ := lift G hAdd (Ext.homEquiv₀ y)
    have hz : (Ext.mk₀ p).comp hS.extClass (zero_add 1) = 0 := hS.comp_extClass
    rw [← Ext.mk₀_homEquiv₀_apply y, ← hg, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hz, Ext.comp_zero]

/-- Among finite modules in the right Ext orthogonal of G, the relative
projectives are exactly the summands of finite sums of G. For an ARC module
one may take G = R ⊕ M, which is self-orthogonal by the two ARC hypotheses. -/
theorem summandsOfFiniteSums_iff_ext_one_on_right_orthogonal
    (G X : ModuleCat.{u} R) [Module.Finite R G] [Module.Finite R X]
    (s : Retract (ModuleCat.of R R) G) (hG : ∀ n : ℕ, Subsingleton (Ext G G (n + 1)))
    (hX : ∀ n : ℕ, Subsingleton (Ext G X (n + 1))) :
    summandsOfFiniteSums G X ↔ ∀ (Y : ModuleCat.{u} R) [Module.Finite R Y],
      (∀ n : ℕ, Subsingleton (Ext G Y (n + 1))) → Subsingleton (Ext X Y 1) := by
  refine ⟨fun h Y _ hY => subsingleton_ext_of_source_summandsOfFiniteSums Y h 1 (hY 0), ?_⟩
  intro h
  obtain ⟨k, p, hp, _, hfin, hK⟩ := exists_right_approximation_preserving_ext_orthogonal G X s hG hX
  have hS := LinearMap.shortExact_shortComplexKer hp
  have hz : hS.extClass = 0 := @Subsingleton.elim _ (h (ModuleCat.of R p.hom.ker) hK) _ _
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ (𝟙 X)) (zero_add 1) (by simp [hz])
  refine ⟨k, ⟨⟨Ext.homEquiv₀ v, p, (Ext.mk₀_bijective _ _).injective ?_⟩⟩⟩
  change v.comp (Ext.mk₀ p) (add_zero 0) = Ext.mk₀ (𝟙 X) at hv
  simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv

end

/-! ## Partial results from the February 2025 math.CT survey -/

section

open scoped TensorProduct

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Over a quadratic algebra with basis (1, x), every module has an alternating
presentation on its scalar-induced module. Compare the quadratic multiplication
in Espinoza–Im–Khovanov, Section 2 [arXiv:2502.04502v2](https://arxiv.org/html/2502.04502v2).
The presentation is projective when the module is projective over the base. -/
theorem exists_quadratic_presentation_with_conjugation
    (x : A) (e : A ≃ₗ[R] R × R) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module R M] [IsScalarTower R A M] :
    let P := A ⊗[R] M
    ∃ f g : P →ₗ[A] P, Function.Exact f g ∧ Function.Exact g f ∧
      Nonempty (ModuleCat.of A (P ⧸ f.range) ≅ M) ∧
        (algebraMap R A ((e (x * x)).2) - x = x → g = f) := by
  let P := A ⊗[R] M
  let i (m : M) : P := 1 ⊗ₜ[R] m
  let j (m : M) : P := x ⊗ₜ[R] m
  let a := (e (x * x)).1
  let b := (e (x * x)).2
  let y := algebraMap R A b - x
  have repr (s : A) : s = (e s).1 • (1 : A) + (e s).2 • x := by
    apply e.injective
    simp [h₁, hx]
  have normal (z : P) : ∃ m n : M, z = i m + j n := by
    induction z using TensorProduct.inductionOn with
    | tmul s m =>
      refine ⟨(e s).1 • m, (e s).2 • m, ?_⟩
      conv_lhs => rw [repr s, TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    | add z z' hz hz' =>
      obtain ⟨m, n, rfl⟩ := hz
      obtain ⟨m', n', rfl⟩ := hz'
      exact ⟨m + m', n + n', by simp only [i, j, TensorProduct.tmul_add]; abel⟩
  let snd := (TensorProduct.lid R M).toLinearMap.comp (((LinearMap.snd R R R).comp e.toLinearMap).rTensor M)
  have snd_i (m : M) : snd (i m) = 0 := by simp [snd, i, h₁]
  have snd_j (m : M) : snd (j m) = m := by simp [snd, j, hx]
  let d (w : A) : P →ₗ[A] P := x • LinearMap.id - (Algebra.lsmul R R M w).baseChange A
  have di (w : A) (m : M) : d w (i m) = j m - i (w • m) := by
    change x • ((1 : A) ⊗ₜ[R] m) - (Algebra.lsmul R R M w).baseChange A ((1 : A) ⊗ₜ[R] m) = _
    rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  have inject (w : A) {m : M} (h : d w (i m) = 0) : m = 0 := by
    simpa only [di, map_sub, snd_j, snd_i, sub_zero, map_zero] using congrArg snd h
  have shift (w v : A) (hs : w + v = algebraMap R A b) (hp : w * v = algebraMap R A (-a))
      (m : M) : d w (j m) = d w (i (v • m)) := by
    have sq : x * x = a • (1 : A) + b • x := repr _
    have sum : b • m = w • m + v • m := by rw [← algebraMap_smul A b m, ← hs, add_smul]
    have prod : w • v • m = -(a • m) := by rw [← mul_smul, hp, algebraMap_smul, neg_smul]
    rw [di, prod]
    change x • (x ⊗ₜ[R] m) - (Algebra.lsmul R R M w).baseChange A (x ⊗ₜ[R] m) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, sq, TensorProduct.add_tmul, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul, sum, TensorProduct.tmul_add, LinearMap.baseChange_tmul]
    change _ - (x ⊗ₜ[R] (w • m)) = (x ⊗ₜ[R] (v • m)) - (1 : A) ⊗ₜ[R] (-(a • m))
    rw [TensorProduct.tmul_neg]
    abel
  have sum : x + y = algebraMap R A b := by dsimp [y]; ring
  have prod : x * y = algebraMap R A (-a) := by
    have eq := repr (x * x)
    change x * x = a • (1 : A) + b • x at eq
    simp only [Algebra.smul_def, mul_one] at eq
    dsimp [y]
    rw [map_neg]
    linear_combination -eq
  have formula (w v : A) (hs : w + v = algebraMap R A b) (hp : w * v = algebraMap R A (-a))
      (m n : M) : d w (i m + j n) = d w (i (m + v • n)) := by
    rw [map_add, shift w v hs hp]
    simp only [i, TensorProduct.tmul_add, map_add]
  have exactPair (w v : A) (hs : w + v = algebraMap R A b) (hp : w * v = algebraMap R A (-a)) :
      Function.Exact (d w) (d v) := by
    have hs' : v + w = _ := (add_comm v w).trans hs
    have hp' : v * w = _ := (mul_comm v w).trans hp
    intro z
    obtain ⟨m, n, rfl⟩ := normal z
    change d v (i m + j n) = 0 ↔ ∃ s, d w s = i m + j n
    constructor
    · intro h
      have hm := inject v ((formula v w hs' hp' m n).symm.trans h)
      refine ⟨i n, ?_⟩
      rw [di, eq_neg_of_add_eq_zero_left hm]
      simp only [i, TensorProduct.tmul_neg, sub_eq_add_neg, add_comm]
    · rintro ⟨z, hz⟩
      obtain ⟨c, k, rfl⟩ := normal z
      rw [← hz, formula w v hs hp, di, map_sub, shift v w hs' hp', sub_self]
  let p := (LinearMap.id : M →ₗ[R] M).liftBaseChange A
  have pi (m : M) : p (i m) = m := by simp [p, i]
  have pj (m : M) : p (j m) = x • m := by simp [p, j]
  have he : Function.Exact (d x) p := by
    intro z
    obtain ⟨m, n, rfl⟩ := normal z
    change p (i m + j n) = 0 ↔ ∃ s, d x s = i m + j n
    rw [map_add, pi, pj]
    constructor
    · intro h
      exact ⟨i n, by rw [di, eq_neg_of_add_eq_zero_left h]; simp only [i, TensorProduct.tmul_neg, sub_eq_add_neg, add_comm]⟩
    · rintro ⟨z, hz⟩
      obtain ⟨c, k, rfl⟩ := normal z
      have := congrArg p hz
      simpa only [formula x y sum prod, di, map_sub, pj, pi, sub_self, map_add] using this.symm
  let iso := (Submodule.quotEquivOfEq _ _ he.linearMap_ker_eq.symm).trans
    (p.quotKerEquivOfSurjective (fun m => ⟨i m, pi m⟩))
  exact ⟨d x, d y, exactPair x y sum prod, exactPair y x ((add_comm _ _).trans sum)
    ((mul_comm _ _).trans prod), ⟨iso.toModuleIso⟩, fun h => congrArg d h⟩

/-- The alternating presentation on the scalar-induced module of a quadratic algebra. -/
theorem exists_exact_pair_of_quadratic_basis
    (x : A) (e : A ≃ₗ[R] R × R) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module R M] [IsScalarTower R A M] :
    let P := A ⊗[R] M
    ∃ f g : P →ₗ[A] P, Function.Exact f g ∧ Function.Exact g f ∧
      Nonempty (ModuleCat.of A (P ⧸ f.range) ≅ M) := by
  obtain ⟨f, g, hfg, hgf, iso, _⟩ := exists_quadratic_presentation_with_conjugation x e h₁ hx M
  exact ⟨f, g, hfg, hgf, iso⟩

/-- A single positive even self-Ext degree detects projectivity for a module
which is projective over the ground ring of a quadratic algebra. -/
theorem projective_iff_even_self_ext_of_quadratic_basis
    (x : A) (e : A ≃ₗ[R] R × R) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module R M] [IsScalarTower R A M] [Module.Projective R M] (n : ℕ) :
    Module.Projective A M ↔ Subsingleton (Ext M M (2 * (n + 1))) := by
  obtain ⟨f, g, hfg, hgf, ⟨iso⟩⟩ := exists_exact_pair_of_quadratic_basis x e h₁ hx M
  constructor
  · intro h
    have : Projective M := M.projective_of_categoryTheory_projective
    exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · intro h
    have := (projective_iff_even_self_ext_of_exact_pair f g hfg hgf n).2
      (subsingleton_self_ext_of_retract (Retract.ofIso iso) _ h)
    exact Module.Projective.of_equiv' iso.toLinearEquiv

end

section

variable {D A : Type u} [CommRing D] [CommRing A] [Algebra D A]

/-- The coefficient of x in a normalized quadratic basis realizes every
base-linear functional as the coefficient of an A-linear map into A.
This is the elementary Frobenius pairing behind the quadratic case. -/
theorem exists_lift_quadratic_coefficient
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (X : ModuleCat.{u} A) [Module D X] [IsScalarTower D A X] (l : X →ₗ[D] D) :
    ∃ g : X →ₗ[A] A, ∀ m, (e (g m)).2 = l m := by
  let a := (e (x * x)).1
  let b := (e (x * x)).2
  have repr (s : A) : s = (e s).1 • (1 : A) + (e s).2 • x := by apply e.injective; simp [h₁, hx]
  let H : X →ₗ[D] A := e.symm.toLinearMap.comp
    (((l.comp (Algebra.lsmul D D X x)) - b • l).prod l)
  have co (m : X) : e (H m) = (l (x • m) - b * l m, l m) := e.apply_symm_apply _
  have mulx (s : A) : e (x * s) = ((e s).2 * a, (e s).1 + (e s).2 * b) := by
    conv_lhs => rw [repr s, mul_add, mul_smul_comm, mul_one, mul_smul_comm]
    simp [hx, a, b, Prod.ext_iff]
  have comm (m : X) : H (x • m) = x • H m := by
    apply e.injective
    rw [co, smul_eq_mul, mulx, co, ← mul_smul x x m, repr (x * x), add_smul, smul_assoc, smul_assoc, one_smul,
      map_add, map_smul, map_smul]
    ext <;> simp [a, b, smul_eq_mul] <;> ring
  refine ⟨{ __ := H.toAddHom
            map_smul' := fun s m => ?_ }, fun m => congrArg Prod.snd (co m)⟩
  change H (s • m) = s • H m
  rw [repr s, add_smul, add_smul, smul_assoc, smul_assoc, smul_assoc, smul_assoc, one_smul, one_smul,
    map_add, map_smul, map_smul, comm]

private theorem ext_one_restrict_quadratic
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    {T : ShortComplex (ModuleCat.{u} A)} (hT : T.ShortExact) [Projective T.X₂]
    [Projective ((ModuleCat.restrictScalars (algebraMap D A)).obj T.X₂)]
    (h : Subsingleton (Ext T.X₃ (ModuleCat.of A A) 1)) :
    Subsingleton (Ext ((ModuleCat.restrictScalars (algebraMap D A)).obj T.X₃) (ModuleCat.of D D) 1) := by
  let U := ModuleCat.restrictScalars (algebraMap D A)
  let : Module D T.X₁ := (U.obj T.X₁).isModule
  have : IsScalarTower D A T.X₁ := IsScalarTower.of_algebraMap_smul (R := D) (A := A) (M := T.X₁)
    fun _ _ => rfl
  have : Projective (T.map U).X₂ := inferInstanceAs (Projective ((ModuleCat.restrictScalars _).obj T.X₂))
  apply (ext_one_iff_extend _ (hT.map_of_exact U)).2
  intro l
  obtain ⟨g, hg⟩ := exists_lift_quadratic_coefficient x e h₁ hx T.X₁ l.hom
  obtain ⟨L, hL⟩ := (ext_one_iff_extend (ModuleCat.of A A) hT).1 h (ModuleCat.ofHom g)
  let base : (U.obj (ModuleCat.of A A)) →ₗ[D] A :=
    { toFun := fun z => z
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => algebraMap_smul A r (show A from z) }
  let coeff := ((LinearMap.snd D D D).comp e.toLinearMap).comp base
  let c : U.obj (ModuleCat.of A A) ⟶ ModuleCat.of D D :=
    ConcreteCategory.ofHom (C := ModuleCat D) (X := U.obj (ModuleCat.of A A)) (Y := ModuleCat.of D D) coeff
  refine ⟨U.map L ≫ c, ?_⟩
  ext v
  change (e (L (T.f v))).2 = _
  have eq := ConcreteCategory.congr_hom hL v
  exact (congrArg (fun z => (e z).2) eq).trans (hg v)

/-- Over a quadratic algebra with a chosen basis over a Dedekind domain,
vanishing of Ext¹ into the algebra forces projectivity over the base. -/
theorem projective_over_dedekind_of_ext_one_quadratic
    [IsDedekindDomain D] (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] (h : Subsingleton (Ext M (ModuleCat.of A A) 1)) :
    Module.Projective D ((ModuleCat.restrictScalars (algebraMap D A)).obj M) := by
  let U := ModuleCat.restrictScalars (algebraMap D A)
  have : Module.Finite D A := Module.Finite.equiv e.symm
  have : Module.Free D A := Module.Free.of_equiv e.symm
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' A M
  let T := f.shortComplexKer
  have hT := LinearMap.shortExact_shortComplexKer hf
  let coord : (U.obj T.X₂) ≃ₗ[D] (Fin k → A) :=
    { toFun := fun z => z
      invFun := fun z => z
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => by
        funext i
        exact algebraMap_smul A r (z i) }
  have : Module.Free D (U.obj T.X₂) := Module.Free.of_equiv coord.symm
  have : Projective (T.map U).X₂ := (U.obj T.X₂).projective_of_categoryTheory_projective
  have hbase := ext_one_restrict_quadratic x e h₁ hx hT h
  let : Module D M := (U.obj M).isModule
  have : IsScalarTower D A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite D (U.obj M) := Module.Finite.trans A M
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' D (U.obj M)
  have : Module.FinitePresentation D g.ker := Module.finitePresentation_of_finite D g.ker
  exact projective_of_projective_kernel (U.obj M) g hg Module.Flat.projective_of_finitePresentation hbase

end

section

variable {D A : Type u} [CommRing D] [IsDedekindDomain D] [CommRing A] [Algebra D A]

/-- One ring-Ext test and any one positive even self-Ext test suffice for any
finite module over a quadratic algebra with a normalized basis over D. -/
theorem projective_iff_ext_one_and_even_of_quadratic_dedekind_basis
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    Module.Projective A M ↔ Subsingleton (Ext M (ModuleCat.of A A) 1) ∧
      Subsingleton (Ext M M (2 * (n + 1))) := by
  constructor
  · intro h
    have : Projective M := M.projective_of_categoryTheory_projective
    refine ⟨Ext.subsingleton_of_projective M _ 0, ?_⟩
    exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · rintro ⟨ha, hm⟩
    let : Module D M := ((ModuleCat.restrictScalars (algebraMap D A)).obj M).isModule
    have : IsScalarTower D A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Module.Projective D M := projective_over_dedekind_of_ext_one_quadratic x e h₁ hx M ha
    exact (projective_iff_even_self_ext_of_quadratic_basis x e h₁ hx M n).2 hm

end

section

/-- A rank-two free commutative algebra over a local ring admits a basis
whose first vector is the identity. -/
theorem exists_quadratic_basis_of_local {D A : Type u} [CommRing D] [IsLocalRing D]
    [CommRing A] [Algebra D A] (E : A ≃ₗ[D] D × D) :
    ∃ (x : A) (e : A ≃ₗ[D] D × D), e 1 = (1, 0) ∧ e x = (0, 1) := by
  let s := (E 1).1
  let t := (E 1).2
  let v := E.symm (1, 0)
  let w := E.symm (0, 1)
  have h1 : (1 : A) = s • v + t • w := by
    apply E.injective
    simp [v, w, s, t]
  have eq : v = s • (v * v) + t • (v * w) := by
    calc v = v * 1 := (mul_one _).symm
         _ = _ := by conv_lhs => rw [h1, mul_add, mul_smul_comm, mul_smul_comm]
  have heq := congrArg (fun z => (E z).1) eq
  change (E v).1 = _ at heq
  simp only [v, E.apply_symm_apply, map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at heq
  have unit : IsUnit s ∨ IsUnit t := by
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (heq ▸ isUnit_one) with h | h
    · exact Or.inl (isUnit_of_mul_isUnit_left h)
    · exact Or.inr (isUnit_of_mul_isUnit_left h)
  have pivot (F : A ≃ₗ[D] D × D) (h : IsUnit (F 1).1) :
      ∃ (x : A) (e : A ≃ₗ[D] D × D), e 1 = (1, 0) ∧ e x = (0, 1) := by
    obtain ⟨c, hc⟩ := h
    let b := (F 1).2
    let changeBasis : (D × D) ≃ₗ[D] (D × D) :=
      { toFun := fun z => (↑c⁻¹ * z.1, z.2 - b * (↑c⁻¹ * z.1))
        invFun := fun z => (↑c * z.1, z.2 + b * z.1)
        left_inv := fun z => by ext <;> simp [← mul_assoc]
        right_inv := fun z => by ext <;> simp [← mul_assoc]
        map_add' := fun z w => by ext <;> simp <;> ring
        map_smul' := fun a z => by ext <;> simp [smul_eq_mul] <;> ring }
    let e := F.trans changeBasis
    refine ⟨e.symm (0, 1), e, ?_, e.apply_symm_apply _⟩
    change (↑c⁻¹ * (F 1).1, (F 1).2 - b * (↑c⁻¹ * (F 1).1)) = _
    rw [← hc]
    simp [b]
  exact unit.elim (pivot E) (pivot (E.trans (LinearEquiv.prodComm D D D)))

end

section

open scoped TensorProduct

/-- If R is a Dedekind domain and A is finite locally free of rank two over R,
a finite A-module is projective exactly when Ext¹ to A and any one prescribed
positive even self-Ext vanish. Local coordinates also apply to the globally
nonfree rank-two algebras of Espinoza–Im–Khovanov, Section 2
[arXiv:2502.04502v2](https://arxiv.org/html/2502.04502v2). -/
theorem projective_iff_ext_one_and_even_of_rank_two_dedekind_algebra
    {R A : Type u} [CommRing R] [IsDedekindDomain R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A] (rank : Module.finrank R A = 2)
    (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    Module.Projective A M ↔ Subsingleton (Ext M (ModuleCat.of A A) 1) ∧
      Subsingleton (Ext M M (2 * (n + 1))) := by
  constructor
  · intro h
    have : Projective M := M.projective_of_categoryTheory_projective
    refine ⟨Ext.subsingleton_of_projective M _ 0, ?_⟩
    exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · rintro ⟨hR, hM⟩
    have : IsNoetherianRing A := IsNoetherianRing.of_finite R A
    have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
    obtain ⟨K, _, hK, _, _, _, detect⟩ := exists_finite_ext_one_with_support_nonfree_locus M
    obtain ⟨V, _, _, localV⟩ := exists_finite_module_detecting_localized_ext M K 0
    apply Module.freeLocus_eq_univ_iff.mp
    apply Set.eq_univ_iff_forall.mpr
    intro q
    let p := q.comap (algebraMap R A)
    let D := Localization.AtPrime p.asIdeal
    let T := Algebra.algebraMapSubmonoid A p.asIdeal.primeCompl
    let B := Localization T
    let C := D ⊗[R] A
    let : Algebra A C := Algebra.TensorProduct.rightAlgebra
    let iso := (IsLocalization.algEquiv T B C).toRingEquiv
    let : Algebra D B := (iso.symm.toRingHom.comp (algebraMap D C)).toAlgebra
    let lin : B ≃ₗ[D] C := (AlgEquiv.ofRingEquiv (f := iso) (R := D)
      (fun d => iso.apply_symm_apply _)).toLinearEquiv
    have : Module.Free D C := Module.free_of_flat_of_isLocalRing
    have hr : Module.finrank D C = 2 := by
      rw [← Module.rankAtStalk_eq_finrank_tensorProduct (M := A) p, ← Ideal.finrank_fiber_eq_rankAtStalk,
        Ideal.finrank_fiber_eq_finrank, rank]
    let coords := (Module.finBasisOfFinrankEq D C hr).equivFun.trans (LinearEquiv.finTwoArrow D D)
    obtain ⟨x, e, h₁, hx⟩ := exists_quadratic_basis_of_local (lin.trans coords)
    let X := M.localizedModule T
    have : Module.Finite B X := Module.Finite.of_isLocalizedModule T (M.localizedModuleMkLinearMap T)
    have hp : Module.Projective B X := (projective_iff_ext_one_and_even_of_quadratic_dedekind_basis x e h₁ hx X n).2
      ⟨subsingleton_ext_ring_localized T M 0 hR, by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at hM ⊢
        exact subsingleton_ext_localized T M M _ hM⟩
    have : Projective X := X.projective_of_categoryTheory_projective
    have hz := (localV T).1 (Ext.subsingleton_of_projective X (K.localizedModule T) 0)
    apply (detect q).2
    apply (localV q.asIdeal.primeCompl).2
    rw [LocalizedModule.subsingleton_iff] at hz ⊢
    intro v
    obtain ⟨z, ⟨r, hr, rfl⟩, h⟩ := hz v
    exact ⟨_, hr, h⟩


/-- The commutative Auslander–Reiten conjecture for any finite projective algebra
of rank two over a Dedekind domain. -/
theorem commutative_of_rank_two_dedekind_algebra
    {R A : Type u} [CommRing R] [IsDedekindDomain R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A] [IsNoetherianRing A] (rank : Module.finrank R A = 2)
    (M : ModuleCat.{u} A) [Module.Finite A M] : CommutativeAuslanderReiten A M := by
  intro hR hM
  exact (projective_iff_ext_one_and_even_of_rank_two_dedekind_algebra rank M 0).2
    ⟨hR 1 (by decide), hM 2 (by decide)⟩

end

section

variable {R : Type u} [CommRing R]

/-- The image of dual tensor evaluation is exactly the maps factoring
through finite projectives. A finite free intermediate module suffices in
the forward implication. -/
theorem mem_range_dualTensorHom_iff_factors_finite_projective
    (K N : ModuleCat.{u} R) (a : K →ₗ[R] N) :
    a ∈ (dualTensorHom R K N).range ↔ ∃ (P : ModuleCat.{u} R) (_ : Module.Finite R P)
      (_ : Module.Projective R P) (b : K →ₗ[R] P) (c : P →ₗ[R] N), c.comp b = a := by
  classical
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
    let c : (S → R) →ₗ[R] N := Fintype.linearCombination R (·.1.2)
    refine ⟨ModuleCat.of R (S → R), inferInstance, inferInstance, LinearMap.pi (·.1.1), c, ?_⟩
    ext m
    simp [c, Fintype.linearCombination_apply, ← S.sum_coe_sort]
  · rintro ⟨P, hfin, hp, b, c, rfl⟩
    obtain ⟨z, hz⟩ := (dualTensorHom_bijective_of_finite_projective_right (R := R) (M := K) (N := P)).surjective b
    refine ⟨c.lTensor _ z, ?_⟩
    have eq := LinearMap.congr_fun (dualTensorHom_comp_lTensor (M := K) c) z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz] at eq
    exact eq.trans (by ext m; rfl)

/-- When the projective presentation dualizes exactly at the syzygy,
the ordinary Ext¹ group is Hom(K, N) modulo the image of K* ⊗ N. This gives
the additive group of stable maps, in the setting of the projective ideal
of Sun–Tan–Wang–Zhu, Section 3 [arXiv:2502.11146v1](https://arxiv.org/html/2502.11146v1). -/
noncomputable def extOne_addEquiv_cokernel_dualTensorHom
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
    [Projective T.X₂] [Module.Finite R T.X₂] (N : ModuleCat.{u} R)
    (hR : Subsingleton (Ext T.X₃ (ModuleCat.of R R) 1)) :
    Ext T.X₃ N 1 ≃+ ((T.X₁ →ₗ[R] N) ⧸ (dualTensorHom R T.X₁ N).range) := by
  have : Module.Projective R T.X₂ := T.X₂.projective_of_module_projective
  have dualSurj : Function.Surjective T.f.hom.dualMap := by
    intro a
    obtain ⟨b, hb⟩ := (ext_one_iff_extend (ModuleCat.of R R) hT).1 hR (ModuleCat.ofHom a)
    exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩
  have eq := dualTensorHom_comp_rTensor_dualMap (N := T.X₂) (P := N) T.f.hom
  have ranges := congrArg LinearMap.range eq
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (LinearMap.rTensor_surjective N dualSurj)),
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 dualTensorHom_bijective.surjective)] at ranges
  exact (extOne_addEquiv_cokernel_lcomp N hT).trans (Submodule.quotEquivOfEq _ _ ranges.symm).toAddEquiv

/-- The right orthogonality condition for a d-cluster tilting subcategory uses the first d-1
positive degrees from add(R ⊕ M). A nonprojective module satisfying the ARC vanishing conditions violates the
right-orthogonal equality for every d, even if membership is weakened to
finite resolvability. Compare Kvamme's definition of a d-cluster tilting
subcategory [arXiv:2502.21064v3](https://arxiv.org/html/2502.21064v3). -/
theorem projective_of_finite_resolution_on_cluster_orthogonal [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) (d : ℕ)
    (h : ∀ (X : ModuleCat.{u} R) [Module.Finite R X],
      (∀ Y, summandsOfFiniteSums (ModuleCat.of R R ⊞ M) Y →
        ∀ i, 0 < i → i < d → Subsingleton (Ext Y X i)) →
      (summandsOfFiniteSums (ModuleCat.of R R ⊞ M)).hasFiniteResolution X) :
    Module.Projective R M := by
  by_contra hnp
  obtain ⟨X, hfin, gap, _, hres⟩ := exists_ext_gap_outside_finite_add_resolutions M hnp hR hM (d - 1)
  exact hres (h X fun Y hY i hi hd => gap Y hY i hi (by omega))

end

section

open scoped TensorProduct

variable {R : Type u} [CommRing R]

/-- Tensoring with a finite projective module produces a summand of a finite
sum of copies of the original module. Compare the tensor category of finite
projectives in Bennett-Tennenhaus–Goodbody–Letz–Shah, Section 6.11
[arXiv:2502.18257v1](https://arxiv.org/html/2502.18257v1). -/
theorem tensor_mem_summandsOfFiniteSums (X L : ModuleCat.{u} R)
    [Module.Finite R L] [Module.Projective R L] :
    summandsOfFiniteSums X (ModuleCat.of R (X ⊗[R] L)) := by
  obtain ⟨k, p, i, _, _, eq⟩ := Module.Finite.exists_comp_eq_id_of_projective R L
  let F := fun _ : Fin k => X
  let iso := (TensorProduct.piScalarRight R R X (Fin k)).toModuleIso ≪≫ (ModuleCat.biproductIsoPi F).symm
  let r : Retract (ModuleCat.of R (X ⊗[R] L)) (ModuleCat.of R (X ⊗[R] (Fin k → R))) :=
    ⟨ModuleCat.ofHom (i.lTensor X), ModuleCat.ofHom (p.lTensor X), ModuleCat.hom_ext (by
      change (p.lTensor X).comp (i.lTensor X) = _
      rw [← LinearMap.lTensor_comp, eq, LinearMap.lTensor_id]; rfl)⟩
  exact ⟨k, ⟨r.trans (Retract.ofIso iso)⟩⟩

/-- An invertible tensor factor leaves the additive closure unchanged, even
when the factor has no global generator. The inverse is specified explicitly. -/
theorem mutual_summands_of_inverse_tensor (X L J : ModuleCat.{u} R)
    [Module.Finite R L] [Module.Projective R L] [Module.Finite R J] [Module.Projective R J]
    (invL : (L ⊗[R] J) ≃ₗ[R] R) :
    let T := ModuleCat.of R (X ⊗[R] L)
    summandsOfFiniteSums X T ∧ summandsOfFiniteSums T X := by
  let T := ModuleCat.of R (X ⊗[R] L)
  let iso := (TensorProduct.assoc R X L J ≪≫ₗ invL.lTensor X ≪≫ₗ TensorProduct.rid R X).toModuleIso
  obtain ⟨k, ⟨r⟩⟩ := tensor_mem_summandsOfFiniteSums T J
  exact ⟨tensor_mem_summandsOfFiniteSums X L, k, ⟨(Retract.ofIso iso.symm).trans r⟩⟩

/-- Twisting either variable by a line module preserves and reflects vanishing
in every ordinary Ext degree, with no finiteness assumptions on the two variables. -/
theorem subsingleton_ext_iff_tensor_invertible (M N L J : ModuleCat.{u} R)
    [Module.Finite R L] [Module.Projective R L] [Module.Finite R J] [Module.Projective R J]
    (invL : (L ⊗[R] J) ≃ₗ[R] R) (n : ℕ) :
    (Subsingleton (Ext (ModuleCat.of R (M ⊗[R] L)) N n) ↔ Subsingleton (Ext M N n)) ∧
    (Subsingleton (Ext M (ModuleCat.of R (N ⊗[R] L)) n) ↔ Subsingleton (Ext M N n)) := by
  obtain ⟨hM, hM'⟩ := mutual_summands_of_inverse_tensor M L J invL
  obtain ⟨hN, hN'⟩ := mutual_summands_of_inverse_tensor N L J invL
  exact ⟨⟨subsingleton_ext_of_source_summandsOfFiniteSums N hM' n,
           subsingleton_ext_of_source_summandsOfFiniteSums N hM n⟩,
         ⟨subsingleton_ext_of_summandsOfFiniteSums M hN' n,
           subsingleton_ext_of_summandsOfFiniteSums M hN n⟩⟩

end

/-! ## Partial results from the January 2025 math.CT survey -/

section

variable {D A : Type u} [CommRing D] [IsNoetherianRing D] [CommRing A] [Algebra D A]

/-- Positive ring-Ext vanishing descends along a quadratic algebra with basis (1,x).
The coefficient pairing used in February is compatible with dimension shifting.
Compare the restriction and Frobenius adjunctions discussed by Jaklitsch and Yadav,
[arXiv:2501.16978v3](https://arxiv.org/html/2501.16978v3), Section 3. -/
theorem subsingleton_ext_restrict_quadratic
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ)
    (h : Subsingleton (Ext M (ModuleCat.of A A) (n + 1))) :
    Subsingleton (Ext ((ModuleCat.restrictScalars (algebraMap D A)).obj M)
      (ModuleCat.of D D) (n + 1)) := by
  let U := ModuleCat.restrictScalars (algebraMap D A)
  have : Module.Finite D A := Module.Finite.equiv e.symm
  have : Module.Free D A := Module.Free.of_equiv e.symm
  have : IsNoetherianRing A := IsNoetherianRing.of_finite D A
  revert M
  refine Nat.strong_induction_on n ?_
  intro n ih M _ h
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' A M
  let T := f.shortComplexKer
  have hT := LinearMap.shortExact_shortComplexKer hf
  let coords : (U.obj T.X₂) ≃ₗ[D] (Fin k → A) :=
    { toFun := fun z => z
      invFun := fun z => z
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => by funext i; exact algebraMap_smul A r (z i) }
  have : Module.Free D (U.obj T.X₂) := Module.Free.of_equiv coords.symm
  have : Projective (T.map U).X₂ := (U.obj T.X₂).projective_of_categoryTheory_projective
  cases n with
  | zero => exact ext_one_restrict_quadratic x e h₁ hx hT h
  | succ n =>
    exact (ext_succ_iff_kernel _ (hT.map_of_exact U) n).2
      (ih n (Nat.lt_succ_self n) T.X₁ ((ext_succ_iff_kernel _ hT n).1 h))

/-- For modules of projective dimension at most d over the ground ring of a
quadratic algebra, d ring-Ext tests and one even self-Ext test detect projectivity. -/
theorem projective_iff_ext_window_of_quadratic_basis
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] (d n : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (algebraMap D A)).obj M) d) :
    Module.Projective A M ↔
      (∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of A A) i)) ∧
      Subsingleton (Ext M M (2 * (n + 1))) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    have van (N : ModuleCat.{u} A) (i : ℕ) (hi : 0 < i) : Subsingleton (Ext M N i) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      exact Ext.subsingleton_of_projective M N j
    exact ⟨fun i hi _ => van _ i hi, van _ _ (by omega)⟩
  · rintro ⟨hA, hM⟩
    let U := ModuleCat.restrictScalars (algebraMap D A)
    let : Module D M := (U.obj M).isModule
    have : IsScalarTower D A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Module.Finite D A := Module.Finite.equiv e.symm
    have : Module.Finite D (U.obj M) := Module.Finite.trans A M
    have : Module.Projective D M := (projective_iff_ext_vanishing_of_projectiveDimensionLE
      (U.obj M) d hd).2 fun i hi hid => by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        exact subsingleton_ext_restrict_quadratic x e h₁ hx M j (hA _ hi hid)
    exact (projective_iff_even_self_ext_of_quadratic_basis x e h₁ hx M n).2 hM

end

section

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- A family of localizations covering Spec A detects projectivity of a finite
module. We detect the same finite syzygy at every point of the cover. Compare
the joint detection principle in Gómez, [arXiv:2501.12711v2](https://arxiv.org/html/2501.12711v2).
Here the test is for ordinary projectivity of modules. -/
theorem projective_iff_on_localization_cover {ι : Type u} (S : ι → Submonoid A)
    (cover : ∀ q : PrimeSpectrum A, ∃ i, S i ≤ q.asIdeal.primeCompl)
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Projective A M ↔ ∀ i, Module.Projective (Localization (S i)) (M.localizedModule (S i)) := by
  constructor
  · intro h i
    have : IsLocalizedModule (S i) (M.localizedModuleMkLinearMap (S i)) :=
      ModuleCat.localizedModule_isLocalizedModule _ _
    exact Module.projective_of_isLocalizedModule (S i) (M.localizedModuleMkLinearMap (S i))
  · intro h
    have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
    obtain ⟨K, _, hK, _, _, _, detect⟩ := exists_finite_ext_one_with_support_nonfree_locus M
    obtain ⟨V, _, _, localV⟩ := exists_finite_module_detecting_localized_ext M K 0
    apply Module.freeLocus_eq_univ_iff.mp
    apply Set.eq_univ_iff_forall.mpr
    intro q
    obtain ⟨i, hi⟩ := cover q
    have := h i
    have : Projective (M.localizedModule (S i)) := (M.localizedModule (S i)).projective_of_categoryTheory_projective
    have hz := (localV (S i)).1 (Ext.subsingleton_of_projective (M.localizedModule (S i)) (K.localizedModule (S i)) 0)
    apply (detect q).2
    apply (localV q.asIdeal.primeCompl).2
    rw [LocalizedModule.subsingleton_iff] at hz ⊢
    intro v
    obtain ⟨r, hr, hrv⟩ := hz v
    exact ⟨r, hi hr, hrv⟩

/-- On a cover by quadratic algebras the bases, the bounds on projective
dimension over them, and the even self-Ext test can all vary from chart to chart. -/
theorem projective_iff_ext_windows_on_quadratic_cover {ι : Type u} (S : ι → Submonoid A)
    (cover : ∀ q : PrimeSpectrum A, ∃ i, S i ≤ q.asIdeal.primeCompl)
    (D : ι → Type u) [∀ i, CommRing (D i)] [∀ i, IsNoetherianRing (D i)]
    [∀ i, Algebra (D i) (Localization (S i))]
    (basis : ∀ i, ∃ (x : Localization (S i)) (e : Localization (S i) ≃ₗ[D i] D i × D i),
      e 1 = (1, 0) ∧ e x = (0, 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] (d n : ι → ℕ)
    (hd : ∀ i, HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (algebraMap (D i) (Localization (S i)))).obj (M.localizedModule (S i))) (d i)) :
    Module.Projective A M ↔ ∀ i,
      (∀ j, 0 < j → j ≤ d i → Subsingleton (Ext (M.localizedModule (S i))
        (ModuleCat.of (Localization (S i)) (Localization (S i))) j)) ∧
      Subsingleton (Ext (M.localizedModule (S i)) (M.localizedModule (S i)) (2 * (n i + 1))) := by
  rw [projective_iff_on_localization_cover S cover M]
  apply forall_congr'
  intro i
  obtain ⟨x, e, h₁, hx⟩ := basis i
  have : Module.Finite (Localization (S i)) (M.localizedModule (S i)) :=
    Module.Finite.of_isLocalizedModule (S i) (M.localizedModuleMkLinearMap (S i))
  exact projective_iff_ext_window_of_quadratic_basis x e h₁ hx (M.localizedModule (S i)) (d i) (n i) (hd i)

end

section

open scoped TensorProduct

/-- For a finite locally free rank-two algebra one can choose a different
ground-ring projective dimension bound at every prime. In particular the
homological bounds on a regular Noetherian base suffice, including in higher
dimension. See Stacks Project, Proposition 10.110.1
[Tag 065U](https://stacks.math.columbia.edu/tag/065U). -/
theorem projective_iff_ext_of_rank_two_over_locally_bounded_base
    {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A] (rank : ∀ p : PrimeSpectrum R, Module.rankAtStalk A p = 2)
    (d : PrimeSpectrum R → ℕ)
    (bound : ∀ (p : PrimeSpectrum R) (Y : ModuleCat.{u} (Localization.AtPrime p.asIdeal))
      [Module.Finite (Localization.AtPrime p.asIdeal) Y], HasProjectiveDimensionLE Y (d p))
    (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    Module.Projective A M ↔
      (∀ (p : PrimeSpectrum R) (j : ℕ), 0 < j → j ≤ d p → Subsingleton (Ext M (ModuleCat.of A A) j)) ∧
      Subsingleton (Ext M M (2 * (n + 1))) := by
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    refine ⟨fun p j hj _ => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact Ext.subsingleton_of_projective M _ k
    · exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · rintro ⟨hA, hM⟩
    have : IsNoetherianRing A := IsNoetherianRing.of_finite R A
    let S (p : PrimeSpectrum R) := Algebra.algebraMapSubmonoid A p.asIdeal.primeCompl
    have cover (q : PrimeSpectrum A) : ∃ p, S p ≤ q.asIdeal.primeCompl := by
      refine ⟨q.comap (algebraMap R A), ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact hr
    apply (projective_iff_on_localization_cover S cover M).2
    intro p
    let D := Localization.AtPrime p.asIdeal
    let B := Localization (S p)
    let C := D ⊗[R] A
    let : Algebra A C := Algebra.TensorProduct.rightAlgebra
    let iso := (IsLocalization.algEquiv (S p) B C).toRingEquiv
    let : Algebra D B := (iso.symm.toRingHom.comp (algebraMap D C)).toAlgebra
    let lin : B ≃ₗ[D] C := (AlgEquiv.ofRingEquiv (f := iso) (R := D)
      (fun _ => iso.apply_symm_apply _)).toLinearEquiv
    have : Module.Free D C := Module.free_of_flat_of_isLocalRing
    have hr : Module.finrank D C = 2 := (Module.rankAtStalk_eq_finrank_tensorProduct (M := A) p).symm.trans (rank p)
    let coords := (Module.finBasisOfFinrankEq D C hr).equivFun.trans (LinearEquiv.finTwoArrow D D)
    obtain ⟨x, e, h₁, hx⟩ := exists_quadratic_basis_of_local (lin.trans coords)
    let X := M.localizedModule (S p)
    let U := ModuleCat.restrictScalars (algebraMap D B)
    have : Module.Finite B X := Module.Finite.of_isLocalizedModule (S p) (M.localizedModuleMkLinearMap (S p))
    have : Module.Finite D B := Module.Finite.equiv e.symm
    let : Module D X := (U.obj X).isModule
    have : IsScalarTower D B X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Module.Finite D (U.obj X) := Module.Finite.trans B X
    apply (projective_iff_ext_window_of_quadratic_basis x e h₁ hx X (d p) n (bound p (U.obj X))).2
    refine ⟨fun j hj hjd => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact subsingleton_ext_ring_localized (S p) M k (hA p _ hj hjd)
    · rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at hM ⊢
      exact subsingleton_ext_localized (S p) M M _ hM


/-- The commutative Auslander–Reiten conjecture for a finite locally free
rank-two algebra over a base with finite homological dimension at each prime.
The bound may depend on the prime. -/
theorem commutative_of_rank_two_over_locally_bounded_base
    {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [IsNoetherianRing A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A] (rank : ∀ p : PrimeSpectrum R, Module.rankAtStalk A p = 2)
    (bound : ∀ p : PrimeSpectrum R, ∃ d : ℕ, ∀ (Y : ModuleCat.{u} (Localization.AtPrime p.asIdeal))
      [Module.Finite (Localization.AtPrime p.asIdeal) Y], HasProjectiveDimensionLE Y d)
    (M : ModuleCat.{u} A) [Module.Finite A M] : CommutativeAuslanderReiten A M := by
  choose d hd using bound
  intro hA hM
  exact (projective_iff_ext_of_rank_two_over_locally_bounded_base rank d hd M 0).2
    ⟨fun _ j hj _ => hA j hj, hM 2 (by decide)⟩

end

section

variable {R : Type u} [CommRing R]

/-- Quasi-projectivity for the usual exact structure on modules, as in
Zhenggang He, Definition 3.1 [arXiv:2501.07140v1](https://arxiv.org/html/2501.07140v1).
Every map from Q to a quotient of Q lifts to an endomorphism of Q. -/
def HasQuasiProjectiveLifting (Q : ModuleCat.{u} R) : Prop :=
  ∀ (N : ModuleCat.{u} R) (f : Q ⟶ N), Function.Surjective f →
    ∀ g : Q ⟶ N, ∃ h : Q ⟶ Q, h ≫ f = g

/-- Every cyclic quotient of a commutative ring is quasi-projective. -/
theorem quasiProjectiveLifting_quotient (I : Ideal R) :
    HasQuasiProjectiveLifting (ModuleCat.of R (R ⧸ I)) := by
  intro N f hf g
  obtain ⟨c, hc⟩ := hf (g 1)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨ModuleCat.ofHom (r • (LinearMap.id : (R ⧸ I) →ₗ[R] R ⧸ I)), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective v
  have mk (a : R) : Ideal.Quotient.mk I a = a • (1 : R ⧸ I) := by
    simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  change f (r • (Ideal.Quotient.mk I s)) = g (Ideal.Quotient.mk I s)
  rw [mk r, map_smul] at hc
  rw [mk s, smul_comm r s, map_smul, map_smul, hc, map_smul]

/-- The ordinary-Ext orthogonality appearing in He's Lemma 4.5 detects each
projective dimension bound for finite modules over commutative Noetherian rings.
Only finitely generated quasi-projective targets are needed. -/
theorem projectiveDimensionLE_iff_ext_finite_quasiProjectives [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ ∀ (Q : ModuleCat.{u} R) [Module.Finite R Q],
      HasQuasiProjectiveLifting Q → Subsingleton (Ext M Q (d + 1)) := by
  refine ⟨fun _ Q _ _ => HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl Q, ?_⟩
  intro h
  exact (projectiveDimensionLE_iff_ext_prime_quotients M d).2 fun p =>
    h (ModuleCat.of R (R ⧸ p.asIdeal)) (quasiProjectiveLifting_quotient p.asIdeal)

end

section

variable {R : Type u} [CommRing R]

/-- Ordinary positive Ext vanishes against a product exactly when it vanishes
against every factor. The family can be infinite or empty. -/
theorem subsingleton_ext_pi_iff (M : ModuleCat.{u} R) {ι : Type u} (Y : ι → ModuleCat.{u} R)
    (n : ℕ) : Subsingleton (Ext M (ModuleCat.of R (∀ i, Y i)) (n + 1)) ↔
      ∀ i, Subsingleton (Ext M (Y i) (n + 1)) := by
  classical
  constructor
  · intro h i
    let r : Retract (Y i) (ModuleCat.of R (∀ j, Y j)) :=
      ⟨ModuleCat.ofHom (LinearMap.single R (fun j => Y j) i),
        ModuleCat.ofHom (LinearMap.proj i), by ext; simp⟩
    exact subsingleton_of_group_retract (r.map (extFunctorObj M (n + 1))) h
  · intro h
    revert M
    refine Nat.strong_induction_on n ?_
    intro n ih M h
    let f := Finsupp.linearCombination R (id : M → M)
    have hf : Function.Surjective f := fun m => ⟨Finsupp.single m 1, by simp [f]⟩
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    cases n with
    | zero =>
      apply (ext_one_iff_extend _ hT).2
      intro a
      have lifts (i : ι) := (ext_one_iff_extend (Y i) hT).1 (h i)
        (a ≫ ModuleCat.ofHom (LinearMap.proj i))
      choose b hb using lifts
      refine ⟨ModuleCat.ofHom (LinearMap.pi (fun i => (b i).hom)), ?_⟩
      ext z i
      exact ConcreteCategory.congr_hom (hb i) z
    | succ n =>
      exact (ext_succ_iff_kernel _ hT n).2 (ih n (Nat.lt_succ_self n) T.X₁
        fun i => (ext_succ_iff_kernel _ hT n).1 (h i))

/-- Supported finite targets in one degree can all be tested with a single
product indexed by a specialization-closed subset of Spec R. This combines
the prime filtrations of Sazeedeh, [arXiv:2501.02659v2](https://arxiv.org/html/2501.02659v2),
with the product viewpoint of Breaz and Rafiliu,
[arXiv:2501.08993v2](https://arxiv.org/html/2501.08993v2). -/
theorem subsingleton_ext_prime_product_iff_on_support [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (W : Set (PrimeSpectrum R)) (hW : IsUpperSet W) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (∀ p : W, R ⧸ p.val.asIdeal)) (n + 1)) ↔
      ∀ (N : ModuleCat.{u} R) [Module.Finite R N], Module.support R N ⊆ W →
        Subsingleton (Ext M N (n + 1)) := by
  rw [subsingleton_ext_pi_iff M (fun p : W => ModuleCat.of R (R ⧸ p.val.asIdeal))]
  constructor
  · intro h N _ hN
    exact subsingleton_ext_of_prime_quotients_in_support M (n + 1) N fun p hp => h ⟨p, hN hp⟩
  · intro h p
    apply h
    rw [Module.support_of_algebra, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    exact fun q hq => hW hq p.property

/-- For a hypothetical counterexample, each finite full-support target with
the prescribed first nonzero Ext lies outside Prod(R ⊕ M), the summands of
arbitrary products used by Breaz and Rafiliu, Section 3. -/
theorem exists_ext_gap_outside_products_of_arc [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hnp : ¬ Module.Projective R M)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) (n : ℕ) :
    ∃ X : ModuleCat.{u} R, Module.Finite R X ∧ Module.support R X = Set.univ ∧
      (∀ d, ¬ HasProjectiveDimensionLE X d) ∧
      (∀ i, 0 < i → i ≤ n → Subsingleton (Ext M X i)) ∧ Nontrivial (Ext M X (n + 1)) ∧
      ∀ ι : Type u, IsEmpty (Retract X (ModuleCat.of R (ι → ↥(ModuleCat.of R R ⊞ M : ModuleCat R)))) := by
  obtain ⟨X, hfin, hsupp, hpd, hgap, hne⟩ :=
    exists_full_support_infinite_pd_target_with_ext_gap M hnp hR hM n
  refine ⟨X, hfin, hsupp, hpd, hgap, hne, fun ι => ⟨fun r => ?_⟩⟩
  have := hR (n + 1) (by omega)
  have := hM (n + 1) (by omega)
  have van : Subsingleton (Ext M (ModuleCat.of R R ⊞ M) (n + 1)) :=
    Ext.addEquivBiprod.injective.subsingleton
  apply (not_subsingleton_iff_nontrivial.mpr hne)
  exact subsingleton_of_group_retract (r.map (extFunctorObj M (n + 1)))
    ((subsingleton_ext_pi_iff M (fun _ : ι => ModuleCat.of R R ⊞ M) n).2 (fun _ => van))

end

/-! ## The commutative ARC for hypersurfaces

The periodicity argument uses matrix factorizations as in D. Eisenbud,
*Homological algebra on a complete intersection, with an application to group representations*
[Trans. AMS 260 (1980)](https://doi.org/10.1090/S0002-9947-1980-0570778-7).
The bounded tests below use ordinary Ext groups over the quotient. -/

section Hypersurface

open scoped TensorProduct

variable {Q : Type u} [CommRing Q]

/-- Restricting a finite free module over a principal regular quotient to its
ambient ring gives a module of projective dimension at most one. -/
private theorem hypersurface_free_cover_dimension (x : Q) (hx : IsRegular x) (r : ℕ) :
    let A := Q ⧸ Ideal.span {x}
    HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj
        (ModuleCat.of A (Fin r → A))) 1 := by
  let I : Ideal Q := Ideal.span {x}
  let A := Q ⧸ I
  let F := Fin r → Q
  let X := (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (ModuleCat.of A (Fin r → A))
  let p : F →ₗ[Q] X := LinearMap.pi fun i =>
    (Ideal.Quotient.mkₐ Q I).toLinearMap.comp (LinearMap.proj i)
  let f : F →ₗ[Q] F := x • LinearMap.id
  have hex : Function.Exact f p := by
    intro v
    constructor
    · intro hv
      have hv' (i : Fin r) : x ∣ v i :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hv i))
      choose w hw using hv'
      exact ⟨w, funext fun i => (hw i).symm⟩
    · rintro ⟨w, rfl⟩
      exact funext fun i => Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨w i, rfl⟩)
  have hinj : Function.Injective f := Module.Flat.isSMulRegular_of_isRegular hx
  have hsurj : Function.Surjective p := fun v =>
    let ⟨w, hw⟩ := Classical.axiomOfChoice (fun i => Ideal.Quotient.mk_surjective (v i))
    ⟨w, funext hw⟩
  let T := ModuleCat.shortComplexOfCompEqZero f p hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex hinj hsurj
  have : Projective T.X₂ := (ModuleCat.of Q F).projective_of_categoryTheory_projective
  have : Projective T.X₁ := (ModuleCat.of Q F).projective_of_categoryTheory_projective
  exact (hT.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).2
    ((projective_iff_hasProjectiveDimensionLE_zero T.X₁).1 inferInstance)

/-- At ambient projective dimension at most one, any prescribed positive even
self-Ext detects projectivity over the quotient by a regular element. -/
theorem projective_iff_even_self_ext_of_hypersurface_ambient_dimension_one
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] (n : ℕ)
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) 1) :
    Module.Projective (Q ⧸ Ideal.span {x}) M ↔ Subsingleton (Ext M M (2 * (n + 1))) := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module Q M := (U.obj M).isModule
  have : IsScalarTower Q A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Q M := Module.Finite.trans A M
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' Q M
  have hT := LinearMap.shortExact_shortComplexKer hf
  let K := ModuleCat.of Q f.ker
  have : Projective K := (projective_iff_hasProjectiveDimensionLE_zero K).2
    ((hT.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).1 hd)
  have : Module.Projective Q f.ker := K.projective_of_module_projective
  let i := f.ker.subtype
  obtain ⟨g, hig, hgi, ⟨e⟩⟩ := exists_hypersurface_factorization_of_presentation x i
    f.ker.injective_subtype f f.exact_subtype_ker_map hf
  have : Module.Projective A (QuotSMulTop x f.ker) := Module.Projective.of_equiv'
    ((QuotSMulTop.equivQuotTensor x f.ker).extendScalarsOfSurjective (S := A) Ideal.Quotient.mk_surjective).symm
  constructor
  · intro h
    have : Projective M := M.projective_of_categoryTheory_projective
    exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · intro h
    have := (projective_iff_even_self_ext_of_exact_pair (quotientScalarMap x i) (quotientScalarMap x g)
      (exact_quotientScalarMap_of_factorization x i g hig hgi (Module.Flat.isSMulRegular_of_isRegular hx))
      (exact_quotientScalarMap_of_factorization x g i hgi hig (Module.Flat.isSMulRegular_of_isRegular hx)) n).2
      (subsingleton_self_ext_of_retract (Retract.ofIso e.toModuleIso) _ h)
    exact Module.Projective.of_equiv' e

variable [IsNoetherianRing Q]

/-- Over Q/(x), let q be a prescribed positive even degree. If the projective
dimension over Q is at most d+1, self-Ext in degree q and ring-Ext in the two
ranges 1,...,d and q+1,...,q+d detect projectivity. -/
theorem projective_iff_ext_window_of_hypersurface_ambient_dimension
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] (d n : ℕ)
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) (d + 1)) :
    let A := Q ⧸ Ideal.span {x}
    Module.Projective A M ↔
      (∀ j < d, Subsingleton (Ext M (ModuleCat.of A A) (j + 1)) ∧
        Subsingleton (Ext M (ModuleCat.of A A) (2 * (n + 1) + j + 1))) ∧
      Subsingleton (Ext M M (2 * (n + 1))) := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  constructor
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    refine ⟨fun j _ => ⟨Ext.subsingleton_of_projective M _ j,
      Ext.subsingleton_of_projective M _ (2 * (n + 1) + j)⟩, ?_⟩
    exact (show 2 * (n + 1) = 2 * n + 1 + 1 by omega) ▸ Ext.subsingleton_of_projective M M (2 * n + 1)
  · induction d generalizing M with
    | zero =>
      exact fun h => (projective_iff_even_self_ext_of_hypersurface_ambient_dimension_one x hx M n hd).2 h.2
    | succ d ih =>
      rintro ⟨hR, hM⟩
      obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A M
      let K := ModuleCat.of A f.ker
      have hT := LinearMap.shortExact_shortComplexKer hf
      have : HasProjectiveDimensionLT (f.shortComplexKer.map U).X₂ 2 :=
        hypersurface_free_cover_dimension x hx r
      have hK : HasProjectiveDimensionLE (U.obj K) (d + 1) := (hT.map_of_exact U).hasProjectiveDimensionLT_X₁
        (d + 2) (hasProjectiveDimensionLT_of_ge _ 2 (d + 2) (by omega)) hd
      apply projective_of_projective_kernel M f hf (ih K hK ?_) (hR 0 (by omega)).1
      constructor
      · intro j hj
        obtain ⟨h₁, h₂⟩ := hR (j + 1) (by omega)
        exact ⟨(ext_succ_iff_kernel _ hT j).1 h₁,
          (ext_succ_iff_kernel _ hT (2 * (n + 1) + j)).1 h₂⟩
      · have syz : IsFiniteFreeSyzygy M 1 K := .step .zero f hf (Iso.refl _)
        have van := syz.subsingleton_ext_of_self_ext (2 * (n + 1)) hM fun i hi hj => by
          obtain rfl : i = 2 * (n + 1) + 1 := by omega
          exact (hR 0 (by omega)).2
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at van ⊢
        exact (ext_succ_iff_kernel K hT (2 * n + 1)).1 van

/-- The official commutative implication for a module over a principal regular
quotient, assuming finite projective dimension only over the ambient ring. -/
theorem commutative_of_hypersurface_finite_ambient_dimension
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M]
    (hd : ∃ d : ℕ, HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) d) :
    CommutativeAuslanderReiten (Q ⧸ Ideal.span {x}) M := by
  obtain ⟨d, hd⟩ := hd
  have hd' := hasProjectiveDimensionLT_of_ge
    ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) (d + 1) (d + 2) (by omega)
  intro hA hM
  exact (projective_iff_ext_window_of_hypersurface_ambient_dimension x hx M d 0 hd').2
    ⟨fun j _ => ⟨hA _ (by omega), hA _ (by omega)⟩, hM 2 (by decide)⟩

/-- The commutative ARC holds for a finite module that has finite ambient
projective dimension after a faithfully flat extension to a principal regular
quotient of a Noetherian ring. This includes codimension-one quasi-deformations. -/
theorem commutative_of_hypersurface_quasi_deformation
    {R : Type u} [CommRing R] [IsNoetherianRing R] (x : Q) (hx : IsRegular x)
    [Algebra R (Q ⧸ Ideal.span {x})] [Module.FaithfullyFlat R (Q ⧸ Ideal.span {x})]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hd : ∃ d : ℕ, HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj
        (ModuleCat.of (Q ⧸ Ideal.span {x}) ((Q ⧸ Ideal.span {x}) ⊗[R] M))) d) :
    CommutativeAuslanderReiten R M := by
  let A := Q ⧸ Ideal.span {x}
  apply (commutative_baseChange_iff A M).1
  exact commutative_of_hypersurface_finite_ambient_dimension x hx
    (ModuleCat.of A (A ⊗[R] M)) hd

end Hypersurface

/-- Finite modules over a regular Noetherian ring have finite projective
dimension. The local dimensions can be unbounded; the uniform bound here
is for the particular module. -/
theorem exists_projectiveDimensionLE_of_regularRing {R : Type u} [CommRing R] [IsRegularRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] : ∃ d : ℕ, HasProjectiveDimensionLE M d := by
  obtain ⟨d, hd⟩ := exists_uniform_local_finite_pd_bound M
  refine ⟨d, (M.hasProjectiveDimensionLE_iff_forall_primeSpectrum d).2 fun p => (hd p).1 ?_⟩
  let S := p.asIdeal.primeCompl
  let B := Localization.AtPrime p.asIdeal
  have : Module.Finite B (M.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
  exact ⟨_, projectiveDimensionLE_of_regularLocalRing _ B
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm (M.localizedModule S)⟩

/-- ARC for every finite module over a principal regular quotient of a regular
Noetherian ring, including singular quotients. -/
theorem commutative_of_regular_hypersurface {Q : Type u} [CommRing Q] [IsRegularRing Q]
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] : CommutativeAuslanderReiten (Q ⧸ Ideal.span {x}) M := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module Q M := (U.obj M).isModule
  have : IsScalarTower Q A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Q (U.obj M) := Module.Finite.trans A M
  exact commutative_of_hypersurface_finite_ambient_dimension x hx M
    (exists_projectiveDimensionLE_of_regularRing (U.obj M))

/-- Every affine hypersurface cut out by a nonzero polynomial over a field
satisfies the commutative ARC, in any finite number of variables. -/
theorem commutative_of_polynomial_hypersurface.{v} {k : Type u} {ι : Type v} [Field k] [Finite ι]
    (f : MvPolynomial ι k) (hf : f ≠ 0)
    (M : ModuleCat.{max u v} (MvPolynomial ι k ⧸ Ideal.span {f}))
    [Module.Finite (MvPolynomial ι k ⧸ Ideal.span {f}) M] :
    CommutativeAuslanderReiten (MvPolynomial ι k ⧸ Ideal.span {f}) M :=
  commutative_of_regular_hypersurface f (IsRegular.of_ne_zero hf) M

/-- ARC for finite locally free rank-two algebras over a regular Noetherian
base, with the stalk bounds in the quadratic criterion supplied by regularity. -/
theorem commutative_of_rank_two_over_regularRing {R A : Type u} [CommRing R] [IsRegularRing R]
    [CommRing A] [IsNoetherianRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
    (rank : ∀ p : PrimeSpectrum R, Module.rankAtStalk A p = 2)
    (M : ModuleCat.{u} A) [Module.Finite A M] : CommutativeAuslanderReiten A M := by
  apply commutative_of_rank_two_over_locally_bounded_base rank _ M
  intro p
  let B := Localization.AtPrime p.asIdeal
  exact ⟨_, fun Y _ => projectiveDimensionLE_of_regularLocalRing _ B
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm Y⟩

/-! ## Rigidity and quadratic extensions with trivial conjugation -/

section

open scoped TensorProduct

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- If the quadratic conjugate of the basis generator equals the generator,
the induced module of every rigid module splits as two copies of that module. -/
theorem nonempty_induced_iso_biprod_of_quadratic_rigid
    (x : A) (e : A ≃ₗ[R] R × R) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (hc : algebraMap R A ((e (x * x)).2) - x = x)
    (M : ModuleCat.{u} A) [Module R M] [IsScalarTower R A M]
    (hr : Subsingleton (Ext M M 1)) :
    Nonempty (ModuleCat.of A (A ⊗[R] M) ≅ M ⊞ M) := by
  obtain ⟨f, g, hfg, _, ⟨iso⟩, hg⟩ := exists_quadratic_presentation_with_conjugation x e h₁ hx M
  have hff : Function.Exact f f := (hg hc) ▸ hfg
  let C := ModuleCat.of A (_ ⧸ f.range)
  let K := ModuleCat.of A f.range
  let t : C ≅ K := ((Submodule.quotEquivOfEq f.range f.ker hff.linearMap_ker_eq.symm).trans
    f.quotKerEquivRange).toModuleIso
  have hex := LinearMap.exact_subtype_mkQ f.range
  let S := ModuleCat.shortComplexOfCompEqZero (R := A) (M := ↥f.range) (N := A ⊗[R] M)
    (L := (A ⊗[R] M) ⧸ f.range) f.range.subtype f.range.mkQ hex.linearMap_comp_eq_zero
  have hS := ModuleCat.shortComplex_shortExact S hex f.range.injective_subtype f.range.mkQ_surjective
  have hCC := subsingleton_self_ext_of_retract (Retract.ofIso iso) 1 hr
  have : Subsingleton (Ext S.X₃ S.X₁ 1) :=
    ((forget AddCommGrpCat).mapIso ((extFunctorObj C 1).mapIso t)).toEquiv.subsingleton_congr.mp hCC
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1)
    (Subsingleton.elim _ _)
  have hs : Ext.homEquiv₀ v ≫ S.g = 𝟙 S.X₃ := by
    apply (Ext.mk₀_bijective _ _).injective
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv
  let sp := ShortComplex.Splitting.ofExactOfSection S hS.exact (Ext.homEquiv₀ v) hs hS.mono_f
  exact ⟨sp.isoBinaryBiproduct ≪≫ biprod.mapIso (t.symm ≪≫ iso) iso⟩

private noncomputable def extendScalarsObjIsoTensor (φ : R →+* A)
    (h : φ.toAlgebra = ‹Algebra R A›) (X : ModuleCat.{u} R) :
    (ModuleCat.extendScalars φ).obj X ≅ ModuleCat.of A (A ⊗[R] X) := by
  cases h
  exact Iso.refl _

/-- Over a quadratic algebra whose generator is fixed by conjugation,
each vanishing self-Ext degree of a rigid module descends to the base ring. -/
theorem subsingleton_self_ext_restrict_of_quadratic_rigid
    (x : A) (e : A ≃ₗ[R] R × R) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (hc : algebraMap R A ((e (x * x)).2) - x = x)
    (M : ModuleCat.{u} A) (hr : Subsingleton (Ext M M 1)) (i : ℕ)
    (hi : Subsingleton (Ext M M i)) :
    let U := ModuleCat.restrictScalars (algebraMap R A)
    Subsingleton (Ext (U.obj M) (U.obj M) i) := by
  let U := ModuleCat.restrictScalars (algebraMap R A)
  let F := ModuleCat.extendScalars (algebraMap R A)
  let : Module R M := (U.obj M).isModule
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Free R A := Module.Free.of_equiv e.symm
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((RingHom.flat_algebraMap_iff).2 inferInstance)
  obtain ⟨t⟩ := nonempty_induced_iso_biprod_of_quadratic_rigid x e h₁ hx hc M hr
  let iso := extendScalarsObjIsoTensor (algebraMap R A) toAlgebra_algebraMap (U.obj M) ≪≫ t
  have hB : Subsingleton (Ext (M ⊞ M) M i) := Ext.biprodAddEquiv.injective.subsingleton
  have hP : Subsingleton (Ext (F.obj (U.obj M)) M i) :=
    ((forget AddCommGrpCat).mapIso
      ((extFunctor (C := ModuleCat.{u} A) i ⋙ (evaluation _ _).obj M).mapIso iso.op)).toEquiv.subsingleton_congr.mp hB
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  exact (ModuleCat.extendRestrictScalarsAdj (algebraMap R A)).extEquiv.toEquiv.subsingleton_congr.mp hP

/-- If rigidity implies projectivity over the base, the same test holds over
a quadratic extension with trivial conjugation. -/
theorem projective_of_ext_one_of_quadratic_rigid_base
    (x : A) (e : A ≃ₗ[R] R × R) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (hc : algebraMap R A ((e (x * x)).2) - x = x)
    (base : ∀ N : ModuleCat.{u} R, Subsingleton (Ext N N 1) → Module.Projective R N)
    (M : ModuleCat.{u} A) (hr : Subsingleton (Ext M M 1)) : Module.Projective A M := by
  let U := ModuleCat.restrictScalars (algebraMap R A)
  let : Module R M := (U.obj M).isModule
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Projective R M := base (U.obj M)
    (subsingleton_self_ext_restrict_of_quadratic_rigid x e h₁ hx hc M hr 1 hr)
  obtain ⟨t⟩ := nonempty_induced_iso_biprod_of_quadratic_rigid x e h₁ hx hc M hr
  let s : Retract M (M ⊞ M) := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  have : Projective (ModuleCat.of A (A ⊗[R] M)) :=
    (ModuleCat.of A (A ⊗[R] M)).projective_of_categoryTheory_projective
  have : Projective M := (s.trans (Retract.ofIso t.symm)).projective
  exact M.projective_of_module_projective

/-- If ARC holds for every finite module over a Noetherian base, it holds over
a quadratic extension whose generator is fixed by conjugation. -/
theorem commutative_of_quadratic_trivial_conjugation [IsNoetherianRing R] [IsNoetherianRing A]
    (x : A) (e : A ≃ₗ[R] R × R) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (hc : algebraMap R A ((e (x * x)).2) - x = x)
    (base : ∀ (N : ModuleCat.{u} R) [Module.Finite R N], CommutativeAuslanderReiten R N)
    (M : ModuleCat.{u} A) [Module.Finite A M] : CommutativeAuslanderReiten A M := by
  intro hA hM
  let U := ModuleCat.restrictScalars (algebraMap R A)
  let : Module R M := (U.obj M).isModule
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite R A := Module.Finite.equiv e.symm
  have : Module.Finite R (U.obj M) := Module.Finite.trans A M
  have : Module.Projective R M := base (U.obj M) (by
    intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact subsingleton_ext_restrict_quadratic x e h₁ hx M n (hA _ hi))
    (fun i hi => subsingleton_self_ext_restrict_of_quadratic_rigid x e h₁ hx hc M
      (hM 1 Nat.zero_lt_one) i (hM i hi))
  exact (projective_iff_even_self_ext_of_quadratic_basis x e h₁ hx M 0).2 (hM 2 (by decide))

end

private def dualNumbersCoordinates (D : Type u) [CommRing D] : TrivSqZeroExt D D ≃ₗ[D] D × D where
  toFun z := (z.fst, z.snd)
  invFun z := (z.1, z.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Starting from a given ring, adjoin one commuting square-zero variable at each step. -/
def iteratedDualNumbers (D : CommRingCat.{u}) : ℕ → CommRingCat.{u}
  | 0 => D
  | n + 1 => CommRingCat.of (TrivSqZeroExt (iteratedDualNumbers D n) (iteratedDualNumbers D n))

/-- Over any finite iteration of dual numbers over a field of characteristic
two, degree-one self-Ext detects projectivity, even for infinite modules. -/
theorem projective_iff_ext_one_iterated_dual_numbers {k : Type u} [Field k] [CharP k 2]
    (n : ℕ) (M : ModuleCat.{u} (iteratedDualNumbers (CommRingCat.of k) n)) :
    Module.Projective (iteratedDualNumbers (CommRingCat.of k) n) M ↔ Subsingleton (Ext M M 1) := by
  constructor
  · intro h
    have : Projective M := M.projective_of_categoryTheory_projective
    exact Ext.subsingleton_of_projective M M 0
  · have aux (j : ℕ) :
        let D := iteratedDualNumbers (CommRingCat.of k) j
        CharP D 2 ∧ ∀ X : ModuleCat.{u} D, Subsingleton (Ext X X 1) → Module.Projective D X := by
      induction j with
      | zero =>
        change CharP k 2 ∧ ∀ X : ModuleCat.{u} k, Subsingleton (Ext X X 1) → Module.Projective k X
        exact ⟨inferInstance, fun _ _ => inferInstance⟩
      | succ j ih =>
        let D := iteratedDualNumbers (CommRingCat.of k) j
        let A := TrivSqZeroExt D D
        have : CharP D 2 := ih.1
        have hinj : Function.Injective (algebraMap D A) := fun _ _ h => congrArg TrivSqZeroExt.fst h
        have : CharP A 2 := ⟨fun m => by
          rw [← CharP.cast_eq_zero_iff D 2 m, ← map_natCast (algebraMap D A) m, map_eq_zero_iff _ hinj]⟩
        let e := dualNumbersCoordinates D
        let x : A := TrivSqZeroExt.inr (1 : D)
        have hxx : x * x = 0 := TrivSqZeroExt.inr_mul_inr D _ _
        have hc : algebraMap D A ((e (x * x)).2) - x = x := by
          rw [hxx, map_zero, Prod.snd_zero, map_zero, zero_sub, CharTwo.neg_eq]
        exact ⟨‹CharP A 2›, projective_of_ext_one_of_quadratic_rigid_base (R := D) (A := A) x e rfl rfl hc ih.2⟩
    exact (aux n).2 M

/-- An iterated dual number algebra over a Noetherian base is Noetherian. -/
instance iteratedDualNumbers_isNoetherianRing (D : CommRingCat.{u}) [IsNoetherianRing D] (n : ℕ) :
    IsNoetherianRing (iteratedDualNumbers D n) := by
  induction n with
  | zero => exact ‹IsNoetherianRing D›
  | succ j ih =>
    let B := iteratedDualNumbers D j
    let A := TrivSqZeroExt B B
    have : Module.Finite B A := Module.Finite.equiv (dualNumbersCoordinates B).symm
    have : IsScalarTower B A A := by
      constructor
      intro r z y
      change (r • z) * y = r • (z * y)
      rw [← TrivSqZeroExt.inl_mul_eq_smul r z, ← TrivSqZeroExt.inl_mul_eq_smul r (z * y), mul_assoc]
    change IsNoetherianRing A
    exact IsNoetherianRing.of_finite B A

/-- The commutative ARC on every finite tower of dual numbers in characteristic two. -/
theorem commutative_of_iterated_dual_numbers {k : Type u} [Field k] [CharP k 2]
    (n : ℕ) (M : ModuleCat.{u} (iteratedDualNumbers (CommRingCat.of k) n))
    [Module.Finite (iteratedDualNumbers (CommRingCat.of k) n) M] :
    CommutativeAuslanderReiten (iteratedDualNumbers (CommRingCat.of k) n) M :=
  fun _ h => (projective_iff_ext_one_iterated_dual_numbers n M).2 (h 1 Nat.zero_lt_one)

/-- The general commutative ARC is equivalent to a local residue-field test:
under the two ARC vanishing hypotheses, one positive Ext degree with residue-field
coefficients must vanish. The degree may depend on the ring and the module. -/
theorem general_iff_local_residue_field_vanishing :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (M : Type u) [AddCommGroup M]
      [Module R M] [Module.Finite R M], CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (X : ModuleCat.{u} R) [Module.Finite R X],
      (∀ i > 0, Subsingleton (Ext X (ModuleCat.of R R) i)) →
      (∀ i > 0, Subsingleton (Ext X X i)) →
      ∃ n : ℕ, Subsingleton (Ext X (ModuleCat.of R (ResidueField R)) (n + 1))) := by
  constructor
  · intro h R _ _ _ X _ hr hm
    have : Module.Projective R X := h R X hr hm
    have : Projective X := X.projective_of_categoryTheory_projective
    exact ⟨0, Ext.subsingleton_of_projective X _ 0⟩
  · intro h
    apply commutative_iff_local_free.2
    intro R _ _ _ M _ _ _ hr hm
    let X := ModuleCat.of R M
    obtain ⟨d, hd⟩ := h R X hr hm
    have hp := (projectiveDimensionLE_iff_ext_residueField X d).2 hd
    have : Module.Projective R M :=
      (projective_iff_ext_vanishing_of_projectiveDimensionLE X d hp).2 fun i hi _ => hr i hi
    exact Module.free_of_flat_of_isLocalRing

/-! ## Finite reducing sequences and the local residue-field test -/

section
variable {R : Type u} [CommRing R]

/-- If V is a summand of a positive finite free syzygy of X, vanishing in that
degree against V alone makes V projective. The retraction extends over the
preceding free module by dimension shifting in the first argument. -/
theorem IsFiniteFreeSyzygy.projective_retract_of_ext_vanishing
    {X K V : ModuleCat.{u} R} {n : ℕ} (syz : IsFiniteFreeSyzygy X (n + 1) K)
    (r : Retract V K) (van : Subsingleton (Ext X V (n + 1))) : Module.Projective R V := by
  cases syz with
  | @step n m Y K prev f hf iso =>
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    let t := r.trans (Retract.ofIso iso)
    obtain ⟨g, hg⟩ := (ext_one_iff_extend V hT).1 ((prev.ext_source_shift_iff V 0).1 van) t.r
    let s : Retract V T.X₂ := ⟨t.i ≫ T.f, g, by rw [Category.assoc, hg, t.retract]⟩
    have : Projective V := s.projective
    exact V.projective_of_module_projective

/-- A common nonprojective summand of X and its (n+1)-st syzygy already
forces nonzero self-Ext in degree n+1, with arbitrary ring-Ext. -/
theorem nontrivial_self_ext_of_common_summand_with_syzygy
    {X K V : ModuleCat.{u} R} {n : ℕ} (syz : IsFiniteFreeSyzygy X (n + 1) K)
    (rX : Retract V X) (rK : Retract V K) (hnp : ¬ Module.Projective R V) :
    Nontrivial (Ext X X (n + 1)) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro van
  exact hnp (syz.projective_retract_of_ext_vanishing rK
    (subsingleton_of_group_retract (rX.map (extFunctorObj X (n + 1))) van))

/-- A reducing sequence with recorded syzygy orders. At each step, the middle term is an
extension of a positive finite sum of a syzygy by a positive finite sum of the current module.
The terminal module is specified separately from its projective dimension.
See Araya–Hiramatsu–Takahashi, *Homological properties and finiteness of reducing invariants*,
Definition 2.1 and Theorem 1.2 of [arXiv:2604.12205](https://arxiv.org/abs/2604.12205). -/
inductive IsReducingSequence : ModuleCat.{u} R → List ℕ → ModuleCat.{u} R → Prop
  | nil (X : ModuleCat.{u} R) : IsReducingSequence X [] X
  | cons {X K Y : ModuleCat.{u} R} {T : ShortComplex (ModuleCat.{u} R)}
      {s a b : ℕ} {ss : List ℕ} (syz : IsFiniteFreeSyzygy X s K) (exactSeq : T.ShortExact)
      (left : T.X₁ ≅ biproduct (fun _ : Fin (a + 1) => X))
      (right : T.X₃ ≅ biproduct (fun _ : Fin (b + 1) => K))
      (tail : IsReducingSequence T.X₂ ss Y) : IsReducingSequence X (s :: ss) Y

/-- A summand persists through a reducing sequence if the Ext groups into it vanish
in degree one plus each nonempty subsum of the syzygy orders. -/
theorem IsReducingSequence.retract_of_ext_vanishing {X Y V : ModuleCat.{u} R}
    {ss : List ℕ} (h : IsReducingSequence X ss Y) (r : Retract V X)
    (van : ∀ t : List ℕ, t.Sublist ss → t ≠ [] → Subsingleton (Ext X V (t.sum + 1))) :
    Nonempty (Retract V Y) := by
  induction h with
  | nil => exact ⟨r⟩
  | @cons X K Y T s a b ss syz exactSeq left right _ ih =>
    have vanRight (t : List ℕ) (ht : t.Sublist ss) : Subsingleton (Ext T.X₃ V (t.sum + 1)) := by
      apply subsingleton_ext_of_source_summandsOfFiniteSums V
        (show summandsOfFiniteSums K T.X₃ from ⟨b + 1, ⟨Retract.ofIso right⟩⟩)
      apply (syz.ext_source_shift_iff V t.sum).1
      simpa only [List.sum_cons, Nat.add_assoc] using
        van (s :: t) (ht.cons_cons s) (List.cons_ne_nil _ _)
    let copy : Retract X (biproduct (fun _ : Fin (a + 1) => X)) :=
      ⟨biproduct.ι (fun _ : Fin (a + 1) => X) 0, biproduct.π _ 0,
        biproduct.ι_π_self (fun _ : Fin (a + 1) => X) 0⟩
    let l := (r.trans copy).trans (Retract.ofIso left.symm)
    have : Subsingleton (Ext T.X₃ V 1) := vanRight [] (List.nil_sublist _)
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ exactSeq V (Ext.mk₀ l.r) (add_zero 1)
      (Subsingleton.elim _ _)
    have hl : T.f ≫ Ext.homEquiv₀ v = l.r := by
      apply (Ext.mk₀_bijective _ _).injective
      simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv
    apply ih (show Retract V T.X₂ from ⟨l.i ≫ T.f, Ext.homEquiv₀ v, by rw [Category.assoc, hl, l.retract]⟩)
    intro t ht hne
    have : Subsingleton (Ext T.X₁ V (t.sum + 1)) := subsingleton_ext_of_source_summandsOfFiniteSums V
      (show summandsOfFiniteSums X T.X₁ from ⟨a + 1, ⟨Retract.ofIso left⟩⟩)
      _ (van t (ht.cons s) hne)
    have := vanRight t ht
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₂ exactSeq V z (Subsingleton.elim _ _)
    rw [Subsingleton.elim w 0, Ext.comp_zero]

/-- A reducing sequence ending in projective dimension at most d gives a finite ARC test.
The ring-Ext tests stop at d; the self-Ext tests use only the nonempty subsums of the shifts. -/
theorem projective_iff_ext_of_reducing_sequence [IsNoetherianRing R] {X Y : ModuleCat.{u} R}
    [Module.Finite R X] {ss : List ℕ} (h : IsReducingSequence X ss Y)
    (d : ℕ) (hd : HasProjectiveDimensionLE Y d) :
    Module.Projective R X ↔
      (∀ i, 0 < i → i ≤ d → Subsingleton (Ext X (ModuleCat.of R R) i)) ∧
      (∀ t : List ℕ, t.Sublist ss → t ≠ [] → Subsingleton (Ext X X (t.sum + 1))) := by
  constructor
  · intro hp
    have : Projective X := X.projective_of_categoryTheory_projective
    refine ⟨?_, fun t _ _ => Ext.subsingleton_of_projective X X t.sum⟩
    intro i hi _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact Ext.subsingleton_of_projective X _ n
  · rintro ⟨hR, hM⟩
    obtain ⟨r⟩ := h.retract_of_ext_vanishing (Retract.refl X) hM
    exact (projective_iff_ext_vanishing_of_projectiveDimensionLE X d
      (r.hasProjectiveDimensionLT (d + 1))).2 hR

/-- ARC for a module admitting a finite reducing sequence to finite projective dimension. -/
theorem commutative_of_finite_reducing_projective_dimension [IsNoetherianRing R]
    {X Y : ModuleCat.{u} R} [Module.Finite R X] {ss : List ℕ}
    (h : IsReducingSequence X ss Y) (d : ℕ) (hd : HasProjectiveDimensionLE Y d) :
    CommutativeAuslanderReiten R X := fun hR hM =>
  (projective_iff_ext_of_reducing_sequence h d hd).2
    ⟨fun i hi _ => hR i hi, fun t _ _ => hM (t.sum + 1) (Nat.zero_lt_succ _)⟩

/-- For a reduction of a c-th syzygy to projective dimension at most d, the
specified finite Ext windows imply pd X ≤ c+d. Taking residue-field coefficients
then gives precisely the vanishing needed in the local formulation of ARC. -/
theorem projectiveDimensionLE_of_reducing_syzygy {X K Y : ModuleCat.{u} R}
    {c d : ℕ} {ss : List ℕ} (syz : IsFiniteFreeSyzygy X c K)
    (red : IsReducingSequence K ss Y) (hd : HasProjectiveDimensionLE Y d)
    (hM : ∀ t : List ℕ, t.Sublist ss → t ≠ [] → Subsingleton (Ext X X (t.sum + 1)))
    (hR : ∀ t : List ℕ, t.Sublist ss → t ≠ [] → ∀ i,
      t.sum + 1 ≤ i → i ≤ t.sum + 1 + c → Subsingleton (Ext X (ModuleCat.of R R) i)) :
    HasProjectiveDimensionLE X (c + d) := by
  obtain ⟨r⟩ := red.retract_of_ext_vanishing (Retract.refl K) (by
    intro t ht hne
    apply (syz.ext_source_shift_iff K t.sum).1
    rw [Nat.add_comm c (t.sum + 1)]
    exact (syz.ext_shift_iff (t.sum + 1) (hR t ht hne)).2 (hM t ht hne))
  have : HasProjectiveDimensionLE K d := r.hasProjectiveDimensionLT (d + 1)
  apply HasProjectiveDimensionLT.mk
  intro i hi N z
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hi
  have bound := HasProjectiveDimensionLT.subsingleton K (d + 1) (d + n + 1) (by omega) N
  have van := (syz.ext_source_shift_iff N (d + n)).2 bound
  have : Subsingleton (Ext X N i) := (show c + (d + n + 1) = i by omega) ▸ van
  exact Subsingleton.elim z 0

/-- A reducing sequence on any finite free syzygy gives a concrete positive
degree of residue-field Ext vanishing under the two ARC hypotheses. -/
theorem residueField_ext_vanishing_of_reducing_syzygy [IsLocalRing R]
    {X K Y : ModuleCat.{u} R} {c d : ℕ} {ss : List ℕ}
    (syz : IsFiniteFreeSyzygy X c K) (red : IsReducingSequence K ss Y)
    (hd : HasProjectiveDimensionLE Y d)
    (hR : ∀ i > 0, Subsingleton (Ext X (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext X X i)) :
    Subsingleton (Ext X (ModuleCat.of R (ResidueField R)) (c + d + 1)) := by
  have := projectiveDimensionLE_of_reducing_syzygy syz red hd
    (fun t _ _ => hM _ (by omega)) (fun t _ _ i hi _ => hR i (by omega))
  exact HasProjectiveDimensionLT.subsingleton X (c + d + 1) _ le_rfl _

/-- A summand of any syzygy of a module satisfying both ARC hypotheses is
projective whenever that summand admits a finite reduction to finite pd. -/
theorem projective_summand_of_reducing_arc_syzygy [IsNoetherianRing R]
    {X K V Y : ModuleCat.{u} R} [Module.Finite R V] {c d : ℕ} {ss : List ℕ}
    (syz : IsFiniteFreeSyzygy X c K) (r : Retract V K) (red : IsReducingSequence V ss Y)
    (hd : HasProjectiveDimensionLE Y d)
    (hR : ∀ i > 0, Subsingleton (Ext X (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext X X i)) : Module.Projective R V := by
  obtain ⟨hKR, hKK⟩ := syz.self_ext_iff hR
  apply commutative_of_finite_reducing_projective_dimension red d hd
  · intro i hi
    exact subsingleton_of_group_retract
      (r.op.map (extFunctor (C := ModuleCat.{u} R) i ⋙ (evaluation _ _).obj (ModuleCat.of R R)))
      (hKR i hi)
  · intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact subsingleton_self_ext_of_retract r _ ((hKK n).2 (hM _ hi))

/-- The general commutative ARC is equivalent to finding, for each finite local
ARC module, some syzygy with a finite reducing sequence ending in finite projective
dimension. The syzygy order, shifts, and terminal bound can depend on the module. -/
theorem general_iff_exists_reducing_syzygy :
    (∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (M : Type u) [AddCommGroup M]
      [Module A M] [Module.Finite A M], CommutativeAuslanderReiten A M) ↔
    (∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      (X : ModuleCat.{u} A) [Module.Finite A X],
      (∀ i > 0, Subsingleton (Ext X (ModuleCat.of A A) i)) →
      (∀ i > 0, Subsingleton (Ext X X i)) →
      ∃ (c d : ℕ) (ss : List ℕ) (K Y : ModuleCat.{u} A),
        IsFiniteFreeSyzygy X c K ∧ IsReducingSequence K ss Y ∧ HasProjectiveDimensionLE Y d) := by
  constructor
  · intro h A _ _ _ X _ hR hM
    have : Module.Projective A X := h A X hR hM
    have : Projective X := X.projective_of_categoryTheory_projective
    exact ⟨0, 0, [], X, X, .zero, .nil X, (projective_iff_hasProjectiveDimensionLE_zero X).1 inferInstance⟩
  · intro h
    apply general_iff_local_residue_field_vanishing.2
    intro A _ _ _ X _ hR hM
    obtain ⟨c, d, _, _, _, syz, red, hd⟩ := h A X hR hM
    exact ⟨c + d, residueField_ext_vanishing_of_reducing_syzygy syz red hd hR hM⟩

end

/-! ## One-step reducing sequences over hypersurfaces -/

section

variable {R : Type u} [CommRing R]

/-- An exact two-periodic complex gives a one-step reducing sequence for its cokernel.
The chosen coordinates on G give the finite free cover used for its first syzygy. -/
theorem reducingSequence_of_exact_pair {F G : Type u}
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    {r : ℕ} (coords : G ≃ₗ[R] (Fin r → R)) (f : F →ₗ[R] G) (g : G →ₗ[R] F)
    (hfg : Function.Exact f g) (hgf : Function.Exact g f)
    (X : ModuleCat.{u} R) (e : (G ⧸ f.range) ≃ₗ[R] X) :
    IsReducingSequence X [1] (ModuleCat.of R F) := by
  let p := e.toLinearMap.comp (f.range.mkQ.comp coords.symm.toLinearMap)
  have hp : Function.Surjective p := e.surjective.comp (f.range.mkQ_surjective.comp coords.symm.surjective)
  have hk : p.ker = f.range.comap coords.symm.toLinearMap := by
    rw [show p.ker = (f.range.mkQ.comp coords.symm.toLinearMap).ker from e.ker_comp _,
      LinearMap.ker_comp, Submodule.ker_mkQ]
  let k := (LinearEquiv.ofEq _ _ hk).trans (coords.symm.ofSubmodule' f.range)
  have syz : IsFiniteFreeSyzygy X 1 (ModuleCat.of R f.range) := .step .zero p hp k.symm.toModuleIso
  let source := (LinearEquiv.ofEq _ _ ((LinearMap.ker_rangeRestrict f).trans hgf.linearMap_ker_eq)).trans
    (g.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hfg.linearMap_ker_eq).trans e))
  exact .cons (a := 0) (b := 0) syz (LinearMap.shortExact_shortComplexKer f.surjective_rangeRestrict)
    (source.toModuleIso ≪≫ (biproductUniqueIso (fun _ : Fin 1 => X)).symm)
    (biproductUniqueIso (fun _ : Fin 1 => ModuleCat.of R f.range)).symm (.nil _)

end

section

variable {Q : Type u} [CommRing Q]

/-- A finite module over Q/(x) of ambient projective dimension at most one admits a
single reduction of syzygy order one to a projective module. The two short exact
sequences come from Eisenbud's matrix factorization construction
([Trans. AMS 260 (1980)](https://doi.org/10.1090/S0002-9947-1980-0570778-7)). -/
theorem exists_reducingSequence_of_hypersurface_ambient_dimension_one
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M]
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) 1) :
    ∃ P : ModuleCat.{u} (Q ⧸ Ideal.span {x}), IsReducingSequence M [1] P ∧ Projective P := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module Q M := (U.obj M).isModule
  have : IsScalarTower Q A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Q M := Module.Finite.trans A M
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' Q M
  let K := ModuleCat.of Q f.ker
  have : Projective K := (projective_iff_hasProjectiveDimensionLE_zero K).2
    (((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff 0 inferInstance).1 hd)
  have : Module.Projective Q f.ker := K.projective_of_module_projective
  let i := f.ker.subtype
  obtain ⟨g, hig, hgi, ⟨e⟩⟩ := exists_hypersurface_factorization_of_presentation x i
    f.ker.injective_subtype f f.exact_subtype_ker_map hf
  let coords := ((QuotSMulTop.equivQuotTensor x (Fin r → Q)).extendScalarsOfSurjective
    (S := A) Ideal.Quotient.mk_surjective).trans (TensorProduct.piScalarRight Q A A (Fin r))
  have : Module.Projective A (QuotSMulTop x f.ker) := Module.Projective.of_equiv'
    ((QuotSMulTop.equivQuotTensor x f.ker).extendScalarsOfSurjective (S := A) Ideal.Quotient.mk_surjective).symm
  exact ⟨_, reducingSequence_of_exact_pair coords (quotientScalarMap x i) (quotientScalarMap x g)
    (exact_quotientScalarMap_of_factorization x i g hig hgi (Module.Flat.isSMulRegular_of_isRegular hx))
    (exact_quotientScalarMap_of_factorization x g i hgi hig (Module.Flat.isSMulRegular_of_isRegular hx)) M e,
    (ModuleCat.of A (QuotSMulTop x f.ker)).projective_of_categoryTheory_projective⟩

/-- For a module over Q/(x), each finite free syzygy lowers an ambient dimension
bound by one until it reaches one. -/
theorem IsFiniteFreeSyzygy.hypersurface_ambient_dimension (x : Q) (hx : IsRegular x)
    {M K : ModuleCat.{u} (Q ⧸ Ideal.span {x})} {c : ℕ} (syz : IsFiniteFreeSyzygy M c K)
    (d : ℕ) (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) (c + d + 1)) :
    HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj K) (d + 1) := by
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  induction syz generalizing d with
  | zero => simpa using hd
  | @step c r Y K prev f hf e ih =>
    have hY := ih (d + 1) ((show c + 1 + d + 1 = c + (d + 1) + 1 by omega) ▸ hd)
    have : HasProjectiveDimensionLT (f.shortComplexKer.map U).X₂ 2 := hypersurface_free_cover_dimension x hx r
    have : HasProjectiveDimensionLE (U.obj (ModuleCat.of _ f.ker)) (d + 1) :=
      ((LinearMap.shortExact_shortComplexKer hf).map_of_exact U).hasProjectiveDimensionLT_X₁
        (d + 2) (hasProjectiveDimensionLT_of_ge _ 2 (d + 2) (by omega)) hY
    exact ((Retract.ofIso e).map U).hasProjectiveDimensionLT (d + 2)

/-- If pd over Q is at most c+1, a c-th finite free syzygy over Q/(x) has a
single reduction of order one ending in a projective module. This constructs a
witness for the reducing-sequence criterion without any Ext vanishing hypothesis. -/
theorem exists_reducing_syzygy_of_hypersurface_ambient_dimension [IsNoetherianRing Q]
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] (c : ℕ)
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M) (c + 1)) :
    ∃ K P : ModuleCat.{u} (Q ⧸ Ideal.span {x}),
      IsFiniteFreeSyzygy M c K ∧ IsReducingSequence K [1] P ∧ Projective P := by
  obtain ⟨K, hfin, syz⟩ := exists_finiteFreeSyzygy M c
  obtain ⟨P, red, hp⟩ := exists_reducingSequence_of_hypersurface_ambient_dimension_one x hx K
    (syz.hypersurface_ambient_dimension x hx 0 (by simpa using hd))
  exact ⟨K, P, syz, red, hp⟩

/-- Every finite module over a hypersurface in a regular Noetherian ring admits a
finite free syzygy with a single reduction of order one ending in a projective module. -/
theorem exists_reducing_syzygy_of_regular_hypersurface [IsRegularRing Q]
    (x : Q) (hx : IsRegular x) (M : ModuleCat.{u} (Q ⧸ Ideal.span {x}))
    [Module.Finite (Q ⧸ Ideal.span {x}) M] :
    ∃ (c : ℕ) (K P : ModuleCat.{u} (Q ⧸ Ideal.span {x})),
      IsFiniteFreeSyzygy M c K ∧ IsReducingSequence K [1] P ∧ Projective P := by
  let A := Q ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module Q M := (U.obj M).isModule
  have : IsScalarTower Q A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Q (U.obj M) := Module.Finite.trans A M
  obtain ⟨c, hd⟩ := exists_projectiveDimensionLE_of_regularRing (U.obj M)
  exact ⟨c, exists_reducing_syzygy_of_hypersurface_ambient_dimension x hx M c
    (hasProjectiveDimensionLT_of_ge _ (c + 1) (c + 2) (by omega))⟩

end

/-! ## Reducing sequences along regular quotients

The change of rings step uses the two exact maps of the reduced presentation,
as in Eisenbud's matrix factorization construction. Recording each successive
regular quotient gives a finite self-Ext test for a complete intersection.
See also Auslander, Ding and Solberg, [*Liftings and weak liftings of modules*](https://doi.org/10.1006/jabr.1993.1076),
and Araya, Hiramatsu and Takahashi, [arXiv:2604.12205](https://arxiv.org/abs/2604.12205).
-/

section
open scoped TensorProduct Pointwise
variable {R : Type u} [CommRing R]

/-- Reduction of a module by x, with its quotient-ring scalar structure. -/
abbrev regularQuotientModule (x : R) (X : ModuleCat.{u} R) :
    ModuleCat.{u} (R ⧸ Ideal.span {x}) := ModuleCat.of _ (QuotSMulTop x X)

private noncomputable def quotientModuleIso (x : R) {V W : ModuleCat.{u} R} (e : V ≅ W) :
    regularQuotientModule x V ≅ regularQuotientModule x W :=
  ((QuotSMulTop.congr x e.toLinearEquiv).extendScalarsOfSurjective
    (S := R ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective).toModuleIso

private noncomputable def quotientTensorCoords (x : R) (V : Type u) [AddCommGroup V] [Module R V] :
    QuotSMulTop x V ≃ₗ[R ⧸ Ideal.span {x}] (R ⧸ Ideal.span {x}) ⊗[R] V :=
  (QuotSMulTop.equivQuotTensor x V).extendScalarsOfSurjective Ideal.Quotient.mk_surjective

private noncomputable def quotientPowerCoords (x : R) (r : ℕ) :
    QuotSMulTop x (Fin r → R) ≃ₗ[R ⧸ Ideal.span {x}] (Fin r → R ⧸ Ideal.span {x}) :=
  (quotientTensorCoords x _).trans (TensorProduct.piScalarRight R _ _ (Fin r))

private noncomputable def quotientCopiesIso (x : R) (V : ModuleCat.{u} R) (n : ℕ) :
    regularQuotientModule x (biproduct (fun _ : Fin n => V)) ≅
      biproduct (fun _ : Fin n => regularQuotientModule x V) :=
  let A := R ⧸ Ideal.span {x}
  quotientModuleIso x (ModuleCat.biproductIsoPi (fun _ : Fin n => V)) ≪≫ (quotientTensorCoords x (Fin n → V)).toModuleIso ≪≫
    (TensorProduct.piRight R A A (fun _ : Fin n => ↥V)).toModuleIso ≪≫
    (LinearEquiv.piCongrRight (fun _ : Fin n => (quotientTensorCoords x V).symm)).toModuleIso ≪≫
    (ModuleCat.biproductIsoPi (fun _ : Fin n => regularQuotientModule x V)).symm

private theorem regular_on_copies (x : R) {V W : ModuleCat.{u} R} {n : ℕ}
    (e : W ≅ biproduct (fun _ : Fin n => V)) (h : IsSMulRegular V x) : IsSMulRegular W x :=
  ((e ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv.isSMulRegular_congr x).2
    (fun _ _ hab => funext fun j => h (congrFun hab j))

private theorem injective_quotientScalarMap (x : R) {U V W : Type u}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hW : IsSMulRegular W x) : Function.Injective (quotientScalarMap x f) := by
  change Function.Injective (QuotSMulTop.map x f)
  have hz := (LinearMap.exact_zero_iff_injective U f).mpr hf
  have he := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last hz hex hW
  simpa only [map_zero, LinearMap.exact_zero_iff_injective] using he

/-- Reducing a finite free resolution modulo a common regular element preserves its
syzygies. Multiplication by that element is also injective on each syzygy. -/
theorem IsFiniteFreeSyzygy.mod_regular {X K : ModuleCat.{u} R} {n : ℕ}
    (h : IsFiniteFreeSyzygy X n K) (x : R) (hx : IsRegular x) (hX : IsSMulRegular X x) :
    IsFiniteFreeSyzygy (regularQuotientModule x X) n (regularQuotientModule x K) ∧ IsSMulRegular K x := by
  induction h with
  | zero => exact ⟨.zero, hX⟩
  | @step n r Y K prev f hf iso ih =>
    let i := quotientScalarMap x f.ker.subtype
    let p := quotientScalarMap x f
    have he : Function.Exact i p := QuotSMulTop.map_exact x f.exact_subtype_ker_map hf
    have hi := injective_quotientScalarMap x f.ker.subtype f f.ker.injective_subtype f.exact_subtype_ker_map ih.2
    let coords := quotientPowerCoords x r
    let q := p.comp coords.symm.toLinearMap
    let kerIso := (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ he.linearMap_ker_eq.symm)
    let coordIso := (coords.symm.ofSubmodule' p.ker).symm.trans
      (LinearEquiv.ofEq _ q.ker (LinearMap.ker_comp coords.symm.toLinearMap p).symm)
    have reg : IsSMulRegular (Fin r → R) x := Module.Flat.isSMulRegular_of_isRegular hx
    exact ⟨.step ih.1 q ((QuotSMulTop.map_surjective x hf).comp coords.symm.surjective)
      (quotientModuleIso x iso ≪≫ kerIso.toModuleIso ≪≫ coordIso.toModuleIso),
      (iso.toLinearEquiv.isSMulRegular_congr x).2 (reg.submodule f.ker x)⟩

/-- Modulo an element regular on the ring and the starting module, the same orders
and multiplicities give a reducing sequence, and the endpoint is regular for x. -/
theorem IsReducingSequence.mod_regular {X Y : ModuleCat.{u} R} {ss : List ℕ}
    (h : IsReducingSequence X ss Y) (x : R) (hx : IsRegular x) (hX : IsSMulRegular X x) :
    IsReducingSequence (regularQuotientModule x X) ss (regularQuotientModule x Y) ∧ IsSMulRegular Y x := by
  induction h with
  | nil => exact ⟨.nil _, hX⟩
  | @cons X K Y T s a b ss syz hT left right tail ih =>
    obtain ⟨syz', hK⟩ := syz.mod_regular x hx hX
    have h₁ := regular_on_copies x left hX
    have h₃ := regular_on_copies x right hK
    have inj := (ModuleCat.mono_iff_injective _).1 hT.mono_f
    have surj := (ModuleCat.epi_iff_surjective _).1 hT.epi_g
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1 hT.exact
    have h₂ := isSMulRegular_of_range_eq_ker (f := T.f.hom) (g := T.g.hom) inj
      hex.linearMap_ker_eq.symm h₁ h₃
    obtain ⟨tail', hY⟩ := ih h₂
    let i := quotientScalarMap x T.f.hom
    let p := quotientScalarMap x T.g.hom
    have ex : Function.Exact i p := QuotSMulTop.map_exact x hex surj
    let S := ModuleCat.shortComplexOfCompEqZero i p ex.linearMap_comp_eq_zero
    have hS := ModuleCat.shortComplex_shortExact S ex
      (injective_quotientScalarMap x T.f.hom T.g.hom inj hex h₃) (QuotSMulTop.map_surjective x surj)
    exact ⟨.cons syz' hS (quotientModuleIso x left ≪≫ quotientCopiesIso x X (a + 1))
      (quotientModuleIso x right ≪≫ quotientCopiesIso x K (b + 1)) tail', hY⟩

/-- Concatenate the exact sequences and retain the order of their syzygy shifts. -/
theorem IsReducingSequence.append {X Y Z : ModuleCat.{u} R} {ss ts : List ℕ}
    (h : IsReducingSequence X ss Y) (k : IsReducingSequence Y ts Z) : IsReducingSequence X (ss ++ ts) Z := by
  induction h with
  | nil => exact k
  | cons syz exactSeq left right _ ih => exact .cons syz exactSeq left right (ih k)

/-- Any finite free ambient cover yields the first reducing step over R/(x).
Its middle term is the ambient kernel modulo x, even when the kernel has infinite
projective dimension. -/
theorem reducingSequence_of_ambient_cover (x : R) (hx : IsRegular x)
    (M : ModuleCat.{u} (R ⧸ Ideal.span {x})) {r : ℕ}
    (f : (Fin r → R) →ₗ[R] (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M)
    (hf : Function.Surjective f) :
    IsReducingSequence M [1] (regularQuotientModule x (ModuleCat.of R f.ker)) := by
  let A := R ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module R M := (U.obj M).isModule
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let i := f.ker.subtype
  obtain ⟨g, hig, hgi, ⟨e⟩⟩ := exists_hypersurface_factorization_of_presentation (M := M) x i
    f.ker.injective_subtype f f.exact_subtype_ker_map hf
  have reg : IsSMulRegular (Fin r → R) x := Module.Flat.isSMulRegular_of_isRegular hx
  exact reducingSequence_of_exact_pair (quotientPowerCoords x r) (quotientScalarMap x i) (quotientScalarMap x g)
    (exact_quotientScalarMap_of_factorization x i g hig hgi reg)
    (exact_quotientScalarMap_of_factorization x g i hgi hig (reg.submodule f.ker x)) M e

/-- Reducing a finite module by a common regular element preserves an upper bound
on projective dimension after passage to the quotient ring. -/
theorem projectiveDimensionLE_mod_regular [IsNoetherianRing R] (x : R) (hx : IsRegular x)
    (X : ModuleCat.{u} R) [Module.Finite R X] (hX : IsSMulRegular X x)
    (d : ℕ) (hd : HasProjectiveDimensionLE X d) : HasProjectiveDimensionLE (regularQuotientModule x X) d := by
  apply HasProjectiveDimensionLT.mk
  intro i hi N z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  let A := R ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module R N := (U.obj N).isModule
  have : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have := subsingleton_ext_reduce_source x (Module.Flat.isSMulRegular_of_isRegular hx) N X hX n
    (HasProjectiveDimensionLT.subsingleton X (d + 1) (n + 1) hi (U.obj N))
  exact Subsingleton.elim z 0

end

section
open scoped TensorProduct
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- A reducing sequence for the ambient kernel extends by one step on passing
to a principal regular quotient. The terminal projective-dimension bound is preserved. -/
theorem reducingSequence_of_ambient_kernel (x : R) (hx : IsRegular x)
    (M : ModuleCat.{u} (R ⧸ Ideal.span {x})) {r : ℕ}
    (f : (Fin r → R) →ₗ[R] (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M)
    (hf : Function.Surjective f) {Y : ModuleCat.{u} R} [Module.Finite R Y] {ss : List ℕ}
    (red : IsReducingSequence (ModuleCat.of R f.ker) ss Y) (d : ℕ) (hd : HasProjectiveDimensionLE Y d) :
    IsReducingSequence M (1 :: ss) (regularQuotientModule x Y) ∧
      HasProjectiveDimensionLE (regularQuotientModule x Y) d := by
  have reg : IsSMulRegular (Fin r → R) x := Module.Flat.isSMulRegular_of_isRegular hx
  obtain ⟨red', hY⟩ := red.mod_regular x hx (reg.submodule f.ker x)
  exact ⟨(reducingSequence_of_ambient_cover x hx M f hf).append red',
    projectiveDimensionLE_mod_regular x hx Y hY d hd⟩

/-- A sequence of c successive reductions of syzygy order one needs only
self-Ext in degrees 2 through c+1, and ring-Ext through the terminal pd bound. -/
theorem projective_iff_ext_window_of_unit_reductions {X Y : ModuleCat.{u} R}
    [Module.Finite R X] (c d : ℕ) (red : IsReducingSequence X (List.replicate c 1) Y)
    (hd : HasProjectiveDimensionLE Y d) :
    Module.Projective R X ↔ (∀ i, 0 < i → i ≤ d → Subsingleton (Ext X (ModuleCat.of R R) i)) ∧
      (∀ i, 2 ≤ i → i ≤ c + 1 → Subsingleton (Ext X X i)) := by
  constructor
  · intro hp
    have : Projective X := X.projective_of_categoryTheory_projective
    refine ⟨(projective_iff_ext_of_reducing_sequence red d hd).1 hp |>.1, fun i hi _ => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact Ext.subsingleton_of_projective X X n
  · rintro ⟨hR, hM⟩
    apply (projective_iff_ext_of_reducing_sequence red d hd).2
    refine ⟨hR, ?_⟩
    intro t ht hn
    obtain ⟨n, hnc, rfl⟩ := List.sublist_replicate_iff.mp ht
    have hn' : n ≠ 0 := fun h => hn (by simp [h])
    simpa using hM (n + 1) (by omega) (by omega)

end


section
variable {R S : Type u} [CommRing R] [CommRing S]
variable (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private noncomputable def mapFreePowerIso (unitIso : F.obj (ModuleCat.of R R) ≅ ModuleCat.of S S) (r : ℕ) :
    F.obj (ModuleCat.of R (Fin r → R)) ≅ ModuleCat.of S (Fin r → S) :=
  let V := fun _ : Fin r => ModuleCat.of R R
  F.mapIso (ModuleCat.biproductIsoPi V).symm ≪≫ F.mapBiproduct V ≪≫
    biproduct.mapIso (fun _ : Fin r => unitIso) ≪≫ ModuleCat.biproductIsoPi (fun _ : Fin r => ModuleCat.of S S)

private theorem map_syzygy_with_source_iso (unitIso : F.obj (ModuleCat.of R R) ≅ ModuleCat.of S S)
    {X K : ModuleCat.{u} R} {s : ℕ} (syz : IsFiniteFreeSyzygy X s K)
    {X' : ModuleCat.{u} S} (e : X' ≅ F.obj X) :
    ∃ K' : ModuleCat.{u} S, IsFiniteFreeSyzygy X' s K' ∧ Nonempty (K' ≅ F.obj K) := by
  induction syz with
  | zero => exact ⟨X', .zero, ⟨e⟩⟩
  | @step n r Y K prev f hf eK ih =>
    obtain ⟨Y', prev', ⟨eY⟩⟩ := ih
    let T := f.shortComplexKer.map F
    have hT : T.ShortExact := (LinearMap.shortExact_shortComplexKer hf).map_of_exact F
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1 hT.exact
    let coords := (mapFreePowerIso F unitIso r).toLinearEquiv
    let q := T.g.hom.comp coords.symm.toLinearMap
    let p := eY.toLinearEquiv.symm.toLinearMap.comp q
    let k := (LinearEquiv.ofInjective T.f.hom ((ModuleCat.mono_iff_injective _).1 hT.mono_f)).trans
      (LinearEquiv.ofEq _ _ hex.linearMap_ker_eq.symm)
    let l := (coords.symm.ofSubmodule' T.g.hom.ker).symm.trans
      (LinearEquiv.ofEq _ p.ker ((LinearMap.ker_comp coords.symm.toLinearMap T.g.hom).symm.trans
        (eY.toLinearEquiv.symm.ker_comp q).symm))
    have hp : Function.Surjective p := eY.toLinearEquiv.symm.surjective.comp
      (((ModuleCat.epi_iff_surjective _).1 hT.epi_g).comp coords.symm.surjective)
    exact ⟨F.obj K, .step prev' p hp (F.mapIso eK ≪≫ k.toModuleIso ≪≫ l.toModuleIso), ⟨Iso.refl _⟩⟩

/-- An exact additive functor sending the rank-one free module to the rank-one
free module transports a reducing sequence, including all its syzygy orders. -/
theorem IsReducingSequence.map_exact (unitIso : F.obj (ModuleCat.of R R) ≅ ModuleCat.of S S)
    {X Y : ModuleCat.{u} R} {ss : List ℕ} (red : IsReducingSequence X ss Y)
    {X' : ModuleCat.{u} S} (e : X' ≅ F.obj X) :
    ∃ Y' : ModuleCat.{u} S, IsReducingSequence X' ss Y' ∧ Nonempty (Y' ≅ F.obj Y) := by
  induction red generalizing X' with
  | nil => exact ⟨X', .nil _, ⟨e⟩⟩
  | @cons X K Y T s a b ss syz hT left right tail ih =>
    obtain ⟨K', syz', ⟨eK⟩⟩ := map_syzygy_with_source_iso F unitIso syz e
    obtain ⟨Y', tail', eY⟩ := ih (Iso.refl _)
    refine ⟨Y', .cons (a := a) (b := b) syz' (hT.map_of_exact F) ?_ ?_ tail', eY⟩
    · exact F.mapIso left ≪≫ F.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ : Fin (a + 1) => e.symm)
    · exact F.mapIso right ≪≫ F.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ : Fin (b + 1) => eK.symm)

end

section
variable {R S : Type u} [CommRing R] [CommRing S]

private theorem finite_restrict_surjection (f : R →+* S) (hf : Function.Surjective f)
    (X : ModuleCat.{u} S) [Module.Finite S X] : Module.Finite R ((ModuleCat.restrictScalars f).obj X) := by
  let : Algebra R S := f.toAlgebra
  let : Module R X := ((ModuleCat.restrictScalars f).obj X).isModule
  have : IsScalarTower R S X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite R S := Module.Finite.of_surjective (Algebra.linearMap R S) hf
  exact Module.Finite.trans S X

private theorem transport_reduction_of_ringEquiv (e : R ≃+* S) (M : ModuleCat.{u} S)
    {Y : ModuleCat.{u} R} [Module.Finite R Y] {ss : List ℕ} (d : ℕ)
    (red : IsReducingSequence ((ModuleCat.restrictScalars e.toRingHom).obj M) ss Y)
    (hd : HasProjectiveDimensionLE Y d) :
    ∃ P : ModuleCat.{u} S, Module.Finite S P ∧ IsReducingSequence M ss P ∧ HasProjectiveDimensionLE P d := by
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.symm
  obtain ⟨P, hP, ⟨i⟩⟩ := red.map_exact E.functor (ModuleCat.restrictScalarsIsoOfEquiv e.symm)
    (E.counitIso.symm.app M)
  have : Module.Finite S (E.functor.obj Y) := finite_restrict_surjection e.symm.toRingHom e.symm.surjective Y
  have : HasProjectiveDimensionLE (E.functor.obj Y) d := by
    apply HasProjectiveDimensionLT.mk
    intro n hn N z
    have := HasProjectiveDimensionLT.subsingleton Y (d + 1) n hn (E.inverse.obj N)
    have : Subsingleton (Ext (E.functor.obj Y) N n) := E.toAdjunction.extEquiv.injective.subsingleton
    exact Subsingleton.elim z 0
  exact ⟨P, Module.Finite.equiv i.symm.toLinearEquiv, hP, (Retract.ofIso i).hasProjectiveDimensionLT _⟩

end

/-! ## Change of coefficients across a regular equation -/

section
variable {R : Type u} [CommRing R]

/-- Multiplication by x followed by the principal quotient map. -/
noncomputable abbrev principalQuotientComplex (x : R) : ShortComplex (ModuleCat.{u} R) :=
  let I : Ideal R := Ideal.span {x}
  let q : R →ₗ[R] R ⧸ I := (Ideal.Quotient.mkₐ R I).toLinearMap
  ModuleCat.shortComplexOfCompEqZero (x • LinearMap.id : R →ₗ[R] R) q (by
    apply LinearMap.ext
    intro a
    change Ideal.Quotient.mk I (x * a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩))

theorem principalQuotientComplex_shortExact (x : R) (hx : IsRegular x) :
    (principalQuotientComplex x).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro a
    change Ideal.Quotient.mk (Ideal.span {x}) a = 0 ↔ ∃ b, x * b = a
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  · exact hx.left
  · exact Ideal.Quotient.mk_surjective

/-- Restricting scalars along a principal quotient preserves the whole Hom group. -/
noncomputable def quotientRestrictionHomEquiv (x : R) (M N : ModuleCat.{u} (R ⧸ Ideal.span {x})) :
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    (M ⟶ N) ≃+ (U.obj M ⟶ U.obj N) :=
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  { toFun := U.map
    invFun := fun p => ModuleCat.ofHom
      { toFun := p.hom
        map_add' := p.hom.map_add
        map_smul' := fun a v => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
          exact p.hom.map_smul r v }
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

theorem ringExt_connecting_bijective (x : R) (hx : IsRegular x)
    (M : ModuleCat.{u} (R ⧸ Ideal.span {x})) :
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    Function.Bijective ((principalQuotientComplex_shortExact x hx).extClass.postcomp (U.obj M) (zero_add 1)) := by
  let I : Ideal R := Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
  let X := U.obj M
  have hT := principalQuotientComplex_shortExact x hx
  have ann (v : X) : x • v = 0 := by
    change Ideal.Quotient.mk I x • (v : M) = 0
    rw [show Ideal.Quotient.mk I x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), zero_smul]
  have hHom (p : X ⟶ ModuleCat.of R R) : p = 0 := by
    ext v
    apply hx.left
    change x • p.hom v = x * 0
    rw [← p.hom.map_smul, ann, map_zero, mul_zero]
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro z hz
    obtain ⟨v, rfl⟩ := Ext.covariant_sequence_exact₃ X hT z (zero_add 1) hz
    have hv : v = 0 := Ext.addEquiv₀.injective (by rw [map_zero]; exact hHom _)
    rw [hv, Ext.zero_comp]
  · intro z
    refine Ext.covariant_sequence_exact₁ X hT z ?_ (zero_add 1)
    have hzX : x • 𝟙 X = 0 := ModuleCat.hom_ext (LinearMap.ext ann)
    change z.comp (Ext.mk₀ (x • 𝟙 (ModuleCat.of R R))) (add_zero 1) = 0
    rw [Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]
    calc
      x • z = (Ext.mk₀ (x • 𝟙 X)).comp z (zero_add 1) := by rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
      _ = 0 := by rw [hzX, Ext.mk₀_zero, Ext.zero_comp]

/-- Rees' change of rings in degree zero, natural in a module over the quotient.
The connecting class is the extension given by multiplication by x. -/
noncomputable def quotientHom_ringExtOne_equiv (x : R) (hx : IsRegular x)
    (M : ModuleCat.{u} (R ⧸ Ideal.span {x})) :
    let A := R ⧸ Ideal.span {x}
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    (M ⟶ ModuleCat.of A A) ≃+ Ext (U.obj M) (ModuleCat.of R R) 1 :=
  let A := R ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  (quotientRestrictionHomEquiv x M (ModuleCat.of A A)).trans
    (Ext.addEquiv₀.symm.trans (AddEquiv.ofBijective
      ((principalQuotientComplex_shortExact x hx).extClass.postcomp (U.obj M) (zero_add 1))
      (ringExt_connecting_bijective x hx M)))

private theorem quotientHom_ringExtOne_naturality (x : R) (hx : IsRegular x)
    {M N : ModuleCat.{u} (R ⧸ Ideal.span {x})} (f : M ⟶ N) (g : N ⟶ ModuleCat.of _ (R ⧸ Ideal.span {x})) :
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    quotientHom_ringExtOne_equiv x hx M (f ≫ g) =
      (Ext.mk₀ (U.map f)).comp (quotientHom_ringExtOne_equiv x hx N g) (zero_add 1) := by
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let δ : Ext (U.obj (ModuleCat.of _ (R ⧸ Ideal.span {x}))) (ModuleCat.of R R) 1 :=
    (principalQuotientComplex_shortExact x hx).extClass
  change (Ext.mk₀ (U.map (f ≫ g))).comp δ (zero_add 1) = (Ext.mk₀ (U.map f)).comp ((Ext.mk₀ (U.map g)).comp δ (zero_add 1)) (zero_add 1)
  rw [Ext.mk₀_comp_mk₀_assoc, U.map_comp]

/-- Vanishing form of Rees' lemma, for a regular principal quotient and any
finite module over it. Each quotient equation shifts the ring-Ext degree by one. -/
theorem subsingleton_ext_ring_regular_quotient_iff [IsNoetherianRing R] (x : R) (hx : IsRegular x)
    (M : ModuleCat.{u} (R ⧸ Ideal.span {x})) [Module.Finite (R ⧸ Ideal.span {x}) M] (i : ℕ) :
    let A := R ⧸ Ideal.span {x}
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    Subsingleton (Ext M (ModuleCat.of A A) i) ↔ Subsingleton (Ext (U.obj M) (ModuleCat.of R R) (i + 1)) := by
  let A := R ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let D := ModuleCat.of R R
  induction i generalizing M with
  | zero => exact (Ext.addEquiv₀.trans (quotientHom_ringExtOne_equiv x hx M)).toEquiv.subsingleton_congr
  | succ i ih =>
    obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A M
    let T := p.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hp
    have hS := hT.map_of_exact U
    have : HasProjectiveDimensionLT (p.shortComplexKer.map U).X₂ 2 := hypersurface_free_cover_dimension x hx r
    cases i with
    | zero =>
      change Subsingleton (Ext p.shortComplexKer.X₃ (ModuleCat.of A A) 1) ↔ Subsingleton (Ext (U.obj M) D 2)
      rw [ext_one_iff_extend _ hT]
      constructor
      · intro lift
        apply subsingleton_of_forall_eq 0
        intro z
        obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hS D z
          (Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl) (by decide : 1 + 1 = 2)
        let a := (quotientHom_ringExtOne_equiv x hx T.X₁).symm v
        obtain ⟨b, hb⟩ := lift a
        have eqn : (Ext.mk₀ (U.map T.f)).comp (quotientHom_ringExtOne_equiv x hx T.X₂ b) (zero_add 1) = v := by
          rw [← quotientHom_ringExtOne_naturality, hb]
          exact (quotientHom_ringExtOne_equiv x hx T.X₁).apply_symm_apply v
        rw [← eqn]
        exact hS.extClass_comp_assoc _
      · intro van a
        have : Subsingleton (Ext (p.shortComplexKer.map U).X₃ D 2) := van
        obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ hS D (quotientHom_ringExtOne_equiv x hx T.X₁ a)
          (by decide : 1 + 1 = 2) (Subsingleton.elim _ _)
        refine ⟨(quotientHom_ringExtOne_equiv x hx T.X₂).symm w, (quotientHom_ringExtOne_equiv x hx T.X₁).injective ?_⟩
        rw [quotientHom_ringExtOne_naturality, AddEquiv.apply_symm_apply]
        exact hw
    | succ j =>
      exact (ext_succ_iff_kernel _ hT j).trans ((ih _).trans
        (subsingleton_ext_iff_of_shortExact_source D hS (j + 2)
          (HasProjectiveDimensionLT.subsingleton _ 2 _ (by omega) D)
          (HasProjectiveDimensionLT.subsingleton _ 2 _ (by omega) D)).symm)

end

section
variable {Q R S : Type u} [CommRing Q] [CommRing R] [CommRing S]

private theorem ringExt_sourceIso {X Y : ModuleCat.{u} Q} (e : X ≅ Y) (i : ℕ) :
    Subsingleton (Ext X (ModuleCat.of Q Q) i) ↔ Subsingleton (Ext Y (ModuleCat.of Q Q) i) :=
  ((forget AddCommGrpCat).mapIso
    ((extFunctor (C := ModuleCat.{u} Q) i ⋙ (evaluation _ _).obj (ModuleCat.of Q Q)).mapIso e.symm.op)).toEquiv.subsingleton_congr

private theorem dimension_of_exact_functor_on_finite_modules [IsNoetherianRing R]
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} Q) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (c : ℕ) (bound : ∀ r : ℕ, HasProjectiveDimensionLE (F.obj (ModuleCat.of R (Fin r → R))) c)
    (X : ModuleCat.{u} R) [Module.Finite R X] (d : ℕ) (hd : HasProjectiveDimensionLE X d) :
    HasProjectiveDimensionLE (F.obj X) (c + d) := by
  induction d generalizing X with
  | zero =>
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R X
    let T := f.shortComplexKer
    have hT := LinearMap.shortExact_shortComplexKer hf
    have : Projective X := (projective_iff_hasProjectiveDimensionLE_zero X).2 hd
    have : Epi T.g := hT.epi_g
    let retr : Retract X T.X₂ := ⟨Projective.factorThru (𝟙 X) T.g, T.g, by simp⟩
    have := bound r
    exact (retr.map F).hasProjectiveDimensionLT (c + 1)
  | succ d ih =>
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R X
    have hT := LinearMap.shortExact_shortComplexKer hf
    have hk := (hT.hasProjectiveDimensionLT_X₃_iff d inferInstance).1 hd
    have : HasProjectiveDimensionLT (f.shortComplexKer.map F).X₂ (c + 1) := bound r
    exact (hT.map_of_exact F).hasProjectiveDimensionLT_X₃ (c + d + 1) (ih _ hk)
      (hasProjectiveDimensionLT_of_ge _ (c + 1) (c + d + 2) (by omega))

/-- Control of ambient dimension, reducing sequences, and ring-Ext under
successive quotients by regular equations. -/
private structure QuotientReductionBounds (f : Q →+* R) (c : ℕ) : Prop where
  free_bound (r : ℕ) : HasProjectiveDimensionLE ((ModuleCat.restrictScalars f).obj (ModuleCat.of R (Fin r → R))) c
  reduction (X : ModuleCat.{u} R) [Module.Finite R X] (d : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.restrictScalars f).obj X) (c + d)) :
    ∃ Y : ModuleCat.{u} R, Module.Finite R Y ∧ IsReducingSequence X (List.replicate c 1) Y ∧
      HasProjectiveDimensionLE Y d
  ring_ext (X : ModuleCat.{u} R) [Module.Finite R X] (i : ℕ) :
    Subsingleton (Ext X (ModuleCat.of R R) i) ↔
      Subsingleton (Ext ((ModuleCat.restrictScalars f).obj X) (ModuleCat.of Q Q) (c + i))

private theorem quotientReductionBounds_id (R : Type u) [CommRing R] :
    QuotientReductionBounds (RingHom.id R) 0 where
  free_bound r := by
    let X := ModuleCat.of R (Fin r → R)
    have : Projective X := X.projective_of_categoryTheory_projective
    have : HasProjectiveDimensionLE X 0 := (projective_iff_hasProjectiveDimensionLE_zero X).1 inferInstance
    exact (Retract.ofIso ((ModuleCat.restrictScalarsId R).app X)).hasProjectiveDimensionLT 1
  reduction X _ d hd := by
    have : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (RingHom.id R)).obj X) d := by simpa using hd
    exact ⟨X, inferInstance, .nil _, (Retract.ofIso ((ModuleCat.restrictScalarsId R).symm.app X)).hasProjectiveDimensionLT _⟩
  ring_ext X _ i := by
    rw [Nat.zero_add]
    exact ringExt_sourceIso ((ModuleCat.restrictScalarsId R).symm.app X) i

private theorem QuotientReductionBounds.of_equiv {f : Q →+* R} {c : ℕ} (h : QuotientReductionBounds f c)
    (e : R ≃+* S) (g : Q →+* S) (hg : g = e.toRingHom.comp f) : QuotientReductionBounds g c where
  free_bound r := by
    let V := ModuleCat.of S (Fin r → S)
    let iso := ModuleCat.restrictScalarsComp'App f e.toRingHom g hg V ≪≫
      (ModuleCat.restrictScalars f).mapIso (mapFreePowerIso _ (ModuleCat.restrictScalarsIsoOfEquiv e) r)
    have := h.free_bound r
    exact (Retract.ofIso iso).hasProjectiveDimensionLT _
  reduction X _ d hd := by
    let U := ModuleCat.restrictScalars e.toRingHom
    have : Module.Finite R (U.obj X) := finite_restrict_surjection _ e.surjective X
    have hh := (Retract.ofIso (ModuleCat.restrictScalarsComp'App f e.toRingHom g hg X).symm).hasProjectiveDimensionLT (c + d + 1)
    obtain ⟨Y, hf, red, hY⟩ := h.reduction (U.obj X) d hh
    exact transport_reduction_of_ringEquiv e X d red hY
  ring_ext X _ i := by
    let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
    have : Module.Finite R (E.functor.obj X) := finite_restrict_surjection _ e.surjective X
    have changeRing : Subsingleton (Ext (E.functor.obj X) (ModuleCat.of R R) i) ↔
        Subsingleton (Ext X (ModuleCat.of S S) i) :=
      E.toAdjunction.extEquiv.toEquiv.subsingleton_congr.trans
        (subsingleton_ext_iso_iff X (ModuleCat.restrictScalarsIsoOfEquiv e.symm) i)
    exact changeRing.symm.trans ((h.ring_ext (E.functor.obj X) i).trans
      (ringExt_sourceIso (ModuleCat.restrictScalarsComp'App f e.toRingHom g hg X).symm _))

private theorem QuotientReductionBounds.regular_quotient [IsNoetherianRing R]
    {f : Q →+* R} {c : ℕ} (h : QuotientReductionBounds f c) (x : R) (hx : IsRegular x) :
    QuotientReductionBounds ((Ideal.Quotient.mk (Ideal.span {x})).comp f) (c + 1) := by
  let A := R ⧸ Ideal.span {x}
  let q := Ideal.Quotient.mk (Ideal.span {x})
  let U := ModuleCat.restrictScalars q
  let F := ModuleCat.restrictScalars f
  constructor
  · intro r
    let V := ModuleCat.of A (Fin r → A)
    have : Module.Finite R (U.obj V) := finite_restrict_surjection q Ideal.Quotient.mk_surjective V
    have := dimension_of_exact_functor_on_finite_modules F c h.free_bound (U.obj V) 1
      (hypersurface_free_cover_dimension x hx r)
    exact (Retract.ofIso (ModuleCat.restrictScalarsComp'App f q _ rfl V)).hasProjectiveDimensionLT _
  · intro X _ d hd
    have : Module.Finite R (U.obj X) := finite_restrict_surjection q Ideal.Quotient.mk_surjective X
    obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' R (U.obj X)
    let K := ModuleCat.of R p.ker
    have hz := (Retract.ofIso (ModuleCat.restrictScalarsComp'App f q _ rfl X).symm).hasProjectiveDimensionLT
      (c + 1 + d + 1)
    have : HasProjectiveDimensionLT (p.shortComplexKer.map F).X₂ (c + 1) := h.free_bound r
    have hk : HasProjectiveDimensionLE (F.obj K) (c + d) :=
      ((LinearMap.shortExact_shortComplexKer hp).map_of_exact F).hasProjectiveDimensionLT_X₁
        (c + d + 1) (hasProjectiveDimensionLT_of_ge _ (c + 1) _ (by omega))
        ((show c + 1 + d + 1 = c + d + 1 + 1 by omega) ▸ hz)
    obtain ⟨Y, hf, red, hY⟩ := h.reduction K d hk
    obtain ⟨red', hd'⟩ := reducingSequence_of_ambient_kernel x hx X p hp red d hY
    have : Module.Finite A (QuotSMulTop x Y) := Module.Finite.of_restrictScalars_finite R A _
    exact ⟨regularQuotientModule x Y, inferInstance, by simpa only [List.replicate_succ] using red', hd'⟩
  · intro X _ i
    have : Module.Finite R (U.obj X) := finite_restrict_surjection q Ideal.Quotient.mk_surjective X
    have shift := (subsingleton_ext_ring_regular_quotient_iff x hx X i).trans (h.ring_ext (U.obj X) (i + 1))
    rw [show c + 1 + i = c + (i + 1) by omega]
    exact shift.trans (ringExt_sourceIso (ModuleCat.restrictScalarsComp'App f q _ rfl X).symm _)

end

section
open RingTheory.Sequence
variable {Q : Type u} [CommRing Q] [IsNoetherianRing Q]

private theorem regularQuotient_induction
    (P : {A : Type u} → [CommRing A] → (Q →+* A) → ℕ → Prop)
    (hid : P (RingHom.id Q) 0)
    (he : ∀ {A B : Type u} [CommRing A] [CommRing B] {f : Q →+* A} {c}, P f c →
      (e : A ≃+* B) → (g : Q →+* B) → g = e.toRingHom.comp f → P g c)
    (step : ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] {f : Q →+* A} {c}, P f c →
      (x : A) → IsRegular x → P ((Ideal.Quotient.mk (Ideal.span {x})).comp f) (c + 1))
    (rs : List Q) (hr : IsWeaklyRegular Q rs) : P (Ideal.Quotient.mk (Ideal.ofList rs)) rs.length := by
  induction rs using List.reverseRecOn with
  | nil =>
    let e : Q ≃+* Q ⧸ Ideal.ofList ([] : List Q) :=
      (RingEquiv.quotientBot Q).symm.trans (Ideal.quotEquivOfEq Ideal.ofList_nil.symm)
    exact he hid e _ (by ext z; rfl)
  | append_singleton rs x ih =>
    let I := Ideal.ofList rs
    let J : Ideal Q := Ideal.span {x}
    let S := Q ⧸ I
    let q := Ideal.Quotient.mk I
    obtain ⟨hr', hlast⟩ := (isWeaklyRegular_append_iff Q rs [x]).1 hr
    have hi : I • (⊤ : Submodule Q Q) = I := by change I * ⊤ = I; exact I.mul_top
    let eqv := Submodule.quotEquivOfEq _ _ hi
    have hreg : IsSMulRegular S x := (eqv.isSMulRegular_congr x).1
      ((isWeaklyRegular_singleton_iff _ x).1 hlast)
    have hbar : IsRegular (q x) := isLeftRegular_iff_isRegular.mp hreg
    have mapJ : Ideal.span {q x} = J.map q := by simp [J, Ideal.map_span]
    have sumIJ : I ⊔ J = Ideal.ofList (rs ++ [x]) := by
      rw [Ideal.ofList_append, Ideal.ofList_singleton]
    let e := (Ideal.quotEquivOfEq mapJ).trans
      ((DoubleQuot.quotQuotEquivQuotSup I J).trans (Ideal.quotEquivOfEq sumIJ))
    have h := he (step (ih hr') (q x) hbar) e (Ideal.Quotient.mk (Ideal.ofList (rs ++ [x])))
      (by ext z; rfl)
    simpa only [List.length_append, List.length_singleton] using h

private theorem regularSequence_quotient_bounds (rs : List Q) (hr : IsWeaklyRegular Q rs) :
    QuotientReductionBounds (Ideal.Quotient.mk (Ideal.ofList rs)) rs.length :=
  regularQuotient_induction (fun f c => QuotientReductionBounds f c) (quotientReductionBounds_id Q)
    (fun h => h.of_equiv) (fun h => h.regular_quotient) rs hr

/-- Iterated Rees vanishing for an arbitrary finite weakly regular sequence. -/
theorem subsingleton_ext_ring_regularSequence_iff (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (M : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) M] (i : ℕ) :
    let A := Q ⧸ Ideal.ofList rs
    Subsingleton (Ext M (ModuleCat.of A A) i) ↔
      Subsingleton (Ext ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj M)
        (ModuleCat.of Q Q) (rs.length + i)) :=
  (regularSequence_quotient_bounds rs hr).ring_ext M i

/-- A quotient by a regular sequence of length c gives c successive reducing
steps of syzygy order one, starting at M itself. If the ambient projective
dimension is at most c+d, the terminal dimension is at most d. -/
theorem exists_reducingSequence_of_regularSequence (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (M : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) M] (d : ℕ)
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj M) (rs.length + d)) :
    ∃ Y : ModuleCat.{u} (Q ⧸ Ideal.ofList rs), Module.Finite (Q ⧸ Ideal.ofList rs) Y ∧
      IsReducingSequence M (List.replicate rs.length 1) Y ∧ HasProjectiveDimensionLE Y d :=
  (regularSequence_quotient_bounds rs hr).reduction M d hd

/-- Finite Ext test over a quotient by a regular sequence, under a finite ambient
projective-dimension bound. The two intervals depend separately on the length of
the sequence and on the excess of the ambient bound over that length. -/
theorem projective_iff_ext_window_of_regularSequence (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (M : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) M] (d : ℕ)
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj M) (rs.length + d)) :
    let A := Q ⧸ Ideal.ofList rs
    Module.Projective A M ↔ (∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of A A) i)) ∧
      (∀ i, 2 ≤ i → i ≤ rs.length + 1 → Subsingleton (Ext M M i)) := by
  obtain ⟨Y, _, red, hY⟩ := exists_reducingSequence_of_regularSequence rs hr M d hd
  exact projective_iff_ext_window_of_unit_reductions rs.length d red hY

/-- The commutative ARC over a quotient by a regular sequence for any finite module
of finite ambient projective dimension. -/
theorem commutative_of_regularSequence_finite_ambient_dimension (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (M : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) M]
    (hd : ∃ d : ℕ, HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj M) d) :
    CommutativeAuslanderReiten (Q ⧸ Ideal.ofList rs) M := by
  obtain ⟨d, hd⟩ := hd
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))
  have h := hasProjectiveDimensionLT_of_ge (U.obj M) (d + 1) (rs.length + d + 1) (by omega)
  intro hR hM
  exact (projective_iff_ext_window_of_regularSequence rs hr M d h).2
    ⟨fun i hi _ => hR i hi, fun i hi _ => hM i (by omega)⟩

end

section
open RingTheory.Sequence
variable {Q : Type u} [CommRing Q]

/-- The conjecture over a complete intersection presented by a finite regular
sequence in a regular Noetherian ring. -/
theorem commutative_of_complete_intersection [IsRegularRing Q] (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (M : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) M] :
    CommutativeAuslanderReiten (Q ⧸ Ideal.ofList rs) M := by
  let q := Ideal.Quotient.mk (Ideal.ofList rs)
  let U := ModuleCat.restrictScalars q
  have : Module.Finite Q (U.obj M) := finite_restrict_surjection q Ideal.Quotient.mk_surjective M
  exact commutative_of_regularSequence_finite_ambient_dimension rs hr M (exists_projectiveDimensionLE_of_regularRing (U.obj M))

end

/-! ## Rigidity in arbitrary Ext windows for reducing sequences -/

section
variable {R : Type u} [CommRing R]

private theorem subsingleton_ext_of_copies_iff {X W : ModuleCat.{u} R} {a : ℕ}
    (e : W ≅ biproduct (fun _ : Fin (a + 1) => X)) (V : ModuleCat.{u} R) (i : ℕ) :
    Subsingleton (Ext W V i) ↔ Subsingleton (Ext X V i) := by
  constructor
  · intro h
    let copy : Retract X (biproduct (fun _ : Fin (a + 1) => X)) :=
      ⟨biproduct.ι (fun _ : Fin (a + 1) => X) 0, biproduct.π _ 0,
        biproduct.ι_π_self (fun _ : Fin (a + 1) => X) 0⟩
    let r := copy.trans (Retract.ofIso e.symm)
    exact subsingleton_of_group_retract
      (r.op.map (extFunctor (C := ModuleCat.{u} R) i ⋙ (evaluation _ _).obj V)) h
  · exact subsingleton_ext_of_source_summandsOfFiniteSums V
      (show summandsOfFiniteSums X W from ⟨a + 1, ⟨Retract.ofIso e⟩⟩) i

private theorem periodic_tail_of_window (P : ℕ → Prop) {d n s : ℕ} (hdn : d ≤ n)
    (period : ∀ j, d < j → (P j ↔ P (j + (s + 1))))
    (window : ∀ j, n < j → j ≤ n + (s + 1) → P j) : ∀ j, d < j → P j := by
  have upper (j : ℕ) : n < j → P j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      by_cases hb : j ≤ n + (s + 1)
      · exact window j hj hb
      · have prev := (period (j - (s + 1)) (by omega)).1 (ih (j - (s + 1)) (by omega) (by omega))
        simpa only [Nat.sub_add_cancel (show s + 1 ≤ j by omega)] using prev
  have back (k : ℕ) : ∀ j, d < j → n < j + k → P j := by
    induction k with
    | zero => exact fun j _ hj => upper j (by omega)
    | succ k ih => exact fun j hj h => (period j hj).2 (ih (j + (s + 1)) (by omega) (by omega))
  exact fun j hj => back (n + 1) j hj (by omega)

/-- For arbitrary coefficients, a zero block of length one plus the sum of all
syzygy orders, anywhere strictly above the terminal pd bound, forces vanishing
in every degree above that bound, both before and after the block. -/
theorem IsReducingSequence.ext_rigidity {X Y : ModuleCat.{u} R} {ss : List ℕ}
    (red : IsReducingSequence X ss Y) (V : ModuleCat.{u} R) (d n : ℕ)
    (hd : HasProjectiveDimensionLE Y d) (hdn : d ≤ n)
    (window : ∀ i, n < i → i ≤ n + 1 + ss.sum → Subsingleton (Ext X V i)) :
    ∀ i, d < i → Subsingleton (Ext X V i) := by
  induction red with
  | nil => exact fun i hi => HasProjectiveDimensionLT.subsingleton _ (d + 1) i hi V
  | @cons X K Y T s a b ss syz hT left right tail ih =>
    have leftVan := subsingleton_ext_of_copies_iff left V
    have rightVan (i : ℕ) (hi : 0 < i) :
        Subsingleton (Ext T.X₃ V i) ↔ Subsingleton (Ext X V (s + i)) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      exact (subsingleton_ext_of_copies_iff right V _).trans (syz.ext_source_shift_iff V j).symm
    simp only [List.sum_cons] at window
    have middle : ∀ j, d < j → Subsingleton (Ext T.X₂ V j) := by
      apply ih hd
      intro j hj hb
      have := (leftVan j).2 (window j hj (by omega))
      have := (rightVan j (by omega)).2 (window (s + j) (by omega) (by omega))
      apply subsingleton_of_forall_eq 0
      intro z
      obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₂ hT V z (Subsingleton.elim _ _)
      rw [Subsingleton.elim w 0, Ext.comp_zero]
    apply periodic_tail_of_window (fun j => Subsingleton (Ext X V j)) (s := s) hdn
    · intro j hj
      have shift := subsingleton_ext_iff_of_shortExact_source V hT j (middle j hj) (middle (j + 1) (by omega))
      exact ((leftVan j).symm.trans (shift.symm.trans (rightVan (j + 1) (by omega)))).trans
        (by rw [show s + (j + 1) = j + (s + 1) by omega])
    · intro j hj hb
      exact window j hj (by omega)

/-- For a finite module with a reducing sequence, a far-away finite block of
self-Ext and ring-Ext detects the stated projective-dimension bound. -/
theorem projectiveDimensionLE_iff_ext_block_of_reducing_sequence [IsNoetherianRing R]
    {X Y : ModuleCat.{u} R} [Module.Finite R X] {ss : List ℕ}
    (red : IsReducingSequence X ss Y) (d n m : ℕ) (hd : HasProjectiveDimensionLE Y d) (hn : d ≤ n) (hm : d ≤ m) :
    HasProjectiveDimensionLE X d ↔
      (∀ i, n < i → i ≤ n + 1 + ss.sum → Subsingleton (Ext X X i)) ∧
      (∀ i, m < i → i ≤ m + 1 + ss.sum → Subsingleton (Ext X (ModuleCat.of R R) i)) := by
  constructor
  · intro h
    exact ⟨fun i hi _ => HasProjectiveDimensionLT.subsingleton X (d + 1) i (by omega) X,
      fun i hi _ => HasProjectiveDimensionLT.subsingleton X (d + 1) i (by omega) _⟩
  · rintro ⟨hM, hR⟩
    have ringVan := red.ext_rigidity (ModuleCat.of R R) d m hd hm hR
    obtain ⟨K, _, syz⟩ := exists_finiteFreeSyzygy X (d + 1)
    apply syz.projectiveDimensionLE_iff_ext.2
    apply red.ext_rigidity K d (n + (d + 1)) hd (by omega) _ (d + 1) (by omega)
    intro i hi hb
    let j := i - (d + 1)
    have eqn : j + (d + 1) = i := by dsimp [j]; omega
    rw [← eqn]
    apply (syz.ext_shift_iff j (fun k hlo _ => ringVan k (by dsimp [j] at hlo; omega))).2
    apply hM j <;> dsimp [j] <;> omega

/-- The generalized Auslander–Reiten bound for finite reducing projective
dimension: vanishing of self-Ext and ring-Ext above m forces pd at most m. -/
theorem projectiveDimensionLE_iff_ext_above_of_reducing_sequence [IsNoetherianRing R]
    {X Y : ModuleCat.{u} R} [Module.Finite R X] {ss : List ℕ} (red : IsReducingSequence X ss Y)
    (d m : ℕ) (hd : HasProjectiveDimensionLE Y d) :
    HasProjectiveDimensionLE X m ↔
      ∀ i > m, Subsingleton (Ext X X i) ∧ Subsingleton (Ext X (ModuleCat.of R R) i) := by
  constructor
  · intro h i hi
    exact ⟨HasProjectiveDimensionLT.subsingleton X (m + 1) i hi X,
      HasProjectiveDimensionLT.subsingleton X (m + 1) i hi _⟩
  · intro van
    have pd := (projectiveDimensionLE_iff_ext_block_of_reducing_sequence red d (max d m) (max d m)
      hd (le_max_left ..) (le_max_left ..)).2
      ⟨fun i hi _ => (van i (lt_of_le_of_lt (le_max_right ..) hi)).1,
        fun i hi _ => (van i (lt_of_le_of_lt (le_max_right ..) hi)).2⟩
    have lower (k : ℕ) : HasProjectiveDimensionLE X (m + k) → HasProjectiveDimensionLE X m := by
      induction k with
      | zero => exact fun h => h
      | succ k ih => exact fun h => ih ((projectiveDimensionLE_iff_top_ext_ring X (m + k) h).2
          (van (m + k + 1) (by omega)).2)
    exact lower d (hasProjectiveDimensionLT_of_ge X (d + 1) (m + d + 1) (by omega))

end

/-! ## Self-Ext tests across a complete-intersection deformation -/

section
open RingTheory.Sequence
variable {Q : Type u} [CommRing Q] [IsNoetherianRing Q]

/-- For any coefficient module, a block of c+1 zeros anywhere above d detects
all Ext vanishing above d, assuming ambient dimension at most c+d. -/
theorem ext_rigidity_of_regularSequence (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (M V : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) M]
    (d n : ℕ) (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj M) (rs.length + d))
    (hn : d ≤ n) (window : ∀ i, n < i → i ≤ n + 1 + rs.length → Subsingleton (Ext M V i)) :
    ∀ i > d, Subsingleton (Ext M V i) := by
  obtain ⟨Y, _, red, hY⟩ := exists_reducingSequence_of_regularSequence rs hr M d hd
  exact red.ext_rigidity V d n hY hn (by simpa using window)

/-- High self-Ext alone detects the projective-dimension bound. Ring-Ext above
d vanishes automatically by iterated Rees change of rings. -/
theorem projectiveDimensionLE_iff_selfExt_block_of_regularSequence (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (M : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) M]
    (d n : ℕ) (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj M) (rs.length + d)) (hn : d ≤ n) :
    HasProjectiveDimensionLE M d ↔ ∀ i, n < i → i ≤ n + 1 + rs.length → Subsingleton (Ext M M i) := by
  obtain ⟨Y, _, red, hY⟩ := exists_reducingSequence_of_regularSequence rs hr M d hd
  constructor
  · intro h i hi _
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) i (by omega) M
  · intro van
    refine (projectiveDimensionLE_iff_ext_block_of_reducing_sequence red d n d hY hn le_rfl).2
      ⟨by simpa using van, ?_⟩
    intro i hi _
    apply (subsingleton_ext_ring_regularSequence_iff rs hr M i).2
    exact HasProjectiveDimensionLT.subsingleton _ (rs.length + d + 1) _ (by omega) _

/-- A faithfully flat extension to a quotient by a finite regular sequence
descends the self-Ext test to the original ring. -/
theorem projectiveDimensionLE_iff_selfExt_block_of_quasi_deformation
    {R : Type u} [CommRing R] [IsNoetherianRing R] (rs : List Q) (hr : IsWeaklyRegular Q rs)
    [Algebra R (Q ⧸ Ideal.ofList rs)] [Module.FaithfullyFlat R (Q ⧸ Ideal.ofList rs)]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d n : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj
      (ModuleCat.of _ ((Q ⧸ Ideal.ofList rs) ⊗[R] M))) (rs.length + d)) (hn : d ≤ n) :
    HasProjectiveDimensionLE M d ↔ ∀ i, n < i → i ≤ n + 1 + rs.length → Subsingleton (Ext M M i) := by
  let A := Q ⧸ Ideal.ofList rs
  let X := ModuleCat.of A (A ⊗[R] M)
  constructor
  · intro h i hi _
    exact HasProjectiveDimensionLT.subsingleton M (d + 1) i (by omega) M
  · intro van
    have : HasProjectiveDimensionLE X d := by
      apply (projectiveDimensionLE_iff_selfExt_block_of_regularSequence rs hr X d n hd hn).2
      intro i hi hb
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact (subsingleton_ext_baseChange_iff A M M j).2 (van _ hi hb)
    apply HasProjectiveDimensionLT.mk
    intro i hi N z
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have := (subsingleton_ext_baseChange_iff A M N j).1
      (HasProjectiveDimensionLT.subsingleton X (d + 1) _ hi (ModuleCat.of A (A ⊗[R] N)))
    exact Subsingleton.elim z 0

/-- The commutative ARC descends along a faithfully flat map when the module
after base change has finite ambient dimension over a regular-sequence presentation. -/
theorem commutative_of_regularSequence_quasi_deformation
    {R : Type u} [CommRing R] [IsNoetherianRing R] (rs : List Q) (hr : IsWeaklyRegular Q rs)
    [Algebra R (Q ⧸ Ideal.ofList rs)] [Module.FaithfullyFlat R (Q ⧸ Ideal.ofList rs)]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hd : ∃ d : ℕ, HasProjectiveDimensionLE ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj
      (ModuleCat.of _ ((Q ⧸ Ideal.ofList rs) ⊗[R] M))) d) : CommutativeAuslanderReiten R M := by
  let A := Q ⧸ Ideal.ofList rs
  exact (commutative_baseChange_iff A M).1
    (commutative_of_regularSequence_finite_ambient_dimension rs hr (ModuleCat.of A (A ⊗[R] M)) hd)

/-- For a module of finite projective dimension over the quotient, every
nonnegative bound d is equivalent to the ambient bound c+d. -/
theorem projectiveDimensionLE_iff_ambient_of_regularSequence (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (M : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) M]
    (hfin : ∃ b, HasProjectiveDimensionLE M b) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj M) (rs.length + d) := by
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))
  constructor
  · exact dimension_of_exact_functor_on_finite_modules U rs.length (regularSequence_quotient_bounds rs hr).free_bound M d
  · intro ambient
    obtain ⟨b, hb⟩ := hfin
    have room (k : ℕ) : HasProjectiveDimensionLE M (d + k) → HasProjectiveDimensionLE M d := by
      induction k with
      | zero => exact fun h => h
      | succ k ih =>
        intro h
        apply ih
        apply (projectiveDimensionLE_iff_top_ext_ring M (d + k) h).2
        apply (subsingleton_ext_ring_regularSequence_iff rs hr M _).2
        exact HasProjectiveDimensionLT.subsingleton _ (rs.length + d + 1) _ (by omega) _
    exact room b (hasProjectiveDimensionLT_of_ge M (b + 1) _ (by omega))

/-- The local presentations and bounds may vary with the maximal ideal.
A self-Ext block of the indicated local length for each maximal ideal, and
ring-Ext vanishing above m, characterize the global bound pd M ≤ m. -/
theorem projectiveDimensionLE_iff_local_quasi_deformation_windows
    {R : Type u} [CommRing R] [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (Qp : MaximalSpectrum R → Type u) [∀ p, CommRing (Qp p)] [∀ p, IsNoetherianRing (Qp p)]
    (rs : (p : MaximalSpectrum R) → List (Qp p)) (hr : ∀ p, IsWeaklyRegular (Qp p) (rs p))
    [∀ p, Algebra (Localization.AtPrime p.asIdeal) (Qp p ⧸ Ideal.ofList (rs p))]
    [∀ p, Module.FaithfullyFlat (Localization.AtPrime p.asIdeal) (Qp p ⧸ Ideal.ofList (rs p))]
    (d n : MaximalSpectrum R → ℕ)
    (hd : ∀ p, let A := Qp p ⧸ Ideal.ofList (rs p)
      HasProjectiveDimensionLE ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList (rs p)))).obj
        (ModuleCat.of A (A ⊗[Localization.AtPrime p.asIdeal] (M.localizedModule p.asIdeal.primeCompl))))
          ((rs p).length + d p))
    (m : ℕ) (hn : ∀ p, max m (d p) ≤ n p) :
    HasProjectiveDimensionLE M m ↔
      (∀ i > m, Subsingleton (Ext M (ModuleCat.of R R) i)) ∧
      (∀ p i, n p < i → i ≤ n p + 1 + (rs p).length → Subsingleton (Ext M M i)) := by
  constructor
  · intro h
    exact ⟨fun i hi => HasProjectiveDimensionLT.subsingleton M (m + 1) i hi _,
      fun p i hi _ => HasProjectiveDimensionLT.subsingleton M (m + 1) i
        (lt_of_le_of_lt ((le_max_left ..).trans (hn p)) hi) M⟩
  · rintro ⟨ringVan, selfVan⟩
    apply (M.hasProjectiveDimensionLE_iff_forall_maximalSpectrum m).2
    intro p
    let S := p.asIdeal.primeCompl
    let X := M.localizedModule S
    have : Module.Finite (Localization S) X := Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
    have loc : HasProjectiveDimensionLE X (d p) := by
      apply (projectiveDimensionLE_iff_selfExt_block_of_quasi_deformation (rs p) (hr p) X (d p) (n p)
        (hd p) ((le_max_right ..).trans (hn p))).2
      intro i hi hb
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact subsingleton_ext_localized S M M j (selfVan p _ hi hb)
    have lower (k : ℕ) : HasProjectiveDimensionLE X (m + k) → HasProjectiveDimensionLE X m := by
      induction k with
      | zero => exact fun h => h
      | succ k ih =>
        intro h
        apply ih ((projectiveDimensionLE_iff_top_ext_ring X (m + k) h).2 ?_)
        exact subsingleton_ext_ring_localized S M (m + k) (ringVan _ (by omega))
    exact lower (d p) (hasProjectiveDimensionLT_of_ge X (d p + 1) _ (by omega))

/-- Any counterexample has one maximal localization at which every positive
residue-field Ext survives and no faithfully flat regular-sequence deformation
gives the localized module finite ambient projective dimension. The same
localization works for all presentations, codimensions, and bounds. -/
theorem exists_maximal_no_finite_deformation_of_counterexample
    {R : Type u} [CommRing R] [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) (hn : ¬ Module.Projective R M) :
    ∃ p : MaximalSpectrum R,
      let S := p.asIdeal.primeCompl
      let B := Localization.AtPrime p.asIdeal
      let X := M.localizedModule S
      (∀ j, Nontrivial (Ext X (ModuleCat.of B (ResidueField B)) (j + 1))) ∧
      ∀ (Q : Type u) [CommRing Q] [IsNoetherianRing Q] (rs : List Q), IsWeaklyRegular Q rs →
        ∀ [Algebra B (Q ⧸ Ideal.ofList rs)] [Module.FaithfullyFlat B (Q ⧸ Ideal.ofList rs)] (b : ℕ),
          ¬ HasProjectiveDimensionLE ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj
            (ModuleCat.of _ ((Q ⧸ Ideal.ofList rs) ⊗[B] X))) b := by
  have infinite (b : ℕ) (hb : HasProjectiveDimensionLE M b) : False :=
    hn ((projective_iff_ext_vanishing_of_projectiveDimensionLE M b hb).2 fun i hi _ => hR i hi)
  obtain ⟨p, hp⟩ := exists_maximal_all_residueField_ext_of_infinite_pd M infinite
  refine ⟨p, hp, ?_⟩
  intro Q _ _ rs hr _ _ b ambient
  let S := p.asIdeal.primeCompl
  let B := Localization.AtPrime p.asIdeal
  let X := M.localizedModule S
  have : Module.Finite B X := Module.Finite.of_isLocalizedModule S (M.localizedModuleMkLinearMap S)
  have : HasProjectiveDimensionLE X b := by
    apply (projectiveDimensionLE_iff_selfExt_block_of_quasi_deformation rs hr X b b
      (hasProjectiveDimensionLT_of_ge _ (b + 1) _ (by omega)) le_rfl).2
    intro i hi _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact subsingleton_ext_localized S M M j (hM _ (by omega))
  exact (not_subsingleton_iff_nontrivial.mpr (hp b))
    (HasProjectiveDimensionLT.subsingleton X (b + 1) _ le_rfl (ModuleCat.of B (ResidueField B)))

end

/-! ## Change of rings for pairs and generalized Auslander–Reiten vanishing

Compare Souvik Dey, Shinya Kumashiro and Parangama Sarkar, *On a generalized Auslander–Reiten conjecture*,
[arXiv:2209.12718](https://arxiv.org/abs/2209.12718), §2. The arguments below
use finite free presentations and the exact sequence of the ambient kernel.
-/

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- Change of rings in positive degrees with an x-regular source and an
arbitrary coefficient module over R/(x), in both directions. -/
theorem subsingleton_ext_reduce_source_iff (x : R) (hx : IsRegular x)
    (X : ModuleCat.{u} R) [Module.Finite R X] (hX : IsSMulRegular X x)
    (V : ModuleCat.{u} (R ⧸ Ideal.span {x})) (n : ℕ) :
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    Subsingleton (Ext (regularQuotientModule x X) V (n + 1)) ↔ Subsingleton (Ext X (U.obj V) (n + 1)) := by
  let A := R ⧸ Ideal.span {x}
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
  let : Module R V := (U.obj V).isModule
  have : IsScalarTower R A V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have reg : IsSMulRegular R x := hx.left
  refine ⟨?_, subsingleton_ext_reduce_source x reg V X hX n⟩
  induction n generalizing X with
  | zero =>
    intro van
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R X
    let K := f.ker
    let i := quotientScalarMap x K.subtype
    let p := quotientScalarMap x f
    have he : Function.Exact i p := QuotSMulTop.map_exact x f.exact_subtype_ker_map hf
    have hi := injective_quotientScalarMap x K.subtype f K.injective_subtype f.exact_subtype_ker_map hX
    let T := ModuleCat.shortComplexOfCompEqZero i p he.linearMap_comp_eq_zero
    have hT := ModuleCat.shortComplex_shortExact T he hi (QuotSMulTop.map_surjective x hf)
    have : Module.Free A (QuotSMulTop x (Fin k → R)) := inferInstanceAs (Module.Free (R ⧸ Ideal.span {x}) _)
    have : Projective T.X₂ := (ModuleCat.of A (QuotSMulTop x (Fin k → R))).projective_of_categoryTheory_projective
    apply (ext_one_iff_extend _ (LinearMap.shortExact_shortComplexKer hf)).2
    intro a
    obtain ⟨g, hg⟩ := (ext_one_iff_extend V hT).1 van (ModuleCat.ofHom (quotientScalarLift x a.hom))
    let q := (x • (⊤ : Submodule R (Fin k → R))).mkQ
    refine ⟨ModuleCat.ofHom ((g.hom.restrictScalars R).comp q), ModuleCat.hom_ext (LinearMap.ext ?_)⟩
    intro v
    exact DFunLike.congr_fun (congrArg (fun t => t.hom) hg) (Submodule.Quotient.mk v)
  | succ j ih =>
    intro van
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R X
    let K := ModuleCat.of R f.ker
    have syz : IsFiniteFreeSyzygy X 1 K := .step .zero f hf (Iso.refl _)
    obtain ⟨s, hK⟩ := syz.mod_regular x hx hX
    apply (ext_succ_iff_kernel _ (LinearMap.shortExact_shortComplexKer hf) j).2 (ih K hK ?_)
    apply (s.ext_source_shift_iff V j).1
    simpa only [Nat.add_comm 1 (j + 1)] using van

end

section
variable {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R} {s : ℕ}

/-- At a single reducing step, vanishing at both ends of the short exact
sequence forces vanishing for its middle term. -/
theorem IsReducingSequence.single_ext_of_pair (red : IsReducingSequence X [s] Y)
    (V : ModuleCat.{u} R) (j : ℕ) (h₁ : Subsingleton (Ext X V (j + 1)))
    (h₂ : Subsingleton (Ext X V (s + (j + 1)))) : Subsingleton (Ext Y V (j + 1)) := by
  cases red with
  | @cons _ K _ T _ a b _ syz hT left right tail =>
    cases tail
    have := (subsingleton_ext_of_copies_iff left V _).2 h₁
    have := (subsingleton_ext_of_copies_iff right V _).2 ((syz.ext_source_shift_iff V j).1 h₂)
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₂ hT V z (Subsingleton.elim _ _)
    rw [Subsingleton.elim w 0, Ext.comp_zero]

/-- Two consecutive zeros of the middle term identify endpoint vanishing
in degrees j+1 and j+s+2, even without a terminal dimension bound. -/
theorem IsReducingSequence.single_ext_period (red : IsReducingSequence X [s] Y)
    (V : ModuleCat.{u} R) (j : ℕ) (h₁ : Subsingleton (Ext Y V (j + 1)))
    (h₂ : Subsingleton (Ext Y V (j + 2))) :
    Subsingleton (Ext X V (j + 1)) ↔ Subsingleton (Ext X V (s + (j + 2))) := by
  cases red with
  | @cons _ K _ T _ a b _ syz hT left right tail =>
    cases tail
    exact ((subsingleton_ext_of_copies_iff left V _).symm.trans
      (subsingleton_ext_iff_of_shortExact_source V hT (j + 1) h₁ h₂).symm).trans
      ((subsingleton_ext_of_copies_iff right V _).trans (syz.ext_source_shift_iff V (j + 1)).symm)

end

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private theorem ambient_ext_iff_reduced_kernel (x : R) (hx : IsRegular x)
    (M V : ModuleCat.{u} (R ⧸ Ideal.span {x})) {r : ℕ}
    (f : (Fin r → R) →ₗ[R] (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))).obj M)
    (hf : Function.Surjective f) (j : ℕ) :
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    Subsingleton (Ext (U.obj M) (U.obj V) (j + 2)) ↔
      Subsingleton (Ext (regularQuotientModule x (ModuleCat.of R f.ker)) V (j + 1)) := by
  have reg : IsSMulRegular (Fin r → R) x := Module.Flat.isSMulRegular_of_isRegular hx
  exact (ext_succ_iff_kernel _ (LinearMap.shortExact_shortComplexKer hf) j).trans
    (subsingleton_ext_reduce_source_iff x hx (ModuleCat.of R f.ker) (reg.submodule f.ker x) V j).symm

/-- Adjacent positive Ext vanishings over a regular quotient imply the higher
of the two vanishings over the ambient ring. No ambient pd bound is assumed. -/
theorem subsingleton_ext_restrict_of_regular_quotient (x : R) (hx : IsRegular x)
    (M V : ModuleCat.{u} (R ⧸ Ideal.span {x})) [Module.Finite (R ⧸ Ideal.span {x}) M] (j : ℕ)
    (lo : Subsingleton (Ext M V (j + 1))) (hi : Subsingleton (Ext M V (j + 2))) :
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    Subsingleton (Ext (U.obj M) (U.obj V) (j + 2)) := by
  let q := Ideal.Quotient.mk (Ideal.span {x})
  let U := ModuleCat.restrictScalars q
  have : Module.Finite R (U.obj M) := finite_restrict_surjection q Ideal.Quotient.mk_surjective M
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R (U.obj M)
  apply (ambient_ext_iff_reduced_kernel x hx M V f hf j).2
  apply (reducingSequence_of_ambient_cover x hx M f hf).single_ext_of_pair V j lo
  simpa only [Nat.add_comm 1 (j + 1)] using hi

/-- Two consecutive ambient vanishings give two-periodicity of vanishing over
the quotient at the adjacent lower and upper degrees. -/
theorem subsingleton_ext_period_of_regular_quotient (x : R) (hx : IsRegular x)
    (M V : ModuleCat.{u} (R ⧸ Ideal.span {x})) [Module.Finite (R ⧸ Ideal.span {x}) M] (j : ℕ) :
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {x}))
    Subsingleton (Ext (U.obj M) (U.obj V) (j + 2)) → Subsingleton (Ext (U.obj M) (U.obj V) (j + 3)) →
      (Subsingleton (Ext M V (j + 1)) ↔ Subsingleton (Ext M V (j + 3))) := by
  dsimp only
  intro lo hi
  let q := Ideal.Quotient.mk (Ideal.span {x})
  let U := ModuleCat.restrictScalars q
  have : Module.Finite R (U.obj M) := finite_restrict_surjection q Ideal.Quotient.mk_surjective M
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R (U.obj M)
  have h := (reducingSequence_of_ambient_cover x hx M f hf).single_ext_period V j
    ((ambient_ext_iff_reduced_kernel x hx M V f hf j).1 lo)
    ((ambient_ext_iff_reduced_kernel x hx M V f hf (j + 1)).1 hi)
  simpa only [Nat.add_comm 1 (j + 2)] using h

end

section
variable {Q R A : Type u} [CommRing Q] [CommRing R] [CommRing A]

private theorem ext_pair_iso_iff {X Y : ModuleCat.{u} R} (e : X ≅ Y)
    {V W : ModuleCat.{u} R} (v : V ≅ W) (i : ℕ) :
    Subsingleton (Ext X V i) ↔ Subsingleton (Ext Y W i) :=
  ((forget AddCommGrpCat).mapIso
    ((extFunctor (C := ModuleCat.{u} R) i ⋙ (evaluation _ _).obj V).mapIso e.symm.op)).toEquiv.subsingleton_congr.trans
      (subsingleton_ext_iso_iff Y v i)

private theorem ext_pair_equiv_iff (e : R ≃+* A) (X V : ModuleCat.{u} A) (i : ℕ) :
    let U := ModuleCat.restrictScalars e.toRingHom
    Subsingleton (Ext (U.obj X) (U.obj V) i) ↔ Subsingleton (Ext X V i) := by
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  exact E.toAdjunction.extEquiv.toEquiv.subsingleton_congr.trans (subsingleton_ext_iso_iff X (E.unitIso.symm.app V) i)

/-- Comparison data for Ext of an arbitrary pair along a sequence of equations.
The first assertion moves a block up to the base ring. The second propagates a
block down in degree when Ext of the pair already vanishes over the base. -/
private structure RegularQuotientPairExt (f : Q →+* A) (c : ℕ) : Prop where
  restrict (X V : ModuleCat.{u} A) [Module.Finite A X] (j : ℕ)
    (block : ∀ i, j < i → i ≤ c + (j + 1) → Subsingleton (Ext X V i)) :
    let U := ModuleCat.restrictScalars f
    Subsingleton (Ext (U.obj X) (U.obj V) (c + (j + 1)))
  descend (X V : ModuleCat.{u} A) [Module.Finite A X] (d n : ℕ) (hn : d ≤ n)
    (base : ∀ i > c + d, Subsingleton (Ext ((ModuleCat.restrictScalars f).obj X) ((ModuleCat.restrictScalars f).obj V) i))
    (block : ∀ i, n < i → i ≤ n + 1 + c → Subsingleton (Ext X V i)) :
    ∀ i > d, Subsingleton (Ext X V i)

private theorem regularQuotientPairExt_id (R : Type u) [CommRing R] : RegularQuotientPairExt (RingHom.id R) 0 where
  restrict X V _ j block := (ext_pair_iso_iff ((ModuleCat.restrictScalarsId R).symm.app X)
    ((ModuleCat.restrictScalarsId R).symm.app V) _).1 (block _ (by omega) le_rfl)
  descend X V _ d n hn base block i hi := (ext_pair_iso_iff ((ModuleCat.restrictScalarsId R).app X)
    ((ModuleCat.restrictScalarsId R).app V) _).1 (base i (by omega))

private theorem RegularQuotientPairExt.of_equiv {f : Q →+* R} {c : ℕ} (h : RegularQuotientPairExt f c)
    (e : R ≃+* A) (g : Q →+* A) (hg : g = e.toRingHom.comp f) : RegularQuotientPairExt g c where
  restrict X V _ j block := by
    let U := ModuleCat.restrictScalars e.toRingHom
    have : Module.Finite R (U.obj X) := finite_restrict_surjection _ e.surjective X
    have up := h.restrict (U.obj X) (U.obj V) j (fun i hi hb => (ext_pair_equiv_iff e X V i).2 (block i hi hb))
    exact (ext_pair_iso_iff (ModuleCat.restrictScalarsComp'App f e.toRingHom g hg X)
      (ModuleCat.restrictScalarsComp'App f e.toRingHom g hg V) _).2 up
  descend X V _ d n hn base block i hi := by
    let U := ModuleCat.restrictScalars e.toRingHom
    have : Module.Finite R (U.obj X) := finite_restrict_surjection _ e.surjective X
    apply (ext_pair_equiv_iff e X V i).1
    exact h.descend (U.obj X) (U.obj V) d n hn
      (fun k hk => (ext_pair_iso_iff (ModuleCat.restrictScalarsComp'App f e.toRingHom g hg X)
        (ModuleCat.restrictScalarsComp'App f e.toRingHom g hg V) _).1 (base k hk))
      (fun k hk hb => (ext_pair_equiv_iff e X V k).2 (block k hk hb)) i hi

private theorem RegularQuotientPairExt.quotient [IsNoetherianRing R] {f : Q →+* R} {c : ℕ}
    (h : RegularQuotientPairExt f c) (x : R) (hx : IsRegular x) :
    RegularQuotientPairExt ((Ideal.Quotient.mk (Ideal.span {x})).comp f) (c + 1) := by
  let q := Ideal.Quotient.mk (Ideal.span {x})
  let U := ModuleCat.restrictScalars q
  constructor
  · intro X V _ j block
    have : Module.Finite R (U.obj X) := finite_restrict_surjection q Ideal.Quotient.mk_surjective X
    apply (ext_pair_iso_iff (ModuleCat.restrictScalarsComp'App f q _ rfl X) (ModuleCat.restrictScalarsComp'App f q _ rfl V) _).2
    rw [show c + 1 + (j + 1) = c + (j + 1 + 1) by omega]
    apply h.restrict (U.obj X) (U.obj V) (j + 1)
    intro i hi hb
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    exact subsingleton_ext_restrict_of_regular_quotient x hx X V k (block _ (by omega) (by omega))
      (block _ (by omega) (by omega))
  · intro X V _ d n hn base block
    have : Module.Finite R (U.obj X) := finite_restrict_surjection q Ideal.Quotient.mk_surjective X
    have up : ∀ i > d + 1, Subsingleton (Ext (U.obj X) (U.obj V) i) := by
      apply h.descend (U.obj X) (U.obj V) (d + 1) (n + 1) (by omega)
      · exact fun i hi => (ext_pair_iso_iff (ModuleCat.restrictScalarsComp'App f q _ rfl X)
          (ModuleCat.restrictScalarsComp'App f q _ rfl V) _).1 (base i (by omega))
      · intro i hi hb
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
        exact subsingleton_ext_restrict_of_regular_quotient x hx X V k (block _ (by omega) (by omega))
          (block _ (by omega) (by omega))
    apply periodic_tail_of_window (fun i => Subsingleton (Ext X V i)) (s := 1) hn
    · intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact subsingleton_ext_period_of_regular_quotient x hx X V k (up _ (by omega)) (up _ (by omega))
    · exact fun j hj hb => block j hj (by omega)

end

section
open RingTheory.Sequence
variable {Q : Type u} [CommRing Q] [IsNoetherianRing Q]

private theorem regularSequence_pairExt (rs : List Q) (hr : IsWeaklyRegular Q rs) :
    RegularQuotientPairExt (Ideal.Quotient.mk (Ideal.ofList rs)) rs.length :=
  regularQuotient_induction (fun f c => RegularQuotientPairExt f c) (regularQuotientPairExt_id Q)
    (fun h => h.of_equiv) (fun h => h.quotient) rs hr

/-- Ext vanishing for a pair over a regular quotient propagates from a block of
length c+1 if the ambient Ext of that same pair vanishes above c+d. -/
theorem ext_rigidity_of_ambient_pair_vanishing (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (X V : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) X] (d n : ℕ)
    (hn : d ≤ n) (base : let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))
      ∀ i > rs.length + d, Subsingleton (Ext (U.obj X) (U.obj V) i))
    (block : ∀ i, n < i → i ≤ n + 1 + rs.length → Subsingleton (Ext X V i)) :
    ∀ i > d, Subsingleton (Ext X V i) := (regularSequence_pairExt rs hr).descend X V d n hn base block

/-- When Ext eventually vanishes for the pair over the quotient, a bound d is
equivalent to the bound c+d for the same pair over the ambient ring. -/
theorem ext_vanishing_above_iff_ambient_of_regularSequence (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (X V : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) X]
    (eventual : ∃ b : ℕ, ∀ i > b, Subsingleton (Ext X V i)) (d : ℕ) :
    (∀ i > d, Subsingleton (Ext X V i)) ↔
      let U := ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))
      ∀ i > rs.length + d, Subsingleton (Ext (U.obj X) (U.obj V) i) := by
  constructor
  · intro van
    dsimp only
    intro i hi
    let j := i - (rs.length + 1)
    have eqn : rs.length + (j + 1) = i := by dsimp [j]; omega
    rw [← eqn]
    apply (regularSequence_pairExt rs hr).restrict X V j
    exact fun k hk _ => van k (by dsimp [j] at hk; omega)
  · intro ambient
    obtain ⟨b, van⟩ := eventual
    exact ext_rigidity_of_ambient_pair_vanishing rs hr X V d (max d b) (le_max_left ..) ambient
      (fun k hk _ => van k (lt_of_le_of_lt (le_max_right ..) hk))

end

/-- The generalized Auslander–Reiten condition for a commutative Noetherian ring. -/
def SatisfiesGeneralizedAuslanderReiten (R : Type u) [CommRing R] [IsNoetherianRing R] : Prop :=
  ∀ (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ),
    (∀ i > d, Subsingleton (Ext M (ModuleCat.of R R) i)) →
    (∀ i > d, Subsingleton (Ext M M i)) → HasProjectiveDimensionLE M d

section
open RingTheory.Sequence
variable {Q : Type u} [CommRing Q] [IsNoetherianRing Q]

/-- A module-specific ambient Auslander bound b gives the quotient bound b-c
(truncated at zero). Finiteness of ambient projective dimension is unnecessary. -/
theorem isAuslanderBound_of_regularSequence (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (X : ModuleCat.{u} (Q ⧸ Ideal.ofList rs)) [Module.Finite (Q ⧸ Ideal.ofList rs) X]
    (b : ℕ) (hb : IsAuslanderBound ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.ofList rs))).obj X) b) :
    IsAuslanderBound X (b - rs.length) := by
  intro V _ eventual
  let q := Ideal.Quotient.mk (Ideal.ofList rs)
  let U := ModuleCat.restrictScalars q
  have : Module.Finite Q (U.obj V) := finite_restrict_surjection q Ideal.Quotient.mk_surjective V
  obtain ⟨k, hk⟩ := eventual
  have tail := ext_vanishing_above_iff_ambient_of_regularSequence rs hr X V ⟨k, hk⟩
  have bounded := hb (U.obj V) ⟨rs.length + k, (tail k).1 hk⟩
  exact (tail _).2 (fun i hi => bounded i (by omega))

/-- GARC passes from an arbitrary Noetherian ring to its quotient by a finite
regular sequence. The hypothesis applies to the ambient ring, which may be singular. -/
theorem generalizedAuslanderReiten_of_regularSequence (rs : List Q) (hr : IsWeaklyRegular Q rs)
    (H : SatisfiesGeneralizedAuslanderReiten Q) : SatisfiesGeneralizedAuslanderReiten (Q ⧸ Ideal.ofList rs) := by
  intro X _ d hR hX
  let q := Ideal.Quotient.mk (Ideal.ofList rs)
  let U := ModuleCat.restrictScalars q
  have : Module.Finite Q (U.obj X) := finite_restrict_surjection q Ideal.Quotient.mk_surjective X
  have pd : HasProjectiveDimensionLE (U.obj X) (rs.length + d) := by
    apply H
    · intro i hi
      obtain ⟨k, hk⟩ : ∃ k, rs.length + k = i := ⟨i - rs.length, by omega⟩
      rw [← hk]
      exact (subsingleton_ext_ring_regularSequence_iff rs hr X k).1 (hR k (by omega))
    · exact (ext_vanishing_above_iff_ambient_of_regularSequence rs hr X X ⟨d, hX⟩ d).1 hX
  exact (projectiveDimensionLE_iff_selfExt_block_of_regularSequence rs hr X d d pd le_rfl).2 (fun i hi _ => hX i hi)

/-- The ring-level generalized condition implies the original commutative ARC
for every finite module by taking d=0. -/
theorem SatisfiesGeneralizedAuslanderReiten.commutative (H : SatisfiesGeneralizedAuslanderReiten Q)
    (X : ModuleCat.{u} Q) [Module.Finite Q X] : CommutativeAuslanderReiten Q X := by
  intro hR hX
  have : Projective X := (projective_iff_hasProjectiveDimensionLE_zero X).2 (H X 0 hR hX)
  exact X.projective_of_module_projective

/-- Even after a faithfully flat extension, a finite regular quotient of a
ring satisfying GARC supplies GARC for the original ring. -/
theorem generalizedAuslanderReiten_of_quasi_deformation
    {R : Type u} [CommRing R] [IsNoetherianRing R] (rs : List Q) (hr : IsWeaklyRegular Q rs)
    [Algebra R (Q ⧸ Ideal.ofList rs)] [Module.FaithfullyFlat R (Q ⧸ Ideal.ofList rs)]
    (H : SatisfiesGeneralizedAuslanderReiten Q) : SatisfiesGeneralizedAuslanderReiten R := by
  let A := Q ⧸ Ideal.ofList rs
  intro M _ d hR hM
  let X := ModuleCat.of A (A ⊗[R] M)
  have : HasProjectiveDimensionLE X d := by
    apply generalizedAuslanderReiten_of_regularSequence rs hr H X d
    · intro i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      have := (subsingleton_ext_baseChange_iff A M (ModuleCat.of R R) k).2 (hR _ hi)
      exact (subsingleton_ext_iso_iff X (TensorProduct.AlgebraTensorModule.rid R A A).toModuleIso _).1 this
    · intro i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact (subsingleton_ext_baseChange_iff A M M k).2 (hM _ hi)
  apply HasProjectiveDimensionLT.mk
  intro i hi N z
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have := (subsingleton_ext_baseChange_iff A M N k).1
    (HasProjectiveDimensionLT.subsingleton X (d + 1) _ hi (ModuleCat.of A (A ⊗[R] N)))
  exact Subsingleton.elim z 0

end

section
variable {R : Type u} [CommRing R]

/-- Removing s finite free steps subtracts s from any bound of the form s+d. -/
theorem IsFiniteFreeSyzygy.projectiveDimensionLE_shift_iff {X K : ModuleCat.{u} R} {s : ℕ}
    (syz : IsFiniteFreeSyzygy X s K) (d : ℕ) :
    HasProjectiveDimensionLE X (s + d) ↔ HasProjectiveDimensionLE K d := by
  constructor
  · intro h
    apply HasProjectiveDimensionLT.mk
    intro i hi V z
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have := (syz.ext_source_shift_iff V j).1
      (HasProjectiveDimensionLT.subsingleton X (s + d + 1) _ (by omega) V)
    exact Subsingleton.elim z 0
  · intro h
    apply HasProjectiveDimensionLT.mk
    intro i hi V z
    let j := i - (s + 1)
    have eqn : s + (j + 1) = i := by dsimp [j]; omega
    have hh := (syz.ext_source_shift_iff V j).2
      (HasProjectiveDimensionLT.subsingleton K (d + 1) _ (by dsimp [j]; omega) V)
    have : Subsingleton (Ext X V i) := eqn ▸ hh
    exact Subsingleton.elim z 0

variable [IsNoetherianRing R] [IsLocalRing R]

/-- Over a Noetherian local ring, killing an element regular on both the ring
and the module preserves and reflects every projective-dimension bound. -/
theorem projectiveDimensionLE_mod_regular_iff (x : R) (hx : IsRegular x) (hxm : x ∈ maximalIdeal R)
    (X : ModuleCat.{u} R) [Module.Finite R X] (hX : IsSMulRegular X x) (d : ℕ) :
    HasProjectiveDimensionLE (regularQuotientModule x X) d ↔ HasProjectiveDimensionLE X d := by
  let A := R ⧸ Ideal.span {x}
  have hI : Ideal.span {x} ≠ ⊤ := ((Submodule.span_singleton_le_iff_mem _ _).mpr hxm).trans_lt
    (maximalIdeal.isMaximal R).lt_top |>.ne
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI
  let : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  refine ⟨?_, projectiveDimensionLE_mod_regular x hx X hX d⟩
  intro bound
  obtain ⟨K, hfin, syz⟩ := exists_finiteFreeSyzygy X d
  obtain ⟨s, hK⟩ := syz.mod_regular x hx hX
  have h₀ : HasProjectiveDimensionLE (regularQuotientModule x K) 0 := (s.projectiveDimensionLE_shift_iff 0).1 bound
  have : Projective (regularQuotientModule x K) := (projective_iff_hasProjectiveDimensionLE_zero _).2 h₀
  have : Module.Projective A (QuotSMulTop x K) := (regularQuotientModule x K).projective_of_module_projective
  have : Module.Finite A (QuotSMulTop x K) := Module.Finite.of_restrictScalars_finite R A _
  have : Module.Free A (QuotSMulTop x K) := Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R K := Module.finitePresentation_of_finite R K
  have : Module.Free R K := (Module.free_quotSMulTop_iff_free R K (by
    simpa only [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal] using hxm) hK).1 inferInstance
  have : Module.Projective R K := Module.Projective.of_free
  have : Projective K := K.projective_of_categoryTheory_projective
  exact (syz.projectiveDimensionLE_shift_iff 0).2 ((projective_iff_hasProjectiveDimensionLE_zero _).1 inferInstance)

/-- GARC lifts from a principal regular quotient to a Noetherian local ring.
First pass to a free presentation kernel, on which x is regular. -/
theorem generalizedAuslanderReiten_of_principal_regular_quotient (x : R) (hx : IsRegular x)
    (hxm : x ∈ maximalIdeal R) (H : SatisfiesGeneralizedAuslanderReiten (R ⧸ Ideal.span {x})) :
    SatisfiesGeneralizedAuslanderReiten R := by
  intro M _ d hR hM
  let A := R ⧸ Ideal.span {x}
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
  let K := ModuleCat.of R f.ker
  let X := regularQuotientModule x K
  have hF := LinearMap.shortExact_shortComplexKer hf
  have reg : IsSMulRegular (Fin r → R) x := Module.Flat.isSMulRegular_of_isRegular hx
  have hK : IsSMulRegular K x := reg.submodule f.ker x
  have : Module.Finite A X := Module.Finite.of_restrictScalars_finite R A (QuotSMulTop x K)
  have kR (i : ℕ) (hi : d < i) : Subsingleton (Ext K (ModuleCat.of R R) i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (ext_succ_iff_kernel _ hF j).1 (hR _ (by omega))
  have kK (i : ℕ) (hi : d < i) : Subsingleton (Ext K K i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (self_ext_syzygy_iff M f hf j (hR _ hi) (hR _ (by omega))).2 (hM _ hi)
  have heq : x • (⊤ : Ideal R) = Ideal.span {x} := by simp [← Submodule.ideal_span_singleton_smul]
  let e : QuotSMulTop x R ≃ₗ[A] A := (Submodule.quotEquivOfEq _ _ heq).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective
  have pd : HasProjectiveDimensionLE X d := by
    apply H
    · intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact (subsingleton_ext_iso_iff X e.toModuleIso _).1
        (subsingleton_ext_reduce_both x hx.left K (ModuleCat.of R R) hK hx.left j (kR _ hi) (kR _ (by omega)))
    · intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact subsingleton_ext_reduce_both x hx.left K K hK hK j (kK _ hi) (kK _ (by omega))
  have up := (projectiveDimensionLE_mod_regular_iff x hx hxm K hK d).1 pd
  exact (projectiveDimensionLE_iff_top_ext_ring M d ((hF.hasProjectiveDimensionLT_X₃_iff d inferInstance).2 up)).2
    (hR _ (by omega))

/-- A socle element outside the square of the maximal ideal suffices for GARC.
The three groups used in the proof can be taken at any height. -/
theorem generalizedAuslanderReiten_of_socle_not_le_sq
    (hsoc : ¬ Module.annihilator R (maximalIdeal R) ≤ maximalIdeal R ^ 2) :
    SatisfiesGeneralizedAuslanderReiten R := by
  intro X _ d hR hX
  have : Module.Projective R X := (projective_iff_three_ext_of_socle_not_le_sq X hsoc d).2
    ⟨hX _ (by omega), hR _ (by omega), hR _ (by omega)⟩
  have : Projective X := X.projective_of_categoryTheory_projective
  exact hasProjectiveDimensionLT_of_ge X 1 (d + 1) (by omega)

end

/-! ## Finite projective dimension of the base algebra

Character modules turn tensor injectivity into extension of linear forms.
This controls both tensor directions on sufficiently high syzygies and does
not require the defining ideal to be generated by a regular sequence.
-/

section
variable {R : Type u} [CommRing R]

private theorem character_shortExact {E B : ModuleCat.{u} R} (f : E →ₗ[R] B) (hf : Function.Surjective f) :
    ∃ (T : ShortComplex (ModuleCat.{u} R)), T.ShortExact ∧
      T.X₁ = ModuleCat.of R (CharacterModule B) ∧ T.X₂ = ModuleCat.of R (CharacterModule E) ∧
      T.X₃ = ModuleCat.of R (CharacterModule f.ker) := by
  let i := f.ker.subtype
  let p := CharacterModule.dual f
  let q := CharacterModule.dual i
  have ex : Function.Exact p q := by
    intro a
    constructor
    · intro ha
      let fz := f.restrictScalars ℤ
      let az : E →ₗ[ℤ] AddCircle (1 : ℚ) := (a : E →+ _).toIntLinearMap
      have hk : fz.ker ≤ az.ker := fun v hv => DFunLike.congr_fun ha (⟨v, hv⟩ : f.ker)
      let e := fz.quotKerEquivOfSurjective hf
      let l := (fz.ker.liftQ az hk).comp e.symm.toLinearMap
      refine ⟨l.toAddMonoidHom, ?_⟩
      ext v
      change (fz.ker.liftQ az hk) (e.symm (fz v)) = a v
      rw [show e.symm (fz v) = fz.ker.mkQ v from e.symm_apply_eq.mpr rfl]
      rfl
    · rintro ⟨w, rfl⟩
      ext v
      change w (f v.val) = 0
      rw [v.property, map_zero]
  let T := ModuleCat.shortComplexOfCompEqZero p q ex.linearMap_comp_eq_zero
  exact ⟨T, ModuleCat.shortComplex_shortExact T ex (CharacterModule.dual_injective_of_surjective f hf)
    (CharacterModule.dual_surjective_of_injective i f.ker.injective_subtype), rfl, rfl, rfl⟩

private theorem character_injective_of_projective (E : ModuleCat.{u} R) [Projective E] :
    Injective (ModuleCat.of R (CharacterModule E)) := by
  have : Module.Projective R E := E.projective_of_module_projective
  have : Module.Injective R (CharacterModule E) := Module.Flat.iff_characterModule_injective.1 inferInstance
  exact Module.injective_object_of_injective_module _ _

/-- The character module of a finite module of pd at most b has injective
dimension at most b, over a commutative Noetherian ring. -/
theorem character_injectiveDimensionLE_of_projectiveDimensionLE [IsNoetherianRing R]
    (V : ModuleCat.{u} R) [Module.Finite R V] (b : ℕ) (h : HasProjectiveDimensionLE V b) :
    HasInjectiveDimensionLE (ModuleCat.of R (CharacterModule V)) b := by
  induction b generalizing V with
  | zero =>
    have : Projective V := (projective_iff_hasProjectiveDimensionLE_zero V).2 h
    exact (injective_iff_hasInjectiveDimensionLE_zero _).1 (character_injective_of_projective V)
  | succ b ih =>
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R V
    let F := ModuleCat.of R (Fin r → R)
    obtain ⟨T, hT, h₁, h₂, h₃⟩ := character_shortExact (E := F) (B := V) f hf
    have k := ih (ModuleCat.of R f.ker) (((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff b inferInstance).1 h)
    have : Projective F := F.projective_of_categoryTheory_projective
    have : Injective (ModuleCat.of R (CharacterModule F)) := character_injective_of_projective F
    rw [← h₁]
    exact hT.hasInjectiveDimensionLT_X₁ (b + 1) (h₃ ▸ k) (by rw [h₂]; infer_instance)

/-- Dualizing a finite free resolution shifts Ext in its second variable. -/
theorem IsFiniteFreeSyzygy.character_ext_shift_iff {M K : ModuleCat.{u} R} {s : ℕ}
    (syz : IsFiniteFreeSyzygy M s K) (V : ModuleCat.{u} R) (j : ℕ) :
    Subsingleton (Ext V (ModuleCat.of R (CharacterModule M)) (s + (j + 1))) ↔
      Subsingleton (Ext V (ModuleCat.of R (CharacterModule K)) (j + 1)) := by
  induction syz generalizing j with
  | zero => simp
  | @step s r Y K prev f hf e ih =>
    let F := ModuleCat.of R (Fin r → R)
    obtain ⟨T, hT, h₁, h₂, h₃⟩ := character_shortExact (E := F) (B := Y) f hf
    have : Projective F := F.projective_of_categoryTheory_projective
    have : Injective (ModuleCat.of R (CharacterModule F)) := character_injective_of_projective F
    have hmid (n : ℕ) : Subsingleton (Ext V T.X₂ (n + 1)) := by rw [h₂]; exact Ext.subsingleton_of_injective _ _ n
    have sh := subsingleton_ext_iff_of_shortExact_target V hT (j + 1) (hmid j) (hmid (j + 1))
    rw [h₁, h₃] at sh
    rw [show s + 1 + (j + 1) = s + (j + 1 + 1) by omega]
    exact (ih (j + 1)).trans (sh.trans (subsingleton_ext_iso_iff _ (CharacterModule.congr e.toLinearEquiv).symm.toModuleIso _))

private theorem tensor_kernel_injective {E B : ModuleCat.{u} R} (f : E →ₗ[R] B) (hf : Function.Surjective f)
    [Projective E] (V : ModuleCat.{u} R) (h : Subsingleton (Ext B (ModuleCat.of R (CharacterModule V)) 1)) :
    Function.Injective (f.ker.subtype.rTensor V) := by
  apply rTensor_injective_iff_lcomp_surjective.2
  intro a
  obtain ⟨g, hg⟩ := (ext_one_iff_extend (ModuleCat.of R (CharacterModule V)) (LinearMap.shortExact_shortComplexKer hf)).1 h (ModuleCat.ofHom a)
  exact ⟨g.hom, congrArg (fun t => t.hom) hg⟩

end

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- Tensoring a sufficiently high syzygy with a finite target of projective
dimension at most b costs at most b additional degrees of Ext vanishing. -/
theorem IsFiniteFreeSyzygy.ext_tensor_target_of_window {P K : ModuleCat.{u} R} {s : ℕ}
    (syz : IsFiniteFreeSyzygy P s K) (T : ModuleCat.{u} R) [Module.Finite R T] (b : ℕ) (hb : b ≤ s)
    (pd : HasProjectiveDimensionLE T b) (X : ModuleCat.{u} R) (i : ℕ)
    (van : ∀ j, i ≤ j → j ≤ i + b → Subsingleton (Ext X K j)) :
    Subsingleton (Ext X (ModuleCat.of R (K ⊗[R] T)) i) := by
  induction b generalizing T i with
  | zero =>
    have : Projective T := (projective_iff_hasProjectiveDimensionLE_zero _).2 pd
    have : Module.Projective R T := T.projective_of_module_projective
    exact subsingleton_ext_of_summandsOfFiniteSums X (tensor_mem_summandsOfFiniteSums K T) i (van i le_rfl (by omega))
  | succ b ih =>
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R T
    let F := ModuleCat.of R (Fin r → R)
    let L := ModuleCat.of R f.ker
    have : Projective F := F.projective_of_categoryTheory_projective
    have ch := (syz.character_ext_shift_iff T 0).1
      (HasProjectiveDimensionLT.subsingleton T (b + 1 + 1) _ (by omega) _)
    let g := f.ker.subtype
    have inj := (g.lTensor_inj_iff_rTensor_inj K).2 (tensor_kernel_injective (E := F) f hf K ch)
    have ex := lTensor_exact K f.exact_subtype_ker_map hf
    let U := ModuleCat.shortComplexOfCompEqZero (g.lTensor K) (f.lTensor K) ex.linearMap_comp_eq_zero
    have hU := ModuleCat.shortComplex_shortExact U ex inj (LinearMap.lTensor_surjective K hf)
    have hL := ih L (by omega) (((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff b inferInstance).1 pd)
    have h₁ : Subsingleton (Ext X U.X₁ (i + 1)) := hL (i + 1) fun j hj hj' => van j (by omega) (by omega)
    have h₂ : Subsingleton (Ext X U.X₂ i) :=
      subsingleton_ext_of_summandsOfFiniteSums X (tensor_mem_summandsOfFiniteSums K F) i (van i le_rfl (by omega))
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₃ X hU z rfl (@Subsingleton.elim _ h₁ _ _)
    rw [@Subsingleton.elim _ h₂ w 0, Ext.zero_comp]

omit [IsNoetherianRing R] in
private theorem surjective_lcomp_restricted_iff {S : Type u} [CommRing S] [Algebra R S]
    {L F : Type u} [AddCommGroup L] [AddCommGroup F] [Module R L] [Module R F]
    (V : Type u) [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V] (g : L →ₗ[R] F) :
    Function.Surjective ((g.baseChange S).lcomp S V) ↔ Function.Surjective (g.lcomp R V) := by
  constructor
  · intro lift a
    obtain ⟨v, hv⟩ := lift (a.liftBaseChange S)
    obtain ⟨b, rfl⟩ := (LinearMap.liftBaseChangeEquiv S).surjective v
    exact ⟨b, (LinearMap.liftBaseChangeEquiv S).injective ((LinearMap.liftBaseChange_comp S b g).trans hv)⟩
  · intro lift a
    obtain ⟨l, rfl⟩ := (LinearMap.liftBaseChangeEquiv S).surjective a
    obtain ⟨b, hb⟩ := lift l
    refine ⟨b.liftBaseChange S, ?_⟩
    change (b.liftBaseChange S).comp (g.baseChange S) = l.liftBaseChange S
    rw [← LinearMap.liftBaseChange_comp, show b.comp g = l from hb]

private abbrev baseChangedCover (S : Type u) [CommRing S] [Algebra R S] {K : ModuleCat.{u} R} {r : ℕ}
    (f : (Fin r → R) →ₗ[R] K) (hf : Function.Surjective f) : ShortComplex (ModuleCat.{u} S) :=
  ModuleCat.shortComplexOfCompEqZero (f.ker.subtype.baseChange S) (f.baseChange S)
    ((show Function.Exact (f.ker.subtype.baseChange S) (f.baseChange S) from lTensor_exact S f.exact_subtype_ker_map hf).linearMap_comp_eq_zero)

private theorem baseChangedCover_shortExact (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]
    {b : ℕ} (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b) {P K : ModuleCat.{u} R}
    {s : ℕ} (syz : IsFiniteFreeSyzygy P s K) (hb : b ≤ s) {r : ℕ} (f : (Fin r → R) →ₗ[R] K) (hf : Function.Surjective f) :
    (baseChangedCover S f hf).ShortExact := by
  let F := ModuleCat.of R (Fin r → R)
  have : Projective F := F.projective_of_categoryTheory_projective
  have idim := character_injectiveDimensionLE_of_projectiveDimensionLE (ModuleCat.of R S) b pd
  have ch := (syz.ext_source_shift_iff (ModuleCat.of R (CharacterModule S)) 0).1
    (HasInjectiveDimensionLT.subsingleton _ (b + 1) _ (by omega) P)
  exact ModuleCat.shortComplex_shortExact _ (lTensor_exact S f.exact_subtype_ker_map hf)
    ((f.ker.subtype.lTensor_inj_iff_rTensor_inj S).2 (tensor_kernel_injective (E := F) f hf (ModuleCat.of R S) ch))
    (LinearMap.baseChange_surjective S hf)

/-- Ext with coefficients over S can be computed before scalar extension for
a syzygy at least as high as the projective dimension of S over R. -/
theorem IsFiniteFreeSyzygy.ext_baseChange_iff_of_finite_dimension
    (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S] {b : ℕ}
    (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b)
    {P K : ModuleCat.{u} R} [Module.Finite R K] {s : ℕ} (syz : IsFiniteFreeSyzygy P s K) (hb : b ≤ s)
    (V : ModuleCat.{u} S) (n : ℕ) :
    let U := ModuleCat.restrictScalars (algebraMap R S)
    Subsingleton (Ext (ModuleCat.of S (S ⊗[R] K)) V (n + 1)) ↔ Subsingleton (Ext K (U.obj V) (n + 1)) := by
  let U := ModuleCat.restrictScalars (algebraMap R S)
  let : Module R V := (U.obj V).isModule
  have : IsScalarTower R S V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  induction n generalizing s K with
  | zero =>
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R K
    let T := baseChangedCover S f hf
    have hT := baseChangedCover_shortExact S pd syz hb f hf
    have : Projective T.X₂ := (ModuleCat.of S (S ⊗[R] (Fin r → R))).projective_of_categoryTheory_projective
    exact (ext_one_iff_surjective_lcomp V hT).trans ((surjective_lcomp_restricted_iff (R := R) (S := S) V f.ker.subtype).trans
      (ext_one_iff_surjective_lcomp (U.obj V) (LinearMap.shortExact_shortComplexKer hf)).symm)
  | succ n ih =>
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R K
    let T := baseChangedCover S f hf
    have hT := baseChangedCover_shortExact S pd syz hb f hf
    have : Projective T.X₂ := (ModuleCat.of S (S ⊗[R] (Fin r → R))).projective_of_categoryTheory_projective
    have more : IsFiniteFreeSyzygy P (s + 1) (ModuleCat.of R f.ker) := .step syz f hf (Iso.refl _)
    exact (ext_succ_iff_kernel V hT n).trans ((ih more (by omega)).trans
      (ext_succ_iff_kernel (U.obj V) (LinearMap.shortExact_shortComplexKer hf) n).symm)

end

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
private theorem ext_target_shift {T K : ModuleCat.{u} R} {b : ℕ} (syz : IsFiniteFreeSyzygy T b K)
    (X : ModuleCat.{u} R) (i : ℕ) (van : ∀ j, i ≤ j → j ≤ i + b → Subsingleton (Ext X (ModuleCat.of R R) j)) :
    Subsingleton (Ext X K (i + b)) ↔ Subsingleton (Ext X T i) := by
  induction syz with
  | zero => rfl
  | @step b r Y L prev f hf e ih =>
    have h₀ := van (i + b) (by omega) (by omega)
    have h₁ := van (i + b + 1) (by omega) (by omega)
    exact (subsingleton_ext_iso_iff X e _).trans
      ((subsingleton_ext_kernel_succ_iff_of_two_degrees X Y h₀ h₁ f hf).trans (ih (fun j hj hb => van j hj (by omega))))

private noncomputable def algebraRestrictionIso (S : Type u) [CommRing S] [Algebra R S] (W : Type u)
    [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W] :
    (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S W) ≅ ModuleCat.of R W :=
  (show ((ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S W)) ≃ₗ[R] W from
    { toFun := fun v => v
      invFun := fun v => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r v => algebraMap_smul (M := W) S r v }).toModuleIso

/-- An interval of b+1 ring-Ext groups tests one degree against any finite
target of projective dimension at most b. -/
theorem subsingleton_ext_of_target_projectiveDimension_window (X T : ModuleCat.{u} R)
    [Module.Finite R T] (b : ℕ) (pd : HasProjectiveDimensionLE T b) (i : ℕ)
    (van : ∀ j, i ≤ j → j ≤ i + b → Subsingleton (Ext X (ModuleCat.of R R) j)) :
    Subsingleton (Ext X T i) := by
  obtain ⟨L, _, syz⟩ := exists_finiteFreeSyzygy T b
  have : HasProjectiveDimensionLE L 0 := (syz.projectiveDimensionLE_shift_iff 0).1 pd
  have : Projective L := (projective_iff_hasProjectiveDimensionLE_zero _).2 this
  have : Module.Projective R L := L.projective_of_module_projective
  apply (ext_target_shift syz X i van).1
  let D := ModuleCat.of R R
  let iso := (TensorProduct.lid R L).toModuleIso
  exact (subsingleton_ext_iso_iff X iso _).1
    (subsingleton_ext_of_summandsOfFiniteSums X (tensor_mem_summandsOfFiniteSums D L) _ (van _ (by omega) le_rfl))

/-- Ring-Ext vanishing above d extends to every finite target of finite
projective dimension. -/
theorem subsingleton_ext_of_target_finite_projectiveDimension (X T : ModuleCat.{u} R)
    [Module.Finite R T] (b : ℕ) (pd : HasProjectiveDimensionLE T b) (d : ℕ)
    (van : ∀ i > d, Subsingleton (Ext X (ModuleCat.of R R) i)) (i : ℕ) (hi : d < i) :
    Subsingleton (Ext X T i) :=
  subsingleton_ext_of_target_projectiveDimension_window X T b pd i fun j hj _ => van j (by omega)

/-- Ring-Ext after finite base change depends only on degrees i+s through
i+s+b over the base, where s is the syzygy order and b bounds the algebra's pd. -/
theorem IsFiniteFreeSyzygy.baseChange_ring_ext_of_window (S : Type u) [CommRing S] [Algebra R S]
    [Module.Finite R S] {b : ℕ} (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b)
    {M K : ModuleCat.{u} R} [Module.Finite R K] {s : ℕ} (syz : IsFiniteFreeSyzygy M s K)
    (hb : b ≤ s) (i : ℕ) (hi : 0 < i)
    (van : ∀ j, i + s ≤ j → j ≤ i + s + b → Subsingleton (Ext M (ModuleCat.of R R) j)) :
    Subsingleton (Ext (ModuleCat.of S (S ⊗[R] K)) (ModuleCat.of S S) i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  apply (syz.ext_baseChange_iff_of_finite_dimension S pd hb (ModuleCat.of S S) n).2
  apply (subsingleton_ext_iso_iff K (algebraRestrictionIso S S) _).2
  apply subsingleton_ext_of_target_projectiveDimension_window K (ModuleCat.of R S) b pd
  intro j lower upper
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact (syz.ext_source_shift_iff _ k).1 (van _ (by omega) (by omega))

/-- Self-Ext after finite base change uses only self-Ext degrees i through i+b
and ring-Ext degrees strictly above i through i+b+s. -/
theorem IsFiniteFreeSyzygy.baseChange_self_ext_of_window (S : Type u) [CommRing S] [Algebra R S]
    [Module.Finite R S] {b : ℕ} (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b)
    {M K : ModuleCat.{u} R} [Module.Finite R K] {s : ℕ} (syz : IsFiniteFreeSyzygy M s K)
    (hb : b ≤ s) (i : ℕ) (hi : 0 < i)
    (hR : ∀ j, i < j → j ≤ i + b + s → Subsingleton (Ext M (ModuleCat.of R R) j))
    (hM : ∀ j, i ≤ j → j ≤ i + b → Subsingleton (Ext M M j)) :
    let X := ModuleCat.of S (S ⊗[R] K)
    Subsingleton (Ext X X i) := by
  let X := ModuleCat.of S (S ⊗[R] K)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  apply (syz.ext_baseChange_iff_of_finite_dimension S pd hb X n).2
  apply (subsingleton_ext_iso_iff K (algebraRestrictionIso S (S ⊗[R] K)) _).2
  apply (subsingleton_ext_iso_iff K (TensorProduct.comm R K S).toModuleIso _).1
  apply syz.ext_tensor_target_of_window (ModuleCat.of R S) b hb pd K
  intro j lower upper
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  apply (syz.ext_source_shift_iff _ k).1
  rw [Nat.add_comm s (k + 1)]
  exact syz.subsingleton_ext_of_self_ext _ (hM _ lower upper) fun t ht ht' => hR t (by omega) (by omega)

/-- Both Ext tails pass to a sufficiently high syzygy after scalar extension
to a module-finite algebra of finite projective dimension. -/
theorem IsFiniteFreeSyzygy.baseChange_ext_above (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]
    {b : ℕ} (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b)
    {M K : ModuleCat.{u} R} [Module.Finite R K] {s : ℕ} (syz : IsFiniteFreeSyzygy M s K) (hb : b ≤ s)
    (d : ℕ) (hR : ∀ i > d, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > d, Subsingleton (Ext M M i)) :
    let X := ModuleCat.of S (S ⊗[R] K)
    (∀ i > d, Subsingleton (Ext X (ModuleCat.of S S) i)) ∧ (∀ i > d, Subsingleton (Ext X X i)) := by
  constructor
  · intro i hi
    exact syz.baseChange_ring_ext_of_window S pd hb i (by omega) fun j hj _ => hR j (by omega)
  · intro i hi
    exact syz.baseChange_self_ext_of_window S pd hb i (by omega)
      (fun j hj _ => hR j (by omega)) (fun j hj _ => hM j (by omega))

end

/-! ## Descent for a finite algebra meeting every closed point -/

section
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The residue-field test for projective dimension can be carried out in the
original module category, using the residue fields of maximal localizations. -/
theorem projectiveDimensionLE_iff_ext_at_closed_points [IsNoetherianRing R]
    (K : ModuleCat.{u} R) [Module.Finite R K] (d : ℕ) :
    HasProjectiveDimensionLE K d ↔
      ∀ m : MaximalSpectrum R, Subsingleton (Ext K (ModuleCat.of R m.asIdeal.ResidueField) (d + 1)) := by
  rw [projectiveDimensionLE_iff_ext_maximal_residueFields]
  apply forall_congr'
  intro m
  let A := Localization.AtPrime m.asIdeal
  let p := m.asIdeal.primeCompl
  let k := m.asIdeal.ResidueField
  let F := ModuleCat.extendScalars (algebraMap R A)
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((RingHom.flat_algebraMap_iff).2 inferInstance)
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let loc := (IsLocalizedModule.isBaseChange p A (K.localizedModuleMkLinearMap p)).equiv.toModuleIso
  let iso := extendScalarsObjIsoTensor (algebraMap R A) toAlgebra_algebraMap K ≪≫ loc
  exact (ext_pair_iso_iff iso.symm (Iso.refl (ModuleCat.of A k)) _).trans
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap R A)).extEquiv.toEquiv.subsingleton_congr.trans
      (subsingleton_ext_iso_iff K (algebraRestrictionIso A k) _))

private theorem retract_of_field_extension (k L : Type u) [Field k] [CommRing L] [Nontrivial L]
    [Algebra R k] [Algebra R L] [Algebra k L] [IsScalarTower R k L] :
    Nonempty (Retract (ModuleCat.of R k) (ModuleCat.of R L)) := by
  let j := Algebra.linearMap k L
  obtain ⟨t, ht⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (algebraMap k L).injective)
  exact ⟨⟨ModuleCat.ofHom (j.restrictScalars R), ModuleCat.ofHom (t.restrictScalars R),
    ModuleCat.hom_ext (congrArg (LinearMap.restrictScalars R) ht)⟩⟩

private theorem closedPoint_residue_retract (m : MaximalSpectrum R) (J : MaximalSpectrum S)
    (hmJ : m.asIdeal = J.asIdeal.comap (algebraMap R S)) :
    let U := ModuleCat.restrictScalars (algebraMap R S)
    Nonempty (Retract (ModuleCat.of R m.asIdeal.ResidueField) (U.obj (ModuleCat.of S J.asIdeal.ResidueField))) := by
  let k := m.asIdeal.ResidueField
  let L := J.asIdeal.ResidueField
  let φ : k →+* L := Ideal.ResidueField.map m.asIdeal J.asIdeal (algebraMap R S) hmJ
  let : Algebra R L := ((algebraMap S L).comp (algebraMap R S)).toAlgebra
  let : Module R L := Algebra.toModule
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k L := φ.toAlgebra
  have : IsScalarTower R k L := IsScalarTower.of_algebraMap_eq fun r =>
    (Ideal.ResidueField.map_algebraMap m.asIdeal J.asIdeal (algebraMap R S) hmJ r).symm
  obtain ⟨retr⟩ := retract_of_field_extension (R := R) k L
  exact ⟨retr.trans (Retract.ofIso (algebraRestrictionIso S L).symm)⟩

variable [IsNoetherianRing R]

/-- For a finite algebra with kernel in the Jacobson radical, high syzygy pd
is detected globally by scalar extension. No flatness or locality is required. -/
theorem IsFiniteFreeSyzygy.projectiveDimensionLE_baseChange_iff_of_closed_cover
    [Module.Finite R S] (cover : RingHom.ker (algebraMap R S) ≤ Ring.jacobson R)
    {b : ℕ} (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b) {M K : ModuleCat.{u} R}
    [Module.Finite R K] {s : ℕ} (syz : IsFiniteFreeSyzygy M s K) (hb : b ≤ s) (d : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of S (S ⊗[R] K)) d ↔ HasProjectiveDimensionLE K d := by
  let X := ModuleCat.of S (S ⊗[R] K)
  let U := ModuleCat.restrictScalars (algebraMap R S)
  constructor
  · intro hd
    apply (projectiveDimensionLE_iff_ext_at_closed_points K d).2
    intro m
    have hker : RingHom.ker (algebraMap R S) ≤ m.asIdeal := by
      apply cover.trans
      rw [← Ideal.jacobson_bot]
      exact sInf_le ⟨bot_le, m.isMaximal⟩
    obtain ⟨J, hJ, hOver⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S) m.asIdeal hker
    let q : MaximalSpectrum S := ⟨J, hJ⟩
    let V := ModuleCat.of S q.asIdeal.ResidueField
    obtain ⟨retr⟩ := closedPoint_residue_retract m q hOver.symm
    exact subsingleton_of_group_retract (retr.map (extFunctorObj K (d + 1)))
      ((syz.ext_baseChange_iff_of_finite_dimension S pd hb V d).1 (HasProjectiveDimensionLT.subsingleton X (d + 1) _ le_rfl V))
  · intro hd
    apply HasProjectiveDimensionLT.mk
    intro i hi V z
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have := (syz.ext_baseChange_iff_of_finite_dimension S pd hb V j).2
      (HasProjectiveDimensionLT.subsingleton K (d + 1) _ hi (U.obj V))
    exact Subsingleton.elim z 0

end

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- At any fixed cutoff, the Auslander–Reiten implication descends through a
finite algebra of finite projective dimension meeting every closed point. -/
theorem projectiveDimensionLE_of_finite_algebra_closed_cover_test
    (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]
    (cover : RingHom.ker (algebraMap R S) ≤ Ring.jacobson R)
    (b : ℕ) (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b) (d : ℕ)
    (test : ∀ (X : ModuleCat.{u} S) [Module.Finite S X],
      (∀ i > d, Subsingleton (Ext X (ModuleCat.of S S) i)) →
      (∀ i > d, Subsingleton (Ext X X i)) → HasProjectiveDimensionLE X d)
    (M : ModuleCat.{u} R) [Module.Finite R M] (hR : ∀ i > d, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > d, Subsingleton (Ext M M i)) : HasProjectiveDimensionLE M d := by
  obtain ⟨K, _, syz⟩ := exists_finiteFreeSyzygy M b
  obtain ⟨rvan, self⟩ := syz.baseChange_ext_above S pd le_rfl d hR hM
  have bound := (syz.projectiveDimensionLE_baseChange_iff_of_closed_cover cover pd le_rfl d).1 (test _ rvan self)
  have hi := (syz.projectiveDimensionLE_shift_iff d).2 bound
  have lower (k : ℕ) : HasProjectiveDimensionLE M (d + k) → HasProjectiveDimensionLE M d := by
    induction k with
    | zero => exact fun h => h
    | succ k ih => exact fun h => ih ((projectiveDimensionLE_iff_top_ext_ring M (d + k) h).2 (hR _ (by omega)))
  exact lower b (Nat.add_comm b d ▸ hi)


/-- Descent of ordinary ARC from a module-finite algebra of finite projective
dimension whose spectrum meets every closed point of the base. -/
theorem commutative_of_finite_algebra_closed_cover
    (S : Type u) [CommRing S] [IsNoetherianRing S] [Algebra R S] [Module.Finite R S]
    (cover : RingHom.ker (algebraMap R S) ≤ Ring.jacobson R)
    (b : ℕ) (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b)
    (H : ∀ (X : ModuleCat.{u} S) [Module.Finite S X], CommutativeAuslanderReiten S X)
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  intro hR hM
  have pdM := projectiveDimensionLE_of_finite_algebra_closed_cover_test S cover b pd 0 (fun X _ hA hX => by
    have : Module.Projective S X := H X hA hX
    exact (projective_iff_hasProjectiveDimensionLE_zero _).1 X.projective_of_categoryTheory_projective) M hR hM
  have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero _).2 pdM
  exact M.projective_of_module_projective

/-- The same finite algebra descends all cutoffs simultaneously. -/
theorem generalizedAuslanderReiten_of_finite_algebra_closed_cover
    (S : Type u) [CommRing S] [IsNoetherianRing S] [Algebra R S] [Module.Finite R S]
    (cover : RingHom.ker (algebraMap R S) ≤ Ring.jacobson R)
    (b : ℕ) (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b) (H : SatisfiesGeneralizedAuslanderReiten S) :
    SatisfiesGeneralizedAuslanderReiten R :=
  fun M _ d => projectiveDimensionLE_of_finite_algebra_closed_cover_test S cover b pd d (fun X _ => H X d) M

/-- A counterexample over the base gives an explicit counterexample over each
finite algebra in the theorem: extend scalars on any sufficiently high syzygy. -/
theorem IsFiniteFreeSyzygy.counterexample_baseChange_of_closed_cover
    (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]
    (cover : RingHom.ker (algebraMap R S) ≤ Ring.jacobson R) {b : ℕ}
    (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b) {M K : ModuleCat.{u} R}
    [Module.Finite R M] [Module.Finite R K] {s : ℕ} (syz : IsFiniteFreeSyzygy M s K) (hb : b ≤ s)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) (hM : ∀ i > 0, Subsingleton (Ext M M i))
    (hn : ¬ Module.Projective R M) :
    let X := ModuleCat.of S (S ⊗[R] K)
    (¬ Module.Projective S X) ∧ (∀ i > 0, Subsingleton (Ext X (ModuleCat.of S S) i)) ∧
      (∀ i > 0, Subsingleton (Ext X X i)) := by
  let X := ModuleCat.of S (S ⊗[R] K)
  refine ⟨?_, syz.baseChange_ext_above S pd hb 0 hR hM⟩
  intro h
  have : Projective X := X.projective_of_categoryTheory_projective
  have bound := (syz.projectiveDimensionLE_baseChange_iff_of_closed_cover cover pd hb 0).1
    ((projective_iff_hasProjectiveDimensionLE_zero X).1 inferInstance)
  exact hn ((projective_iff_ext_vanishing_of_projectiveDimensionLE M s ((syz.projectiveDimensionLE_shift_iff 0).2 bound)).2
    (fun i hi _ => hR i hi))

/-- In particular one may descend along any proper ideal in a Noetherian local
ring when its quotient has finite ambient pd, including non-complete-intersection ideals. -/
theorem commutative_of_quotient_finite_projectiveDimension [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤)
    (b : ℕ) (pd : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) b)
    (H : ∀ (X : ModuleCat.{u} (R ⧸ I)) [Module.Finite (R ⧸ I) X], CommutativeAuslanderReiten (R ⧸ I) X)
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  apply commutative_of_finite_algebra_closed_cover (R ⧸ I) _ b pd H M
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  exact IsLocalRing.le_maximalIdeal hI

omit [IsNoetherianRing R] in
private theorem finite_algebra_local_cover [IsLocalRing R] (S : Type u) [CommRing S] [Nontrivial S] [Algebra R S] :
    RingHom.ker (algebraMap R S) ≤ Ring.jacobson R := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)

/-- Local form of finite-algebra descent. Nontriviality of the algebra
ensures that the closed point is covered. -/
theorem commutative_of_finite_algebra_of_finite_projectiveDimension [IsLocalRing R]
    (S : Type u) [CommRing S] [Nontrivial S] [IsNoetherianRing S] [Algebra R S] [Module.Finite R S]
    (b : ℕ) (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b)
    (H : ∀ (X : ModuleCat.{u} S) [Module.Finite S X], CommutativeAuslanderReiten S X)
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M :=
  commutative_of_finite_algebra_closed_cover S (finite_algebra_local_cover S) b pd H M


/-- If an ideal of finite ambient projective-dimension quotient contains the
square of the maximal ideal, the entire local base satisfies GARC. -/
theorem generalizedAuslanderReiten_of_finite_pd_quotient_containing_square [IsLocalRing R]
    (I : Ideal R) (proper : I ≠ ⊤) (sq : maximalIdeal R ^ 2 ≤ I) (b : ℕ)
    (pd : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) b) : SatisfiesGeneralizedAuslanderReiten R := by
  let A := R ⧸ I
  let q := Ideal.Quotient.mk I
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr proper
  let : IsLocalRing A := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have mapM : (maximalIdeal R).map q = maximalIdeal A := by
    rw [← maximalIdeal_comap q, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  have zero : maximalIdeal A ^ 2 = ⊥ := by
    rw [← mapM, ← Ideal.map_pow]
    apply le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr ?_)
    exact sq.trans fun v hv => show q v = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv
  apply generalizedAuslanderReiten_of_finite_algebra_closed_cover A (finite_algebra_local_cover A) b pd
  apply generalizedAuslanderReiten_of_socle_not_le_sq
  intro bad
  have kill : maximalIdeal A ≤ Module.annihilator A (maximalIdeal A) := by
    intro a ha
    apply Module.mem_annihilator.mpr
    intro v
    apply Subtype.ext
    exact (show a * v.val ∈ (⊥ : Ideal A) from zero ▸ (pow_two (maximalIdeal A) ▸ Ideal.mul_mem_mul ha v.property))
  have bot : maximalIdeal A = ⊥ := le_bot_iff.mp (zero ▸ kill.trans bad)
  rw [bot] at bad
  have unit : (1 : A) ∈ (⊥ : Ideal A) ^ 2 := bad (Module.mem_annihilator.mpr (by
    rintro ⟨v, hv⟩
    apply Subtype.ext
    change (1 : A) * v = 0
    simpa only [one_mul] using (show v = 0 from hv)))
  simp at unit

end

section ShortLoewyLayers

variable {R : Type u} [CommRing R] [IsLocalRing R]

private abbrev radicalLayer (R : Type u) [CommRing R] [IsLocalRing R]
    (V : Type u) [AddCommGroup V] [Module R V] : Submodule R V :=
  maximalIdeal R • ⊤

/-- A chosen finite free cover with its kernel inside the radical of the free module. -/
private structure MinimalPresentation (X : ModuleCat.{u} R) where
  rank : ℕ
  cover : (Fin rank → R) →ₗ[R] X
  onto : Function.Surjective cover
  minimal : LinearMap.ker cover ≤ radicalLayer R (Fin rank → R)

private noncomputable def minimalPresentation (X : ModuleCat.{u} R) [Module.Finite R X] :
    MinimalPresentation X := by
  classical
  have ex : Nonempty (MinimalPresentation X) := by
    obtain ⟨n, f, hf, hmin⟩ := exists_cover_with_minimal_relations X
    refine ⟨⟨n, f, hf, ?_⟩⟩
    intro v hv
    let b := Pi.basisFun R (Fin n)
    rw [← b.sum_repr v]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem_smul _ (show b i ∈ (⊤ : Submodule R _) from trivial)
    exact hmin ⟨v, hv⟩ i
  exact Classical.choice ex

private abbrev MinimalPresentation.syzygy {X : ModuleCat.{u} R} (P : MinimalPresentation X) :=
  ModuleCat.of R (LinearMap.ker P.cover)

private theorem MinimalPresentation.extend {X V : ModuleCat.{u} R} (P : MinimalPresentation X)
    (h : Subsingleton (Ext X V 1)) :
    Function.Surjective (LinearMap.lcomp R V (LinearMap.ker P.cover).subtype) := by
  intro g
  obtain ⟨v, hv⟩ := (ext_one_iff_extend V (LinearMap.shortExact_shortComplexKer P.onto)).1 h
    (ModuleCat.ofHom g)
  exact ⟨v.hom, congrArg (fun z => z.hom) hv⟩

private theorem MinimalPresentation.image_in_radical {X V : ModuleCat.{u} R} (P : MinimalPresentation X)
    (h : Subsingleton (Ext X V 1)) (g : P.syzygy →ₗ[R] V) (x : P.syzygy) :
    g x ∈ radicalLayer R V := by
  obtain ⟨v, rfl⟩ := P.extend h g
  exact Submodule.smul_top_le_comap_smul_top (maximalIdeal R) v (P.minimal x.property)

private theorem MinimalPresentation.hom_rad_bijective {X V : ModuleCat.{u} R}
    (P : MinimalPresentation X) (hV : maximalIdeal R • radicalLayer R V = ⊥) :
    Function.Bijective (LinearMap.lcomp R (radicalLayer R V) P.cover) := by
  refine ⟨LinearMap.lcomp_injective_of_surjective _ P.onto, ?_⟩
  intro g
  have kills : P.cover.ker ≤ g.ker := by
    intro x hx
    apply Subtype.ext
    have mem := Submodule.smul_top_le_comap_smul_top (maximalIdeal R) g (P.minimal hx)
    have hv := (Submodule.mem_smul_top_iff (I := maximalIdeal R) (radicalLayer R V) (g x)).1 mem
    rwa [hV] at hv
  refine ⟨P.cover.liftOfSurjective P.onto ⟨g, kills⟩, ?_⟩
  ext x
  exact congrArg Subtype.val (LinearMap.equivOfSurjective_apply P.onto kills)

private noncomputable abbrev layerLength (R : Type u) [CommRing R] (X : Type u)
    [AddCommGroup X] [Module R X] := (Module.length R X).toNat

private theorem MinimalPresentation.freeHom_length {X : ModuleCat.{u} R}
    (P : MinimalPresentation X) (V : Type u) [AddCommGroup V] [Module R V] :
    layerLength R ((Fin P.rank → R) →ₗ[R] V) = P.rank * layerLength R V := by
  unfold layerLength
  rw [← (Module.piEquiv (Fin P.rank) R V).length_eq]
  simp [ENat.toNat_mul]

private theorem MinimalPresentation.radHom_length {X V : ModuleCat.{u} R}
    (P : MinimalPresentation X) (hV : maximalIdeal R • radicalLayer R V = ⊥) :
    layerLength R (X →ₗ[R] radicalLayer R V) = P.rank * layerLength R (radicalLayer R V) :=
  (congrArg ENat.toNat (LinearEquiv.ofBijective _ (P.hom_rad_bijective hV)).length_eq).trans
    (P.freeHom_length (radicalLayer R V))

private def radicalHomInclusion (X V : ModuleCat.{u} R) :
    (X →ₗ[R] radicalLayer R V) →ₗ[R] (X →ₗ[R] V) :=
  (radicalLayer R V).subtype.compRight R

private theorem radicalHomInclusion_injective (X V : ModuleCat.{u} R) :
    Function.Injective (radicalHomInclusion X V) := by
  intro f g h
  ext x
  exact LinearMap.congr_fun h x

private theorem MinimalPresentation.kernelHom_length {Z V : ModuleCat.{u} R}
    (P : MinimalPresentation Z) (Q : MinimalPresentation P.syzygy)
    (hV : maximalIdeal R • radicalLayer R V = ⊥) (h : Subsingleton (Ext Z V 1)) :
    layerLength R (P.syzygy →ₗ[R] V) = Q.rank * layerLength R (radicalLayer R V) := by
  have bij : Function.Bijective (radicalHomInclusion P.syzygy V) := by
    refine ⟨radicalHomInclusion_injective _ _, fun g => ?_⟩
    exact ⟨g.codRestrict _ (P.image_in_radical h g), rfl⟩
  exact (congrArg ENat.toNat (LinearEquiv.ofBijective _ bij).length_eq.symm).trans (Q.radHom_length hV)

omit [IsLocalRing R] in
private theorem hom_artinian_of_finite_source (X V : ModuleCat.{u} R)
    [Module.Finite R X] [IsArtinian R V] : IsArtinian R (X →ₗ[R] V) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R X
  let e := Module.piEquiv (Fin n) R V
  let : IsArtinian R ((Fin n → R) →ₗ[R] V) := isArtinian_of_surjective _ e.toLinearMap e.surjective
  exact isArtinian_of_injective (LinearMap.lcomp R V f) (LinearMap.lcomp_injective_of_surjective _ hf)

variable [IsNoetherianRing R]

private theorem MinimalPresentation.length_sum {X V : ModuleCat.{u} R} [Module.Finite R X]
    [Module.Finite R V] [IsArtinian R V] (P : MinimalPresentation X)
    (h : Subsingleton (Ext X V 1)) :
    P.rank * layerLength R V = layerLength R (X →ₗ[R] V) + layerLength R (P.syzygy →ₗ[R] V) := by
  let := hom_artinian_of_finite_source X V
  let := hom_artinian_of_finite_source P.syzygy V
  rw [← P.freeHom_length V]
  have hh := Module.length_eq_add_of_exact _ _ (LinearMap.lcomp_injective_of_surjective _ P.onto)
    (P.extend h) (LinearMap.exact_lcomp_of_exact_of_surjective V
      (LinearMap.exact_subtype_ker_map P.cover) P.onto)
  exact (congrArg ENat.toNat hh).trans (ENat.toNat_add Module.length_ne_top Module.length_ne_top)

private theorem MinimalPresentation.layer_balance {Z V : ModuleCat.{u} R} [Module.Finite R V]
    [IsArtinian R V] (P : MinimalPresentation Z) (Q : MinimalPresentation P.syzygy)
    (T : MinimalPresentation Q.syzygy) (hV : maximalIdeal R • radicalLayer R V = ⊥)
    (h₀ : Subsingleton (Ext Z V 1)) (h₁ : Subsingleton (Ext P.syzygy V 1)) :
    Q.rank * layerLength R V = (Q.rank + T.rank) * layerLength R (radicalLayer R V) := by
  rw [Q.length_sum h₁, P.kernelHom_length Q hV h₀, Q.kernelHom_length T hV h₁, add_mul]

private theorem MinimalPresentation.strict_self_balance {X : ModuleCat.{u} R}
    [Module.Finite R X] [IsArtinian R X] [Nontrivial X] (P : MinimalPresentation X)
    (Q : MinimalPresentation P.syzygy) (hX : maximalIdeal R • radicalLayer R X = ⊥)
    (h : Subsingleton (Ext X X 1)) :
    (P.rank + Q.rank) * layerLength R (radicalLayer R X) < P.rank * layerLength R X := by
  let i := radicalHomInclusion X X
  have proper : LinearMap.range i ≠ ⊤ := by
    intro full
    obtain ⟨f, hf⟩ := LinearMap.range_eq_top.mp full LinearMap.id
    apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (M := X) (maximalIdeal_le_jacobson (Module.annihilator R X))
    symm
    apply top_unique
    intro x _
    have hx : (i f) x ∈ radicalLayer R X := (f x).property
    rwa [hf] at hx
  let := hom_artinian_of_finite_source X X
  have lt := Submodule.length_lt proper
  rw [← (LinearEquiv.ofInjective i (radicalHomInclusion_injective X X)).length_eq] at lt
  have strict : layerLength R (X →ₗ[R] radicalLayer R X) < layerLength R (X →ₗ[R] X) := by
    let := hom_artinian_of_finite_source X (ModuleCat.of R (radicalLayer R X))
    apply ENat.natCast_lt_natCast.mp
    rwa [ENat.natCast_toNat Module.length_ne_top, ENat.natCast_toNat Module.length_ne_top]
  rw [P.radHom_length hX] at strict
  rw [P.length_sum h, P.kernelHom_length Q hX h, add_mul]
  omega

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.rank_pos {X : ModuleCat.{u} R} [Nontrivial X]
    (P : MinimalPresentation X) : 0 < P.rank := by
  by_contra! hz
  have e : IsEmpty (Fin P.rank) := by rw [Nat.eq_zero_of_le_zero hz]; infer_instance
  have : Subsingleton X := P.onto.subsingleton
  exact not_subsingleton X this

private theorem short_layer_arithmetic {b c d l r t s : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hl : 0 < l) (h₁ : b * l = (b + c) * r) (h₂ : c * l = (c + d) * r)
    (h₃ : c * t = (c + d) * s) : b * t = (b + c) * s := by
  have hr : 0 < r := by
    by_contra! bad
    have zero : r = 0 := by omega
    rw [zero, mul_zero] at h₁
    exact (Nat.mul_pos hb hl).ne' h₁
  have det : (b + c) * c = b * (c + d) := by
    apply Nat.eq_of_mul_eq_mul_right hr
    calc
      (b + c) * c * r = c * ((b + c) * r) := by ring
      _ = b * (c * l) := by rw [← h₁]; ring
      _ = b * (c + d) * r := by rw [h₂]; ring
  apply Nat.eq_of_mul_eq_mul_left hc
  calc
    c * (b * t) = b * (c * t) := by ring
    _ = (b * (c + d)) * s := by rw [h₃]; ring
    _ = c * ((b + c) * s) := by rw [← det]; ring

private theorem MinimalPresentation.projective_kernel_of_short_layers {X : ModuleCat.{u} R}
    [Module.Finite R X] [IsArtinian R X] [Nontrivial X] (P : MinimalPresentation X)
    [IsArtinian R P.syzygy]
    (shortX : maximalIdeal R • radicalLayer R X = ⊥)
    (shortY : maximalIdeal R • radicalLayer R P.syzygy = ⊥)
    (hX : ∀ j, 0 < j → j ≤ 3 → Subsingleton (Ext X X j))
    (hY : ∀ j, 0 < j → j ≤ 2 → Subsingleton (Ext P.syzygy P.syzygy j)) :
    Module.Projective R P.syzygy := by
  classical
  by_contra hnp
  let Q := minimalPresentation P.syzygy
  let T := minimalPresentation Q.syzygy
  let U := minimalPresentation T.syzygy
  have : Nontrivial P.syzygy := not_subsingleton_iff_nontrivial.mp fun h => by
    let := h
    exact hnp inferInstance
  have : Nontrivial Q.syzygy := not_subsingleton_iff_nontrivial.mp fun h => by
    have kerbot : Q.cover.ker = ⊥ := Submodule.subsingleton_iff_eq_bot.mp h
    let e := LinearEquiv.ofBijective Q.cover ⟨LinearMap.ker_eq_bot.mp kerbot, Q.onto⟩
    exact hnp (Module.Projective.of_equiv' e)
  have yx₁ := (ext_succ_iff_kernel X (LinearMap.shortExact_shortComplexKer P.onto) 0).1
    (hX 2 (by decide) (by decide))
  have yx₂ := (ext_succ_iff_kernel X (LinearMap.shortExact_shortComplexKer P.onto) 1).1
    (hX 3 (by decide) (by decide))
  have zx₁ := (ext_succ_iff_kernel X (LinearMap.shortExact_shortComplexKer Q.onto) 0).1 yx₂
  have zy₁ := (ext_succ_iff_kernel P.syzygy (LinearMap.shortExact_shortComplexKer Q.onto) 0).1
    (hY 2 (by decide) (by decide))
  have eq₁ := P.layer_balance Q T shortX (hX 1 (by decide) (by decide)) yx₁
  have eq₂ := Q.layer_balance T U shortX yx₁ zx₁
  have eq₃ := Q.layer_balance T U shortY (hY 1 (by decide) (by decide)) zy₁
  have strict := Q.strict_self_balance T shortY (hY 1 (by decide) (by decide))
  have hl : 0 < layerLength R X := ENat.toNat_pos Module.length_pos.ne' Module.length_ne_top
  exact strict.ne' (short_layer_arithmetic Q.rank_pos T.rank_pos hl eq₁ eq₂ eq₃)

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.short_syzygy_of_cube_zero {X : ModuleCat.{u} R}
    (P : MinimalPresentation X) (cube : maximalIdeal R ^ 3 = ⊥) :
    maximalIdeal R • radicalLayer R P.syzygy = ⊥ := by
  apply le_bot_iff.mp
  change maximalIdeal R • (maximalIdeal R • ⊤) ≤ (⊥ : Submodule R P.syzygy)
  rw [← mul_smul, ← pow_two]
  apply Submodule.smul_le.mpr
  intro a ha x _
  apply Subtype.ext
  have mem : a • x.val ∈ (maximalIdeal R ^ 2) • radicalLayer R (Fin P.rank → R) :=
    Submodule.smul_mem_smul ha (P.minimal x.property)
  change a • x.val ∈ maximalIdeal R ^ 2 • (maximalIdeal R • ⊤) at mem
  rwa [← mul_smul, ← pow_succ, cube, Submodule.bot_smul] at mem

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.shift_self_range {X : ModuleCat.{u} R} (P : MinimalPresentation X)
    {d : ℕ} (hR : ∀ j, 0 < j → j ≤ d + 1 → Subsingleton (Ext X (ModuleCat.of R R) j))
    (hX : ∀ j, 0 < j → j ≤ d → Subsingleton (Ext X X j)) :
    ∀ j, 0 < j → j ≤ d → Subsingleton (Ext P.syzygy P.syzygy j) := by
  intro j hj bound
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact (self_ext_syzygy_iff X P.cover P.onto i (hR _ (by omega) (by omega))
    (hR _ (by omega) (by omega))).2 (hX _ hj bound)

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.shift_ring_range {X : ModuleCat.{u} R} (P : MinimalPresentation X)
    {d : ℕ} (hR : ∀ j, 0 < j → j ≤ d + 1 → Subsingleton (Ext X (ModuleCat.of R R) j)) :
    ∀ j, 0 < j → j ≤ d → Subsingleton (Ext P.syzygy (ModuleCat.of R R) j) := by
  intro j hj bound
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact (ext_succ_iff_kernel _ (LinearMap.shortExact_shortComplexKer P.onto) i).1
    (hR _ (by omega) (by omega))

/-- If two consecutive minimal syzygies have Loewy length at most two,
three positive degrees against the ring and the module test projectivity
of the first module. The lengths of the two targets impose incompatible
relations on the ranks of three successive free covers. -/
private theorem MinimalPresentation.projective_of_short_layers {X : ModuleCat.{u} R}
    [Module.Finite R X] [IsArtinian R X] (P : MinimalPresentation X) [IsArtinian R P.syzygy]
    (shortX : maximalIdeal R • radicalLayer R X = ⊥)
    (shortY : maximalIdeal R • radicalLayer R P.syzygy = ⊥)
    (hR : ∀ j, 0 < j → j ≤ 3 → Subsingleton (Ext X (ModuleCat.of R R) j))
    (hX : ∀ j, 0 < j → j ≤ 3 → Subsingleton (Ext X X j)) : Module.Projective R X := by
  cases subsingleton_or_nontrivial X with
  | inl h => infer_instance
  | inr h =>
    apply projective_of_projective_kernel X P.cover P.onto _ (hR 1 (by decide) (by decide))
    apply P.projective_kernel_of_short_layers shortX shortY hX
    exact P.shift_self_range hR fun i hi bound => hX i hi (by omega)

/-- A finite-degree Auslander–Reiten test over a Noetherian local ring with
cube-zero maximal ideal. We use degrees 1 through 3 for self-Ext and 1 through
4 against the ring. Compare Huneke, Şega and Vraciu, *Vanishing of Ext and Tor
over Cohen–Macaulay local rings*, Theorem 4.1(1), which treats a window
starting in degree at least two: https://arxiv.org/abs/1409.1141. -/
theorem projective_iff_ext_of_maximalIdeal_cube_zero (cube : maximalIdeal R ^ 3 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] : Module.Projective R M ↔
      (∀ i, 0 < i → i ≤ 4 → Subsingleton (Ext M (ModuleCat.of R R) i)) ∧
      (∀ i, 0 < i → i ≤ 3 → Subsingleton (Ext M M i)) := by
  constructor
  · intro hp
    let : Projective M := M.projective_of_categoryTheory_projective
    constructor <;> intro i hi _
    all_goals
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      exact Ext.subsingleton_of_projective M _ j
  · rintro ⟨hR, hM⟩
    let : IsArtinianRing R := (isArtinianRing_iff_isNilpotent_maximalIdeal R).2 ⟨3, cube⟩
    let P := minimalPresentation M
    let Q := minimalPresentation P.syzygy
    apply projective_of_projective_kernel M P.cover P.onto _ (hR 1 (by decide) (by decide))
    exact Q.projective_of_short_layers (P.short_syzygy_of_cube_zero cube)
      (Q.short_syzygy_of_cube_zero cube) (P.shift_ring_range hR) (P.shift_self_range hR hM)

/-- Ordinary ARC for all finite modules over a local ring whose maximal ideal cubes to zero. -/
theorem commutative_of_maximalIdeal_cube_zero (cube : maximalIdeal R ^ 3 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  intro hR hM
  exact (projective_iff_ext_of_maximalIdeal_cube_zero cube M).2
    ⟨fun i hi _ => hR i hi, fun i hi _ => hM i hi⟩

end ShortLoewyLayers

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
/-- A finite-degree projectivity criterion over a module-finite algebra descends
to its base if the algebra meets every closed point and has projective dimension
at most b. The two bounds on the base are explicit. -/
theorem projective_of_finite_algebra_ext_window (S : Type u) [CommRing S] [Algebra R S]
    [Module.Finite R S] (cover : RingHom.ker (algebraMap R S) ≤ Ring.jacobson R)
    (b : ℕ) (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b) (r t : ℕ)
    (test : ∀ (X : ModuleCat.{u} S) [Module.Finite S X],
      (∀ i, 0 < i → i ≤ r → Subsingleton (Ext X (ModuleCat.of S S) i)) →
      (∀ i, 0 < i → i ≤ t → Subsingleton (Ext X X i)) → Module.Projective S X)
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ i, 0 < i → i ≤ 2 * b + max r t → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i, 0 < i → i ≤ b + t → Subsingleton (Ext M M i)) : Module.Projective R M := by
  obtain ⟨K, _, syz⟩ := exists_finiteFreeSyzygy M b
  let X := ModuleCat.of S (S ⊗[R] K)
  have : Module.Projective S X := test X
    (fun i hi bound => syz.baseChange_ring_ext_of_window S pd le_rfl i hi
      fun j hj hj' => hR j (by omega) (by omega))
    (fun i hi bound => syz.baseChange_self_ext_of_window S pd le_rfl i hi
      (fun j hj hj' => hR j (by omega) (by omega)) (fun j hj hj' => hM j (by omega) (by omega)))
  have hp : Projective X := X.projective_of_categoryTheory_projective
  have hk := (syz.projectiveDimensionLE_baseChange_iff_of_closed_cover cover pd le_rfl 0).1
    ((projective_iff_hasProjectiveDimensionLE_zero X).1 hp)
  have hd : HasProjectiveDimensionLE M b := (syz.projectiveDimensionLE_shift_iff 0).2 hk
  exact (projective_iff_ext_vanishing_of_projectiveDimensionLE M b hd).2
    fun i hi bound => hR i hi (by omega)

/-- A local ring admits a finite Ext test whenever it has a proper quotient
of finite projective dimension b in which the maximal ideal cubes to zero.
This includes ideals which need not be generated by a regular sequence. -/
theorem projective_iff_ext_of_finite_pd_quotient_containing_cube [IsLocalRing R]
    (I : Ideal R) (proper : I ≠ ⊤) (cube : maximalIdeal R ^ 3 ≤ I)
    (b : ℕ) (pd : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) b)
    (M : ModuleCat.{u} R) [Module.Finite R M] : Module.Projective R M ↔
      (∀ i, 0 < i → i ≤ 2 * b + 4 → Subsingleton (Ext M (ModuleCat.of R R) i)) ∧
      (∀ i, 0 < i → i ≤ b + 3 → Subsingleton (Ext M M i)) := by
  constructor
  · intro hp
    let : Projective M := M.projective_of_categoryTheory_projective
    constructor <;> intro i hi _
    all_goals
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      exact Ext.subsingleton_of_projective M _ j
  · rintro ⟨hR, hM⟩
    let A := R ⧸ I
    let q := Ideal.Quotient.mk I
    let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr proper
    let : IsLocalRing A := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    let : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
    have mapM : (maximalIdeal R).map q = maximalIdeal A := by
      rw [← maximalIdeal_comap q, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
    have zero : maximalIdeal A ^ 3 = ⊥ := by
      rw [← mapM, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact cube
    exact projective_of_finite_algebra_ext_window A (finite_algebra_local_cover A) b pd 4 3
      (fun X _ h₁ h₂ => (projective_iff_ext_of_maximalIdeal_cube_zero zero X).2 ⟨h₁, h₂⟩)
      M hR hM

/-- A different cube-zero finite-pd quotient at each closed point suffices
for ordinary ARC on a commutative Noetherian ring. -/
theorem commutative_of_locally_finite_pd_quotient_containing_cube
    (H : ∀ p : MaximalSpectrum R, let A := Localization.AtPrime p.asIdeal
      ∃ (I : Ideal A) (b : ℕ), I ≠ ⊤ ∧ maximalIdeal A ^ 3 ≤ I ∧
        HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ I)) b)
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  apply commutative_of_localizations M
  intro p X _ hR hX
  obtain ⟨I, b, proper, cube, pd⟩ := H p
  exact (projective_iff_ext_of_finite_pd_quotient_containing_cube I proper cube b pd X).2
    ⟨fun i hi _ => hR i hi, fun i hi _ => hX i hi⟩

end

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
private theorem MinimalPresentation.length_eq_rank_add_radical {X : ModuleCat.{u} R}
    [Module.Finite R X] [IsArtinian R X] (P : MinimalPresentation X) :
    layerLength R X = P.rank + layerLength R (radicalLayer R X) := by
  classical
  let k := ResidueField R
  let F := Fin P.rank → R
  let g : F →ₗ[R] (Fin P.rank → k) := LinearMap.pi fun i => (maximalIdeal R).mkQ.comp (LinearMap.proj i)
  have onto : Function.Surjective g := by
    intro y
    choose x hx using fun i => (maximalIdeal R).mkQ_surjective (y i)
    exact ⟨x, funext hx⟩
  have kg : g.ker = radicalLayer R F := by
    apply le_antisymm
    · intro v hv
      let b := Pi.basisFun R (Fin P.rank)
      rw [← b.sum_repr v]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem_smul _ (show b i ∈ (⊤ : Submodule R F) from trivial)
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (show g v = 0 from hv) i)
    · apply Submodule.smul_le.mpr
      intro a ha x _
      funext i
      change (maximalIdeal R).mkQ (a * x i) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ ha)
  let f := (radicalLayer R X).mkQ.comp P.cover
  have kf : f.ker = radicalLayer R F := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ,
      Submodule.comap_smul_top_of_surjective _ _ P.onto, sup_eq_left.mpr P.minimal]
  let e := (f.quotKerEquivOfSurjective ((radicalLayer R X).mkQ_surjective.comp P.onto)).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ (kf.trans kg.symm)) ≪≫ₗ g.quotKerEquivOfSurjective onto
  have topLen : Module.length R (X ⧸ radicalLayer R X) = P.rank := by
    let : IsSimpleModule R k := isSimpleModule_iff_isCoatom.mpr
      (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R))
    simpa using e.length_eq
  have sum := Module.length_eq_add_of_exact _ _ (radicalLayer R X).injective_subtype
    (radicalLayer R X).mkQ_surjective (LinearMap.exact_subtype_mkQ _)
  rw [topLen, add_comm] at sum
  rw [layerLength, sum, ENat.toNat_add (by simp) Module.length_ne_top, ENat.toNat_natCast]

private theorem MinimalPresentation.length_exact [IsArtinianRing R] {X : ModuleCat.{u} R}
    [Module.Finite R X] (P : MinimalPresentation X) :
    P.rank * layerLength R R = layerLength R P.syzygy + layerLength R X := by
  have sum := Module.length_eq_add_of_exact _ _ P.cover.ker.injective_subtype P.onto
    (LinearMap.exact_subtype_ker_map P.cover)
  have cast := congrArg ENat.toNat sum
  simpa [ENat.toNat_mul, ENat.toNat_add Module.length_ne_top Module.length_ne_top] using cast

/-- The modules and minimal covers in one chosen resolution, so that ranks at
different degrees always refer to the same resolution. -/
private structure FiniteStage (R : Type u) [CommRing R] where
  obj : ModuleCat.{u} R
  [finite : Module.Finite R obj]

attribute [local instance] FiniteStage.finite

private noncomputable def minimalStage (M : ModuleCat.{u} R) [Module.Finite R M] : ℕ → FiniteStage R
  | 0 => ⟨M⟩
  | n + 1 => ⟨(minimalPresentation (minimalStage M n).obj).syzygy⟩

private noncomputable abbrev stageModule (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :=
  (minimalStage M n).obj

private noncomputable abbrev stageCover (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :=
  minimalPresentation (stageModule M n)

private theorem finiteFreeSyzygy_stage (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    IsFiniteFreeSyzygy M n (stageModule M n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .step ih (stageCover M n).cover (stageCover M n).onto (Iso.refl _)

private theorem rank_radical_recurrence [IsArtinianRing R] (cube : maximalIdeal R ^ 3 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] (t n : ℕ) (ht : 0 < t) (hn : t ≤ n)
    (hR : ∀ i, n + 1 - t < i → i ≤ n + 2 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i, n + 1 - t ≤ i → i ≤ n + 2 - t → Subsingleton (Ext M M i)) :
    (stageCover M (n+1)).rank * (stageCover M t).rank =
      (stageCover M (n+2)).rank * layerLength R (radicalLayer R (stageModule M t)) := by
  let V := stageModule M t
  have short : maximalIdeal R • radicalLayer R V = ⊥ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    exact (stageCover M j).short_syzygy_of_cube_zero cube
  have van (a : ℕ) (ha : n ≤ a) (ha' : a ≤ n+1) : Subsingleton (Ext (stageModule M a) V 1) := by
    apply ((finiteFreeSyzygy_stage M a).ext_source_shift_iff V 0).1
    let i := a + 1 - t
    have deg : a + 1 = i + t := by dsimp [i]; omega
    rw [deg]
    apply (finiteFreeSyzygy_stage M t).subsingleton_ext_of_self_ext
    · exact hM i (by dsimp [i]; omega) (by dsimp [i]; omega)
    · intro k hk hk'
      exact hR k (by dsimp [i] at hk; omega) (by dsimp [i] at hk'; omega)
  have eqn := (stageCover M n).layer_balance (stageCover M (n+1)) (stageCover M (n+2))
    short (van n le_rfl (by omega)) (van (n+1) (by omega) le_rfl)
  have len := (stageCover M t).length_eq_rank_add_radical
  change (stageCover M (n+1)).rank * layerLength R (stageModule M t) =
    ((stageCover M (n+1)).rank + (stageCover M (n+2)).rank) *
      layerLength R (radicalLayer R (stageModule M t)) at eqn
  rw [len, mul_add, add_mul] at eqn
  omega

private theorem stage_rank_pos_of_infinite_pd (M : ModuleCat.{u} R) [Module.Finite R M]
    (infinite : ∀ n, ¬ HasProjectiveDimensionLE M n) (n : ℕ) : 0 < (stageCover M n).rank := by
  have : Nontrivial (stageModule M n) := not_subsingleton_iff_nontrivial.mp fun h => by
    let := h
    have : Module.Projective R (stageModule M n) := inferInstance
    have : Projective (stageModule M n) := (stageModule M n).projective_of_categoryTheory_projective
    exact infinite n (((finiteFreeSyzygy_stage M n).projectiveDimensionLE_shift_iff 0).2
      ((projective_iff_hasProjectiveDimensionLE_zero _).1 this))
  exact (stageCover M n).rank_pos

/-- An integral value of (A+C)²/(AC) forces A=C: after cancellation
each coprime factor divides the square of their sum. -/
private theorem equal_layers_of_integral_ratio {A C L : ℕ} (hA : 0 < A)
    (h : L * A * C = (A + C)^2) : A = C ∧ L = 4 := by
  let g := A.gcd C
  let p := A / g
  let q := C / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left C hA
  have ha : p * g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A C)
  have hc : q * g = C := Nat.div_mul_cancel (Nat.gcd_dvd_right A C)
  have cop : p.Coprime q := Nat.coprime_div_gcd_div_gcd hg
  have reduced : L * p * q = (p + q)^2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hg hg)
    calc
      L * p * q * (g * g) = L * (p * g) * (q * g) := by ring
      _ = (A + C)^2 := by rw [ha, hc, h]
      _ = (p + q)^2 * (g * g) := by rw [← ha, ← hc]; ring
  have p1 : p = 1 := Nat.eq_one_of_dvd_coprimes
    ((Nat.coprime_self_add_right.mpr cop).pow_right 2) dvd_rfl
    (by rw [← reduced]; exact dvd_mul_of_dvd_left (dvd_mul_left p L) q)
  have q1 : q = 1 := Nat.eq_one_of_dvd_coprimes
    ((Nat.coprime_add_self_right.mpr cop.symm).pow_right 2) dvd_rfl
    (by rw [← reduced]; exact dvd_mul_left q _)
  rw [p1, q1] at reduced
  exact ⟨by rw [← ha, ← hc, p1, q1],
    by simpa using reduced⟩

private theorem length_four_of_layer_windows (b r : ℕ → ℕ) (L d : ℕ)
    (pos : ∀ i, 0 < b i)
    (lengths : ∀ j, b j * L = (b j + r j) + (b (j+1) + r (j+1)))
    (early : ∀ t, 0 < t → t ≤ d+3 → b (t+d+1) * b t = b (t+d+2) * r t)
    (late : ∀ t, 0 < t → t ≤ d+2 → b (t+d+2) * b t = b (t+d+3) * r t) :
    b 1 = r 1 ∧ L = 4 := by
  let A := b 1
  let C := r 1
  have prop (t : ℕ) (ht : 1 ≤ t) (bound : t ≤ d+3) : r t * A = b t * C := by
    induction t, ht using Nat.le_induction with
    | base => exact Nat.mul_comm _ _
    | succ t ht ih =>
      have h₁ := late t ht (by omega)
      have h₂ := early (t+1) (by omega) bound
      rw [show t+1+d+1 = t+d+2 by omega, show t+1+d+2 = t+d+3 by omega] at h₂
      have pair : r (t+1) * b t = b (t+1) * r t := by
        apply Nat.eq_of_mul_eq_mul_left (pos (t+d+2))
        calc
          _ = (b (t+d+2) * b t) * r (t+1) := by ring
          _ = (b (t+d+2) * b (t+1)) * r t := by rw [h₁, h₂]; ring
          _ = _ := by ring
      apply Nat.eq_of_mul_eq_mul_right (pos t)
      calc
        _ = (r (t+1) * b t) * A := by ring
        _ = b (t+1) * (r t * A) := by rw [pair]; ring
        _ = _ := by rw [ih (by omega)]; ring
  have scale (t : ℕ) (ht : 1 ≤ t) (bound : t ≤ d+3) : (b t + r t) * A = b t * (A + C) := by
    rw [add_mul, prop t ht bound, mul_add]
  let j := d + 2
  have adj : b j * A = b (j+1) * C := by
    simpa [j, Nat.add_comm 1 d, Nat.add_assoc] using early 1 (by decide) (by omega)
  have ringLen : L * A * C = (A + C)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pos j)
    calc
      b j * (L * A * C) = b j * L * A * C := by ring
      _ = ((b j + b (j+1)) * (A + C)) * C := by
        rw [lengths j, add_mul, scale j (by dsimp [j]; omega) (by dsimp [j]; omega),
          scale (j+1) (by omega) (by dsimp [j]; omega)]
        ring
      _ = (b j * C + b (j+1) * C) * (A + C) := by ring
      _ = b j * (A + C)^2 := by rw [← adj]; ring
  exact equal_layers_of_integral_ratio (pos 1) ringLen

private theorem layers_of_cube_zero_of_ext_window [IsArtinianRing R] (cube : maximalIdeal R ^ 3 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ)
    (hR : ∀ i, d+2 ≤ i → i ≤ 2*d+5 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i, d+1 ≤ i → i ≤ d+3 → Subsingleton (Ext M M i))
    (infinite : ∀ n, ¬ HasProjectiveDimensionLE M n) :
    (stageCover M 1).rank = layerLength R (radicalLayer R (stageModule M 1)) ∧ layerLength R R = 4 := by
  apply length_four_of_layer_windows (fun i => (stageCover M i).rank)
    (fun i => layerLength R (radicalLayer R (stageModule M i))) _ d (stage_rank_pos_of_infinite_pd M infinite)
  · intro i
    have eqn := (stageCover M i).length_exact
    change _ = layerLength R (stageModule M (i+1)) + layerLength R (stageModule M i) at eqn
    rw [(stageCover M (i+1)).length_eq_rank_add_radical, (stageCover M i).length_eq_rank_add_radical,
      add_comm] at eqn
    exact eqn
  · intro t ht bound
    exact rank_radical_recurrence cube M t (t+d) ht (by omega)
      (fun i hi hj => hR i (by omega) (by omega)) (fun i hi hj => hM i (by omega) (by omega))
  · intro t ht bound
    exact rank_radical_recurrence cube M t (t+d+1) ht (by omega)
      (fun i hi hj => hR i (by omega) (by omega)) (fun i hi hj => hM i (by omega) (by omega))

private theorem ranks_of_cube_zero_of_infinite_pd [IsArtinianRing R] (cube : maximalIdeal R ^ 3 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ)
    (hR : ∀ i > d, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > d, Subsingleton (Ext M M i)) (infinite : ∀ n, ¬ HasProjectiveDimensionLE M n) :
    layerLength R R = 4 ∧ ∀ n, d + 1 ≤ n → (stageCover M (n+1)).rank = (stageCover M (n+2)).rank := by
  obtain ⟨equal, four⟩ := layers_of_cube_zero_of_ext_window cube M d
    (fun i hi _ => hR i (by omega)) (fun i hi _ => hM i (by omega)) infinite
  refine ⟨four, fun n hn => Nat.eq_of_mul_eq_mul_right (stage_rank_pos_of_infinite_pd M infinite 1) ?_⟩
  rw [equal]
  exact equal ▸ rank_radical_recurrence cube M 1 n (by decide) (by omega)
    (fun i hi _ => hR i (by omega)) (fun i hi _ => hM i (by omega))

private theorem projective_of_finite_pd_of_cube_zero (cube : maximalIdeal R ^ 3 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] {n : ℕ} (h : HasProjectiveDimensionLE M n) :
    Module.Projective R M := by
  have depth (x : R) (hx : x ∈ maximalIdeal R) : ¬ IsSMulRegular R x := by
    intro reg
    have hz : x^3 = 0 := (show x^3 ∈ (⊥ : Ideal R) from cube ▸ Ideal.pow_mem_pow hx 3)
    have hreg := reg.pow 3
    rw [hz] at hreg
    exact zero_ne_one (hreg (show (0 : R) • 0 = 0 • 1 by simp))
  let := free_of_depth_zero_of_finite_projectiveDimension depth M n h
  infer_instance

/-- If both Ext tails vanish over a cube-zero local ring of length different
from four, three consecutive self-Ext tests suffice together with the indicated
finite range of ring-Ext. In a putative
infinite resolution comparison of the lengths forces the ring to have length four. -/
theorem projective_of_ext_window_of_cube_zero_of_length_ne_four
    (cube : maximalIdeal R ^ 3 = ⊥) (len : Module.length R R ≠ 4)
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ)
    (hR : ∀ i, d+2 ≤ i → i ≤ 2*d+5 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i, d+1 ≤ i → i ≤ d+3 → Subsingleton (Ext M M i)) : Module.Projective R M := by
  let : IsArtinianRing R := (isArtinianRing_iff_isNilpotent_maximalIdeal R).2 ⟨3, cube⟩
  by_contra hn
  have inf (n : ℕ) := mt (projective_of_finite_pd_of_cube_zero cube M (n := n)) hn
  have four := (layers_of_cube_zero_of_ext_window cube M d hR hM inf).2
  apply len
  rw [← ENat.natCast_toNat (Module.length_ne_top (R := R) (M := R))]
  exact congrArg Nat.cast four

private theorem projective_of_repeated_bounded_ranks [Finite R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d start rank : ℕ)
    (same : ∀ j, start ≤ j → (stageCover M j).rank = rank)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > d, Subsingleton (Ext M M i)) : Module.Projective R M := by
  classical
  let idx (i : ℕ) := start + (d + 1) * i
  have covers (i : ℕ) : ∃ f : (Fin rank → R) →ₗ[R] stageModule M (idx i), Function.Surjective f := by
    rw [← same (idx i) (by dsimp [idx]; omega)]
    exact ⟨(stageCover M (idx i)).cover, (stageCover M (idx i)).onto⟩
  choose f onto using covers
  obtain ⟨a, b, hab, eqker⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i => LinearMap.ker (f i)) (fun _ => Set.mem_univ _)
  let e := ((f a).quotKerEquivOfSurjective (onto a)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ eqker ≪≫ₗ (f b).quotKerEquivOfSurjective (onto b)
  have gap : idx a + (d+1) ≤ idx b := by
    have step := Nat.mul_le_mul_left (d+1) (show a + 1 ≤ b from hab)
    dsimp [idx]
    rw [Nat.mul_add_one] at step
    omega
  exact (projective_iff_self_ext_of_repeated_syzygy (finiteFreeSyzygy_stage M (idx a))
    (finiteFreeSyzygy_stage M (idx b)) (by omega) e.toModuleIso (fun i hi _ => hR i hi)).2
      (hM _ (by omega))

/-- For a cube-zero local ring with finite residue field, both Ext tails
already force projectivity, including in length four. The constant ranks
give quotients of one finite free module and hence a repeated kernel. -/
theorem projective_of_ext_tails_of_cube_zero_of_finite_residueField
    [Finite (ResidueField R)] (cube : maximalIdeal R ^ 3 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ)
    (hR : ∀ i > d, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > d, Subsingleton (Ext M M i)) : Module.Projective R M := by
  classical
  let : IsArtinianRing R := (isArtinianRing_iff_isNilpotent_maximalIdeal R).2 ⟨3, cube⟩
  let : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  have quotfin : Finite (R ⧸ (maximalIdeal R)^3) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) 3
  let : Finite R := Finite.of_injective _ ((maximalIdeal R ^ 3).quotEquivOfEqBot cube).symm.injective
  let K := stageModule M d
  let syz := finiteFreeSyzygy_stage M d
  have kR (i : ℕ) (hi : 0 < i) : Subsingleton (Ext K (ModuleCat.of R R) i) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact (syz.ext_source_shift_iff _ n).1 (hR _ (by omega))
  have kM (i : ℕ) (hi : d < i) : Subsingleton (Ext K K i) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    apply (syz.ext_source_shift_iff _ n).1
    rw [Nat.add_comm d (n+1)]
    exact syz.subsingleton_ext_of_self_ext _ (hM _ hi) fun j hj _ => hR j (by omega)
  by_contra hn
  have inf (i : ℕ) (h : HasProjectiveDimensionLE K i) : False :=
    hn (projective_of_finite_pd_of_cube_zero cube M ((syz.projectiveDimensionLE_shift_iff i).2 h))
  have stable := (ranks_of_cube_zero_of_infinite_pd cube K d
    (fun i hi => kR i (by omega)) kM inf).2
  have same : ∀ j ≥ d+2, (stageCover K j).rank = (stageCover K (d+2)).rank := by
    intro j bound
    induction j, bound using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      exact (stable i (by omega)).symm.trans ih
  have := projective_of_repeated_bounded_ranks K d (d+2) _ same kR kM
  have : Projective K := K.projective_of_categoryTheory_projective
  exact inf 0 ((projective_iff_hasProjectiveDimensionLE_zero _).1 this)

/-- The generalized Auslander–Reiten implication follows for cube-zero rings
when the length differs from four or the residue field is finite. -/
theorem generalizedAuslanderReiten_of_cube_zero_of_length_or_residue
    (cube : maximalIdeal R ^ 3 = ⊥) (h : Module.length R R ≠ 4 ∨ Finite (ResidueField R)) :
    SatisfiesGeneralizedAuslanderReiten R := by
  intro M _ d hR hM
  have hp : Module.Projective R M := by
    rcases h with len | fin
    · exact projective_of_ext_window_of_cube_zero_of_length_ne_four cube len M d
        (fun i hi _ => hR i (by omega)) (fun i hi _ => hM i (by omega))
    · exact projective_of_ext_tails_of_cube_zero_of_finite_residueField cube M d hR hM
  let : Projective M := M.projective_of_categoryTheory_projective
  exact CategoryTheory.hasProjectiveDimensionLT_of_ge M 1 (d+1) (by omega)

end

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] FiniteStage.finite

private theorem MinimalPresentation.invertible_lift {X : ModuleCat.{u} R} (P : MinimalPresentation X)
    (t : (Fin P.rank → R) →ₗ[R] (Fin P.rank → R)) (ht : P.cover.comp t = P.cover) :
    Function.Bijective t := by
  apply IsNoetherian.bijective_of_surjective_endomorphism
  apply t.surjective_of_surjective_comp_mkQ (maximalIdeal R)
    (ge_of_eq (ringJacobson_eq_maximalIdeal R))
  intro v
  obtain ⟨x, rfl⟩ := (radicalLayer R (Fin P.rank → R)).mkQ_surjective v
  refine ⟨x, (Submodule.Quotient.eq _).mpr (P.minimal ?_)⟩
  change P.cover (t x - x) = 0
  rw [map_sub, show P.cover (t x) = P.cover x from LinearMap.congr_fun ht x, sub_self]

private theorem MinimalPresentation.kernel_retract {X Y : ModuleCat.{u} R}
    (P : MinimalPresentation X) (r : Retract X Y) {n : ℕ}
    (f : (Fin n → R) →ₗ[R] Y) (hf : Function.Surjective f) :
    Nonempty (Retract P.syzygy (ModuleCat.of R f.ker)) := by
  obtain ⟨i, hi⟩ := Module.projective_lifting_property f (r.i.hom.comp P.cover) hf
  obtain ⟨p, hp⟩ := Module.projective_lifting_property P.cover (r.r.hom.comp f) P.onto
  have ri (v : X) : r.r.hom (r.i.hom v) = v := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) v
  let t := p.comp i
  have ht : P.cover.comp t = P.cover := by
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun hp (i x)).trans
      ((congrArg r.r.hom (LinearMap.congr_fun hi x)).trans (ri _))
  let e := LinearEquiv.ofBijective t (P.invertible_lift t ht)
  have inv (v) : P.cover (e.symm v) = P.cover v := by
    have eqn := LinearMap.congr_fun ht (e.symm v)
    change P.cover (e (e.symm v)) = _ at eqn
    simpa using eqn.symm
  let first : P.cover.ker →ₗ[R] f.ker := (i.comp P.cover.ker.subtype).codRestrict _ fun x => by
    change f (i x.val) = 0
    rw [show f (i x.val) = r.i.hom (P.cover x.val) from LinearMap.congr_fun hi _, x.property, map_zero]
  let back : f.ker →ₗ[R] P.cover.ker := ((e.symm.toLinearMap.comp p).comp f.ker.subtype).codRestrict _ fun x => by
    change P.cover (e.symm (p x.val)) = 0
    rw [inv, show P.cover (p x.val) = r.r.hom (f x.val) from LinearMap.congr_fun hp _, x.property, map_zero]
  refine ⟨⟨ModuleCat.ofHom first, ModuleCat.ofHom back, ?_⟩⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (e.symm_apply_apply x.val)

private theorem retract_minimal_stage {M Y : ModuleCat.{u} R} [Module.Finite R M] {n : ℕ}
    (syz : IsFiniteFreeSyzygy M n Y) : Nonempty (Retract (stageModule M n) Y) := by
  induction syz with
  | zero => exact ⟨Retract.ofIso (Iso.refl _)⟩
  | @step d n Y K prev f hf e ih =>
    obtain ⟨r⟩ := (stageCover M d).kernel_retract ih.some f hf
    exact ⟨r.trans (Retract.ofIso e.symm)⟩

omit [IsNoetherianRing R] in
private theorem short_of_retract {A B : ModuleCat.{u} R} (r : Retract A B)
    (short : maximalIdeal R ^ 2 ≤ Module.annihilator R B) :
    maximalIdeal R • radicalLayer R A = ⊥ := by
  apply le_bot_iff.mp
  change maximalIdeal R • (maximalIdeal R • ⊤) ≤ (⊥ : Submodule R A)
  rw [← mul_smul, ← pow_two]
  apply Submodule.smul_le.mpr
  intro a ha x _
  have inj := (ModuleCat.mono_iff_injective r.i).1 (by infer_instance)
  apply inj
  change r.i.hom (a • x) = r.i.hom 0
  rw [map_smul, map_zero, Module.mem_annihilator.mp (short ha)]

private theorem artinian_of_two_layers (V : ModuleCat.{u} R) [Module.Finite R V]
    (h : maximalIdeal R • radicalLayer R V = ⊥) : IsArtinian R V := by
  let I := maximalIdeal R ^ 2
  let A := R ⧸ I
  have proper : I ≠ ⊤ := (maximalIdeal.isMaximal R).ne_top ∘
    (fun eqn => top_unique (eqn ▸ Ideal.pow_le_self (I := maximalIdeal R) (by decide : 2 ≠ 0)))
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr proper
  let q := Ideal.Quotient.mk I
  let : IsLocalRing A := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have eqmax : (maximalIdeal R).map q = maximalIdeal A := by
    rw [← maximalIdeal_comap q, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  have : IsArtinianRing A := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mpr ⟨2, by
    rw [← eqmax, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]⟩
  have kill : Module.IsTorsionBySet R V I := by
    intro x a
    have hx : a.val • x ∈ I • (⊤ : Submodule R V) := Submodule.smul_mem_smul a.property trivial
    change a.val • x ∈ (maximalIdeal R)^2 • (⊤ : Submodule R V) at hx
    rwa [pow_two, mul_smul, h] at hx
  let _ := kill.module
  have : IsScalarTower R A V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite A V := Module.Finite.of_restrictScalars_finite R A V
  exact isArtinian_of_surjective_algebraMap (R := A) Ideal.Quotient.mk_surjective

/-- A finite test on two distinct syzygies annihilated by the square of the
maximal ideal. They may come from different finite free resolutions. Any
witness at a given degree contains the chosen minimal syzygy as a retract. -/
theorem projective_of_two_short_syzygies {M A B : ModuleCat.{u} R} [Module.Finite R M]
    {a b : ℕ} (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M b B) (gap : a < b)
    (annA : maximalIdeal R ^ 2 ≤ Module.annihilator R A)
    (annB : maximalIdeal R ^ 2 ≤ Module.annihilator R B)
    (hR : ∀ i, 0 < i → i ≤ b+2 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i, (i = 1 ∨ i = 2 ∨ (b-a ≤ i ∧ i ≤ b-a+2)) → Subsingleton (Ext M M i)) :
    Module.Projective R M := by
  classical
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  let X := stageModule M a
  let Y := stageModule M (j+1)
  have hx := short_of_retract (retract_minimal_stage hA).some annA
  have hy := short_of_retract (retract_minimal_stage hB).some annB
  let : IsArtinian R X := artinian_of_two_layers X hx
  let : IsArtinian R Y := artinian_of_two_layers Y hy
  by_contra hn
  have nz (n : ℕ) (bound : n ≤ j+2) : Nontrivial (stageModule M n) := by
    apply not_subsingleton_iff_nontrivial.mp
    intro zero
    have : Module.Projective R (stageModule M n) := inferInstance
    have : Projective (stageModule M n) := (stageModule M n).projective_of_categoryTheory_projective
    have hd := ((finiteFreeSyzygy_stage M n).projectiveDimensionLE_shift_iff 0).2
      ((projective_iff_hasProjectiveDimensionLE_zero _).1 this)
    exact hn ((projective_iff_ext_vanishing_of_projectiveDimensionLE M n hd).2
      fun i hi hi' => hR i hi (by omega))
  have van (n t : ℕ) (ht : t ≤ n) (bound : n ≤ j+2)
      (degrees : n+1-t = 1 ∨ n+1-t = 2 ∨ (j+1-a ≤ n+1-t ∧ n+1-t ≤ j+1-a+2)) :
      Subsingleton (Ext (stageModule M n) (stageModule M t) 1) := by
    apply ((finiteFreeSyzygy_stage M n).ext_source_shift_iff _ 0).1
    rw [show n + (0+1) = (n+1-t) + t by omega]
    exact (finiteFreeSyzygy_stage M t).subsingleton_ext_of_self_ext _ (hM _ degrees)
      fun k hk bound' => hR k (by omega) (by omega)
  let P := stageCover M j
  let Q := stageCover M (j+1)
  let T := stageCover M (j+2)
  let U := stageCover M (j+3)
  have eq₁ := P.layer_balance Q T hx (van j a (by omega) (by omega) (by omega))
    (van (j+1) a (by omega) (by omega) (by omega))
  have eq₂ := Q.layer_balance T U hx (van (j+1) a (by omega) (by omega) (by omega))
    (van (j+2) a (by omega) (by omega) (by omega))
  have yy := van (j+1) (j+1) le_rfl (by omega) (by omega)
  have eq₃ := Q.layer_balance T U hy yy (van (j+2) (j+1) (by omega) (by omega) (by omega))
  have : Nontrivial X := nz a (by omega)
  have : Nontrivial Y := nz (j+1) (by omega)
  have : Nontrivial (stageModule M (j+2)) := nz (j+2) le_rfl
  have hl : 0 < layerLength R X := ENat.toNat_pos Module.length_pos.ne' Module.length_ne_top
  exact (Q.strict_self_balance T hy yy).ne'
    (short_layer_arithmetic Q.rank_pos T.rank_pos hl eq₁ eq₂ eq₃)

/-- In any local counterexample, at most one syzygy order can have a
representative killed by the square of the maximal ideal. -/
theorem unique_short_syzygy_order_of_counterexample {M A B : ModuleCat.{u} R} [Module.Finite R M]
    {a b : ℕ} (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M b B)
    (annA : maximalIdeal R ^ 2 ≤ Module.annihilator R A)
    (annB : maximalIdeal R ^ 2 ≤ Module.annihilator R B) (hn : ¬ Module.Projective R M)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) : a = b := by
  rcases lt_trichotomy a b with lt | eq | gt
  · exact (hn (projective_of_two_short_syzygies hA hB lt annA annB
      (fun i hi _ => hR i hi) (fun i hi => hM i (by omega)))).elim
  · exact eq
  · exact (hn (projective_of_two_short_syzygies hB hA gt annB annA
      (fun i hi _ => hR i hi) (fun i hi => hM i (by omega)))).elim

end


section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] FiniteStage.finite

omit [IsNoetherianRing R] in
private theorem short_iff_annihilator (V : ModuleCat.{u} R) :
    maximalIdeal R • radicalLayer R V = ⊥ ↔ maximalIdeal R ^ 2 ≤ Module.annihilator R V := by
  change maximalIdeal R • (maximalIdeal R • ⊤) = ⊥ ↔ _
  rw [← mul_smul, ← pow_two, ← le_bot_iff, Submodule.smul_le]
  exact ⟨fun h a ha => Module.mem_annihilator.mpr fun x => h a ha x trivial,
    fun h a ha x _ => Module.mem_annihilator.mp (h ha) x⟩

omit [IsNoetherianRing R] in
private theorem residue_power_iso (V : ModuleCat.{u} R) [Module.Finite R V]
    (kill : Module.IsTorsionBySet R V (maximalIdeal R)) :
    Nonempty (V ≅ ModuleCat.of R (Fin (layerLength R V) → ResidueField R)) := by
  classical
  let k := ResidueField R
  let : Module k V := kill.module
  let : IsScalarTower R k V := kill.isScalarTower
  let : Module.Finite k V := Module.Finite.of_restrictScalars_finite R k V
  have len : layerLength R V = Module.finrank k V := by
    unfold layerLength
    rw [Module.length_eq_of_surjective (R := k) (IsLocalRing.residue_surjective (R := R)),
      Module.length_eq_finrank, ENat.toNat_natCast]
  rw [len]
  exact ⟨((Module.finBasis k V).equivFun.restrictScalars R).toModuleIso⟩

omit [IsNoetherianRing R] in
private theorem ext_length_from_residue_layers (V X : ModuleCat.{u} R) [Module.Finite R V]
    (kill : Module.IsTorsionBySet R V (maximalIdeal R)) (n : ℕ) :
    layerLength R (Ext V X n) = layerLength R V * layerLength R (Ext (ModuleCat.of R (ResidueField R)) X n) := by
  classical
  let k := ModuleCat.of R (ResidueField R)
  let Y (_ : Fin (layerLength R V)) := k
  obtain ⟨iso⟩ := residue_power_iso V kill
  let e := iso ≪≫ (ModuleCat.biproductIsoPi Y).symm
  let F := linearExtFunctor R (ModuleCat.{u} R) n ⋙ (evaluation _ _).obj X
  let E := (F.mapIso e.symm.op).toLinearEquiv
  let D : Ext (biproduct Y) X n ≃ₗ[R] (Fin (layerLength R V) → Ext k X n) :=
    { Ext.biproductAddEquiv (biproduct.isBilimit Y) X n with
      map_smul' := fun r z => funext fun i => Ext.comp_smul _ _ (zero_add n) _ }
  have eqn := (E.trans D).length_eq
  exact (congrArg ENat.toNat eqn).trans (by simp [ENat.toNat_mul, k, layerLength])

omit [IsNoetherianRing R] in
private theorem top_killed (V : ModuleCat.{u} R) :
    Module.IsTorsionBySet R (V ⧸ radicalLayer R V) (maximalIdeal R) := by
  intro x a
  obtain ⟨y, rfl⟩ := (radicalLayer R V).mkQ_surjective x
  rw [← map_smul]
  exact Submodule.Quotient.mk_eq_zero _ |>.2 (Submodule.smul_mem_smul a.property trivial)

omit [IsNoetherianRing R] in
private theorem radical_killed {V : ModuleCat.{u} R} (h : maximalIdeal R • radicalLayer R V = ⊥) :
    Module.IsTorsionBySet R (radicalLayer R V) (maximalIdeal R) := by
  intro x a
  apply Subtype.ext
  exact (show a.val • x.val ∈ (⊥ : Submodule R V) from h ▸ Submodule.smul_mem_smul a.property x.property)

private theorem short_bass_recurrence (M X : ModuleCat.{u} R) [Module.Finite R M]
    (short : maximalIdeal R • radicalLayer R M = ⊥) (n : ℕ)
    (h₀ : Subsingleton (Ext M X n)) (h₁ : Subsingleton (Ext M X (n+1))) :
    layerLength R (radicalLayer R M) * layerLength R (Ext (ModuleCat.of R (ResidueField R)) X n) =
    layerLength R (M ⧸ radicalLayer R M) * layerLength R (Ext (ModuleCat.of R (ResidueField R)) X (n+1)) := by
  let N := radicalLayer R M
  let T := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective
  let f := hT.extClass.precompOfLinear R X (Nat.add_comm 1 n)
  have bij : Function.Bijective f := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro z hz
      obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT X z (Nat.add_comm 1 n) hz
      rw [@Subsingleton.elim _ h₀ v 0, Ext.comp_zero]
    · intro z
      exact Ext.contravariant_sequence_exact₃ hT X z (@Subsingleton.elim _ h₁ _ _) (Nat.add_comm 1 n)
  have eqn := congrArg ENat.toNat (LinearEquiv.ofBijective f bij).length_eq
  change layerLength R (Ext (ModuleCat.of R N) X n) =
    layerLength R (Ext (ModuleCat.of R (M ⧸ N)) X (n+1)) at eqn
  rwa [ext_length_from_residue_layers (ModuleCat.of R N) X (radical_killed short),
    ext_length_from_residue_layers (ModuleCat.of R (M ⧸ N)) X (top_killed M)] at eqn



private theorem ext_one_short_source_of_first_bass_vanishing (A M : ModuleCat.{u} R) [Module.Finite R A]
    (shortA : maximalIdeal R • radicalLayer R A = ⊥)
    (hk : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) M 1)) : Subsingleton (Ext A M 1) := by
  let N := radicalLayer R A
  let T := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective
  let k := ModuleCat.of R (ResidueField R)
  have killk : Module.IsTorsionBySet R k (maximalIdeal R) := fun x a => by
    change residue R a.val * x = 0
    rw [(residue_eq_zero_iff _).2 a.property, zero_mul]
  have zero (V : ModuleCat.{u} R) [Module.Finite R V] (hV : Module.IsTorsionBySet R V (maximalIdeal R)) :
      Subsingleton (Ext V M 1) :=
    subsingleton_ext_of_source_summandsOfFiniteSums M (summands_of_residue_modules k V killk hV) 1 hk
  let h₁ := zero (ModuleCat.of R N) (radical_killed shortA)
  let h₃ := zero (ModuleCat.of R (A ⧸ N)) (top_killed A)
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₂ hT M z (@Subsingleton.elim _ h₁ _ _)
  rw [@Subsingleton.elim _ h₃ v 0, Ext.comp_zero]

private theorem square_zero_of_first_bass_vanishing (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    (short : maximalIdeal R ^ 2 ≤ Module.annihilator R M)
    (hk : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) M 1)) : maximalIdeal R ^ 2 = ⊥ := by
  let I := maximalIdeal R ^ 2
  let A := ModuleCat.of R (R ⧸ I)
  have shortA : maximalIdeal R • radicalLayer R A = ⊥ := (short_iff_annihilator A).2 (by
    intro a ha
    exact Module.mem_annihilator.mpr fun x => by
      change (Ideal.Quotient.mk I a) * x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul])
  have hA := ext_one_short_source_of_first_bass_vanishing A M shortA hk
  let U := ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero
  have hU := ModuleCat.shortComplex_shortExact U (LinearMap.exact_subtype_mkQ I) I.injective_subtype I.mkQ_surjective
  have allzero : Subsingleton (I →ₗ[R] M) := by
    apply subsingleton_of_forall_eq 0
    intro f
    obtain ⟨g, eqn⟩ := (ext_one_iff_extend M hU).1 hA (ModuleCat.ofHom f)
    apply LinearMap.ext
    intro x
    change f x = 0
    calc
      _ = g.hom x.val := (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp eqn) x).symm
      _ = x.val • g.hom 1 := by simpa only [smul_eq_mul, mul_one] using g.hom.map_smul x.val 1
      _ = 0 := Module.mem_annihilator.mp (short x.property) _
  obtain ⟨a, ha, reg⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp allzero
  have unit : IsUnit a := by
    by_contra h
    have hmem : a ∈ maximalIdeal R := h
    have hsq := Module.mem_annihilator.mp (short (Ideal.pow_mem_pow hmem 2))
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    apply hv
    exact (reg.pow 2) ((hsq v).trans (smul_zero _).symm)
  exact Submodule.subsingleton_iff_eq_bot.mp
    (Module.annihilator_eq_top_iff.mp ((Module.annihilator R I).eq_top_of_isUnit_mem ha unit))

private theorem projective_of_balanced_over_square_zero (square : maximalIdeal R ^ 2 = ⊥)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    (balanced : layerLength R M = 2 * layerLength R (radicalLayer R M))
    (hM : Subsingleton (Ext M M 1)) : Module.Projective R M := by
  let : IsArtinianRing R := (isArtinianRing_iff_isNilpotent_maximalIdeal R).2 ⟨2, square⟩
  let P := minimalPresentation M
  let Q := minimalPresentation P.syzygy
  have short : maximalIdeal R • radicalLayer R M = ⊥ := (short_iff_annihilator M).2 (square ▸ bot_le)
  have radker : radicalLayer R P.syzygy = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.smul_le.mpr
    intro a ha x _
    apply Subtype.ext
    have hx : a • x.val ∈ maximalIdeal R • radicalLayer R (Fin P.rank → R) :=
      Submodule.smul_mem_smul ha (P.minimal x.property)
    change a • x.val ∈ maximalIdeal R • (maximalIdeal R • ⊤) at hx
    rwa [← mul_smul, ← pow_two, square, Submodule.bot_smul] at hx
  have kerLen : layerLength R P.syzygy = Q.rank := by
    rw [Q.length_eq_rank_add_radical, radker]
    simp [layerLength]
  have len := P.length_eq_rank_add_radical
  have aeq : layerLength R (radicalLayer R M) = P.rank := by omega
  have strict := P.strict_self_balance Q short hM
  rw [aeq, balanced, aeq] at strict
  have less : Q.rank < P.rank := by
    by_contra! no
    nlinarith only [strict, Nat.mul_le_mul_right P.rank no]
  have exactLen := P.length_exact
  rw [kerLen, balanced, aeq] at exactLen
  have bound : layerLength R R ≤ 2 := by
    by_contra! big
    nlinarith only [exactLen, less, Nat.mul_le_mul_left P.rank (show 3 ≤ layerLength R R from big)]
  have zero : Q.rank = 0 := by
    nlinarith only [exactLen, Nat.mul_le_mul_left P.rank bound]
  have subs : Subsingleton P.syzygy := by
    cases subsingleton_or_nontrivial P.syzygy with
    | inl h => exact h
    | inr h => have := Q.rank_pos; omega
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective P.cover
    ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp subs), P.onto⟩)


private theorem first_betti_eq_relation_rank (M : ModuleCat.{u} R) [Module.Finite R M] :
    layerLength R (Ext M (ModuleCat.of R (ResidueField R)) 1) = (stageCover M 1).rank := by
  let k := ModuleCat.of R (ResidueField R)
  let P := stageCover M 0
  let Q := stageCover M 1
  have rk : radicalLayer R k = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.smul_le.mpr
    intro a ha x _
    change residue R a * x = 0
    rw [(residue_eq_zero_iff _).2 ha, zero_mul]
  have zero_on_kernel {V : ModuleCat.{u} R} (C : MinimalPresentation V)
      (f : (Fin C.rank → R) →ₗ[R] k) (x : C.cover.ker) : f x.val = 0 := by
    have h : f x.val ∈ radicalLayer R k :=
      Submodule.smul_top_le_comap_smul_top (maximalIdeal R) f (C.minimal x.property)
    rwa [rk] at h
  have hom : Function.Bijective (LinearMap.lcomp R k Q.cover) := by
    refine ⟨LinearMap.lcomp_injective_of_surjective _ Q.onto, fun g => ?_⟩
    have kills : Q.cover.ker ≤ g.ker := fun x hx => zero_on_kernel Q g ⟨x, hx⟩
    refine ⟨Q.cover.liftOfSurjective Q.onto ⟨g, kills⟩, LinearMap.ext fun x => ?_⟩
    exact LinearMap.equivOfSurjective_apply Q.onto kills
  let T := LinearMap.shortExact_shortComplexKer P.onto
  let f := T.extClass.precompOfLinear R k (add_zero 1)
  have bij : Function.Bijective f := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro z hz
      obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ T k z (add_zero 1) hz
      obtain ⟨v', rfl⟩ := (Ext.mk₀_bijective _ _).surjective v
      rw [Ext.mk₀_comp_mk₀]
      have hz' : ModuleCat.ofHom P.cover.ker.subtype ≫ v' = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun x => zero_on_kernel P v'.hom x)
      rw [hz', Ext.mk₀_zero]
    · intro z
      exact Ext.contravariant_sequence_exact₃ T k z (Ext.eq_zero_of_projective _) (add_zero 1)
  let e : Ext P.syzygy k 0 ≃ₗ[R] (P.syzygy →ₗ[R] k) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  let total := (LinearEquiv.ofBijective f bij).symm.trans (e.trans (LinearEquiv.ofBijective _ hom))
  have : IsSimpleModule R (ResidueField R) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R))
  calc
    _ = layerLength R ((Fin Q.rank → R) →ₗ[R] k) := congrArg ENat.toNat total.length_eq
    _ = Q.rank := by rw [Q.freeHom_length k]; simp [layerLength, k]

private theorem projective_of_balanced_short_module (M : ModuleCat.{u} R) [Module.Finite R M]
    [Nontrivial M] (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M)
    (balanced : layerLength R M = 2 * layerLength R (radicalLayer R M))
    (rigid : Subsingleton (Ext M M 1)) : Module.Projective R M := by
  classical
  let I := maximalIdeal R ^ 2
  let A := R ⧸ I
  let q := Ideal.Quotient.mk I
  have proper : I ≠ ⊤ := (maximalIdeal.isMaximal R).ne_top ∘
    (fun eqn => top_unique (eqn ▸ Ideal.pow_le_self (I := maximalIdeal R) (by decide : 2 ≠ 0)))
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr proper
  let : IsLocalRing A := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have mapM : (maximalIdeal R).map q = maximalIdeal A := by
    rw [← maximalIdeal_comap q, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  have square : maximalIdeal A ^ 2 = ⊥ := by
    rw [← mapM, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  have kill : Module.IsTorsionBySet R M I := fun x a => Module.mem_annihilator.mp (ann a.property) x
  let _ := kill.module
  let : IsScalarTower R A M := kill.isScalarTower
  let : Module.Finite A M := Module.Finite.of_restrictScalars_finite R A M
  let X := ModuleCat.of A M
  let F := ModuleCat.restrictScalars q
  have rigidX : Subsingleton (Ext X X 1) := by
    let : Subsingleton (Ext (F.obj X) (F.obj X) 1) := rigid
    exact (restrictScalars_injective_ext_one q Ideal.Quotient.mk_surjective X X).subsingleton
  have rad_eq : (radicalLayer A M).restrictScalars R = radicalLayer R M := by
    change (maximalIdeal A • (⊤ : Submodule A M)).restrictScalars R = _
    rw [← mapM]
    exact Ideal.smul_restrictScalars (maximalIdeal R) (⊤ : Submodule A M)
  let N := radicalLayer A M
  have radlen : layerLength A N = layerLength R (radicalLayer R M) := by
    have e := LinearEquiv.ofEq (N.restrictScalars R) (radicalLayer R M) rad_eq
    have len := Module.length_eq_of_surjective (R := A) (M := N) (Ideal.Quotient.mk_surjective (I := I))
    exact congrArg ENat.toNat (len.symm.trans e.length_eq)
  have total := Module.length_eq_of_surjective (R := A) (M := M) (Ideal.Quotient.mk_surjective (I := I))
  have px := projective_of_balanced_over_square_zero square X
    (show layerLength A M = 2 * layerLength A N by rw [radlen, ← balanced]; exact congrArg ENat.toNat total.symm) rigidX
  let : Module.Projective A M := px
  let : Module.Free A M := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis A M
  let i : Fin (Module.finrank A M) := ⟨0, (Module.finrank_pos_iff_of_free A M).mpr inferInstance⟩
  let r : Retract (ModuleCat.of R A) M :=
    ⟨ModuleCat.ofHom ((LinearMap.toSpanSingleton A M (b i)).restrictScalars R),
      ModuleCat.ofHom ((b.coord i).restrictScalars R), ModuleCat.hom_ext (LinearMap.ext fun z => by
        change b.coord i (z • b i) = z
        simp [Module.Basis.coord_apply])⟩
  let : IsArtinianRing A := (isArtinianRing_iff_isNilpotent_maximalIdeal A).2 ⟨2, square⟩
  let : IsArtinian R A := isArtinian_of_surjective_algebraMap (R := A) (M := A) Ideal.Quotient.mk_surjective
  let : Module.Projective R A := projective_artinian_quotient_of_ext_one I (subsingleton_self_ext_of_retract r 1 rigid)
  exact Module.Projective.trans R A M

private theorem length_top_of_minimal_cover (M : ModuleCat.{u} R) [Module.Finite R M] [IsArtinian R M] :
    layerLength R (M ⧸ radicalLayer R M) = (minimalPresentation M).rank := by
  let N := radicalLayer R M
  have eqn := Module.length_eq_add_of_exact _ _ N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
  have h : layerLength R M = layerLength R N + layerLength R (M ⧸ N) :=
    (congrArg ENat.toNat eqn).trans (ENat.toNat_add Module.length_ne_top Module.length_ne_top)
  have len := (minimalPresentation M).length_eq_rank_add_radical
  change layerLength R M = _ + layerLength R N at len
  change layerLength R (M ⧸ N) = _
  omega

private theorem first_bass_layer_bound (M : ModuleCat.{u} R) [Module.Finite R M]
    (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M) (hn : ¬ Module.Projective R M)
    (rigid : Subsingleton (Ext M M 1)) :
    layerLength R (M ⧸ radicalLayer R M) * layerLength R (Ext (ModuleCat.of R (ResidueField R)) M 1) ≤
      layerLength R (radicalLayer R M) * layerLength R (radicalLayer R M) := by
  let k := ModuleCat.of R (ResidueField R)
  let N := radicalLayer R M
  have short := (short_iff_annihilator M).2 ann
  let : IsArtinian R M := artinian_of_two_layers M short
  have soc := socle_eq_radical_of_rigid_of_maximalIdeal_sq_kills M
    (fun x a => Module.mem_annihilator.mp (ann a.property) x) hn rigid
  let ev : (k →ₗ[R] M) →ₗ[R] N :=
    { toFun := fun g => ⟨g (1 : ResidueField R), by
        change _ ∈ maximalIdeal R • (⊤ : Submodule R M)
        rw [← soc]
        apply (Submodule.mem_torsionBySet_iff _ _).2
        intro a
        rw [← g.map_smul]
        change g (residue R a.val * 1) = 0
        rw [(residue_eq_zero_iff _).2 a.property, zero_mul, map_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := by
    intro f g eqn
    have one : f (1 : ResidueField R) = g 1 := congrArg Subtype.val eqn
    apply LinearMap.ext
    intro x
    obtain ⟨r, hr⟩ := (residue_surjective (R := R)) (x : ResidueField R)
    have hx : x = r • (1 : ResidueField R) := hr.symm.trans (mul_one _).symm
    rw [hx, f.map_smul, g.map_smul, one]
  let e : Ext k M 0 ≃ₗ[R] (k →ₗ[R] M) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  have zero_le : layerLength R (Ext k M 0) ≤ layerLength R N := ENat.toNat_le_toNat
    (Module.length_le_of_injective (ev.comp e.toLinearMap) (inj.comp e.injective)) Module.length_ne_top
  let T := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective
  let f := hT.extClass.precompOfLinear R M (add_zero 1)
  have onto : Function.Surjective f := fun z =>
    Ext.contravariant_sequence_exact₃ hT M z (@Subsingleton.elim _ rigid _ _) (add_zero 1)
  let g : Ext (ModuleCat.of R N) M 0 ≃ₗ[R] (N →ₗ[R] M) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  let := hom_artinian_of_finite_source (ModuleCat.of R N) M
  have finite : Module.length R (Ext (ModuleCat.of R N) M 0) ≠ ⊤ := by
    rw [g.length_eq]
    exact Module.length_ne_top
  have h : layerLength R (Ext (ModuleCat.of R (M ⧸ N)) M 1) ≤ layerLength R (Ext (ModuleCat.of R N) M 0) :=
    ENat.toNat_le_toNat (Module.length_le_of_surjective f onto) finite
  rw [ext_length_from_residue_layers (ModuleCat.of R (M ⧸ N)) M (top_killed M),
    ext_length_from_residue_layers (ModuleCat.of R N) M (radical_killed short)] at h
  exact h.trans (Nat.mul_le_mul_left _ zero_le)

/-- Necessary first-degree inequalities for a nonprojective rigid short
module. They constrain both its first Betti number and its first Bass number
even when higher self-Ext groups do not vanish. -/
theorem first_betti_bass_bounds_of_short_ext_one
    (M : ModuleCat.{u} R) [Module.Finite R M] (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M)
    (hn : ¬ Module.Projective R M) (rigid : Subsingleton (Ext M M 1)) :
    let a := (Module.length R (M ⧸ (maximalIdeal R • (⊤ : Submodule R M)))).toNat
    let c := (Module.length R ↥(maximalIdeal R • (⊤ : Submodule R M) : Submodule R M)).toNat
    let k := ModuleCat.of R (ResidueField R)
    (Module.length R (Ext M k 1)).toNat * c < a * a ∧
      a * (Module.length R (Ext k M 1)).toNat ≤ c * c := by
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp fun _ => hn inferInstance
  have short := (short_iff_annihilator M).2 ann
  let : IsArtinian R M := artinian_of_two_layers M short
  constructor
  · let P := minimalPresentation M
    let Q := stageCover M 1
    have strict := P.strict_self_balance Q short rigid
    rw [P.length_eq_rank_add_radical (R := R), add_mul, mul_add] at strict
    change layerLength R (Ext M (ModuleCat.of R (ResidueField R)) 1) * layerLength R (radicalLayer R M) <
      layerLength R (M ⧸ radicalLayer R M) * layerLength R (M ⧸ radicalLayer R M)
    rw [first_betti_eq_relation_rank M, length_top_of_minimal_cover M]
    change Q.rank * layerLength R (radicalLayer R M) < P.rank * P.rank
    omega
  · exact first_bass_layer_bound M ann hn rigid

private theorem two_pow_le_of_decreasing_ratio (b : ℕ → ℕ) {a c t : ℕ}
    (hb : 0 < b 0) (ha : 0 < a) (lt : a < c)
    (step : ∀ n, n < t → b n * a = b (n+1) * c) : 2 ^ t ≤ b 0 := by
  obtain ⟨g, p, q, hg, cop, eq₁, eq₂⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left c ha)
  have hp : 0 < p := by by_contra! h; rw [show p = 0 by omega, zero_mul] at eq₁; omega
  have hpq : p < q := Nat.lt_of_mul_lt_mul_right (eq₁ ▸ eq₂ ▸ lt)
  have ratio (n : ℕ) (hn : n < t) : b n * p = b (n+1) * q := by
    apply Nat.eq_of_mul_eq_mul_right hg
    simpa only [mul_assoc, ← eq₁, ← eq₂] using (step n hn)
  have powrec (n : ℕ) (hn : n ≤ t) : b 0 * p ^ n = b n * q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = (b 0 * p ^ n) * p := by rw [pow_succ, mul_assoc]
        _ = (b n * p) * q ^ n := by rw [ih (by omega)]; ac_rfl
        _ = b (n+1) * q ^ (n+1) := by rw [ratio n (by omega), pow_succ]; ac_rfl
  have dv : q ^ t ∣ b 0 * p ^ t := ⟨b t, (powrec t le_rfl).trans (mul_comm _ _)⟩
  have div := (cop.symm.pow t t).dvd_of_dvd_mul_right dv
  exact (Nat.pow_le_pow_left (show 2 ≤ q by omega) t).trans (Nat.le_of_dvd hb div)

/-- Writing `a` and `c` for the lengths of the top and radical, the positive
Betti and Bass numbers follow reciprocal ratios when consecutive self-Ext
groups vanish. If the two lengths differ, one sequence has a reduced
denominator of at least two. Its `t`-th power divides the initial rank.
The strict rank bounds below exclude this when the window is long enough. -/
private theorem short_rigidity_alternatives
    (M : ModuleCat.{u} R) [Module.Finite R M] (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M)
    (t : ℕ) (cutoff : (min (Module.length R (M ⧸ (maximalIdeal R • (⊤ : Submodule R M)))).toNat
      (Module.length R ↥(maximalIdeal R • (⊤ : Submodule R M) : Submodule R M)).toNat) ≤ 2 ^ t ∨
      max (Module.length R (Ext M (ModuleCat.of R (ResidueField R)) 1)).toNat
        (Module.length R (Ext (ModuleCat.of R (ResidueField R)) M 1)).toNat < 2 ^ t)
    (hM : ∀ i, 0 < i → i ≤ t+1 → Subsingleton (Ext M M i)) :
    Module.Projective R M ∨ (maximalIdeal R ^ 2 = ⊥ ∧ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) M 1)) := by
  rcases subsingleton_or_nontrivial M with h | h
  · exact Or.inl inferInstance
  let k := ModuleCat.of R (ResidueField R)
  by_cases hz : Subsingleton (Ext k M 1)
  · exact Or.inr ⟨square_zero_of_first_bass_vanishing M ann hz, hz⟩
  left
  by_contra hn
  let P := minimalPresentation M
  let c := layerLength R (radicalLayer R M)
  let b (n : ℕ) := (stageCover M (n+1)).rank
  let u (n : ℕ) := layerLength R (Ext k M (n+1))
  have short := (short_iff_annihilator M).2 ann
  let : IsArtinian R M := artinian_of_two_layers M short
  have len : layerLength R M = P.rank + c := P.length_eq_rank_add_radical
  have hnK : Nontrivial P.syzygy := not_subsingleton_iff_nontrivial.mp fun h => hn
    (Module.Projective.of_equiv' (LinearEquiv.ofBijective P.cover
      ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp h), P.onto⟩))
  have : Nontrivial (stageModule M 1) := hnK
  have bp : 0 < b 0 := (stageCover M 1).rank_pos
  have size : min P.rank c ≤ 2 ^ t ∨ max (b 0) (u 0) < 2 ^ t := by
    change min (layerLength R (M ⧸ radicalLayer R M)) c ≤ 2 ^ t ∨
      max (layerLength R (Ext M k 1)) (u 0) < 2 ^ t at cutoff
    rw [length_top_of_minimal_cover M, first_betti_eq_relation_rank M] at cutoff
    exact cutoff
  have rigid := hM 1 (by decide) (by omega)
  have nonzero : Nontrivial (Ext k M 1) := not_subsingleton_iff_nontrivial.mp hz
  have ub : 0 < u 0 := by
    let V := ModuleCat.of R (Ext k M 1)
    have killed : maximalIdeal R ^ 2 ≤ Module.annihilator R V := by
      intro a ha
      apply Module.mem_annihilator.mpr
      intro z
      have eqn : a • 𝟙 M = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => Module.mem_annihilator.mp (ann ha) x)
      change a • (z : Ext k M 1) = 0
      rw [Ext.smul_eq_comp_mk₀, eqn, Ext.mk₀_zero, Ext.comp_zero]
    let : IsArtinian R V := artinian_of_two_layers V ((short_iff_annihilator V).2 killed)
    exact ENat.toNat_pos Module.length_pos.ne' Module.length_ne_top
  obtain ⟨betti, bass⟩ := first_betti_bass_bounds_of_short_ext_one M ann hn rigid
  change layerLength R (Ext M k 1) * c < layerLength R (M ⧸ radicalLayer R M) * layerLength R (M ⧸ radicalLayer R M) at betti
  change layerLength R (M ⧸ radicalLayer R M) * u 0 ≤ c * c at bass
  rw [first_betti_eq_relation_rank M, length_top_of_minimal_cover M] at betti
  rw [length_top_of_minimal_cover M] at bass
  change b 0 * c < P.rank * P.rank at betti
  change P.rank * u 0 ≤ c * c at bass
  have le : c ≤ P.rank := by
    by_contra! bad
    have low : b 0 < P.rank := by
      by_contra! no
      have := Nat.mul_le_mul no bad.le
      omega
    have bound : b 0 < 2 ^ t := by omega
    apply bound.not_ge (two_pow_le_of_decreasing_ratio b bp P.rank_pos bad ?_)
    intro n bound
    have van (j : ℕ) (hj : j ≤ n+1) := ((finiteFreeSyzygy_stage M j).ext_source_shift_iff M 0).1
      (hM _ (by omega) (by omega))
    have eqn := (stageCover M n).layer_balance (stageCover M (n+1)) (stageCover M (n+2)) short
      (van n (by omega)) (van (n+1) le_rfl)
    change b n * layerLength R M = (b n + b (n+1)) * c at eqn
    rw [len, mul_add, add_mul] at eqn
    omega
  have ge : P.rank ≤ c := by
    by_contra! bad
    have small : u 0 < c := by
      by_contra! no
      exact (Nat.mul_lt_mul_of_pos_right bad ub).not_ge ((Nat.mul_le_mul_left c no).trans' bass)
    have cp : 0 < c := by omega
    have cap : u 0 < 2 ^ t := by omega
    apply cap.not_ge (two_pow_le_of_decreasing_ratio u ub cp bad ?_)
    intro n h
    have eqn := short_bass_recurrence M M short (n+1) (hM _ (by omega) (by omega))
      (hM _ (by omega) (by omega))
    rw [length_top_of_minimal_cover M] at eqn
    simpa only [Nat.mul_comm] using eqn
  exact hn (projective_of_balanced_short_module M ann (by omega) rigid)

/-- For a nonprojective module of Loewy length at most two, a finite block of
self-Ext vanishings forces the ambient maximal ideal to square to zero and
the first Bass group to vanish. The cutoff uses the first Betti and Bass
numbers (lengths of the two first Ext groups with the residue field).
Compare Huneke–Şega–Vraciu, Theorem 4.2, for an Artinian ambient ring. -/
theorem projective_or_square_zero_of_short_self_ext_window
    (M : ModuleCat.{u} R) [Module.Finite R M] (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M)
    (hM : ∀ i, 0 < i → i ≤ 1 + max
      (Module.length R (Ext M (ModuleCat.of R (ResidueField R)) 1)).toNat
      (Module.length R (Ext (ModuleCat.of R (ResidueField R)) M 1)).toNat → Subsingleton (Ext M M i)) :
    Module.Projective R M ∨ (maximalIdeal R ^ 2 = ⊥ ∧ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) M 1)) := by
  let t := max (Module.length R (Ext M (ModuleCat.of R (ResidueField R)) 1)).toNat
    (Module.length R (Ext (ModuleCat.of R (ResidueField R)) M 1)).toNat
  apply short_rigidity_alternatives M ann t (Or.inr Nat.lt_two_pow_self)
  intro i hi bound
  exact hM i hi (by simpa only [Nat.add_comm 1] using bound)

/-- A finite test for a short module over any Noetherian local ring. Against
the ring only degrees one and two are required. -/
theorem projective_of_short_module_ext_window
    (M : ModuleCat.{u} R) [Module.Finite R M] (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M)
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) 1)) (h₂ : Subsingleton (Ext M (ModuleCat.of R R) 2))
    (hM : ∀ i, 0 < i → i ≤ 1 + max
      (Module.length R (Ext M (ModuleCat.of R (ResidueField R)) 1)).toNat
      (Module.length R (Ext (ModuleCat.of R (ResidueField R)) M 1)).toNat → Subsingleton (Ext M M i)) :
    Module.Projective R M := by
  rcases projective_or_square_zero_of_short_self_ext_window M ann hM with hp | ⟨square, _⟩
  · exact hp
  · exact projective_of_maximalIdeal_sq_zero_of_ext_one_two square M h₁ h₂ (hM 1 (by decide) (by omega))

/-- Ordinary ARC for a finite module killed by the maximal-ideal square. -/
theorem commutative_of_maximalIdeal_sq_annihilates_module
    (M : ModuleCat.{u} R) [Module.Finite R M] (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M) :
    CommutativeAuslanderReiten R M := fun hR hM =>
  projective_of_short_module_ext_window M ann (hR 1 (by decide)) (hR 2 (by decide)) fun i hi _ => hM i hi

/-- A single finite free syzygy annihilated by the maximal-ideal square
suffices to settle ordinary ARC for the original module. -/
theorem commutative_of_short_syzygy {M K : ModuleCat.{u} R}
    [Module.Finite R M] [Module.Finite R K] {s : ℕ} (syz : IsFiniteFreeSyzygy M s K)
    (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R K) : CommutativeAuslanderReiten R M := by
  intro hR hM
  obtain ⟨rvan, self⟩ := syz.self_ext_iff hR
  have : Module.Projective R K := commutative_of_maximalIdeal_sq_annihilates_module K ann rvan fun i hi => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact (self n).2 (hM _ (by omega))
  have : Projective K := K.projective_of_categoryTheory_projective
  have hd := (syz.projectiveDimensionLE_shift_iff 0).2 ((projective_iff_hasProjectiveDimensionLE_zero K).1 this)
  exact (projective_iff_ext_vanishing_of_projectiveDimensionLE M s hd).2 fun i hi _ => hR i hi

/-- A short module with top length `a` and radical length `c` is projective
if Ext against the ring vanishes in degrees one and two and self-Ext vanishes
in degrees one through `t+1`, whenever `min a c ≤ 2^t`. For the related
Artinian-ring theorem see Huneke–Şega–Vraciu, Theorem 4.2,
https://arxiv.org/abs/1409.1141. -/
theorem projective_of_short_module_layer_window
    (M : ModuleCat.{u} R) [Module.Finite R M] (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M)
    (t : ℕ) (cutoff : (min (Module.length R (M ⧸ (maximalIdeal R • (⊤ : Submodule R M)))).toNat
      (Module.length R ↥(maximalIdeal R • (⊤ : Submodule R M) : Submodule R M)).toNat) ≤ 2 ^ t)
    (h₁ : Subsingleton (Ext M (ModuleCat.of R R) 1)) (h₂ : Subsingleton (Ext M (ModuleCat.of R R) 2))
    (hM : ∀ i, 0 < i → i ≤ t+1 → Subsingleton (Ext M M i)) : Module.Projective R M := by
  rcases short_rigidity_alternatives M ann t (Or.inl cutoff) hM with hp | ⟨square, _⟩
  · exact hp
  · exact projective_of_maximalIdeal_sq_zero_of_ext_one_two square M h₁ h₂ (hM 1 (by decide) (by omega))

/-- Finite-degree version for a nonzero short summand of a syzygy. A rigid
projective short summand is faithful over the local ring, so the square of
the maximal ideal vanishes in the ring itself. -/
theorem projective_of_short_syzygy_summand_ext_window {M K W : ModuleCat.{u} R}
    [Module.Finite R M] [Nontrivial W] {s : ℕ} (syz : IsFiniteFreeSyzygy M s K)
    (r : Retract W K) (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R W) (t : ℕ)
    (cutoff : (min (Module.length R (W ⧸ (maximalIdeal R • (⊤ : Submodule R W)))).toNat
      (Module.length R ↥(maximalIdeal R • (⊤ : Submodule R W) : Submodule R W)).toNat) ≤ 2 ^ t)
    (hR : ∀ i, 0 < i → i ≤ s + max 2 (t+1) → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i, 0 < i → i ≤ t+1 → Subsingleton (Ext M M i)) : Module.Projective R M := by
  have : Module.Finite R K := by
    cases syz with
    | zero => infer_instance
    | step _ _ _ e => exact Module.Finite.equiv e.symm.toLinearEquiv
  let : Module.Finite R W := finite_of_module_retract r
  have ringVan (n : ℕ) (hn : n ≤ 1) : Subsingleton (Ext W (ModuleCat.of R R) (n+1)) :=
    subsingleton_of_group_retract
      (r.op.map (extFunctor (C := ModuleCat.{u} R) (n+1) ⋙ (evaluation _ _).obj (ModuleCat.of R R)))
      ((syz.ext_source_shift_iff _ n).1 (hR _ (by omega) (by omega)))
  let : Module.Projective R W := projective_of_short_module_layer_window W ann t cutoff
    (ringVan 0 (by decide)) (ringVan 1 le_rfl) (by
      intro i hi bound
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      apply subsingleton_self_ext_of_retract r
      apply (syz.ext_source_shift_iff _ n).1
      rw [Nat.add_comm s]
      exact (syz.ext_shift_iff _ fun j hj upper => hR j (by omega) (by omega)).2 (hM _ hi bound))
  let : Module.Free R W := Module.free_of_flat_of_isLocalRing
  have square : maximalIdeal R ^ 2 = ⊥ := le_bot_iff.mp (ann.trans_eq (Module.annihilator_eq_bot.mpr inferInstance))
  exact projective_of_maximalIdeal_sq_zero_of_ext_one_two square M
    (hR 1 (by decide) (by omega)) (hR 2 (by decide) (by omega)) (hM 1 (by decide) (by omega))

/-- A nonzero direct summand killed by the maximal-ideal square in any finite
free syzygy suffices for ordinary ARC of the original module. -/
theorem commutative_of_short_syzygy_summand {M K W : ModuleCat.{u} R}
    [Module.Finite R M] [Nontrivial W] {s : ℕ} (syz : IsFiniteFreeSyzygy M s K)
    (r : Retract W K) (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R W) :
    CommutativeAuslanderReiten R M := by
  intro hR hM
  let t := (min (Module.length R (W ⧸ (maximalIdeal R • (⊤ : Submodule R W)))).toNat
      (Module.length R ↥(maximalIdeal R • (⊤ : Submodule R W) : Submodule R W)).toNat)
  exact projective_of_short_syzygy_summand_ext_window syz r ann t (Nat.lt_two_pow_self (n := t)).le
    (fun i hi _ => hR i hi) (fun i hi _ => hM i hi)

private theorem injective_of_square_zero_of_first_bass_vanishing (M : ModuleCat.{u} R)
    (square : maximalIdeal R ^ 2 = ⊥) (hk : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) M 1)) :
    Module.Injective R M := by
  apply Module.Baer.injective
  intro I f
  let A := ModuleCat.of R (R ⧸ I)
  have hA := ext_one_short_source_of_first_bass_vanishing A M ((short_iff_annihilator A).2 (square ▸ bot_le)) hk
  let U := ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero
  have hU := ModuleCat.shortComplex_shortExact U (LinearMap.exact_subtype_mkQ I) I.injective_subtype I.mkQ_surjective
  obtain ⟨g, eqn⟩ := (ext_one_iff_extend M hU).1 hA (ModuleCat.ofHom f)
  exact ⟨g.hom, fun x hx => LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp eqn) ⟨x,hx⟩⟩

/-- For a module annihilated by the maximal-ideal square, vanishing of the
indicated finite self-Ext window alone characterizes projectivity or injectivity.
The injective alternative for a nonprojective module forces the ring itself
to have square-zero maximal ideal. Compare Huneke–Şega–Vraciu,
Proposition 4.4(1), https://arxiv.org/abs/1409.1141. -/
theorem short_self_ext_window_iff_projective_or_injective
    (M : ModuleCat.{u} R) [Module.Finite R M] (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M)
    (t : ℕ) (cutoff : (min (Module.length R (M ⧸ (maximalIdeal R • (⊤ : Submodule R M)))).toNat
      (Module.length R ↥(maximalIdeal R • (⊤ : Submodule R M) : Submodule R M)).toNat) ≤ 2 ^ t) :
    (∀ i, 0 < i → i ≤ t+1 → Subsingleton (Ext M M i)) ↔
      Module.Projective R M ∨ (maximalIdeal R ^ 2 = ⊥ ∧ Module.Injective R M) := by
  constructor
  · intro h
    rcases short_rigidity_alternatives M ann t (Or.inl cutoff) h with hp | ⟨square, hk⟩
    · exact Or.inl hp
    · exact Or.inr ⟨square, injective_of_square_zero_of_first_bass_vanishing M square hk⟩
  · intro alt i hi _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rcases alt with hp | ⟨_, hinj⟩
    · let : Projective M := M.projective_of_categoryTheory_projective
      exact Ext.subsingleton_of_projective M M n
    · let : Injective M := Module.injective_object_of_injective_module R M
      exact Ext.subsingleton_of_injective M M n

/-- A short module whose top and radical have equal lengths is projective as
soon as its first self-Ext vanishes. No Ext against the ring is required. -/
theorem projective_of_balanced_short_ext_one
    (M : ModuleCat.{u} R) [Module.Finite R M] (ann : maximalIdeal R ^ 2 ≤ Module.annihilator R M)
    (balanced : Module.length R (M ⧸ (maximalIdeal R • (⊤ : Submodule R M))) =
      Module.length R ↥(maximalIdeal R • (⊤ : Submodule R M) : Submodule R M))
    (hM : Subsingleton (Ext M M 1)) : Module.Projective R M := by
  rcases subsingleton_or_nontrivial M with h | h
  · infer_instance
  let : IsArtinian R M := artinian_of_two_layers M ((short_iff_annihilator M).2 ann)
  have length_eq := congrArg ENat.toNat balanced
  change layerLength R (M ⧸ radicalLayer R M) = layerLength R (radicalLayer R M) at length_eq
  rw [length_top_of_minimal_cover M] at length_eq
  apply projective_of_balanced_short_module M ann _ hM
  have len := (minimalPresentation M).length_eq_rank_add_radical
  omega


end

/-- In the complete local reduction of commutative ARC, it suffices to obtain
residue-field Ext vanishing for candidates none of whose finite free syzygies
has a nonzero summand annihilated by the maximal-ideal square. -/
theorem commutative_iff_complete_without_short_syzygy_summands :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [IsAdicComplete (maximalIdeal R) R], (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      Module.annihilator R (maximalIdeal R) ≤ maximalIdeal R ^ 2 →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M],
        FreeOnPuncturedSpectrum R M → Indecomposable M → ¬ Module.IsPrincipal R M →
        Module.annihilator R (maximalIdeal R) ≤ Module.annihilator R M →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.Dual R M)) d) →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.End R M)) d) →
        (∀ (s : ℕ) (K W : ModuleCat.{u} R) [Nontrivial W], IsFiniteFreeSyzygy M s K →
          Retract W K → ¬ maximalIdeal R ^ 2 ≤ Module.annihilator R W) →
        (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) →
        (∀ i > 0, Subsingleton (Ext M M i)) →
        ∃ n : ℕ, Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (n + 1))) := by
  constructor
  · intro H R _ _ _ _ _ _ M _ _ _ _ _ _ _ _ _ hR hM
    have : Module.Projective R M := H R M hR hM
    let : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, Ext.subsingleton_of_projective M _ 0⟩
  · intro H
    apply commutative_iff_complete_indecomposable_residueField.2
    intro R _ _ _ _ depth soc M _ _ punct indecomp noncyc ann dual endom hR hM
    by_cases hp : Module.Projective R M
    · let : Projective M := M.projective_of_categoryTheory_projective
      exact ⟨0, Ext.subsingleton_of_projective M _ 0⟩
    · apply H R depth soc M punct indecomp noncyc ann dual endom _ hR hM
      intro s K W _ syz retract short
      exact hp (commutative_of_short_syzygy_summand syz retract short hR hM)


section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] FiniteStage.finite

/-- A nontrivial internal ideal decomposition of the maximal ideal. -/
structure MaximalIdealDecomposition (R : Type u) [CommRing R] [IsLocalRing R] where
  I : Ideal R
  J : Ideal R
  disjoint : Disjoint I J
  sup_eq : I ⊔ J = maximalIdeal R
  left_ne_bot : I ≠ ⊥
  right_ne_bot : J ≠ ⊥

private def MaximalIdealDecomposition.swap (D : MaximalIdealDecomposition R) : MaximalIdealDecomposition R :=
  ⟨D.J, D.I, D.disjoint.symm, (sup_comm D.J D.I).trans D.sup_eq, D.right_ne_bot, D.left_ne_bot⟩

omit [IsNoetherianRing R] in
private theorem MaximalIdealDecomposition.cross {D : MaximalIdealDecomposition R}
    {x y : R} (hx : x ∈ D.I) (hy : y ∈ D.J) : x * y = 0 :=
  (Submodule.disjoint_def.mp D.disjoint) _ (D.I.mul_mem_right y hx) (D.J.mul_mem_left x hy)

private def MaximalIdealDecomposition.addMap (D : MaximalIdealDecomposition R) :
    (D.I × D.J) →ₗ[R] maximalIdeal R :=
  (D.I.subtype.coprod D.J.subtype).codRestrict _ fun x =>
    D.sup_eq ▸ Submodule.add_mem_sup x.1.property x.2.property

private noncomputable def MaximalIdealDecomposition.parts (D : MaximalIdealDecomposition R) :
    maximalIdeal R ≃ₗ[R] (D.I × D.J) := (LinearEquiv.ofBijective D.addMap (by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h : x.1.val + x.2.val = 0 := congrArg Subtype.val hx
    have hl : x.1.val = 0 := (Submodule.disjoint_def.mp D.disjoint) _ x.1.property
      (by rw [eq_neg_of_add_eq_zero_left h]; exact D.J.neg_mem x.2.property)
    exact Prod.ext (Subtype.ext hl) (Subtype.ext (by change x.2.val = 0; simpa only [hl, zero_add] using h))
  · intro x
    have hx : x.val ∈ D.I ⊔ D.J := D.sup_eq.ge x.property
    obtain ⟨a, ha, b, hb, eqn⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext eqn⟩)).symm

omit [IsNoetherianRing R] in
private theorem MaximalIdealDecomposition.sum_parts (D : MaximalIdealDecomposition R) (x : maximalIdeal R) :
    ((D.parts x).1 : R) + (D.parts x).2 = x := congrArg Subtype.val (D.parts.symm_apply_apply x)

omit [IsNoetherianRing R] in
private theorem MaximalIdealDecomposition.parts_left (D : MaximalIdealDecomposition R) (x : maximalIdeal R)
    (hx : x.val ∈ D.I) : (D.parts x).1.val = x.val := by
  have h : D.parts.symm (⟨x.val, hx⟩, 0) = x := Subtype.ext (add_zero _)
  have he : D.parts x = (⟨x.val, hx⟩, 0) := (congrArg D.parts h).symm.trans (D.parts.apply_symm_apply _)
  exact congrArg (fun z : D.I × D.J => z.1.val) he

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.coordinate_mem {X : ModuleCat.{u} R} (P : MinimalPresentation X)
    (x : P.cover.ker) (i : Fin P.rank) : x.val i ∈ maximalIdeal R := by
  have h := Submodule.smul_top_le_comap_smul_top (maximalIdeal R) (LinearMap.proj (R := R) (φ := fun _ : Fin P.rank => R) i) (P.minimal x.property)
  change x.val i ∈ (maximalIdeal R • (⊤ : Ideal R)) at h
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using h

private def MinimalPresentation.coordRad {X : ModuleCat.{u} R} (P : MinimalPresentation X)
    (i : Fin P.rank) : P.cover.ker →ₗ[R] maximalIdeal R :=
  ((LinearMap.proj i).comp P.cover.ker.subtype).codRestrict _ fun x => P.coordinate_mem x i

omit [IsNoetherianRing R] [IsLocalRing R] in
private theorem coords_mem_of_map {n m : ℕ} (f : (Fin n → R) →ₗ[R] (Fin m → R))
    (I : Ideal R) {x : Fin n → R} (hx : ∀ i, x i ∈ I) (j : Fin m) : f x j ∈ I := by
  let b := Pi.basisFun R (Fin n)
  have h := congrArg (fun y => f y j) (b.sum_repr x)
  rw [← h, map_sum, Finset.sum_apply]
  exact I.sum_mem fun i _ => by
    rw [map_smul]
    exact I.mul_mem_right _ (hx i)

private theorem MaximalIdealDecomposition.ideal_not_projective (D : MaximalIdealDecomposition R) :
    ¬ Module.Projective R D.I := by
  intro hp
  have : Nontrivial D.I := not_subsingleton_iff_nontrivial.mp fun h => D.left_ne_bot (Submodule.subsingleton_iff_eq_bot.mp h)
  let : Module.Free R D.I := Module.free_of_flat_of_isLocalRing
  have h : D.J ≤ Module.annihilator R D.I := fun r hr => Module.mem_annihilator.mpr fun x =>
    Subtype.ext (D.swap.cross hr x.property)
  exact D.right_ne_bot (le_bot_iff.mp (h.trans_eq (Module.annihilator_eq_bot.mpr inferInstance)))

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.split_second_kernel {M : ModuleCat.{u} R}
    (D : MaximalIdealDecomposition R) (P : MinimalPresentation M) (Q : MinimalPresentation P.syzygy)
    (nzK : Nontrivial Q.syzygy) :
    ∃ W : ModuleCat.{u} R, Nontrivial W ∧ Nonempty (Retract W Q.syzygy) ∧
      (D.I ≤ Module.annihilator R W ∨ D.J ≤ Module.annihilator R W) := by
  let L : Submodule R Q.syzygy :=
    { carrier := {x | ∀ i, x.val i ∈ D.I}
      zero_mem' := fun _ => D.I.zero_mem
      add_mem' := fun hx hy i => D.I.add_mem (hx i) (hy i)
      smul_mem' := fun r _ hx i => D.I.mul_mem_left r (hx i) }
  let l : Q.syzygy →ₗ[R] (Fin Q.rank → R) := LinearMap.pi fun i =>
    D.I.subtype.comp ((LinearMap.fst R D.I D.J).comp (D.parts.toLinearMap.comp (Q.coordRad i)))
  have hl (x : Q.syzygy) (i : Fin Q.rank) : l x i ∈ D.I := (D.parts (Q.coordRad i x)).1.property
  have hr (x : Q.syzygy) (i : Fin Q.rank) : (x.val - l x) i ∈ D.J := by
    have h := D.sum_parts (Q.coordRad i x)
    change (l x i) + ((D.parts (Q.coordRad i x)).2 : R) = x.val i at h
    change x.val i - l x i ∈ D.J
    rw [← h, add_sub_cancel_left]
    exact (D.parts (Q.coordRad i x)).2.property
  let f := P.cover.ker.subtype.comp Q.cover
  have hker (x : Q.syzygy) : l x ∈ Q.cover.ker := by
    apply Subtype.ext
    funext j
    change f (l x) j = 0
    apply Submodule.disjoint_def.mp D.disjoint _ (coords_mem_of_map f D.I (hl x) j)
    have h := coords_mem_of_map f D.J (hr x) j
    have hz : f x.val = 0 := by change P.cover.ker.subtype (Q.cover x.val) = 0; rw [x.property, map_zero]
    rw [map_sub, hz, zero_sub, Pi.neg_apply, neg_mem_iff] at h
    exact h
  let proj : Q.syzygy →ₗ[R] L := (l.codRestrict Q.cover.ker hker).codRestrict L fun x => hl x
  rcases subsingleton_or_nontrivial L with zero | nz
  · refine ⟨Q.syzygy, inferInstance, ⟨Retract.ofIso (Iso.refl _)⟩, Or.inl ?_⟩
    intro a ha
    apply Module.mem_annihilator.mpr
    intro x
    apply Subtype.ext
    funext i
    have z : l x i = 0 := congrArg (fun w : L => w.val.val i) (Subsingleton.elim (proj x) 0)
    have hh := hr x i
    change x.val i - l x i ∈ D.J at hh
    rw [z, sub_zero] at hh
    exact D.cross ha hh
  · refine ⟨ModuleCat.of R L, nz, ⟨⟨ModuleCat.ofHom L.subtype, ModuleCat.ofHom proj, ?_⟩⟩, Or.inr ?_⟩
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact D.parts_left (Q.coordRad i x.val) (x.property i)
    · intro a ha
      apply Module.mem_annihilator.mpr
      intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact D.swap.cross ha (x.property i)

omit [IsNoetherianRing R] in
private theorem MinimalPresentation.ideal_retract {W : ModuleCat.{u} R} [Nontrivial W]
    (D : MaximalIdealDecomposition R) (P : MinimalPresentation W) (ann : D.I ≤ Module.annihilator R W) :
    Nonempty (Retract (ModuleCat.of R D.I) P.syzygy) := by
  let i : Fin P.rank := ⟨0, P.rank_pos⟩
  let b := Pi.basisFun R (Fin P.rank)
  let inc := (LinearMap.toSpanSingleton R _ (b i)).comp D.I.subtype
  have hk (a : D.I) : inc a ∈ P.cover.ker := by
    change P.cover (a.val • b i) = 0
    rw [map_smul]
    exact Module.mem_annihilator.mp (ann a.property) _
  let back := (LinearMap.fst R D.I D.J).comp (D.parts.toLinearMap.comp (P.coordRad i))
  refine ⟨⟨ModuleCat.ofHom (inc.codRestrict _ hk), ModuleCat.ofHom back, ModuleCat.hom_ext (LinearMap.ext fun a => ?_)⟩⟩
  apply Subtype.ext
  have ev : (inc a) i = a.val := by simp [inc, b, LinearMap.toSpanSingleton_apply, Pi.basisFun_apply]
  have mem : (inc a) i ∈ D.I := by rw [ev]; exact a.property
  exact (D.parts_left (P.coordRad i ⟨inc a, hk a⟩) mem).trans ev

/-- A common retract of stages `a` and `a+d+1` must be projective if the
indicated self-Ext vanishes. Only degrees strictly above `d+1` against the
ring are needed. When `a=0` there is no condition on Ext against the ring. -/
theorem projective_common_retract_of_syzygies {S : Type u} [CommRing S]
    {M A B W : ModuleCat.{u} S} {a d : ℕ} (hA : IsFiniteFreeSyzygy M a A)
    (hB : IsFiniteFreeSyzygy M (a+d+1) B) (rA : Retract W A) (rB : Retract W B)
    (hM : Subsingleton (Ext M M (d+1)))
    (hR : ∀ i, d+1 < i → i ≤ a+d+1 → Subsingleton (Ext M (ModuleCat.of S S) i)) :
    Module.Projective S W := by
  have hv := hA.subsingleton_ext_of_self_ext (d+1) hM (fun i hi upper => hR i hi (by omega))
  rw [show d+1+a = a+d+1 by omega] at hv
  have hw : Subsingleton (Ext M W (a+d+1)) := subsingleton_of_group_retract (rA.map (extFunctorObj M _)) hv
  exact hB.projective_retract_of_ext_vanishing rB hw

private theorem MaximalIdealDecomposition.next_retract (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] {W : ModuleCat.{u} R} [Nontrivial W] {n : ℕ}
    (r : Retract W (stageModule M n)) (ann : D.I ≤ Module.annihilator R W) :
    Nonempty (Retract (ModuleCat.of R D.I) (stageModule M (n+1))) := by
  let : Module.Finite R W := finite_of_module_retract r
  let P := minimalPresentation W
  exact ⟨(P.ideal_retract D ann).some.trans (P.kernel_retract r (stageCover M n).cover (stageCover M n).onto).some⟩

private theorem MaximalIdealDecomposition.alternate (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] {n : ℕ}
    (r : Retract (ModuleCat.of R D.I) (stageModule M n)) :
    Nonempty (Retract (ModuleCat.of R D.J) (stageModule M (n+1))) := by
  have : Nontrivial (ModuleCat.of R D.I) := not_subsingleton_iff_nontrivial.mp
    fun h => D.left_ne_bot (Submodule.subsingleton_iff_eq_bot.mp h)
  exact D.swap.next_retract M r (fun x hx => Module.mem_annihilator.mpr fun y => Subtype.ext (D.swap.cross hx y.property))

private theorem MaximalIdealDecomposition.recurrent_ideal (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] {n : ℕ} (r : Retract (ModuleCat.of R D.I) (stageModule M n)) (t : ℕ) :
    Nonempty (Retract (ModuleCat.of R D.I) (stageModule M (n+2*t))) := by
  induction t with
  | zero => simpa using (Nonempty.intro r)
  | succ t ih =>
    rw [show n+2*(t+1) = (n+2*t+1)+1 by omega]
    exact D.swap.alternate M (D.alternate M ih.some).some

private theorem recurrent_ideal_of_second_syzygy (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial (stageModule M 2)] :
    ∃ H : MaximalIdealDecomposition R, (H = D ∨ H = D.swap) ∧
      Nonempty (Retract (ModuleCat.of R H.I) (stageModule M 3)) := by
  have : Nontrivial (stageCover M 1).syzygy := ‹Nontrivial (stageModule M 2)›
  obtain ⟨W, nz, ⟨r⟩, left | right⟩ := (stageCover M 0).split_second_kernel D (stageCover M 1) this
  · exact ⟨D, Or.inl rfl, D.next_retract M r left⟩
  · exact ⟨D.swap, Or.inr rfl, D.swap.next_retract M r right⟩

private theorem second_stage_nontrivial (M : ModuleCat.{u} R) [Module.Finite R M]
    (hn : ¬ HasProjectiveDimensionLE M 1) : Nontrivial (stageModule M 2) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  let Q := stageCover M 1
  have hz : Subsingleton Q.cover.ker := h
  let : Module.Projective R (stageModule M 1) := Module.Projective.of_equiv' (LinearEquiv.ofBijective Q.cover
    ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hz), Q.onto⟩)
  let : Projective (stageModule M 1) := (stageModule M 1).projective_of_categoryTheory_projective
  exact hn (((finiteFreeSyzygy_stage M 1).projectiveDimensionLE_shift_iff 0).2
    ((projective_iff_hasProjectiveDimensionLE_zero _).1 this))

/-- Over a local ring with maximal ideal an internal direct sum of two
nonzero ideals, the summands alternate in successive syzygies starting in
degree three for modules of projective dimension greater than one.
Compare the syzygy decompositions of Dress–Krämer as used by Nasseh and
Sather-Wagstaff, https://arxiv.org/abs/1603.05711, and the direct-summand
results of Nasseh and Takahashi, https://arxiv.org/abs/1704.00719. -/
theorem alternating_ideal_retracts_of_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M]
    (hn : ¬ HasProjectiveDimensionLE M 1) :
    ∃ A B : Ideal R, ((A = D.I ∧ B = D.J) ∨ (A = D.J ∧ B = D.I)) ∧ ¬ Module.Projective R A ∧
      ∀ t : ℕ, ∃ K L : ModuleCat.{u} R, IsFiniteFreeSyzygy M (3+2*t) K ∧
        IsFiniteFreeSyzygy M (4+2*t) L ∧ Nonempty (Retract (ModuleCat.of R A) K) ∧
        Nonempty (Retract (ModuleCat.of R B) L) := by
  let := second_stage_nontrivial M hn
  obtain ⟨H, orient, ⟨r⟩⟩ := recurrent_ideal_of_second_syzygy D M
  refine ⟨H.I, H.J, ?_, H.ideal_not_projective, fun t => ?_⟩
  · rcases orient with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rt⟩ := H.recurrent_ideal M r t
    refine ⟨_, _, finiteFreeSyzygy_stage M (3+2*t), finiteFreeSyzygy_stage M (4+2*t), ⟨rt⟩, ?_⟩
    rw [show 4+2*t = (3+2*t)+1 by omega]
    exact H.alternate M rt

/-- Over a fiber product, one even self-Ext degree and the next three
degrees against the ring detect whether the projective dimension is at most
one. The positive even degree can be chosen arbitrarily far out. -/
theorem projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M] (q : ℕ) :
    HasProjectiveDimensionLE M 1 ↔ Subsingleton (Ext M M (2*(q+1))) ∧
      (∀ i, 2*(q+1) < i → i ≤ 2*(q+1)+3 → Subsingleton (Ext M (ModuleCat.of R R) i)) := by
  constructor
  · intro pd
    exact ⟨HasProjectiveDimensionLT.subsingleton M 2 _ (by omega) _,
      fun i hi _ => HasProjectiveDimensionLT.subsingleton M 2 i (by omega) _⟩
  · rintro ⟨self, ringVan⟩
    by_contra hn
    obtain ⟨A, _, _, nonproj, occ⟩ := alternating_ideal_retracts_of_decomposable_maximalIdeal D M hn
    obtain ⟨X, _, syz, _, ⟨r⟩, _⟩ := occ 0
    obtain ⟨Y, _, rep, _, ⟨s⟩, _⟩ := occ (q+1)
    apply nonproj
    exact projective_common_retract_of_syzygies (a := 3) (d := 2*q+1) (by simpa using syz)
      rep r s
      self (fun i hi hb => ringVan i (by omega) (by omega))

/-- Ordinary ARC for a Noetherian local ring whose maximal ideal decomposes. -/
theorem commutative_of_decomposable_maximalIdeal (D : MaximalIdealDecomposition R)
    (M : ModuleCat.{u} R) [Module.Finite R M] : CommutativeAuslanderReiten R M := by
  intro hR hM
  have pd := (projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal D M 0).2
    ⟨hM 2 (by decide), fun i hi _ => hR i (by omega)⟩
  exact (projective_iff_ext_vanishing_of_projectiveDimensionLE M 1 pd).2 fun i hi _ => hR i hi

/-- Generalized ARC over a local ring with decomposable maximal ideal. -/
theorem generalizedAuslanderReiten_of_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) : SatisfiesGeneralizedAuslanderReiten R := by
  intro M _ d ringVan self
  cases d with
  | zero =>
    have : Module.Projective R M := commutative_of_decomposable_maximalIdeal D M ringVan self
    exact (projective_iff_hasProjectiveDimensionLE_zero M).1 M.projective_of_categoryTheory_projective
  | succ d =>
    have := (projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal D M (d+1)).2
      ⟨self _ (by omega), fun i hi _ => ringVan i (by omega)⟩
    exact hasProjectiveDimensionLT_of_ge M 2 _ (by omega)

end

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- A finite local algebra with decomposable maximal ideal which covers all
closed points and has projective dimension at most `b` gives a finite test
in arbitrarily high degrees on the base. -/
theorem projectiveDimensionLE_of_finite_algebra_decomposable_window
    (S : Type u) [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S]
    (D : MaximalIdealDecomposition S) (cover : RingHom.ker (algebraMap R S) ≤ Ring.jacobson R)
    (b : ℕ) (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b) (M : ModuleCat.{u} R) [Module.Finite R M]
    (q : ℕ) (hR : ∀ i, 2*(q+1) < i → i ≤ 2*(q+1)+2*b+3 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i, 2*(q+1) ≤ i → i ≤ 2*(q+1)+b → Subsingleton (Ext M M i)) :
    HasProjectiveDimensionLE M (b+1) := by
  obtain ⟨K, _, syz⟩ := exists_finiteFreeSyzygy M b
  let X := ModuleCat.of S (S ⊗[R] K)
  have hx : HasProjectiveDimensionLE X 1 :=
    (projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal D X q).2
      ⟨syz.baseChange_self_ext_of_window S pd le_rfl _ (by omega)
        (fun j hl hu => hR j (by omega) (by omega)) (fun j hl hu => hM j hl (by omega)),
       fun i hi upper => syz.baseChange_ring_ext_of_window S pd le_rfl i (by omega)
        (fun j hl hu => hR j (by omega) (by omega))⟩
  exact (syz.projectiveDimensionLE_shift_iff 1).2
    ((syz.projectiveDimensionLE_baseChange_iff_of_closed_cover cover pd le_rfl 1).1 hx)

/-- Generalized ARC descends from a finite local fiber-product algebra of
finite projective dimension whose closed fiber is nonempty at every closed
point of the base. Proper quotients of a local ring are examples. -/
theorem generalizedAuslanderReiten_of_finite_algebra_decomposable
    (S : Type u) [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S]
    (D : MaximalIdealDecomposition S) (cover : RingHom.ker (algebraMap R S) ≤ Ring.jacobson R)
    (b : ℕ) (pd : HasProjectiveDimensionLE (ModuleCat.of R S) b) : SatisfiesGeneralizedAuslanderReiten R :=
  generalizedAuslanderReiten_of_finite_algebra_closed_cover S cover b pd
    (generalizedAuslanderReiten_of_decomposable_maximalIdeal D)

end


section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] FiniteStage.finite

/-- A Burch submodule has an element of the ambient module whose maximal-ideal
multiples lie in the submodule, with at least one lying outside its radical.
This is the elementwise form of the definition of Dey and Kobayashi,
*Vanishing of (co)homology of Burch and related submodules*, §3,
https://arxiv.org/abs/2201.01023. -/
def IsBurchSubmodule {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) : Prop :=
  ∃ z : V, (∀ r ∈ maximalIdeal R, r • z ∈ N) ∧
    ∃ a ∈ maximalIdeal R, a • z ∉ maximalIdeal R • N

/-- The two consecutive positive Ext groups in Dey–Kobayashi, Proposition
3.16(2), detect projectivity in degree zero. The argument extends a map on
the second kernel and then uses minimality on the first kernel. -/
private theorem projective_of_burch_ext_one_two (M : ModuleCat.{u} R) [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    (h₁ : Subsingleton (Ext M (ModuleCat.of R N) 1)) (h₂ : Subsingleton (Ext M (ModuleCat.of R N) 2)) :
    Module.Projective R M := by
  classical
  obtain ⟨z, hz, a, ha, outside⟩ := burch
  let P := stageCover M 0
  let K := stageModule M 1
  let Q := stageCover M 1
  rcases subsingleton_or_nontrivial K with zero | nz
  · have hk : Subsingleton P.cover.ker := zero
    exact Module.Projective.of_equiv' (LinearEquiv.ofBijective P.cover
      ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hk), P.onto⟩)
  exfalso
  let i : Fin Q.rank := ⟨0, Q.rank_pos⟩
  let f : (Fin Q.rank → R) →ₗ[R] V := (LinearMap.toSpanSingleton R V z).comp (LinearMap.proj i)
  let restricted : Q.cover.ker →ₗ[R] N := (f.comp Q.cover.ker.subtype).codRestrict N fun x =>
    hz _ (Q.coordinate_mem x i)
  have hK : Subsingleton (Ext K (ModuleCat.of R N) 1) := ((finiteFreeSyzygy_stage M 1).ext_source_shift_iff _ 0).1 h₂
  obtain ⟨g, hg⟩ := Q.extend hK restricted
  let diff := f - N.subtype.comp g
  have kills : Q.cover.ker ≤ diff.ker := by
    intro x hx
    change f x - (g x).val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hg ⟨x,hx⟩)).symm
  let θ : K →ₗ[R] V := Q.cover.liftOfSurjective Q.onto ⟨diff,kills⟩
  have lift (v : Fin Q.rank → R) : θ (Q.cover v) = f v - (g v).val :=
    LinearMap.equivOfSurjective_apply Q.onto kills
  have into (v : K) : a • θ v ∈ N := by
    obtain ⟨w, rfl⟩ := Q.onto v
    rw [lift, smul_sub]
    apply N.sub_mem _ (N.smul_mem a (g w).property)
    change a • (w i • z) ∈ N
    rw [smul_comm a (w i)]
    exact N.smul_mem (w i) (hz a ha)
  let u : K →ₗ[R] N := (a • θ).codRestrict N into
  let e := Pi.basisFun R (Fin Q.rank) i
  have hrad := P.image_in_radical h₁ u (Q.cover e)
  have hbase := (Submodule.mem_smul_top_iff (I := maximalIdeal R) N (u (Q.cover e))).1 hrad
  change a • θ (Q.cover e) ∈ maximalIdeal R • N at hbase
  have fe : f e = z := by simp [f,e, LinearMap.toSpanSingleton_apply, Pi.basisFun_apply]
  rw [lift, fe, smul_sub] at hbase
  apply outside
  simpa only [sub_add_cancel] using (maximalIdeal R • N).add_mem hbase (Submodule.smul_mem_smul ha (g e).property)

/-- Dey–Kobayashi, Proposition 3.16(2), in every degree. Two adjacent
Ext groups into a Burch submodule test the projective dimension of the
source even when the source and ambient module are unrelated. -/
theorem projectiveDimensionLE_iff_two_ext_burch (M : ModuleCat.{u} R) [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R N) (d+1)) ∧
      Subsingleton (Ext M (ModuleCat.of R N) (d+2)) := by
  constructor
  · intro hd
    exact ⟨HasProjectiveDimensionLT.subsingleton M (d+1) _ le_rfl _,
      HasProjectiveDimensionLT.subsingleton M (d+1) _ (by omega) _⟩
  · rintro ⟨first, second⟩
    let K := stageModule M d
    let syz := finiteFreeSyzygy_stage M d
    let : Module.Projective R K := projective_of_burch_ext_one_two K N burch
      ((syz.ext_source_shift_iff _ 0).1 first) ((syz.ext_source_shift_iff _ 1).1 second)
    let : Projective K := K.projective_of_categoryTheory_projective
    exact (syz.projectiveDimensionLE_shift_iff 0).2 ((projective_iff_hasProjectiveDimensionLE_zero K).1 this)

/-- A nonzero maximal-ideal multiple of a finite submodule is Burch in
the same ambient module. -/
theorem isBurchSubmodule_maximalIdeal_smul {V : Type u} [AddCommGroup V] [Module R V]
    (L : Submodule R V) (fin : L.FG) (nz : maximalIdeal R • L ≠ ⊥) :
    IsBurchSubmodule (maximalIdeal R • L) := by
  let m := maximalIdeal R
  let N := m • L
  have finite : N.FG := fin.smul (IsNoetherian.noetherian m)
  by_contra no
  apply nz
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson m N finite _ (le_of_eq (ringJacobson_eq_maximalIdeal R).symm)
  apply Submodule.smul_le.mpr
  intro a ha x hx
  by_contra h
  exact no ⟨x, fun r hr => Submodule.smul_mem_smul hr hx, a, ha, h⟩

/-- Dimension shifting makes a Burch summand of a syzygy a test on two
self-Ext degrees of the original module. At stage zero no ring-Ext input is
required. -/
theorem projectiveDimensionLE_of_burch_syzygy_retract {M K : ModuleCat.{u} R} [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    {s : ℕ} (syz : IsFiniteFreeSyzygy M s K) (r : Retract (ModuleCat.of R N) K) (d : ℕ)
    (hR : ∀ p, d+1 ≤ p → p ≤ d+2 → ∀ i, p < i → i ≤ p+s → Subsingleton (Ext M (ModuleCat.of R R) i))
    (h₁ : Subsingleton (Ext M M (d+1))) (h₂ : Subsingleton (Ext M M (d+2))) :
    HasProjectiveDimensionLE M (s+d) := by
  have test (p : ℕ) (lower : d+1 ≤ p) (upper : p ≤ d+2) (van : Subsingleton (Ext M M p)) :
      Subsingleton (Ext M (ModuleCat.of R N) (s+p)) := by
    rw [Nat.add_comm s]
    exact subsingleton_of_group_retract (r.map (extFunctorObj M _))
      (syz.subsingleton_ext_of_self_ext p van (hR p lower upper))
  exact (projectiveDimensionLE_iff_two_ext_burch M N burch (s+d)).2
    ⟨test (d+1) le_rfl (by omega) h₁, test (d+2) (by omega) le_rfl h₂⟩

/-- A Burch summand at an arbitrary syzygy stage gives a finite ARC test:
only degrees one and two of self-Ext are used, regardless of that stage. -/
theorem projective_of_burch_retract_of_syzygy {M K : ModuleCat.{u} R} [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    {s : ℕ} (syz : IsFiniteFreeSyzygy M s K) (r : Retract (ModuleCat.of R N) K)
    (hR : ∀ i, 0 < i → i ≤ s+2 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (h₁ : Subsingleton (Ext M M 1)) (h₂ : Subsingleton (Ext M M 2)) : Module.Projective R M := by
  have pd := projectiveDimensionLE_of_burch_syzygy_retract N burch syz r 0
    (fun p lower upper i hl hu => hR i (by omega) (by omega)) h₁ h₂
  exact (projective_iff_ext_vanishing_of_projectiveDimensionLE M s pd).2 fun i hi hl => hR i hi (by omega)

/-- With vanishing against the ambient module, two adjacent degrees into
a Burch quotient detect the projective dimension of the source. -/
theorem projectiveDimensionLE_iff_two_ext_burch_quotient (M V : ModuleCat.{u} R) [Module.Finite R M]
    (N : Submodule R V) (burch : IsBurchSubmodule N) (d : ℕ)
    (middle : ∀ i, d ≤ i → i ≤ d+2 → Subsingleton (Ext M V i)) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R (V ⧸ N)) d) ∧
      Subsingleton (Ext M (ModuleCat.of R (V ⧸ N)) (d+1)) := by
  let U := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
  have hU := ModuleCat.shortComplex_shortExact U (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective
  exact (projectiveDimensionLE_iff_two_ext_burch M N burch d).trans (and_congr
    (subsingleton_ext_iff_of_shortExact_target M hU d (middle d le_rfl (by omega)) (middle _ (by omega) (by omega)))
    (subsingleton_ext_iff_of_shortExact_target M hU (d+1) (middle _ (by omega) (by omega)) (middle _ (by omega) (by omega))))

/-- The source projective dimension is detected by the same two degrees
into every nonzero positive maximal-ideal power. -/
theorem projectiveDimensionLE_iff_two_ext_maximalIdeal_pow (M : ModuleCat.{u} R) [Module.Finite R M]
    (p : ℕ) (hn : maximalIdeal R ^ (p+1) ≠ ⊥) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R ↥(maximalIdeal R ^ (p+1) : Ideal R)) (d+1)) ∧
      Subsingleton (Ext M (ModuleCat.of R ↥(maximalIdeal R ^ (p+1) : Ideal R)) (d+2)) := by
  have eqn : maximalIdeal R • (maximalIdeal R ^ p : Ideal R) = maximalIdeal R ^ (p+1) := by
    rw [Ideal.smul_eq_mul, pow_succ']
  have burch := isBurchSubmodule_maximalIdeal_smul (R := R) (maximalIdeal R ^ p)
    (IsNoetherian.noetherian _) (eqn ▸ hn)
  rw [eqn] at burch
  exact projectiveDimensionLE_iff_two_ext_burch M _ burch d

/-- For modules satisfying Ext-vanishing against the ring, consecutive
vanishings into any nonzero infinitesimal thickening of the residue field
detect a homological dimension bound. -/
theorem projectiveDimensionLE_iff_two_ext_residue_thickening (M : ModuleCat.{u} R) [Module.Finite R M]
    (p : ℕ) (hn : maximalIdeal R ^ (p+1) ≠ ⊥) (d : ℕ)
    (hR : ∀ i, d ≤ i → i ≤ d+2 → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    HasProjectiveDimensionLE M d ↔
      Subsingleton (Ext M (ModuleCat.of R (R ⧸ maximalIdeal R ^ (p+1))) d) ∧
      Subsingleton (Ext M (ModuleCat.of R (R ⧸ maximalIdeal R ^ (p+1))) (d+1)) := by
  have eqn : maximalIdeal R • (maximalIdeal R ^ p : Ideal R) = maximalIdeal R ^ (p+1) := by
    rw [Ideal.smul_eq_mul, pow_succ']
  have burch := isBurchSubmodule_maximalIdeal_smul (R := R) (maximalIdeal R ^ p)
    (IsNoetherian.noetherian _) (eqn ▸ hn)
  rw [eqn] at burch
  exact projectiveDimensionLE_iff_two_ext_burch_quotient M (ModuleCat.of R R) _ burch d hR

/-- The obstruction can be tested against the two lowest layers of the
module itself. Under the ARC hypotheses, two consecutive positive
vanishings into this fixed quotient suffice; their degrees may depend on M. -/
theorem projective_iff_two_ext_self_mod_maximalIdeal_sq
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) :
    Module.Projective R M ↔ ∃ d : ℕ,
      Subsingleton (Ext M (ModuleCat.of R (M ⧸ (maximalIdeal R ^ 2 • (⊤ : Submodule R M)))) (d+1)) ∧
      Subsingleton (Ext M (ModuleCat.of R (M ⧸ (maximalIdeal R ^ 2 • (⊤ : Submodule R M)))) (d+2)) := by
  constructor
  · intro hp
    let : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, Ext.subsingleton_of_projective M _ 0, Ext.subsingleton_of_projective M _ 1⟩
  · rintro ⟨d, first, second⟩
    let m := maximalIdeal R
    let L := m • (⊤ : Submodule R M)
    have eqn : m • L = m ^ 2 • (⊤ : Submodule R M) := by change m • (m • ⊤) = _; rw [← mul_smul, ← pow_two]
    by_cases zero : m • L = ⊥
    · exact commutative_of_maximalIdeal_sq_annihilates_module M ((short_iff_annihilator M).1 zero) hR hM
    · have burch := isBurchSubmodule_maximalIdeal_smul L (IsNoetherian.noetherian _) zero
      rw [eqn] at burch
      have pd := (projectiveDimensionLE_iff_two_ext_burch_quotient M M _ burch (d+1)
        (fun i hi _ => hM i (by omega))).2 ⟨first, second⟩
      exact (projective_iff_ext_vanishing_of_projectiveDimensionLE M (d+1) pd).2 fun i hi _ => hR i hi

end

/-- The full commutative conjecture is equivalent to a two-degree test
against the two lowest layers of each remaining complete local candidate.
The maximal ideal need not be tested when it decomposes, and no syzygy
of a counterexample can have a Burch submodule as a direct summand. -/
theorem commutative_iff_complete_self_mod_square_test :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [IsAdicComplete (maximalIdeal R) R], (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      Module.annihilator R (maximalIdeal R) ≤ maximalIdeal R ^ 2 →
      (¬ Nonempty (MaximalIdealDecomposition R)) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M],
        FreeOnPuncturedSpectrum R M → Indecomposable M → ¬ Module.IsPrincipal R M →
        Module.annihilator R (maximalIdeal R) ≤ Module.annihilator R M →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.Dual R M)) d) →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.End R M)) d) →
        (∀ (s : ℕ) (K W : ModuleCat.{u} R) [Nontrivial W], IsFiniteFreeSyzygy M s K →
          Retract W K → ¬ maximalIdeal R ^ 2 ≤ Module.annihilator R W) →
        (∀ (s : ℕ) (K V : ModuleCat.{u} R) (N : Submodule R V), IsFiniteFreeSyzygy M s K →
          Retract (ModuleCat.of R N) K → ¬ IsBurchSubmodule N) →
        (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) →
        (∀ i > 0, Subsingleton (Ext M M i)) →
        ∃ n : ℕ, let T := ModuleCat.of R (M ⧸ (maximalIdeal R ^ 2 • (⊤ : Submodule R M)))
          Subsingleton (Ext M T (n+1)) ∧ Subsingleton (Ext M T (n+2))) := by
  constructor
  · intro H R _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ _ _ hR hM
    exact (projective_iff_two_ext_self_mod_maximalIdeal_sq M hR hM).1 (H R M hR hM)
  · intro H
    apply commutative_iff_complete_without_short_syzygy_summands.2
    intro R _ _ _ _ depth soc M _ _ punct indecomp nc ann dual endom short hR hM
    by_cases hp : Module.Projective R M
    · let : Projective M := M.projective_of_categoryTheory_projective
      exact ⟨0, Ext.subsingleton_of_projective M _ 0⟩
    · exfalso
      have ringCond : ¬ Nonempty (MaximalIdealDecomposition R) :=
        fun ⟨D⟩ => hp (commutative_of_decomposable_maximalIdeal D M hR hM)
      apply hp ((projective_iff_two_ext_self_mod_maximalIdeal_sq M hR hM).2 ?_)
      apply H R depth soc ringCond M punct indecomp nc ann dual endom short _ hR hM
      intro s K V N syz r witness
      exact hp (projective_of_burch_retract_of_syzygy N witness syz r (fun i hi _ => hR i hi)
        (hM 1 (by decide)) (hM 2 (by decide)))


section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] FiniteStage.finite

omit [IsNoetherianRing R] in
/-- The quotient test needs a lift of maps out of the first syzygy plus
one vanishing on the second syzygy. The witness is evaluated on a minimal
generator of the latter. -/
private theorem projective_first_syzygy_of_burch_quotient {M : ModuleCat.{u} R}
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    (P : MinimalPresentation M) (Q : MinimalPresentation P.syzygy) [Module.Finite R Q.syzygy]
    (lift : ∀ g : P.syzygy →ₗ[R] V ⧸ N, ∃ h : P.syzygy →ₗ[R] V, N.mkQ.comp h = g)
    (van : Subsingleton (Ext P.syzygy (ModuleCat.of R (V ⧸ N)) 1)) : Module.Projective R P.syzygy := by
  classical
  rcases subsingleton_or_nontrivial Q.syzygy with zero | nz
  · exact Module.Projective.of_equiv' (LinearEquiv.ofBijective Q.cover
      ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp zero), Q.onto⟩)
  exfalso
  obtain ⟨z, hz, a, ha, outside⟩ := burch
  let T := minimalPresentation Q.syzygy
  let i : Fin T.rank := ⟨0,T.rank_pos⟩
  let f : (Fin T.rank → R) →ₗ[R] V := (LinearMap.toSpanSingleton R V z).comp (LinearMap.proj i)
  have kills : T.cover.ker ≤ (N.mkQ.comp f).ker := fun w hw =>
    (Submodule.Quotient.mk_eq_zero N).2 (hz _ (T.coordinate_mem ⟨w,hw⟩ i))
  let φ : Q.syzygy →ₗ[R] V ⧸ N := T.cover.liftOfSurjective T.onto ⟨N.mkQ.comp f,kills⟩
  have factor (x : Fin T.rank → R) : φ (T.cover x) = N.mkQ (f x) := LinearMap.equivOfSurjective_apply T.onto kills
  obtain ⟨l, hl⟩ := Q.extend van φ
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ l N.mkQ_surjective
  have eqn (x : Q.syzygy) : N.mkQ (g x.val) = φ x :=
    (LinearMap.congr_fun hg x.val).trans (LinearMap.congr_fun hl x)
  have killed (x : Q.syzygy) : a • φ x = 0 := by
    obtain ⟨v, rfl⟩ := T.onto x
    rw [factor, ← map_smul]
    apply (Submodule.Quotient.mk_eq_zero N).2
    change a • (v i • z) ∈ N
    rw [smul_comm a (v i)]
    exact N.smul_mem _ (hz a ha)
  let ag := N.mkQ.comp (a • g)
  have kills' : Q.cover.ker ≤ ag.ker := by
    intro w hw
    change N.mkQ (a • g w) = 0
    rw [map_smul, eqn ⟨w, hw⟩, killed]
  let ψ := Q.cover.liftOfSurjective Q.onto ⟨ag,kills'⟩
  obtain ⟨h, hh⟩ := lift ψ
  let diff := a • g - h.comp Q.cover
  have into (w : Fin Q.rank → R) : diff w ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).1
    change N.mkQ (a • g w - h (Q.cover w)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr ((LinearMap.equivOfSurjective_apply Q.onto kills').symm.trans
      (LinearMap.congr_fun hh (Q.cover w)).symm)
  let e := Pi.basisFun R (Fin T.rank) i
  let y := T.cover e
  have hr := Submodule.smul_top_le_comap_smul_top (maximalIdeal R) (diff.codRestrict N into) (Q.minimal y.property)
  have hrad := (Submodule.mem_smul_top_iff (I := maximalIdeal R) N ((diff.codRestrict N into) y.val)).1 hr
  change a • g y.val - h (Q.cover y.val) ∈ maximalIdeal R • N at hrad
  rw [y.property, map_zero, sub_zero] at hrad
  have fe : f e = z := by simp [f,e,LinearMap.toSpanSingleton_apply,Pi.basisFun_apply]
  have eqz : N.mkQ (g y.val) = N.mkQ z := (eqn y).trans ((factor e).trans (congrArg N.mkQ fe))
  have mem : z - g y.val ∈ N := (Submodule.Quotient.mk_eq_zero N).1 (by change N.mkQ (z - g y.val) = 0; rw [map_sub, eqz, sub_self])
  apply outside
  have last := (maximalIdeal R • N).add_mem (Submodule.smul_mem_smul ha mem) hrad
  rwa [smul_sub, sub_add_cancel] at last

/-- Two consecutive positive Ext groups into a quotient by a Burch submodule
give a bound on projective dimension without any assumption on Ext against
the ambient module. This is the vanishing case of Dey–Kobayashi, Proposition 3.15. -/
theorem projectiveDimensionLE_of_two_ext_burch_quotient (M : ModuleCat.{u} R) [Module.Finite R M]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N) (d : ℕ)
    (first : Subsingleton (Ext M (ModuleCat.of R (V ⧸ N)) (d+1)))
    (second : Subsingleton (Ext M (ModuleCat.of R (V ⧸ N)) (d+2))) : HasProjectiveDimensionLE M (d+1) := by
  let P := stageCover M d
  let Q := stageCover M (d+1)
  have : Module.Finite R Q.syzygy := (minimalStage M (d+2)).finite
  have : Subsingleton (Ext (stageModule M d) (ModuleCat.of R (V ⧸ N)) 1) :=
    ((finiteFreeSyzygy_stage M d).ext_source_shift_iff _ 0).1 first
  have vanish := ((finiteFreeSyzygy_stage M (d+1)).ext_source_shift_iff (ModuleCat.of R (V ⧸ N)) 0).1 second
  let : Module.Projective R (stageModule M (d+1)) := projective_first_syzygy_of_burch_quotient N burch P Q
    (fun f => by
      obtain ⟨l, hl⟩ := P.extend this f
      obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ l N.mkQ_surjective
      exact ⟨g.comp P.cover.ker.subtype, (LinearMap.ext fun x =>
        (LinearMap.congr_fun hg x.val).trans (LinearMap.congr_fun hl x))⟩) vanish
  let : Projective (stageModule M (d+1)) := (stageModule M (d+1)).projective_of_categoryTheory_projective
  exact ((finiteFreeSyzygy_stage M (d+1)).projectiveDimensionLE_shift_iff 0).2
    ((projective_iff_hasProjectiveDimensionLE_zero _).1 this)

/-- Either specified ideal branch occurs as the target of nonzero Ext in at
least one of any two adjacent degrees starting at degree three whenever
the source has projective dimension greater than one. -/
theorem nontrivial_ext_to_branch_of_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M]
    (hn : ¬ HasProjectiveDimensionLE M 1) (A : Ideal R) (ha : A = D.I ∨ A = D.J) (n : ℕ) :
    Nontrivial (Ext M (ModuleCat.of R A) (n+3)) ∨ Nontrivial (Ext M (ModuleCat.of R A) (n+4)) := by
  obtain ⟨I,J,orient,_,occ⟩ := alternating_ideal_retracts_of_decomposable_maximalIdeal D M hn
  have branch : A = I ∨ A = J := by rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact ha; exact ha.symm
  have notproj : ¬ Module.Projective R A := by rcases ha with rfl | rfl; exact D.ideal_not_projective; exact D.swap.ideal_not_projective
  have hit {k : ℕ} {K : ModuleCat.{u} R} (syz : IsFiniteFreeSyzygy M (k+1) K)
      (r : Nonempty (Retract (ModuleCat.of R A) K)) : Nontrivial (Ext M (ModuleCat.of R A) (k+1)) :=
    not_subsingleton_iff_nontrivial.mp (fun v => notproj (syz.projective_retract_of_ext_vanishing r.some v))
  let q := n / 2
  obtain ⟨_,_,s,t,r,u⟩ := occ q
  obtain ⟨_,_,s',_,r',_⟩ := occ (q+1)
  have parity : n = 2*q ∨ n = 2*q+1 := by dsimp [q]; omega
  rcases parity with even | odd
  · rcases branch with rfl | rfl
    · exact Or.inl (hit (by convert! s using 1; omega) r)
    · exact Or.inr (hit (by convert! t using 1; omega) u)
  · rcases branch with rfl | rfl
    · exact Or.inr (hit (by convert! s' using 1; omega) r')
    · exact Or.inl (hit (by convert! t using 1; omega) u)

/-- For two finite modules over a fiber product, two adjacent mixed Ext
vanishings force at least one projective dimension to be at most one under
the stated four ring-Ext vanishings for the source. -/
theorem projectiveDimensionLE_one_or_of_two_mixed_ext
    (D : MaximalIdealDecomposition R) (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N]
    (n : ℕ) (first : Subsingleton (Ext M N n)) (second : Subsingleton (Ext M N (n+1)))
    (hR : ∀ i, n < i → i ≤ n+4 → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    HasProjectiveDimensionLE M 1 ∨ HasProjectiveDimensionLE N 1 := by
  by_contra! h
  obtain ⟨A, B, orient, _, occ⟩ := alternating_ideal_retracts_of_decomposable_maximalIdeal D N h.2
  obtain ⟨K, _, syz, _, ⟨r⟩, _⟩ := occ 0
  have syz' : IsFiniteFreeSyzygy N 3 K := syz
  have branch : A = D.I ∨ A = D.J := orient.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
  have Z (i : ℕ) (lower : n ≤ i) (upper : i ≤ n+1) (van : Subsingleton (Ext M N i)) :
      Subsingleton (Ext M (ModuleCat.of R A) (i+3)) :=
    subsingleton_of_group_retract (r.map (extFunctorObj M _))
      (syz'.subsingleton_ext_target_shift M i van (fun k hi hb => hR k (by omega) (by omega)))
  rcases nontrivial_ext_to_branch_of_decomposable_maximalIdeal D M h.1 A branch n with a | b
  · exact not_subsingleton _ (Z n le_rfl (by omega) first)
  · exact not_subsingleton _ (Z (n+1) (by omega) le_rfl second)

/-- In degree at least two the mixed test is an equivalence if the ring-Ext
window includes the starting degree. -/
theorem two_mixed_ext_iff_of_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N]
    (n : ℕ) (hn : 2 ≤ n)
    (hR : ∀ i, n ≤ i → i ≤ n+4 → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    (Subsingleton (Ext M N n) ∧ Subsingleton (Ext M N (n+1))) ↔
      HasProjectiveDimensionLE M 1 ∨ HasProjectiveDimensionLE N 1 := by
  refine ⟨fun h => projectiveDimensionLE_one_or_of_two_mixed_ext D M N n h.1 h.2 (fun i hi => hR i hi.le), ?_⟩
  rintro (h | h)
  · exact ⟨HasProjectiveDimensionLT.subsingleton M 2 _ hn _, HasProjectiveDimensionLT.subsingleton M 2 _ (by omega) _⟩
  · exact ⟨subsingleton_ext_of_target_projectiveDimension_window M N 1 h n (fun j hl hu => hR j hl (by omega)),
      subsingleton_ext_of_target_projectiveDimension_window M N 1 h (n+1) (fun j hl hu => hR j (by omega) (by omega))⟩

end


section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] FiniteStage.finite

/-- The maximal ideal is a strong test module for projectivity. For a
minimal free cover, its kernel coordinates extend to maps into the maximal
ideal. The resulting matrix vanishes on the residue field; subtracting it
from the identity gives an invertible matrix that kills the kernel. -/
private theorem projective_of_ext_one_maximalIdeal (M : ModuleCat.{u} R) [Module.Finite R M]
    (van : Subsingleton (Ext M (ModuleCat.of R (maximalIdeal R)) 1)) : Module.Projective R M := by
  classical
  let P := minimalPresentation M
  let F := Fin P.rank → R
  let m := maximalIdeal R
  choose w hw using fun i => P.extend van (P.coordRad i)
  let h : F →ₗ[R] F := LinearMap.pi fun i => m.subtype.comp (w i)
  let g : F →ₗ[R] F := LinearMap.id - h
  have small (v : F) : h v ∈ radicalLayer R F := by
    let b := Pi.basisFun R (Fin P.rank)
    rw [← b.sum_repr (h v)]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem_smul (show b.repr (h v) i ∈ m from (w i v).property) trivial
  have inj : Function.Injective g := by
    apply (IsNoetherian.bijective_of_surjective_endomorphism g ?_).injective
    apply g.surjective_of_surjective_comp_mkQ m (ge_of_eq (ringJacobson_eq_maximalIdeal R))
    intro v
    obtain ⟨x,rfl⟩ := (radicalLayer R F).mkQ_surjective v
    refine ⟨x, (Submodule.Quotient.eq _).mpr ?_⟩
    change (x - h x) - x ∈ radicalLayer R F
    simpa only [sub_sub_cancel_left] using (radicalLayer R F).neg_mem (small x)
  have bot : P.cover.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply inj
    rw [map_zero]
    change x - h x = 0
    apply sub_eq_zero.mpr
    funext i
    exact (congrArg Subtype.val (LinearMap.congr_fun (hw i) ⟨x,hx⟩)).symm
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective P.cover ⟨LinearMap.ker_eq_bot.mp bot,P.onto⟩)

/-- A single Ext into the maximal ideal detects every bound on projective
dimension for finite modules over a Noetherian local ring. -/
theorem projectiveDimensionLE_iff_ext_maximalIdeal (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ Subsingleton (Ext M (ModuleCat.of R (maximalIdeal R)) (d+1)) := by
  refine ⟨fun _ => HasProjectiveDimensionLT.subsingleton M (d+1) _ le_rfl _, fun van => ?_⟩
  let syz := finiteFreeSyzygy_stage M d
  let K := stageModule M d
  let : Module.Projective R K := projective_of_ext_one_maximalIdeal K ((syz.ext_source_shift_iff _ 0).1 van)
  let : Projective K := K.projective_of_categoryTheory_projective
  exact (syz.projectiveDimensionLE_shift_iff 0).2 ((projective_iff_hasProjectiveDimensionLE_zero K).1 this)

/-- A finite module of finite projective dimension over a local fiber
product has projective dimension at most one. -/
theorem projectiveDimensionLE_one_of_finite_pd_decomposable_maximalIdeal
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M]
    {b : ℕ} (pd : HasProjectiveDimensionLE M b) : HasProjectiveDimensionLE M 1 := by
  apply (projectiveDimensionLE_one_iff_even_ext_of_decomposable_maximalIdeal D M b).2
  exact ⟨HasProjectiveDimensionLT.subsingleton M (b+1) _ (by omega) _,
    fun i hi _ => HasProjectiveDimensionLT.subsingleton M (b+1) _ (by omega) _⟩

/-- Over a local fiber product a single arbitrary Ext degree at least two
against the maximal ideal detects projective dimension at most one. -/
theorem projectiveDimensionLE_one_iff_ext_maximalIdeal_of_decomposable
    (D : MaximalIdealDecomposition R) (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    HasProjectiveDimensionLE M 1 ↔ Subsingleton (Ext M (ModuleCat.of R (maximalIdeal R)) (n+2)) :=
  ⟨fun _ => HasProjectiveDimensionLT.subsingleton M 2 _ (by omega) _, fun van =>
    projectiveDimensionLE_one_of_finite_pd_decomposable_maximalIdeal D M ((projectiveDimensionLE_iff_ext_maximalIdeal M (n+1)).2 van)⟩

end


/-- Finite constructions in the thick subcategory of modules generated by G.
The index counts, along a longest branch, the steps that form a kernel or
cokernel. Extensions and direct summands do not shift Ext degrees.
For the unindexed two-out-of-three and summand conditions see R. Takahashi,
*Solid generators in module categories and applications*, Definition 2.1,
https://www.math.nagoya-u.ac.jp/~takahashi/thgen4.pdf . -/
inductive InThickModuleClosure {R : Type u} [Ring R] (G : ModuleCat.{u} R) :
    ℕ → ModuleCat.{u} R → Prop where
  | ofAdd {T} (h : summandsOfFiniteSums G T) : InThickModuleClosure G 0 T
  | extension {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) {a b : ℕ}
      (left : InThickModuleClosure G a S.X₁) (right : InThickModuleClosure G b S.X₃) :
      InThickModuleClosure G (max a b) S.X₂
  | kernel {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) {a b : ℕ}
      (middle : InThickModuleClosure G a S.X₂) (right : InThickModuleClosure G b S.X₃) :
      InThickModuleClosure G (max a b + 1) S.X₁
  | cokernel {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) {a b : ℕ}
      (left : InThickModuleClosure G a S.X₁) (middle : InThickModuleClosure G b S.X₂) :
      InThickModuleClosure G (max a b + 1) S.X₃
  | summand {Y Z} {a : ℕ} (r : Retract Y Z) (built : InThickModuleClosure G a Z) :
      InThickModuleClosure G a Y

/-- A finite thick construction transports a window on its generator to
the central degree on its target. The window can start in degree zero. -/
theorem InThickModuleClosure.subsingleton_ext_of_window {R : Type u} [Ring R] {G T : ModuleCat.{u} R}
    {c : ℕ} (built : InThickModuleClosure G c T) (X : ModuleCat.{u} R) (n : ℕ) (hn : c ≤ n)
    (van : ∀ j, n ≤ j+c → j ≤ n+c → Subsingleton (Ext X G j)) : Subsingleton (Ext X T n) := by
  induction built generalizing n with
  | ofAdd h => exact subsingleton_ext_of_summandsOfFiniteSums X h n (van n (by omega) (by omega))
  | extension ex _ _ left right =>
    have := left n (by omega) (fun j lo hi => van j (by omega) (by omega))
    have := right n (by omega) (fun j lo hi => van j (by omega) (by omega))
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₂ X ex x (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  | kernel ex _ _ middle right =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    apply (subsingleton_ext_iff_of_shortExact_target X ex i
      (middle i (by omega) (fun j lo hi => van j (by omega) (by omega)))
      (middle (i+1) (by omega) (fun j lo hi => van j (by omega) (by omega)))).2
    exact right i (by omega) (fun j lo hi => van j (by omega) (by omega))
  | cokernel ex _ _ left middle =>
    apply (subsingleton_ext_iff_of_shortExact_target X ex n
      (middle n (by omega) (fun j lo hi => van j (by omega) (by omega)))
      (middle (n+1) (by omega) (fun j lo hi => van j (by omega) (by omega)))).1
    exact left (n+1) (by omega) (fun j lo hi => van j (by omega) (by omega))
  | summand r _ ih => exact subsingleton_of_group_retract (r.map (extFunctorObj X n)) (ih n hn van)

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- A construction of the maximal ideal from G converts a finite window
on G into an explicit bound on the projective dimension of any finite X. -/
theorem projectiveDimensionLE_of_thick_maximalIdeal_window (X G : ModuleCat.{u} R) [Module.Finite R X]
    {c : ℕ} (built : InThickModuleClosure G c (ModuleCat.of R (maximalIdeal R))) (d : ℕ) (hd : c ≤ d+1)
    (van : ∀ j, d+1 ≤ j+c → j ≤ d+1+c → Subsingleton (Ext X G j)) : HasProjectiveDimensionLE X d :=
  (projectiveDimensionLE_iff_ext_maximalIdeal X d).2 (built.subsingleton_ext_of_window X (d+1) hd van)

/-- The same construction for a Burch submodule needs one additional degree. -/
theorem projectiveDimensionLE_of_thick_burch_window (X G : ModuleCat.{u} R) [Module.Finite R X]
    {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V) (burch : IsBurchSubmodule N)
    {c : ℕ} (built : InThickModuleClosure G c (ModuleCat.of R N)) (d : ℕ) (hd : c ≤ d+1)
    (van : ∀ j, d+1 ≤ j+c → j ≤ d+2+c → Subsingleton (Ext X G j)) : HasProjectiveDimensionLE X d :=
  (projectiveDimensionLE_iff_two_ext_burch X N burch d).2
    ⟨built.subsingleton_ext_of_window X (d+1) hd (fun j lo hi => van j lo (by omega)),
      built.subsingleton_ext_of_window X (d+2) (by omega) (fun j lo hi => van j (by omega) hi)⟩

/-- In a counterexample the thick subcategory generated by R and M
cannot contain the maximal ideal or any Burch submodule. -/
theorem counterexample_excludes_thick_test_modules (M : ModuleCat.{u} R) [Module.Finite R M]
    (hnp : ¬ Module.Projective R M) (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : ∀ i > 0, Subsingleton (Ext M M i)) (c : ℕ) :
    (¬ InThickModuleClosure (ModuleCat.of R R ⊞ M) c (ModuleCat.of R (maximalIdeal R))) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module R V] (N : Submodule R V), IsBurchSubmodule N →
      ¬ InThickModuleClosure (ModuleCat.of R R ⊞ M) c (ModuleCat.of R N)) := by
  have v (j : ℕ) (hj : 0 < j) : Subsingleton (Ext M (ModuleCat.of R R ⊞ M) j) := by
    have := hR j hj
    have := hM j hj
    exact Ext.addEquivBiprod.injective.subsingleton
  have bad : ¬ HasProjectiveDimensionLE M c := fun pd =>
    hnp ((projective_iff_ext_vanishing_of_projectiveDimensionLE M c pd).2 (fun i hi _ => hR i hi))
  exact ⟨fun built => bad (projectiveDimensionLE_of_thick_maximalIdeal_window M _ built c (by omega)
    (fun j lo _ => v j (by omega))), fun N burch built =>
    bad (projectiveDimensionLE_of_thick_burch_window M _ N burch built c (by omega) (fun j lo _ => v j (by omega)))⟩

/-- A high syzygy of the residue field in the thick closure of G tests
projective dimension. The choice of center d+t+1 pays for the t target
shifts; the construction of the syzygy contributes a window of radius c. -/
theorem projectiveDimensionLE_of_thick_residue_syzygy_window (M G : ModuleCat.{u} R) [Module.Finite R M]
    {K : ModuleCat.{u} R} {c t : ℕ} (syz : IsFiniteFreeSyzygy (ModuleCat.of R (ResidueField R)) t K)
    (built : InThickModuleClosure G c K) (d : ℕ) (hd : c ≤ d+1+t)
    (hR : ∀ i, d+1 ≤ i → i ≤ d+1+t → Subsingleton (Ext M (ModuleCat.of R R) i))
    (van : ∀ j, d+1+t ≤ j+c → j ≤ d+1+t+c → Subsingleton (Ext M G j)) : HasProjectiveDimensionLE M d :=
  (projectiveDimensionLE_iff_ext_residueField M d).2
    ((ext_target_shift syz M (d+1) hR).1 (built.subsingleton_ext_of_window M _ hd van))

/-- Sufficient generation condition for generalized ARC. Dao–Kobayashi–Takahashi,
*Burch ideals and Burch rings*, Proposition 7.6, https://arxiv.org/abs/1905.02310 ,
place a syzygy of the residue field in the resolving closure of any module of
infinite projective dimension over a Burch local ring. The implication below
uses only its weaker thick-closure consequence, supplied as a hypothesis. -/
theorem generalizedAuslanderReiten_of_thick_residue_syzygies
    (generation : ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
      (∀ b : ℕ, ¬ HasProjectiveDimensionLE M b) →
      ∃ (c t : ℕ) (K : ModuleCat.{u} R), IsFiniteFreeSyzygy (ModuleCat.of R (ResidueField R)) t K ∧
        InThickModuleClosure (ModuleCat.of R R ⊞ M) c K) : SatisfiesGeneralizedAuslanderReiten R := by
  intro M _ d hR hM
  have finite : ∃ b : ℕ, HasProjectiveDimensionLE M b := by
    by_contra! inf
    obtain ⟨c,t,K,syz,built⟩ := generation M inf
    apply inf (d+c)
    apply projectiveDimensionLE_of_thick_residue_syzygy_window M _ syz built (d+c) (by omega)
      (fun j lo _ => hR j (by omega))
    intro j lo _
    have := hM j (by omega)
    have := hR j (by omega)
    exact Ext.addEquivBiprod.injective.subsingleton
  obtain ⟨b, bound⟩ := finite
  have descend (k : ℕ) : HasProjectiveDimensionLE M (d+k) → HasProjectiveDimensionLE M d := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih ((projectiveDimensionLE_iff_top_ext_ring M (d+k) h).2 (hR _ (by omega)))
  exact descend b (hasProjectiveDimensionLT_of_ge M (b+1) (d+b+1) (by omega))

end


/-- In the long Ext sequence of a short exact sequence, the middle term
vanishes at n+1 precisely when the preceding boundary is onto and the
following boundary is injective. -/
theorem subsingleton_ext_middle_iff_boundary {R : Type u} [Ring R]
    (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) (n : ℕ) :
    Subsingleton (Ext X S.X₂ (n+1)) ↔
      Function.Surjective (ex.extClass.postcomp X (rfl : n+1 = n+1)) ∧
      Function.Injective (ex.extClass.postcomp X (rfl : (n+1)+1 = n+2)) := by
  let step (i : ℕ) := ex.extClass.postcomp X (rfl : i+1=i+1)
  constructor
  · intro van
    refine ⟨fun z => Ext.covariant_sequence_exact₁ X ex z (Subsingleton.elim _ _) rfl, ?_⟩
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₃ X ex z rfl hz
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  · rintro ⟨onto,inj⟩
    apply subsingleton_of_forall_eq 0
    intro x
    have zero : x.comp (Ext.mk₀ S.g) (add_zero _) = 0 := by
      apply inj
      change (x.comp (Ext.mk₀ S.g) (add_zero (n+1))).comp ex.extClass rfl = step (n+1) 0
      rw [map_zero, Ext.comp_assoc_of_second_deg_zero, ex.comp_extClass, Ext.comp_zero]
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₂ X ex x zero
    obtain ⟨z,hz⟩ := onto y
    change z.comp ex.extClass rfl = y at hz
    rw [← hz, Ext.comp_assoc_of_third_deg_zero, ex.extClass_comp, Ext.comp_zero]

/-- Paired vanishings are a three-map test: surjective, bijective, injective. -/
theorem two_ext_middle_iff_three_boundaries {R : Type u} [Ring R]
    (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)} (ex : S.ShortExact) (n : ℕ) :
    (Subsingleton (Ext X S.X₂ (n+1)) ∧ Subsingleton (Ext X S.X₂ (n+2))) ↔
    (let δ (i : ℕ) := ex.extClass.postcomp X (rfl : i+1=i+1)
     Function.Surjective (δ n) ∧ Function.Bijective (δ (n+1)) ∧ Function.Injective (δ (n+2))) := by
  rw [subsingleton_ext_middle_iff_boundary X ex n, subsingleton_ext_middle_iff_boundary X ex (n+1)]
  exact ⟨fun h => ⟨h.1.1, ⟨h.1.2,h.2.1⟩,h.2.2⟩, fun h => ⟨⟨h.1,h.2.1.1⟩,h.2.1.2,h.2.2⟩⟩

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- For a module of Loewy length at most two these boundary maps connect
Ext groups with semisimple coefficients, so their sizes are Betti numbers
weighted by the lengths of the two layers. -/
private theorem ext_length_into_residue_layers (X V : ModuleCat.{u} R) [Module.Finite R V]
    (kill : Module.IsTorsionBySet R V (maximalIdeal R)) (n : ℕ) :
    Module.length R (Ext X V n) = (layerLength R V : ℕ∞) * Module.length R (Ext X (ModuleCat.of R (ResidueField R)) n) := by
  classical
  let k := ModuleCat.of R (ResidueField R)
  let Y (_ : Fin (layerLength R V)) := k
  obtain ⟨iso⟩ := residue_power_iso V kill
  let e := iso ≪≫ (ModuleCat.biproductIsoPi Y).symm
  let E := ((linearExtFunctorObj R X n).mapIso e).toLinearEquiv
  let D : Ext X (biproduct Y) n ≃ₗ[R] (Fin (layerLength R V) → Ext X k n) :=
    { Ext.addEquivBiproduct X (biproduct.isBilimit Y) n with
      map_smul' := fun r z => funext fun i => Ext.smul_comp _ _ (add_zero n) _ }
  exact (E.trans D).length_eq.trans (by simp [k])

/-- A single Ext vanishing into a two-layer module imposes inequalities on
three adjacent Betti numbers of an arbitrary finite source. -/
theorem betti_bounds_of_short_target_ext (X T : ModuleCat.{u} R) [Module.Finite R T]
    (short : maximalIdeal R ^ 2 ≤ Module.annihilator R T) (n : ℕ)
    (van : Subsingleton (Ext X T (n+1))) :
    let a := Module.length R (T ⧸ (maximalIdeal R • (⊤ : Submodule R T)))
    let b := Module.length R ↥(maximalIdeal R • (⊤ : Submodule R T) : Submodule R T)
    let β (i : ℕ) := Module.length R (Ext X (ModuleCat.of R (ResidueField R)) i)
    b * β (n+1) ≤ a * β n ∧ a * β (n+1) ≤ b * β (n+2) := by
  let N := radicalLayer R T
  let Q := ModuleCat.of R (T ⧸ N)
  let L := ModuleCat.of R N
  let S := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
  have ex := ModuleCat.shortComplex_shortExact S (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective
  obtain ⟨onto,inj⟩ := (subsingleton_ext_middle_iff_boundary X ex n).1 van
  have lo := Module.length_le_of_surjective (ex.extClass.postcompOfLinear R X (rfl : n+1=n+1)) onto
  have hi := Module.length_le_of_injective (ex.extClass.postcompOfLinear R X (rfl : (n+1)+1=n+2)) inj
  change Module.length R (Ext X L (n+1)) ≤ Module.length R (Ext X Q n) at lo
  change Module.length R (Ext X Q (n+1)) ≤ Module.length R (Ext X L (n+2)) at hi
  have sr := (short_iff_annihilator T).2 short
  let : IsArtinian R T := artinian_of_two_layers T sr
  have topLen : (layerLength R Q : ℕ∞) = Module.length R Q := ENat.natCast_toNat Module.length_ne_top
  have radLen : (layerLength R L : ℕ∞) = Module.length R L := ENat.natCast_toNat Module.length_ne_top
  rw [ext_length_into_residue_layers X L (radical_killed sr), ext_length_into_residue_layers X Q (top_killed T),
    topLen,radLen] at lo hi
  exact ⟨lo,hi⟩

/-- Adjacent vanishings force an exact ratio of consecutive Betti numbers.
This is a necessary numerical condition on the center of the three-map test. -/
theorem betti_equality_of_two_short_target_ext (X T : ModuleCat.{u} R) [Module.Finite R T]
    (short : maximalIdeal R ^ 2 ≤ Module.annihilator R T) (n : ℕ)
    (first : Subsingleton (Ext X T (n+1))) (second : Subsingleton (Ext X T (n+2))) :
    Module.length R (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) *
      Module.length R (Ext X (ModuleCat.of R (ResidueField R)) (n+1)) =
    Module.length R ↥(maximalIdeal R • (⊤ : Submodule R T) : Submodule R T) *
      Module.length R (Ext X (ModuleCat.of R (ResidueField R)) (n+2)) :=
  le_antisymm (betti_bounds_of_short_target_ext X T short n first).2
    (betti_bounds_of_short_target_ext X T short (n+1) second).1

/-- For an ARC module, the only missing three-map test uses the *fixed*
quotient T=M/m²M and the sequence 0 → mT → T → T/mT → 0. -/
theorem projective_iff_three_layer_boundaries (M : ModuleCat.{u} R) [Module.Finite R M]
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) (hM : ∀ i > 0, Subsingleton (Ext M M i)) :
    Module.Projective R M ↔
      (let T := ModuleCat.of R (M ⧸ (maximalIdeal R ^ 2 • (⊤ : Submodule R M)))
       let N := maximalIdeal R • (⊤ : Submodule R T)
       let S := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
       let ex := ModuleCat.shortComplex_shortExact S (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective
       let δ (i : ℕ) := ex.extClass.postcomp M (rfl : i+1=i+1)
       ∃ n : ℕ, Function.Surjective (δ n) ∧ Function.Bijective (δ (n+1)) ∧ Function.Injective (δ (n+2))) := by
  rw [projective_iff_two_ext_self_mod_maximalIdeal_sq M hR hM]
  dsimp only
  apply exists_congr
  intro n
  let T := ModuleCat.of R (M ⧸ (maximalIdeal R ^ 2 • (⊤ : Submodule R M)))
  let N := maximalIdeal R • (⊤ : Submodule R T)
  let S := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
  exact two_ext_middle_iff_three_boundaries M
    (ModuleCat.shortComplex_shortExact S (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective) n
end


/-- Exact one-degree-coefficient reduction of the full problem, equivalent
to the residue-field test over every Noetherian local ring. -/
theorem general_iff_local_maximalIdeal_ext :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (M : Type u) [AddCommGroup M]
      [Module R M] [Module.Finite R M], CommutativeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : ModuleCat.{u} R) [Module.Finite R M],
      (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) →
      (∀ i > 0, Subsingleton (Ext M M i)) →
      ∃ n : ℕ, Subsingleton (Ext M (ModuleCat.of R (maximalIdeal R)) (n+1))) := by
  rw [general_iff_local_residue_field_vanishing]
  constructor <;> intro H R _ _ _ M _ hR hM <;> obtain ⟨n, van⟩ := H R M hR hM
  · exact ⟨n, (projectiveDimensionLE_iff_ext_maximalIdeal M n).1 ((projectiveDimensionLE_iff_ext_residueField M n).2 van)⟩
  · exact ⟨n, (projectiveDimensionLE_iff_ext_residueField M n).1 ((projectiveDimensionLE_iff_ext_maximalIdeal M n).2 van)⟩


section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- Ext into an Artinian module remains Artinian in every degree when the
source is finite. Dimension shifting reduces to a submodule of a finite power. -/
theorem isArtinian_ext_of_artinian_target (X T : ModuleCat.{u} R) [Module.Finite R X]
    [IsArtinian R T] (n : ℕ) : IsArtinian R (Ext X T n) := by
  induction n generalizing X with
  | zero =>
    let e : Ext X T 0 ≃ₗ[R] (X →ₗ[R] T) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let := hom_artinian_of_finite_source X T
    exact e.isArtinian_iff.2 inferInstance
  | succ n ih =>
    obtain ⟨r,f,hf⟩ := Module.Finite.exists_fin' R X
    let ex := LinearMap.shortExact_shortComplexKer hf
    let := ih (ModuleCat.of R f.ker)
    exact isArtinian_of_surjective _ (ex.extClass.precompOfLinear R T (Nat.add_comm 1 n))
      (precomp_extClass_surjective_of_projective_X₂ T ex n)

variable [IsLocalRing R]

/-- If a nonzero module killed by m² has zero Ext from a finite source in
degree n+1, the Betti numbers of the source are log-convex at that degree.
Thus strict log-concavity rules out vanishing for every such target at once. -/
theorem betti_log_convex_of_short_target_ext (X T : ModuleCat.{u} R) [Module.Finite R X] [Module.Finite R T]
    [Nontrivial T] (short : maximalIdeal R ^ 2 ≤ Module.annihilator R T) (n : ℕ)
    (van : Subsingleton (Ext X T (n+1))) :
    let β (i : ℕ) := (Module.length R (Ext X (ModuleCat.of R (ResidueField R)) i)).toNat
    β (n+1) * β (n+1) ≤ β n * β (n+2) := by
  let k := ModuleCat.of R (ResidueField R)
  let N := radicalLayer R T
  let Q := ModuleCat.of R (T ⧸ N)
  let : IsArtinian R T := artinian_of_two_layers T ((short_iff_annihilator T).2 short)
  let : IsArtinian R k := isArtinian_of_surjective_algebraMap (R := ResidueField R) (M := ResidueField R) (residue_surjective (R := R))
  let (j : ℕ) : IsArtinian R (Ext X k j) := isArtinian_ext_of_artinian_target X k j
  let a := layerLength R Q
  let b := layerLength R N
  let β (i : ℕ) := layerLength R (Ext X k i)
  have ha : 0 < a := by
    change 0 < layerLength R (T ⧸ radicalLayer R T)
    rw [length_top_of_minimal_cover T]
    exact (minimalPresentation T).rank_pos
  obtain ⟨l,r⟩ := betti_bounds_of_short_target_ext X T short n van
  have topfin : Module.length R Q ≠ ⊤ := Module.length_ne_top
  have radfin : Module.length R N ≠ ⊤ := Module.length_ne_top
  have fin (j : ℕ) : Module.length R (Ext X k j) ≠ ⊤ := Module.length_ne_top
  have L : b * β (n+1) ≤ a * β n := by
    have z := ENat.toNat_le_toNat l (WithTop.mul_ne_top topfin (fin n))
    simpa only [ENat.toNat_mul] using z
  have U : a * β (n+1) ≤ b * β (n+2) := by
    have z := ENat.toNat_le_toNat r (WithTop.mul_ne_top radfin (fin (n+2)))
    simpa only [ENat.toNat_mul] using z
  change β (n+1) * β (n+1) ≤ β n * β (n+2)
  by_cases zero : b = 0
  · rw [zero, zero_mul] at U
    have eq : β (n+1) = 0 := by rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero U) with e | e <;> omega
    simp [eq]
  · refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos ha (Nat.pos_of_ne_zero zero))
    calc
        (a*b) * (β (n+1) * β (n+1)) = (b * β (n+1)) * (a * β (n+1)) := by ring
        _ ≤ (a * β n) * (b * β (n+2)) := Nat.mul_le_mul L U
        _ = (a*b) * (β n * β (n+2)) := by ring

/-- Strict log-concavity at degree n+1 obstructs the actual fixed
two-layer quotient in the ARC criterion, with no condition on its lengths. -/
theorem nontrivial_ext_self_mod_square_of_betti_peak (M : ModuleCat.{u} R) [Module.Finite R M]
    [Nontrivial M] (n : ℕ)
    (peak : let β (i : ℕ) := (Module.length R (Ext M (ModuleCat.of R (ResidueField R)) i)).toNat
            β n * β (n+2) < β (n+1) * β (n+1)) :
    Nontrivial (Ext M (ModuleCat.of R (M ⧸ (maximalIdeal R ^ 2 • (⊤ : Submodule R M)))) (n+1)) := by
  let m := maximalIdeal R
  let N := m ^ 2 • (⊤ : Submodule R M)
  let T := ModuleCat.of R (M ⧸ N)
  have short : m ^ 2 ≤ Module.annihilator R T := by
    intro a ha
    apply Module.mem_annihilator.mpr
    intro x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.smul_mem_smul ha trivial)
  have nonzero : N ≠ ⊤ := by
    intro eqn
    have bound : (⊤ : Submodule R M) ≤ m • (⊤ : Submodule R M) :=
      eqn.ge.trans (Submodule.smul_mono_left (Ideal.pow_le_self (I := m) (by decide : 2 ≠ 0)))
    exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson m ⊤ (IsNoetherian.noetherian _) bound
      (le_of_eq (ringJacobson_eq_maximalIdeal R).symm))
  let : Nontrivial T := (Submodule.Quotient.nontrivial_iff (p := N)).2 nonzero
  exact not_subsingleton_iff_nontrivial.mp fun van => (not_le_of_gt peak) (betti_log_convex_of_short_target_ext M T short n van)

end

end MyFirstLean.AuslanderReiten
end

section
/-!
# The local Auslander–Reiten conjecture

The residue-field tests below use the complete local and indecomposable reductions
in `MyFirstLean.Basic`. For a positive syzygy with a finite resolution by add(V),
one can test a bounded interval of Ext instead. See Yang, Ma and Liu,
[arXiv:2601.12702v2](https://arxiv.org/html/2601.12702v2), Definitions 3.3 and 3.5.
For the finite self-Ext bound for Igusa-Todorov Artin algebras, see Zhang and Zhou,
[arXiv:2609.14453v3](https://arxiv.org/html/2609.14453v3), Theorem I.
The theorem on common summands uses the ordinary syzygy comparison in Basic
inspired by Slaftsos and Vitória, [arXiv:2602.22986v1](https://arxiv.org/html/2602.22986v1), §2.4.
-/



namespace MyFirstLean.AuslanderReiten

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits IsLocalRing

universe u

section LocalFree

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- The local Auslander–Reiten conjecture for the pair `R`, `M`. -/
def LocalFreeAuslanderReiten (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [IsLocalRing R] : Prop :=
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
  Module.Free R M

/-- If all positive Ext groups from `M` to the ring vanish, a single positive
Ext vanishing into the residue field forces freeness. -/
theorem free_of_ext_residueField (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hk : Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (n + 1))) : Module.Free R M := by
  by_contra hnf
  exact (not_subsingleton_iff_nontrivial.mpr (nontrivial_ext_residueField_of_nonfree M hMR hnf n)) hk

/-- The remaining local conjecture is exactly the assertion that the two Ext
hypotheses force at least one positive Ext group into the residue field to vanish. -/
theorem localFree_iff_exists_residueField_vanishing (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M] :
    LocalFreeAuslanderReiten R M ↔
      (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
      (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
      ∃ n : ℕ, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R (ResidueField R)) (n + 1)) := by
  constructor
  · intro H hMR hMM
    let : Module.Free R M := H hMR hMM
    exact ⟨0, Ext.subsingleton_of_projective _ _ 0⟩
  · intro H hMR hMM
    obtain ⟨n, hn⟩ := H hMR hMM
    exact free_of_ext_residueField (ModuleCat.of R M) n hMR hn

/-- The local conjecture holds if the residue field is a direct summand of a
finite direct sum of copies of a syzygy of `M`. -/
theorem localFree_of_residueField_summand_of_syzygy (M : ModuleCat.{u} R) [Module.Finite R M]
    {d : ℕ} {K : ModuleCat.{u} R} (hK : IsFiniteFreeSyzygy M d K)
    (hk : summandsOfFiniteSums K (ModuleCat.of R (ResidueField R))) :
    LocalFreeAuslanderReiten R M := by
  intro hMR hMM
  apply free_of_ext_residueField M d hMR
  exact subsingleton_ext_of_summandsOfFiniteSums M hk (d + 1)
    ((hK.ext_vanishing hMR hMM).1 (d + 1) (Nat.lt_succ_self d))

/-- For the local conjecture it suffices to obtain one positive residue-field Ext
vanishing on noncyclic reflexive modules free off the closed point at depth zero.
The cyclic case already follows from vanishing of the first self-Ext group. -/
theorem localFree_iff_depth_zero_noncyclic_residueField :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [IsLocalRing R],
      LocalFreeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M],
        FreeOnPuncturedSpectrum R M → ¬ Module.IsPrincipal R M →
        (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) →
        (∀ i > 0, Subsingleton (Ext M M i)) →
        ∃ n : ℕ, Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (n + 1))) := by
  constructor
  · intro H R _ _ _ _ M _ _ _ _
    exact (localFree_iff_exists_residueField_vanishing M).1 (H R M)
  · intro H R _ _ M _ _ _ _ hMR hMM
    apply commutative_iff_local_free.1 _ R M hMR hMM
    apply commutative_iff_depth_zero_reflexive_punctured_noncyclic.2
    intro A _ _ _ hdepth X _ _ hpun hnc hXA hXX
    obtain ⟨n, hn⟩ := H A hdepth X hpun hnc hXA hXX
    let : Module.Free A X := free_of_ext_residueField X n hXA hn
    infer_instance

/-- Failure of the local conjecture produces a nonfree module in the reduced class.
All its positive Ext groups into the residue field are nonzero, and no finite sum
of copies of any finite free syzygy has the residue field as a direct summand. -/
theorem exists_depth_zero_counterexample_of_not_localFree
    (bad : ¬ ∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [IsLocalRing R],
      LocalFreeAuslanderReiten R M) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsNoetherianRing R) (_ : IsLocalRing R)
      (M : ModuleCat.{u} R) (_ : Module.Finite R M) (_ : Module.IsReflexive R M),
      (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) ∧ FreeOnPuncturedSpectrum R M ∧
      ¬ Module.IsPrincipal R M ∧ ¬ Module.Free R M ∧
      (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) ∧
      (∀ i > 0, Subsingleton (Ext M M i)) ∧
      (∀ n : ℕ, Nontrivial (Ext M (ModuleCat.of R (ResidueField R)) (n + 1))) ∧
      ∀ (d : ℕ) (K : ModuleCat.{u} R), IsFiniteFreeSyzygy M d K →
        ¬ summandsOfFiniteSums K (ModuleCat.of R (ResidueField R)) := by
  classical
  have witness := mt localFree_iff_depth_zero_noncyclic_residueField.2 bad
  simp only [Classical.not_imp, not_forall, not_exists] at witness
  obtain ⟨R, _, _, _, hdepth, M, _, _, hpun, hnc, hMR, hMM, hk⟩ := witness
  have hnf : ¬ Module.Free R M := by
    intro hfree
    exact hk 0 (Ext.subsingleton_of_projective M _ 0)
  refine ⟨R, inferInstance, inferInstance, inferInstance, M, inferInstance, inferInstance,
    hdepth, hpun, hnc, hnf, hMR, hMM, fun n => not_subsingleton_iff_nontrivial.mp (hk n), ?_⟩
  intro d K hK hsum
  exact hnf (localFree_of_residueField_summand_of_syzygy M hK hsum hMR hMM)

/-- At a fixed local ring, the projective and free conclusions of ARC
are equivalent under the same two Ext hypotheses. -/
theorem localFree_iff_commutative (M : ModuleCat.{u} R) [Module.Finite R M] :
    LocalFreeAuslanderReiten R M ↔ CommutativeAuslanderReiten R M := by
  constructor
  · intro H hR hM
    let : Module.Free R M := H hR hM
    infer_instance
  · intro H hR hM
    let : Module.Projective R M := H hR hM
    exact Module.free_of_flat_of_isLocalRing

/-- Completion and the reduction to depth zero give a residue-field target
over complete local rings. Freeness is assumed only on the punctured spectrum. -/
theorem localFree_iff_complete_depth_zero_residueField :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : ModuleCat.{u} R) [Module.Finite R M], LocalFreeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [IsAdicComplete (maximalIdeal R) R], (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M], FreeOnPuncturedSpectrum R M →
        (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) →
        (∀ i > 0, Subsingleton (Ext M M i)) →
        ∃ n : ℕ, Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (n + 1))) := by
  constructor
  · intro H R _ _ _ _ _ M _ _
    exact (localFree_iff_exists_residueField_vanishing M).1 (H R M)
  · intro H R _ _ _ M _
    apply (localFree_iff_commutative M).2
    apply commutative_iff_complete_depth_zero_punctured.2 _ R M
    intro A _ _ _ _ hd X _ hpun
    apply (localFree_iff_commutative X).1
    exact (localFree_iff_exists_residueField_vanishing X).2 (H A hd X hpun)

/-- A second residue-field reduction uses indecomposability and infinite
projective dimension of the dual and endomorphism module. -/
theorem localFree_iff_indecomposable_infinite_pd_residueField :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : ModuleCat.{u} R) [Module.Finite R M], LocalFreeAuslanderReiten R M) ↔
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      (∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.IsReflexive R M],
        FreeOnPuncturedSpectrum R M → Indecomposable M → ¬ Module.IsPrincipal R M →
        Module.annihilator R (maximalIdeal R) ≤ Module.annihilator R M →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.Dual R M)) d) →
        (∀ d : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (Module.End R M)) d) →
        (∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) →
        (∀ i > 0, Subsingleton (Ext M M i)) →
        ∃ n : ℕ, Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (n + 1))) := by
  constructor
  · intro H R _ _ _ _ M _ _ _ _ _ _ _ _
    exact (localFree_iff_exists_residueField_vanishing M).1 (H R M)
  · intro H R _ _ _ M _
    apply (localFree_iff_commutative M).2
    apply commutative_iff_depth_zero_indecomposable_infinite_pd.2 _ R M
    intro A _ _ _ hd X _ _ hpun hind hnc hsoc hdual hend
    apply (localFree_iff_commutative X).1
    exact (localFree_iff_exists_residueField_vanishing X).2 (H A hd X hpun hind hnc hsoc hdual hend)

/-- Given a length-m add(V)-resolution of the s-th syzygy, the finite Ext
test from Basic is equivalent to the local residue-field test. -/
theorem exists_residueField_vanishing_iff_ext_window {M K : ModuleCat.{u} R} [Module.Finite R M]
    (V : ModuleCat.{u} R) {s m : ℕ} (hK : IsFiniteFreeSyzygy M s K) (hs : 0 < s)
    (hres : (summandsOfFiniteSums V).hasFiniteResolutionOfLength m K)
    (hR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) :
    (∃ n : ℕ, Subsingleton (Ext M (ModuleCat.of R (ResidueField R)) (n + 1))) ↔
      ∀ j, s ≤ j → j ≤ s + m → Subsingleton (Ext M V j) := by
  rw [← projective_iff_ext_window_of_syzygy_resolution V hK hs hres (fun i hi _ => hR i hi)]
  constructor
  · rintro ⟨n, hn⟩
    let := free_of_ext_residueField M n hR hn
    infer_instance
  · intro hp
    have : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, Ext.subsingleton_of_projective M _ 0⟩

omit [IsNoetherianRing R] in
/-- If the witness also has a length-t resolution by add(R ⊕ M), self-Ext
in degrees s through s+m+t tests freeness under the stated ring Ext bound. -/
theorem free_iff_self_ext_window_of_resolved_witness {M K V : ModuleCat.{u} R} [Module.Finite R M]
    {s m t : ℕ} (hK : IsFiniteFreeSyzygy M s K) (hs : 0 < s)
    (hres : (summandsOfFiniteSums V).hasFiniteResolutionOfLength m K)
    (hV : (summandsOfFiniteSums (ModuleCat.of R R ⊞ M)).hasFiniteResolutionOfLength t V)
    (hR : ∀ i, 0 < i → i ≤ s + m + t → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Free R M ↔ ∀ i, s ≤ i → i ≤ s + m + t → Subsingleton (Ext M M i) := by
  rw [← projective_iff_self_ext_window_of_resolved_witness hK hs hres hV hR]
  exact ⟨fun _ => inferInstance, fun _ => Module.free_of_flat_of_isLocalRing⟩

omit [IsNoetherianRing R] in
/-- A common finite direct summand of two syzygies must be free when self-Ext
vanishes in their degree difference and the intervening Ext into R vanishes. -/
theorem free_common_summand_of_syzygies {M A B P : ModuleCat.{u} R} [Module.Finite R P]
    {a b : ℕ} (hA : IsFiniteFreeSyzygy M a A) (hB : IsFiniteFreeSyzygy M (b + 1) B)
    (hab : a < b + 1) (sA : Retract P A) (sB : Retract P B)
    (hR : ∀ i, b + 1 - a ≤ i → i ≤ b + 1 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : Subsingleton (Ext M M (b + 1 - a))) : Module.Free R P := by
  by_contra hnf
  have hnp : ¬ Module.Projective R P := fun _ => hnf Module.free_of_flat_of_isLocalRing
  exact (not_subsingleton_iff_nontrivial.mpr
    (nontrivial_self_ext_of_common_syzygy_summand hA hB hab sA sB hnp hR)) hM

end LocalFree

/-! ## Rank-two local algebras and tests with restricted coefficients

The quadratic algebra results use the coefficient pairing of Espinoza–Im–Khovanov
[arXiv:2502.04502v2](https://arxiv.org/html/2502.04502v2) and the ordinary Ext
comparisons in Basic. For regular local bases the homological bound comes from
[Stacks, Proposition 10.110.1](https://stacks.math.columbia.edu/tag/065U).
The coefficient tests combine the results of the January 2025 survey in Basic
with the residue-field criterion. See He, Definition 3.1
[arXiv:2501.07140v1](https://arxiv.org/html/2501.07140v1), Sazeedeh, Section 2
[arXiv:2501.02659v2](https://arxiv.org/html/2501.02659v2), and Breaz–Rafiliu, Section 3
[arXiv:2501.08993v2](https://arxiv.org/html/2501.08993v2). -/

section QuadraticLocal

private theorem free_iff_projective_local {A : Type u} [CommRing A] [IsLocalRing A]
    (M : ModuleCat.{u} A) [Module.Finite A M] : Module.Free A M ↔ Module.Projective A M :=
  ⟨fun _ => inferInstance, fun _ => Module.free_of_flat_of_isLocalRing⟩

/-- A quadratic basis and a bound on the restricted module's projective dimension
give a finite test for freeness over the local algebra. -/
theorem free_iff_ext_window_of_quadratic_basis
    {D A : Type u} [CommRing D] [IsNoetherianRing D] [CommRing A] [IsLocalRing A] [Algebra D A]
    (x : A) (e : A ≃ₗ[D] D × D) (h₁ : e 1 = (1, 0)) (hx : e x = (0, 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] (d n : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (algebraMap D A)).obj M) d) :
    Module.Free A M ↔
      (∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of A A) i)) ∧
      Subsingleton (Ext M M (2 * (n + 1))) :=
  (free_iff_projective_local M).trans (projective_iff_ext_window_of_quadratic_basis x e h₁ hx M d n hd)

/-- Over the dual numbers of a Noetherian local ring, the ground-ring dimension
bound on the particular module suffices, including when the algebra is singular. -/
theorem free_iff_ext_window_over_local_dual_numbers
    {D : Type u} [CommRing D] [IsNoetherianRing D] [IsLocalRing D]
    (M : ModuleCat.{u} (TrivSqZeroExt D D)) [Module.Finite (TrivSqZeroExt D D) M] (d n : ℕ)
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (algebraMap D (TrivSqZeroExt D D))).obj M) d) :
    Module.Free (TrivSqZeroExt D D) M ↔
      (∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of (TrivSqZeroExt D D) (TrivSqZeroExt D D)) i)) ∧
      Subsingleton (Ext M M (2 * (n + 1))) := by
  let A := TrivSqZeroExt D D
  have : IsLocalRing A := IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b h => by
    have hab : IsUnit (a.fst + b.fst) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mp h
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hab).imp
      TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  let e : A ≃ₗ[D] D × D :=
    { toFun := fun z => (z.fst, z.snd)
      invFun := fun z => (z.1, z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact free_iff_ext_window_of_quadratic_basis (TrivSqZeroExt.inr (R := D) (1 : D))
    e rfl rfl M d n hd

/-- For dual numbers over a field a finite module is free exactly when any
one prescribed positive even self-extension group vanishes. -/
theorem free_iff_even_self_ext_over_field_dual_numbers
    {k : Type u} [Field k] (M : ModuleCat.{u} (TrivSqZeroExt k k))
    [Module.Finite (TrivSqZeroExt k k) M] (n : ℕ) :
    Module.Free (TrivSqZeroExt k k) M ↔ Subsingleton (Ext M M (2 * (n + 1))) := by
  let U := ModuleCat.restrictScalars (algebraMap k (TrivSqZeroExt k k))
  have : Projective (U.obj M) := (U.obj M).projective_of_categoryTheory_projective
  have hd := (projective_iff_hasProjectiveDimensionLE_zero (U.obj M)).1 inferInstance
  exact (free_iff_ext_window_over_local_dual_numbers M 0 n hd).trans
    ⟨And.right, fun h => ⟨fun _ hi hi' => False.elim ((Nat.not_lt_of_ge hi') hi), h⟩⟩

/-- A local rank-two algebra needs no global quadratic basis. The bounds over
the base may vary with the prime and the positive even degree is prescribed. -/
theorem free_iff_ext_of_rank_two_over_locally_bounded_base
    {D A : Type u} [CommRing D] [IsNoetherianRing D] [CommRing A] [IsLocalRing A] [Algebra D A]
    [Module.Finite D A] [Module.Projective D A] (rank : ∀ p : PrimeSpectrum D, Module.rankAtStalk A p = 2)
    (d : PrimeSpectrum D → ℕ)
    (bound : ∀ (p : PrimeSpectrum D) (Y : ModuleCat.{u} (Localization.AtPrime p.asIdeal))
      [Module.Finite (Localization.AtPrime p.asIdeal) Y], HasProjectiveDimensionLE Y (d p))
    (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    Module.Free A M ↔
      (∀ (p : PrimeSpectrum D) (j : ℕ), 0 < j → j ≤ d p → Subsingleton (Ext M (ModuleCat.of A A) j)) ∧
      Subsingleton (Ext M M (2 * (n + 1))) :=
  (free_iff_projective_local M).trans (projective_iff_ext_of_rank_two_over_locally_bounded_base rank d bound M n)

/-- The local_free conjecture holds for finite locally free rank-two local
algebras over a base with the displayed local homological bounds. -/
theorem localFree_of_rank_two_over_locally_bounded_base
    {D A : Type u} [CommRing D] [IsNoetherianRing D] [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra D A] [Module.Finite D A] [Module.Projective D A]
    (rank : ∀ p : PrimeSpectrum D, Module.rankAtStalk A p = 2)
    (bound : ∀ p : PrimeSpectrum D, ∃ d : ℕ, ∀ (Y : ModuleCat.{u} (Localization.AtPrime p.asIdeal))
      [Module.Finite (Localization.AtPrime p.asIdeal) Y], HasProjectiveDimensionLE Y d)
    (M : ModuleCat.{u} A) [Module.Finite A M] : LocalFreeAuslanderReiten A M :=
  (localFree_iff_commutative M).2 (commutative_of_rank_two_over_locally_bounded_base rank bound M)

/-- For a local rank-two algebra over a Dedekind domain one ring-Ext and
one prescribed positive even self-Ext detect freeness. -/
theorem free_iff_ext_one_and_even_of_rank_two_dedekind
    {D A : Type u} [CommRing D] [IsDedekindDomain D] [CommRing A] [IsLocalRing A] [Algebra D A]
    [Module.Finite D A] [Module.Projective D A] (rank : Module.finrank D A = 2)
    (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    Module.Free A M ↔ Subsingleton (Ext M (ModuleCat.of A A) 1) ∧
      Subsingleton (Ext M M (2 * (n + 1))) :=
  (free_iff_projective_local M).trans (projective_iff_ext_one_and_even_of_rank_two_dedekind_algebra rank M n)

end QuadraticLocal

section LocalTargets

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- With ring-Ext vanishing up to d, testing finite quasi-projective targets
in degree d+1 characterizes local freeness. For d=0 only the target test remains. -/
theorem free_iff_ext_finite_quasiProjectives_in_degree
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ)
    (hR : ∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Free R M ↔ ∀ (Q : ModuleCat.{u} R) [Module.Finite R Q],
      HasQuasiProjectiveLifting Q → Subsingleton (Ext M Q (d + 1)) := by
  rw [← projectiveDimensionLE_iff_ext_finite_quasiProjectives M d]
  constructor
  · intro _
    exact hasProjectiveDimensionLT_of_ge M 1 (d + 1) (by omega)
  · intro hd
    exact (free_iff_projective_local M).2 ((projective_iff_ext_vanishing_of_projectiveDimensionLE M d hd).2 hR)

/-- A product of prime quotients detects local projective dimension in one
degree as soon as the indexing set contains the closed point. -/
theorem projectiveDimensionLE_iff_ext_prime_product_at_closed_point
    (M : ModuleCat.{u} R) [Module.Finite R M] (W : Set (PrimeSpectrum R))
    (hm : closedPoint R ∈ W) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔
      Subsingleton (Ext M (ModuleCat.of R (∀ p : W, R ⧸ p.val.asIdeal)) (d + 1)) := by
  rw [subsingleton_ext_pi_iff M (fun p : W => ModuleCat.of R (R ⧸ p.val.asIdeal))]
  refine ⟨fun _ p => HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl _, ?_⟩
  intro h
  exact (projectiveDimensionLE_iff_ext_residueField M d).2 (h ⟨closedPoint R, hm⟩)

/-- In a local ring a nonempty specialization-closed region contains the
closed point. The tests against finite modules supported there characterize
freeness under the indicated finite ring-Ext window. -/
theorem free_iff_ext_on_nonempty_specialization_closed_support
    (M : ModuleCat.{u} R) [Module.Finite R M] (W : Set (PrimeSpectrum R))
    (hW : IsUpperSet W) (hne : W.Nonempty) (d : ℕ)
    (hR : ∀ i, 0 < i → i ≤ d → Subsingleton (Ext M (ModuleCat.of R R) i)) :
    Module.Free R M ↔ ∀ (N : ModuleCat.{u} R) [Module.Finite R N], Module.support R N ⊆ W →
      Subsingleton (Ext M N (d + 1)) := by
  obtain ⟨p, hp⟩ := hne
  have hm : closedPoint R ∈ W := hW (show p ≤ closedPoint R from le_maximalIdeal p.isPrime.ne_top) hp
  rw [← subsingleton_ext_prime_product_iff_on_support M W hW d,
    ← projectiveDimensionLE_iff_ext_prime_product_at_closed_point M W hm d,
    projectiveDimensionLE_iff_ext_finite_quasiProjectives M d]
  exact free_iff_ext_finite_quasiProjectives_in_degree M d hR

/-- If the residue field is a summand of a product of copies of R ⊕ M, one
self-Ext in degree d+1 and ring-Ext in degrees 1 through d+1 force freeness. -/
theorem free_of_residueField_retract_product
    (M : ModuleCat.{u} R) [Module.Finite R M] {ι : Type u}
    (r : Retract (ModuleCat.of R (ResidueField R)) (ModuleCat.of R (ι → ↥(ModuleCat.of R R ⊞ M : ModuleCat R))))
    (d : ℕ) (hR : ∀ i, 0 < i → i ≤ d + 1 → Subsingleton (Ext M (ModuleCat.of R R) i))
    (hM : Subsingleton (Ext M M (d + 1))) : Module.Free R M := by
  have := hR (d + 1) (by omega) le_rfl
  have van : Subsingleton (Ext M (ModuleCat.of R R ⊞ M) (d + 1)) :=
    Ext.addEquivBiprod.injective.subsingleton
  have pull {G H : AddCommGrpCat.{u}} (t : Retract G H) (h : Subsingleton H) : Subsingleton G := by
    have left (z : G) : t.r (t.i z) = z := ConcreteCategory.congr_hom t.retract z
    exact ⟨fun x y => (left x).symm.trans
      ((congrArg (fun z => t.r z) (@Subsingleton.elim H h (t.i x) (t.i y))).trans (left y))⟩
  have hk := pull (r.map (extFunctorObj M (d + 1)))
    ((subsingleton_ext_pi_iff M (fun _ : ι => ModuleCat.of R R ⊞ M) d).2 fun _ => van)
  have hd := (projectiveDimensionLE_iff_ext_residueField M d).2 hk
  exact (free_iff_projective_local M).2 ((projective_iff_ext_vanishing_of_projectiveDimensionLE M d hd).2
    fun i hi hi' => hR i hi (by omega))

end LocalTargets

end MyFirstLean.AuslanderReiten
end

section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MyFirstLean.AuslanderReiten

universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

-- A two-step reduction only examines self-Ext in three degrees, with no ring tests if Y is projective.
example {X Y : ModuleCat.{u} R} [Module.Finite R X] [Projective Y]
    (red : IsReducingSequence X [2, 5] Y)
    (h3 : Subsingleton (Ext X X 3)) (h6 : Subsingleton (Ext X X 6))
    (h8 : Subsingleton (Ext X X 8)) : Module.Projective R X := by
  apply (projective_iff_ext_of_reducing_sequence red 0
    ((projective_iff_hasProjectiveDimensionLE_zero Y).1 inferInstance)).2
  refine ⟨fun i hi hi' => by omega, ?_⟩
  intro t ht hne
  have mem : t ∈ [([] : List ℕ), [2], [5], [2, 5]] := List.mem_sublists.mpr ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with he | rfl | rfl | rfl
  · exact (hne he).elim
  · exact h3
  · exact h6
  · exact h8

-- Build the actual one-step reduction of the cokernel of an exact repeating endomorphism.
example (F : Type u) [AddCommGroup F] [Module R F] (f : F →ₗ[R] F)
    (hf : Function.Exact f f) :
    IsReducingSequence (ModuleCat.of R (F ⧸ f.range)) [0] (ModuleCat.of R F) := by
  let C := ModuleCat.of R (F ⧸ f.range)
  let i : C ≅ ModuleCat.of R f.range :=
    ((Submodule.quotEquivOfEq f.range f.ker hf.linearMap_ker_eq.symm).trans f.quotKerEquivRange).toModuleIso
  have hex := LinearMap.exact_subtype_mkQ f.range
  let T := ModuleCat.shortComplexOfCompEqZero (M := ↥f.range) (N := F) (L := F ⧸ f.range)
    f.range.subtype f.range.mkQ hex.linearMap_comp_eq_zero
  have hT := ModuleCat.shortComplex_shortExact T hex f.range.injective_subtype f.range.mkQ_surjective
  let e := (biproductUniqueIso (fun _ : Fin 1 => C)).symm
  exact IsReducingSequence.cons (a := 0) (b := 0) (IsFiniteFreeSyzygy.zero (M := C)) hT
    (i.symm ≪≫ e) e (.nil _)
end

/-! ## Earlier conditional reduction at depth zero -/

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
      let : IsLocalRing A := loc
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
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (M : Type u)
      [AddCommGroup M] [Module R M] [Module.Finite R M],
      MyFirstLean.AuslanderReiten.CommutativeAuslanderReiten R M) := by
  intro normalize cubeZero remaining R _ _ M _ _ _ hMR hMM
  by_contra hM
  obtain ⟨A, loc, X, hNoeth, hFin, hRefl, depth, punctured, hXA, hXX, hX⟩ :=
    normalize R M hMR hMM hM
  let : IsLocalRing A := loc
  let : IsNoetherianRing A := hNoeth
  let : Module.Finite A X := hFin
  let : Module.IsReflexive A X := hRefl
  apply hX
  by_cases h : IsLocalRing.maximalIdeal A ^ 3 = ⊥
  · exact cubeZero A X h hXA hXX
  · exact remaining A X depth punctured h hXA hXX


end OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1

theorem OMA.normalization_proved : OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.H1 := by
  intro R _ _ M _ _ _ hMR hMM hM
  by_contra noWitness
  apply hM
  apply (MyFirstLean.AuslanderReiten.commutative_iff_depth_zero_reflexive_punctured.mpr ?_) R M hMR hMM
  intro A _ _ _ depth X _ _ punctured hXA hXX
  by_contra hX
  exact noWitness ⟨CommRingCat.of A, inferInstance, X, inferInstance, inferInstance, inferInstance,
    depth, punctured, hXA, hXX, hX⟩

END-CUMULATIVE-LEAN-4.36 -/
