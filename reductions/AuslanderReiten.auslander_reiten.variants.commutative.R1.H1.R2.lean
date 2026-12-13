import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_commutative_R1
import Mathlib

/-!
# Depth-zero commutative ARC via both ends of higher syzygies

Use a minimal free cover of the original module and let X be its kernel.
For a later syzygy W of X choose free covers F → W and G → ker(F → W),
with second kernel L. Positive self-Ext vanishing forces every map X → L
to pair to trace zero with any map G → X factoring through G/L.
For a minimal last cover this kills the socle of X. The earlier trace
argument also places the image inside mL, even for nonminimal covers.

This uses the finite presentation and localization arguments of PR 178301
and the top test of PR 271973 in lefttosolve2/open-math-agents.
The self-extension assertion with these simultaneous restrictions is open.
-/

namespace OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H1_R2

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits IsLocalRing TensorProduct

universe u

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

/-- If a nonzero socle scalar kills x, every map from X into the first
syzygy of N sends x into its radical, provided Ext¹(N, ker f) vanishes.
Neither presentation needs to be minimal. -/
theorem syzygy_map_mem_radical_of_socle
    {A : Type u} [CommRing A] [IsLocalRing A] {X N : ModuleCat.{u} A}
    {p q : ℕ} (f : (Fin p → A) →ₗ[A] X) (hf : Function.Surjective f)
    (g : (Fin q → A) →ₗ[A] N) (hg : Function.Surjective g)
    (van : Subsingleton (Ext N (ModuleCat.of A (LinearMap.ker f)) 1))
    (h : X →ₗ[A] LinearMap.ker g) (x : X)
    (s : A) (hs : s ≠ 0) (soc : ∀ a ∈ maximalIdeal A, a * s = 0) (kill : s • x = 0) :
    h x ∈ maximalIdeal A • (⊤ : Submodule A (LinearMap.ker g)) := by
  classical
  by_contra outside
  let k := ResidueField A
  let L := LinearMap.ker g
  let red := TensorProduct.mk A k L 1
  have nz : red (h x) ≠ 0 := by
    change h x ∉ LinearMap.ker (TensorProduct.mk A (A ⧸ maximalIdeal A) L 1)
    rwa [LinearMap.ker_tensorProductMk]
  let : Module.Free k (k ⊗[A] L) := Module.Free.of_divisionRing k _
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k nz
  let π := (φ.restrictScalars A).comp red
  have πx : π (h x) = 1 := hφ
  let j : k →ₗ[A] A := (maximalIdeal A).liftQ (LinearMap.toSpanSingleton A A s) soc
  have jone : j 1 = s := by
    change (1 : A) • s = s
    exact one_smul _ _
  obtain ⟨e, he⟩ := hf x
  let b := j.comp π
  have into (y : L) : b y • e ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_smul, he]
    change j (π y) • x = 0
    obtain ⟨a, ha⟩ := (maximalIdeal A).mkQ_surjective (π y)
    rw [← ha]
    change (a * s) • x = 0
    rw [mul_smul, kill, smul_zero]
  let z := (b.smulRight e).codRestrict (LinearMap.ker f) into
  obtain ⟨v, hv⟩ := (ext_one_iff_extend _ (LinearMap.shortExact_shortComplexKer hg)).1 van
    (ModuleCat.ofHom z)
  have vz : v.hom.comp L.subtype = z := congrArg (fun t => t.hom) hv
  let U := L.subtype.comp (h.comp f)
  let V := (LinearMap.ker f).subtype.comp v.hom
  have uv : U.comp V = 0 := by
    apply LinearMap.ext
    intro y
    change (h (f (v.hom y).val)).val = 0
    rw [LinearMap.mem_ker.mp (v.hom y).property, map_zero]
    rfl
  have vu : V.comp U = (b.comp (h.comp f)).smulRight e := by
    apply LinearMap.ext
    intro y
    exact congrArg Subtype.val (DFunLike.congr_fun vz (h (f y)))
  have eq := LinearMap.trace_comp_comm' U V
  rw [uv, map_zero, vu, LinearMap.trace_smulRight] at eq
  apply hs
  change j (π (h (f e))) = 0 at eq
  rwa [he, πx, jone] at eq

private theorem socle_witness {A : Type} [CommRing A] [IsLocalRing A]
    (d : ¬ Subsingleton (Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 0)) :
    ∃ s : A, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a * s = 0 := by
  let e : Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 0 ≃ₗ[A]
      Module.Dual A (ResidueField A) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  have : Nontrivial (Module.Dual A (ResidueField A)) :=
    not_subsingleton_iff_nontrivial.mp (mt e.toEquiv.subsingleton_congr.mpr d)
  obtain ⟨v, hv⟩ := exists_ne (0 : Module.Dual A (ResidueField A))
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hv
  refine ⟨v z, hz, ?_⟩
  intro a ha
  have az : a • z = 0 := by
    change residue A a * z = 0
    rw [(residue_eq_zero_iff a).mpr ha, zero_mul]
  rw [← smul_eq_mul, ← v.map_smul, az, map_zero]

/-- Shifting the source any number of times preserves all the positive
vanishings against a fixed target. -/
private theorem vanish_along_kernels {A : Type} [CommRing A] {K N T : ModuleCat A}
    (chain : Relation.ReflTransGen
      (fun Y Z : ModuleCat A => ∃ (r : ℕ) (d : (Fin r → A) →ₗ[A] Y),
        Function.Surjective d ∧ Z = ModuleCat.of A (LinearMap.ker d)) K N)
    (van : ∀ i > 0, Subsingleton (Ext K T i)) :
    ∀ n : ℕ, Subsingleton (Ext N T (n+1)) := by
  induction chain with
  | refl => exact fun n => van _ (Nat.zero_lt_succ n)
  | tail _ step ih =>
    obtain ⟨r, d, hd, rfl⟩ := step
    intro n
    exact (ext_succ_iff_kernel T (LinearMap.shortExact_shortComplexKer hd) n).1 (ih (n+1))

/-- For a second syzygy of W the top test needs just the mixed Ext
vanishing in degree one and positive vanishing from W to the ring. -/
private theorem higher_top {A : Type} [CommRing A] [IsLocalRing A]
    {W X : ModuleCat.{0} A} [Module.Finite A X]
    (wr : ∀ n : ℕ, Subsingleton (Ext W (ModuleCat.of A A) (n+1)))
    (wx : Subsingleton (Ext W X 1))
    {r q : ℕ} (d : (Fin r → A) →ₗ[A] W) (hd : Function.Surjective d)
    (g : (Fin q → A) →ₗ[A] LinearMap.ker d) (hg : Function.Surjective g)
    (h : X →ₗ[A] LinearMap.ker g) (x : X) (s : A) (hs : s ≠ 0)
    (soc : ∀ a ∈ maximalIdeal A, a * s = 0) (kill : s • x = 0) :
    h x ∈ maximalIdeal A • (⊤ : Submodule A (LinearMap.ker g)) := by
  obtain ⟨m, a, ha⟩ := Module.Finite.exists_fin' A X
  have wr' (i : ℕ) (hi : 0 < i) : Subsingleton (Ext W (ModuleCat.of A A) i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact wr j
  let K := ModuleCat.of A (LinearMap.ker d)
  let P := ModuleCat.of A (LinearMap.ker a)
  have wp : Subsingleton (Ext W P 2) :=
    (subsingleton_ext_kernel_succ_iff W X wr' a ha (i := 1) (by decide)).2 wx
  have kp : Subsingleton (Ext K P 1) :=
    (ext_succ_iff_kernel P (LinearMap.shortExact_shortComplexKer hd) 0).1 wp
  exact syzygy_map_mem_radical_of_socle (X := X) (N := K) a ha g hg kp h x s hs soc kill

/-- A trace pairing for two successive presentation kernels. Only one
mixed Ext group is used. Neither free cover has to be minimal. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] (W X : ModuleCat.{0} A)
    (p q : ℕ) (f : (Fin p → A) →ₗ[A] W) (_ : Function.Surjective f)
    (g : (Fin q → A) →ₗ[A] LinearMap.ker f) (_ : Function.Surjective g),
    Subsingleton (Ext W X 1) →
    ∀ (h : X →ₗ[A] LinearMap.ker g) (b : (Fin q → A) →ₗ[A] X),
      LinearMap.ker g ≤ LinearMap.ker b →
      LinearMap.trace A _ ((LinearMap.ker g).subtype.comp (h.comp b)) = 0

/-- Residual self-extension test. The relation takes one finite free
kernel at a time. Maps to syzygies two or more steps ahead are required
to vanish on tops, to pair trivially under trace, and to kill the socle
when the last cover is minimal. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Countable A],
    (∃ s : A, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a * s = 0) →
    ∀ (X : ModuleCat A) [Module.Finite A X] [Nontrivial X],
      (∀ s : A, (∀ a ∈ maximalIdeal A, a * s = 0) → ∀ x : X, s • x = 0) →
      (∀ t : PrimeSpectrum A, t.asIdeal ≠ maximalIdeal A → t ∈ Module.freeLocus A X) →
      (∀ n : ℕ, Subsingleton (Ext X (ModuleCat.of A A) (n+1))) →
      (∀ W : ModuleCat A, Relation.ReflTransGen
        (fun Y Z : ModuleCat A => ∃ (r : ℕ) (d : (Fin r → A) →ₗ[A] Y),
          Function.Surjective d ∧ Z = ModuleCat.of A (LinearMap.ker d)) X W →
        ∀ (p q : ℕ) (f : (Fin p → A) →ₗ[A] W), Function.Surjective f →
        ∀ g : (Fin q → A) →ₗ[A] LinearMap.ker f, Function.Surjective g →
        ∀ h : X →ₗ[A] LinearMap.ker g,
          (∀ x : X, h x ∈ maximalIdeal A • (⊤ : Submodule A (LinearMap.ker g))) ∧
          (∀ b : (Fin q → A) →ₗ[A] X, LinearMap.ker g ≤ LinearMap.ker b →
            LinearMap.trace A _ ((LinearMap.ker g).subtype.comp (h.comp b)) = 0) ∧
          ((∀ (y : LinearMap.ker g) (i : Fin q), y.val i ∈ maximalIdeal A) →
            ∀ x : X, (∀ a ∈ maximalIdeal A, a • x = 0) → h x = 0)) →
      ∃ i : ℕ, ¬ Subsingleton (Ext X X (i+1))

/-- Rank-one test. A functional on the ambient free module which
annihilates x on all relations must vanish on the image of x. -/
theorem functional_zero_of_trace {A : Type u} [CommRing A] {X : ModuleCat.{u} A}
    {q : ℕ} {L : Submodule A (Fin q → A)} (h : X →ₗ[A] L)
    (pairing : ∀ b : (Fin q → A) →ₗ[A] X, L ≤ LinearMap.ker b →
      LinearMap.trace A _ (L.subtype.comp (h.comp b)) = 0)
    (x : X) (t : (Fin q → A) →ₗ[A] A) (kills : ∀ y : L, t y.val • x = 0) :
    t (h x).val = 0 := by
  have tr := pairing (t.smulRight x) (fun y hy => kills ⟨y, hy⟩)
  have rankOne : L.subtype.comp (h.comp (t.smulRight x)) = t.smulRight (h x).val := by
    apply LinearMap.ext
    intro y
    change (h (t y • x)).val = t y • (h x).val
    rw [map_smul]
    rfl
  rwa [rankOne, LinearMap.trace_smulRight] at tr

/-- For a minimal last cover every socle element lies in the kernel
of every map into the second syzygy. -/
theorem socle_killed_of_trace {A : Type u} [CommRing A] [IsLocalRing A]
    {X : ModuleCat.{u} A} {q : ℕ} {L : Submodule A (Fin q → A)} (h : X →ₗ[A] L)
    (pairing : ∀ b : (Fin q → A) →ₗ[A] X, L ≤ LinearMap.ker b →
      LinearMap.trace A _ (L.subtype.comp (h.comp b)) = 0)
    (minimal : ∀ (y : L) (i : Fin q), y.val i ∈ maximalIdeal A)
    (x : X) (soc : ∀ a ∈ maximalIdeal A, a • x = 0) : h x = 0 := by
  apply Subtype.ext
  funext i
  exact functional_zero_of_trace h pairing x (LinearMap.proj i) (fun y => soc _ (minimal y i))

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.H1 := by
  intro pairing obstruction A _ _ _ _ depth M _ punct er em
  obtain ⟨p, f, hf, minimal⟩ := exists_cover_with_minimal_relations M
  let X := ModuleCat.of A (LinearMap.ker f)
  rcases subsingleton_or_nontrivial X with trivialKernel | nonzero
  · have hk : Subsingleton (LinearMap.ker f) := trivialKernel
    have inj := LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hk)
    exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨inj, hf⟩)
  have positiveR (i : ℕ) (hi : 0 < i) : Subsingleton (Ext M (ModuleCat.of A A) i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact er j
  have positiveM (i : ℕ) (hi : 0 < i) : Subsingleton (Ext M M i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact em j
  obtain ⟨xr, xx⟩ := ext_vanishing_for_syzygy M f hf positiveR positiveM
  have kill (s : A) (soc : ∀ a ∈ maximalIdeal A, a * s = 0) (x : X) : s • x = 0 := by
    apply Subtype.ext
    funext i
    exact (mul_comm s _).trans (soc _ (minimal x i))
  have xp : ∀ t : PrimeSpectrum A, t.asIdeal ≠ maximalIdeal A → t ∈ Module.freeLocus A X :=
    fun t ht => freeLocus_subset_kernel M f hf (punct t ht)
  have sw := socle_witness depth
  suffices bad : ∃ i : ℕ, ¬ Subsingleton (Ext X X (i+1)) by
    obtain ⟨i, hi⟩ := bad
    exact (hi (xx _ (Nat.zero_lt_succ i))).elim
  apply obstruction A sw X kill xp (fun i => xr _ (Nat.zero_lt_succ i))
  intro W chain r q d hd g hg h
  have wr := vanish_along_kernels (K := X) (T := ModuleCat.of A A) chain xr
  have wx := vanish_along_kernels (K := X) (T := X) chain xx
  have pair := pairing A W X r q d hd g hg (wx 0) h
  refine ⟨?_, pair, socle_killed_of_trace (X := X) h pair⟩
  intro x
  obtain ⟨s, hs, soc⟩ := sw
  exact higher_top (X := X) (W := W) wr (wx 0) d hd g hg h x s hs soc (kill s soc x)

end OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H1_R2
