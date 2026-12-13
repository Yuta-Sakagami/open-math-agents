import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H1_R2
import Mathlib

/-!
# Trace pairing for two consecutive free presentations

A map from the second free module killing its relations descends to the
first kernel. The Ext assumption extends it to the first free module.
The reverse composite of the resulting two rectangular maps is zero.
Cyclicity of trace gives the result over any commutative ring.
The extension criterion is adapted from local_free.R1.H1 in PR 178301.
-/

namespace CommutativeARCTrace

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits IsLocalRing TensorProduct

universe u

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

/-- Every map into the second kernel pairs to trace zero with every
map out of the ambient free module that descends through the kernel.
Only the Ext group in the indicated direction is required. -/
theorem trace_pairing_zero {A : Type u} [CommRing A] {W X : ModuleCat.{u} A}
    {p q : ℕ} (f : (Fin p → A) →ₗ[A] W) (hf : Function.Surjective f)
    (g : (Fin q → A) →ₗ[A] LinearMap.ker f) (hg : Function.Surjective g)
    (van : Subsingleton (Ext W X 1))
    (h : X →ₗ[A] LinearMap.ker g) (b : (Fin q → A) →ₗ[A] X)
    (kills : LinearMap.ker g ≤ LinearMap.ker b) :
    LinearMap.trace A _ ((LinearMap.ker g).subtype.comp (h.comp b)) = 0 := by
  let t := ((LinearMap.ker g).liftQ b kills).comp (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  have lift (y : Fin q → A) : t (g y) = b y := by
    change (LinearMap.ker g).liftQ b kills ((g.quotKerEquivOfSurjective hg).symm (g y)) = b y
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  obtain ⟨v, hv⟩ := (ext_one_iff_extend X (LinearMap.shortExact_shortComplexKer hf)).1 van
    (ModuleCat.ofHom t)
  have extends_t : v.hom.comp (LinearMap.ker f).subtype = t := congrArg (fun z => z.hom) hv
  let U := (LinearMap.ker f).subtype.comp g
  let V := (LinearMap.ker g).subtype.comp (h.comp v.hom)
  have vu : V.comp U = (LinearMap.ker g).subtype.comp (h.comp b) := by
    apply LinearMap.ext
    intro y
    have eq : v.hom (g y).val = b y := (DFunLike.congr_fun extends_t (g y)).trans (lift y)
    change (h (v.hom (g y).val)).val = (h (b y)).val
    rw [eq]
  have uv : U.comp V = 0 := by
    apply LinearMap.ext
    intro y
    change (g (h (v.hom y)).val).val = 0
    rw [LinearMap.mem_ker.mp (h (v.hom y)).property]
    rfl
  rw [← vu, LinearMap.trace_comp_comm', uv, map_zero]

end CommutativeARCTrace

theorem OMA.solution : OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H1_R2.H1 := by
  intro A _ W X p q f hf g hg van h b kills
  exact CommutativeARCTrace.trace_pairing_zero f hf g hg van h b kills
