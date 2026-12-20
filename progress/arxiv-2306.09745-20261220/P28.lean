import P27

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Ascent
universe u v w z
noncomputable section

variable {k : Type u} [Field k] {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

variable {A B : PretannakianCat k}

def rank (A : PretannakianCat k) (X : A.carrier) := Module.finrank k (X ⟶ X)

theorem bounded (hg : ModerateGrowth A) (X : A.carrier) :
    ∃ n : ℕ, ∀ (T : PretannakianCat k) (F : TensorFunctor A T), rank T (F.functor.obj X) ≤ n := by
  obtain ⟨n,hn⟩ := Schur.relation_of_growth A ((Xᘁ) ⊗ X) hg
  refine ⟨n,fun T F => ?_⟩
  let Y := F.functor.obj X
  let Z := F.functor.obj (Xᘁ)
  let _ : ExactPairing Y Z := Nilpotence.imagePair F.functor X
  have := FiberTests.finite_hom T Y Y
  let b := Module.finBasis k (Y ⟶ Y)
  let e := Nilpotence.lowerLinear Y Y Z k
  have hi : Function.Injective e := (Nilpotence.lower_bijective Y Y Z).1
  have h := maps_to_unit_le_length T (e ∘ b) (b.linearIndependent.map' e
      (LinearMap.ker_eq_bot.mpr hi))
  refine ENat.natCast_le_natCast.mp (h.trans ?_)
  exact Towers.degree_bound (Z ⊗ Y)
    (Regularity.relation_through (C := T) (X := Z ⊗ Y) (𝟭 T.carrier) F.functor
      (μ F.functor (Xᘁ) X) hn)

lemma rank_map (F : TensorFunctor A B) (X : A.carrier) :
    rank A X ≤ rank B (F.functor.obj X) := by
  have := tensor_faithful F
  have := FiberTests.finite_hom B (F.functor.obj X) (F.functor.obj X)
  exact LinearMap.finrank_le_finrank_of_injective (f := F.functor.mapLinearMap k)
    (fun _ _ h => F.functor.map_injective h)

lemma rank_iso_le {X Y : A.carrier} (e : X ≅ Y) : rank A X ≤ rank A Y := by
  let m : (X ⟶ X) →ₗ[k] (Y ⟶ Y) :=
    { toFun := fun f => e.inv ≫ f ≫ e.hom
      map_add' := fun _ _ => by simp [Preadditive.comp_add,Preadditive.add_comp]
      map_smul' := fun _ _ => by simp [Linear.comp_smul,Linear.smul_comp] }
  have := FiberTests.finite_hom A Y Y
  apply LinearMap.finrank_le_finrank_of_injective (f := m)
  exact fun _ _ he => (cancel_mono e.hom).mp ((cancel_epi e.inv).mp he)

lemma rank_iso {X Y : A.carrier} (e : X ≅ Y) : rank A X = rank A Y :=
  le_antisymm (rank_iso_le e) (rank_iso_le e.symm)

lemma reflect_simple (F : TensorFunctor A B) {X : A.carrier} (h : Simple (F.functor.obj X)) :
    Simple X := by
  have := tensor_faithful F
  constructor
  intro Y i hi
  rw [ne_eq,← F.functor.map_eq_zero_iff,← ne_eq,← Simple.mono_isIso_iff_nonzero]
  constructor
  · intro h; infer_instance
  intro h
  have : Epi i := by
    constructor
    intro _ f g e
    apply F.functor.map_injective
    apply (cancel_epi (F.functor.map i)).mp
    rw [← Functor.map_comp,← Functor.map_comp,e]
  exact isIso_of_mono_of_epi i

def Stable (F : TensorFunctor A B) (X : A.carrier) : Prop :=
  rank B (F.functor.obj X) ≤ rank A X ∧ (Simple X → Simple (F.functor.obj X))

theorem Stable.iso {F : TensorFunctor A B} {X Y : A.carrier} (h : Stable F X) (e : X ≅ Y) :
    Stable F Y := by
  refine ⟨?_, fun hy => (Simple.iff_of_iso (F.functor.mapIso e)).mp
    (h.2 ((Simple.iff_of_iso e).mpr hy))⟩
  exact (rank_iso_le (F.functor.mapIso e).symm).trans (h.1.trans (rank_iso_le e))

theorem injection (F : TensorFunctor A B) (h : ∀ X, Stable F X) : F.IsInjective := by
  have := tensor_faithful F
  have lift (X : A.carrier) : Function.Surjective
      (F.functor.mapLinearMap k (X := X) (Y := X)) := by
    have := FiberTests.finite_hom A X X
    have := FiberTests.finite_hom B (F.functor.obj X) (F.functor.obj X)
    have hr := le_antisymm (rank_map F X) (h X).1
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp
      (fun _ _ e => F.functor.map_injective e)
  refine ⟨⟨?_⟩,inferInstance,fun X => (h X).2⟩
  intro X Y f
  let g := F.functor.map (biprod.fst : X ⊞ Y ⟶ X) ≫ f ≫ F.functor.map (biprod.inr : Y ⟶ X ⊞ Y)
  obtain ⟨p,hp⟩ := lift (X ⊞ Y) g
  change F.functor.map p = g at hp
  refine ⟨biprod.inl ≫ p ≫ biprod.snd,?_⟩
  rw [Functor.map_comp,Functor.map_comp,hp]
  simp only [g,Category.assoc,← Functor.map_comp_assoc,← Functor.map_comp,biprod.inl_fst,
    biprod.inr_snd,F.functor.map_id,Category.id_comp,Category.comp_id]

end
end OMA.S_arxiv_2306_09745.Ascent

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Ascent
universe u v w z
noncomputable section

variable {k : Type u} [Field k] {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

variable (S : Diagram k Ordinal.{u}) {a b c d : Ordinal.{u}}

def R (h : a < b) (X : (S.D a).carrier) := rank (S.D b) ((S.F h).functor.obj X)

lemma r_le (h : a < b) (g : b < c) (X : (S.D a).carrier) :
    R S h X ≤ R S (h.trans g) X :=
  (rank_map (S.F g) _).trans (rank_iso_le ((S.link h g).app X))

theorem peak (a : Ordinal.{u}) (X : (S.D a).carrier) :
    ∃ b : Ordinal.{u}, ∃ h : a < b, ∀ c (g : a < c), R S g X ≤ R S h X := by
  classical
  obtain ⟨n,hn⟩ := bounded (S.growth a) X
  let Q (m : ℕ) := ∃ (b : Ordinal.{u}) (h : a < b), m = R S h X
  have upper (m) (hm : Q m) : m ≤ n := by
    obtain ⟨b,h,rfl⟩ := hm
    exact hn _ (S.F h)
  have hm : Q (R S (Order.lt_succ a) X) := ⟨_,Order.lt_succ a,rfl⟩
  obtain ⟨b,h,hb⟩ : Q (Nat.findGreatest Q n) := Nat.findGreatest_spec (upper _ hm) hm
  refine ⟨b,h,fun c g => ?_⟩
  rw [← hb]
  exact Nat.le_findGreatest (hn _ (S.F g)) (show Q (R S g X) from ⟨c,g,rfl⟩)

lemma simple_back (h : a < b) (g : b < c) (X : (S.D a).carrier)
    (hs : Simple ((S.F (h.trans g)).functor.obj X)) : Simple ((S.F h).functor.obj X) :=
  reflect_simple (S.F g) ((Simple.iff_of_iso ((S.link h g).app X)).mpr hs)

theorem threshold (a : Ordinal.{u}) (X : (S.D a).carrier) :
    ∃ t : Ordinal.{u}, ∀ b c (h : a < b) (g : b < c),
      t < b → Stable (S.F g) ((S.F h).functor.obj X) := by
  obtain ⟨d,hd,maximum⟩ := peak S a X
  have h₁ (b c : Ordinal.{u}) (h : a < b) (g : b < c) (ht : d < b) :
      rank (S.D c) ((S.F g).functor.obj ((S.F h).functor.obj X)) ≤ R S h X :=
    (rank_iso_le ((S.link h g).app X)).trans ((maximum _ _).trans (r_le S hd ht X))
  by_cases hl : ∀ (e : Ordinal.{u}) (he : a < e), Simple ((S.F he).functor.obj X)
  · refine ⟨d, fun b c h g ht => ⟨h₁ b c h g ht,fun _ => ?_⟩⟩
    exact (Simple.iff_of_iso ((S.link h g).app X)).mpr (hl _ _)
  push Not at hl
  obtain ⟨e,he,hs⟩ := hl
  refine ⟨max d e, fun b c h g ht => ⟨h₁ b c h g (lt_of_le_of_lt (le_max_left _ _) ht),?_⟩⟩
  intro hh
  exact (hs (simple_back S he (lt_of_le_of_lt (le_max_right _ _) ht) X hh)).elim

theorem uniform (a : Ordinal.{u}) :
    ∃ t : Ordinal.{u}, ∀ b c (h : a < b) (g : b < c), t < b →
      ∀ X, Stable (S.F g) ((S.F h).functor.obj X) := by
  have := (S.D a).isPretannakian.essentiallySmall
  let e := equivSmallModel.{u} (S.D a).carrier
  choose t ht using fun Y => threshold S a (e.inverse.obj Y)
  refine ⟨⨆ Y, t Y,fun b c h g hab X => ?_⟩
  have hY := ht (e.functor.obj X) b c h g (lt_of_le_of_lt (Ordinal.le_iSup t _) hab)
  exact hY.iso ((S.F h).functor.mapIso (e.unitIso.app X).symm)

end
end OMA.S_arxiv_2306_09745.Ascent

open CategoryTheory CategoryTheory.Limits MonoidalCategory Filter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Ascent
universe u v w z
noncomputable section

variable {k : Type u} [Field k] {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

theorem no_climb (S : Diagram k Ordinal.{u}) (h : Climb S) : False := by
  choose t ht using uniform S
  let f : ℕ → Ordinal.{u} := Nat.rec 0 (fun _ a => Order.succ (max a (t a)))
  let d := ⨆ n, f n
  have hl (n : ℕ) : max (f n) (t (f n)) < f (n+1) := Order.lt_succ _
  have hd (n : ℕ) : f n < d :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (hl n)) (Ordinal.le_iSup f (n+1))
  have hd' (n : ℕ) : t (f n) < d :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (hl n)) (Ordinal.le_iSup f (n+1))
  have hi : Nonempty (Set.Iio d) := ⟨⟨f 0,hd 0⟩⟩
  have hm : NoMaxOrder (Set.Iio d) := by
    constructor
    intro i
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp (show i.val < ⨆ n, f n from i.property)
    exact ⟨⟨f n,hd n⟩,hn⟩
  apply h.1 (Order.lt_succ d) (fun _ h => Order.lt_succ_iff.mp h)
  apply injection
  intro X
  obtain ⟨i,g,Y,⟨e⟩⟩ := h.2 d hi hm X
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp (show i < ⨆ n, f n from g)
  have hx := ht (f n) d _ (hd n) (Order.lt_succ d) (hd' n) ((S.F hn).functor.obj Y)
  exact hx.iso ((S.link hn (hd n)).app Y ≪≫ e)

/-- Existence of incompressible recipients in the moderate-growth case. -/
theorem quotient (C : PretannakianCat k) (hc : ModerateGrowth C) :
    ∃ D : PretannakianCat k, Incompressible D ∧ ModerateGrowth D ∧ ∃ F : TensorFunctor C D, F.IsSurjective := by
  by_contra h
  have hn : ∀ T, ModerateGrowth T → Above C T → ¬ Incompressible T :=
    fun T hg ht hi => h ⟨T,hi,hg,ht⟩
  obtain ⟨S,hs⟩ := unbounded hc hn
  exact no_climb S hs

theorem existence_moderate (C : PretannakianCat k) (hc : ModerateGrowth C) :
    ∃ D : PretannakianCat k, Incompressible D ∧ ModerateGrowth D ∧ Nonempty (TensorFunctor C D) := by
  obtain ⟨D,hi,hm,F,_⟩ := quotient C hc
  exact ⟨D,hi,hm,⟨F⟩⟩

theorem existence (C : PretannakianCat k) (hc : ModerateGrowth C) :
    ∃ D : PretannakianCat k, Incompressible D ∧ Nonempty (TensorFunctor C D) := by
  obtain ⟨D,hi,_,hf⟩ := existence_moderate C hc
  exact ⟨D,hi,hf⟩

open Nilpotence

def Principle : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (D : PretannakianCat K), Incompressible D → MN D

theorem from_MN (h : Principle.{u}) : Conjecture.{u} := by
  refine Correspondence.reduction_growth (fun K _ _ D hi => (h K D hi).growth D) ?_
  intro K _ _ C hc
  obtain ⟨D,hi,hf⟩ := existence C hc
  exact ⟨D,h K D hi,hf⟩

theorem from_recipients
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (D : PretannakianCat K),
      Incompressible D → Correspondence.Admits D) : Conjecture.{u} :=
  from_MN fun K _ _ D hi => (TopNorm.criterion hi).mpr (h K D hi)

end
end OMA.S_arxiv_2306_09745.Ascent

open OMA.S_arxiv_2306_09745
#print axioms Ascent.quotient
#print axioms Ascent.existence_moderate
#print axioms Ascent.from_MN
