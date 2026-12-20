import P17

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur FiberTests
open MatrixTests (testUnit)
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

abbrev Link (X : A.carrier) := Form P X ≃ₗ[k] Form G X

def Coherent (s : Set A.carrier) (e : ∀ X, Link P G X) : Prop :=
  (∀ X ∈ s, ∀ Y ∈ s, ∀ (f : X ⟶ Y) (a : Form P Y),
      e X (P.functor.map f ≫ a) = G.functor.map f ≫ e Y a) ∧
  ((𝟙_ A.carrier) ∈ s → e _ (η P.functor) = η G.functor) ∧
  (∀ X ∈ s, ∀ Y ∈ s, X ⊗ Y ∈ s → ∀ (a : Form P X) (b : Form P Y),
      e _ (mix P a b) = mix G (e X a) (e Y b))

lemma coherent_mono (s t : Set A.carrier) (h : s ⊆ t) (e) (he : Coherent P G t e) :
    Coherent P G s e :=
  ⟨fun X hx Y hy => he.1 X (h hx) Y (h hy),fun hu => he.2.1 (h hu),
    fun X hx Y hy hxy => he.2.2 X (h hx) Y (h hy) (h hxy)⟩

lemma coherent_local (s : Set A.carrier) (e f) (h : Coherent P G s e)
    (he : ∀ X ∈ s, e X = f X) : Coherent P G s f := by
  refine ⟨?_,?_,?_⟩
  · intro X hx Y hy
    rw [← he _ hx,← he _ hy]
    exact h.1 X hx Y hy
  · intro hu
    rw [← he _ hu]
    exact h.2.1 hu
  intro X hx Y hy hxy
  rw [← he _ hx,← he _ hy,← he _ hxy]
  exact h.2.2 X hx Y hy hxy

variable {P G}

def link3 (a b c : Link P G X) : Link P G X := (a.trans b.symm).trans c

lemma Coherent.inverse {e : ∀ i, Link P G i} {s : Set A.carrier} (h : Coherent P G s e) :
    Coherent G P s (fun i => (e i).symm) := by
  refine ⟨?_,?_,?_⟩
  · intro X hx Y hy f a
    apply (e X).injective
    rw [LinearEquiv.apply_symm_apply,h.1 X hx Y hy,LinearEquiv.apply_symm_apply]
  · intro hu
    exact (e _).symm_apply_eq.mpr (h.2.1 hu).symm
  intro X hx Y hy hxy a b
  apply (e _).injective
  rw [LinearEquiv.apply_symm_apply,h.2.2 X hx Y hy hxy,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

lemma Coherent.trans {H : PretannakianCat k} {J : TensorFunctor A H} {s : Set A.carrier}
    {e : ∀ i, Link P G i} {f : ∀ i, Link G J i} (h : Coherent P G s e)
    (g : Coherent G J s f) : Coherent P J s (fun i => (e i).trans (f i)) := by
  refine ⟨?_,?_,?_⟩
  · intro X hx Y hy a b
    simp only [LinearEquiv.trans_apply,h.1 X hx Y hy,g.1 X hx Y hy]
  · intro hu
    rw [LinearEquiv.trans_apply,h.2.1 hu,g.2.1 hu]
  intro X hx Y hy hxy a b
  simp only [LinearEquiv.trans_apply,h.2.2 X hx Y hy hxy,g.2.2 X hx Y hy hxy]

lemma coherent_coset (X : A.carrier) (s t)
    (a b c : Link P G X)
    (hb : b ∈ projected (Coherent P G) X s t)
    (hc : c ∈ projected (Coherent P G) X s t) :
    link3 a b c ∈ projected (Coherent P G) X s t ↔ a ∈ projected (Coherent P G) X s t := by
  have step (a b c : Link P G X) :
      a ∈ projected (Coherent P G) X s t → b ∈ projected (Coherent P G) X s t →
      c ∈ projected (Coherent P G) X s t → link3 a b c ∈ projected (Coherent P G) X s t := by
    rintro ⟨e,he,he',rfl⟩ ⟨f,hf,hf',rfl⟩ ⟨g,hg,hg',rfl⟩
    refine ⟨_,(he.trans hf.inverse).trans hg,fun y hy => ?_,rfl⟩
    dsimp only
    rw [he' _ hy,hf' _ hy,hg' _ hy]
    ext; simp
  have h : link3 (link3 a b c) c b = a := by ext; simp [link3]
  exact ⟨fun e => h ▸ step _ _ _ e hc hb,fun e => step _ _ _ e hb hc⟩

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur FiberTests
open MatrixTests (testUnit)
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

local instance dimForm (X : A.carrier) : FiniteDimensional k (Form P X) :=
  finite_to_unit B _

abbrev Both (X : A.carrier) :=
  (Form P X →ₗ[k] Form G X) × (Form G X →ₗ[k] Form P X)

variable {P G}

def pair (e : Link P G X) : Both P G X := (e.toLinearMap,e.symm.toLinearMap)

def atArg {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (m : M) : (M →ₗ[k] N) →ₗ[k] N where
  toFun f := f m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P G)

def Checks (s : Set A.carrier) (t : Set (Σ i, Link P G i)) (v : ∀ i, Both P G i) : Prop :=
  (∀ X, (v X).2.comp (v X).1 = LinearMap.id ∧ (v X).1.comp (v X).2 = LinearMap.id) ∧
  (∀ e ∈ t, (v e.1).1 = e.2.toLinearMap) ∧
  (∀ X ∈ s, ∀ Y ∈ s, ∀ (f : X ⟶ Y) (a : Form P Y),
      (v X).1 (P.functor.map f ≫ a) = G.functor.map f ≫ (v Y).1 a) ∧
  ((𝟙_ A.carrier) ∈ s → (v _).1 (η P.functor) = η G.functor) ∧
  (∀ X ∈ s, ∀ Y ∈ s, X ⊗ Y ∈ s → ∀ (a : Form P X) (b : Form P Y),
      (v _).1 (mix P a b) = mix G ((v X).1 a) ((v Y).1 b))

set_option maxHeartbeats 1200000 in
lemma check_poly (s : Set A.carrier) (t : Set (Σ i, Link P G i)) {n : ℕ}
    (v : (Fin n → k) → ∀ i, Both P G i) (hv : ∀ i, Poly (fun a => v a i)) :
    Equations (fun a => Checks P G s t (v a)) := by
  have h (X) : Poly (fun a => (v a X).1) := (hv X).post (LinearMap.fst k _ _)
  have g (X) : Poly (fun a => (v a X).2) := (hv X).post (LinearMap.snd k _ _)
  have p (X) (u : Form P X) : Poly (fun a => (v a X).1 u) := (h X).post (atArg u)
  unfold Checks
  refine Equations.and (Equations.all ?_) (Equations.and (Equations.all ?_)
    (Equations.and (Equations.all ?_) (Equations.and (Equations.all ?_) (Equations.all ?_))))
  · intro X
    exact Equations.and
      (Equations.eq ((g X).bilin (h X) (LinearMap.llcomp k _ _ _)) (FiberTests.Poly.const _))
      (Equations.eq ((h X).bilin (g X) (LinearMap.llcomp k _ _ _)) (FiberTests.Poly.const _))
  · intro e
    exact Equations.all fun _ => Equations.eq (h _) (FiberTests.Poly.const _)
  · intro X
    refine Equations.all fun _ => Equations.all fun Y => Equations.all fun _ =>
      Equations.all fun f => Equations.all fun a => ?_
    exact Equations.eq (p X _) ((p Y a).post (Linear.leftComp k _ (G.functor.map f)))
  · intro _
    exact Equations.eq (p _ _) (FiberTests.Poly.const _)
  · intro X
    refine Equations.all fun _ => Equations.all fun Y => Equations.all fun _ =>
      Equations.all fun _ => Equations.all fun a => Equations.all fun b => ?_
    exact Equations.eq (p _ _) ((p X a).bilin (p Y b) (mixer G X Y))

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur FiberTests
open MatrixTests (testUnit)
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

attribute [local instance] dimForm

set_option maxHeartbeats 1800000 in
lemma projected_coherent [IsAlgClosed k] (e₀ : ∀ X, Link P G X)
    (X : A.carrier) (s : Set A.carrier) (hs : s.Finite)
    (t : Set (Σ X, Link P G X)) (ht : t.Finite)
    {d : ℕ} (b : Both P G X ≃ₗ[k] (Fin d → k)) :
    BySigns (fun a => b (pair a)) (projected (Coherent P G) X s t) := by
  classical
  let J := insert X (s ∪ (Sigma.fst '' t))
  have hj : J.Finite := (hs.union (ht.image _)).insert X
  let := hj.fintype
  let V := ∀ i : J, Both P G i.val
  let n := Module.finrank k V
  let l : (Fin n → k) ≃ₗ[k] V := (Module.finBasis k V).equivFun.symm
  let v : (Fin n → k) → ∀ i, Both P G i := fun a i =>
    if hi : i ∈ J then l a ⟨i, hi⟩ else pair (e₀ i)
  have hv (i) : Poly (fun a => v a i) := by
    by_cases hi : i ∈ J
    · simp only [v, dif_pos hi]
      exact (Poly.linear l.toLinearMap).post (LinearMap.proj ⟨i, hi⟩)
    · simp only [v, dif_neg hi]
      exact FiberTests.Poly.const _
  let O := {p : MvPolynomial (Fin n) k | ∀ a, Checks P G s t (v a) → MvPolynomial.eval a p = 0}
  have laws (a) : (∀ p ∈ O, MvPolynomial.eval a p = 0) ↔ Checks P G s t (v a) := by
    refine ⟨fun hp => ?_, fun ha p h => h a ha⟩
    by_contra hn
    obtain ⟨p, hne, hz⟩ := check_poly P G s t v hv a hn
    exact hne (hp p hz)
  choose q hq using fun i => (hv X) ((LinearMap.proj i).comp b.toLinearMap)
  apply signs_of_image _ _ O (fun a => b (v a X)) q (fun a i => hq i a)
  intro e
  constructor
  · rintro ⟨g, hg, hp, rfl⟩
    let a := l.symm (fun i => pair (g i.val))
    have he (i) (hi : i ∈ J) : v a i = pair (g i) := by
      simp [v, hi, a]
    have hmem (i) (hi : i ∈ s) : i ∈ J := Set.mem_insert_of_mem _ (Or.inl hi)
    refine ⟨a, (laws a).mpr ?_, congrArg b (he X (Set.mem_insert _ _))⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i ∈ J
      · rw [he i h]; constructor <;> ext <;> simp [pair]
      · constructor <;> ext <;> simp [v,h,pair]
    · intro y hy
      rw [he y.1 (Set.mem_insert_of_mem _ (Or.inr ⟨y, hy, rfl⟩)), hp y hy]
      rfl
    · intro i hi j hj' f
      rw [he i (hmem i hi), he j (hmem j hj')]
      exact hg.1 i hi j hj' f
    · intro hu
      rw [he _ (hmem _ hu)]
      exact hg.2.1 hu
    · intro i hi j hj' hij
      rw [he _ (hmem _ hij), he i (hmem i hi), he j (hmem j hj')]
      exact hg.2.2 i hi j hj' hij
  · rintro ⟨a, ha, he⟩
    have hw := (laws a).mp ha
    let g : ∀ i, Link P G i :=
      fun i => LinearEquiv.ofLinearMap (v a i).1 (v a i).2 (hw.1 i).2 (hw.1 i).1
    refine ⟨g, hw.2.2, fun y hy => LinearEquiv.toLinearMap_injective (hw.2.1 y hy), ?_⟩
    exact LinearEquiv.toLinearMap_injective (congrArg Prod.fst (b.injective he))

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur FiberTests
open MatrixTests (testUnit)
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

variable {P G}

def translate₁ (b c : Link P G X) : Both P G X →ₗ[k] Both P G X where
  toFun p := (c.toLinearMap.comp (b.symm.toLinearMap.comp p.1),
    p.2.comp (b.toLinearMap.comp c.symm.toLinearMap))
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp

def translate₂ (b c : Link P G X) : Both P G X →ₗ[k] Both P G X where
  toFun p := (c.toLinearMap.comp (p.2.comp b.toLinearMap),
    b.symm.toLinearMap.comp (p.1.comp c.symm.toLinearMap))
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp

lemma link_translates {d : ℕ} (l : Both P G X ≃ₗ[k] (Fin d → k)) :
    Translates (fun a : Link P G X => l (pair a)) link3 := by
  intro p b c
  constructor
  · obtain ⟨q,hq⟩ := polynomial_pullback l (translate₁ b c) p
    exact ⟨q,fun a => hq (pair a)⟩
  · obtain ⟨q,hq⟩ := polynomial_pullback l (translate₂ b c) p
    exact ⟨q,fun a => hq (pair a)⟩

attribute [local instance] dimForm

lemma separated_links [IsAlgClosed k] (e₀ : ∀ X, Link P G X) :
    Separated k (Coherent P G) := by
  intro X
  let l := (Module.finBasis k (Both P G X)).equivFun
  refine ⟨_,fun a => l (pair a),fun s hs t ht => ?_⟩
  exact separate_coset proof_H2 _ _ (link_translates l)
    (by intro a c; ext; simp [link3]) _ (projected_coherent P G e₀ X s hs t ht l)
    (fun a b hb c hc => coherent_coset X s t a b c hb hc)

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur FiberTests
open MatrixTests (testUnit)
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  (P : TensorFunctor A B) (G : TensorFunctor A D) {X Y Z : A.carrier}

attribute [local instance] dimForm

lemma link_exists [IsAlgClosed k] (hb : Nilpotence.MN B) (hd : Nilpotence.MN D) (X : A.carrier) :
    Nonempty (Link P G X) :=
  ⟨LinearEquiv.ofFinrankEq _ _ (rank_eq P G hb hd X)⟩

variable {P G}

lemma basis_mix {m n : ℕ} (a : Module.Basis (Fin m) k (Form P X))
    (b : Module.Basis (Fin n) k (Form P Y)) (t : Family P G)
    (h : ∀ i j, t.app _ (mix P (a i) (b j)) = mix G (t.app _ (a i)) (t.app _ (b j))) :
    ∀ x y, t.app _ (mix P x y) = mix G (t.app X x) (t.app Y y) := by
  intro x y
  change t.app _ (mixer P X Y x y) = mixer G X Y (t.app X x) (t.app Y y)
  rw [← a.sum_repr x,← b.sum_repr y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,Finset.smul_sum]
  simp only [show ∀ i j, t.app _ (mixer P X Y (a i) (b j)) =
    mixer G X Y (t.app _ (a i)) (t.app _ (b j)) from h]

theorem finite_link [IsAlgClosed k] (hb : Nilpotence.MN B) (hd : Nilpotence.MN D)
    (s : Set A.carrier) (hs : s.Finite) : ∃ e, Coherent P G s e := by
  classical
  let b := fun X => Module.finBasis k (Form P X)
  let S (X : A.carrier) := Set.range (fun i => test P (b X i))
  have h : (⋃ X ∈ s, S X).Finite := hs.biUnion fun X _ => Set.finite_range _
  obtain ⟨t,ht,hin⟩ := injective_on P G hd s hs _ h
  have hm {X Y} (hx : X ∈ s) (hy : Y ∈ s) (x : Form P X) (y : Form P Y) :
      t.app _ (mix P x y) = mix G (t.app _ x) (t.app _ y) :=
    basis_mix (b X) (b Y) t (fun i j => ht _ (Set.mem_iUnion₂.mpr ⟨X,hx,i,rfl⟩)
      _ (Set.mem_iUnion₂.mpr ⟨Y,hy,j,rfl⟩)) x y
  have he (X) : ∃ e : Link P G X, X ∈ s → ∀ x, e x = t.app X x := by
    by_cases hx : X ∈ s
    · have hv := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (rank_eq P G hb hd X) (f := t.app X)).mp (hin X hx)
      exact ⟨LinearEquiv.ofBijective _ ⟨hin _ hx,hv⟩,fun _ _ => rfl⟩
    exact ⟨Classical.choice (link_exists P G hb hd X),fun h => (hx h).elim⟩
  choose e he using he
  refine ⟨e,?_,?_,?_⟩
  · intro X hx Y hy f a
    rw [he X hx,he Y hy,t.natural]
  · intro hu
    rw [he _ hu,t.unit]
  intro X hx Y hy hxy a c
  rw [he _ hxy,he X hx,he Y hy,hm hx hy]

theorem global_link [IsAlgClosed k] (hb : Nilpotence.MN B) (hd : Nilpotence.MN D) :
    ∃ e, Coherent P G Set.univ e := by
  classical
  let e₀ := fun X => Classical.choice (link_exists P G hb hd X)
  obtain ⟨e,he⟩ := patch proof_H1 (coherent_mono P G) (coherent_local P G)
    (separated_links e₀) (finite_link hb hd)
  refine ⟨e,?_,?_,?_⟩
  · intro X _ Y _
    have h := he _ ((Set.finite_singleton Y).insert X)
    exact h.1 _ (by simp) _ (by simp)
  · exact fun _ => (he _ (Set.finite_singleton _)).2.1 rfl
  · intro X _ Y _ _
    have h := he _ (((Set.finite_singleton (X ⊗ Y)).insert Y).insert X)
    exact h.2.2 _ (by simp) _ (by simp) (by simp)

end
end OMA.S_arxiv_2306_09745.Correspondence

open OMA.S_arxiv_2306_09745
#print axioms Correspondence.global_link
