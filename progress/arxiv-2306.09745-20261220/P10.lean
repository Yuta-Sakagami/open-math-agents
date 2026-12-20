import P9

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.LocalCover
universe u

noncomputable section

open Schur FiberTests

variable {k : Type u} [Field k] {A : PretannakianCat k}
  {M P X Y W : A.carrier}

/-- No proper subobject maps nontrivially to the unit along this cover. -/
def Tight (p : P ⟶ 𝟙_ A.carrier) : Prop :=
  p ≠ 0 ∧ ∀ (W : A.carrier) (i : W ⟶ P), i ≫ p ≠ 0 → Epi i

variable {p : P ⟶ 𝟙_ A.carrier}

lemma Tight.epi (h : Tight p) : Epi p := by
  have := simple_unit A
  exact epi_of_nonzero_to_simple h.1

lemma Tight.scalar (h : Tight p) (g : P ⟶ 𝟙_ A.carrier) :
    ∃ c : k, g = c • p := by
  have := h.epi
  have hz : kernel.ι p ≫ g = 0 := by
    by_contra hn
    have := simple_unit A
    have := epi_of_nonzero_to_simple hn
    have hg : g ≠ 0 := fun he => hn (by rw [he,comp_zero])
    have he : kernel.ι g ≫ p = 0 := by
      by_contra ha
      have := h.2 _ _ ha
      exact hg ((cancel_epi (kernel.ι g)).mp (by rw [kernel.condition,comp_zero]))
    have := epi_of_nonzero_to_simple hg
    let f := Abelian.epiDesc g p he
    have hf : g ≫ f = p := Abelian.comp_epiDesc _ _ _
    have nz : f ≠ 0 := fun hz => h.1 (by rw [← hf,hz,comp_zero])
    have := mono_of_nonzero_from_simple nz
    apply hn
    apply (cancel_mono f).mp
    rw [Category.assoc,hf,kernel.condition,zero_comp]
  let v := Abelian.epiDesc p g hz
  have hv : p ≫ v = g := Abelian.comp_epiDesc _ _ _
  obtain ⟨c,hc⟩ := A.isPretannakian.endUnit_bijective.2 v
  change c • 𝟙 (𝟙_ A.carrier) = v at hc
  exact ⟨c,by rw [← hv,← hc,Linear.comp_smul,Category.comp_id]⟩

theorem shrink (g : X ⟶ 𝟙_ A.carrier) (hg : g ≠ 0) :
    ∃ (P : A.carrier) (i : P ⟶ X), Tight (i ≫ g) := by
  have := (A.isPretannakian.finiteLength X).1
  suffices aux : ∀ S : Subobject X, ∀ (V : A.carrier) (i : V ⟶ X) [Mono i],
      Subobject.mk i = S → i ≫ g ≠ 0 →
      ∃ (P : A.carrier) (j : P ⟶ X), Tight (j ≫ g) by
    exact aux _ X (𝟙 X) rfl (by simpa)
  intro S
  induction S using (wellFounded_lt (α := Subobject X)).induction with
  | h S ih =>
    intro V i mi hi hn
    by_cases h : Tight (i ≫ g)
    · exact ⟨V,i,h⟩
    obtain ⟨W,f,hf,ne⟩ : ∃ (W : A.carrier) (f : W ⟶ V), f ≫ i ≫ g ≠ 0 ∧ ¬Epi f := by
      by_contra! hz
      exact h ⟨hn,hz⟩
    have n : ¬ IsIso (image.ι f) := by
      intro a
      apply ne
      rw [← image.fac f]
      infer_instance
    have lt : Subobject.mk (image.ι f ≫ i) < S := by
      rw [← hi]
      exact Subobject.mk_lt_mk_of_comm _ rfl n
    apply ih _ lt _ (image.ι f ≫ i) rfl
    intro e
    apply hf
    rw [← image.fac f, Category.assoc, ← Category.assoc (image.ι f),e,comp_zero]

lemma Tight.rank_le (h : Tight p) (S : A.carrier) [Simple S] :
    Module.finrank k (P ⟶ S) ≤ 1 := by
  by_cases hz : ∀ g : P ⟶ S, g = 0
  · have : Subsingleton (P ⟶ S) := ⟨fun f g => (hz f).trans (hz g).symm⟩
    simp [Module.finrank_zero_of_subsingleton]
  obtain ⟨g,hg⟩ := not_forall.mp hz
  have := epi_of_nonzero_to_simple hg
  have he : kernel.ι g ≫ p = 0 := by
    by_contra ha
    have := h.2 _ _ ha
    exact hg ((cancel_epi (kernel.ι g)).mp (by rw [kernel.condition,comp_zero]))
  let v := Abelian.epiDesc g p he
  have hv : g ≫ v = p := Abelian.comp_epiDesc _ _ _
  have nz : v ≠ 0 := fun hz => h.1 (by rw [← hv,hz,comp_zero])
  have := mono_of_nonzero_from_simple nz
  apply finrank_le_one g
  intro w
  obtain ⟨c,hc⟩ := h.scalar (w ≫ v)
  exact ⟨c,(cancel_mono v).mp (by rw [hc,Linear.smul_comp,hv])⟩

lemma right_rank (P : A.carrier) (q : X ⟶ Y) :
    Module.finrank k (P ⟶ X) ≤ Module.finrank k (P ⟶ Y) +
      Module.finrank k (P ⟶ kernel q) := by
  have := finite_hom A P X
  have := finite_hom A P Y
  have := finite_hom A P (kernel q)
  let f := Linear.rightComp k P q
  let g := Linear.rightComp k P (kernel.ι q)
  have h : LinearMap.ker f ≤ LinearMap.range g := by
    intro t ht
    have hn : t ≫ q = 0 := LinearMap.mem_ker.mp ht
    exact ⟨kernel.lift q t hn, kernel.lift_ι q t hn⟩
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_le _) ((Submodule.finrank_mono h).trans
    (LinearMap.finrank_range_le g))

theorem uniform (M : A.carrier) :
    ∃ n : ℕ, ∀ (P : A.carrier) (p : P ⟶ 𝟙_ A.carrier), Tight p →
      Module.finrank k (P ⟶ M) ≤ n := by
  have := (A.isPretannakian.finiteLength M).1
  suffices aux : ∀ S : Subobject M, ∀ (V : A.carrier) (i : V ⟶ M) [Mono i],
      Subobject.mk i = S →
      ∃ n : ℕ, ∀ (P : A.carrier) (p : P ⟶ 𝟙_ A.carrier), Tight p →
        Module.finrank k (P ⟶ V) ≤ n by
    exact aux _ M (𝟙 M) rfl
  intro S
  induction S using (wellFounded_lt (α := Subobject M)).induction with
  | h S ih =>
    intro V i mi hi
    by_cases hz : IsZero V
    · refine ⟨0,fun P _ _ => ?_⟩
      have : Subsingleton (P ⟶ V) := ⟨hz.eq_of_tgt⟩
      simp [Module.finrank_zero_of_subsingleton]
    have := (A.isPretannakian.finiteLength V).2
    obtain ⟨U,q,ep,su⟩ := simple_quotient V hz
    have nq : q ≠ 0 := fun h => Simple.not_isZero U (IsZero.of_epi_eq_zero _ h)
    have lt : Subobject.mk (kernel.ι q ≫ i) < S := by
      rw [← hi]
      exact Subobject.mk_lt_mk_of_comm _ rfl (kernel_not_iso_of_nonzero nq)
    obtain ⟨n,hn⟩ := ih _ lt _ (kernel.ι q ≫ i) rfl
    exact ⟨1+n,fun P p h => (right_rank P q).trans
      (Nat.add_le_add (h.rank_le U) (hn P p h))⟩

def Best (M : A.carrier) (p : P ⟶ 𝟙_ A.carrier) : Prop :=
  Tight p ∧ ∀ (V : A.carrier) (q : V ⟶ 𝟙_ A.carrier), Tight q →
    Module.finrank k (V ⟶ M) ≤ Module.finrank k (P ⟶ M)

theorem best_exists (M : A.carrier) :
    ∃ (P : A.carrier) (p : P ⟶ 𝟙_ A.carrier), Best M p := by
  classical
  obtain ⟨N,hN⟩ := uniform M
  let pred (n : ℕ) := ∃ (P : A.carrier) (p : P ⟶ 𝟙_ A.carrier),
    Tight p ∧ Module.finrank k (P ⟶ M) = n
  let s := (Finset.range (N+1)).filter pred
  have mem (P : A.carrier) (p : P ⟶ 𝟙_ A.carrier) (hp : Tight p) :
      Module.finrank k (P ⟶ M) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN P p hp)), P,p,hp,rfl⟩
  have ne : s.Nonempty := by
    obtain ⟨P,p,hp⟩ := shrink (𝟙 (𝟙_ A.carrier))
      ((IsZero.iff_id_eq_zero _).not.mp (nonzero_unit A))
    exact ⟨_,mem _ _ hp⟩
  obtain ⟨P,p,hp,e⟩ := (Finset.mem_filter.mp (s.max'_mem ne)).2
  exact ⟨P,p,hp,fun V q h => e.symm ▸ Finset.le_max' s _ (mem V q h)⟩

/-- Every cover of P has a refinement on which no new maps to the
prescribed test object appear. -/
theorem Best.refine (h : Best M p) (u : X ⟶ P) [Epi u] :
    ∃ (V : A.carrier) (v : V ⟶ X), Epi (v ≫ u) ∧
      ∀ f : V ⟶ M, ∃ g : P ⟶ M, (v ≫ u) ≫ g = f := by
  have hv : u ≫ p ≠ 0 := by
    intro e
    exact h.1.1 ((cancel_epi u).mp (by rw [e,comp_zero]))
  obtain ⟨V,v,ht⟩ := shrink _ hv
  have ep := h.1.2 V (v ≫ u) (by rw [Category.assoc]; exact ht.1)
  have := finite_hom A P M
  have := finite_hom A V M
  let L := Linear.leftComp k M (v ≫ u)
  have hi : Function.Injective L := fun _ _ e => (cancel_epi _).mp e
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) (h.2 _ _ ht)
  exact ⟨V,v,ep,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi⟩

lemma lift_locally {r : X ⟶ Y} {w : P ⟶ Y} (h : w ≫ cokernel.π r = 0) :
    ∃ (V : A.carrier) (g : V ⟶ P) (z : V ⟶ X), Epi g ∧ g ≫ w = z ≫ r := by
  let t : P ⟶ Abelian.image r := kernel.lift _ w h
  let f := Abelian.factorThruImage r
  have ht : t ≫ Abelian.image.ι r = w := kernel.lift_ι _ _ _
  refine ⟨_,pullback.snd f t,pullback.fst f t,inferInstance,?_⟩
  refine (congrArg (pullback.snd f t ≫ ·) ht.symm).trans ?_
  rw [← Category.assoc, ← pullback.condition, Category.assoc]
  rw [show f ≫ Abelian.image.ι r = r from Abelian.image.fac r]

/-- Relative projectivity for all relations with source a summand of
a finite direct sum of the test object. -/
theorem Best.lift {ι : Type} [Fintype ι] (h : Best M p)
    (e : ι → (M ⟶ X)) (q : ι → (X ⟶ M)) (ht : ∑ i, q i ≫ e i = 𝟙 X)
    {r : X ⟶ Y} {w : P ⟶ Y} (hw : w ≫ cokernel.π r = 0) :
    ∃ z : P ⟶ X, z ≫ r = w := by
  obtain ⟨V,g,z,ep,hz⟩ := lift_locally hw
  obtain ⟨T,v,ev,fac⟩ := h.refine g
  choose u hu using fun i => fac (v ≫ z ≫ q i)
  have hh : (v ≫ g) ≫ ∑ i, u i ≫ e i = v ≫ z := by
    rw [Preadditive.comp_sum]
    simp only [← Category.assoc (v ≫ g),hu,Category.assoc,← Preadditive.comp_sum,ht,
      Category.comp_id]
  exact ⟨∑ i, u i ≫ e i,(cancel_epi (v ≫ g)).mp
    (by rw [← Category.assoc,hh,Category.assoc,Category.assoc,hz])⟩

end
end OMA.S_arxiv_2306_09745.LocalCover

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.LocalCover
universe u

noncomputable section

open Schur FiberTests

variable {k : Type u} [Field k] {A : PretannakianCat k}
  {M P X Y W : A.carrier}

variable {n : ℕ} (b : Module.Basis (Fin n) k (P ⟶ M))

def indexTrace (q : Fin n → (X ⟶ M)) : (P ⟶ X) →ₗ[k] k where
  toFun t := ∑ i, b.repr (t ≫ q i) i
  map_add' f g := by
    simp [Preadditive.add_comp, Finsupp.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by
    simp [Linear.smul_comp, Finsupp.smul_apply, Finset.mul_sum]

def column (e : Fin n → (M ⟶ X)) (u : M ⟶ M) (i : Fin n) : M ⟶ X :=
  u ≫ e i - ∑ j, b.repr (b j ≫ u) i • e j

variable (e : Fin n → (M ⟶ X)) (q : Fin n → (X ⟶ M))
  (h1 : ∀ i, e i ≫ q i = 𝟙 M) (h0 : ∀ i j, i ≠ j → e i ≫ q j = 0)

include h1 h0 in
lemma trace_one (t : P ⟶ M) (i : Fin n) : indexTrace b q (t ≫ e i) = b.repr t i := by
  change ∑ j, b.repr ((t ≫ e i) ≫ q j) j = b.repr t i
  rw [Finset.sum_eq_single i,Category.assoc,h1,Category.comp_id]
  · intro j _ hj
    rw [Category.assoc,h0 i j (Ne.symm hj),comp_zero,map_zero,Finsupp.zero_apply]
  · simp

lemma sum_entry (t : P ⟶ M) (u : M ⟶ M) (i : Fin n) :
    ∑ j, b.repr (b j ≫ u) i * b.repr t j = b.repr (t ≫ u) i := by
  have ht := congrArg (fun f => b.repr (f ≫ u) i) (b.sum_repr t)
  simp only [Preadditive.sum_comp,Linear.smul_comp,map_sum,Finsupp.finsetSum_apply,
    map_smul,Finsupp.smul_apply,smul_eq_mul] at ht
  simpa only [mul_comm] using ht

include h1 h0 in
lemma trace_column (t : P ⟶ M) (u : M ⟶ M) (i : Fin n) :
    indexTrace b q (t ≫ column b e u i) = 0 := by
  simp only [column,Preadditive.comp_sub,Preadditive.comp_sum,Linear.comp_smul,map_sub,map_sum,
    map_smul,← Category.assoc t u,trace_one b e q h1 h0,smul_eq_mul,sum_entry,sub_self]

lemma unit_value {p : P ⟶ 𝟙_ A.carrier} (hp : Tight p)
    {i : 𝟙_ A.carrier ⟶ M} {s : M ⟶ 𝟙_ A.carrier} (hi : i ≫ s = 𝟙 _)
    (c : Fin n → k) (hc : ∀ j, b j ≫ s = c j • p) :
    ∑ j, c j * b.repr (p ≫ i) j = 1 := by
  have h := congrArg (· ≫ s) (b.sum_repr (p ≫ i))
  simp only [Preadditive.sum_comp,Linear.smul_comp,hc,smul_smul,← Finset.sum_smul,
    Category.assoc,hi,Category.comp_id] at h
  have ht := (smul_left_injective k hp.1) (h.trans (one_smul k p).symm)
  simpa only [mul_comm] using ht

def vector (i : 𝟙_ A.carrier ⟶ M) (c : Fin n → k) : 𝟙_ A.carrier ⟶ X :=
  ∑ j, c j • (i ≫ e j)

include h1 h0 in
lemma trace_vector {p : P ⟶ 𝟙_ A.carrier} (hp : Tight p)
    {i : 𝟙_ A.carrier ⟶ M} {s : M ⟶ 𝟙_ A.carrier} (hi : i ≫ s = 𝟙 _)
    (c : Fin n → k) (hc : ∀ j, b j ≫ s = c j • p) :
    indexTrace b q (p ≫ vector e i c) = 1 := by
  simp only [vector,Preadditive.comp_sum,Linear.comp_smul,← Category.assoc p i,map_sum,map_smul,
    trace_one b e q h1 h0,smul_eq_mul]
  exact unit_value b hp hi c hc

include h1 h0 in
lemma survives {p : P ⟶ 𝟙_ A.carrier} (hp : Best M p)
    {i : 𝟙_ A.carrier ⟶ M} {s : M ⟶ 𝟙_ A.carrier} (hi : i ≫ s = 𝟙 _)
    (c : Fin n → k) (hc : ∀ j, b j ≫ s = c j • p)
    {ι : Type} [Fintype ι] (a : ι → (M ⟶ W)) (d : ι → (W ⟶ M))
    (ht : ∑ j, d j ≫ a j = 𝟙 W) (r : W ⟶ X)
    (hr : ∀ j, ∃ u l, a j ≫ r = column b e u l) :
    vector e i c ≫ cokernel.π r ≠ 0 := by
  intro hz
  obtain ⟨z,he⟩ := hp.lift a d ht
    (show (p ≫ vector e i c) ≫ cokernel.π r = 0 by rw [Category.assoc,hz,comp_zero])
  have hh : indexTrace b q (z ≫ r) = 0 := by
    rw [← Category.id_comp r,← ht,Preadditive.sum_comp, Preadditive.comp_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨u,l,hu⟩ := hr j
    rw [Category.assoc (d j),hu,← Category.assoc,trace_column b e q h1 h0]
  rw [he,trace_vector b e q h1 h0 hp.1 hi c hc] at hh
  exact one_ne_zero hh

def Balanced (y : Fin n → (M ⟶ Y)) (u : M ⟶ M) : Prop :=
  ∀ l, u ≫ y l = ∑ j, b.repr (b j ≫ u) l • y j

lemma balanced_all {m : ℕ} (a : Module.Basis (Fin m) k (M ⟶ M))
    (y : Fin n → (M ⟶ Y)) (h : ∀ j, Balanced b y (a j)) : ∀ u, Balanced b y u := by
  intro u
  have hu : u ∈ Submodule.span k (Set.range a) := by rw [a.span_eq]; trivial
  induction hu using Submodule.span_induction with
  | mem f hf => obtain ⟨j,rfl⟩ := hf; exact h j
  | zero => intro l; simp
  | add x z _ _ hx hz =>
    intro l
    simp only [Preadditive.add_comp,Preadditive.comp_add,hx l,hz l,map_add,Finsupp.add_apply,
      add_smul,Finset.sum_add_distrib]
  | smul c x _ hx =>
    intro l
    simp only [Linear.smul_comp,Linear.comp_smul, hx l,map_smul,Finsupp.smul_apply,
      smul_eq_mul, Finset.smul_sum,smul_smul]

theorem balanced_family {p : P ⟶ 𝟙_ A.carrier} (hp : Best M p)
    {i : 𝟙_ A.carrier ⟶ M} {s : M ⟶ 𝟙_ A.carrier} (hi : i ≫ s = 𝟙 _)
    (c : Fin n → k) (hc : ∀ j, b j ≫ s = c j • p) :
    ∃ (Y : A.carrier) (y : Fin n → (M ⟶ Y)),
      (∀ u, Balanced b y u) ∧ vector y i c ≠ 0 := by
  classical
  have := finite_hom A M M
  have : HasFiniteBiproducts A.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  let m := Module.finrank k (M ⟶ M)
  let a := Module.finBasis k (M ⟶ M)
  let S := fun _ : Fin n => M
  let T := fun _ : Fin m × Fin n => M
  let r : (⨁ T) ⟶ ⨁ S :=
    biproduct.desc (fun j => column b (biproduct.ι S) (a j.1) j.2)
  have hr (j : Fin m × Fin n) :
      biproduct.ι T j ≫ r = column b (biproduct.ι S) (a j.1) j.2 := biproduct.ι_desc _ _
  let y := fun l => biproduct.ι S l ≫ cokernel.π r
  refine ⟨_,y,balanced_all b a y ?_,?_⟩
  · intro j l
    have hz := congrArg (· ≫ cokernel.π r) (hr (j,l)).symm
    dsimp only at hz
    rw [Category.assoc _ r,cokernel.condition,comp_zero] at hz
    apply sub_eq_zero.mp
    simpa only [y,column,Preadditive.sub_comp,Category.assoc,
      Preadditive.sum_comp,Linear.smul_comp] using hz
  · have hn := survives b (biproduct.ι S) (biproduct.π S) (biproduct.ι_π_self S)
      (by intro j l h; rw [biproduct.ι_π,dif_neg h]) hp hi c hc
      (biproduct.ι T) (biproduct.π T) biproduct.total r
      (fun j => ⟨_,_,hr j⟩)
    simpa only [vector,y,Preadditive.sum_comp,Linear.smul_comp,Category.assoc] using hn

end
end OMA.S_arxiv_2306_09745.LocalCover

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.LocalCover
universe u

noncomputable section

open Schur FiberTests

variable {k : Type u} [Field k] {A : PretannakianCat k}
  {M P X Y W : A.carrier}

variable {D : PretannakianCat k} (F G : TensorFunctor A D)

variable {n : ℕ} (b : Module.Basis (Fin n) k (P ⟶ M))

variable (y : Fin n → (M ⟶ Y))

def average : F.functor.obj M ⊗ G.functor.obj P ⟶ F.functor.obj Y ⊗ G.functor.obj M :=
  ∑ l, F.functor.map (y l) ⊗ₘ G.functor.map (b l)

lemma map_repr (v : P ⟶ M) :
    ∑ i, b.repr v i • G.functor.map (b i) = G.functor.map v := by
  simpa only [G.functor.map_sum, G.functor.map_smul] using
    congrArg G.functor.map (b.sum_repr v)

lemma intertwines (h : ∀ f, Balanced b y f) (u : M ⟶ M) :
    F.functor.map u ▷ G.functor.obj P ≫ average F G b y =
      average F G b y ≫ F.functor.obj Y ◁ G.functor.map u := by
  simp only [average, Preadditive.comp_sum,Preadditive.sum_comp,
    whiskerRight_comp_tensorHom,tensorHom_comp_whiskerLeft,← Functor.map_comp,h u _,
    F.functor.map_sum, F.functor.map_smul,CategoryTheory.sum_tensor]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_repr G b (b j ≫ u),tensor_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul]

lemma avg_unit (i : 𝟙_ A.carrier ⟶ M) (s : M ⟶ 𝟙_ A.carrier)
    (p : P ⟶ 𝟙_ A.carrier) (c : Fin n → k) (hc : ∀ j, b j ≫ s = c j • p) :
    F.functor.map i ▷ G.functor.obj P ≫ average F G b y ≫ F.functor.obj Y ◁ G.functor.map s =
    F.functor.map (vector y i c) ⊗ₘ G.functor.map p := by
  simp only [average,vector,Preadditive.sum_comp,Preadditive.comp_sum,
    tensorHom_comp_whiskerLeft,whiskerRight_comp_tensorHom, ← Functor.map_comp,
    hc,F.functor.map_sum,F.functor.map_smul,G.functor.map_smul,CategoryTheory.sum_tensor]
  apply Finset.sum_congr rfl
  intro l _
  rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul]

theorem finite_kernel (M : A.carrier)
    (i : 𝟙_ A.carrier ⟶ M) (s : M ⟶ 𝟙_ A.carrier) (hi : i ≫ s = 𝟙 _) :
    ∃ (P J : A.carrier) (p : P ⟶ 𝟙_ A.carrier) (j : 𝟙_ A.carrier ⟶ J)
      (t : F.functor.obj M ⊗ G.functor.obj P ⟶ F.functor.obj J ⊗ G.functor.obj M),
      Epi p ∧ Mono j ∧
      (∀ f : M ⟶ M, F.functor.map f ▷ G.functor.obj P ≫ t =
        t ≫ F.functor.obj J ◁ G.functor.map f) ∧
      F.functor.map i ▷ G.functor.obj P ≫ t ≫ F.functor.obj J ◁ G.functor.map s =
        F.functor.map j ⊗ₘ G.functor.map p := by
  obtain ⟨P,p,hp⟩ := best_exists M
  have := finite_hom A P M
  let b := Module.finBasis k (P ⟶ M)
  choose c hc using fun l => hp.1.scalar (b l ≫ s)
  obtain ⟨J,y,hy,hj⟩ := balanced_family b hp hi c hc
  have := simple_unit A
  exact ⟨P,J,p,vector y i c,average F G b y,hp.1.epi,
    mono_of_nonzero_from_simple hj,intertwines F G b y hy,avg_unit F G b y i s p c hc⟩

/-- A common parameter for all arrows between the chosen objects. -/
structure Family (S : Set A.carrier) (hs : 𝟙_ A.carrier ∈ S) where
  P : A.carrier
  J : A.carrier
  p : P ⟶ 𝟙_ A.carrier
  j : 𝟙_ A.carrier ⟶ J
  ep : Epi p
  mj : Mono j
  t : ∀ X ∈ S, F.functor.obj X ⊗ G.functor.obj P ⟶ F.functor.obj J ⊗ G.functor.obj X
  natural : ∀ {X Y} (hx : X ∈ S) (hy : Y ∈ S) (f : X ⟶ Y),
    F.functor.map f ▷ G.functor.obj P ≫ t Y hy = t X hx ≫ F.functor.obj J ◁ G.functor.map f
  normalize : t _ hs = F.functor.map j ⊗ₘ G.functor.map p

/-- Finite, parameterized comparison of arbitrary exact tensor functors.
The construction of the two parameter objects took place in the source. -/
theorem finite_family (S : Set A.carrier) (hs : 𝟙_ A.carrier ∈ S) (fin : S.Finite) :
    Nonempty (Family F G S hs) := by
  obtain ⟨M,hM⟩ := common_retract S fin
  choose i s h using hM
  obtain ⟨P,J,p,j,t,ep,mj,nat,hu⟩ := finite_kernel F G M (i _ hs) (s _ hs) (h _ hs)
  refine ⟨⟨P,J,p,j,ep,mj,fun X hx =>
    F.functor.map (i X hx) ▷ G.functor.obj P ≫ t ≫ F.functor.obj J ◁ G.functor.map (s X hx),
    ?_,hu⟩⟩
  intro X Y hx hy f
  have a := congrArg (fun z => F.functor.map (i X hx) ▷ G.functor.obj P ≫ z ≫
    F.functor.obj J ◁ G.functor.map (s Y hy)) (nat (s X hx ≫ f ≫ i Y hy))
  simp only [← comp_whiskerRight_assoc,← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp,
    Category.assoc,h,Category.comp_id] at a ⊢
  rw [← Category.assoc (i X hx),h,Category.id_comp] at a
  exact a

end
end OMA.S_arxiv_2306_09745.LocalCover


#print axioms OMA.S_arxiv_2306_09745.LocalCover.best_exists
#print axioms OMA.S_arxiv_2306_09745.LocalCover.Best.lift
#print axioms OMA.S_arxiv_2306_09745.LocalCover.balanced_family
#print axioms OMA.S_arxiv_2306_09745.LocalCover.finite_family
