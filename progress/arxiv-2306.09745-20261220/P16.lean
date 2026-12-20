import P15

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

variable {R}

/-- Multiplication by arbitrarily many copies of w still leaves a nonzero test. -/
def Persists (w a : Probe R) : Prop := ∀ m, ¬ Vanish R (prod a (power w m))

variable {w a b : Probe R}

lemma Vanish.repack {c d : Probe R} (h : Vanish R (prod (prod a (prod b c)) d)) :
    Vanish R (prod (prod (prod a b) c) d) := by
  apply h.of_triangle ((α_ a.U b.U c.U).hom ▷ d.U) ((α_ a.X b.X c.X).hom ▷ d.X)
  let A := prod (prod a b) c
  let B := prod a (prod b c)
  change ((A.f ⊗ₘ d.f) ≫ μ R _ _) ≫ _ = _ ≫ (B.f ⊗ₘ d.f) ≫ μ R _ _
  rw [Category.assoc, ← μ_natural_left, tensorHom_comp_whiskerRight_assoc,
    whiskerRight_comp_tensorHom_assoc]
  rw [show A.f ≫ _ = _ ≫ B.f from prod_assoc (a := a) (b := b) (c := c)]

lemma Persists.more (h : Persists w a) (n : ℕ) : Persists w (prod a (power w n)) := by
  induction n with
  | zero =>
    rw [power_zero]
    intro m he
    exact h m he.last.right_unit
  | succ n ih =>
    rw [power_succ]
    intro m he
    apply ih (m+1)
    rw [power_succ]
    exact he.repack.last.assoc

lemma delay (w a b : Probe R) (n : ℕ) (ha : Persists w a)
    (h : Vanish R (prod a (power b n))) :
    ∃ c, Persists w c ∧ Vanish R (prod c b) ∧
      ∀ d, Vanish R (prod a d) → Vanish R (prod c d) := by
  induction n generalizing a with
  | zero =>
    rw [power_zero] at h
    exact (ha 0 (h.right_unit.prod_right _)).elim
  | succ n ih =>
    by_cases h0 : Persists w (prod a b)
    · rw [power_succ] at h
      obtain ⟨c,hc,h1,h2⟩ := ih (prod a b) h0 h.unassoc.last
      exact ⟨c,hc,h1,fun d hd => h2 d (hd.prod_right b).last⟩
    unfold Persists at h0
    push Not at h0
    obtain ⟨m,hm⟩ := h0
    exact ⟨_,ha.more m,hm.last,fun _ hd => (hd.prod_right _).last⟩

lemma avoid (hn : Nilpotence.MN D) (hw : ∀ m, ¬ Vanish R (power w m))
    (S : Set (Probe R)) (hs : S.Finite)
    (h : ∀ a ∈ S, ∀ v : R.obj a.X ⟶ 𝟙_ D.carrier, a.f ≫ v = 0) :
    ∃ c, Persists w c ∧ ∀ a ∈ S, Vanish R (prod c a) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨first R,fun m hm => hw m hm.swap.right_unit,by simp⟩
  | @insert b S _ _ ih =>
    obtain ⟨a,ha,hS⟩ := ih fun x hx => h x (Set.mem_insert_of_mem _ hx)
    obtain ⟨n,hb⟩ := nil hn b (h _ (Set.mem_insert _ _))
    obtain ⟨c,hc,h1,h2⟩ := delay w a b n ha (hb.prod_left a)
    refine ⟨c,hc,?_⟩
    rintro x (rfl|hx)
    · exact h1
    · exact h2 x (hS _ hx)

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

variable {R}

lemma choose_nonzero (c : Probe R) (W : B) (hc : ¬ Vanish R (prod (whole R W) c)) (L : Set (Probe R)) (hl : L.Finite)
    (h : ∀ b ∈ L, Vanish R (prod b c)) (S : Set B) (hs : S.Finite) :
    ∃ (T : D.carrier) (t : ∀ X, R.obj X ⟶ T), Compatible R S t ∧
      t W ≠ 0 ∧ ∀ b ∈ L, b.f ≫ t b.X = 0 := by
  obtain ⟨U,hu,hU⟩ := together _ (hl.image (fun b => prod b c))
    (by rintro _ ⟨b,hb,rfl⟩; exact h b hb)
  by_contra hn
  apply hc
  refine ⟨_,hu.union (hs.image (fun X => X ⊗ c.X)),fun T t ht => ?_⟩
  apply (shift_iff t).mp
  simp only [whole,Category.id_comp]
  by_contra he
  apply hn
  refine ⟨_,_,Compatible.shift c (ht.mono Set.subset_union_right),he,?_⟩
  intro b hb
  exact (shift_iff t).mpr (hU T t (ht.mono Set.subset_union_left) _ ⟨b,hb,rfl⟩)

theorem choose_pairs (hn : Nilpotence.MN D) (W : B)
    (hw : ∀ m, ¬ Vanish R (power (whole R W) m))
    (S : Set B) (hs : S.Finite) (a : B → Probe R)
    (h : ∀ X, ∀ v : R.obj (a X).X ⟶ 𝟙_ D.carrier, (a X).f ≫ v = 0) :
    ∃ (T : D.carrier) (t : ∀ X, R.obj X ⟶ T), Compatible R S t ∧
      t W ≠ 0 ∧ (∀ X ∈ S, (a X).f ≫ t (a X).X = 0) ∧
      ∀ X ∈ S, ∀ Y ∈ S, (a X).f ▷ R.obj Y ≫ μ R (a X).X Y ≫ t ((a X).X ⊗ Y) = 0 := by
  obtain ⟨c,hc,h1⟩ := avoid hn hw _ (hs.image a)
    (by rintro _ ⟨X,_,rfl⟩; exact h X)
  have hh := (hs.image a).union ((hs.prod hs).image (fun p => prod (a p.1) (whole R p.2)))
  have hz : ∀ b ∈ _, Vanish R (prod b c) :=
    show ∀ b ∈ a '' S ∪ (fun p : B × B => prod (a p.1) (whole R p.2)) '' S ×ˢ S,
      Vanish R (prod b c) from by
        rintro b (⟨X,hx,rfl⟩|⟨⟨X,Y⟩,hxy,rfl⟩)
        · exact (h1 _ ⟨X,hx,rfl⟩).swap
        · exact ((h1 _ ⟨X,hxy.1,rfl⟩).prod_right _).assoc.swap
  obtain ⟨T,t,ht,h0,ht'⟩ := choose_nonzero c W (fun h => hc 1 (by
    rw [power_succ,power_zero]
    exact (h.swap.prod_right _).last.assoc)) _ hh hz S hs
  refine ⟨T,t,ht,h0,fun X hx => ht' _ (Or.inl ⟨X,hx,rfl⟩),?_⟩
  intro X hx Y hy
  have e := ht' _ (Or.inr ⟨(X,Y),⟨hx,hy⟩,rfl⟩)
  simp only [prod,whole,tensorHom_id,Category.assoc] at e
  exact e

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

variable {R}

lemma find_coeff {V : D.carrier} (d : V ⟶ T) [Mono d]
    (hv : ∀ g : 𝟙_ D.carrier ⟶ V, g ≠ 0 → ∃ v : V ⟶ 𝟙_ D.carrier, g ≫ v ≠ 0)
    (f : P ⟶ V) (h : Head P) (e : kernel.ι h.p ≫ f ≫ d = 0) (hf : f ≫ d ≠ 0) :
    ∃ v : V ⟶ 𝟙_ D.carrier, f ≫ v ≠ 0 := by
  have he : kernel.ι h.p ≫ f = 0 := (cancel_mono d).mp (by rw [Category.assoc,e,zero_comp])
  let a := Abelian.epiDesc h.p f he
  have ha : h.p ≫ a = f := Abelian.comp_epiDesc _ _ _
  by_contra! hh
  have hh' (i : Fin h.n) : h.e i ≫ a = 0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := hv _ hn
    have : a ≫ v = 0 := (cancel_epi h.p).mp (by rw [← Category.assoc,ha,hh,comp_zero])
    exact hv (by rw [Category.assoc,this,comp_zero])
  have : a = 0 := by
    rw [← Category.id_comp a,← h.total,Preadditive.sum_comp]
    simp [hh']
  exact hf (by rw [← ha,this,comp_zero,zero_comp])

theorem scalar_nonzero (hn : Nilpotence.MN D) (W : B)
    (hw : ∀ m, ¬ Vanish R (power (whole R W) m))
    (S : Set B) (hs : S.Finite) (hI : W ∈ S) :
    ∃ t : ∀ X, R.obj X ⟶ 𝟙_ D.carrier, Compatible R S t ∧
      t W ≠ 0 ∧ ∀ X ∈ S, ∀ Y ∈ S, X ⊗ Y ∈ S → Separate t X Y := by
  classical
  let a : B → Probe R := fun X => ⟨X,_,kernel.ι (topPart (R.obj X)).p⟩
  obtain ⟨T,t,ht,h0,h1,h2⟩ := choose_pairs hn W hw S hs a
    (fun X => (topPart (R.obj X)).invisible)
  obtain ⟨V,d,md,hd,hd'⟩ := unit_part T
  have ex (X : B) : ∃ g : R.obj X ⟶ V, X ∈ S → g ≫ d = t X := by
    by_cases hx : X ∈ S
    · obtain ⟨g,hg⟩ := (topPart (R.obj X)).lift d hd (t X) (h1 X hx)
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using ex
  obtain ⟨v,hv⟩ := find_coeff d hd' (g W) (topPart (R.obj W))
    (by rw [hg W hI]; exact h1 W hI) (by rw [hg W hI]; exact h0)
  refine ⟨fun X => g X ≫ v,?_,hv,?_⟩
  · intro X hx Y hy f
    have he : R.map f ≫ g Y = g X := by
      apply (cancel_mono d).mp
      rw [Category.assoc,hg _ hy,hg _ hx,ht X hx Y hy f]
    rw [← Category.assoc,he]
  intro X hx Y hy hxy
  have hz : kernel.ι (topPart (R.obj X)).p ▷ R.obj Y ≫ μ R X Y ≫ g (X ⊗ Y) = 0 := by
    apply (cancel_mono d).mp
    rw [Category.assoc,Category.assoc,hg _ hxy,zero_comp]
    exact h2 X hx Y hy
  unfold Separate
  rw [← Category.assoc (μ R X Y),← Category.assoc,hz,zero_comp]

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

variable {R}

open Filter FiberTests
lemma fixed_entry {ι : Type (u+1)} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (x : ι → V) (hx : ∀ i, x i ≠ 0) :
    ∃ p : Module.Dual k V, ∀ i, ∃ j, i ≤ j ∧ p (x j) ≠ 0 := by
  let b := Module.finBasis k V
  by_contra! hn
  have h (r : Fin (Module.finrank k V)) : ∀ᶠ i in atTop, b.coord r (x i) = 0 := by
    obtain ⟨i,hi⟩ := hn (b.coord r)
    exact (eventually_ge_atTop i).mono fun j hj => hi j hj
  obtain ⟨i,hi⟩ := (eventually_all.mpr h).exists
  apply hx i
  apply b.repr.injective
  ext j
  rw [map_zero,Finsupp.zero_apply]
  exact hi j

theorem global_nonzero (hn : Nilpotence.MN D) (W : B)
    (hw : ∀ m, ¬ Vanish R (power (whole R W) m)) :
    ∃ t : points R, t.val W ≠ 0 := by
  classical
  have (X : B) : FiniteDimensional k (R.obj X ⟶ 𝟙_ D.carrier) := finite_to_unit D _
  choose u hu h0 h1 using fun S : Finset B =>
    scalar_nonzero hn W hw _ (S.finite_toSet.insert W) (Set.mem_insert _ _)
  obtain ⟨p,hp⟩ := fixed_entry (k := k) (fun S => u S W) h0
  choose L hL hv using hp
  let a := fun S => (p (u (L S) W))⁻¹
  let t := fun S X => a S • u (L S) X
  have hm' (S : Finset B) {X : B} (h : X ∈ S) : X ∈ insert W (↑(L S) : Set B) :=
    Set.mem_insert_of_mem _ (hL S h)
  have ht (S : Finset B) : Compatible R ↑S (t S) := by
    intro X hx Y hy f
    simp only [t,Linear.comp_smul,hu _ _ (hm' S hx) _ (hm' S hy) f]
  have hsep (S : Finset B) (X : B) (hx : X ∈ S) (Y : B) (hy : Y ∈ S) (hxy : X ⊗ Y ∈ S) :
      Separate (t S) X Y := by
    have hz := h1 _ _ (hm' S hx) _ (hm' S hy) (hm' S hxy)
    unfold Separate at *
    simp only [t,Linear.comp_smul,hz,smul_zero]
  let l : Filter (Finset B) := atTop
  obtain ⟨m,hm⟩ := mean_exists l k
  let y := fun X S => t S X
  let g := fun X => average m (y X)
  have he (X : B) : ∀ᶠ S in l, X ∈ S :=
    (eventually_ge_atTop ({X} : Finset B)).mono fun _ h => h (Finset.mem_singleton_self X)
  have hmem : g ∈ points R := by
    constructor
    · intro X Y f
      exact average_eq l m hm (y Y) (y X) (Linear.leftComp k _ (R.map f)) LinearMap.id
        ((he X).and (he Y) |>.mono fun S h => ht S X h.1 Y h.2 f)
    · intro X Y
      unfold Separate
      rw [← Category.assoc]
      exact average_value l m hm (y (X ⊗ Y))
        (Linear.leftComp k _ (kernel.ι (topPart (R.obj X)).p ▷ R.obj Y ≫ μ R X Y)) 0
        (((he X).and ((he Y).and (he (X ⊗ Y)))).mono fun S h => by
          change (_ ≫ _) ≫ t S _ = 0
          rw [Category.assoc]
          exact hsep S X h.1 Y h.2.1 h.2.2)
  refine ⟨⟨g,hmem⟩,?_⟩
  have he : p (g W) = 1 := average_value l m hm (y W) p 1 (Eventually.of_forall fun S => by
    simp only [y,t,a,map_smul,smul_eq_mul,inv_mul_cancel₀ (hv S)])
  intro hz
  change g W = 0 at hz
  rw [hz,map_zero] at he
  exact zero_ne_one he

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

variable {R}

lemma Series.vanish_next {W Y : B} (A : Series R (R.obj W))
    (he : ∀ (t : points R) (Z : B), μ R W Z ≫ t.val (W ⊗ Z) = A.run t Z)
    (t : points R) (ht : ∀ i, (A.L i t).val Y = 0) : t.val (Y ⊗ W) = 0 := by
  rw [← t.property.1 _ _ (β_ Y W).hom]
  have hz : t.val (W ⊗ Y) = 0 := by
    apply (cancel_epi (μ R W Y)).mp
    rw [he,comp_zero]
    simp [Series.run,ht]
  rw [hz,comp_zero]

lemma Series.vanish_at {W : B} (A : Series R (R.obj W))
    (he : ∀ (t : points R) (Z : B), μ R W Z ≫ t.val (W ⊗ Z) = A.run t Z)
    (n : ℕ) (f : A.I → ℕ) (hf : ∑ i, f i ≤ n) (t : points R)
    (ht : ∀ i, (A.L i ^ f i) t = 0) : t.val (tensorPower W (n+1)) = 0 := by
  classical
  induction n generalizing f t with
  | zero =>
    apply A.vanish_next he
    intro i
    have : f i ≤ 0 := (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hf
    have hz := ht i
    rw [Nat.eq_zero_of_le_zero this,pow_zero,Module.End.one_apply] at hz
    rw [hz,map_zero]; rfl
  | succ n ih =>
    apply A.vanish_next he
    intro i
    by_cases hz : f i = 0
    · have h := ht i
      rw [hz,pow_zero,Module.End.one_apply] at h
      rw [h,map_zero]; rfl
    let g : A.I → ℕ := fun j => if j = i then f i - 1 else f j
    have hg : ∑ j, g j ≤ n := by
      have hh (j) : f j = g j + (if j = i then 1 else 0) := by
        by_cases hj : j = i
        · subst j; simp [g]; omega
        simp [g,hj]
      conv at hf => lhs; arg 2; ext j; rw [hh j]
      rw [Finset.sum_add_distrib] at hf
      simpa using hf
    apply ih g hg
    intro j
    by_cases hj : j = i
    · subst j
      rw [← Module.End.mul_apply,← pow_succ,show g i + 1 = f i by simp [g]; omega]
      exact ht i
    have h : Commute (A.L j) (A.L i) := by
      by_cases hv : A.L j = A.L i
      · rw [hv]
      exact commutative (A.good j) (A.good i) hv
    rw [← Module.End.mul_apply,(h.pow_left _).eq,Module.End.mul_apply,
      show g j = f j by simp [g,hj],ht,map_zero]

lemma Series.not_nil {W : B} (A : Series R (R.obj W))
    (he : ∀ (t : points R) (Z : B), μ R W Z ≫ t.val (W ⊗ Z) = A.run t Z)
    (h : ∀ n, ∃ t : points R, t.val (tensorPower W n) ≠ 0) :
    ∃ i, ¬ IsNilpotent (A.L i) := by
  by_contra! hn
  unfold IsNilpotent at hn
  choose f hf using hn
  obtain ⟨t,ht⟩ := h ((∑ i, f i)+1)
  exact ht (A.vanish_at he _ f le_rfl t (by intro i; rw [hf]; rfl))

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

variable {R}

theorem expand_exact (R : B ⥤ D.carrier) [R.Braided] (X : B) :
    ∃ A : Series R (R.obj X), (∀ (t : points R) (Y : B),
      μ R X Y ≫ t.val (X ⊗ Y) = A.run t Y) ∧
    ∀ l, A.read l = 0 → ∀ i, l (A.L i) = 0 := by
  let h := topPart (R.obj X)
  choose L hg hL using fun i => section_act (R := R) X (h.e i)
  let A : Series R (R.obj X) := ⟨Fin h.n,inferInstance,fun i => h.p ≫ h.q i,L,hg⟩
  have heA (t : points R) (Y : B) : μ R X Y ≫ t.val (X ⊗ Y) = A.run t Y := by
    obtain ⟨l,hl⟩ := lift_row t X Y
    rw [← hl]
    have he := congrArg (fun g => h.p ▷ R.obj Y ≫ g ▷ R.obj Y ≫ l) h.total
    simp only [sum_whiskerRight,Preadditive.sum_comp,Preadditive.comp_sum,
      id_whiskerRight,Category.id_comp] at he
    refine he.symm.trans ?_
    unfold Series.run
    apply Finset.sum_congr rfl
    intro i _
    change _ = dot (h.p ≫ h.q i) _ ≫ (L i t).val Y
    rw [comp_whiskerRight_assoc,hL i t Y l hl]
    simp only [dot,comp_whiskerRight,Category.assoc]
  refine ⟨A,heA,?_⟩
  intro l hz i
  obtain ⟨M,hM,hm⟩ := A.coeff l (h.e i)
  have he : M = A.L i := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    funext Y
    apply (cancel_epi (λ_ (R.obj Y)).hom).mp
    rw [← hM]
    exact hL i t Y (A.onPart t Y) ((A.lift_run t Y).trans (heA t Y).symm)
  have hg : (∑ j, l (A.L j) • A.atUnit j) = 0 := by
    apply (cancel_epi (topPart (R.obj X)).p).mp
    simp only [Preadditive.comp_sum,Linear.comp_smul,Series.atUnit_p,comp_zero]
    exact hz
  rw [he,hg,comp_zero] at hm
  exact D.isPretannakian.endUnit_bijective.1 (hm.symm.trans (zero_smul k _).symm)

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

variable {R}

set_option maxHeartbeats 800000 in
lemma nonvanishing_character (k : Type u) [Field k] [IsAlgClosed k]
    {T : Type*} [CommRing T] [Algebra k T] (s : Finset T) (x : T) (h : ¬ IsNilpotent x) :
    ∃ l : T →ₗ[k] k, l 1 = 1 ∧ l x ≠ 0 ∧ ∀ a ∈ s, ∀ b ∈ s, l (a*b) = l a * l b := by
  classical
  let A := Localization.Away x
  have ha : Nontrivial A := by
    refine ⟨1,0,fun e => h ?_⟩
    have hz : algebraMap T A 1 = 0 := (map_one _).trans e
    obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x) A 1).mp hz
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.property
    exact ⟨n,hn.trans ((mul_one _).symm.trans hm)⟩
  let f := IsScalarTower.toAlgHom k T A
  let z : A := IsLocalization.Away.invSelf x
  have hz : f x * z = 1 := IsLocalization.Away.mul_invSelf x
  let t := insert (f x) (insert z (s.image f))
  obtain ⟨l,h1,hl⟩ := Coefficients.finite_character k t
  refine ⟨l.comp f.toLinearMap,by simp [h1],?_,?_⟩
  · have he := hl (f x) (by simp [t]) z (by simp [t])
    change l (f x) ≠ 0
    intro h0
    rw [hz,h1,h0,zero_mul] at he
    exact one_ne_zero he
  · intro a ha b hb
    have hh (a : T) (ha : a ∈ s) : f a ∈ t := Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f ha))
    change l (f (a * b)) = l (f a) * l (f b)
    rw [map_mul,hl _ (hh a ha) _ (hh b hb)]

set_option maxHeartbeats 800000 in
lemma choose_live [IsAlgClosed k] {E : Type (u+1)} [Ring E] [Algebra k E] [Nontrivial E]
    (g : Set E) (h : g.Pairwise Commute) (S : Set E) (hs : S.Finite) (hg : S ⊆ g)
    (e : E) (he : e ∈ g) (hn : ¬ IsNilpotent e) :
    ∃ l : Module.Dual k E, l 1 = 1 ∧ l e ≠ 0 ∧
      ∀ a ∈ S, ∀ b ∈ S, l (a * b) = l a * l b := by
  classical
  let T := Algebra.adjoin k g
  have : IsMulCommutative T := Algebra.isMulCommutative_adjoin k (by
    intro x hx y hy
    by_cases e : x = y
    · rw [e]
    exact (h hx hy e).eq)
  let _ : CommRing T := { Subalgebra.toRing T with mul_comm := fun x y => mul_comm' x y }
  have hf := hs.preimage (f := fun x : T => x.val) Subtype.val_injective.injOn
  let a : T := ⟨e,Algebra.subset_adjoin he⟩
  have hh : ¬ IsNilpotent a := by
    rintro ⟨n,hn'⟩
    apply hn
    refine ⟨n,?_⟩
    exact (map_pow T.val a n).symm.trans (by rw [hn',map_zero])
  obtain ⟨m,h1,h0,hm⟩ := nonvanishing_character k hf.toFinset a hh
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (p := T.toSubmodule) m
  have he (x : T) : l x.val = m x := LinearMap.congr_fun hl x
  refine ⟨l,(he 1).trans h1,fun hz => h0 ((he a).symm.trans hz),?_⟩
  intro a ha b hb
  let x : T := ⟨a,Algebra.subset_adjoin (hg ha)⟩
  let y : T := ⟨b,Algebra.subset_adjoin (hg hb)⟩
  exact (he (x * y)).trans ((hm x (hf.mem_toFinset.mpr ha) y (hf.mem_toFinset.mpr hb)).trans
    (congrArg₂ (· * ·) (he x).symm (he y).symm))

end
end OMA.S_arxiv_2306_09745.ConeTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.ConeTests
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {D : PretannakianCat k}
  {B : Type (u+1)} [Category.{u} B] [MonoidalCategory B] [BraidedCategory B]
  (R : B ⥤ D.carrier) [R.Braided]
  {X Y Z : B} {T P Q : D.carrier}

variable {R}

lemma live_character [IsAlgClosed k] (e : Module.End k (points R))
    (he : e ∈ generators R) (hn : ¬ IsNilpotent e)
    (S : Set B) (hs : S.Finite) (A : ∀ X, Series R (R.obj X)) :
    ∃ l : Module.Dual k (Module.End k (points R)), l 1 = 1 ∧ l e ≠ 0 ∧
      ∀ X ∈ S, ∀ Y ∈ S, ∀ (i : (A X).I) (j : (A Y).I),
        l ((A Y).L j * (A X).L i) = l ((A Y).L j) * l ((A X).L i) := by
  classical
  have : Nontrivial (Module.End k (points R)) :=
    ⟨e,0,fun h => hn (by rw [h]; exact ⟨1,pow_one 0⟩)⟩
  have hf := hs.biUnion (fun X _ => Set.finite_range (A X).L)
  obtain ⟨l,h1,h0,hl⟩ := choose_live (k := k) (generators R) commutative _ hf (by
    intro a ha
    obtain ⟨X,_,⟨j,rfl⟩⟩ := Set.mem_iUnion₂.mp ha
    exact (A X).good j) e he hn
  exact ⟨l,h1,h0,fun X hx Y hy i j => hl _ (Set.mem_iUnion₂.mpr ⟨Y,hy,j,rfl⟩) _
    (Set.mem_iUnion₂.mpr ⟨X,hx,i,rfl⟩)⟩

/-- Natural on all arrows, multiplicative at a prescribed finite family of objects. -/
theorem preserve [IsAlgClosed k] (hn : Nilpotence.MN D) (W : B)
    (hw : ∀ n m, ¬ Vanish R (power (whole R (tensorPower W n)) m))
    (S : Set B) (hs : S.Finite) :
    ∃ t : ∀ X, R.obj X ⟶ 𝟙_ D.carrier,
      (∀ X Y (f : X ⟶ Y), R.map f ≫ t Y = t X) ∧ ε R ≫ t (𝟙_ B) = 𝟙 _ ∧ t W ≠ 0 ∧
      ∀ X ∈ S, ∀ Y ∈ S, μ R X Y ≫ t (X ⊗ Y) = (t X ⊗ₘ t Y) ≫ (λ_ _).hom := by
  choose A hA hr using expand_exact R
  obtain ⟨i,hi⟩ := (A W).not_nil (hA W) (fun n => global_nonzero hn _ (hw n))
  obtain ⟨l,hl,h0,hl'⟩ := live_character _ ((A W).good i) hi S hs A
  refine ⟨fun X => (A X).read l,fun X Y f =>
    Series.naturality l _ _ (hA X) (hA Y) f,Series.unit l _ (hA _) hl,fun h => h0 (hr W _ h i),?_⟩
  intro X hx Y hy
  rw [Series.monoidal l _ _ _ (hA X) (hA Y) (hA _) (hl' X hx Y hy),fold_eq]

end
end OMA.S_arxiv_2306_09745.ConeTests

open OMA.S_arxiv_2306_09745
#print axioms ConeTests.preserve
