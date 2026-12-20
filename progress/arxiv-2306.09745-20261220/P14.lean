import P13

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.TopNorm
universe u

noncomputable section

open Schur

lemma sum_cosets {G H : Type} [Group G] [Group H] [Fintype H]
    {M : Type u} [AddCommMonoid M] (a : G → M) (ρ : H → G)
    (hi : Function.Injective ρ) (hm : ∀ x y, ρ (x * y) = ρ x * ρ y)
    (hz : ∀ x, ∑ y, a (x * ρ y) = 0)
    (s : Finset G) (h : ∀ x ∈ s, ∀ y, x * ρ y ∈ s) :
    ∑ x ∈ s, a x = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact Finset.sum_empty
    let f : H → G := fun y => x * ρ y
    let t := Finset.univ.image f
    have hf : Function.Injective f := fun y z e => hi (mul_left_cancel e)
    have ht : t ⊆ s := by
      intro z hz
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
      exact h x hx y
    have hsum : ∑ z ∈ t, a z = 0 := by
      rw [Finset.sum_image hf.injOn]
      exact hz x
    have lt : s \ t ⊂ s := by
      refine ⟨Finset.sdiff_subset,fun hh => ?_⟩
      have he : f 1 ∈ t := Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
      exact (Finset.mem_sdiff.mp (hh (ht he))).2 he
    have he := ih (s \ t) lt (by
      intro z hz y
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_sdiff.mpr ⟨h z hs y,fun hy => hn ?_⟩
      obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨w * y⁻¹,Finset.mem_univ _,?_⟩
      have hh : ρ y⁻¹ * ρ y = 1 := by
        rw [← hm,inv_mul_cancel]
        exact mul_left_cancel (a := ρ 1) (by rw [← hm,one_mul,mul_one])
      apply mul_right_cancel (b := ρ y)
      dsimp only [f] at *
      rw [hm,mul_assoc,mul_assoc,hh,mul_one,hw])
    rw [← Finset.sum_sdiff ht,he,hsum,zero_add]

variable {k : Type u} [Field k] (C : PretannakianCat k) (X : C.carrier)
  {n m : ℕ}

def N (n : ℕ) := ∑ σ : Equiv.Perm (Fin n), action C X σ

lemma partial_zero (hz : N C X (n+1) = 0)
    (K : Finset (Fin (n+n))) (hk : K.card < n)
    (s : Finset (Equiv.Perm (Fin (n+n))))
    (hs : ∀ σ ∈ s, ∀ τ : Equiv.Perm (Fin (n+n)), (∀ i ∈ K, τ i = σ i) → τ ∈ s) :
    ∑ σ ∈ s, action C X σ = 0 := by
  classical
  have hc : Fintype.card (Fin (n+1)) ≤ Fintype.card ↥(Kᶜ) := by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  let f := fun i => (g i).val
  obtain ⟨ρ,_,hon,hoff,hρ⟩ := place C X (fun _ : Equiv.Perm (Fin (n+1)) => (1 : k))
    (by simp only [one_smul]; exact hz) 1 f (Subtype.val_injective.comp g.injective)
  simp only [one_smul,one_mul] at hρ
  refine sum_cosets (action C X) ρ ?_ ?_ ?_ s ?_
  · intro a b e
    apply Equiv.ext
    intro i
    have hh := DFunLike.congr_fun e (f i)
    rw [hon,hon] at hh
    exact g.injective (Subtype.ext hh)
  · intro a b
    apply Equiv.ext
    intro j
    by_cases h : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := h
      rw [Equiv.Perm.mul_apply,hon,hon,hon]; rfl
    push Not at h
    rw [Equiv.Perm.mul_apply,hoff _ _ h,hoff _ _ h,hoff _ _ h]
  · intro σ
    simp only [action_mul,← Preadditive.comp_sum,hρ,comp_zero]
  · intro σ hσ a
    apply hs σ hσ
    intro j hj
    have h : ∀ i, f i ≠ j := by
      rintro i rfl
      exact Finset.mem_compl.mp (g i).property hj
    rw [Equiv.Perm.mul_apply,hoff _ _ h]

def region (A L K : Finset (Fin m)) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact Finset.univ.filter (fun σ => ∀ i ∈ K, (σ i ∈ A ↔ i ∉ L))

lemma mem_region (A L K : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    σ ∈ region A L K ↔ ∀ i ∈ K, (σ i ∈ A ↔ i ∉ L) := by simp [region]

lemma regions (A L : Finset (Fin m)) (i : Fin m) (hi : i ∈ A) (hl : i ∉ L) :
    region A L (A.erase i) = region A L A ∪ region A (insert i L) A ∧
    Disjoint (region A L A) (region A (insert i L) A) := by
  classical
  constructor
  · ext σ
    rw [Finset.mem_union,mem_region,mem_region,mem_region]
    simp only [Finset.mem_erase,Finset.mem_insert]
    grind
  rw [Finset.disjoint_left]
  intro σ h g
  rw [mem_region] at h g
  exact ((g i hi).mp ((h i hi).mpr hl)) (Finset.mem_insert_self _ _)

lemma mirror (hz : N C X (n+1) = 0) (A : Finset (Fin (n+n))) (ha : A.card = n)
    (L : Finset (Fin (n+n))) (hl : L ⊆ A) :
    ∑ σ ∈ region A L A, action C X σ =
      (-1 : k)^L.card • ∑ σ ∈ region A ∅ A, action C X σ := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    have h : i ∈ A := hl (Finset.mem_insert_self _ _)
    have ht := partial_zero C X hz (A.erase i)
      (lt_of_lt_of_eq (Finset.card_erase_lt_of_mem h) ha) (region A L (A.erase i)) (by
        intro σ hσ τ ht
        rw [mem_region] at hσ ⊢
        intro j hj
        rw [ht j hj,hσ j hj])
    obtain ⟨hs,hd⟩ := regions A L i h hi
    rw [hs,Finset.sum_union hd] at ht
    rw [eq_neg_of_add_eq_zero_right ht,ih (fun _ hj => hl (Finset.mem_insert_of_mem hj)),
      Finset.card_insert_of_notMem hi,pow_succ',mul_smul,neg_one_smul]

end
end OMA.S_arxiv_2306_09745.TopNorm

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.TopNorm
universe u

noncomputable section

open Schur

variable {n m : ℕ}

def ran (b : Fin n → Fin m) : Finset (Fin m) := Finset.univ.image b

lemma in_ran (b : Fin n → Fin m) (i : Fin m) :
    i ∈ ran b ↔ ∃ j, b j = i := by simp [ran]

lemma in_ran_self (b : Fin n → Fin m) (j : Fin n) : b j ∈ ran b :=
  (in_ran b _).mpr ⟨j,rfl⟩

lemma bij_on (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m))
    (h : ∀ i ∈ s, σ i ∈ s) : ∀ i, σ i ∈ s ↔ i ∈ s := by
  have he : s.image σ = s := Finset.eq_of_subset_of_card_le (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact h _ hj) (Finset.card_image_of_injective s σ.injective).symm.le
  intro i
  refine ⟨fun hi => ?_,h i⟩
  rw [← he] at hi
  obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hi
  exact σ.injective hj' ▸ hj

lemma restrict (b : Fin n → Fin m) (hb : Function.Injective b)
    (σ : Equiv.Perm (Fin m)) (h : ∀ i, σ (b i) ∈ ran b) :
    ∃ w : Equiv.Perm (Fin n), ∀ i, σ (b i) = b (w i) := by
  choose w hw using fun i => (in_ran b _).mp (h i)
  have hi : Function.Injective w := by
    intro i j he
    exact hb (σ.injective (by rw [← hw i,← hw j,he]))
  exact ⟨Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩),fun i => (hw i).symm⟩

structure Halves (n : ℕ) where
  b : Fin n → Fin (n+n)
  inj : Function.Injective b
  ω : Equiv.Perm (Fin (n+n))
  flip : ∀ i, ω i ∈ ran b ↔ i ∉ ran b
  post : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n+n))
  onb : ∀ σ i, post σ (b i) = b (σ i)
  off : ∀ σ i, i ∉ ran b → post σ i = i

namespace Halves

variable (a : Halves n)

def pair (σ τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+n)) :=
  a.post σ * (a.ω * a.post τ * a.ω⁻¹)

lemma outside (i : Fin n) : a.ω (a.b i) ∉ ran a.b :=
  fun h => (a.flip _).mp h (in_ran_self _ _)

lemma back (i : Fin (n+n)) : a.ω⁻¹ i ∈ ran a.b ↔ i ∉ ran a.b := by
  have h := a.flip (a.ω⁻¹ i)
  simp at h
  tauto

lemma fst (σ τ : Equiv.Perm (Fin n)) (i : Fin n) :
    a.pair σ τ (a.b i) = a.b (σ i) := by
  have h : a.ω⁻¹ (a.b i) ∉ ran a.b :=
    fun h => (a.back _).mp h (in_ran_self _ _)
  unfold pair
  simp only [Equiv.Perm.mul_apply,a.off _ _ h]
  simp [a.onb]

lemma snd (σ τ : Equiv.Perm (Fin n)) (i : Fin n) :
    a.pair σ τ (a.ω (a.b i)) = a.ω (a.b (τ i)) := by
  unfold pair
  simp [a.onb,a.off _ _ (a.outside _)]

lemma mem_snd (i : Fin (n+n)) : i ∈ ran (a.ω ∘ a.b) ↔ i ∉ ran a.b := by
  rw [in_ran,← a.back,in_ran]
  exact exists_congr fun j => a.ω.eq_symm_apply.symm

lemma member (σ : Equiv.Perm (Fin (n+n))) :
    σ ∈ region (ran a.b) ∅ (ran a.b) ↔ ∀ i, σ i ∈ ran a.b ↔ i ∈ ran a.b := by
  rw [mem_region]
  exact ⟨fun h => bij_on σ _ (fun i hi => (h i hi).mpr (by simp)),
    fun h i hi => by simp [h,hi]⟩

lemma full (σ : Equiv.Perm (Fin (n+n)))
    (h : σ ∈ region (ran a.b) ∅ (ran a.b)) :
    ∃ x y, a.pair x y = σ := by
  rw [a.member] at h
  obtain ⟨x,hx⟩ := restrict a.b a.inj σ (fun i => (h _).mpr (in_ran_self _ _))
  obtain ⟨y,hy⟩ := restrict _ (a.ω.injective.comp a.inj) σ (by
    intro i
    rw [a.mem_snd,h]
    exact a.outside i)
  refine ⟨x,y,Equiv.ext fun i => ?_⟩
  by_cases hi : i ∈ ran a.b
  · obtain ⟨j,rfl⟩ := (in_ran _ _).mp hi
    exact (a.fst x y j).trans (hx j).symm
  · obtain ⟨j,rfl⟩ := (in_ran _ _).mp ((a.mem_snd i).mpr hi)
    exact (a.snd x y j).trans (hy j).symm

lemma totals {M : Type u} [AddCommMonoid M] (f : Equiv.Perm (Fin (n+n)) → M) :
    ∑ σ ∈ region (ran a.b) ∅ (ran a.b), f σ = ∑ x, ∑ y, f (a.pair x y) := by
  classical
  rw [← Fintype.sum_prod_type' (fun x y => f (a.pair x y))]
  symm
  refine Finset.sum_bij (fun p _ => a.pair p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    rw [mem_region]
    intro i hi
    obtain ⟨j,rfl⟩ := (in_ran _ _).mp hi
    simp [a.fst,in_ran_self]
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ e
    apply Prod.ext
    · apply Equiv.ext
      intro i
      exact a.inj ((a.fst x y i).symm.trans ((DFunLike.congr_fun e _).trans (a.fst z w i)))
    · apply Equiv.ext
      intro i
      exact a.inj (a.ω.injective
        ((a.snd x y i).symm.trans ((DFunLike.congr_fun e _).trans (a.snd z w i))))
  · intro σ h
    obtain ⟨x,y,rfl⟩ := a.full _ h
    exact ⟨(x,y),Finset.mem_univ _,rfl⟩

lemma negatives {M : Type u} [AddCommMonoid M] (f : Equiv.Perm (Fin (n+n)) → M) :
    ∑ σ ∈ region (ran a.b) (ran a.b) (ran a.b), f σ =
      ∑ σ ∈ region (ran a.b) ∅ (ran a.b), f (a.ω * σ) := by
  symm
  refine Finset.sum_bij (fun x _ => a.ω * x) ?_ (fun _ _ _ _ he => mul_left_cancel he)
    ?_ (fun _ _ => rfl)
  · intro σ h
    rw [a.member] at h
    rw [mem_region]
    intro i hi
    rw [Equiv.Perm.mul_apply,a.flip,h]
  · intro σ h
    rw [mem_region] at h
    refine ⟨a.ω⁻¹ * σ,?_,mul_inv_cancel_left _ _⟩
    rw [mem_region]
    intro i hi
    rw [Equiv.Perm.mul_apply,a.back,h i hi]
    simp [hi]

end Halves

variable {k : Type u} [Field k] (C : PretannakianCat k) (X : C.carrier)
  {n m : ℕ}

def total (a : Halves n) :=
  ∑ σ ∈ region (ran a.b) ∅ (ran a.b), action C X σ

lemma complement (hz : N C X (n+1) = 0) (a : Halves n) :
    action C X a.ω ≫ total C X a = (-1 : k)^n • total C X a := by
  have hc : (ran a.b).card = n := by
    rw [ran,Finset.card_image_of_injective _ a.inj,Finset.card_univ,Fintype.card_fin]
  have h := mirror C X hz _ hc _ (Finset.Subset.refl _)
  rw [a.negatives,hc] at h
  simpa only [total,Preadditive.comp_sum,action_mul] using h

end
end OMA.S_arxiv_2306_09745.TopNorm

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.TopNorm
universe u

noncomputable section

open Schur

variable {k : Type u} [Field k] {C : PretannakianCat k}
  (X : C.carrier) {n m : ℕ}

def joinIso (n : ℕ) : (m : ℕ) →
    (tensorPower X n ⊗ tensorPower X m ≅ tensorPower X (n+m))
  | 0 => ρ_ _
  | m+1 => (α_ _ (tensorPower X m) X).symm ≪≫ (joinIso n m ⊗ᵢ Iso.refl X)

def plain (n : ℕ) : Mark X (tensorPower X n) := ⟨n,Iso.refl _⟩

lemma plain_block (n m : ℕ) :
    (plain X n).block m = ⟨n+m,joinIso X n m⟩ := by
  induction m with
  | zero =>
    change (plain X n).pull (ρ_ _) = _
    unfold Mark.pull plain
    simp [joinIso]
    rfl
  | succ m ih =>
    rw [Mark.block,ih]
    rfl

lemma plain_first (n : ℕ) :
    (plain X 0).block n = (plain X n).pull (λ_ (tensorPower X n)) := by
  induction n with
  | zero =>
    change (plain X 0).pull (ρ_ (𝟙_ C.carrier)) = (plain X 0).pull (λ_ (𝟙_ C.carrier))
    congr 1
    apply Iso.ext
    monoidal_coherence
  | succ n ih =>
    rw [Mark.block,ih]
    let U := tensorPower X n
    change Mark.mk (n+1) ((α_ (𝟙_ C.carrier) U X).symm ≪≫
      (((λ_ U) ≪≫ Iso.refl _) ⊗ᵢ Iso.refl X)) =
        Mark.mk (n+1) ((λ_ (U ⊗ X)) ≪≫ Iso.refl _)
    apply congrArg (Mark.mk (n+1) (X := X) (A := (𝟙_ C.carrier) ⊗ (U ⊗ X)))
    apply Iso.ext
    change (α_ (𝟙_ C.carrier) U X).inv ≫ (((λ_ U).hom ≫ 𝟙 _) ⊗ₘ 𝟙 X) =
        (λ_ (U ⊗ X)).hom ≫ 𝟙 _
    rw [Category.comp_id,tensorHom_id,Category.comp_id]
    monoidal_coherence

lemma braid_word (n : ℕ) :
    ∃ w, (β_ (tensorPower X n) (tensorPower X n)).hom ≫ (joinIso X n n).hom =
      (joinIso X n n).hom ≫ wordMap X (n+n) w := by
  let U := tensorPower X n
  have h := Routed.cross_block (plain X 0) n n
  rw [plain_first] at h
  have a := (Routed.pull_inv (plain X n) (λ_ U)).block n
  have b := (Routed.pull_hom (plain X n) (λ_ U)).block n
  have ht : Routed ((plain X n).block n) ((plain X n).block n) (β_ U U).hom := by
    refine ((a.comp h).comp b).congr ?_
    change (β_ U U).hom = ((λ_ U).inv ▷ U ≫ cross (𝟙_ C.carrier) U U) ≫ (λ_ U).hom ▷ U
    rw [cross]
    monoidal
  rw [plain_block] at ht
  exact ht.witness

def embed (n : ℕ) : (m : ℕ) → Fin n → Fin (n+m)
  | 0 => id
  | m+1 => fun i => (embed n m i).succ

lemma embed_inj (n m : ℕ) : Function.Injective (embed n m) := by
  induction m with
  | zero => exact Function.injective_id
  | succ m ih => exact (Fin.succ_injective _).comp ih

def extend (σ : Equiv.Perm (Fin n)) : (m : ℕ) → Equiv.Perm (Fin (n+m))
  | 0 => σ
  | m+1 => shift (extend σ m)

lemma extend_on (σ : Equiv.Perm (Fin n)) (m : ℕ) (i : Fin n) :
    extend σ m (embed n m i) = embed n m (σ i) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [extend,embed,ih]

lemma extend_off (σ : Equiv.Perm (Fin n)) (m : ℕ) (i : Fin (n+m))
    (hi : i ∉ ran (embed n m)) : extend σ m i = i := by
  induction m with
  | zero => exact (hi ((in_ran _ _).mpr ⟨i,rfl⟩)).elim
  | succ m ih =>
    cases i using Fin.cases with
    | zero => simp [extend]
    | succ i =>
      rw [extend,shift_succ,ih]
      intro h
      obtain ⟨j,rfl⟩ := (in_ran _ _).mp h
      exact hi ((in_ran _ _).mpr ⟨j,rfl⟩)

lemma join_action (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    (joinIso X n m).hom ≫ action C X (extend σ m) =
      action C X σ ▷ tensorPower X m ≫ (joinIso X n m).hom := by
  induction m with
  | zero =>
    change (ρ_ _).hom ≫ action C X σ = action C X σ ▷ (𝟙_ C.carrier) ≫ (ρ_ _).hom
    rw [rightUnitor_naturality]
  | succ m ih =>
    rw [extend,action_shift]
    change ((α_ _ (tensorPower X m) X).inv ≫ ((joinIso X n m).hom ⊗ₘ 𝟙 X)) ≫ _ =
      action C X σ ▷ (tensorPower X m ⊗ X) ≫
        (α_ _ (tensorPower X m) X).inv ≫ ((joinIso X n m).hom ⊗ₘ 𝟙 X)
    rw [tensorHom_id,Category.assoc,← comp_whiskerRight,ih,comp_whiskerRight,
      associator_inv_naturality_left_assoc]

variable {X} {Y : C.carrier}

def labels (f g : X ⟶ Y) (n m : ℕ) : Fin (n+m) → (X ⟶ Y) :=
  fun i => if i ∈ ran (embed n m) then f else g

lemma label_zero (f g : X ⟶ Y) (n m : ℕ) : labels f g n (m+1) 0 = g := by
  simp [labels,in_ran,embed]

lemma label_succ (f g : X ⟶ Y) (n m : ℕ) :
    (fun i : Fin (n+m) => labels f g n (m+1) i.succ) = labels f g n m := by
  funext i
  simp [labels,in_ran,embed]

lemma pack_const (f : X ⟶ Y) (n : ℕ) :
    pack (fun _ : Fin n => f) = powerMap f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,powerMap,ih]

lemma join_pack (f g : X ⟶ Y) (n m : ℕ) :
    (joinIso X n m).hom ≫ pack (labels f g n m) =
      (powerMap f n ⊗ₘ powerMap g m) ≫ (joinIso Y n m).hom := by
  induction m with
  | zero =>
    have he : labels f g n 0 = fun _ => f := by
      funext i
      exact if_pos ((in_ran _ _).mpr ⟨i,rfl⟩)
    rw [he,pack_const]
    change (ρ_ _).hom ≫ powerMap f n = (powerMap f n ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom
    rw [tensorHom_id,rightUnitor_naturality]
  | succ m ih =>
    rw [pack]
    erw [label_succ f g n m,label_zero f g n m]
    change ((α_ _ (tensorPower X m) X).inv ≫ ((joinIso X n m).hom ⊗ₘ 𝟙 X)) ≫ _ =
      (powerMap f n ⊗ₘ (powerMap g m ⊗ₘ g)) ≫
        (α_ _ (tensorPower Y m) Y).inv ≫ ((joinIso Y n m).hom ⊗ₘ 𝟙 Y)
    rw [Category.assoc,tensorHom_comp_tensorHom,ih,Category.id_comp,
      associator_inv_naturality_assoc,tensorHom_comp_tensorHom,Category.comp_id]

end
end OMA.S_arxiv_2306_09745.TopNorm

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.TopNorm
universe u

noncomputable section

open Schur

variable {k : Type u} [Field k] {C : PretannakianCat k} {X Y : C.carrier}
  {n : ℕ} {σ : Equiv.Perm (Fin (n+n))}

lemma braid_labels (f g : X ⟶ Y)
    (h : (β_ (tensorPower Y n) (tensorPower Y n)).hom ≫ (joinIso Y n n).hom =
      (joinIso Y n n).hom ≫ action C Y σ) :
    (joinIso X n n).hom ≫ action C X σ ≫ pack (labels f g n n ∘ σ) =
      (β_ (tensorPower X n) (tensorPower X n)).hom ≫
        (joinIso X n n).hom ≫ pack (labels g f n n) := by
  have e : pack (labels f g n n) ≫ action C Y σ =
      action C X σ ≫ pack (labels f g n n ∘ σ) :=
    moves_spec C σ X Y (labels f g n n)
  rw [← e,← Category.assoc,join_pack,Category.assoc,← h,
    BraidedCategory.braiding_naturality_assoc,join_pack]

lemma label_project (f g : X ⟶ Y) (p q : Y ⟶ X) (hf : f ≫ p = 𝟙 _) (hg : g ≫ q = 𝟙 _) :
    pack (labels f g n n) ≫ pack (labels p q n n) = 𝟙 _ := by
  rw [pack_comp]
  have hh (i) : labels f g n n i ≫ labels p q n n i = 𝟙 _ := by
    unfold labels
    split <;> assumption
  simp only [hh,pack_const,Nilpotence.power_id]

lemma marked_perm (hn : N C X n ≠ 0) (f g : X ⟶ Y) (p q : Y ⟶ X)
    (hf : f ≫ p = 𝟙 _) (hg : g ≫ q = 𝟙 _) (hfq : f ≫ q = 0) (hgp : g ≫ p = 0)
    (h : (β_ (tensorPower Y n) (tensorPower Y n)).hom ≫ (joinIso Y n n).hom =
      (joinIso Y n n).hom ≫ action C Y σ) :
    (∀ i, σ i ∈ ran (embed n n) ↔ i ∉ ran (embed n n)) ∧
    (β_ (tensorPower X n) (tensorPower X n)).hom ≫ (joinIso X n n).hom =
      (joinIso X n n).hom ≫ action C X σ := by
  have e := congrArg (· ≫ pack (labels q p n n)) (braid_labels f g h)
  simp only [Category.assoc,label_project g f q p hg hf,Category.comp_id] at e
  have he : pack (labels f g n n ∘ σ) ≫ pack (labels q p n n) ≠ 0 := by
    intro hz
    rw [hz,comp_zero,comp_zero] at e
    have hu := IsZero.of_mono_eq_zero _ e.symm
    apply tensor_ne_zero C hn hn
    exact hu.eq_of_src _ _
  have hs (i) : σ i ∈ ran (embed n n) ↔ i ∉ ran (embed n n) := by
    by_contra hn'
    apply he
    rw [pack_comp]
    apply pack_zero _ i
    simp only [Function.comp_apply,labels]
    split <;> split <;> first | assumption | tauto
  refine ⟨hs,?_⟩
  have hr : labels f g n n ∘ σ = labels g f n n := by
    funext i
    simp [labels,hs]
  rw [hr,label_project g f q p hg hf,Category.comp_id] at e
  exact e.symm

lemma exchange (hn : N C X n ≠ 0) :
    ∃ a : Halves n, a.post = (fun σ => extend σ n) ∧
      (β_ (tensorPower X n) (tensorPower X n)).hom ≫ (joinIso X n n).hom =
        (joinIso X n n).hom ≫ action C X a.ω := by
  have : HasFiniteBiproducts C.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨w,hw⟩ := braid_word (X ⊞ X) n
  obtain ⟨σ,hσ⟩ := word_as_action C (n+n) w
  rw [hσ] at hw
  obtain ⟨h,h'⟩ := marked_perm hn biprod.inl biprod.inr biprod.fst biprod.snd
    biprod.inl_fst biprod.inr_snd biprod.inl_snd biprod.inr_fst hw
  exact ⟨⟨embed n n,embed_inj _ _,σ,h,fun τ => extend τ n,
    fun τ => extend_on τ n,fun τ => extend_off τ n⟩,rfl,h'⟩

lemma paired_action (a : Halves n) (hp : a.post = fun σ => extend σ n)
    (hw : (β_ (tensorPower X n) (tensorPower X n)).hom ≫ (joinIso X n n).hom =
      (joinIso X n n).hom ≫ action C X a.ω) (σ τ : Equiv.Perm (Fin n)) :
    (joinIso X n n).hom ≫ action C X (a.pair σ τ) =
      (action C X σ ⊗ₘ action C X τ) ≫ (joinIso X n n).hom := by
  have hi : IsIso (action C X a.ω) := iso_word _ _ _
  apply (cancel_mono (action C X a.ω)).mp
  rw [Category.assoc,← action_mul,Halves.pair,← mul_assoc,mul_assoc _ _ a.ω,mul_assoc,
    inv_mul_cancel,mul_one]
  simp only [hp,action_mul,← Category.assoc]
  rw [join_action]
  simp only [Category.assoc]
  rw [← Category.assoc (joinIso X n n).hom,← hw,Category.assoc,join_action,
    ← BraidedCategory.braiding_naturality_right_assoc,MonoidalCategory.tensorHom_def_assoc]

lemma top_exchange (hn : N C X n ≠ 0) (hz : N C X (n+1) = 0) :
    (β_ (tensorPower X n) (tensorPower X n)).hom ≫ (N C X n ⊗ₘ N C X n) =
      (-1 : k)^n • (N C X n ⊗ₘ N C X n) := by
  obtain ⟨a,hp,hw⟩ := exchange hn
  have ht : (joinIso X n n).hom ≫ total C X a =
      (N C X n ⊗ₘ N C X n) ≫ (joinIso X n n).hom := by
    rw [total,a.totals]
    simp only [N,Preadditive.comp_sum,paired_action a hp hw]
    simp only [MonoidalCategory.tensorHom_def,whiskerLeft_sum,sum_whiskerRight,
      Preadditive.sum_comp,Preadditive.comp_sum]
    exact Finset.sum_comm
  apply (cancel_mono (joinIso X n n).hom).mp
  rw [Category.assoc,← ht,← Category.assoc,hw,Category.assoc,complement C X hz,
    Linear.comp_smul,ht,Linear.smul_comp]

end
end OMA.S_arxiv_2306_09745.TopNorm

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.TopNorm
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {C D : PretannakianCat k}
  {U V W X Y : C.carrier} {n : ℕ}

lemma epic (f : U ⟶ V) (g : W ⟶ X) [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
  let _ : HasLeftDual V := BraidedCategory.hasLeftDualOfHasRightDual
  have := (tensorRightAdjunction W (Wᘁ)).isLeftAdjoint
  have := (tensorLeftAdjunction (ᘁV) V).isLeftAdjoint
  have : Epi (f ▷ W) := (tensorRight W).map_epi _
  have : Epi (V ◁ g) := (tensorLeft V).map_epi _
  rw [MonoidalCategory.tensorHom_def]
  infer_instance

lemma monic (f : U ⟶ V) (g : W ⟶ X) [Mono f] [Mono g] : Mono (f ⊗ₘ g) := by
  let _ : HasLeftDual W := BraidedCategory.hasLeftDualOfHasRightDual
  have := (tensorRightAdjunction (ᘁW) W).isRightAdjoint
  have := (tensorLeftAdjunction V (Vᘁ)).isRightAdjoint
  have : Mono (f ▷ W) := (tensorRight W).map_mono _
  have : Mono (V ◁ g) := (tensorLeft V).map_mono _
  rw [MonoidalCategory.tensorHom_def]
  infer_instance

lemma image_swap (f : U ⟶ V) (g : V ⟶ U) [Epi f] [Mono g] (c : k)
    (h : (β_ U U).hom ≫ ((f ≫ g) ⊗ₘ (f ≫ g)) = c • ((f ≫ g) ⊗ₘ (f ≫ g))) :
    (β_ V V).hom = c • 𝟙 _ := by
  have := epic f f
  have := monic g g
  apply (cancel_epi (f ⊗ₘ f)).mp
  apply (cancel_mono (g ⊗ₘ g)).mp
  rw [BraidedCategory.braiding_naturality,Linear.comp_smul,Category.comp_id,
    Linear.smul_comp,Category.assoc,tensorHom_comp_tensorHom]
  exact h

lemma even_square (c : k) (hc : c * c = 1) (h : (β_ U U).hom = c • 𝟙 _) :
    (β_ (U ⊗ U) (U ⊗ U)).hom = 𝟙 _ := by
  rw [BraidedCategory.braiding_tensor_left_hom,BraidedCategory.braiding_tensor_right_hom,h]
  simp only [MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight,whiskerLeft_id,Linear.comp_smul,Linear.smul_comp,
    smul_smul,hc,one_smul,Category.id_comp]
  monoidal_coherence

lemma even_quotient (f : U ⟶ V) [Epi f] (h : (β_ U U).hom = 𝟙 _) :
    (β_ V V).hom = 𝟙 _ := by
  have := epic f f
  apply (cancel_epi (f ⊗ₘ f)).mp
  rw [BraidedCategory.braiding_naturality,h,Category.id_comp,Category.comp_id]

lemma even_word (h : (β_ X X).hom = 𝟙 _) (n : ℕ) (w : List ℕ) :
    wordMap X n w = 𝟙 _ := by
  have ha (m j : ℕ) : adjacent X m j = 𝟙 _ := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero => rfl
      | succ m =>
        cases j with
        | zero =>
          rw [adjacent,lastSwap,h,whiskerLeft_id,Category.id_comp,Iso.hom_inv_id]
          rfl
        | succ j => rw [adjacent,ih,id_whiskerRight]; rfl
  induction w with
  | nil => rfl
  | cons j w ih => rw [wordMap,ha,Category.id_comp,ih]

theorem top_even (hn : N C X n ≠ 0) (hz : N C X (n+1) = 0) :
    ∃ (S : C.carrier) (p : tensorPower X n ⊗ tensorPower X n ⟶ S),
      Epi p ∧ Simple S ∧ (β_ S S).hom = 𝟙 _ := by
  let f := factorThruImageSubobject (N C X n)
  let g := (imageSubobject (N C X n)).arrow
  have he : f ≫ g = N C X n := by simp [f,g]
  have h := image_swap f g ((-1 : k)^n) (by rw [he]; exact top_exchange hn hz)
  let L : C.carrier := imageSubobject (N C X n)
  have hb : (β_ (L ⊗ L) (L ⊗ L)).hom = 𝟙 _ :=
    even_square _ (by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]) h
  have hu : ¬ IsZero (L ⊗ L) := by
    intro ho
    apply tensor_ne_zero C hn hn
    rw [← he,← tensorHom_comp_tensorHom,ho.eq_of_src (g ⊗ₘ g) 0,comp_zero]
  have := (C.isPretannakian.finiteLength (L ⊗ L)).2
  obtain ⟨S,p,ep,hs⟩ := simple_quotient _ hu
  have := epic f f
  exact ⟨S,(f ⊗ₘ f) ≫ p,inferInstance,hs,even_quotient p hb⟩

lemma norm_one (X : C.carrier) (hx : ¬ IsZero X) : N C X 1 ≠ 0 := by
  have ht : N C X 1 = 𝟙 _ := by
    rw [N,Fintype.sum_unique,Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1,action_one]
  rw [ht]
  intro h
  apply hx
  apply IsZero.of_epi_eq_zero (λ_ X).hom
  change 𝟙 (𝟙_ C.carrier ⊗ X) = 0 at h
  rw [← Category.id_comp (λ_ X).hom,h,zero_comp]

lemma top_exists (hx : ¬ IsZero X) (r : ℕ) (hz : N C X (r+1) = 0) :
    ∃ n : ℕ, N C X (n+1) ≠ 0 ∧ N C X (n+1+1) = 0 := by
  induction r with
  | zero => exact (norm_one X hx hz).elim
  | succ r ih =>
    by_cases h : N C X (r+1) = 0
    · exact ih h
    exact ⟨r,h,hz⟩

end
end OMA.S_arxiv_2306_09745.TopNorm

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.TopNorm
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {C D : PretannakianCat k}
  {U V W X Y : C.carrier} {n : ℕ}

open Nilpotence

variable (F : TensorFunctor C D) {S T : D.carrier}

lemma nonzero_power (f : S ⟶ T) (hf : f ≠ 0) (m : ℕ) : powerMap f m ≠ 0 := by
  induction m with
  | zero => exact (IsZero.iff_id_eq_zero _).not.mp (nonzero_unit D)
  | succ m ih => exact tensor_ne_zero D ih hf

lemma kills_even (hn : MN C) (i : W ⟶ X) (hi : ∀ v : X ⟶ 𝟙_ C.carrier, i ≫ v = 0)
    (f : F.functor.obj X ⟶ S) (hs : (β_ S S).hom = 𝟙 _) : F.functor.map i ≫ f = 0 := by
  obtain ⟨r,hr⟩ := hn X W i hi
  let n := r+1
  let z := (powerComparison F.functor X n).inv ≫ powerMap f n
  have hz (σ : Equiv.Perm (Fin n)) : F.functor.map (action C X σ) ≫ z = z := by
    apply (cancel_epi (powerComparison F.functor X n).hom).mp
    dsimp only [z]
    rw [← Category.assoc,action,compare_word, Category.assoc,Iso.hom_inv_id_assoc,
      ← wordMap_natural,even_word hs,Category.comp_id]
  have hv := map_fixed F.functor i hr z hz
  by_contra h
  apply nonzero_power _ h n
  rw [power_comp, ← Category.comp_id (powerMap (F.functor.map i) n),
    ← Iso.hom_inv_id (powerComparison F.functor X n), ← Category.assoc,← compare_power,
    Category.assoc,Category.assoc]
  exact (congrArg ((powerComparison F.functor W n).hom ≫ ·) hv).trans comp_zero

lemma even_unit (hn : MN C) (f : F.functor.obj X ⟶ S) [Epi f] [Simple S]
    (hs : (β_ S S).hom = 𝟙 _) : Nonempty (S ≅ 𝟙_ D.carrier) := by
  let h := ConeTests.topPart X
  have hz := kills_even F hn _ h.invisible f hs
  have hc := Abelian.epiIsCokernelOfKernel (f := h.p) _ (kernelIsKernel h.p)
  let hm := CokernelCofork.mapIsColimit _ hc F.functor
  let g : F.functor.obj h.U ⟶ S := hm.desc (CokernelCofork.ofπ f hz)
  have hg : F.functor.map h.p ≫ g = f :=
    hm.fac (CokernelCofork.ofπ f hz) WalkingParallelPair.one
  obtain ⟨j,hj⟩ : ∃ j, F.functor.map (h.e j) ≫ g ≠ 0 := by
    by_contra! ha
    have he := congrArg (fun t => F.functor.map t ≫ g) h.total
    simp only [Functor.map_sum,Functor.map_comp,Preadditive.sum_comp,Category.assoc,
      ha,comp_zero,Finset.sum_const_zero,F.functor.map_id,Category.id_comp] at he
    apply Simple.not_isZero S
    apply IsZero.of_epi_eq_zero f
    rw [← hg,← he,comp_zero]
  have := simple_unit D
  let e := Functor.Monoidal.εIso F.functor
  have : Simple (F.functor.obj (𝟙_ C.carrier)) := Simple.of_iso e.symm
  have := isIso_of_hom_simple hj
  exact ⟨(e ≪≫ asIso (F.functor.map (h.e j) ≫ g)).symm⟩

lemma transfer (hn : MN C) (i : W ⟶ X)
    (hi : ∀ v : X ⟶ 𝟙_ C.carrier, i ≫ v = 0) :
    ∃ r : ℕ, ∀ (T : D.carrier) (t : tensorPower (F.functor.obj X) (r+1) ⟶ T),
      (∀ σ, action D (F.functor.obj X) σ ≫ t = t) →
      powerMap (F.functor.map i) (r+1) ≫ t = 0 := by
  obtain ⟨r,hr⟩ := hn X W i hi
  refine ⟨r,fun T t ht => ?_⟩
  let z := (powerComparison F.functor X (r+1)).inv ≫ t
  have hz (σ : Equiv.Perm (Fin (r+1))) : F.functor.map (action C X σ) ≫ z = z := by
    obtain ⟨τ,hτ⟩ := word_as_action D (r+1) (moves C σ)
    apply (cancel_epi (powerComparison F.functor X (r+1)).hom).mp
    dsimp only [z]
    rw [← Category.assoc,action,compare_word,Category.assoc,Iso.hom_inv_id_assoc,hτ,ht]
  have hv := map_fixed F.functor i hr z hz
  rw [← Category.comp_id (powerMap (F.functor.map i) _),
    ← Iso.hom_inv_id (powerComparison F.functor X (r+1)),← Category.assoc,← compare_power,
    Category.assoc,Category.assoc]
  exact (congrArg ((powerComparison F.functor W (r+1)).hom ≫ ·) hv).trans comp_zero

lemma zero_norm (hn : MN C) (hx : ∀ v : X ⟶ 𝟙_ C.carrier, v = 0)
    (p : F.functor.obj X ⟶ S) [Epi p] : ∃ r : ℕ, N D S (r+1) = 0 := by
  obtain ⟨r,hr⟩ := transfer F hn (𝟙 X) (fun v => by rw [hx v,comp_zero])
  refine ⟨r,?_⟩
  have ep := powerMap_epi p (r+1)
  apply (cancel_epi (powerMap p (r+1))).mp
  rw [comp_zero]
  have he := hr _ (powerMap p (r+1) ≫ N D S (r+1)) (by
    intro σ
    rw [action,← Category.assoc,← wordMap_natural,Category.assoc]
    obtain ⟨τ,hτ⟩ := word_as_action D (r+1) (moves D σ)
    rw [hτ,N,norm_fixed])
  rw [F.functor.map_id,power_id,Category.id_comp] at he
  exact he

def onto_power (p : F.functor.obj X ⟶ S) (n : ℕ) :
    F.functor.obj (tensorPower X n) ⟶ tensorPower S n :=
  (powerComparison F.functor X n).inv ≫ powerMap p n

instance onto_power_epi (p : F.functor.obj X ⟶ S) [Epi p] (n : ℕ) : Epi (onto_power F p n) := by
  have := powerMap_epi p n
  unfold onto_power
  infer_instance

def onto_tensor (p : F.functor.obj X ⟶ S) (q : F.functor.obj Y ⟶ T) :
    F.functor.obj (X ⊗ Y) ⟶ S ⊗ T :=
  δ F.functor X Y ≫ (p ⊗ₘ q)

instance onto_tensor_epi (p : F.functor.obj X ⟶ S) (q : F.functor.obj Y ⟶ T) [Epi p] [Epi q] :
    Epi (onto_tensor F p q) := by
  have := epic p q
  unfold onto_tensor
  infer_instance

lemma onto_unit (hn : MN C) (p : F.functor.obj X ⟶ S) [Epi p] [Simple S]
    (hz : ∃ r : ℕ, N D S (r+1) = 0) :
    ∃ n : ℕ, ∃ q : tensorPower S (n+1) ⊗ tensorPower S (n+1) ⟶ 𝟙_ D.carrier, Epi q := by
  obtain ⟨r,hr⟩ := hz
  obtain ⟨n,h1,h2⟩ := top_exists (Simple.not_isZero S) r hr
  obtain ⟨T,q,eq,st,hb⟩ := top_even h1 h2
  let v := onto_power F p (n+1)
  obtain ⟨e⟩ := even_unit F hn (onto_tensor F v v ≫ q) hb
  exact ⟨n,q ≫ e.hom,inferInstance⟩

end
end OMA.S_arxiv_2306_09745.TopNorm

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.TopNorm
universe u

noncomputable section

open Schur
variable {k : Type u} [Field k] {C D : PretannakianCat k}
  {U V W X Y : C.carrier} {n : ℕ}

open Nilpotence

variable (F : TensorFunctor C D) {S : D.carrier}

lemma transpose_epi (p : S ⊗ F.functor.obj X ⟶ 𝟙_ D.carrier) [Epi p] :
    ∃ i : S ⟶ F.functor.obj (Xᘁ), i ≠ 0 := by
  let _ := imagePair F.functor X
  let e := tensorRightHomEquiv S (F.functor.obj X) (F.functor.obj (Xᘁ)) (𝟙_ D.carrier)
  refine ⟨e p ≫ (λ_ _).hom,fun h => ?_⟩
  have he : e p = 0 := (cancel_mono (λ_ _).hom).mp (by rw [zero_comp]; exact h)
  apply nonzero_unit D
  apply IsZero.of_epi_eq_zero p
  exact e.injective (he.trans (by simp [e,tensorRightHomEquiv]))

lemma quotient_pair (p : F.functor.obj X ⟶ S) [Epi p]
    (q : tensorPower S (n+1) ⊗ tensorPower S (n+1) ⟶ 𝟙_ D.carrier) [Epi q] :
    ∃ (Y : C.carrier) (i : S ⟶ F.functor.obj Y), i ≠ 0 := by
  let R := tensorPower S (n+1) ⊗ tensorPower S n
  let v := onto_tensor F (onto_power F p (n+1)) (onto_power F p n)
  let q' : tensorPower S (n+1) ⊗ tensorPower S n ⊗ S ⟶ 𝟙_ D.carrier := q
  have : Epi q' := ‹Epi q›
  let f : R ⊗ S ⟶ 𝟙_ D.carrier := (α_ _ _ _).hom ≫ q'
  have : Epi f := inferInstanceAs (Epi ((α_ _ _ _).hom ≫ q'))
  have := epic (𝟙 S) v
  obtain ⟨i,hi⟩ := transpose_epi F ((𝟙 S ⊗ₘ v) ≫ (β_ S R).hom ≫ f)
  exact ⟨_,i,hi⟩

lemma simple_test [F.functor.Full] [Simple X] [Simple S]
    (p : F.functor.obj X ⟶ S) [Epi p]
    (h : ∃ (Y : C.carrier) (i : S ⟶ F.functor.obj Y), i ≠ 0) :
    Simple (F.functor.obj X) := by
  obtain ⟨Y,i,hi⟩ := h
  let f := F.functor.preimage (p ≫ i)
  have he : F.functor.map f = p ≫ i := F.functor.map_preimage _
  have hn : f ≠ 0 := by
    intro h
    apply hi
    apply (cancel_epi p).mp
    rw [← he,h,Functor.map_zero,comp_zero]
  have := mono_of_nonzero_from_simple hn
  have mh : Mono (p ≫ i) := he ▸ (F.functor.map_mono f)
  have := mono_of_mono p i
  have := isIso_of_mono_of_epi p
  exact Simple.of_iso (asIso p)

lemma test_outgoing [Simple X] (hn : MN C) : Simple (F.functor.obj X) := by
  have := tensor_faithful F
  have := hn.outgoing F
  have nz : ¬ IsZero (F.functor.obj X) := by
    intro h
    apply Simple.not_isZero X
    apply (IsZero.iff_id_eq_zero _).mpr
    apply F.functor.map_injective
    exact h.eq_of_src _ _
  have := (D.isPretannakian.finiteLength (F.functor.obj X)).2
  obtain ⟨S,p,ep,hs⟩ := simple_quotient _ nz
  apply simple_test F p
  by_cases hx : ∀ v : X ⟶ 𝟙_ C.carrier, v = 0
  · obtain ⟨n,q,eq⟩ := onto_unit F hn p (zero_norm F hn hx p)
    exact quotient_pair F p q
  push Not at hx
  obtain ⟨v,hv⟩ := hx
  have := simple_unit C
  have := simple_unit D
  have := isIso_of_hom_simple hv
  have : Simple (F.functor.obj X) :=
    Simple.of_iso (F.functor.mapIso (asIso v) ≪≫ (Functor.Monoidal.εIso F.functor).symm)
  have := isIso_of_hom_simple (show p ≠ 0 from fun h =>
    Simple.not_isZero S (IsZero.of_epi_eq_zero p h))
  exact ⟨X,inv p,fun h => Simple.not_isZero S (IsZero.of_mono_eq_zero _ h)⟩

theorem incompressible (hn : MN C) : Incompressible C :=
  fun _ F => ⟨hn.outgoing F,tensor_faithful F,fun _ _hx => test_outgoing F hn⟩

theorem inherited (hn : MN D) [F.functor.Full] : MN C := by
  have := tensor_faithful F
  intro X W i hi
  have he (v : F.functor.obj X ⟶ 𝟙_ D.carrier) : F.functor.map i ≫ v = 0 := by
    let g := F.functor.preimage (v ≫ ε F.functor)
    have hg : F.functor.map g = v ≫ ε F.functor := F.functor.map_preimage _
    apply (cancel_mono (ε F.functor)).mp
    rw [Category.assoc,← hg,← F.functor.map_comp,hi g,F.functor.map_zero,zero_comp]
  obtain ⟨r,hr⟩ := hn _ _ _ he
  refine ⟨r,fun Y t ht => ?_⟩
  let z := (powerComparison F.functor X (r+1)).hom ≫ F.functor.map t
  have hz (σ : Equiv.Perm (Fin (r+1))) : action D (F.functor.obj X) σ ≫ z = z := by
    obtain ⟨τ,hτ⟩ := word_as_action C (r+1) (moves D σ)
    unfold z
    rw [action,← Category.assoc,← compare_word,hτ,Category.assoc,← F.functor.map_comp,ht]
  apply F.functor.map_injective
  apply (cancel_epi (powerComparison F.functor W (r+1)).hom).mp
  rw [F.functor.map_comp,F.functor.map_zero,comp_zero,← Category.assoc,compare_power,Category.assoc]
  exact hr _ z hz

theorem full_into [F.functor.Full] (hn : MN D) : F.IsInjective :=
  incompressible (inherited F hn) D F

theorem criterion (hi : Incompressible C) :
    MN C ↔ ∃ D : PretannakianCat k, MN D ∧ Nonempty (TensorFunctor C D) := by
  constructor
  · exact fun h => ⟨C,h,⟨{ functor := 𝟭 _ }⟩⟩
  rintro ⟨D,h,⟨J⟩⟩
  have := (hi D J).1
  exact inherited J h

end
end OMA.S_arxiv_2306_09745.TopNorm

#print axioms OMA.S_arxiv_2306_09745.TopNorm.incompressible
#print axioms OMA.S_arxiv_2306_09745.TopNorm.inherited
