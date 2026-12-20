import Mathlib.CategoryTheory.Preadditive.LeftExact
import P19

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open TopNorm Schur Visibility Nilpotence
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

lemma into_image (hb : MN B) {U : B.carrier} (q : P.functor.obj X ⟶ U) [Epi q] :
    ∃ (Y : A.carrier) (i : U ⟶ P.functor.obj Y), Mono i := by
  have h : ∃ (Y : A.carrier) (p : P.functor.obj Y ⟶ Uᘁ), Epi p := by
    let _ : HasRightDual (P.functor.obj X) :=
      { rightDual := P.functor.obj (Xᘁ), exact := imagePair P.functor X }
    let i : Uᘁ ⟶ P.functor.obj (Xᘁ) := qᘁ
    have : Mono i := mate_mono q (fun Z => by rw [← id_tensorHom]; exact epic (𝟙 Z) q)
    exact observable hb i
  let _ : HasLeftDual U := BraidedCategory.hasLeftDualOfHasRightDual
  change ∃ (Y : A.carrier) (p : P.functor.obj Y ⟶ ᘁU), Epi p at h
  obtain ⟨Y,p,hp⟩ := h
  let _ : HasRightDual (P.functor.obj Y) :=
    { rightDual := P.functor.obj (Yᘁ), exact := imagePair P.functor Y }
  let _ : HasRightDual (ᘁU) := hasRightDualLeftDual
  exact ⟨Yᘁ,pᘁ,mate_mono p (fun Z => by rw [← id_tensorHom]; exact epic (𝟙 Z) p)⟩

def Supported (P : TensorFunctor A B) (U : B.carrier) : Prop :=
  ∃ (X : A.carrier) (p : P.functor.obj X ⟶ U), Epi p

lemma Supported.i {U : B.carrier} (h : Supported P U) (hb : MN B) :
    ∃ (Y : A.carrier) (i : U ⟶ P.functor.obj Y), Mono i := by
  obtain ⟨X,q,hq⟩ := h
  exact into_image hb q

lemma Supported.sub {U V : B.carrier} (h : Supported P U) (hb : MN B) (i : V ⟶ U) [Mono i] :
    Supported P V := by
  obtain ⟨Y,m,hm⟩ := h.i hb
  exact observable hb (i ≫ m)

lemma Supported.quot {U V : B.carrier} (h : Supported P U) (p : U ⟶ V) [Epi p] :
    Supported P V := by
  obtain ⟨X,q,hq⟩ := h
  exact ⟨X,q ≫ p,by infer_instance⟩

lemma Supported.free (P : TensorFunctor A B) (X : A.carrier) : Supported P (P.functor.obj X) :=
  ⟨X,𝟙 _,by infer_instance⟩

lemma Supported.lift {U : B.carrier} (hb : MN B) (q : P.functor.obj Y ⟶ U) [Epi q]
    (a : P.functor.obj X ⟶ U) :
    ∃ (Z : A.carrier) (r : P.functor.obj Z ⟶ P.functor.obj X)
      (s : P.functor.obj Z ⟶ P.functor.obj Y), Epi r ∧ r ≫ a = s ≫ q := by
  let g := biprod.lift (pullback.fst a q) (pullback.snd a q)
  have hg : Mono g := by
    constructor
    intro W u v h
    apply pullback.hom_ext
    · simpa [g] using congrArg (· ≫ biprod.fst) h
    · simpa [g] using congrArg (· ≫ biprod.snd) h
  let m : P.functor.obj X ⊞ P.functor.obj Y ⟶ P.functor.obj (X ⊞ Y) :=
    biprod.desc (P.functor.map biprod.inl) (P.functor.map biprod.inr)
  have hm : Mono m := by
    let d := biprod.lift (P.functor.map (biprod.fst : X ⊞ Y ⟶ X)) (P.functor.map biprod.snd)
    have h : m ≫ d = 𝟙 _ := by ext <;> simp [m,d,← Functor.map_comp]
    exact mono_of_mono_fac h
  obtain ⟨Z,b,hb'⟩ := observable hb (g ≫ m)
  exact ⟨Z,b ≫ pullback.fst a q,b ≫ pullback.snd a q,by infer_instance,
    by simp only [Category.assoc,pullback.condition]⟩

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open TopNorm Schur Visibility Nilpotence
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

variable {M : Matching P G} {U V W L : B.carrier} {U' V' W' L' : D.carrier}

structure Presentation (M : Matching P G) (U : B.carrier) (U' : D.carrier) where
  X : A.carrier
  Y : A.carrier
  q : P.functor.obj X ⟶ U
  i : U ⟶ P.functor.obj Y
  p : G.functor.obj X ⟶ U'
  j : U' ⟶ G.functor.obj Y
  ep : Epi q
  mi : Mono i
  ep' : Epi p
  mj : Mono j
  compare : M.phi X Y (q ≫ i) = p ≫ j

attribute [instance] Presentation.ep Presentation.mi Presentation.ep' Presentation.mj

def Presentation.symm (r : Presentation M U U') : Presentation M.symm U' U where
  X := r.X
  Y := r.Y
  q := r.p
  i := r.j
  p := r.q
  j := r.i
  ep := r.ep'
  mi := r.mj
  ep' := r.ep
  mj := r.mi
  compare := (M.phi r.X r.Y).symm_apply_eq.mpr r.compare.symm

lemma present (M : Matching P G) (h : Supported P U) (hb : MN B) :
    ∃ U', Nonempty (Presentation M U U') := by
  obtain ⟨Y,i,hi⟩ := h.i hb
  obtain ⟨X,q,hq⟩ := h
  let f := M.phi _ _ (q ≫ i)
  exact ⟨_,⟨⟨X,Y,q,i,factorThruImageSubobject f,(imageSubobject f).arrow,hq,hi,
    by infer_instance,by infer_instance,(imageSubobject_arrow_comp _).symm⟩⟩⟩

lemma present' (M : Matching P G) (h : Supported G U') (hd : MN D) :
    ∃ U, Nonempty (Presentation M U U') := by
  obtain ⟨U,⟨r⟩⟩ := present M.symm h hd
  exact ⟨U,⟨r.symm⟩⟩

def Relates (r : Presentation M U U') (s : Presentation M V V') (f : U ⟶ V) (g : U' ⟶ V') :
    Prop := M.phi _ _ (r.q ≫ f ≫ s.i) = r.p ≫ g ≫ s.j

variable {r : Presentation M U U'} {s : Presentation M V V'} {t : Presentation M W W'}
  {f : U ⟶ V} {g : U' ⟶ V'}

lemma Relates.symm (h : Relates r s f g) : Relates r.symm s.symm g f :=
  (M.phi _ _).symm_apply_eq.mpr (Eq.symm h)

lemma Relates.unique {g' : U' ⟶ V'} (h : Relates r s f g) (h' : Relates r s f g') :
    g = g' := by
  apply (cancel_mono s.j).mp
  apply (cancel_epi r.p).mp
  exact Eq.trans (Eq.symm h) h'

lemma Relates.id (r : Presentation M U U') : Relates r r (𝟙 _) (𝟙 _) := by
  simpa [Relates] using r.compare

lemma Relates.zero (r : Presentation M U U') (s : Presentation M V V') :
    Relates r s 0 0 := by simp [Relates]

lemma Relates.add {f' : U ⟶ V} {g' : U' ⟶ V'} (h : Relates r s f g) (h' : Relates r s f' g') :
    Relates r s (f + f') (g + g') := by
  unfold Relates at *
  rw [Preadditive.add_comp,Preadditive.comp_add,map_add,h,h',Preadditive.add_comp,Preadditive.comp_add]

lemma Relates.smul (h : Relates r s f g) (c : k) :
    Relates r s (c • f) (c • g) := by
  unfold Relates at *
  rw [Linear.smul_comp,Linear.comp_smul,map_smul,h,Linear.smul_comp,Linear.comp_smul]

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open TopNorm Schur Visibility Nilpotence
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

variable {M : Matching P G} {U V W L : B.carrier} {U' V' W' L' : D.carrier}

lemma exists_transfer (hd : MN D) (r : Presentation M U U') (s : Presentation M V V') (f : U ⟶ V) :
    ∃ g, Relates r s f g := by
  let a := M.phi _ _ (r.q ≫ f ≫ s.i)
  have hc : a ≫ cokernel.π s.j = 0 := by
    obtain ⟨Z,m,hm⟩ := into_image hd (cokernel.π s.j)
    obtain ⟨b,hb⟩ := (M.phi _ _).surjective (cokernel.π s.j ≫ m)
    have he : (s.q ≫ s.i) ≫ b = 0 := by
      apply (M.phi _ _).injective
      rw [M.comp,s.compare,hb,map_zero]
      simp
    have he' : s.i ≫ b = 0 := (cancel_epi s.q).mp (by rw [← Category.assoc,he,comp_zero])
    apply (cancel_mono m).mp
    rw [zero_comp,Category.assoc,← hb]
    dsimp only [a]
    rw [← M.comp,Category.assoc,Category.assoc,he',comp_zero,comp_zero,map_zero]
  let u := Abelian.monoLift s.j a hc
  have hu : u ≫ s.j = a := Abelian.monoLift_comp _ _ _
  have hk : kernel.ι r.p ≫ u = 0 := by
    obtain ⟨Z,m,hm⟩ := observable hd (kernel.ι r.p)
    obtain ⟨b,hb⟩ := (M.phi _ _).surjective (m ≫ kernel.ι r.p)
    have he : b ≫ r.q ≫ r.i = 0 := by
      apply (M.phi _ _).injective
      rw [M.comp,r.compare,hb,map_zero]
      simp
    have he' : b ≫ r.q = 0 := (cancel_mono r.i).mp (by rw [Category.assoc,he,zero_comp])
    apply (cancel_epi m).mp
    apply (cancel_mono s.j).mp
    rw [comp_zero,zero_comp,Category.assoc,Category.assoc,hu,← Category.assoc,← hb]
    dsimp only [a]
    rw [← M.comp,← Category.assoc,he',zero_comp,map_zero]
  refine ⟨Abelian.epiDesc r.p u hk,?_⟩
  unfold Relates
  rw [← Category.assoc r.p,Abelian.comp_epiDesc,hu]

variable {r : Presentation M U U'} {s : Presentation M V V'} {t : Presentation M W W'}
  {f : U ⟶ V} {g : U' ⟶ V'}

lemma Relates.comp {f' : V ⟶ W} {g' : V' ⟶ W'} (hd : MN D)
    (h : Relates r s f g) (h' : Relates s t f' g') : Relates r t (f ≫ f') (g ≫ g') := by
  obtain ⟨Z,a,b,ha,he⟩ := Supported.lift hd s.p (r.p ≫ g)
  obtain ⟨u,hu⟩ := (M.phi _ _).surjective a
  obtain ⟨v,hv⟩ := (M.phi _ _).surjective b
  have hh : u ≫ r.q ≫ f = v ≫ s.q := by
    apply (cancel_mono s.i).mp
    apply (M.phi _ _).injective
    simp only [Category.assoc,M.comp u,M.comp v,hu,hv,s.compare]
    unfold Relates at h
    rw [h]
    simpa only [Category.assoc] using congrArg (· ≫ s.j) he
  unfold Relates at h' ⊢
  apply (cancel_epi a).mp
  rw [← hu,← M.comp,Category.assoc f,← Category.assoc r.q,
    ← Category.assoc u,hh,Category.assoc,M.comp,hv,h',hu]
  simpa only [Category.assoc] using congrArg (· ≫ g' ≫ t.j) he.symm

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open TopNorm Schur Visibility Nilpotence
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

variable {M : Matching P G} {U V W L : B.carrier} {U' V' W' L' : D.carrier}

variable (hd : MN D)

def move (r : Presentation M U U') (s : Presentation M V V') (f : U ⟶ V) : U' ⟶ V' :=
  (exists_transfer hd r s f).choose

lemma moves (r : Presentation M U U') (s : Presentation M V V') (f : U ⟶ V) :
    Relates r s f (move hd r s f) := (exists_transfer hd r s f).choose_spec

lemma move_comp (r : Presentation M U U') (s : Presentation M V V')
    (t : Presentation M W W') (f : U ⟶ V) (f' : V ⟶ W) :
    move hd r t (f ≫ f') = move hd r s f ≫ move hd s t f' :=
  (moves hd r t _).unique ((moves hd r s f).comp hd (moves hd s t f'))

lemma move_id (r : Presentation M U U') : move hd r r (𝟙 U) = 𝟙 U' :=
  (moves hd r r _).unique (Relates.id _)

def moveIso (r : Presentation M U U') (s : Presentation M V V') (f : U ≅ V) : U' ≅ V' where
  hom := move hd r s f.hom
  inv := move hd s r f.inv
  hom_inv_id := by rw [← move_comp,f.hom_inv_id,move_id]
  inv_hom_id := by rw [← move_comp,f.inv_hom_id,move_id]

lemma transfer_back (hb : MN B) (r : Presentation M U U') (s : Presentation M V V')
    (g : U' ⟶ V') : ∃ f, Relates r s f g := by
  obtain ⟨f,h⟩ := exists_transfer hb r.symm s.symm g
  exact ⟨f,h.symm⟩

lemma Relates.inj {r : Presentation M U U'} {s : Presentation M V V'}
    {f f' : U ⟶ V} {g : U' ⟶ V'} (h : Relates r s f g) (h' : Relates r s f' g) : f = f' :=
  h.symm.unique h'.symm

lemma Presentation.support (r : Presentation M U U') : Supported G U' :=
  ⟨_,r.p,r.ep'⟩

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open TopNorm Schur Visibility Nilpotence
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

variable {M : Matching P G} {U V W L : B.carrier} {U' V' W' L' : D.carrier}

variable (hb : MN B) (hd : MN D)
variable {r : Presentation M U U'} {s : Presentation M V V'} {t : Presentation M W W'}
  {f : U ⟶ V} {g : U' ⟶ V'}

include hb hd

lemma Relates.mono (h : Relates r s f g) [Mono f] : Mono g := by
  obtain ⟨T,⟨p⟩⟩ := present' M (r.support.sub hd (kernel.ι g)) hd
  obtain ⟨m,hm⟩ := transfer_back hb p r (kernel.ι g)
  have h0 : m ≫ f = 0 :=
    (hm.comp hd h).inj (by rw [kernel.condition]; exact Relates.zero p s)
  have he : m = 0 := (cancel_mono f).mp (by rw [h0,zero_comp])
  rw [he] at hm
  apply Preadditive.mono_of_isZero_kernel
  exact IsZero.of_mono_eq_zero (kernel.ι g) (hm.unique (Relates.zero p r))

lemma Relates.epi (h : Relates r s f g) [Epi f] : Epi g := by
  obtain ⟨T,⟨p⟩⟩ := present' M (s.support.quot (cokernel.π g)) hd
  obtain ⟨m,hm⟩ := transfer_back hb s p (cokernel.π g)
  have h0 : f ≫ m = 0 :=
    (h.comp hd hm).inj (by rw [cokernel.condition]; exact Relates.zero r p)
  have he : m = 0 := (cancel_epi f).mp (by rw [h0,comp_zero])
  rw [he] at hm
  apply Preadditive.epi_of_isZero_cokernel
  exact IsZero.of_epi_eq_zero (cokernel.π g) (hm.unique (Relates.zero s p))

lemma Relates.kernel {i : W ⟶ U} {j : W' ⟶ U'} (h : Relates r s f g) (e : Relates t r i j)
    (hf : i ≫ f = 0) (hc : IsLimit (KernelFork.ofι i hf)) :
    ∃ d : kernel g ⟶ W', d ≫ j = kernel.ι g := by
  obtain ⟨T,⟨p⟩⟩ := present' M (r.support.sub hd (kernel.ι g)) hd
  obtain ⟨m,hm⟩ := transfer_back hb p r (kernel.ι g)
  have h0 : m ≫ f = 0 :=
    (hm.comp hd h).inj (by rw [kernel.condition]; exact Relates.zero p s)
  obtain ⟨b,he⟩ := KernelFork.IsLimit.lift' hc m h0
  change b ≫ i = m at he
  exact ⟨move hd p t b,((moves hd p t b).comp hd e).unique (he.symm ▸ hm)⟩

lemma Relates.cokernel {i : V ⟶ W} {j : V' ⟶ W'} (h : Relates r s f g) (e : Relates s t i j)
    (hf : f ≫ i = 0) (hc : IsColimit (CokernelCofork.ofπ i hf)) :
    ∃ d : W' ⟶ cokernel g, j ≫ d = cokernel.π g := by
  obtain ⟨T,⟨p⟩⟩ := present' M (s.support.quot (cokernel.π g)) hd
  obtain ⟨m,hm⟩ := transfer_back hb s p (cokernel.π g)
  have h0 : f ≫ m = 0 :=
    (h.comp hd hm).inj (by rw [cokernel.condition]; exact Relates.zero r p)
  obtain ⟨b,he⟩ := CokernelCofork.IsColimit.desc' hc m h0
  change i ≫ b = m at he
  exact ⟨move hd t p b,(e.comp hd (moves hd t p b)).unique (he.symm ▸ hm)⟩

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open TopNorm Schur Visibility Nilpotence
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

variable (hb : MN B) (hd : MN D) {M : Matching P G} {C : PretannakianCat k}
  (R : TensorFunctor C B) {V : C.carrier → D.carrier}
  (p : ∀ X : C.carrier, Presentation M (R.functor.obj X) (V X))

def motion : C.carrier ⥤ D.carrier where
  obj := V
  map {X Y} f := move hd (p X) (p Y) (R.functor.map f)
  map_id X := by rw [R.functor.map_id,move_id]
  map_comp f g := by rw [R.functor.map_comp]; exact move_comp hd _ _ _ _ _

lemma motion_spec {Y Z : C.carrier} (f : Y ⟶ Z) :
    Relates (p Y) (p Z) (R.functor.map f) ((motion hd R p).map f) :=
  moves hd _ _ _

instance : (motion hd R p).Additive where
  map_add {Y Z} f g := by
    have h := motion_spec hd R p (f + g)
    rw [R.functor.map_add] at h
    exact h.unique ((motion_spec hd R p f).add (motion_spec hd R p g))

instance : (motion hd R p).Linear k where
  map_smul {Y Z} f c := by
    have h := motion_spec hd R p (c • f)
    rw [R.functor.map_smul] at h
    exact h.unique ((motion_spec hd R p f).smul c)

include hb

lemma motion_limits : PreservesFiniteLimits (motion hd R p) := by
  let F := motion hd R p
  have H {X Y : C.carrier} (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) F := by
    let i := kernel.ι f
    have hi : R.functor.map i ≫ R.functor.map f = 0 := by
      rw [← R.functor.map_comp,kernel.condition,R.functor.map_zero]
    have he : F.map i ≫ F.map f = 0 := by
      rw [← F.map_comp,kernel.condition,F.map_zero]
    have h : IsLimit (KernelFork.ofι (R.functor.map i) hi) :=
      KernelFork.mapIsLimit _ (kernelIsKernel f) R.functor
    have hm : Mono (F.map i) := (motion_spec hd R p i).mono hb hd
    obtain ⟨d,hd'⟩ := (motion_spec hd R p f).kernel hb hd (motion_spec hd R p i) hi h
    change kernel (F.map f) ⟶ F.obj (kernel f) at d
    change d ≫ F.map i = kernel.ι (F.map f) at hd'
    apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
    refine (KernelFork.isLimitMapConeEquiv _ F).symm ?_
    refine KernelFork.IsLimit.ofι (F.map i) he
      (fun g hg => kernel.lift _ g hg ≫ d) (fun g hg => ?_) (fun g hg m hm' => ?_)
    · rw [Category.assoc,hd',kernel.lift_ι]
    apply (cancel_mono (F.map i)).mp
    rw [hm',Category.assoc,hd',kernel.lift_ι]
  exact CategoryTheory.Functor.preservesFiniteLimits_of_preservesKernels F

lemma motion_colimits : PreservesFiniteColimits (motion hd R p) := by
  let F := motion hd R p
  have H {X Y : C.carrier} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) F := by
    let i := cokernel.π f
    have hi : R.functor.map f ≫ R.functor.map i = 0 := by
      rw [← R.functor.map_comp,cokernel.condition,R.functor.map_zero]
    have he : F.map f ≫ F.map i = 0 := by
      rw [← F.map_comp,cokernel.condition,F.map_zero]
    have h : IsColimit (CokernelCofork.ofπ (R.functor.map i) hi) :=
      CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) R.functor
    have hm : Epi (F.map i) := (motion_spec hd R p i).epi hb hd
    obtain ⟨d,hd'⟩ := (motion_spec hd R p f).cokernel hb hd (motion_spec hd R p i) hi h
    change F.obj (cokernel f) ⟶ cokernel (F.map f) at d
    change F.map i ≫ d = cokernel.π (F.map f) at hd'
    apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
    refine (CokernelCofork.isColimitMapCoconeEquiv _ F).symm ?_
    refine CokernelCofork.IsColimit.ofπ (F.map i) he
      (fun g hg => d ≫ cokernel.desc _ g hg) (fun g hg => ?_) (fun g hg m hm' => ?_)
    · rw [← Category.assoc,hd',cokernel.π_desc]
    apply (cancel_epi (F.map i)).mp
    rw [hm',← Category.assoc,hd',cokernel.π_desc]
  exact CategoryTheory.Functor.preservesFiniteColimits_of_preservesCokernels F

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open TopNorm Schur Visibility Nilpotence
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

variable {M : Matching P G} {U V W L : B.carrier} {U' V' W' L' : D.carrier}

def ground (M : Matching P G) : Presentation M (𝟙_ B.carrier) (𝟙_ D.carrier) where
  X := 𝟙_ A.carrier
  Y := 𝟙_ A.carrier
  q := η P.functor
  i := ε P.functor
  p := η G.functor
  j := ε G.functor
  ep := by infer_instance
  mi := by infer_instance
  ep' := by infer_instance
  mj := by infer_instance
  compare := by simp [Matching.id]

def tens (r : Presentation M U U') (s : Presentation M V V') :
    Presentation M (U ⊗ V) (U' ⊗ V') where
  X := r.X ⊗ s.X
  Y := r.Y ⊗ s.Y
  q := δ P.functor r.X s.X ≫ (r.q ⊗ₘ s.q)
  i := (r.i ⊗ₘ s.i) ≫ μ P.functor r.Y s.Y
  p := δ G.functor r.X s.X ≫ (r.p ⊗ₘ s.p)
  j := (r.j ⊗ₘ s.j) ≫ μ G.functor r.Y s.Y
  ep := by have := epic r.q s.q; infer_instance
  mi := by have := monic r.i s.i; infer_instance
  ep' := by have := epic r.p s.p; infer_instance
  mj := by have := monic r.j s.j; infer_instance
  compare := by
    simp only [Category.assoc,tensorHom_comp_tensorHom_assoc]
    rw [M.box,r.compare,s.compare]
variable {r : Presentation M U U'} {s : Presentation M V V'} {t : Presentation M W W'}
  {f : U ⟶ V} {g : U' ⟶ V'}

lemma Relates.tensor {f' : W ⟶ L} {g' : W' ⟶ L'} {u : Presentation M L L'}
    (h : Relates r s f g) (h' : Relates t u f' g') :
    Relates (tens r t) (tens s u) (f ⊗ₘ f') (g ⊗ₘ g') := by
  simp only [Relates,tens,Category.assoc,tensorHom_comp_tensorHom_assoc]
  unfold Relates at h h'
  have he := M.box (r.q ≫ f ≫ s.i) (t.q ≫ f' ≫ u.i)
  rw [h,h'] at he
  exact he

lemma relates_of_map (k : r.X ⟶ s.X) (a : r.q ≫ f = P.functor.map k ≫ s.q)
    (b : r.p ≫ g = G.functor.map k ≫ s.p) : Relates r s f g := by
  unfold Relates
  rw [← Category.assoc,a,Category.assoc,M.comp,M.map,s.compare,
    ← Category.assoc r.p,b,Category.assoc]

lemma Relates.left (h : Relates r s f g) (t : Presentation M W W') :
    Relates (tens t r) (tens t s) (W ◁ f) (W' ◁ g) := by
  rw [← id_tensorHom,← id_tensorHom]
  exact (Relates.id t).tensor h

lemma Relates.right (h : Relates r s f g) (t : Presentation M W W') :
    Relates (tens r t) (tens s t) (f ▷ W) (g ▷ W') := by
  rw [← tensorHom_id,← tensorHom_id]
  exact h.tensor (Relates.id t)

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open TopNorm Schur Visibility Nilpotence
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

variable {M : Matching P G} {U V W L : B.carrier} {U' V' W' L' : D.carrier}

lemma assoc_out (a : P.functor.obj X ⟶ U) (b : P.functor.obj Y ⟶ V)
    (c : P.functor.obj Z ⟶ W) :
    (δ P.functor (X ⊗ Y) Z ≫ ((δ P.functor X Y ≫ (a ⊗ₘ b)) ⊗ₘ c)) ≫
        (α_ U V W).hom =
    P.functor.map (α_ X Y Z).hom ≫ δ P.functor X (Y ⊗ Z) ≫
      (a ⊗ₘ (δ P.functor Y Z ≫ (b ⊗ₘ c))) := by
  rw [Category.assoc,← whiskerRight_comp_tensorHom_assoc,
    ← whiskerLeft_comp_tensorHom,associator_naturality]
  simp only [Functor.OplaxMonoidal.associativity_assoc]

lemma left_out (a : P.functor.obj X ⟶ U) :
    (δ P.functor (𝟙_ A.carrier) X ≫ (η P.functor ⊗ₘ a)) ≫ (λ_ U).hom =
      P.functor.map (λ_ X).hom ≫ a := by
  rw [Category.assoc,MonoidalCategory.tensorHom_def,Category.assoc,
    leftUnitor_naturality,← Functor.OplaxMonoidal.left_unitality_hom,Category.assoc,Category.assoc]

lemma right_out (a : P.functor.obj X ⟶ U) :
    (δ P.functor X (𝟙_ A.carrier) ≫ (a ⊗ₘ η P.functor)) ≫ (ρ_ U).hom =
      P.functor.map (ρ_ X).hom ≫ a := by
  rw [Category.assoc,MonoidalCategory.tensorHom_def',Category.assoc,
    rightUnitor_naturality,← Functor.OplaxMonoidal.right_unitality_hom,Category.assoc,Category.assoc]

lemma braid_out (a : P.functor.obj X ⟶ U) (b : P.functor.obj Y ⟶ V) :
    (δ P.functor X Y ≫ (a ⊗ₘ b)) ≫ (β_ U V).hom =
      P.functor.map (β_ X Y).hom ≫ δ P.functor Y X ≫ (b ⊗ₘ a) := by
  rw [Functor.map_braiding,Category.assoc,Category.assoc,Category.assoc,
    Functor.Monoidal.μ_δ_assoc,BraidedCategory.braiding_naturality]

lemma rel_associator (r : Presentation M U U') (s : Presentation M V V') (t : Presentation M W W') :
    Relates (tens (tens r s) t) (tens r (tens s t)) (α_ U V W).hom (α_ U' V' W').hom :=
  relates_of_map (α_ r.X s.X t.X).hom (assoc_out r.q s.q t.q) (assoc_out r.p s.p t.p)

lemma rel_left (r : Presentation M U U') :
    Relates (tens (ground M) r) r (λ_ U).hom (λ_ U').hom :=
  relates_of_map (λ_ r.X).hom (left_out r.q) (left_out r.p)

lemma rel_right (r : Presentation M U U') :
    Relates (tens r (ground M)) r (ρ_ U).hom (ρ_ U').hom :=
  relates_of_map (ρ_ r.X).hom (right_out r.q) (right_out r.p)

lemma rel_braid (r : Presentation M U U') (s : Presentation M V V') :
    Relates (tens r s) (tens s r) (β_ U V).hom (β_ U' V').hom :=
  relates_of_map (β_ r.X s.X).hom (braid_out r.q s.q) (braid_out r.p s.p)

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open TopNorm Schur Visibility Nilpotence
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

variable (hb : MN B) (hd : MN D) {M : Matching P G} {C : PretannakianCat k}
  (R : TensorFunctor C B) {V : C.carrier → D.carrier}
  (p : ∀ X : C.carrier, Presentation M (R.functor.obj X) (V X))

open CategoryTheory.Functor.Monoidal

def moveUnit : 𝟙_ D.carrier ≅ V (𝟙_ C.carrier) :=
  moveIso hd (ground M) (p _) (εIso R.functor)

def moveMul (X Y : C.carrier) : V X ⊗ V Y ≅ V (X ⊗ Y) :=
  moveIso hd (tens (p X) (p Y)) (p _) (μIso R.functor X Y)

lemma unit_spec :
    Relates (ground M) (p _) (ε R.functor) (moveUnit hd R p).hom :=
  moves hd _ _ _

lemma mul_spec (X Y : C.carrier) :
    Relates (tens (p X) (p Y)) (p _) (μ R.functor X Y) (moveMul hd R p X Y).hom :=
  moves hd _ _ _

lemma natural_one {X Y : C.carrier} (f : X ⟶ Y) (Z : C.carrier) :
    ((motion hd R p).map f) ▷ V Z ≫ (moveMul hd R p Y Z).hom =
      (moveMul hd R p X Z).hom ≫ (motion hd R p).map (f ▷ Z) := by
  have h := ((motion_spec hd R p f).right (p Z)).comp hd (mul_spec hd R p Y Z)
  rw [μ_natural_left] at h
  exact h.unique ((mul_spec hd R p X Z).comp hd (motion_spec hd R p (f ▷ Z)))

lemma natural_two (Z : C.carrier) {X Y : C.carrier} (f : X ⟶ Y) :
    V Z ◁ ((motion hd R p).map f) ≫ (moveMul hd R p Z Y).hom =
      (moveMul hd R p Z X).hom ≫ (motion hd R p).map (Z ◁ f) := by
  have h := ((motion_spec hd R p f).left (p Z)).comp hd (mul_spec hd R p Z Y)
  rw [μ_natural_right] at h
  exact h.unique ((mul_spec hd R p Z X).comp hd (motion_spec hd R p (Z ◁ f)))

def moveCore : (motion hd R p).CoreMonoidal where
  εIso := moveUnit hd R p
  μIso := moveMul hd R p
  μIso_hom_natural_left := natural_one hd R p
  μIso_hom_natural_right := fun Z f => natural_two hd R p Z f
  associativity X Y Z := by
    have h := ((mul_spec hd R p X Y).right (p Z)).comp hd
      ((mul_spec hd R p (X ⊗ Y) Z).comp hd (motion_spec hd R p (α_ X Y Z).hom))
    rw [Functor.LaxMonoidal.associativity] at h
    exact h.unique ((rel_associator _ _ _).comp hd
      (((mul_spec hd R p Y Z).left (p X)).comp hd (mul_spec hd R p X (Y ⊗ Z))))
  left_unitality X := by
    have h := ((unit_spec hd R p).right (p X)).comp hd
      ((mul_spec hd R p (𝟙_ _) X).comp hd (motion_spec hd R p (λ_ X).hom))
    rw [← Functor.LaxMonoidal.left_unitality] at h
    exact (rel_left (p X)).unique h
  right_unitality X := by
    have h := ((unit_spec hd R p).left (p X)).comp hd
      ((mul_spec hd R p X (𝟙_ _)).comp hd (motion_spec hd R p (ρ_ X).hom))
    rw [← Functor.LaxMonoidal.right_unitality] at h
    exact (rel_right (p X)).unique h

abbrev moveBraided : (motion hd R p).Braided where
  toMonoidal := (moveCore hd R p).toMonoidal
  braided X Y := by
    have h := (mul_spec hd R p X Y).comp hd (motion_spec hd R p (β_ X Y).hom)
    rw [Functor.LaxBraided.braided] at h
    exact h.unique ((rel_braid (p X) (p Y)).comp hd (mul_spec hd R p Y X))

def extension : TensorFunctor C D where
  functor := motion hd R p
  braided := moveBraided hd R p
  preservesFiniteLimits := motion_limits hb hd R p
  preservesFiniteColimits := motion_colimits hb hd R p

end
end OMA.S_arxiv_2306_09745.Correspondence

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace OMA.S_arxiv_2306_09745.Correspondence
universe u

noncomputable section

open Schur Nilpotence Visibility
variable {k : Type u} [Field k] {A B D : PretannakianCat k}
  {P : TensorFunctor A B} {G : TensorFunctor A D} {X Y Z : A.carrier}

variable {C : PretannakianCat k}

/-- A recipient can be chosen separately for each category. -/
def Admits (C : PretannakianCat k) : Prop :=
  ∃ B : PretannakianCat k, MN B ∧ Nonempty (TensorFunctor C B)

theorem relative [IsAlgClosed k] (hb : MN B) (hd : MN D)
    (P : TensorFunctor A B) (G : TensorFunctor A D) (R : TensorFunctor C B)
    (h : ∀ X, Supported P (R.functor.obj X)) : Nonempty (TensorFunctor C D) := by
  obtain ⟨e,he⟩ := global_link (P := P) (G := G) hb hd
  let M : Matching P G := ⟨e,he⟩
  choose V hv using fun X => present M (h X) hb
  exact ⟨extension hb hd R (fun X => Classical.choice (hv X))⟩

theorem extend [IsAlgClosed k] (hd : MN D) (F : TensorFunctor A C)
    (hs : F.IsSurjective) (G : TensorFunctor A D) (hc : Admits C) :
    Nonempty (TensorFunctor C D) := by
  obtain ⟨B,hb,⟨R⟩⟩ := hc
  let P : TensorFunctor A B := { functor := F.functor ⋙ R.functor }
  apply relative hb hd P G R
  intro X
  obtain ⟨Y,Z,i,q,hi,hq⟩ := hs X
  have hz : Supported P (R.functor.obj Z) :=
    (Supported.free P Y).sub hb (R.functor.map i)
  exact hz.quot (R.functor.map q)

theorem surjective_MN [IsAlgClosed k] (hd : MN D) (F : TensorFunctor A C)
    (hs : F.IsSurjective) (G : TensorFunctor A D) (hc : MN C) :
    Nonempty (TensorFunctor C D) :=
  extend hd F hs G ⟨C,hc,⟨{ functor := 𝟭 C.carrier }⟩⟩

def Stable (k : Type u) [Field k] : Prop :=
  ∀ (A C : PretannakianCat k) (F : TensorFunctor A C), F.IsSurjective → Admits A → Admits C

theorem stable_iff [IsAlgClosed k] :
    Stable k ↔ ∀ D : PretannakianCat k, MN D → Bezrukavnikov D := by
  constructor
  · intro h D hd A C F hs G
    exact extend hd F hs G (h A C F hs ⟨D,hd,⟨G⟩⟩)
  rintro h A C F hs ⟨D,hd,⟨G⟩⟩
  exact ⟨D,hd,h D hd A C F hs G⟩

theorem stable_of_growth
    (h : ∀ C : PretannakianCat k, ModerateGrowth C → Admits C) : Stable k := by
  rintro A C F hs ⟨D,hd,⟨G⟩⟩
  exact h C (proof_H3 k D A C (hd.growth D) G F hs)

theorem reduction_local
    (into : ∀ (k : Type u) [Field k] [IsAlgClosed k] (D : PretannakianCat k),
      Incompressible D → Admits D)
    (stable : ∀ (k : Type u) [Field k] [IsAlgClosed k], Stable k) : Conjecture.{u} := by
  intro k _ _ D hi
  have hd := (TopNorm.criterion hi).mpr (into k D hi)
  exact ⟨MatrixTests.subterminal hd,stable_iff.mp (stable k) D hd⟩

theorem reduction_growth (hg : H1.{u})
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] (C : PretannakianCat k),
      ModerateGrowth C → Admits C) : Conjecture.{u} :=
  reduction_local (fun k _ _ D hd => h k D (hg k D hd)) (fun k _ _ => stable_of_growth (h k))

end
end OMA.S_arxiv_2306_09745.Correspondence

open OMA.S_arxiv_2306_09745
#print axioms Correspondence.extend
#print axioms Correspondence.reduction_local
#print axioms Correspondence.reduction_growth
