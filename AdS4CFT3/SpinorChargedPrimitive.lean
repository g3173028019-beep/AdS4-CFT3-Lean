import AdS4CFT3.SpinorWeightCoordinates
/-! The ambient Dirac remains onto after imposing the actual spin
character and chirality. For each allowed biform monomial the existing
surjective Wirtinger trace produces a primitive of bidegree (a+1,b+1),
which preserves its Hopf charge. No assumption about averaging an
unbounded operator is needed. -/
noncomputable section
namespace AdS4CFT3.SpinorChargedPrimitive
open ABJM HopfClifford HopfSpinCover MvPolynomial SevenSpinPolynomials SevenDiracOrbifold
open LensSpinorSections MonogenicMultiplicity SpinorFischerSplit SpinorWeightCoordinates

theorem mixed (k:ℕ) [NeZero k] (m:ℤ) (d:ℕ) (p:MixedPolynomial) (h:p.IsHomogeneous d) (dk:Charged k m p):
    ∃q:MixedPolynomial,q.IsHomogeneous (d+2) ∧ Charged k m q ∧ mixedTrace q=p:=by
  classical
  have r (e:MixedIndex→₀ℕ):∃q:MixedPolynomial,q.IsHomogeneous (d+2) ∧ Charged k m q ∧ mixedTrace q=monomial e (p.coeff e):=by
    by_cases z:p.coeff e=0
    · exact ⟨0,isHomogeneous_zero _ _ _,fun _=>by rw [map_zero,smul_zero],by rw [map_zero,z,monomial_zero]⟩
    let w:=Finsupp.weight biWeight e
    have de:e.degree=d:=by rw [Finsupp.degree_eq_weight_one];exact h z
    have wd:w.1+w.2=d:=(biweight_total e).trans de
    have bm:monomial e (p.coeff e)∈biSpace w.1 w.2:=isWeightedHomogeneous_monomial biWeight e _ rfl
    obtain ⟨q,hq⟩:=mixedTrace_surjective w.1 w.2 ⟨_,bm⟩
    have eq:(w.1+1)+(w.2+1)=d+2:=by omega
    refine ⟨q.val,eq ▸ biform_homogeneous q.property,?_,congrArg Subtype.val hq⟩
    intro g;rw [mixedPhase_biform g.val q.property]
    have ex:((w.1+1:ℕ):ℤ)-(w.2+1:ℕ)=charge e:=by simp [charge,w]
    rw [ex]
    have hg:=(residual_int_character_iff k _).mpr ((SpinorWeightCoordinates.support_iff _ _ _).mp dk e z) g
    rw [zpow_sub₀ (Circle.coe_ne_zero _),div_eq_one_iff_eq (zpow_ne_zero _ (Circle.coe_ne_zero _))] at hg
    rw [hg]
  choose q hq cq tq using r
  refine ⟨∑ e∈p.support,q e,?_,?_,?_⟩
  · exact IsHomogeneous.sum _ _ _ fun e _=>hq e
  · intro g;rw [map_sum,Finset.smul_sum];exact Finset.sum_congr rfl fun e _=>cq e g
  · rw [map_sum];simpa only [tq] using p.as_sum.symm

theorem scalar_primitive (k:ℕ) [NeZero k] (m:ℤ) (d:ℕ) (p:P) (h:p.IsHomogeneous d) (dk:Charged k m (dict.symm p)):
    ∃q:P,q.IsHomogeneous (d+2) ∧ Charged k m (dict.symm q) ∧ AngularCasimir.flatLaplacian q=p ∧ (p=0→q=0):=by
  by_cases z:p=0
  · subst p;exact ⟨0,isHomogeneous_zero _ _ _,by simpa only [map_zero] using dk,by simp [AngularCasimir.flatLaplacian],fun _=>rfl⟩
  obtain ⟨q,hq,cq,tq⟩:=mixed k m d _ (inv_hom h) dk
  refine ⟨dict ((1/4:ℂ) • q),dict_hom ((homogeneousSubmodule _ _ _).smul_mem _ hq),?_,?_,fun e=>False.elim (z e)⟩
  · rw [dict.symm_apply_apply];intro g;rw [map_smul,cq g,smul_comm]
  · rw [flat_dict,map_smul,tq,map_smul,dict.apply_symm_apply,smul_smul];norm_num

def deckSub (k:ℕ) (t:ℤ):Submodule ℂ W where
  carrier:={F|Deck k t F}
  zero_mem':=by intro g n;simp only [value_zero,map_zero]
  add_mem':=by intro F G h v g n;rw [value_add,value_add,h g,v g,map_add]
  smul_mem':=by intro z F h;exact deck_smul h z
def allowedShell (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):Submodule ℂ W:=shell d b ⊓ deckSub k t
def restricted (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):allowedShell k t d b→ₗ[ℂ]W:=D.comp (allowedShell k t d b).subtype
def modes (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):Submodule ℂ (allowedShell k t d b):=LinearMap.ker (restricted k t d b)

theorem dirac_onto (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ) (b:Bool):
    LinearMap.range (restricted k t (d+1) b)=allowedShell k t d (!b):=by
  apply le_antisymm
  · rintro _ ⟨F,rfl⟩;exact ⟨⟨hom_dirac F.property.1.1,chiral_dirac F.property.1.2⟩,deck_dirac F.property.2⟩
  · intro G hg
    have cq:∀s,Charged k (t+weight s) (dict.symm (G s)):=(deck_iff k t G).mp hg.2
    choose H hh ck hL h0 using fun s=>scalar_primitive k (t+weight s) d (G s) (hg.1.1 s) (cq s)
    have hh':Hom (d+2) H:=hh
    have dc:Deck k t H:=(deck_iff _ _ _).mpr ck
    have ch:Chiral (!b) H:=fun s hs=>h0 s (hg.1.2 s hs)
    have pre:dirac H∈allowedShell k t (d+1) b:=⟨⟨hom_dirac hh',by simpa using chiral_dirac ch⟩,deck_dirac dc⟩
    refine ⟨⟨dirac H,pre⟩,?_⟩
    change dirac (dirac H)=G;rw [square];funext s
    simpa only [lap,diff,AngularCasimir.flatLaplacian,Finset.sum_apply] using hL s

end AdS4CFT3.SpinorChargedPrimitive
#print axioms AdS4CFT3.SpinorChargedPrimitive.dirac_onto

