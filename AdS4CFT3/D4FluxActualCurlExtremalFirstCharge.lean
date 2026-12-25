import AdS4CFT3.D4FluxActualComplexVolumeHodge
import AdS4CFT3.D4FluxActualDeckSignedRank
import AdS4CFT3.D4FluxActualChargedHodgeShellTrace

/-! # Actual first-degree maximal Hopf-charge curl modes

For degree one, the polynomial exponent is exactly one Cartesian
null coordinate. The charge ±5 therefore forces the unique
holomorphic or antiholomorphic four-form coframe and one of its
four corresponding null coordinates. All lower derivative
targets (degree-zero grade three/five at charge ±5) vanish
exactly. The four modes in each extremal charge lie entirely
in the true positive Hodge layer by the actual complex volume
calculation. Charge zero is forbidden by parity, and the full
available interval is [-5,5]. Thus the ordinary Z5 quotient of
the first excited signed physical curl layer has (+5,-5)
ranks (8,0), an orientation-sensitive regression on the actual
polynomial form and its injective Haar angular restriction. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCurlExtremalFirstCharge
open D4FluxAmbientFormOscillator (Axis degree euler exterior codiff)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (S hodge)
open D4FluxActualNullCoframeTransform (positive weight nullTensorBasis nullTensor_apply nullExbasis evenAxis oddAxis)
open D4FluxActualNullFormBasisCharge (tensorWeight polynomialWeight exteriorWeight)
open D4FluxActualNullFormGradedShell (ShellLabel shell shell_mem shell_rank shell_eq_span labels)
open D4FluxActualSignedChargeDecomposition (signedCharge chargeWindow residues signed_weight_bound weight_abs exterior_bound)
open D4FluxActualComplexVolumeHodge (volumeSubset actual_volume_selfdual)
open D4FluxActualFormHopfGenerator (charge charge_mem hopf_d hopf_c)
open D4FluxActualFormChargeProjection (charge_map)
open D4FluxAmbientFormGradeShift (euler_exterior degree_exterior)
open D4FluxAmbientDualRadialOscillator (euler_codiff degree_codiff)
open D4FluxActualClosedMiddleFormSplit (signed signed_mem middle eps)
open D4FluxAmbientTangentialHarmonicFormLift (closed_mem)
open D4FluxActualDeckSignedRank (lensAngularLayer ordinary_lens_rank)
open D4FluxActualChargedHarmonicRank (charged)
open scoped TensorProduct

def target (h:Bool):ℤ:=if h then -5 else 5
def selected (h:Bool) (a:Fin 4):Axis:=if h then oddAxis a else evenAxis a
theorem selected_inj (h:Bool):Function.Injective (selected h):=by
  cases h <;>intro a b E
  · apply Fin.ext
    have H:=congrArg Fin.val E
    change 2*a.val=2*b.val at H;omega
  · apply Fin.ext
    have H:=congrArg Fin.val E
    change 2*a.val+1=2*b.val+1 at H;omega
theorem singleton_exponent {e:Axis→₀ℕ} (he:e.degree=1):∃i:Axis,e=Finsupp.single i 1:=by
  apply (Finsupp.sum_eq_one_iff e).mp
  exact he
theorem singleton_weight (i:Axis):polynomialWeight (Finsupp.single i 1)=weight i:=by
  simp [polynomialWeight,Finsupp.support_single]
theorem weight_parity (i:Axis):(2:ℤ)∣weight i-1:=by
  unfold weight
  split_ifs <;>norm_num
theorem exterior_parity (s:S):(2:ℤ)∣exteriorWeight s-s.card:=by
  induction s using Finset.induction_on with
  | empty=>simp [exteriorWeight]
  | insert i s hi IH=>
    obtain ⟨a,ha⟩:=IH
    obtain ⟨b,hb⟩:=weight_parity i
    refine ⟨a+b,?_⟩
    rw [exteriorWeight,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ]
    change weight i+exteriorWeight s-((s.card:ℤ)+1)=_
    omega
theorem zero_charge_no_label (i:Axis) (s:S) (hs:s.card=4):
    tensorWeight (Finsupp.single i 1) s≠0:=by
  rw [tensorWeight,singleton_weight]
  intro H
  obtain ⟨a,ha⟩:=weight_parity i
  obtain ⟨b,hb⟩:=exterior_parity s
  rw [hs] at hb
  omega
theorem volumeSubset_card (h:Bool):(volumeSubset h).card=4:=by cases h <;>decide
theorem volume_weight (h:Bool):exteriorWeight (volumeSubset h)=if h then -4 else 4:=by cases h <;>decide
theorem volume_membership (h:Bool) (i:Axis):
    i∈volumeSubset h↔weight i=(if h then -1 else 1):=by revert h i;decide
theorem selected_weight (h:Bool) (i:Axis):
    (∃a:Fin 4,i=selected h a)↔weight i=(if h then -1 else 1):=by revert h i;decide
theorem weight_top {s:S} (hs:s.card=4) (he:exteriorWeight s=4):s=volumeSubset false:=by
  have E:(∑i∈s,weight i)=∑i∈s,(1:ℤ):=by simpa [exteriorWeight,hs] using he
  have H:= (Finset.sum_eq_sum_iff_of_le (fun i (_:i∈s)=>(abs_le.mp (weight_abs i).le).2)).mp E
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    exact (volume_membership false i).mpr (H i hi)
  · rw [volumeSubset_card,hs]
theorem weight_bottom {s:S} (hs:s.card=4) (he:exteriorWeight s= -4):s=volumeSubset true:=by
  have E:(∑i∈s,(-1:ℤ))=∑i∈s,weight i:=by simpa [exteriorWeight,hs] using he.symm
  have H:=(Finset.sum_eq_sum_iff_of_le (fun i (_:i∈s)=>(abs_le.mp (weight_abs i).le).1)).mp E
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    exact (volume_membership true i).mpr (H i hi).symm
  · rw [volumeSubset_card,hs]
theorem extremal_label_classifier (h:Bool) (i:Axis) (s:S):
    (s.card=4∧weight i+exteriorWeight s=target h)↔
      (s=volumeSubset h∧∃a:Fin 4,i=selected h a):=by
  constructor
  · rintro ⟨hs,H⟩
    have B:=exterior_bound s
    rw [hs] at B
    have Q:=abs_le.mp B
    have W:=abs_le.mp (weight_abs i).le
    cases h
    · change weight i+exteriorWeight s=5 at H
      exact ⟨weight_top hs (by omega),(selected_weight false i).mpr (by change weight i=1;omega)⟩
    · change weight i+exteriorWeight s= -5 at H
      exact ⟨weight_bottom hs (by omega),(selected_weight true i).mpr (by change weight i= -1;omega)⟩
  · rintro ⟨rfl,E⟩
    rw [volumeSubset_card,volume_weight,(selected_weight h i).mp E]
    cases h <;>norm_num [target]
theorem derivative_target_exterior_bound (s:S) (hs:s.card=3∨s.card=5):|exteriorWeight s|≤3:=by
  rcases hs with H|H
  · have E:=exterior_bound s
    rwa [H] at E
  · let t:=D4FluxActualAmbientHodgeStar.complement s
    have E:t.card=3:=by
      have P:=D4FluxActualAmbientHodgeStar.comp_card s
      change s.card+t.card=8 at P
      omega
    have hd:Disjoint s t:=by
      apply Finset.disjoint_left.mpr
      intro i hi ht
      exact (D4FluxActualAmbientHodgeStar.mem_complement s i).mp ht hi
    have hu:s∪t=Finset.univ:=by
      ext i
      simp [t,D4FluxActualAmbientHodgeStar.mem_complement]
      exact em _
    have W:exteriorWeight s+exteriorWeight t=0:=by
      unfold exteriorWeight
      rw [←Finset.sum_union hd,hu]
      decide
    have F:=exterior_bound t
    rw [E] at F
    rw [show exteriorWeight s= -exteriorWeight t by omega,abs_neg]
    exact_mod_cast F
theorem polynomial_zero {e:Axis→₀ℕ} (h:e.degree=0):polynomialWeight e=0:=by
  rw [Finsupp.degree_eq_zero_iff] at h
  simp [h,polynomialWeight]
theorem lower_shell_zero (h:Bool) (p:ℕ) (hp:p=3∨p=5):shell 0 p (target h)=⊥:=by
  rw [shell_eq_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have E:=polynomial_zero hi.1
    have F:=derivative_target_exterior_bound i.2 (by rw [hi.2.1];exact hp)
    have K:=hi.2.2
    rw [tensorWeight,E,zero_add] at K
    rw [K] at F
    cases h <;>norm_num [target] at F
  · exact bot_le
theorem no_zero_shell:shell 1 4 0=⊥:=by
  rw [shell_eq_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨j,hj⟩:=singleton_exponent hi.1
    exact False.elim (zero_charge_no_label j i.2 hi.2.1 (hj ▸ hi.2.2))
  · exact bot_le

theorem selfdual_of_shell (h:Bool) {T:Form} (HT:T∈shell 1 4 (target h)):hodge T=T:=by
  rw [shell_eq_span] at HT
  induction HT using Submodule.span_induction with
  | mem T hT=>
    obtain ⟨⟨e,s⟩,hs,rfl⟩:=hT
    obtain ⟨j,hj⟩:=singleton_exponent hs.1
    change e=Finsupp.single j 1 at hj
    have W:weight j+exteriorWeight s=target h:=by
      have E:=hs.2.2
      change tensorWeight e s=target h at E
      rw [hj,tensorWeight,singleton_weight] at E
      exact E
    have E:=(extremal_label_classifier h j s).mp ⟨hs.2.1,W⟩
    rw [nullTensor_apply,E.1,D4FluxActualAmbientHodgeStar.hodge_tmul,actual_volume_selfdual]
  | zero=>simp
  | add x y _ _ hx hy=>simp [map_add,hx,hy]
  | smul r x _ hx=>simp [map_smul,hx]
theorem positive_extremal (h:Bool):shell 1 4 (target h)=signedCharge 1 true (target h):=by
  apply le_antisymm
  · intro T HT
    have H:=(shell_mem _ _ _ _).mp HT
    have d:exterior actual T∈shell 0 5 (target h):=by
      apply (shell_mem _ _ _ _).mpr
      refine ⟨⟨?_,?_⟩,(charge_mem _ _).mp (charge_map hopf_d HT.2)⟩
      · rw [euler_exterior,H.1.1,map_smul];norm_num <;>module
      · rw [degree_exterior,H.1.2,map_smul];norm_num <;>module
    have c:codiff actual T∈shell 0 3 (target h):=by
      apply (shell_mem _ _ _ _).mpr
      refine ⟨⟨?_,?_⟩,(charge_mem _ _).mp (charge_map hopf_c HT.2)⟩
      · rw [euler_codiff,H.1.1,map_smul];norm_num <;>module
      · rw [degree_codiff,H.1.2,map_smul];norm_num <;>module
    rw [lower_shell_zero h 5 (Or.inr rfl),Submodule.mem_bot] at d
    rw [lower_shell_zero h 3 (Or.inl rfl),Submodule.mem_bot] at c
    have HM:T∈middle 1:=(closed_mem actual _ _ _).mpr ⟨⟨H.1,d⟩,c⟩
    have selfdual:=selfdual_of_shell h HT
    exact ⟨(signed_mem _ _ _).mpr ⟨HM,by simpa [eps] using selfdual⟩,HT.2⟩
  · intro T H
    have K:=((closed_mem actual _ _ _).mp ((signed_mem _ _ _).mp H.1).1).1.1
    exact (shell_mem _ _ _ _).mpr ⟨K,(charge_mem _ _).mp H.2⟩
theorem negative_extremal_zero (h:Bool):signedCharge 1 false (target h)=⊥:=by
  apply le_antisymm
  · intro T H
    have K:=((closed_mem actual _ _ _).mp ((signed_mem _ _ _).mp H.1).1).1.1
    have E:T∈shell 1 4 (target h):=(shell_mem _ _ _ _).mpr ⟨K,(charge_mem _ _).mp H.2⟩
    rw [positive_extremal] at E
    have A:hodge T=(-1:ℂ) • T:=((signed_mem _ _ _).mp H.1).2
    have B:hodge T=(1:ℂ) • T:=((signed_mem _ _ _).mp E.1).2
    have C:(2:ℂ) • T=0:=by
      calc
        _=(1:ℂ) • T-(-1:ℂ) • T:=by module
        _=0:=by rw [←B,←A,sub_self]
    rw [(smul_eq_zero.mp C).resolve_left (by norm_num)]
    exact Submodule.zero_mem _
  · exact bot_le
def labelMap (h:Bool) (a:Fin 4):ShellLabel 1 4 (target h):=
  ⟨(⟨Finsupp.single (selected h a) 1,Finsupp.degree_single _ _⟩,
    ⟨volumeSubset h,volumeSubset_card h⟩),by
      rw [tensorWeight,singleton_weight]
      exact ((extremal_label_classifier h (selected h a) (volumeSubset h)).mpr ⟨rfl,⟨a,rfl⟩⟩).2⟩
theorem labelMap_injective (h:Bool):Function.Injective (labelMap h):=by
  intro a b E
  have H:Finsupp.single (selected h a) (1:ℕ)=Finsupp.single (selected h b) 1:=
    congrArg (fun i:ShellLabel 1 4 (target h)=>i.1.1.1) E
  apply selected_inj h
  by_contra hn
  have K:=congrArg (fun f:Axis→₀ℕ=>f (selected h a)) H
  simp [Finsupp.single_eq_of_ne hn] at K
theorem labelMap_surjective (h:Bool):Function.Surjective (labelMap h):=by
  intro i
  obtain ⟨j,hj⟩:=singleton_exponent i.1.1.2
  have H:=i.2
  change tensorWeight i.1.1.1 i.1.2.1=target h at H
  rw [hj,tensorWeight,singleton_weight] at H
  obtain ⟨E,⟨a,ha⟩⟩:=(extremal_label_classifier h j i.1.2.1).mp ⟨i.1.2.2,H⟩
  refine ⟨a,?_⟩
  apply Subtype.ext
  apply Prod.ext <;>apply Subtype.ext
  · exact (hj.trans (congrArg (fun ii:Axis=>Finsupp.single ii (1:ℕ)) ha)).symm
  · exact E.symm
theorem extremal_rank (h:Bool):Module.finrank ℂ (signedCharge 1 true (target h))=4:=by
  rw [←positive_extremal,shell_rank,←Fintype.card_congr (Equiv.ofBijective (labelMap h)
    ⟨labelMap_injective h,labelMap_surjective h⟩),Fintype.card_fin]
theorem zero_signed_rank (h:Bool):Module.finrank ℂ (signedCharge 1 h 0)=0:=by
  have E:signedCharge 1 h 0=⊥:=by
    apply le_antisymm
    · intro T H
      have K:=((closed_mem actual _ _ _).mp ((signed_mem _ _ _).mp H.1).1).1.1
      have P:T∈shell 1 4 0:=(shell_mem _ _ _ _).mpr ⟨K,(charge_mem _ _).mp H.2⟩
      rwa [no_zero_shell] at P
    · exact bot_le
  rw [E,finrank_bot]
theorem z5_residues:(chargeWindow 1).filter (fun q=>(5:ℤ)∣q)={-5,0,5}:=by decide
theorem z5_first_positive:
    Module.finrank ℂ (lensAngularLayer 1 5 true 0)=8:=by
  rw [ordinary_lens_rank 1 5 true (by decide)]
  change (∑q∈(chargeWindow 1).filter (fun q=>(5:ℤ)∣q),Module.finrank ℂ (signedCharge 1 true q))=8
  rw [z5_residues]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  change Module.finrank ℂ (signedCharge 1 true (target true))+
    (Module.finrank ℂ (signedCharge 1 true 0)+Module.finrank ℂ (signedCharge 1 true (target false)))=8
  rw [extremal_rank true,extremal_rank false,zero_signed_rank]
theorem z5_first_negative:
    Module.finrank ℂ (lensAngularLayer 1 5 false 0)=0:=by
  rw [ordinary_lens_rank 1 5 false (by decide)]
  change (∑q∈(chargeWindow 1).filter (fun q=>(5:ℤ)∣q),Module.finrank ℂ (signedCharge 1 false q))=0
  rw [z5_residues]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  have N:=negative_extremal_zero true
  have P:=negative_extremal_zero false
  simp [target] at N P
  rw [N,P,finrank_bot,zero_signed_rank]
  norm_num
end D4FluxActualCurlExtremalFirstCharge
#print axioms AdS4CFT3.D4FluxActualCurlExtremalFirstCharge.positive_extremal
#print axioms AdS4CFT3.D4FluxActualCurlExtremalFirstCharge.negative_extremal_zero
#print axioms AdS4CFT3.D4FluxActualCurlExtremalFirstCharge.z5_first_positive
#print axioms AdS4CFT3.D4FluxActualCurlExtremalFirstCharge.z5_first_negative
