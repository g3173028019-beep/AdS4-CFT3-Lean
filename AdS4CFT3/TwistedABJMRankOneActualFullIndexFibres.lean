import AdS4CFT3.TwistedABJMRankOneActualRatioFibres
import AdS4CFT3.TwistedABJMGenericFiniteOrderNonresonance
/-! # Complete original rank-one signed index with arbitrary genus, flux and τ

The actual abelian gauge factor is k² at every regular
solution. All k center lifts of each ratio share the
same physical weight: choose lower square root p and
upper square root p√r, then the four Ramond ratios
depend only on √r. Integral twist balance guarantees
independence of gauge square-root choices, including
the sign of √r. The exact original Weyl-orbit sum is
therefore

 k Σ_{r^k=τ⁻¹, regular} (k²)^(g−1)
       Π_a liftedRamond(H,1,√r,a)^(1−g−n_a).

No singular ratio is silently counted, no sign is
replaced by a magnitude, and no nonabelian dominance
is inferred. The normalization agrees with the genuine
all-genus physical weight already used at all ranks. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem rank_one_coefficient_map_injective:Function.Injective (coefficientMap (N:=1)):=by
  intro z w E
  have I(f:Fin 1→ℂ):Function.Injective f:=fun _ _ _=>Subsingleton.elim _ _
  obtain ⟨ex,ey,X,Y⟩:=(coefficientMap_equal_iff_Weyl (I (lowerTuple z)) (I (upperTuple z))).mp E
  funext u
  cases u with
  | inl i =>
    have exi:ex i=i:=Subsingleton.elim _ _
    exact (congrFun X i).trans (congrArg (lowerTuple w) exi)
  | inr j =>
    have eyj:ey j=j:=Subsingleton.elim _ _
    exact (congrFun Y j).trans (congrArg (upperTuple w) eyj)

def rankOneActiveOriginalToQuotient {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:ActiveOriginalPoint 1 k τ Y):ActiveQuotientPoint 1 k τ Y:=
  ⟨coefficientMap z.val,activeOriginal_to_quotient ny B z⟩

theorem rank_one_active_original_to_quotient_bijective {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    Function.Bijective (rankOneActiveOriginalToQuotient (k:=k) (τ:=τ) ny B):=by
  constructor
  · intro z w E
    exact Subtype.ext (rank_one_coefficient_map_injective (congrArg Subtype.val E))
  · intro c
    obtain ⟨z,E⟩:=activeQuotient_realized ny B c
    exact ⟨z,Subtype.ext E⟩

def rankOneActualLabelEquivQuotient {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    RankOneActualLabel k τ Y≃ActiveQuotientPoint 1 k τ Y:=
  (rankOneActualLabelsEquivActiveOriginal hk nt ny).trans
    (Equiv.ofBijective _ (rank_one_active_original_to_quotient_bijective ny B))

theorem rank_one_active_card_eq_ratio_times_level {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y):
    Nat.card (ActiveQuotientPoint 1 k τ Y)=(rankOneRegularRatioFinset k τ Y).card*k:=by
  rw [Nat.card_congr (rankOneActualLabelEquivQuotient hk nt ny B).symm,Nat.card_eq_fintype_card]
  rw [Fintype.card_sigma]
  have E(r:↥(rankOneRegularRatioFinset k τ Y)):
      Fintype.card ↥(rankOneCenterLiftFinset k Y r.val)=k:=by
    rw [Fintype.card_coe]
    exact rank_one_center_fibre_cardinality hk ny ((rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property).1
  simp only [E,sum_const,Fintype.card_coe,card_univ,nsmul_eq_mul]
  rfl

def rankOneRatioSquareRoot(r:ℂ):ℂ:=(exists_complex_square_root r).choose

theorem rank_one_ratio_square_root_square(r:ℂ):(rankOneRatioSquareRoot r)^2=r:=
  (exists_complex_square_root r).choose_spec

def rankOneRatioOrbitalWeight(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(H:Flavors)(r:ℂ):ℂ:=
  ((k:ℂ)^2)^((g:ℤ)-1)*∏a:Fin 4,(liftedRamond H 1 (rankOneRatioSquareRoot r) a)^(1-(g:ℤ)-n a)

theorem rank_one_physical_gauge_factor(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint 1)
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    physicalGaugeFactor k τ Y z=(k:ℂ)^2:=by
  unfold physicalGaugeFactor
  rw [original_on_solutions S,neutral_color_jacobian]
  simp [vectorWeyl,vectorEntry,Fin.prod_univ_one]

theorem liftedRamond_common_scale_rank_one(H:Flavors){p s:ℂ}(np:p≠0)(ns:s≠0)(a:Fin 4):
    liftedRamond H p (p*s) a=liftedRamond H 1 s a:=by
  unfold liftedRamond physicalHalfRatio
  have A:p/(p*s)=1/s:=by field_simp
  have D:p*s/p=s/1:=by field_simp
  rw [A,D]

theorem rank_one_label_weight_is_ratio {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}
    (ny:∀a,Y a≠0)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(H:Flavors)
    (q:RankOneActualLabel k τ Y):
    rootRepresentativeWeight g n k τ Y H (rankOneRootOfLabel q)=rankOneRatioOrbitalWeight g n k H q.1.val:=by
  obtain ⟨nr,nx,Reg,T,X⟩:=rank_one_label_nonzero hk nt ny q
  let z:=rankOneRootOfLabel q
  let p:=chosenLowerGaugeLift z 0
  let s:=rankOneRatioSquareRoot q.1.val
  have p2:p^2=q.2.val:=chosenLowerGaugeLift_square z 0
  have s2:s^2=q.1.val:=rank_one_ratio_square_root_square q.1.val
  have np:p≠0:=by intro E;rw [E,zero_pow (by decide)] at p2;exact nx p2.symm
  have ns:s≠0:=by intro E;rw [E,zero_pow (by decide)] at s2;exact nr s2.symm
  have P:∀i:Fin 1,(chosenLowerGaugeLift z i)^2=(fun _ : Fin 1=>p) i^2:=by
    intro i;rw [show i=0 from Subsingleton.elim _ _]
  have Q:∀j:Fin 1,(chosenUpperGaugeLift z j)^2=(fun _ : Fin 1=>p*s) j^2:=by
    intro j;rw [chosenUpperGaugeLift_square,mul_pow,p2,s2]
    rfl
  have E:=actual_all_genus_independent_gauge_lifts g n Bn k τ Y H z (fun _=>p) (chosenLowerGaugeLift z)
    (fun _=>p*s) (chosenUpperGaugeLift z) P Q (fun _=>np) (fun _=>mul_ne_zero np ns)
  unfold rootRepresentativeWeight
  change actualAllGenusLiftedTerm g n k τ Y H z (chosenLowerGaugeLift z) (chosenUpperGaugeLift z)=_
  rw [E]
  unfold actualAllGenusLiftedTerm rankOneRatioOrbitalWeight liftedMatterProducts
  rw [rank_one_physical_gauge_factor _ _ _ _ (rank_one_root_of_label_active hk nt ny q).1.2.2.2]
  simp only [Fin.prod_univ_one,liftedRamond_common_scale_rank_one H np ns]
  rfl

theorem rank_one_complete_original_index_ratio_sum {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(H:Flavors):
    originalActiveAllGenusIndex g n Bn 1 k τ ny B H=
      (k:ℂ)*∑r:↥(rankOneRegularRatioFinset k τ Y),rankOneRatioOrbitalWeight g n k H r.val:=by
  rw [original_active_all_genus_sum_is_quotient]
  unfold quotientActiveAllGenusIndex
  letI:Fintype (ActiveQuotientPoint 1 k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum 1 k τ Y)
  let e:=rankOneActualLabelEquivQuotient hk nt ny B
  rw [←Equiv.sum_comp e (quotientOrbitalWeight g n ny B H)]
  have E(q:RankOneActualLabel k τ Y):
      quotientOrbitalWeight g n ny B H (e q)=rankOneRatioOrbitalWeight g n k H q.1.val:=by
    have Z:coefficientMap (activeQuotientRepresentative ny B (e q)).val=coefficientMap (rankOneRootOfLabel q):=
      activeQuotientRepresentative_spec ny B (e q)
    have Eq:=rank_one_coefficient_map_injective Z
    unfold quotientOrbitalWeight
    rw [Eq]
    exact rank_one_label_weight_is_ratio hk nt ny g n Bn H q
  simp_rw [E]
  rw [Fintype.sum_sigma (fun q:RankOneActualLabel k τ Y=>rankOneRatioOrbitalWeight g n k H q.1.val)]
  have F(r:↥(rankOneRegularRatioFinset k τ Y)):
      (∑q:↥(rankOneCenterLiftFinset k Y r.val),rankOneRatioOrbitalWeight g n k H r.val)=
      (k:ℂ)*rankOneRatioOrbitalWeight g n k H r.val:=by
    rw [sum_const,card_univ,Fintype.card_coe,
      rank_one_center_fibre_cardinality hk ny ((rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property).1,
      nsmul_eq_mul]
  simp_rw [F]
  rw [mul_sum]

theorem principal_generic_rank_one_all_ratios_regular {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ)
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1){w:ℂ}(W:τ*w^k=1):regular (phaseFugacity θ) w:=by
  by_contra H
  have D:¬regularEdge (phaseFugacity θ) 1 w:=fun E=>H (by simpa using regular_homogeneous_ratio one_ne_zero E)
  obtain ⟨a,A⟩:=(all_actual_divisors (phaseFugacity θ) (phaseFugacity_nonzero θ) 1 w).mp D
  rw [mul_one,←elementary_value] at A
  rw [A] at W
  exact generic_principal_finite_order_nonresonance P I hk hr T 1
    ⟨1,by decide,le_rfl,elementaryExponent a,elementary_degree a,by simpa using W⟩

theorem principal_generic_rank_one_ratio_finset {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ)
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1):
    rankOneRegularRatioFinset k τ (phaseFugacity θ)=nthRootsFinset k τ⁻¹:=by
  have nt:τ≠0:=by intro H;rw [H,zero_pow hr.ne'] at T;exact zero_ne_one T
  unfold rankOneRegularRatioFinset
  apply filter_eq_self.mpr
  intro w W
  apply principal_generic_rank_one_all_ratios_regular P I hk hr T
  rw [(mem_nthRootsFinset hk τ⁻¹).mp W,mul_inv_cancel₀ nt]

theorem principal_generic_rank_one_exact_active_vacuum_count {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ)
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1):
    Nat.card (ActiveQuotientPoint 1 k τ (phaseFugacity θ))=k^2:=by
  have nt:τ≠0:=by intro H;rw [H,zero_pow hr.ne'] at T;exact zero_ne_one T
  rw [rank_one_active_card_eq_ratio_times_level hk nt (phaseFugacity_nonzero θ) (phaseFugacity_balanced P),
    principal_generic_rank_one_ratio_finset P I hk hr T]
  have w:=Complex.isPrimitiveRoot_exp k hk.ne'
  rw [nthRootsFinset_def,Multiset.toFinset_card_of_nodup (w.nthRoots_nodup (inv_ne_zero nt)),
    w.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ hk),pow_two]

#print axioms rank_one_active_card_eq_ratio_times_level
#print axioms rank_one_label_weight_is_ratio
#print axioms rank_one_complete_original_index_ratio_sum
#print axioms principal_generic_rank_one_exact_active_vacuum_count
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
