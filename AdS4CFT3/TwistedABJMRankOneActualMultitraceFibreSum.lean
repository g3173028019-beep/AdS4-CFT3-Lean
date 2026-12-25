import AdS4CFT3.TwistedABJMRankOneUniversalOddGenusLargeLevel
import AdS4CFT3.TwistedABJMActualMultiTraceMixedSourceResponse
/-! # Exact abelian actual center-neutral Wilson multitrace fibre sum

At genuine rank one, label every active original root by
r=y/x and its k lower-center lifts x^k=M(r)⁻¹. For a
physical mixed-node multitrace of total integer winding D
and total upper-node winding b, its value is exactly
x^D r^b. When D=k m the center-independent factor is
M(r)^(-m) r^b (arbitrary positive, zero or negative m,b).
Thus the full original signed inserted index reduces to
k sum over the *actual regular* relative roots of this
factor times the genuine all-genus orbital weight, with
no integration over discarded singular roots. At D=0
all-genus insertion is exactly the relative winding r^b.
For D not divisible by k, the existing actual center
selection theorem gives exact zero. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneActiveOriginalWeylEquiv:
    ActiveOriginalPoint 1 k τ Y≃Quotient (activeWeylSetoid 1 k τ Y):=
  Equiv.ofBijective (Quotient.mk _) (by
    constructor
    · intro a b E
      apply Subtype.ext
      apply rank_one_coefficient_map_injective
      exact Quotient.exact E
    · intro o
      refine Quotient.inductionOn o ?_
      intro a
      exact ⟨a,rfl⟩)

def rankOneLabelWeylEquiv(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0):
    RankOneActualLabel k τ Y≃Quotient (activeWeylSetoid 1 k τ Y):=
  (rankOneActualLabelsEquivActiveOriginal hk nt ny).trans rankOneActiveOriginalWeylEquiv

theorem rank_one_label_Weyl_equiv_apply(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(q:RankOneActualLabel k τ Y):
    rankOneLabelWeylEquiv hk nt ny q=Quotient.mk _ (⟨rankOneRootOfLabel q,rank_one_root_of_label_active hk nt ny q⟩:ActiveOriginalPoint 1 k τ Y):=rfl

def rankOneMultitraceUpperWinding {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ):ℤ:=
  ∑i:J,if upper i then d i else 0

theorem rank_one_label_Wilson_trace(upper:Bool)(d:ℤ)(q:RankOneActualLabel k τ Y):
    actualRootWilsonTrace upper d (rankOneRootOfLabel q)=q.2.val^d*q.1.val^(if upper then d else 0):=by
  cases upper
  · simp [actualRootWilsonTrace,actualRootLowerWilson,rankOneRootOfLabel,lowerTuple,joinTuples,Fin.sum_univ_one]
  · simp [actualRootWilsonTrace,actualRootUpperWilson,rankOneRootOfLabel,upperTuple,joinTuples,Fin.sum_univ_one,mul_zpow]

theorem rank_one_constant_zpow_product {J:Type*}(s:Finset J)(x:ℂ)(nx:x≠0)(d:J→ℤ):
    (∏i∈s,x^(d i))=x^(∑i∈s,d i):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert a s na ih=>rw [prod_insert na,ih,sum_insert na,zpow_add₀ nx]

theorem rank_one_label_multitrace_total_and_upper {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(q:RankOneActualLabel k τ Y):
    actualRootMultiTraceValue upper d (rankOneRootOfLabel q)=q.2.val^(∑i:J,d i)*q.1.val^(rankOneMultitraceUpperWinding upper d):=by
  obtain ⟨nr,nx,Reg,T,X⟩:=rank_one_label_nonzero hk nt ny q
  unfold actualRootMultiTraceValue rankOneMultitraceUpperWinding
  simp_rw [rank_one_label_Wilson_trace]
  rw [prod_mul_distrib,rank_one_constant_zpow_product univ _ nx,rank_one_constant_zpow_product univ _ nr]

theorem rank_one_label_center_neutral_multitrace {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(m:ℤ)(D:∑i:J,d i=(k:ℤ)*m)(q:RankOneActualLabel k τ Y):
    actualRootMultiTraceValue upper d (rankOneRootOfLabel q)=
      (matter Y q.1.val)^(-m)*q.1.val^(rankOneMultitraceUpperWinding upper d):=by
  obtain ⟨nr,nx,Reg,T,X⟩:=rank_one_label_nonzero hk nt ny q
  rw [rank_one_label_multitrace_total_and_upper upper d hk nt ny q,D,zpow_mul,zpow_natCast,X,inv_zpow,zpow_neg]

theorem rank_one_complete_center_neutral_multitrace_fibre_sum {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(m:ℤ)(D:∑i:J,d i=(k:ℤ)*m)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(H:Flavors):
    actualAllGenusInsertedIndex (N:=1) g n Bn ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*∑r:↥(rankOneRegularRatioFinset k τ Y),(matter Y r.val)^(-m)*
        r.val^(rankOneMultitraceUpperWinding upper d)*rankOneRatioOrbitalWeight g n k H r.val:=by
  let XX:=Quotient (activeWeylSetoid 1 k τ Y)
  letI:Fintype XX:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum 1 k τ ny B)
  let e:=rankOneLabelWeylEquiv hk nt ny
  unfold actualAllGenusInsertedIndex
  change (∑o:XX,actualOrbitalMultiTrace upper d o*physicalWeylOrbitalWeight g n Bn ny B H o)=_
  rw [←Equiv.sum_comp e (fun o=>actualOrbitalMultiTrace upper d o*physicalWeylOrbitalWeight g n Bn ny B H o)]
  let F(r:ℂ):ℂ:=(matter Y r)^(-m)*r^(rankOneMultitraceUpperWinding upper d)*rankOneRatioOrbitalWeight g n k H r
  have E(q:RankOneActualLabel k τ Y):actualOrbitalMultiTrace upper d (e q)*physicalWeylOrbitalWeight g n Bn ny B H (e q)=F q.1.val:=by
    change actualOrbitalMultiTrace upper d (rankOneLabelWeylEquiv hk nt ny q)*
      physicalWeylOrbitalWeight g n Bn ny B H (rankOneLabelWeylEquiv hk nt ny q)=_
    rw [rank_one_label_Weyl_equiv_apply,actual_orbital_multiTrace_eq_root,rank_one_label_center_neutral_multitrace upper d hk nt ny m D]
    change _*rootRepresentativeWeight g n k τ Y H (rankOneRootOfLabel q)=_
    rw [rank_one_label_weight_is_ratio hk nt ny g n Bn H q]
  simp_rw [E]
  rw [Fintype.sum_sigma (fun q:RankOneActualLabel k τ Y=>F q.1.val)]
  have Q(r:↥(rankOneRegularRatioFinset k τ Y)):(∑q:↥(rankOneCenterLiftFinset k Y r.val),F r.val)=(k:ℂ)*F r.val:=by
    rw [sum_const,card_univ,Fintype.card_coe,
      rank_one_center_fibre_cardinality hk ny ((rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property).1,nsmul_eq_mul]
  simp_rw [Q,←mul_sum]
  rfl

theorem rank_one_complete_total_zero_multitrace_fibre_sum {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(D:∑i:J,d i=0)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(H:Flavors):
    actualAllGenusInsertedIndex (N:=1) g n Bn ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*∑r:↥(rankOneRegularRatioFinset k τ Y),r.val^(rankOneMultitraceUpperWinding upper d)*rankOneRatioOrbitalWeight g n k H r.val:=by
  have E:∑i:J,d i=(k:ℤ)*(0:ℤ):=by rw [D,mul_zero]
  rw [rank_one_complete_center_neutral_multitrace_fibre_sum upper d hk nt ny B 0 E]
  simp

#print axioms rank_one_label_center_neutral_multitrace
#print axioms rank_one_complete_center_neutral_multitrace_fibre_sum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
