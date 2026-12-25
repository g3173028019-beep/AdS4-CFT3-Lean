import AdS4CFT3.TwistedABJMRankThreePureWeylRatioReduction
/-! # True matter-regular rank-three repeated-upper ratio equations

For an upper repeated root ζ and remaining upper root ζt,
let r_i=ξ_i/ζ be the genuine lower ratios. The original
inverse-argument matter factors M(1/r_i),M(t/r_i) and
negative upper logarithmic derivative sign are retained.
The global Cartan product fixes τ^3 t^k=(∏r_i)^k; eliminating
ζ yields the precise lower rows and upper residual singleton
row. Thus pure-Weyl rank-three boundaries at either node
have an exact normalized finite system. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def rankThreeInverseMatterProduct(Y:Flavors)(r:Fin 3→ℂ):ℂ:=∏i:Fin 3,matter Y ((r i)⁻¹)

structure RankThreeRepeatedUpperReduced(Y:Flavors)(k:ℕ)(τ t:ℂ)(r:Fin 3→ℂ):Prop where
  tNonzero:t≠0
  rNonzero:∀i,r i≠0
  firstRegular:∀i,regular Y ((r i)⁻¹)
  secondRegular:∀i,regular Y (t/r i)
  cartan:τ^3*t^k=(∏i:Fin 3,r i)^k
  derivative:(k:ℂ)=-∑i:Fin 3,tangentEdge Y ((r i)⁻¹)
  upperSingleton:t^k*(∏i:Fin 3,matter Y (t/r i))=rankThreeInverseMatterProduct Y r
  lowerRows:∀i,(r i)^k*((matter Y ((r i)⁻¹))^2*matter Y (t/r i))=τ*rankThreeInverseMatterProduct Y r

theorem actual_rank_three_repeated_upper_reduced
    {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(nt:τ≠0)
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j h:Fin 3}(ne:i≠j)(eq:upperTuple z i=upperTuple z j)
    (H:(univ\{i,j}:Finset (Fin 3))={h}):
    RankThreeRepeatedUpperReduced Y k τ (upperTuple z h/upperTuple z i)
      (fun v=>lowerTuple z v/upperTuple z i):=by
  let x:=lowerTuple z
  let y:=upperTuple z
  let a:=y i
  let t:=y h/a
  let r:=fun v:Fin 3=>x v/a
  let M:=rankThreeInverseMatterProduct Y r
  change y i=y j at eq
  have na:a≠0:=R.2.1 i
  have tne:t≠0:=div_ne_zero (R.2.1 h) na
  have nr:∀v,r v≠0:=fun v=>div_ne_zero (R.1 v) na
  have X:y h=a*t:=by unfold t;field_simp [na]
  have Yv(v:Fin 3):x v=a*r v:=by unfold r;field_simp [na]
  have rat1(v:Fin 3):y i/x v=(r v)⁻¹:=by simp [r,a,inv_div]
  have rat(v:Fin 3):y h/x v=t/r v:=by unfold t r;field_simp [na,R.1 v]
  have Areg:∀v,regular Y ((r v)⁻¹):=fun v=>by rw [←rat1];exact R.2.2 v i
  have Breg:∀v,regular Y (t/r v):=fun v=>by rw [←rat];exact R.2.2 v h
  have S:=zero_quotient_recovers_original ny B z R Q
  have high:τ*a^k*M=1:=by
    have T:=S.2 i
    unfold highRow at T
    change τ*(a^k*(∏v:Fin 3,matter Y (y i/x v)))=1 at T
    simp_rw [rat1] at T
    simpa only [mul_assoc,M,rankThreeInverseMatterProduct] using T
  have C:=physical_cluster_det_conservation S univ univ
  have Det:(∏v:Fin 3,x v)^k=τ^3*(∏v:Fin 3,y v)^k:=by
    simpa [outsideLower,outsideUpper,prod_pow,Fintype.card_fin] using C
  rw [rank_three_product_split y ne H,←eq,X] at Det
  have PY:(∏v:Fin 3,x v)=a^3*(∏v:Fin 3,r v):=by
    rw [show (∏v:Fin 3,x v)=∏v:Fin 3,a*r v from prod_congr rfl (fun v _=>Yv v)]
    simp [prod_mul_distrib,Fintype.card_fin]
  have Qd:τ^3*t^k=(∏v:Fin 3,r v)^k:=by
    rw [PY] at Det
    change (a^3*(∏v:Fin 3,r v))^k=τ^3*(a*a*(a*t))^k at Det
    rw [show a*a*(a*t)=a^3*t by ring,mul_pow,mul_pow] at Det
    apply mul_left_cancel₀ (pow_ne_zero k (pow_ne_zero 3 na))
    linear_combination -Det
  have Der:=upper_repeated_root_true_log_condition ny B z R Q ne eq
  change (k:ℂ)=-∑v:Fin 3,tangentEdge Y (y i/x v) at Der
  simp_rw [rat1] at Der
  refine ⟨tne,nr,Areg,Breg,Qd,Der,?_,?_⟩
  · have U:=S.2 h
    unfold highRow at U
    change τ*((y h)^k*(∏v:Fin 3,matter Y (y h/x v)))=1 at U
    simp_rw [rat] at U
    rw [X,mul_pow] at U
    apply mul_left_cancel₀ (mul_ne_zero nt (pow_ne_zero k na))
    calc
      _=τ*((a^k*t^k)*(∏v:Fin 3,matter Y (t/r v))):=by ring
      _=1:=U
      _=τ*a^k*M:=high.symm
  · intro v
    have U:=S.1 v
    unfold lowRow at U
    change (x v)^k*(∏m:Fin 3,matter Y (y m/x v))=1 at U
    rw [rank_three_product_split _ ne H,←eq,rat1 v,rat v,Yv v,mul_pow] at U
    apply mul_left_cancel₀ (pow_ne_zero k na)
    calc
      _=(a^k*(r v)^k)*(matter Y ((r v)⁻¹)*matter Y ((r v)⁻¹)*matter Y (t/r v)):=by ring
      _=1:=U
      _=a^k*(τ*M):=by rw [←high];ring

theorem actual_rank_three_pureWeyl_upper_has_reduced_root
    {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(nt:τ≠0)
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    (D:¬Function.Injective (upperTuple z)):
    ∃t:ℂ,∃r:Fin 3→ℂ,RankThreeRepeatedUpperReduced Y k τ t r:=by
  unfold Function.Injective at D
  push_neg at D
  obtain ⟨i,j,eq,ne⟩:=D
  obtain ⟨h,H⟩:=rank_three_pair_complement_singleton ne
  exact ⟨_,_,actual_rank_three_repeated_upper_reduced ny B nt z R Q ne eq H⟩

#print axioms actual_rank_three_repeated_upper_reduced
#print axioms actual_rank_three_pureWeyl_upper_has_reduced_root
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

