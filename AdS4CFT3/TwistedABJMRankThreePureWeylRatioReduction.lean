import AdS4CFT3.TwistedABJMRepeatedRootLogConditions
import AdS4CFT3.TwistedABJMRankThreeSquareExterior
/-! # True matter-regular rank-three repeated-lower reduced equations

For a rank-three regular symmetric quotient zero with a
repeated lower root ζ, use the other lower coordinate ζt
and the three exact upper ratios r_j=η_j/ζ. The common
scale cancels from the original Cartan and rational rows.
The repeated-root derivative contributes the necessary
logarithmic slope sum equal to k. This produces a concrete
finite algebraic reduction of pure Weyl boundaries, not
just a count of variables or a claim that repeated roots
can actually be lifted to distinct regular vacua. All
matter regularity and the discrete level branch are kept. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def rankThreeRatioMatterProduct(Y:Flavors)(r:Fin 3→ℂ):ℂ:=∏j:Fin 3,matter Y (r j)

structure RankThreeRepeatedLowerReduced(Y:Flavors)(k:ℕ)(τ t:ℂ)(r:Fin 3→ℂ):Prop where
  tNonzero:t≠0
  rNonzero:∀j,r j≠0
  firstRegular:∀j,regular Y (r j)
  secondRegular:∀j,regular Y (r j/t)
  cartan:t^k=τ^3*(∏j:Fin 3,r j)^k
  derivative:(k:ℂ)=∑j:Fin 3,tangentEdge Y (r j)
  lowerSingleton:t^k*(∏j:Fin 3,matter Y (r j/t))=rankThreeRatioMatterProduct Y r
  upperRows:∀j,τ*(r j)^k*((matter Y (r j))^2*matter Y (r j/t))=rankThreeRatioMatterProduct Y r

theorem actual_rank_three_repeated_lower_reduced
    {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j h:Fin 3}(ne:i≠j)(eq:lowerTuple z i=lowerTuple z j)
    (H:(univ\{i,j}:Finset (Fin 3))={h}):
    RankThreeRepeatedLowerReduced Y k τ (lowerTuple z h/lowerTuple z i)
      (fun v=>upperTuple z v/lowerTuple z i):=by
  let x:=lowerTuple z
  let y:=upperTuple z
  let a:=x i
  let t:=x h/a
  let r:=fun v:Fin 3=>y v/a
  let M:=rankThreeRatioMatterProduct Y r
  change x i=x j at eq
  have na:a≠0:=R.1 i
  have nt:t≠0:=div_ne_zero (R.1 h) na
  have nr:∀v,r v≠0:=fun v=>div_ne_zero (R.2.1 v) na
  have X:x h=a*t:=by unfold t;field_simp [na]
  have Yv(v:Fin 3):y v=a*r v:=by unfold r;field_simp [na]
  have rat(v:Fin 3):y v/x h=r v/t:=by
    unfold t r;field_simp [na,R.1 h]
  have Areg:∀v,regular Y (r v):=R.2.2 i
  have Breg:∀v,regular Y (r v/t):=by
    intro v;rw [←rat];exact R.2.2 h v
  have S:=zero_quotient_recovers_original ny B z R Q
  have low:a^k*M=1:=S.1 i
  have C:=physical_cluster_det_conservation S univ univ
  have Det:(∏v:Fin 3,x v)^k=τ^3*(∏v:Fin 3,y v)^k:=by
    simpa [outsideLower,outsideUpper,prod_pow,Fintype.card_fin] using C
  rw [rank_three_product_split x ne H,←eq,X] at Det
  have PY:(∏v:Fin 3,y v)=a^3*(∏v:Fin 3,r v):=by
    rw [show (∏v:Fin 3,y v)=∏v:Fin 3,a*r v from prod_congr rfl (fun v _=>Yv v)]
    simp [prod_mul_distrib,prod_const,Fintype.card_fin]
  have Qd:t^k=τ^3*(∏v:Fin 3,r v)^k:=by
    rw [PY] at Det
    change (a*a*(a*t))^k=τ^3*(a^3*(∏v:Fin 3,r v))^k at Det
    rw [show a*a*(a*t)=a^3*t by ring,mul_pow,mul_pow] at Det
    apply mul_left_cancel₀ (pow_ne_zero k (pow_ne_zero 3 na))
    linear_combination Det
  refine ⟨nt,nr,Areg,Breg,Qd,lower_repeated_root_true_log_condition ny B z R Q ne eq,?_,?_⟩
  · have U:=S.1 h
    unfold lowRow at U
    change (x h)^k*(∏v:Fin 3,matter Y (y v/x h))=1 at U
    simp_rw [rat] at U
    rw [X,mul_pow] at U
    apply mul_left_cancel₀ (pow_ne_zero k na)
    rw [←mul_assoc,U,low]
  · intro v
    have U:=S.2 v
    unfold highRow at U
    change τ*((y v)^k*(∏m:Fin 3,matter Y (y v/x m)))=1 at U
    rw [rank_three_product_split _ ne H,←eq,rat v] at U
    change τ*((y v)^k*(matter Y (r v)*matter Y (r v)*matter Y (r v/t)))=1 at U
    rw [Yv v,mul_pow] at U
    apply mul_left_cancel₀ (pow_ne_zero k na)
    calc
      _=τ*((a^k*(r v)^k)*(matter Y (r v)*matter Y (r v)*matter Y (r v/t))):=by ring
      _=1:=U
      _=a^k*M:=low.symm

theorem actual_rank_three_pureWeyl_lower_has_reduced_root
    {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    (D:¬Function.Injective (lowerTuple z)):
    ∃t:ℂ,∃r:Fin 3→ℂ,RankThreeRepeatedLowerReduced Y k τ t r:=by
  unfold Function.Injective at D
  push_neg at D
  obtain ⟨i,j,eq,ne⟩:=D
  obtain ⟨h,H⟩:=rank_three_pair_complement_singleton ne
  exact ⟨_,_,actual_rank_three_repeated_lower_reduced ny B z R Q ne eq H⟩

#print axioms actual_rank_three_repeated_lower_reduced
#print axioms actual_rank_three_pureWeyl_lower_has_reduced_root
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
