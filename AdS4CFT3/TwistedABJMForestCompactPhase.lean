import AdS4CFT3.TwistedABJMForestCompactFactors
/-! # Common parity phase of the full genuine compact forest handle
All finite distinct-root forest partitions with compact external
reciprocal fugacities have exactly the original (-1)^(N²) phase
times a strictly positive coefficient. It is determined by the
true determinant square, complete chiral quartets and both Weyl
squares, not assigned to the branches by a sign convention.
Other unresolved singular strata are outside this result. -/
noncomputable section
open scoped Classical Matrix Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Filter Complex Matrix

theorem forest_gram_real {C:Type*}[Fintype C](S:Shape C):
    ∃r:ℝ,r≠0∧S.signedGram.det=(r:ℂ):=by
  let M:=S.signedGram
  have E:M.map conj=M:=by
    ext e f
    change conj (M e f)=M e f
    unfold M
    rw [S.signedGram_entry]
    split_ifs <;>simp
  have H:conj M.det=M.det:=by
    change (starRingEnd ℂ) M.det=M.det
    rw [RingHom.map_det]
    change (M.map conj).det=M.det
    rw [E]
  have R:=Complex.conj_eq_iff_re.mp H
  refine ⟨M.det.re,?_,R.symm⟩
  intro Z
  apply S.signedGram_nonzero
  change M.det=0
  rw [←R,Z,ofReal_zero]

theorem unitary_forest_vector_measure_real {I:Type*}[Fintype I][DecidableEq I]
    (x:I→ℂ)(U:∀i,‖x i‖=1)(X:Function.Injective x)(N:∀i,x i≠0):
    ∃r:ℝ,r≠0∧vectorWeyl x=(r:ℂ):=by
  have E(i j:I):conj (vectorEntry x i j)=vectorEntry x j i:=by
    unfold vectorEntry
    by_cases H:j=i
    · subst j;simp
    · simp only [if_neg H,if_neg (Ne.symm H),map_sub,map_one]
      rw [←Complex.inv_eq_conj (show ‖x j/x i‖=1 by rw [norm_div,U,U,div_one]),inv_div]
  have F:conj (vectorWeyl x)=vectorWeyl x:=by
    simp only [vectorWeyl,map_prod,E]
    exact Finset.prod_comm
  have R:=Complex.conj_eq_iff_re.mp F
  refine ⟨(vectorWeyl x).re,?_,R.symm⟩
  intro Z
  apply OddChain.vector_weyl_nonzero_of_distinct x X N
  rw [←R,Z,ofReal_zero]

namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)
theorem compact_scaledDeterminant_real(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1):
    ∃r:ℝ,r≠0∧D.scaledDeterminant (0,0)=(r:ℂ):=by
  choose d hn hd using D.compact_normalPoleScore_real A B T
  obtain ⟨g,ng,eg⟩:=forest_gram_real S
  have K:(k:ℝ)≠0:=by exact_mod_cast P.level.ne'
  refine ⟨(k:ℝ)^(Fintype.card C)*(∏e:S.EdgeVertices,d e)*g,
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ K) (prod_ne_zero_iff.mpr fun e _=>hn e)) ng,?_⟩
  rw [D.scaledDeterminant_boundary,eg]
  simp only [hd,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_prod]

theorem compact_forest_boundary_phase(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1):
    ∃r:ℝ,0<r∧D.extendedForestHandle (0,0)=(-1:ℂ)^(N^2)*(r:ℂ):=by
  obtain ⟨Q,hQ,eQ⟩:=D.compact_allQuartets_positive A B T
  obtain ⟨J,hJ,eJ⟩:=D.compact_scaledDeterminant_real A B T
  obtain ⟨L,U⟩:=D.compact_actual_base_norms A B T
  obtain ⟨x,nx,ex⟩:=unitary_forest_vector_measure_real _ L D.actualLower_base_injective D.actualLower_base_nonzero
  obtain ⟨y,ny,ey⟩:=unitary_forest_vector_measure_real _ U D.actualUpper_base_injective D.actualUpper_base_nonzero
  let c:ℝ:=J^2*Q/(x*y)^2
  have cp:0<c:=div_pos (mul_pos (sq_pos_of_ne_zero hJ) hQ) (sq_pos_of_ne_zero (mul_ne_zero nx ny))
  refine ⟨c,cp,?_⟩
  unfold extendedForestHandle c
  rw [eJ,eQ,ex,ey]
  push_cast;ring

theorem genuine_compact_forest_handle(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1):
    ∃G:ℂ→Normals S.halfLength,∃w:ℝ,0<w∧D.GenuineForestGerm G∧
      Tendsto (fun t=>handleElement k P.τ (pairedMass P.a P.b t)
        (D.actualLower (t,G t)∘S.lowerColorEquiv D.lowerRank)
        (D.actualUpper (t,G t)∘S.upperColorEquiv D.upperRank))
        (𝓝[≠](0:ℂ)) (𝓝 ((-1:ℂ)^(N^2)*(w:ℂ))):=by
  obtain ⟨G,H,NZ,lim⟩:=D.actual_every_admissible_forest_has_nonzero_weight
  obtain ⟨w,wp,E⟩:=D.compact_forest_boundary_phase A B T
  rw [E] at lim
  exact ⟨G,w,wp,H,lim⟩

#print axioms compact_forest_boundary_phase
#print axioms genuine_compact_forest_handle
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

