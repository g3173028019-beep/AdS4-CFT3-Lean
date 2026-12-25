import AdS4CFT3.TwistedABJMOddChainCompactSignedFactors
import AdS4CFT3.TwistedABJMOddChainActualHandleLimit
/-! Exact compact sign of the original arbitrary odd-chain handle. -/
noncomputable section
open scoped Classical Matrix Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter Matrix
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

theorem compact_rescaled_determinant_real (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1):
    ∃r:ℝ,r≠0∧D.scaledDeterminant (0,0)=(r:ℂ):=by
  choose d hn hd using D.compact_normalPoleScore_real A B T
  obtain ⟨g,ng,eg⟩:=signed_gram_det_real m
  have K:(k:ℝ)≠0:=by exact_mod_cast D.positiveLevel.ne'
  refine ⟨(k:ℝ)^2*(∏e:ChainEdges m,d e)*g,
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ K) (prod_ne_zero_iff.mpr fun e _=>hn e)) ng,?_⟩
  rw [D.scaledDeterminant_boundary,eg]
  simp only [hd,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_prod]

theorem compact_odd_chain_boundary_phase (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1):
    ∃r:ℝ,0<r∧D.extendedOddHandle (0,0)=(-1:ℂ)^((m+1)^2)*(r:ℂ):=by
  obtain ⟨Q,qpos,hQ⟩:=D.positive_all_quartet_boundary A B T
  obtain ⟨J,nJ,hJ⟩:=D.compact_rescaled_determinant_real A B T
  obtain ⟨L,U⟩:=D.compact_seed_coordinates A B T
  obtain ⟨x,nx,hx⟩:=compact_vector_weyl_is_real _ L D.actualLow_base_nz D.lower_seed_injective
  obtain ⟨y,ny,hy⟩:=compact_vector_weyl_is_real _ U D.actualHigh_base_nz D.upper_seed_injective
  let c:ℝ:=J^2*Q/(x*y)^2
  have cp:0<c:=div_pos (mul_pos (sq_pos_of_ne_zero nJ) qpos) (sq_pos_of_ne_zero (mul_ne_zero nx ny))
  refine ⟨c,cp,?_⟩
  unfold extendedOddHandle c
  rw [hJ,hQ,hx,hy]
  push_cast
  ring

#print axioms compact_odd_chain_boundary_phase
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain
