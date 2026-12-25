import AdS4CFT3.TwistedABJMStarFiniteHandleLimit
import AdS4CFT3.TwistedABJMStarGenericData
/-! # Generic nonzero star handle coefficient at every positive level
The residue-like finite limit of this collateral Bethe branch is not
an accident of the level-one fixture. The two normal score constants,
the two chiral quadratic coefficients and the remaining regular
quartets are nonzero away from the explicit seed divisors. Thus a
finite *nonzero* contribution survives although the endpoint itself
is excluded from the regular reciprocal-flavor sum. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter Matrix
namespace CollisionData
variable {k:ℕ}(D:CollisionData k)

theorem star_boundary_determinant:
    D.rescaledDet (0,0)=(k:ℂ)^2*((D.nA 0)^2/(1+D.nA 0))*((D.nB 0)^2/(1-D.nB 0)):=by
  obtain ⟨NA,NB,A,B⟩:=D.initial_normal_scales
  unfold rescaledDet
  rw [first_score_boundary D.na A,second_score_boundary D.nb B]
  ring

theorem boundary_determinant_nonzero:D.rescaledDet (0,0)≠0:=by
  obtain ⟨NA,NB,A,B⟩:=D.initial_normal_scales
  rw [D.star_boundary_determinant]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast D.pos.ne'))
    (div_ne_zero (pow_ne_zero _ NA) A)) (div_ne_zero (pow_ne_zero _ NB) B)

theorem reciprocal_quartet_nonzero_at_regular_ratio {a b r:ℂ}(na:a≠0)(nb:b≠0)(nr:r≠0)
    (A:r≠a)(B:r≠b):relativeChiral a b 0 r≠0:=by
  have C:1-a⁻¹*r≠0:=by
    intro e;apply A;apply mul_left_cancel₀ (inv_ne_zero na)
    exact (sub_eq_zero.mp e).symm.trans (inv_mul_cancel₀ na).symm
  have E:1-b⁻¹*r≠0:=by
    intro e;apply B;apply mul_left_cancel₀ (inv_ne_zero nb)
    exact (sub_eq_zero.mp e).symm.trans (inv_mul_cancel₀ nb).symm
  unfold relativeChiral
  simp only [neg_zero,Complex.exp_zero,mul_one]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr A) (sub_ne_zero.mpr B)) C) E)
    (pow_ne_zero _ nr)

theorem star_boundary_chirals:
    D.rescaledChirals (0,0)=
      ((D.a-D.b)^2*(1+D.nA 0)/(D.a*D.b*(D.nA 0)^2))*
      relativeChiral D.a D.b 0 (D.sA (0,0))*
      ((D.a-D.b)^2*(1-D.nB 0)/(D.a*D.b*(D.nB 0)^2))*
      relativeChiral D.a D.b 0 (D.sB (0,0)):=by
  obtain ⟨NA,NB,A,B⟩:=D.initial_normal_scales
  unfold rescaledChirals
  rw [first_chiral_boundary_coefficient D.na D.nb NA,second_chiral_boundary_coefficient D.na D.nb NB]

theorem boundary_chirals_nonzero:D.rescaledChirals (0,0)≠0:=by
  obtain ⟨NA,NB,A,B⟩:=D.initial_normal_scales
  rw [D.star_boundary_chirals]
  have DA:(D.a-D.b)^2*(1+D.nA 0)/(D.a*D.b*(D.nA 0)^2)≠0:=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr D.distinct)) A)
      (mul_ne_zero (mul_ne_zero D.na D.nb) (pow_ne_zero _ NA))
  have DB:(D.a-D.b)^2*(1-D.nB 0)/(D.a*D.b*(D.nB 0)^2)≠0:=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr D.distinct)) B)
      (mul_ne_zero (mul_ne_zero D.na D.nb) (pow_ne_zero _ NB))
  have RA:relativeChiral D.a D.b 0 (D.sA (0,0))≠0:=reciprocal_quartet_nonzero_at_regular_ratio D.na D.nb
    (by simpa only [sA_zero] using div_ne_zero (mul_ne_zero D.nz D.na) D.ny)
    (by simpa only [sA_zero] using D.specAa) (by simpa only [sA_zero] using D.specAb)
  have RB:relativeChiral D.a D.b 0 (D.sB (0,0))≠0:=reciprocal_quartet_nonzero_at_regular_ratio D.na D.nb
    (by simpa only [sB_zero] using div_ne_zero (mul_ne_zero D.nz D.nb) D.ny)
    (by simpa only [sB_zero] using D.specBa) (by simpa only [sB_zero] using D.specBb)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero DA RA) DB) RB

theorem exact_nonzero_handle_boundary_coefficient:D.extendedHandle (0,0)≠0:=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ D.boundary_determinant_nonzero) D.boundary_chirals_nonzero)
    (pow_ne_zero _ D.initial_weyl_nonzero)

theorem every_admissible_star_has_surviving_orbital_weight:
    ∃G:ℂ→NormalSpace,D.PhysicalResolvedGerm G ∧
      D.extendedHandle (0,0)≠0 ∧
      Tendsto (fun t=>handleElement k D.τ (pairedMass D.a D.b t)
        (D.physicalLow (t,G t)) (D.physicalHigh (t,G t)))
        (𝓝[≠](0:ℂ)) (𝓝 (D.extendedHandle (0,0))):=by
  obtain ⟨G,H⟩:=D.actual_resolved_physical_germ_exists
  exact ⟨G,H,D.exact_nonzero_handle_boundary_coefficient,D.actual_orbital_handle_limit H⟩

#print axioms every_admissible_star_has_surviving_orbital_weight
end CollisionData
end AdS4CFT3.Twisted.CyclicSector.Star

