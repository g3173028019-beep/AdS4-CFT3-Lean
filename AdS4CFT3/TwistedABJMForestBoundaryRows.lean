import AdS4CFT3.TwistedABJMForestPhysicalSeed
/-! # One universal physical boundary-row identity for both path orientations
The two possible chiral links are determined by the actual CS row
of each normalized lattice point, not an assumption about a
nearest-neighbor potential. The identity
 B^e q^(kp) B^(p−e) A^(−p)=1
uses only A=B q^k. It gives every left/right primary and secondary
row, including both missing end factors, for arbitrary finite length.
All nontrivial edge coefficients are nonzero and avoid 1 by the
same actual finite-rank resonance assumptions. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Complex Finset
namespace Parameters
variable {N k:ℕ}(P:Parameters N k)

theorem Apower_integer(p:ℤ):P.A^p=P.B^p*P.q^(p*(k:ℤ)):=by
  rw [←P.B_q_bridge,mul_zpow,←zpow_natCast P.q k,←zpow_mul,mul_comm (k:ℤ) p]

theorem universal_boundary_product(e p:ℤ):
    P.B^e*P.q^(p*(k:ℤ))*P.B^(p-e)*P.A^(-p)=1:=by
  rw [zpow_neg]
  have E:P.B^e*P.B^(p-e)=P.B^p:=by
    rw [←zpow_add₀ P.B_ne,show e+(p-e)=p by ring]
  calc
    _=(P.B^e*P.B^(p-e)*P.q^(p*(k:ℤ)))*(P.A^p)⁻¹:=by ring
    _=1:=by rw [E,←P.Apower_integer,mul_inv_cancel₀ (zpow_ne_zero _ P.A_ne)]

theorem normalized_low_boundary {R:ℂ}{e:ℤ}(H:R^k=P.B^e)(p:ℤ):
    (P.coordinate R p)^k*P.B^(p-e)*P.A^(-p)=1:=by
  rw [P.normalized_coordinate_power H,P.universal_boundary_product]

theorem normalized_upper_power {R:ℂ}{e:ℤ}(H:R^k=P.B^e)(p:ℤ):
    P.τ*(P.b*P.coordinate R p)^k=P.B^(e+1)*P.q^(p*(k:ℤ)):=by
  rw [mul_pow,P.normalized_coordinate_power H,zpow_add₀ P.B_ne,zpow_one]
  change P.τ*(P.b^k*(P.B^e*P.q^(p*(k:ℤ))))=P.B^e*(P.τ*P.b^k)*P.q^(p*(k:ℤ))
  ring

theorem normalized_high_boundary {R:ℂ}{e:ℤ}(H:R^k=P.B^e)(p:ℤ):
    P.τ*(P.b*P.coordinate R p)^k*P.B^(p-(e+1))*P.A^(-p)=1:=by
  rw [P.normalized_upper_power H,P.universal_boundary_product]

theorem Bpower_not_one {n:ℤ}(n0:n≠0)(H:-(N:ℤ)≤n∧n≤N):P.B^n≠1:=by
  intro E
  apply P.signed_exponent_resonance n0 H 0
  simpa only [zero_mul,zpow_zero,mul_one] using E
theorem Apower_not_one {n:ℤ}(n0:n≠0)(H:-(N:ℤ)≤n∧n≤N):P.A^n≠1:=by
  intro E
  apply P.signed_exponent_resonance n0 H n
  rw [←P.Apower_integer]
  exact E

end Parameters

namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

def primaryLeftBoundary (_D:ForestSeed P S)(c:C)(i:ℕ):ℂ:=match S.excess c with
  | .left=>P.B^((i:ℤ)-(S.halfLength c:ℤ))
  | .right=>P.A^((S.halfLength c:ℤ)-(i:ℤ))

def primaryRightBoundary (_D:ForestSeed P S)(c:C)(i:ℕ):ℂ:=match S.excess c with
  | .left=>P.A^(-(i:ℤ))
  | .right=>P.B^(i:ℤ)

include D in
theorem halfLength_le_rank(c:C):S.halfLength c≤N:=by
  have H:=S.component_lower_le_total c
  rw [D.lowerRank] at H
  cases E:S.excess c <;>simp [Shape.lowerSize,E] at H <;>omega

theorem primaryLeft_end(c:C):D.primaryLeftBoundary c (S.halfLength c)=1:=by
  cases E:S.excess c <;>simp [primaryLeftBoundary,E]
theorem primaryRight_start(c:C):D.primaryRightBoundary c 0=1:=by
  cases E:S.excess c <;>simp [primaryRightBoundary,E]

theorem primaryLeft_nonzero(c:C)(i:ℕ):D.primaryLeftBoundary c i≠0:=by
  cases E:S.excess c
  · simp only [primaryLeftBoundary,E];exact zpow_ne_zero _ P.B_ne
  · simp only [primaryLeftBoundary,E];exact zpow_ne_zero _ P.A_ne
theorem primaryRight_nonzero(c:C)(i:ℕ):D.primaryRightBoundary c i≠0:=by
  cases E:S.excess c
  · simp only [primaryRightBoundary,E];exact zpow_ne_zero _ P.A_ne
  · simp only [primaryRightBoundary,E];exact zpow_ne_zero _ P.B_ne

theorem primaryLeft_nontrivial(c:C){i:ℕ}(I:i<S.halfLength c):
    D.primaryLeftBoundary c i≠1:=by
  have L:=D.halfLength_le_rank c
  cases E:S.excess c
  · simp only [primaryLeftBoundary,E]
    exact P.Bpower_not_one (by omega) (by omega)
  · simp only [primaryLeftBoundary,E]
    exact P.Apower_not_one (by omega) (by omega)
theorem primaryRight_nontrivial(c:C){i:ℕ}(hi : 0 < i) (hm : i ≤ S.halfLength c):
    D.primaryRightBoundary c i≠1:=by
  have L:=D.halfLength_le_rank c
  cases E:S.excess c
  · simp only [primaryRightBoundary,E]
    exact P.Apower_not_one (by omega) (by omega)
  · simp only [primaryRightBoundary,E]
    exact P.Bpower_not_one (by omega) (by omega)

/-- At the left-excess primary node the lower CS equation fixes
the two chiral links of a lower root. At the other orientation
the upper equation includes τ and the same two link positions. -/
theorem left_primary_boundary_row(c:C)(E:S.excess c=.left)(i:ℕ):
    (P.coordinate (D.componentAmplitude c) (i:ℤ))^k*
      D.primaryLeftBoundary c i*D.primaryRightBoundary c i=1:=by
  have H:=D.componentAmplitude_power c
  simp only [Shape.signedExponent,E] at H
  simp only [primaryLeftBoundary,primaryRightBoundary,E]
  exact P.normalized_low_boundary H (i:ℤ)

theorem left_secondary_boundary_row(c:C)(E:S.excess c=.left)(j:ℕ):
    P.τ*(P.b*P.coordinate (D.componentAmplitude c) ((j:ℤ)+1))^k*
      D.primaryLeftBoundary c j*D.primaryRightBoundary c (j+1)=1:=by
  have H:=D.componentAmplitude_power c
  simp only [Shape.signedExponent,E] at H
  have R:=P.normalized_high_boundary H ((j:ℤ)+1)
  simp only [primaryLeftBoundary,primaryRightBoundary,E,Nat.cast_add,Nat.cast_one]
  rw [show ((j:ℤ)+1)-((S.halfLength c:ℤ)+1)=(j:ℤ)-(S.halfLength c:ℤ) by ring] at R
  exact R

theorem right_primary_boundary_row(c:C)(E:S.excess c=.right)(i:ℕ):
    P.τ*(P.b*P.coordinate (D.componentAmplitude c) ((i:ℤ)-(S.halfLength c:ℤ)))^k*
      D.primaryLeftBoundary c i*D.primaryRightBoundary c i=1:=by
  have H:=D.componentAmplitude_power c
  simp only [Shape.signedExponent,E] at H
  have R:=P.normalized_high_boundary H ((i:ℤ)-(S.halfLength c:ℤ))
  rw [show (i:ℤ)-(S.halfLength c:ℤ)-(-(S.halfLength c:ℤ)-1+1)=(i:ℤ) by ring,
      show -((i:ℤ)-(S.halfLength c:ℤ))=(S.halfLength c:ℤ)-(i:ℤ) by ring] at R
  simp only [primaryLeftBoundary,primaryRightBoundary,E]
  linear_combination R

theorem right_secondary_boundary_row(c:C)(E:S.excess c=.right)(j:ℕ):
    (P.coordinate (D.componentAmplitude c) ((j:ℤ)-(S.halfLength c:ℤ)))^k*
      D.primaryLeftBoundary c j*D.primaryRightBoundary c (j+1)=1:=by
  have H:=D.componentAmplitude_power c
  simp only [Shape.signedExponent,E] at H
  have R:=P.normalized_low_boundary H ((j:ℤ)-(S.halfLength c:ℤ))
  rw [show (j:ℤ)-(S.halfLength c:ℤ)-(-(S.halfLength c:ℤ)-1)=(j:ℤ)+1 by ring,
      show -((j:ℤ)-(S.halfLength c:ℤ))=(S.halfLength c:ℤ)-(j:ℤ) by ring] at R
  simp only [primaryLeftBoundary,primaryRightBoundary,E,Nat.cast_add,Nat.cast_one]
  linear_combination R

#print axioms left_primary_boundary_row
#print axioms right_primary_boundary_row
#print axioms right_secondary_boundary_row
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

