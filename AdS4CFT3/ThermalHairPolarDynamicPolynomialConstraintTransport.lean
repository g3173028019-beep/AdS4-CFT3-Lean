import AdS4CFT3.ThermalHairPolarExteriorPolynomial
import AdS4CFT3.ThermalHairPolarDynamicConstraintPropagation

/-!
# Exact propagation of the physical constraint along the old polynomial ray

The archived ultraviolet Cauchy ray evolves by replacing
the mixed slope with the Hamiltonian slope. Unlike the
divided dynamical formulation, its coefficients are
entire in frequency. Its shift away from the original
five rows is exactly a rank-one multiple of the diagonal
Einstein residual: −D/Z times (2,0,1,0,0). Thus it also
preserves the true Hamiltonian constraint with a modified
homogeneous residual rate. This gives a direct short
connection from the real analytic horizon center to the
actual UV Cauchy ray, rather than importing a second
full independent construction of the physical fields.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

def polynomialConstraintRate (r d s Z p b γ l z:ℂ):ℂ:=
  let c:=diagonalCovector r d s Z p b γ l z
  constraintRate r s Z p γ-(2*c 0+c 2)/Z

theorem polynomial_velocity_residual_rank_one {Z:ℂ} (Zn:Z≠0)
    (r d s p b M γ l z:ℂ) (u:Cell):
    polynomialVelocity r d s Z p b M γ l z u =
      velocity r d s Z p b M γ l z u -
        (diagonal r d s Z p b γ l z u/Z) • (pack 2 0 1 0 0):=by
  funext i
  fin_cases i <;> dsimp [polynomialVelocity,velocity,diagonal,pack]
  all_goals field_simp [Zn] <;> ring

theorem dot_sub_smul_axis (c w:Cell) (a:ℂ):
    dot c (w-a • (pack 2 0 1 0 0))=dot c w-(2*c 0+c 2)*a:=by
  dsimp [dot,pack]
  ring

theorem polynomial_constraint_tangent {r s Z z:ℂ}
    (rn:r≠0) (sn:s≠0) (Zn:Z≠0) (zn:z≠0)
    (d p b M γ l:ℂ) (u:Cell):
    dot (covectorDirection r d s Z p b M γ l z) u+
      dot (diagonalCovector r d s Z p b γ l z)
        (polynomialVelocity r d s Z p b M γ l z u)=
      polynomialConstraintRate r d s Z p b γ l z*diagonal r d s Z p b γ l z u:=by
  let c:=diagonalCovector r d s Z p b γ l z
  let R:=diagonal r d s Z p b γ l z u
  have H:=constraint_tangent_identity rn sn zn d Z p b M γ l u
  have E:=polynomial_velocity_residual_rank_one Zn r d s p b M γ l z u
  rw [E,dot_sub_smul_axis]
  rw [←add_sub_assoc,H]
  unfold polynomialConstraintRate
  ring

theorem actual_polynomial_constraint_residual_jet {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ l z:ℂ}
    (G:ConstraintGeometry R d s Z p b M γ)
    (zn:z≠0) {u:ℝ→Cell} {r:ℝ} (hr:R<r) (Zn:Z r≠0)
    (wave:HasDerivAt u (polynomialVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ l z (u r)) r):
    HasDerivAt (fun t:ℝ=>diagonal t (d t) (s t) (Z t) (p t) (b t) γ l z (u t))
      (polynomialConstraintRate r (d r) (s r) (Z r) (p r) (b r) γ l z*
         diagonal r (d r) (s r) (Z r) (p r) (b r) γ l z (u r)) r:=by
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
  have sn:=G.nonzeroSpeed r hr
  have J:=dot_jet (covector_jet (lam:=l) G (z:=z) zn hr) (hasDerivAt_pi.mp wave)
  have I:=J.congr_deriv (polynomial_constraint_tangent rn sn Zn zn (d r) (p r) (b r) (M r) γ l (u r))
  apply I.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact residual_covector_exact (Complex.ofReal_ne_zero.mpr (G.radius.trans ht).ne')
    (G.nonzeroSpeed t ht) zn (d t) (Z t) (p t) (b t) γ l (u t)

#print axioms actual_polynomial_constraint_residual_jet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
