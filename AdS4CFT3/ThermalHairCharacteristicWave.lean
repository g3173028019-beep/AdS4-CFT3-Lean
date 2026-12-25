import AdS4CFT3.ThermalHairOrderedRealAxis

/-!
# Advanced-time characteristic dynamics, without Fourier or mode expansion

Use v=t+r*, (r*)'=1/E with E=D F, p=r²E and W=r²/E.
At fixed t the areal slope is H_r+H_v/E. The two time-curvature terms
of the static-coordinate wave operator cancel after this substitution:
  ∂r(p H_r)+2r² ∂r H_v+2r H_v=U H.
All radial derivatives in this last expression hold v fixed. The
energy stored on incoming null slices is *exactly* the static quadratic
form on H, not the energy on a constant Schwarzschild-time slice.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- Geometric transformation of the densitized static kinetic energy
current to a v=constant characteristic: J^v=J^t−J_out/E. -/
theorem qChar_energy_pullback (r E U H Hr Hv : ℝ) (n : E≠0) :
    ((r^2/E)*Hv^2+r^2*E*(Hr+Hv/E)^2+U*H^2)/2-
      (r^2*E*(Hr+Hv/E)*Hv)/E=(r^2*E*Hr^2+U*H^2)/2 := by
  field_simp [n]; ring

theorem qChar_flux_pullback (r E Hr Hv : ℝ) (n : E≠0) :
    r^2*E*(Hr+Hv/E)*Hv=r^2*E*Hr*Hv+r^2*Hv^2 := by field_simp [n]

/-- Transformation of the true potential-plus-principal part. prV is
the v derivative of p H_r, i.e. r²E H_{rv}, not a new scalar load. -/
theorem qChar_KG_pullback (r E pr HrV Hv Hvv U H : ℝ) (n : E≠0) :
    (pr+2*r*Hv+r^2*HrV+(r^2*E*HrV+r^2*Hvv)/E)-(r^2/E)*Hvv-U*H=
      pr+2*r^2*HrV+2*r*Hv-U*H := by field_simp [n]; ring

def qCharEnergyDensity (D F U : ℝ→ℝ) (H : ℝ→ℝ→ℝ) (v r : ℝ) :=
  qBFQuadraticDensity D F U (H v) r/2

def qCharOutward (D F : ℝ→ℝ) (H V : ℝ→ℝ→ℝ) (v r : ℝ) :=
  qBFRadialMomentum D F (H v) r*V v r+r^2*(V v r)^2

/-- Mixed coordinate differentiability and the advanced-time equation
are explicit. V is independently the actual v derivative; the radial
momentum is not an extra free field. -/
structure QCharacteristicWave (R : ℝ) (D F U : ℝ→ℝ) (H V : ℝ→ℝ→ℝ) : Prop where
  field : ∀ v r,R<r → HasDerivAt (fun t=>H t r) (V v r) v
  velocity : ∀ v r,R<r → DifferentiableAt ℝ (V v) r
  mixed : ∀ v r,R<r → HasDerivAt (fun t=>deriv (H t) r) (deriv (V v) r) v
  kg : ∀ v r,R<r → HasDerivAt (qBFRadialMomentum D F (H v))
    (U r*H v r-2*r^2*deriv (V v) r-2*r*V v r) r

def qCharLocalWork (D F U : ℝ→ℝ) (H V : ℝ→ℝ→ℝ) (v r : ℝ) :=
  qBFRadialMomentum D F (H v) r*deriv (V v) r+U r*H v r*V v r

theorem qChar_energy_jet {R r : ℝ} {D F U : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} (Q : QCharacteristicWave R D F U H V)
    (v : ℝ) (p : R<r) :
    HasDerivAt (fun t=>qCharEnergyDensity D F U H t r) (qCharLocalWork D F U H V v r) v := by
  apply (((((Q.mixed v r p).fun_pow 2).const_mul (qBFJacobiPrincipal D F r)).fun_add
    (((Q.field v r p).fun_pow 2).const_mul (U r))).div_const 2).congr_deriv
  unfold qCharLocalWork qBFJacobiPrincipal qBFRadialMomentum; ring

theorem qChar_flux_jet {R r : ℝ} {D F U : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} (Q : QCharacteristicWave R D F U H V)
    (v : ℝ) (p : R<r) :
    HasDerivAt (qCharOutward D F H V v) (qCharLocalWork D F U H V v r) r := by
  have b:=(Q.velocity v r p).hasDerivAt
  apply (((Q.kg v r p).fun_mul b).fun_add (((hasDerivAt_id' r).fun_pow 2).fun_mul (b.fun_pow 2))).congr_deriv
  unfold qCharLocalWork; ring

/-- Pointwise time–radial conservation with the physical signed radial
flux. This is the bulk source of the later renormalized energy balance. -/
theorem qChar_bulk_conservation {R r : ℝ} {D F U : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} (Q : QCharacteristicWave R D F U H V)
    (v : ℝ) (p : R<r) :
    deriv (fun t=>qCharEnergyDensity D F U H t r) v=deriv (qCharOutward D F H V v) r :=
  (qChar_energy_jet Q v p).deriv.trans (qChar_flux_jet Q v p).deriv.symm

#print axioms qChar_KG_pullback
#print axioms qChar_bulk_conservation
end
end AdS4CFT3.Scalar.Thermal
