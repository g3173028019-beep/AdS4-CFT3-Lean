import AdS4CFT3.ScalarDictionary
import AdS4CFT3.ScalarEnergy

/-! Logarithmic boundary modes at the BF endpoint, and their radial flux. -/
namespace AdS4CFT3.Scalar
open Filter
open scoped Topology
noncomputable section

private theorem half_shift {z : ℝ} (hz : 0 < z) (a : ℝ) :
    z ^ (a+1) = z * z^a := by
  rw [Real.rpow_add hz, Real.rpow_one, mul_comm]

/-- In s=log z coordinates the physical KG equation for any boundary momentum
is a one-dimensional Schrodinger equation with exponential potential. -/
theorem radialKG_bfLift (μ q : ℝ) {w : ℝ → ℝ}
    (hw : Differentiable ℝ w) (hdu : Differentiable ℝ (deriv w)) {z : ℝ} (hz : 0 < z) :
    radialKG μ q (bfLift w) z = z^(3/2 : ℝ) *
      (deriv (deriv w) (Real.log z) - (μ+9/4+z^2*q^2)*w (Real.log z)) := by
  let A := fun s : ℝ => (3/2)*w s+deriv w s
  have hA (s : ℝ) : HasDerivAt A ((3/2)*deriv w s + deriv (deriv w) s) s :=
    ((hw s).hasDerivAt.const_mul (3/2 : ℝ)).add (hdu s).hasDerivAt
  have heq : deriv (bfLift w) =ᶠ[𝓝 z] fun x : ℝ => x^(1/2 : ℝ)*A (Real.log x) := by
    filter_upwards [lt_mem_nhds hz] with x hx using bfLift_deriv hw hx
  have hhi := (Real.hasDerivAt_rpow_const (p := (1/2 : ℝ)) (Or.inl hz.ne')).mul
      ((hA (Real.log z)).comp z (Real.hasDerivAt_log hz.ne'))
  have hsmall : z^(1/2 : ℝ) = z*z^(-(1/2) : ℝ) := by
    convert half_shift hz (-(1/2) : ℝ) using 2; norm_num
  have hbig : z^(3/2 : ℝ) = z*z^(1/2 : ℝ) := by
    convert half_shift hz (1/2 : ℝ) using 2; norm_num
  have hh : deriv (deriv (bfLift w)) z =
      z ^ (-(1/2):ℝ) * ((1/2)*A (Real.log z) +
        ((3/2)*deriv w (Real.log z)+deriv (deriv w) (Real.log z))) := by
    rw [heq.deriv_eq]
    calc
      _ = (1/2)*z^((1/2 : ℝ)-1)*A (Real.log z) +
          z^(1/2 : ℝ)*(((3/2)*deriv w (Real.log z)+deriv (deriv w) (Real.log z))*z⁻¹) :=
        hhi.deriv
      _ = _ := by
        rw [show (1/2 : ℝ)-1 = -(1/2) by norm_num, hsmall]
        field_simp
  unfold radialKG
  rw [hh, bfLift_deriv hw hz, bfLift, hbig, hsmall]
  dsimp [A]
  ring

/-- Complete classification of all C² log-profiles at zero momentum and
m²L²=−9/4. The slope of the log branch is an independent integration
constant; a repeated root is not two distinct powers. -/
theorem critical_profiles_classified {w : ℝ → ℝ}
    (hw : Differentiable ℝ w) (hdu : Differentiable ℝ (deriv w))
    (hkg : ∀ z : ℝ, 0 < z → radialKG (-(9/4)) 0 (bfLift w) z = 0) :
    ∀ z : ℝ, 0 < z → bfLift w z =
      z^(3/2 : ℝ)*(w 0 + deriv w 0 * Real.log z) := by
  have hdd (s : ℝ) : deriv (deriv w) s = 0 := by
    have H := hkg (Real.exp s) (Real.exp_pos s)
    rw [radialKG_bfLift _ _ hw hdu (Real.exp_pos s), Real.log_exp] at H
    simpa [(Real.rpow_pos_of_pos (Real.exp_pos s) (3/2 : ℝ)).ne'] using H
  have hdc (s : ℝ) := is_const_of_deriv_eq_zero hdu hdd s 0
  let v := fun t : ℝ => w t-deriv w 0*t
  have hv (t : ℝ) : HasDerivAt v 0 t := by
    apply ((hw t).hasDerivAt.sub ((hasDerivAt_id t).const_mul (deriv w 0))).congr_deriv
    rw [hdc t, mul_one, sub_self]
  have hvc (s : ℝ) := is_const_of_deriv_eq_zero (fun t => (hv t).differentiableAt)
    (fun t => (hv t).deriv) s 0
  intro z _
  have hvz := hvc (Real.log z)
  change w (Real.log z)-deriv w 0*Real.log z = w 0-deriv w 0*0 at hvz
  unfold bfLift
  congr 1
  linarith

private theorem aff_hasDerivAt (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a+b*s) b t := by
  apply ((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).congr_deriv
  ring

/-- Conversely every linear combination of z^(3/2) and z^(3/2) log z is a
solution on the Poincaré half-line at exactly the BF threshold. -/
theorem critical_two_branches_solve (a b : ℝ) {z : ℝ} (hz : 0 < z) :
    radialKG (-(9/4)) 0 (bfLift (fun s => a+b*s)) z = 0 := by
  let w := fun s : ℝ => a+b*s
  have hw : Differentiable ℝ w := fun t => (aff_hasDerivAt a b t).differentiableAt
  have hd : deriv w = fun _ => b := funext (fun t => (aff_hasDerivAt a b t).deriv)
  have hdu : Differentiable ℝ (deriv w) := by rw [hd]; exact differentiable_const b
  change radialKG (-(9/4)) 0 (bfLift w) z = 0
  rw [radialKG_bfLift _ _ hw hdu hz, hd]
  simp

/-- Scalar radial Green flux (symplectic boundary form) with outward
orientation unspecified; the sign used is f*g'−f'*g. -/
def wronskianFlux (f g : ℝ → ℝ) (z : ℝ) : ℝ :=
  (f z * deriv g z - deriv f z*g z)/z^2

/-- The density z^(−2) exactly cancels after the BF rescaling, leaving
the ordinary Wronskian in log depth. -/
theorem wronskianFlux_bfLift {u v : ℝ → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    {z : ℝ} (hz : 0 < z) :
    wronskianFlux (bfLift u) (bfLift v) z =
      u (Real.log z)*deriv v (Real.log z) - deriv u (Real.log z)*v (Real.log z) := by
  have hp : z^(3/2 : ℝ) * z^(1/2 : ℝ) = z^2 := by
    rw [← Real.rpow_add hz]; norm_num
  unfold wronskianFlux
  rw [bfLift_deriv hv hz, bfLift_deriv hu hz, bfLift, bfLift]
  apply (div_eq_iff (pow_ne_zero 2 hz.ne')).2
  rw [← hp]
  ring

/-- Even at coincident dimensions the logarithmic branch has a nondegenerate
source/response pairing. In particular a common Robin relation b=κa kills
the flux, while merely declaring both powers equal erases physical data. -/
theorem critical_flux (a b c d : ℝ) {z : ℝ} (hz : 0 < z) :
    wronskianFlux (bfLift (fun s => a+b*s)) (bfLift (fun s => c+d*s)) z =
      a*d-b*c := by
  rw [wronskianFlux_bfLift (fun s => (aff_hasDerivAt a b s).differentiableAt)
      (fun s => (aff_hasDerivAt c d s).differentiableAt) hz,
    (aff_hasDerivAt c d _).deriv, (aff_hasDerivAt a b _).deriv]
  ring

#print axioms radialKG_bfLift
#print axioms critical_profiles_classified
#print axioms critical_two_branches_solve
#print axioms critical_flux
end
end AdS4CFT3.Scalar
