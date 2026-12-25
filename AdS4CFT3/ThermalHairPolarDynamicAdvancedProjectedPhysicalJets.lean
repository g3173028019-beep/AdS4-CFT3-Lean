import AdS4CFT3.ThermalHairPolarDynamicRegularizedAdvancedCenterRows
import AdS4CFT3.ThermalHairPolarDynamicProjectedConstraintClosure

/-!
# Direct true advanced differential rows give actual stationary projected jets

Restoring the physical optical phase and radial KG
momentum transforms the four advanced area/matter,
shift and scalar-normal jets into the four physical
projected stationary derivatives. This is formulated
directly in the original coordinates and evaluated
Einstein constraint rather than using a separate Abel
or canonical shooting normalization.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex
open scoped Topology

theorem physical_advanced_projected_jets {r:ℝ} {s h:ℝ→ℂ} {a:ℝ→Advanced}
    {d Z p b M γ l z s' dl dy dv:ℂ}
    (rn:(r:ℂ)≠0) (sn:s r≠0) (zn:z≠0)
    (sj:HasDerivAt s s' r) (hj:HasDerivAt h (z/s r*h r) r)
    (back:Z=s'+s r*dl)
    (c:HasDerivAt (fun t=>(a t).size) (a r).volumeJet r)
    (v:HasDerivAt (fun t=>(a t).matter) (a r).normal r)
    (y:HasDerivAt (fun t=>(a t).shift) dy r)
    (n:HasDerivAt (fun t=>(a t).normal) dv r)
    (shift:s r*dy+(2*s'+s r*dl+2*z)*(a r).shift=
      -2*(a r).volumeJet-4*γ*p*(a r).matter)
    (normal:(r:ℂ)^2*s r*dv+(2*(r:ℂ)*s r+(r:ℂ)^2*s'+2*z*(r:ℂ)^2)*(a r).normal=
      (d*(l+(r:ℂ)^2*M)+4*γ*(r:ℂ)^2*s r*p^2-2*z*r)*(a r).matter-
        (r:ℂ)^2*(p*Z-d*b)/s r*(a r).lapse)
    (mixed:advancedMixedResidual r d (s r) Z p γ l z (a r)=0):
    let u:=fun t:ℝ=>stationary t (s t) z (h t) (a t)
    PhysicalProjectedRows u r (velocity r d (s r) Z p b M γ l z (u r)):=by
  let u:=fun t:ℝ=>stationary t (s t) z (h t) (a t)
  have L:=advanced_mixed_residual_lift rn sn zn d Z p γ l (h r) (a r)
  rw [mixed,mul_zero] at L
  have off:offSlope r d (s r) Z p γ l z (u r)=sizeNormal (s r) z (h r) (a r):=sub_eq_zero.mp L
  have tr:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  refine ⟨?_,?_,?_,?_⟩
  · apply (hj.fun_mul c).congr_deriv
    change _=offSlope r d (s r) Z p γ l z (u r)
    rw [off];dsimp [sizeNormal];ring
  · apply (hj.fun_mul v).congr_deriv
    change _=h r*(r:ℂ)^2*(s r*(a r).normal+z*(a r).matter)/((r:ℂ)^2*s r)
    field_simp [rn,sn] <;> ring
  · have J:=((hj.fun_mul (tr.fun_pow 2)).fun_mul ((sj.fun_mul n).fun_add (v.const_mul z)))
    apply J.congr_deriv
    change _=(z^2*(r:ℂ)^2/s r+d*(l+(r:ℂ)^2*M)+4*γ*(r:ℂ)^2*s r*p^2)*(h r*(a r).matter)-
      (r:ℂ)^2*(p*Z-d*b)*(h r*(a r).lapse/s r)
    linear_combination (norm:=field_simp [sn] <;> ring) h r*normal
  · have J:=((hj.fun_mul sj).fun_mul y)
    have E:∀ᶠ t:ℝ in 𝓝 r,u t 1-u t 0=h t*s t*(a t).shift:=by
      filter_upwards with t
      dsimp [u,stationary,pack]
      ring
    apply (J.congr_of_eventuallyEq E).congr_deriv
    change _=(z*(u r 0+2*u r 2)-Z*u r 1)/s r-
      (z*u r 1/s r+2*offSlope r d (s r) Z p γ l z (u r)+4*γ*p*u r 3-Z*u r 0/s r)
    rw [off];dsimp [u,stationary,pack,sizeNormal];rw [back]
    linear_combination (norm:=field_simp [sn] <;> ring) h r*shift

#print axioms physical_advanced_projected_jets
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
