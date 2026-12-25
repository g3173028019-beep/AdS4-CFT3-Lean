import AdS4CFT3.ThermalHairPolarDynamicIngoingEnergy
import AdS4CFT3.ThermalHairPolarDynamicReducedPhysicalFlow

/-!
# Actual future-regular advanced modes belong to the reduced incoming class

The frequency-independent Darboux chart adds a finite
normal shift to the old geometric chart. At a genuine
nonextremal tip with finite background coefficients and
nonzero angular geometric denominator, a regular advanced
seed times its vanishing ingoing phase has all four
reduced canonical variables tending to zero. The raw
static-coordinate lapse or shift need not be bounded.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem actual_reduced_ingoing_phase_zero {R:ℝ} {d s Z p b phase:ℝ→ℂ} {D k p₀ B γ lam z:ℂ}
    (dz:Tendsto d (𝓝[>]R) (𝓝 D)) (sz:Tendsto s (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto Z (𝓝[>]R) (𝓝 k)) (pz:Tendsto p (𝓝[>]R) (𝓝 p₀))
    (bz:Tendsto b (𝓝[>]R) (𝓝 B)) (tn:total R D 0 k p₀ γ lam≠0)
    (sn:∀ᶠ r in 𝓝[>]R,s r≠0) (zn:z≠0) (P:Tendsto phase (𝓝[>]R) (𝓝 0))
    {a:ℝ→Advanced} {A:Advanced} (J:IngoingDataLimits R a A) {w:ℝ→Cell}
    (W:∀ᶠ r in 𝓝[>]R,w r=stationary r (s r) z (phase r) (a r)):
    ∀i,Tendsto (fun r=>reducedCanonicalCurve d s Z p b γ lam z w r i) (𝓝[>]R) (𝓝 0):=by
  let u:=fun r:ℝ=>regularQuad r (s r) (p r) z (a r)
  let U:=regularQuad R 0 p₀ z A
  let E:=fun r:ℝ=>normalFreqShift r (d r) (s r) (Z r) (p r) lam
  let E₀:=normalFreqShift R D 0 k p₀ lam
  let v:ℝ→Quad:=fun r:ℝ=>⟨(u r).grav,(u r).scalar,(u r).area,(u r).normal-z^2*E r*(u r).grav⟩
  let V:Quad:=⟨U.grav,U.scalar,U.area,U.normal-z^2*E₀*U.grav⟩
  have en:ell R D 0 k lam≠0:=by simpa only [total,mul_zero,add_zero] using tn
  have rr:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have elllim:Tendsto (fun r:ℝ=>ell r (d r) (s r) (Z r) lam) (𝓝[>]R) (𝓝 (ell R D 0 k lam)):=
    ((rr.mul Zz).sub (sz.const_mul 2)).add (dz.const_mul lam)
  have el:Tendsto E (𝓝[>]R) (𝓝 E₀):=
    (((pz.const_mul 2).mul (rr.pow 3)).div elllim en)
  obtain ⟨X,Y,C,N⟩:=regular_quad_limits sz pz J
  have NN:Tendsto (fun r=>(v r).normal) (𝓝[>]R) (𝓝 V.normal):=
    N.sub ((el.const_mul (z^2)).mul X)
  obtain ⟨aA,aB,aC,aD,aK⟩:=horizon_frame_coeff_limits (z:=0) dz sz Zz pz bz tn
  have H(i:Fin 4):Tendsto (fun r:ℝ=>encode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 (v r) i)
      (𝓝[>]R) (𝓝 (encode R D 0 k p₀ B γ lam 0 V i)):=by
    fin_cases i
    · exact X
    · exact Y
    · exact ((aA.mul C).add (aB.mul Y)).add (aC.mul NN)
    · exact (aK.mul NN).sub (aD.mul C)
  intro i
  apply (show Tendsto (fun r:ℝ=>phase r*encode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 (v r) i)
      (𝓝[>]R) (𝓝 0) by simpa only [zero_mul] using P.mul (H i)).congr'
  filter_upwards [W,sn] with r eq sr
  have e:reducedCurve d s Z p lam z w r=scaleQuad (phase r) (v r):=by
    unfold reducedCurve
    rw [eq,ingoing_geometric_quad sr zn]
    dsimp [scaleQuad,v,u,E,normalShiftCurve]
    congr 1 <;> ring
  rw [reducedCanonicalCurve,e,encode_scale]

#print axioms actual_reduced_ingoing_phase_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
