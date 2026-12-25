import AdS4CFT3.ThermalHairPolarUVCutoffMomentum
import AdS4CFT3.ThermalHairPolarCanonicalStress

/-!
# The finite time-angular Brown--York response

At fixed radius the two counterterm contributions are allowed to diverge
separately. The scale-controlled cutoff identity instead shows that their
canonical difference has the limit −(j∞+zH₁)/2, where j∞ is obtained from
the true momentum equation rather than postulated as an FG coefficient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Filter Set Hamilton Real
open scoped Topology

def canonicalMomentum (D S : ℝ→ℝ) (z : ℂ) (lam : ℝ) (C ξ t L : ℝ→ℂ) (r : ℝ) :=
  (r:ℂ)^3*(inducedMomentum D S z lam (boundarySize lam C ξ L) (boundaryShape L) (boundaryMixed D S z t L) r-
    extrinsicMomentum D S (boundaryMixed D S z t L) r)

theorem momentum_readout {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    {z m h j : ℂ} {w : ℝ→Vec} {ξ t L : ℝ→ℂ} (X : RadialGauge R D S (fun r=>w r 0) ξ h)
    (G : SurfaceGauge R D S z m h ξ (fun r=>w r 1) t L)
    (I : InducedNormals z m h (boundaryTime D S z (fun r=>w r 0) ξ t) (boundaryMixed D S z t L)
      (boundarySize lam (fun r=>w r 2) ξ L) (boundaryShape L))
    (Q : Tendsto (fun r : ℝ=>(r:ℂ)^2*w r 1-2*z*(r:ℂ)*m) atTop (𝓝 j)) :
    Tendsto (canonicalMomentum D S z lam (fun r=>w r 2) ξ t L) atTop (𝓝 (-(j+z*h)/2)) := by
  let c:=boundarySize lam (fun r=>w r 2) ξ L;let k:=boundaryMixed D S z t L;let v:=boundaryShape L
  let n:=normRed D S;let i:=normMixed D S;let s:=fun r : ℝ=>(S r:ℂ)/(r:ℂ)^2
  let b:=fun r : ℝ=>(r:ℂ)*(qOrbitSlope D S r:ℂ)/(S r:ℂ)
  let wρ:=fun r : ℝ=>(r:ℂ)*(radialWeight D S r:ℂ)
  obtain ⟨N,B⟩:=redshift_first F
  have IV:=inverse_root_first A F
  have ni0:=(FirstJet.constant 1).div N one_ne_zero
  have ni:FirstJet (fun r=>1/n r) 1 0:=by simpa [n] using ni0
  have sp:Tendsto s atTop (𝓝 1):=by simpa [s,Function.comp_def] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp F.speed
  have wp:Tendsto wρ atTop (𝓝 1):=by
    simpa only [wρ,Function.comp_def,Complex.ofReal_mul,Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp (radial_weight_limit A F)
  have k1:=radius_loss (k:=1) I.shift;have e1:=radius_loss (k:=1) (radius_loss (k:=2) I.shear)
  simp only [pow_one] at k1 e1
  have v₀:=(((I.volume.const_mul z).add (e1.const_mul (z*(1+(lam:ℂ)/2)))).sub k1).div N.value one_ne_zero
  have v₁:=ni.rate.const_mul (z*m)
  have v₂:=(IV.value.mul Q).div_const 2
  have v₃:=IV.rate.const_mul (z*m)
  have v₄:=((X.tip.const_mul z).mul IV.value).div sp one_ne_zero
  have v₅:=(G.timeNormal.mul B.rate).div (wp.const_mul 2) (by norm_num)
  have limAll:=(((((v₀.add v₁).sub v₂).sub v₃).add v₄).add v₅)
  apply (show Tendsto (fun r : ℝ=>(z*((r:ℂ)*(c r-m))+z*(1+(lam:ℂ)/2)*((r:ℂ)*v r)-(r:ℂ)*k r)/n r+
      z*m*((r:ℂ)*(1/n r-1))-i r*((r:ℂ)^2*w r 1-2*z*(r:ℂ)*m)/2-z*m*((r:ℂ)*(i r-1))+
      z*ξ r*i r/s r+((r:ℂ)^2*t r)*((r:ℂ)*(b r-2))/(2*wρ r)) atTop (𝓝 (-(j+z*h)/2)) by
    dsimp only [Pi.div_def] at limAll
    convert limAll using 1 <;> first | rfl | (congr 1 <;> ring)).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  exact (finite_momentum_subtraction (lam:=lam) A G (fun r=>w r 2) e).symm

theorem true_joint_momentum {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (Z : ∀r,R<r → 0<qOrbitSlope D S r) {z m h α β : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (K : MomentumConstraints R γ D S (deriv φ) z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3))
    (M : CutoffResponse R lam D S φ z w m h α β) :
    let j:=limUnder atTop (terminalMomentum D S z w)
    ∃ ξ t L : ℝ→ℂ,
      Tendsto (canonicalAngular D S z (fun r=>w r 0) ξ t L) atTop (𝓝 (h/2)) ∧
      Tendsto (canonicalMomentum D S z lam (fun r=>w r 2) ξ t L) atTop (𝓝 (-(j+z*h)/2)) ∧
      (∀ μ : ℝ,0<μ → StrongBF μ (gaugeMatterField φ ξ (fun r=>w r 3)) α (β+(log μ:ℂ)*α)) := by
  obtain ⟨ξ,t,L,X,G,I,V,S0⟩:=M.fields
  have mom:=momentum_readout A F X G I (second_shift_readout A F Z W K M.metrics).2
  refine ⟨ξ,t,L,?_,mom,V⟩
  apply (show Tendsto (fun r=> -cutoffStress D S z (fun t=>w t 0) ξ t L (-1) r) atTop (𝓝 (h/2)) by
    simpa only [neg_div,neg_neg] using (S0 (-1)).neg).congr'
  filter_upwards with r using (canonical_sign ..).symm

#print axioms momentum_readout
#print axioms true_joint_momentum
end AdS4CFT3.Scalar.Thermal.Polar.UV
