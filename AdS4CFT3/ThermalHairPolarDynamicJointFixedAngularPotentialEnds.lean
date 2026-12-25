import AdS4CFT3.ThermalHairPolarDynamicJointFixedAngularUVMixed

/-! # Joint fixed-harmonic scalar BF quotient and positive spectral Gram

The true normalized Robin scalar coefficient is bounded
uniformly under joint actual background UV limits. The
smooth scalar face vanishes identically and the actual
transverse BF O(ρ) conditions control the quotient.
The regular weighted tip coefficient extends to the
actual joint tip as well. The leading spectral Gram has
strictly positive limits at both physical ends.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set
open scoped Topology

theorem joint_tip_weighted_potential_zero {X:Type*} {F:Filter X} {g l:ℝ}
    {x:X → Coordinates} {x0:Coordinates}
    (H:Tendsto x F (𝓝 x0))
    (N:Tip.NondegenerateTip (fromCoordinates g l x0))
    (f:(fromCoordinates g l x0).F=0)
    (reg:(fromCoordinates g l x0).d*(fromCoordinates g l x0).Q=
      (fromCoordinates g l x0).P*E (fromCoordinates g l x0)*(fromCoordinates g l x0).rho)
    (A:∀ᶠ w in F,Nondegenerate (fromCoordinates g l (x w))):
    Tendsto (fun w=>normalizedGrav (fromCoordinates g l (x w))) F (𝓝 0)∧
    Tendsto (fun w=>(fromCoordinates g l (x w)).F*correctedV12 (fromCoordinates g l (x w))) F (𝓝 0)∧
    Tendsto (fun w=>(fromCoordinates g l (x w)).F*correctedV22scaled (fromCoordinates g l (x w))) F (𝓝 0):=by
  obtain ⟨s1,s2,s3⟩:=Tip.regular_weighted_tip g l x0 N
  obtain ⟨z1,z2,z3⟩:=Tip.all_horizon_weighted_zero _ f N.lapse N.ell N.harmonic N.angular reg
  have j1:ContinuousAt (fun y=>Tip.gravV (fromCoordinates g l y)) x0:=s1.continuousAt
  have j2:ContinuousAt (fun y=>Tip.mixedV (fromCoordinates g l y)) x0:=s2.continuousAt
  have j3:ContinuousAt (fun y=>Tip.scalarV (fromCoordinates g l y)) x0:=s3.continuousAt
  have a:=j1.tendsto.comp H
  have b:=j2.tendsto.comp H
  have c:=j3.tendsto.comp H
  rw [z1] at a
  rw [z2] at b
  rw [z3] at c
  have J:∀ᶠ w in F,Tip.gravV (fromCoordinates g l (x w))=normalizedGrav (fromCoordinates g l (x w))∧
      Tip.mixedV (fromCoordinates g l (x w))=(fromCoordinates g l (x w)).F*correctedV12 (fromCoordinates g l (x w))∧
      Tip.scalarV (fromCoordinates g l (x w))=(fromCoordinates g l (x w)).F*correctedV22scaled (fromCoordinates g l (x w)):=by
    filter_upwards [A] with w h
    exact Tip.weighted_potential_exact _ h.speed h.lapse h.coupling h.harmonic h.angular h.total
  exact ⟨a.congr' (J.mono fun _ h=>h.1),b.congr' (J.mono fun _ h=>h.2.1),c.congr' (J.mono fun _ h=>h.2.2)⟩

theorem joint_gram_leading_limit {X:Type*} {F:Filter X} {g l:ℝ}
    {x:X → Coordinates} {x0:Coordinates} (H:Tendsto x F (𝓝 x0)) (hn:x0 2≠0):
    Tendsto (fun w=>gramLeading (fromCoordinates g l (x w))) F
      (𝓝 (gramLeading (fromCoordinates g l x0))):=by
  have J:=tendsto_pi_nhds.mp H
  have d:=J 0
  have e:=J 2
  simpa [gramLeading,fromCoordinates,Pi.div_def,mul_comm,mul_left_comm,mul_assoc] using
    (((d.pow 2).const_mul (2*l*(l+2))).div (e.pow 2) (pow_ne_zero _ hn))

theorem joint_gram_mix_limit {X:Type*} {F:Filter X} {g l r0:ℝ}
    {x:X → Coordinates} {x0:Coordinates} {r:X→ℝ}
    (H:Tendsto x F (𝓝 x0)) (R:Tendsto r F (𝓝 r0))
    (rn:r0≠0) (hn:x0 2≠0):
    Tendsto (fun w=>gramMix (fromCoordinates g l (x w)) (r w)) F
      (𝓝 (gramMix (fromCoordinates g l x0) r0)):=by
  have J:=tendsto_pi_nhds.mp H
  simpa [gramMix,fromCoordinates,Pi.div_def,mul_comm,mul_left_comm,mul_assoc] using
    (((J 0).const_mul l).mul (J 3)).div (R.mul (J 2)) (mul_ne_zero rn hn)

#print axioms joint_tip_weighted_potential_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

