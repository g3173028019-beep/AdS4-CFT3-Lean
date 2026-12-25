import AdS4CFT3.ThermalHairPolarMellinBackreaction
import AdS4CFT3.ThermalHairPolarFinitePhysicalFlow
import AdS4CFT3.ThermalHairPolarDynamicRegularizedAdvancedCenterRows
import AdS4CFT3.ThermalHairPolarDynamicConstrainedStaticSlab

/-!
# Genuine holomorphic horizon-normalized static center and radial continuation

The archived six-row regular advanced horizon solver
already constructs a true analytic germ at z₀=0 for
each fixed physical size/matter horizon amplitude.
Here the evaluated original Einstein rows of that
solver give precisely the actual stationary center
diagonal constraint for nearby z≠0, and the zero
stationary shift at z=0. The exact regularized
frequency transfer then yields actual constrained
holomorphic ordinary exterior slabs through zero;
their static member satisfies the undivided static
physical Hamiltonian system.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Frequency FiniteTransfer UVScale
open scoped Topology

theorem real_redshift_from_constraint_geometry {R γ:ℝ} {d s Z p b M:ℝ→ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) γ)
    {r:ℝ} (hr:R<r) (dn:d r≠0):
    Z r=deriv s r+s r*(deriv d r/d r):=by
  have D:HasDerivAt d (d r*γ*r*(p r)^2) r:=by
    simpa [realLift,lapseJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.lapse r hr)
  have S:HasDerivAt s (Z r-γ*r*(p r)^2*s r) r:=by
    simpa [realLift,speedJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_sub] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.speed r hr)
  rw [D.deriv,S.deriv]
  field_simp [dn] <;> ring

theorem evaluated_seed_advanced_rows {R t k:ℝ} {H:SlabChart R t} {d s:ℝ→ℝ}
    {γ l z C V:ℂ} {P:Seed R t} {rt:R<t}
    (S:SeedODE rt H d s k γ l z C V P) (x:Domain R t)
    {D F Z p b:ℂ}
    (inverse:H.invRadius x=(x.val:ℂ)⁻¹) (lapse:H.lapse x=D)
    (speed:H.speed x=F) (redshift:H.redshift x=Z)
    (slope:H.profile x=p) (force:H.potentialSlope x=b)
    (rn:(x.val:ℂ)≠0):
    advancedMixedResidual x D F Z p γ l z (advancedAt P x)=0 ∧
      advancedHamiltonianResidual x D F Z p b γ l z (advancedAt P x)=0:=by
  let a:=advancedAt P x
  have m:=congrArg (fun v:SlabPath R t=>v x) S.mixed
  have j:=congrArg (fun v:SlabPath R t=>v x) S.hamiltonian
  change ((1/2)*(l*H.lapse x*H.invRadius x^2)+z*H.invRadius x)*a.lapse-2*z*H.speed x*a.volumeJet=
    z*(2*z-H.redshift x+2*H.speed x*H.invRadius x)*a.size+
    2*γ*z*H.speed x*H.profile x*a.matter-(1/2)*(l*H.lapse x*H.speed x^2*H.invRadius x^2*a.shift) at m
  change (H.redshift x+2*z)*a.volumeJet-(H.invRadius x^2-γ*H.profile x^2)*a.lapse=
    (H.lapse x*(l+2)*H.invRadius x^2-2*z*H.invRadius x)*a.size+
    H.speed x*((1/2)*(l*H.lapse x*H.invRadius x^2)-z*H.invRadius x)*a.shift-
    (2*γ*H.lapse x*H.potentialSlope x-4*γ*H.speed x*H.profile x*H.invRadius x)*a.matter+
    2*γ*H.speed x*H.profile x*a.normal at j
  rw [inverse,lapse,speed,redshift,slope] at m
  rw [inverse,lapse,speed,redshift,slope,force] at j
  constructor
  · change advancedMixedResidual x D F Z p γ l z a=0
    dsimp only [advancedMixedResidual]
    linear_combination (norm:=field_simp [rn] <;> ring) m
  · change advancedHamiltonianResidual x D F Z p b γ l z a=0
    dsimp only [advancedHamiltonianResidual]
    linear_combination (norm:=field_simp [rn] <;> ring) j

structure NormalizedStaticCenterGerm {R k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    {d s Z p b₀ M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b₀ M) (γ l C V:ℂ) where
  outer : ℝ
  metric : HorizonMetric R outer k d s
  tipSlab : ℝ
  tipOrdinary : R<tipSlab
  tipContained : tipSlab≤outer
  seeds : ℂ→Seed R tipSlab
  seedAnalytic : AnalyticSeedAt seeds 0
  seedNormalized : ∀ᶠ z:ℂ in 𝓝 (0:ℂ),
    SeedODE tipOrdinary (restrictChart tipContained (canonicalSlab T metric)) d s k γ l z C V (seeds z)
  center : ℝ
  centerInterior : center∈Ioo R tipSlab
  sample : ℂ→Cell
  sampleIdentity : ∀z:ℂ,sample z=stationary center (s center) z
    (Complex.exp (z*(τ center:ℂ))) (advancedAt (seeds z) ⟨center,Ioo_subset_Icc_self centerInterior⟩)
  sampleAnalytic : AnalyticAt ℂ sample 0
  staticShiftZero : sample 0 1=0
  originalConstraint : ∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),
    diagonal center (d center) (s center) (Z center) (p center) (b₀ center) γ l z (sample z)=0

theorem actual_horizon_static_center_certificate {R k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ}
    {d s Z p b₀ M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b₀ M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b₀) (realLift M) g)
    (lp:0<l) (C V:ℂ):
    Nonempty (NormalizedStaticCenterGerm (Z:=Z) (τ:=τ) T g l C V):=by
  let b:=R+1
  have rb:R<b:=lt_add_one R
  obtain ⟨H,t,rt,tb,all⟩:=from_true_horizon_limits T rb (γ:=g) lp (z₀:=0) (by norm_num)
  let a:ℝ:=(R+t)/2
  have ea:a∈Ioo R t:=by dsimp [a];constructor <;> linarith
  let x:Domain R t:=⟨a,Ioo_subset_Icc_self ea⟩
  let Q:=restrictChart tb (canonicalSlab T H)
  have rn:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.radius.trans ea.1).ne'
  have sn:(s a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.speed a ea.1).ne'
  have dn:(d a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.lapse a ea.1).ne'
  have ln:(l:ℂ)≠0:=Complex.ofReal_ne_zero.mpr lp.ne'
  have rz:=real_redshift_from_constraint_geometry G ea.1 (T.lapse a ea.1).ne'
  obtain ⟨_,inv,D,F,Z0,P,B,_,_⟩:=true_exterior_coefficients T H (restrictPoint tb x) ea.1
  have inv':Q.invRadius x=(x.val:ℂ)⁻¹:=inv
  have D':Q.lapse x=(d a:ℂ):=D
  have F':Q.speed x=(s a:ℂ):=F
  have Z':Q.redshift x=(Z a:ℂ):=by
    change Q.redshift x=(Z a:ℂ)
    rw [show Q.redshift x=((deriv s a+s a*(deriv d a/d a):ℝ):ℂ) from Z0,←rz]
  have P':Q.profile x=(p a:ℂ):=P
  have B':Q.potentialSlope x=(b₀ a:ℂ):=B
  obtain ⟨S,Sanalytic,E⟩:=all C V
  let v:=fun z:ℂ=>stationary x (s a:ℂ) z (Complex.exp (z*(τ a:ℂ))) (advancedAt (S z) x)
  have va:AnalyticAt ℂ v 0:=real_ingoing_jet_analytic Sanalytic x (s a) (τ a)
  have atZero:=E.self_of_nhds
  obtain ⟨m0,_⟩:=evaluated_seed_advanced_rows atZero.1 x inv' D' F' Z' P' B' rn
  have shift:v 0 1=0:=advanced_zero_frequency_shift rn sn dn ln (Z a) (p a) g _ _ m0
  refine ⟨⟨b,H,t,rt,tb,S,Sanalytic,(E.mono fun _ h=>h.1),a,ea,v,(fun _=>rfl),va,shift,?_⟩⟩
  filter_upwards [E.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z e zn
  obtain ⟨m,h⟩:=evaluated_seed_advanced_rows e.1 x inv' D' F' Z' P' B' rn
  exact advanced_center_original_constraint rn sn (show z≠0 from zn) (d a) (Z a) (p a) (b₀ a) g l _ _ m h

theorem actual_horizon_static_center_germ {R k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ}
    {d s Z p b₀ M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b₀ M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b₀) (realLift M) g)
    (lp:0<l) (C V:ℂ):
    ∃a>R,∃v:ℂ→Cell,AnalyticAt ℂ v 0∧v 0 1=0∧
      ∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),
        diagonal a (d a) (s a) (Z a) (p a) (b₀ a) g l z (v z)=0:=by
  obtain ⟨K⟩:=actual_horizon_static_center_certificate (τ:=τ) T G lp C V
  exact ⟨K.center,K.centerInterior.1,K.sample,K.sampleAnalytic,K.staticShiftZero,K.originalConstraint⟩

theorem actual_normalized_horizon_static_slab {R k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ}
    {d s Z p b₀ M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b₀ M)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b₀ M g l))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b₀) (realLift M) g)
    (lp:0<l) (C V:ℂ):
    ∃a>R,∃v:ℂ→Cell,AnalyticAt ℂ v 0∧v 0 1=0∧
      ∀(b:ℝ)(ab:a≤b),∃W:ℂ→Traj a b,AnalyticAt ℂ W 0∧
        ∀ᶠ z:ℂ in 𝓝 (0:ℂ),scaleShift z (extRad ab (W z) a)=v z ∧
          (∀r∈Ioo a b,HasDerivAt (extRad ab (W z))
            (regularVelocity r (d r) (s r) (Z r) (p r) (b₀ r) (M r) g l (z^2)
              (extRad ab (W z) r)) r)∧
          ∀r∈Icc a b,regularConstraint r (d r) (s r) (Z r) (p r) (b₀ r) g l (z^2)
            (extRad ab (W z) r)=0:=by
  obtain ⟨a,ra,v,A,zero,E⟩:=actual_horizon_static_center_germ (τ:=τ) T G lp C V
  refine ⟨a,ra,v,A,zero,?_⟩
  intro b ab
  obtain ⟨W,WA,J⟩:=actual_constrained_holomorphic_slab H G ra ab A zero E
  refine ⟨W,WA,?_⟩
  filter_upwards [J] with z h
  refine ⟨?_,h.2.1,h.2.2⟩
  rw [extRad_at (W z) (show a∈Icc a b from ⟨le_rfl,ab⟩),h.1,regularized_center_recovers_raw zero]

#print axioms actual_horizon_static_center_certificate
#print axioms actual_horizon_static_center_germ
#print axioms actual_normalized_horizon_static_slab
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
