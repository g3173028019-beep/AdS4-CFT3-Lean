import AdS4CFT3.ThermalHairPolarUVExtrinsicCorrections
import AdS4CFT3.ThermalHairPolarOrderedAllStress

/-!
# Finite static energy and the logarithmic trace Ward identity

Taking the true Hamiltonian constraint, rather than dividing the time
constraint by z, determines the missing energy in the static sector. The
Dirichlet BF subtraction, including the normal-log contact, is explicit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Real Hamilton Ingoing
open scoped Topology

theorem all_frequency_trace {g γ R μ lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (Z : ∀r,R<r → 0<qOrbitSlope D S r) (O : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1)))
    (P : ∀r,R<r → DifferentiableAt ℝ φ r) (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (μp : 0<μ) {background : QBFTrace} (B : QBFScalarTraceAt μ φ background)
    {z m h α β : ℂ} {w : ℝ→Vec} {ξ t L : ℝ→ℂ}
    (W : ∀r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (K : SliceEquations g γ R lam D S φ z (fun r=>w r 0) (fun r=>w r 1) (fun r=>w r 2) (fun r=>w r 3))
    (M : MetricNormals w z m h) (X : RadialGauge R D S (fun r=>w r 0) ξ h)
    (G : SurfaceGauge R D S z m h ξ (fun r=>w r 1) t L) (U : StrongBF μ (gaugeMatterField φ ξ (fun r=>w r 3)) α β) :
    let p:=boundaryTime D S z (fun r=>w r 0) ξ t;let k:=boundaryMixed D S z t L
    let c:=boundarySize lam (fun r=>w r 2) ξ L;let e:=boundaryShape L;let u:=gaugeMatterField φ ξ (fun r=>w r 3)
    Tendsto (fun r=> -canonicalEnergy γ μ D S φ lam c e u r+2*canonicalPressure γ μ D S φ z lam p k c u r)
      atTop (𝓝 (anomaly γ background.source background.response α β)) := by
  let p:=boundaryTime D S z (fun r=>w r 0) ξ t;let c:=boundarySize lam (fun r=>w r 2) ξ L
  let u:=gaugeMatterField φ ξ (fun r=>w r 3)
  obtain ⟨_,s,t₀⟩:=principal_curvature_slots A F O
  obtain ⟨x,y⟩:=induced_extrinsic_jets A F Z P PP W M X G
  have V:=true_trace_matter F O P μp B U (g:=g) (γ:=γ)
  have T:=((s.mul x).add (t₀.mul y)).add V
  apply (show Tendsto (fun r : ℝ=> ((r:ℂ)^2*(2-2*cutoffKs D S r))*((r:ℂ)*timeExtrinsic D S p r)+
    ((r:ℂ)^2*(2*(2-cutoffKt D S r-cutoffKs D S r)))*((r:ℂ)*sizeExtrinsic D S c r)+traceMatter g γ μ D S φ u r)
      atTop (𝓝 (anomaly γ background.source background.response α β)) by simpa only [mul_zero,add_zero,zero_add] using T).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  have row:=cutoff_trace_identity (μ:=μ) A e (Z r e) (P r e) (PP r e) K X G
  dsimp only at row ⊢;linear_combination -row

def energyFromTrace (γ : ℝ) (P A B α β : ℂ) := 2*P-anomaly γ A B α β

structure FullTensor (γ μ lam : ℝ) (D S φ : ℝ→ℝ) (z σ J P E α β : ℂ)
    (H C v ξ t L : ℝ→ℂ) : Prop where
  shear : Tendsto (canonicalAngular D S z H ξ t L) atTop (𝓝 σ)
  current : Tendsto (canonicalMomentum D S z lam C ξ t L) atTop (𝓝 J)
  pressure : Tendsto (canonicalPressure γ μ D S φ z lam (boundaryTime D S z H ξ t) (boundaryMixed D S z t L)
    (boundarySize lam C ξ L) (gaugeMatterField φ ξ v)) atTop (𝓝 P)
  energy : Tendsto (canonicalEnergy γ μ D S φ lam (boundarySize lam C ξ L) (boundaryShape L) (gaugeMatterField φ ξ v)) atTop (𝓝 E)
  scalar : StrongBF μ (gaugeMatterField φ ξ v) α β

theorem full_true_tensor {g γ R μ lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (Z : ∀r,R<r → 0<qOrbitSlope D S r) (O : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1)))
    (P : ∀r,R<r → DifferentiableAt ℝ φ r) (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (μp : 0<μ) {b : QBFTrace} (B : QBFScalarTraceAt μ φ b) {z m h α β : ℂ} {w : ℝ→Vec}
    (W : ∀r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (K : SliceEquations g γ R lam D S φ z (fun r=>w r 0) (fun r=>w r 1) (fun r=>w r 2) (fun r=>w r 3))
    (M : CutoffResponse R lam D S φ z w m h α β) :
    let τ:=h/2;let J:= -(limUnder atTop (terminalMomentum D S z w)+z*h)/2
    let p:=pressureLimit γ lam z τ J b.response α;let βμ:=β+(log μ:ℂ)*α
    ∃ ξ t L : ℝ→ℂ,RadialGauge R D S (fun r=>w r 0) ξ h ∧
      SurfaceGauge R D S z m h ξ (fun r=>w r 1) t L ∧
      InducedNormals z m h (boundaryTime D S z (fun r=>w r 0) ξ t) (boundaryMixed D S z t L)
        (boundarySize lam (fun r=>w r 2) ξ L) (boundaryShape L) ∧
      FullTensor γ μ lam D S φ z τ J p (energyFromTrace γ p b.source b.response α βμ) α βμ
      (fun r=>w r 0) (fun r=>w r 2) (fun r=>w r 3) ξ t L := by
  obtain ⟨ξ,t,L,X,G,I,U,Q⟩:=M.fields
  let H:=fun r=>w r 0;let C:=fun r=>w r 2;let v:=fun r=>w r 3;let βμ:=β+(log μ:ℂ)*α
  let p:=boundaryTime D S z H ξ t;let k:=boundaryMixed D S z t L;let c:=boundarySize lam C ξ L
  let e:=boundaryShape L;let u:=gaugeMatterField φ ξ v
  let σ:=h/2;let J:= -(limUnder atTop (terminalMomentum D S z w)+z*h)/2
  let p₀:=pressureLimit γ lam z σ J b.response α
  have S0:Tendsto (canonicalAngular D S z H ξ t L) atTop (𝓝 σ):=by
    apply (show Tendsto (fun r=> -cutoffStress D S z H ξ t L (-1) r) atTop (𝓝 (h/2)) by simpa only [neg_div,neg_neg] using (Q (-1)).neg).congr'
    filter_upwards with r using (canonical_sign ..).symm
  have J0:=momentum_readout A F X G I (second_shift_readout A F Z W K.momentum M.metrics).2
  have src:=physical_scalar_Ward_source A F μp B (U μ μp)
  have c0:=((I.lapse.mul (canonical_anisotropy A F O)).div_const 2)
  have Press:Tendsto (canonicalPressure γ μ D S φ z lam p k c u) atTop (𝓝 p₀):=by
    apply (show Tendsto (fun r : ℝ=>(1+(lam:ℂ)/2)*canonicalAngular D S z H ξ t L r-z*canonicalMomentum D S z lam C ξ t L r+
      ((r:ℂ)*p r)*((r:ℂ)^2*cutoffAnisotropy D S r)/2+scalarWardSource γ μ D S φ u r) atTop (𝓝 p₀) by
      simpa only [p₀,pressureLimit,zero_mul,zero_div,add_zero] using (((S0.const_mul (1+(lam:ℂ)/2)).sub (J0.const_mul z)).add c0).add src).congr'
    filter_upwards [eventually_gt_atTop R] with r er using (finite_pressure_counterterm A er (P r er) (PP r er) K X G μ).symm
  have trace:=all_frequency_trace A F Z O P PP μp B W K M.metrics X G (U μ μp)
  refine ⟨ξ,t,L,X,G,I,S0,J0,Press,?_,U μ μp⟩
  apply ((Press.const_mul 2).sub trace).congr'
  filter_upwards with r;change 2*canonicalPressure γ μ D S φ z lam p k c u r-(-canonicalEnergy γ μ D S φ lam c e u r+2*canonicalPressure γ μ D S φ z lam p k c u r)=_;ring

#print axioms full_true_tensor
end AdS4CFT3.Scalar.Thermal.Polar.UV

