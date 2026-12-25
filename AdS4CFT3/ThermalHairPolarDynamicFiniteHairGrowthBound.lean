import AdS4CFT3.ThermalHairPolarDynamicFiniteHairGlobalPotential
import AdS4CFT3.ThermalHairPolarDynamicUVShiftJets
import AdS4CFT3.ThermalHairPolarDynamicRealPencilEnergy

/-!
# Finite uniform upper bound on pure real growth in the coupled master pencil

The full corrected potential now has a finite lower comparison
constant on a regular finite-hair exterior. The positive
kinetic and positive spectral Schur complements are evaluated
exactly. The real-growth energy theorem therefore excludes
every mode with z² greater than one background-dependent
constant, with the two genuine shifted boundary conditions.
It is not needed to impose pointwise positivity of V0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

def compactWeight (q:Data) (r:ℝ):SpectralWeight:=
  ⟨physicalWeight11 q r,physicalWeight12 q r,physicalWeight22 q⟩

theorem compact_kinetic_schur (q:Data) (r:ℝ) (rn:r≠0)
    (dn:q.d≠0) (ln:q.L≠0) (fp:0<q.F) (gp:0<q.gamma) (lp:0<q.lam)
    (h:q.rho=(r⁻¹)^2):
    0<(compactReference q r).k11 ∧
    (compactReference q r).k22-(compactReference q r).k12^2/(compactReference q r).k11=
      1/(2*q.gamma*q.F*r^4):=by
  have l2:0<q.lam+2:=by linarith
  constructor
  · unfold compactReference K11
    positivity
  · unfold compactReference K11 K12 K22
    dsimp only
    rw [h]
    field_simp [rn,dn,ln,fp.ne',gp.ne',lp.ne',l2.ne'] <;> ring

theorem compact_weight_schur (q:Data) (r:ℝ) (rn:r≠0) (dn:q.d≠0) (ln:q.L≠0)
    (fp:0<q.F) (gp:0<q.gamma) (lp:0<q.lam) (h:q.rho=(r⁻¹)^2):
    0<(compactWeight q r).a ∧
    (compactWeight q r).b-(compactWeight q r).c^2/(compactWeight q r).a=
      2*q.gamma*(q.lam+2)/(q.F*(q.gamma*q.lam*q.P^2*q.rho+q.lam+2)):=by
  have l2:0<q.lam+2:=by linarith
  have hp:0≤q.rho:=by rw [h];positivity
  have s:0<q.gamma*q.lam*q.P^2*q.rho+q.lam+2:=by positivity
  constructor
  · unfold compactWeight physicalWeight11
    positivity
  · unfold compactWeight physicalWeight11 physicalWeight12 physicalWeight22
    dsimp only
    have s':q.gamma*q.lam*q.P^2*(r⁻¹)^2+q.lam+2≠0:=by rw [←h];exact s.ne'
    rw [h]
    field_simp [rn,dn,ln,fp.ne',gp.ne',lp.ne',l2.ne',s'] <;> ring

theorem corrected_shift_smooth {R g l:ℝ} {x:ℝ → Coordinates}
    (H:FiniteHairExterior R g l x)
    (J:∀r>R,CompactJets (fun t=>fromCoordinates g l (x t)) r):
    ShiftSmooth R (correctedShift (fun t=>fromCoordinates g l (x t))):=by
  let q:ℝ→Data:=fun t=>fromCoordinates g l (x t)
  have fixed (r:ℝ):FixedCouplings q r:=by constructor <;> intro t <;> rfl
  constructor
  · intro r hr
    exact ((compact_aHat_jet (J r hr) (fixed r) (H.chart r hr).ell).fun_div
      (hasDerivAt_id' r) (H.radius.trans hr).ne').differentiableAt
  · intro r hr
    exact ((hasDerivAt_id' r).fun_mul (compact_cHat_jet (J r hr) (fixed r)
      (H.chart r hr).ell)).differentiableAt
  · intro r hr
    exact (((hasDerivAt_id' r).fun_pow 3).fun_mul (compact_correctedBhat_jet (J r hr) (fixed r)
      (H.chart r hr).total)).differentiableAt

theorem finite_hair_pure_real_growth_bound {R g l:ℝ} {x:ℝ → Coordinates}
    (gp:0<g) (lp:0<l) (H:FiniteHairExterior R g l x)
    (J:∀r>R,CompactJets (fun t=>fromCoordinates g l (x t)) r):
    ∃ C:ℝ,0≤C ∧ ∀z:ℝ,C<z^2 → ∀u:ℝ→Canonical,
      PencilPath R (fun r=>compactReference (fromCoordinates g l (x r)) r)
        (fun r=>compactWeight (fromCoordinates g l (x r)) r) ((z^2:ℝ):ℂ) u →
      Tendsto (fun r=>pairEnergy (fullShift
        (correctedShift (fun t=>fromCoordinates g l (x t)) r) (u r))) (𝓝[>]R) (𝓝 0) →
      Tendsto (fun r=>pairEnergy (fullShift
        (correctedShift (fun t=>fromCoordinates g l (x t)) r) (u r))) atTop (𝓝 0) →
      ∀r>R,(u r).x=0 ∧ (u r).y=0 ∧ (u r).p=0 ∧ (u r).q=0:=by
  let q:ℝ→Data:=fun t=>fromCoordinates g l (x t)
  let A:=fun r=>compactReference (q r) r
  let K:=fun r=>compactWeight (q r) r
  let S:=correctedShift q
  obtain ⟨C,hc,B⟩:=finite_hair_uniform_potential_bound gp lp H
  have FS(r:ℝ):FixedCouplings q r:=by constructor <;> intro t <;> rfl
  have Wp (r:ℝ) (hr:R<r):0<(K r).a ∧ 0<(K r).b-(K r).c^2/(K r).a:=by
    obtain ⟨a,b⟩:=compact_weight_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a,?_⟩
    change 0<(compactWeight (q r) r).b-(compactWeight (q r) r).c^2/(compactWeight (q r) r).a
    rw [b]
    have hrho:0≤(q r).rho:=by rw [show (q r).rho=(r⁻¹)^2 from H.rho r hr];positivity
    have hF:0<(q r).F:=H.speed r hr
    have hg:0<(q r).gamma:=gp
    have hl:0<(q r).lam:=lp
    positivity
  have Kp (r:ℝ) (hr:R<r):0<(A r).k11 ∧ 0<(A r).k22-(A r).k12^2/(A r).k11:=by
    obtain ⟨a,b⟩:=compact_kinetic_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a,?_⟩
    change 0<(compactReference (q r) r).k22-(compactReference (q r) r).k12^2/(compactReference (q r) r).k11
    rw [b]
    have hF:0<(q r).F:=H.speed r hr
    have hg:0<(q r).gamma:=gp
    have rr:0<r:=H.radius.trans hr
    positivity
  have L(r:ℝ)(hr:R<r)(X Y:ℂ):
      potentialEnergy (fullShiftBlocks (A r) (S r) (shiftDerivative S r)) X Y≥ -C*weightEnergy (K r) X Y:=by
    have j:=corrected_shift_derivative (J r hr) (FS r) (H.radius.trans hr).ne'
      (H.chart r hr).ell (H.chart r hr).total
    change potentialEnergy (fullShiftBlocks (A r) (S r) (shiftDerivative (correctedShift q) r)) X Y≥_
    rw [j]
    exact B r hr X Y
  refine ⟨C,hc,?_⟩
  intro z hz u P ir uv
  exact high_growth_exclusion P hz (corrected_shift_smooth H J) Wp Kp L ir uv

#print axioms compact_kinetic_schur
#print axioms compact_weight_schur
#print axioms finite_hair_pure_real_growth_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
