import AdS4CFT3.ThermalHairPolarDynamicOffaxisPencil
import AdS4CFT3.ThermalHairPolarDynamicSymmetricEnergyShift

/-!
# Real growth estimates after the exact spectral-pencil reduction

Once off-axis modes are excluded, real growth is governed by the
frequency-independent potential plus (z²−1) times the computed
positive spectral weight. A symmetric radial S-deformation alters
only the frequency-independent part; its frequency-dependent weight
remains untouched. This gives a precise sufficient pointwise bound
for excluding high real growth exponents, distinct from an
unconditional finite-hair stability claim.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex Set Filter
open scoped Topology

def addSpectralWeight (A:RealBlocks) (K:SpectralWeight) (q:ℝ):RealBlocks:=
  { A with v11:=A.v11+q*K.a, v12:=A.v12+q*K.c, v22:=A.v22+q*K.b }

theorem real_pencil_velocity (A:RealBlocks) (K:SpectralWeight) (q:ℝ) (u:Canonical):
    spectralVelocity A K q u=canonicalVelocity (addSpectralWeight A K q) u:=by
  dsimp [spectralVelocity,canonicalVelocity,addSpectralWeight]
  push_cast
  congr 1 <;> ring

theorem real_pencil_path {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight} {q:ℝ}
    {u:ℝ→Canonical} (H:PencilPath R A K q u):
    BlockPath R (fun r=>addSpectralWeight (A r) (K r) q) u:=by
  constructor
  · intro r hr
    have h:=H.xpos r hr;rw [real_pencil_velocity] at h;exact h
  · intro r hr
    have h:=H.ypos r hr;rw [real_pencil_velocity] at h;exact h
  · intro r hr
    have h:=H.ppos r hr;rw [real_pencil_velocity] at h;exact h
  · intro r hr
    have h:=H.qpos r hr;rw [real_pencil_velocity] at h;exact h

theorem shift_commutes_spectral_weight (A:RealBlocks) (K:SpectralWeight) (q:ℝ) (S T:SymShift):
    fullShiftBlocks (addSpectralWeight A K q) S T=addSpectralWeight (fullShiftBlocks A S T) K q:=by
  dsimp [fullShiftBlocks,addSpectralWeight]
  congr 1 <;> ring

def weightEnergy (K:SpectralWeight) (X W:ℂ):ℝ:=quadratic K.a K.c K.b X W

def potentialEnergy (A:RealBlocks) (X W:ℂ):ℝ:=quadratic A.v11 A.v12 A.v22 X W

theorem spectral_energy_affine (A:RealBlocks) (K:SpectralWeight) (q:ℝ) (X W:ℂ):
    potentialEnergy (addSpectralWeight A K q) X W=
      potentialEnergy A X W+q*weightEnergy K X W:=by
  dsimp [potentialEnergy,weightEnergy,quadratic,addSpectralWeight]
  ring

/-- Uniform lower comparison with the exact positive weight provides
a quantitative bound on growth, without separately estimating all
three Schur entries at every exponent. -/
theorem high_growth_positive_quadratic (A:RealBlocks) (K:SpectralWeight) {q c:ℝ}
    (g:c<q) (a:0<K.a) (k:0<K.b-K.c^2/K.a)
    (L:∀X W,potentialEnergy A X W≥ -c*weightEnergy K X W) (X W:ℂ):
    0≤potentialEnergy (addSpectralWeight A K q) X W ∧
      (potentialEnergy (addSpectralWeight A K q) X W=0 ↔ X=0∧W=0):=by
  rw [spectral_energy_affine]
  have Z:=real_quadratic_strict a k X W
  have A0:0≤weightEnergy K X W:=Z.1
  have C0:0≤(q-c)*weightEnergy K X W:=mul_nonneg (sub_nonneg.mpr g.le) A0
  have B0:(q-c)*weightEnergy K X W≤potentialEnergy A X W+q*weightEnergy K X W:=by
    linarith [L X W]
  refine ⟨C0.trans B0,?_⟩
  constructor
  · intro h
    have H:(q-c)*weightEnergy K X W=0:=by linarith
    exact Z.2.mp ((mul_eq_zero.mp H).resolve_left (sub_pos.mpr g).ne')
  · rintro ⟨rfl,rfl⟩;simp [potentialEnergy,weightEnergy,quadratic]

theorem high_growth_exclusion {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight} {q c:ℝ}
    {u:ℝ→Canonical} (H:PencilPath R A K q u) (g:c<q)
    {S:ℝ→SymShift} (D:ShiftSmooth R S)
    (positive:∀r>R,0<(K r).a ∧ 0<(K r).b-(K r).c^2/(K r).a)
    (kinetic:∀r>R,0<(A r).k11 ∧ 0<(A r).k22-(A r).k12^2/(A r).k11)
    (L:∀r>R,∀X W,potentialEnergy (fullShiftBlocks (A r) (S r) (shiftDerivative S r)) X W≥
      -c*weightEnergy (K r) X W)
    (ir:Tendsto (fun r=>pairEnergy (fullShift (S r) (u r))) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (fun r=>pairEnergy (fullShift (S r) (u r))) atTop (𝓝 0)):
    ∀r>R,(u r).x=0 ∧ (u r).y=0 ∧ (u r).p=0 ∧ (u r).q=0:=by
  let A₁:=fun r=>fullShiftBlocks (addSpectralWeight (A r) (K r) q) (S r) (shiftDerivative S r)
  let v:=fun r=>fullShift (S r) (u r)
  have P:BlockPath R A₁ v:=full_shift_path (real_pencil_path H) D
  have V (r:ℝ) (hr:R<r) (X W:ℂ):
      0≤potentialEnergy (A₁ r) X W ∧ (potentialEnergy (A₁ r) X W=0 ↔ X=0∧W=0):=by
    dsimp only [A₁]
    rw [shift_commutes_spectral_weight]
    exact high_growth_positive_quadratic _ _ g (positive r hr).1 (positive r hr).2 (L r hr) X W
  let F:=fun r=>pairEnergy (v r)
  have J (r:ℝ) (hr:R<r):HasDerivAt F
      (quadratic (A₁ r).k11 (A₁ r).k12 (A₁ r).k22 (v r).p (v r).q+
        potentialEnergy (A₁ r) (v r).x (v r).y) r:=block_energy_jet P hr
  have K0 (r:ℝ) (hr:R<r):0≤quadratic (A₁ r).k11 (A₁ r).k12 (A₁ r).k22 (v r).p (v r).q ∧
      (quadratic (A₁ r).k11 (A₁ r).k12 (A₁ r).k22 (v r).p (v r).q=0 ↔ (v r).p=0∧(v r).q=0):=
    real_quadratic_strict (kinetic r hr).1 (kinetic r hr).2 _ _
  have mono:MonotoneOn F (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) (fun r h=>(J r h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ioi] at h;exact (J r h).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Ioi] at h;rw [(J r h).deriv]
      exact add_nonneg (K0 r h).1 (V r h _ _).1
  have zero (r:ℝ) (hr:R<r):F r=0:=by
    apply le_antisymm
    · apply ge_of_tendsto uv
      filter_upwards [eventually_gt_atTop r] with t h
      exact mono hr (hr.trans h) h.le
    · apply le_of_tendsto ir
      filter_upwards [Ioo_mem_nhdsGT hr] with t h
      exact mono h.1 hr h.2.le
  intro r hr
  have e:HasDerivAt F 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hr] with t h;exact zero t h)
  have j:quadratic (A₁ r).k11 (A₁ r).k12 (A₁ r).k22 (v r).p (v r).q+potentialEnergy (A₁ r) (v r).x (v r).y=0:=
    (J r hr).unique e
  obtain ⟨a,b⟩:=(K0 r hr).2.mp (by linarith [(K0 r hr).1,(V r hr (v r).x (v r).y).1])
  obtain ⟨x,y⟩:=(V r hr (v r).x (v r).y).2.mp (by linarith [(K0 r hr).1,(V r hr (v r).x (v r).y).1])
  exact full_shift_faithful _ _ x y a b

#print axioms shift_commutes_spectral_weight
#print axioms high_growth_positive_quadratic
#print axioms high_growth_exclusion
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
