import AdS4CFT3.ThermalHairHomogeneousOpticalScalarFlux
import AdS4CFT3.ThermalHairPolarDynamicActualClosedAxisPair

/-!
# Actual homogeneous BF/horizon flux endpoints and stability implications

For psi=r delta phi the true BF readouts at scale mu are
X=sqrt(r) psi and N=(r sqrt(r)/S) eta + X/2.
Their exact imaginary current is (S/r²) Im(conj X N).
With the strong BF value and logarithmically weighted normal traces,
all logarithmic terms cancel and the UV charge is Im(conj beta alpha).
A real Robin or Dirichlet condition therefore kills this charge.
At a regular advanced horizon psi=h b, eta=h(z b+S b'); positive
growth gives zero charge, whereas a nonzero real-frequency phase
of unit modulus yields Im(z)|b_H|². Thus the genuine homogeneous
mode has no nonreal growing eigenvalue, and the real-axis
absorption identity has the correct physical sign. This proof
does not assume a positive homogeneous static potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def homogeneousBFValue (ψ:ℝ→ℂ) (r:ℝ):ℂ:=(Real.sqrt r:ℂ)*ψ r

def homogeneousBFNormal (s:ℝ→ℝ) (ψ η:ℝ→ℂ) (r:ℝ):ℂ:=
  (r:ℂ)*(Real.sqrt r:ℂ)/(s r:ℂ)*η r+homogeneousBFValue ψ r/2

structure HomogeneousBFTrace (μ:ℝ) (s:ℝ→ℝ) (ψ η:ℝ→ℂ) (α β:ℂ):Prop where
  response : Tendsto (fun r=>homogeneousBFValue ψ r-dynBFLog μ r*α) atTop (𝓝 β)
  normal : Tendsto (fun r=>dynBFLog μ r*(homogeneousBFNormal s ψ η r-α)) atTop (𝓝 0)

theorem actual_homogeneous_BF_readout {r:ℝ} (rp:0<r) {s:ℝ→ℝ} (sn:s r≠0)
    (v u:ℝ→ℂ):
    homogeneousBFValue (masterField v) r=dynBFWeight r*v r∧
    homogeneousBFNormal s (masterField v) (masterOpticalNormal (realLift s) v u) r=
      dynBFWeight r*((3/2:ℂ)*v r+(r:ℂ)*u r):=by
  unfold homogeneousBFValue homogeneousBFNormal masterField masterOpticalNormal
    scalarMomentum dynBFWeight realLift
  simp only [homogeneousBFValue,masterField]
  constructor <;> field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr sn] <;> ring

theorem homogeneous_BF_current_identity {r:ℝ} (rp:0<r) {s:ℝ→ℝ} (sn:s r≠0)
    (ψ η:ℝ→ℂ):
    homogeneousCurrent ψ η r=s r/r^2*(conj (homogeneousBFValue ψ r)*homogeneousBFNormal s ψ η r).im:=by
  unfold homogeneousCurrent homogeneousBFValue homogeneousBFNormal
  simp [homogeneousBFValue,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp [sn,rp.ne']
  rw [Real.sq_sqrt rp.le]
  ring

theorem homogeneous_strong_BF_UV_current {μ:ℝ} (mp:0<μ) {s:ℝ→ℝ}
    (S:Tendsto (fun r=>s r/r^2) atTop (𝓝 1))
    (sn:∀ᶠ r in atTop,s r≠0) {ψ η:ℝ→ℂ} {α β:ℂ}
    (B:HomogeneousBFTrace μ s ψ η α β):
    Tendsto (homogeneousCurrent ψ η) atTop (𝓝 (conj β*α).im):=by
  let L:=dynBFLog μ
  let X:=homogeneousBFValue ψ
  let N:=homogeneousBFNormal s ψ η
  have sc:Scale L dynBFWeight:=(actual_BF_boundary_weight mp).toScale
  have nlim:Tendsto N atTop (𝓝 α):=by
    apply (show Tendsto (fun r=>L r*(N r-α)*(L r)⁻¹+α) atTop (𝓝 α)
      by simpa only [mul_zero,zero_add] using (B.normal.mul sc.inverse).add_const α).congr'
    filter_upwards [sc.nonzero] with r ne
    field_simp [ne] <;> ring
  have Q:Tendsto (fun r=>conj (X r-L r*α)*N r+conj α*(L r*(N r-α))) atTop
      (𝓝 (conj β*α)):=by
    simpa only [Function.comp_def,mul_zero,add_zero] using
      (((Complex.continuous_conj.continuousAt.tendsto.comp B.response).mul nlim).add
        (B.normal.const_mul (conj α)))
  have imag:=Complex.continuous_im.continuousAt.tendsto.comp Q
  have J:Tendsto (fun r=>(conj (X r)*N r).im) atTop (𝓝 (conj β*α).im):=by
    apply imag.congr'
    filter_upwards with r
    change (conj (X r-L r*α)*N r+conj α*(L r*(N r-α))).im=(conj (X r)*N r).im
    unfold L dynBFLog
    simp [Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.add_re,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  apply (show Tendsto (fun r=>s r/r^2*(conj (X r)*N r).im) atTop (𝓝 (conj β*α).im)
    by simpa only [one_mul] using S.mul J).congr'
  filter_upwards [sn,eventually_gt_atTop (0:ℝ)] with r sr rp
  exact (homogeneous_BF_current_identity rp sr ψ η).symm

structure HomogeneousAdvancedTrace (R:ℝ) (s τ:ℝ→ℝ) (z:ℂ)
    (ψ η b c:ℝ→ℂ) (bH cH:ℂ):Prop where
  size : Tendsto b (𝓝[>]R) (𝓝 bH)
  gradient : Tendsto c (𝓝[>]R) (𝓝 cH)
  field : ∀ᶠ r:ℝ in 𝓝[>]R,ψ r=Complex.exp (z*(τ r:ℂ))*b r
  normal : ∀ᶠ r:ℝ in 𝓝[>]R,η r=Complex.exp (z*(τ r:ℂ))*(z*b r+(s r:ℂ)*c r)

theorem homogeneous_growing_tip_current {R:ℝ} {s τ:ℝ→ℝ} {z:ℂ}
    {ψ η b c:ℝ→ℂ} {bH cH:ℂ} (T:HomogeneousAdvancedTrace R s τ z ψ η b c bH cH)
    (speed:Tendsto s (𝓝[>]R) (𝓝 0)) (opt:Tendsto τ (𝓝[>]R) atBot) (zp:0<z.re):
    Tendsto (homogeneousCurrent ψ η) (𝓝[>]R) (𝓝 0):=by
  have h:=actual_optical_factor_zero opt zp
  have v:Tendsto ψ (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>Complex.exp (z*(τ r:ℂ))*b r) (𝓝[>]R) (𝓝 0)
      by simpa only [zero_mul] using h.mul T.size).congr'
    exact T.field.mono (fun _ e=>e.symm)
  have n:Tendsto η (𝓝[>]R) (𝓝 0):=by
    have s0:Tendsto (fun r=>(s r:ℂ)) (𝓝[>]R) (𝓝 0):=by
      simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp speed
    apply (show Tendsto
      (fun r=>Complex.exp (z*(τ r:ℂ))*(z*b r+(s r:ℂ)*c r)) (𝓝[>]R) (𝓝 0)
      by simpa only [zero_mul] using h.mul ((T.size.const_mul z).add (s0.mul T.gradient))).congr'
    exact T.normal.mono (fun _ e=>e.symm)
  have e:=Complex.continuous_im.continuousAt.tendsto.comp
    ((Complex.continuous_conj.continuousAt.tendsto.comp v).mul n)
  change Tendsto (fun r=>(conj (ψ r)*η r).im) _ _
  simpa only [Function.comp_def,map_zero,mul_zero,Complex.zero_im] using e

theorem homogeneous_axis_tip_current {R:ℝ} {s τ:ℝ→ℝ} {z:ℂ}
    {ψ η b c:ℝ→ℂ} {bH cH:ℂ} (T:HomogeneousAdvancedTrace R s τ z ψ η b c bH cH)
    (speed:Tendsto s (𝓝[>]R) (𝓝 0)) (iz:z.re=0):
    Tendsto (homogeneousCurrent ψ η) (𝓝[>]R) (𝓝 (z.im*Complex.normSq bH)):=by
  have s0:Tendsto (fun r=>(s r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp speed
  have e: Tendsto (fun r=>conj (b r)*(z*b r+(s r:ℂ)*c r)) (𝓝[>]R) (𝓝 (conj bH*(z*bH+(0:ℂ)*cH))):=
    (Complex.continuous_conj.continuousAt.tendsto.comp T.size).mul
      ((T.size.const_mul z).add (s0.mul T.gradient))
  have j:=Complex.continuous_im.continuousAt.tendsto.comp e
  have limit:(conj bH*(z*bH+(0:ℂ)*cH)).im=z.im*Complex.normSq bH:=by
    simp [Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.add_re,Complex.conj_re,Complex.conj_im,
      Complex.normSq_apply,iz]
    ring
  rw [limit] at j
  apply j.congr'
  filter_upwards [T.field,T.normal] with r ef en
  change (conj (b r)*(z*b r+(s r:ℂ)*c r)).im=(conj (ψ r)*η r).im
  rw [ef,en,map_mul]
  have h:conj (Complex.exp (z*(τ r:ℂ)))*Complex.exp (z*(τ r:ℂ))=1:=by
    rw [mul_comm]
    exact clock_unit z iz (τ r)
  apply congrArg Complex.im
  symm
  calc
    _ = (conj (Complex.exp (z*(τ r:ℂ)))*Complex.exp (z*(τ r:ℂ)))*
      (conj (b r)*(z*b r+(s r:ℂ)*c r)):=by ring
    _ = _ :=by rw [h,one_mul]

theorem actual_homogeneous_robin_offaxis_exclusion {P:PhysicalWeylProblem}
    (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r)
    {z:ℂ} (zp:0<z.re) (zi:z.im≠0) {κ:ℝ} {α:ℂ}
    {ψ η b c:ℝ→ℂ} {bH cH:ℂ}
    (H:OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) ψ η)
    (BF:HomogeneousBFTrace P.mu P.s ψ η α ((κ:ℂ)*α))
    (tip:HomogeneousAdvancedTrace P.R P.s τ z ψ η b c bH cH):
    ∀r>P.R,ψ r=0∧η r=0:=by
  have rows:=actual_homogeneous_real_optical_rows B H
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have opt:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio clock
  have ir:=homogeneous_growing_tip_current tip sl opt zp
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have UV:=homogeneous_strong_BF_UV_current B.mupos S
    ((eventually_gt_atTop P.R).mono (fun r hr=>(T.speed r hr).ne')) BF
  have eq:(conj ((κ:ℂ)*α)*α).im=0:=by
    simp [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [eq] at UV
  have qn:(z^2).im≠0:=by
    rw [pow_two,Complex.mul_im,show z.re*z.im+z.im*z.re=2*z.re*z.im by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) zp.ne') zi
  exact homogeneous_offaxis_zero_current_exclusion rows T.speed qn ir UV

#print axioms homogeneous_strong_BF_UV_current
#print axioms homogeneous_axis_tip_current
#print axioms actual_homogeneous_robin_offaxis_exclusion
end AdS4CFT3.Scalar.Thermal.Homogeneous
