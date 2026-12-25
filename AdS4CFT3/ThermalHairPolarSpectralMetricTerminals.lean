import AdS4CFT3.ThermalHairPolarSpectralMetricColumn
import AdS4CFT3.ThermalHairPolarUVTruePencil

/-!
# The subleading gravitational normal and faster angular source limit

The primitive for rH has derivative equal to the full first Euler
remainder, not r times an uncontrolled source. The special curved source
column improves both gravitational forces. Thus the normalizable shear
coefficient is analytic on the same frequency disk as the boundary
sources. The angular source approaches its terminal value with a
uniform r^{-7/4} error, needed when subtracting the longitudinal momentum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real MeasureTheory UniformBoundary
open scoped Topology

variable {Ω : Set ℂ} {c M L : ℝ} {q : ℝ→Geo} {γ lam : ℂ} {y : ℂ→ℝ→Cell}

def shearCut (y : ℂ→ℝ→Cell) (r : ℝ) (z : ℂ) :=(r:ℂ)*y z r 0

theorem WindowFlow.shear_jet (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (hz : z∈Ω) {r : ℝ} (h : c≤r) :
    HasDerivAt (fun t=>shearCut y t z) (cutRemainder q γ lam y r z 0) r := by
  have rp:=zero_lt_one.trans (F.cutoff.trans_le h)
  have x:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  apply (x.fun_mul (hasDerivAt_pi.mp (F.radial z hz r h) 0)).congr_deriv
  change 1*y z r 0+(r:ℂ)*((r:ℂ)⁻¹*(-y z r 0+cutRemainder q γ lam y r z 0))=_
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;> ring

structure MetricWindow (Ω : Set ℂ) (d A : ℝ) (q : ℝ→Geo) (γ lam : ℂ) (y : ℂ→ℝ→Cell) : Prop where
  cutoff : 1<d
  nonneg : 0≤A
  force : ∀z∈Ω,∀r,d≤r →
    ‖cutRemainder q γ lam y r z 0‖≤A/r^(7/4:ℝ) ∧
    ‖cutRemainder q γ lam y r z 2‖≤A/r^(7/4:ℝ)
  shear : CommonNormal Ω d (shearCut y) (fun r z=>cutRemainder q γ lam y r z 0) (fun r=>A*r^(-(7/4):ℝ))
  area : CommonNormal Ω d (angularTrace y) (fun r z=>cutRemainder q γ lam y r z 2/(r:ℂ)) (fun r=>A*r^(-(11/4):ℝ))

theorem WindowFlow.metric_window (F : WindowFlow Ω c M L q γ lam y) (Q : Tendsto q atTop (𝓝 ads))
    (x0 : ∀ᶠ r : ℝ in atTop,q r 0=(r:ℂ)⁻¹) (T : ℝ) (domain : ∀z∈Ω,‖z‖≤T) :
    ∃d A : ℝ,c≤d ∧ MetricWindow Ω d A q γ lam y := by
  obtain ⟨A,ap,H⟩:=F.harmonic_metric_force Q x0 T domain
  obtain ⟨b,B⟩:=eventually_atTop.mp H
  let d:=max c b;have cd:c≤d:=le_max_left ..
  have dp:0<d:=zero_lt_one.trans (F.cutoff.trans_le cd)
  have cap (z : ℂ) (hz : z∈Ω) (r : ℝ) (h : d≤r) :=B r ((le_max_right ..).trans h) z hz
  refine ⟨d,A,cd,F.cutoff.trans_le cd,ap,fun z hz r h=>cap z hz r h,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact fun z hz r h=>F.shear_jet hz (cd.trans h)
  · intro z hz r h
    simpa only [cutRemainder,Real.rpow_neg (dp.trans_le h).le,div_eq_mul_inv] using (cap z hz r h).1
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(7/4):ℝ)< -1) dp).const_mul _
  · exact fun z hz r h=>(F.subtracted_jets hz (cd.trans h)).1
  · intro z hz r h;have rp:=dp.trans_le h
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    apply (div_le_div_of_nonneg_right (cap z hz r h).2 rp.le).trans_eq
    rw [Real.rpow_neg rp.le,show (11/4:ℝ)=7/4+1 by norm_num,Real.rpow_add rp,Real.rpow_one];ring
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(11/4):ℝ)< -1) dp).const_mul _

theorem MetricWindow.strong_metric_error {d A : ℝ} (W : MetricWindow Ω d A q γ lam y) {z : ℂ} (hz : z∈Ω)
    {r : ℝ} (e : d≤r) :
    ‖shearCut y r z-terminal (shearCut y) z‖≤(4*A/3)/r^(3/4:ℝ) ∧
    ‖angularTrace y r z-terminal (angularTrace y) z‖≤(4*A/7)/r^(7/4:ℝ) := by
  have rp:=zero_lt_one.trans (W.cutoff.trans_le e)
  have m:=W.shear.uniform_error hz e
  have a:=W.area.uniform_error hz e
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-(7/4):ℝ)< -1) rp] at m
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-(11/4):ℝ)< -1) rp] at a
  constructor
  · rw [norm_sub_rev];apply m.trans_eq
    rw [show (-(7/4):ℝ)+1= -(3/4:ℝ) by norm_num,Real.rpow_neg rp.le];ring
  · rw [norm_sub_rev];apply a.trans_eq
    rw [show (-(11/4):ℝ)+1= -(7/4:ℝ) by norm_num,Real.rpow_neg rp.le];ring

theorem MetricWindow.holomorphic_shear {d A : ℝ} (W : MetricWindow Ω d A q γ lam y) (o : IsOpen Ω)
    (finite : ∀ᶠ r in atTop,DifferentiableOn ℂ (fun z=>y z r) Ω) {z₀ : ℂ} (e : z₀∈Ω) :
    AnalyticAt ℂ (terminal (shearCut y)) z₀ ∧
      TendstoLocallyUniformlyOn (fun r=>deriv (shearCut y r)) (deriv (terminal (shearCut y))) atTop Ω := by
  have d':∀ᶠ r in atTop,DifferentiableOn ℂ (shearCut y r) Ω:=by
    filter_upwards [finite] with r h
    exact (show DifferentiableOn ℂ (fun z=>y z r 0) Ω from fun z p=>(differentiableWithinAt_pi.mp (h z p)) 0).const_mul _
  obtain ⟨a,b⟩:=W.shear.spectral_limit o d'
  exact ⟨a.analyticAt (o.mem_nhds e),b⟩

#print axioms WindowFlow.metric_window
#print axioms MetricWindow.holomorphic_shear
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
