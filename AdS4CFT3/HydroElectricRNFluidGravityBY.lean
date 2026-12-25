import AdS4CFT3.HydroElectricRNFluidGravityTensor

/-!
# Brown--York shear readout of the charged fluid/gravity tensor solution

Raising an index before taking the limit cancels the metric-algebra
part of δKᵢⱼ. A second cancellation with the tangential derivative
of the boosted normal is essential: omitting it produces a divergent
boundary shear. The complete finite-radius traceless flux gives
η=r_h² in units 16πG₄=1, independent of the subextremal charge at
fixed horizon area. Intrinsic curvature counterterms are beyond the
one-boundary-derivative order considered here.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Tensor

def metricShear (a h σ r:ℝ) := 2*r^2*areal a h r*σ
def normalRadial (a h r:ℝ) := r*Real.sqrt (black a (h/r))
def normalTilt (a h σ r:ℝ) := σ/(r*Real.sqrt (black a (h/r)))

/-- K_xy from the radial change of the induced metric and the
symmetrized boundary derivative of the charge-brane unit normal. -/
def cutoffK (a h σ r:ℝ) :=
  normalRadial a h r/2*deriv (metricShear a h σ) r+r^2*normalTilt a h σ r

def mixedK (a h σ r:ℝ) := cutoffK a h σ r/r^2-
  metricShear a h σ r/r^4*(r*normalRadial a h r)

def byShear (a h σ r:ℝ) := -2*r^3*mixedK a h σ r

theorem black_positive {a u:ℝ} (hot:a<3) (hs:u∈Ico (0:ℝ) 1) : 0<black a u :=
  (factor a u).symm ▸ mul_pos (sub_pos.mpr hs.2) (regularizer_positive hot ⟨hs.1,hs.2.le⟩)

theorem metric_derivative {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h≤r) (σ:ℝ) :
    HasDerivAt (metricShear a h σ) ((4*r*areal a h r-2*kernel a (h/r))*σ) r := by
  apply (((((hasDerivAt_id' r).fun_pow 2).const_mul 2).fun_mul (areal_derivative hot hp hr)).mul_const σ).congr_deriv
  field_simp [(hp.trans_le hr).ne'];ring

/-- Exact finite-cutoff expression, not only an inferred normalizable
coefficient of a formally expanded metric in EF gauge. -/
theorem finite_brown_york {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h<r) (σ:ℝ) :
    byShear a h σ r= -2*h^2*σ/Real.sqrt (black a (h/r)) := by
  have rp:=hp.trans hr;let f:=black a (h/r);let n:=Real.sqrt f;let k:=kernel a (h/r)
  have u:h/r∈Ico (0:ℝ) 1 := ⟨(div_pos hp rp).le,(div_lt_one rp).mpr hr⟩
  have fp:0<f := black_positive hot u;have np:0<n := Real.sqrt_pos_of_pos fp
  have flux:f*k=1-(h/r)^2 := by
    have e:=regular_flux hot (show h/r∈Icc (0:ℝ) 1 from ⟨u.1,u.2.le⟩)
    rw [(profile_derivative hot ⟨u.1,u.2.le⟩).deriv] at e;exact e
  have norm:n^2=f := Real.sq_sqrt fp.le
  unfold byShear mixedK cutoffK;rw [(metric_derivative hot hp hr.le σ).deriv];unfold metricShear normalRadial normalTilt
  change -2*r^3*((r*n/2*((4*r*areal a h r-2*k)*σ)+r^2*(σ/(r*n)))/r^2-
    2*r^2*areal a h r*σ/r^4*(r*(r*n)))= -2*h^2*σ/n
  field_simp [rp.ne',np.ne'] at flux ⊢
  linear_combination (norm:=ring) 2*σ*flux + 2*r^2*σ*k*norm

theorem brown_york_limit {a h:ℝ} (hot:a<3) (hp:0<h) (σ:ℝ) :
    Tendsto (byShear a h σ) atTop (𝓝 (-2*h^2*σ)) := by
  have z:Tendsto (fun r:ℝ=>h/r) atTop (𝓝 0) := by simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul h
  have c:Continuous (black a) := by unfold black;fun_prop
  have b:Tendsto (fun r:ℝ=>black a (h/r)) atTop (𝓝 1) := by simpa [black,Function.comp_def] using (c.tendsto 0).comp z
  have n:=Real.continuous_sqrt.continuousAt.tendsto.comp b
  simp only [Real.sqrt_one] at n
  have E:= (tendsto_const_nhds (x:=(-2*h^2*σ:ℝ))).div n one_ne_zero
  rw [div_one] at E;apply E.congr'
  filter_upwards [eventually_gt_atTop h] with r hr;exact (finite_brown_york hot hp hr σ).symm

theorem shear_entropy_ratio {h:ℝ} (hp:0<h) : h^2/(4*Real.pi*h^2)=1/(4*Real.pi) := by
  field_simp [hp.ne',Real.pi_ne_zero]

end AdS4CFT3.Planar.Hydro.FluidGravity.Tensor
