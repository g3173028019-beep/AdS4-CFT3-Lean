import AdS4CFT3.HydroElectricRNDyonicExteriorEinstein
import AdS4CFT3.HydroElectricRNDyonicCutoffGeometry
import AdS4CFT3.HydroElectricRNDyonicThermalDictionary
/-!
# Both measured fluxes for one and the same Einstein–Maxwell boundary solution

This bridge uses the actual derivative of the inverse induced metric
contracted with its extrinsic curvature, and the actual bulk raised
Maxwell flux. Thus the limiting P and J in the heat measurement do
not stand for assigned scalar functions independent of the solution.
-/
noncomputable section
set_option maxHeartbeats 345000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Flow Stationary Membrane
namespace Calorimetry

def stress (h n b:ℝ) (v j E Z:ℂ) (r:ℝ):ℂ:=
  let U:=black h n b r;let p:=U1 h n b r
  let k:=Uplift.H h n b v j E Z;let slope:=deriv k r
  planar (deriv (Cutoff.BY r U p (k r) slope 1) 0) (deriv (Cutoff.BY r U p (k r) slope 2) 0)

theorem finite_radius_readout {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r) (v E Z:ℂ)
    (H:balanced (entropy h) (temperature h n b) n b E Z v):
    let j:=ohm n b E v
    stress h n b v j E Z r=UV.BY h n b v j E Z (distance h r):=by
  let u:=distance h r;let j:=ohm n b E v;let k:=UV.metric h n b v j E Z
  obtain ⟨C,X,D⟩:=Uplift.chart hp hr
  have rp:=hp.trans hr;have fp:0<f h n b u:=mul_pos C.1 (ell_pos hp hot ⟨C.1.le,C.2.le⟩)
  have U:=actual_lapse hp rp n b;have up:0<black h n b r:=U ▸ mul_pos (sq_pos_of_pos rp) fp
  have sq:Real.sqrt (black h n b r)=r*Real.sqrt (f h n b u):=by
    rw [←U,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq rp.le]
  have K:HasDerivAt k (deriv k u) u:=(UV.external_metric hp hot E Z v H ⟨C.1,C.2.le⟩).1.hasDerivAt
  have V:=K.scomp r D
  have A:=((hasDerivAt_id' r).ofReal_comp.fun_pow 2).fun_mul V
  change HasDerivAt (Uplift.H h n b v j E Z) _ r at A
  have shape:deriv (Uplift.H h n b v j E Z) r-2*Uplift.H h n b v j E Z r/(r:ℂ)=deriv k u:=by
    rw [A.deriv];unfold Uplift.H
    simp only [Complex.real_smul,id_eq,Function.comp_apply];push_cast;dsimp only [u,k,j]
    field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;>ring
  let k':=deriv (Uplift.H h n b v j E Z) r;let H0:=Uplift.H h n b v j E Z r
  have t:=Cutoff.boundary_stress rp up (U1 h n b r) H0 k' 1 (Or.inl rfl)
  have s:=Cutoff.boundary_stress rp up (U1 h n b r) H0 k' 2 (Or.inr rfl)
  have measured:stress h n b v j E Z r=(r^3/Real.sqrt (black h n b r):ℝ)*(k'-2*H0/(r:ℂ)):=by
    change planar (deriv (Cutoff.BY r (black h n b r) (U1 h n b r) H0 k' 1) 0)
      (deriv (Cutoff.BY r (black h n b r) (U1 h n b r) H0 k' 2) 0)=_
    rw [t.deriv,s.deriv];apply Complex.ext <;>
      simp [planar,Cutoff.xy,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im] <;>ring
  dsimp only;rw [measured,shape,←UV.cutoff_energy hp hot E Z v H C,sq,X]
  push_cast;dsimp only [k,j,u];field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr fp).ne'] <;>ring

theorem stress_limit {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v E Z:ℂ)
    (H:balanced (entropy h) (temperature h n b) n b E Z v):
    Tendsto (stress h n b v (ohm n b E v) E Z) atTop (𝓝 (Dictionary.rawEnergy h n b v E Z)):=by
  apply (Dictionary.boundary_energy_accounting hp hot E Z v).1.congr'
  filter_upwards [eventually_gt_atTop h] with r hr using (finite_radius_readout hp hot hr v E Z H).symm

/-- Data supplied by the laboratory: positive T, chemical potential,
finite nonzero B, and two independent infinitesimal plane sources. -/
theorem hot_grand_canonical {T b:ℝ} (tp:0<T) (bn:b≠0) (μ:ℝ) (E Z:ℂ):
    let h:=horizon T μ b;let n:=μ*h;let s:=entropy h
    let v:=velocity s T n b E Z
    Dictionary.transportJ h n b v E Z=(n/b:ℝ)*rot E+(s*T/b:ℝ)*rot Z ∧
    Dictionary.transportQ h n b v E Z=(s*T/b:ℝ)*rot E+
      (T:ℂ)*DCExperiment.channel (DCExperiment.kLong s T n b) (DCExperiment.kHallBar s T n b) Z:=by
  let h:=horizon T μ b
  have hc:=horizon_spec tp μ b
  have time:temperature h (μ*h) b=T:=((chart_matches hc.1 μ b).1).symm.trans hc.2
  have hot:0<temperature h (μ*h) b:=by rwa [time]
  let n:=μ*h;let s:=entropy h
  let claim:=fun t:ℝ=>let v:=velocity s t n b E Z
    Dictionary.transportJ h n b v E Z=(n/b:ℝ)*rot E+(s*t/b:ℝ)*rot Z ∧
    Dictionary.transportQ h n b v E Z=(s*t/b:ℝ)*rot E+
      (t:ℂ)*DCExperiment.channel (DCExperiment.kLong s t n b) (DCExperiment.kHallBar s t n b) Z
  change claim T
  have R:claim (temperature h n b):=Dictionary.physical_transport hc.1 hot bn E Z
  exact Eq.mp (congrArg claim time) R

end Calorimetry
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
