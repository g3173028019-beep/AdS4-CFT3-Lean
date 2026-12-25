import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureBoundary
import Mathlib.Analysis.Calculus.FDeriv.Extend
/-!
# Actual gauge normal coefficients at the conformal boundary

The global component solution supplies actual one-sided
derivatives of both gauge potentials at x=0. The derivative
traces follow from their exact interior transport slopes
and continuous boundary extensions. The raw generalized-μ
Maxwell Ward coefficient is consequently an actual result,
not merely an imported printed formula.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

lemma nhdsGT_in_Ico : Ico (0:ℝ) 1∈𝓝[>](0:ℝ):=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
    with x (X:0<x) Y
  exact ⟨X.le,Y⟩

lemma nhdsGT_in_Ioo : Ioo (0:ℝ) 1∈𝓝[>](0:ℝ):=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
    with x (X:0<x) Y
  exact ⟨X,Y⟩

lemma endLeft_Ico_le : 𝓝[>](0:ℝ)≤𝓝[Ico (0:ℝ) 1](0:ℝ):=by
  rw [nhdsWithin]
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr nhdsGT_in_Ico)

lemma endLeft_Ico {G:ℝ→ℂ} (C:ContinuousOn G (Ico 0 1)):
    Tendsto G (𝓝[>](0:ℝ)) (𝓝 (G 0)):=
  (C 0 (by norm_num)).tendsto.mono_left endLeft_Ico_le

/-- The exact interior slope, with a continuous extension, gives
a true right derivative at x=0. -/
theorem boundary_derivative {G D:ℝ→ℂ}
    (C:ContinuousOn G (Ico 0 1)) (E:ContinuousOn D (Ico 0 1))
    (H:∀x∈Ioo (0:ℝ) 1,HasDerivAt G (D x) x):
    HasDerivWithinAt G (D 0) (Ici 0) 0:=by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (s:=Ioo (0:ℝ) 1)
    (fun x X=>(H x X).differentiableAt.differentiableWithinAt)
    ((C 0 (by norm_num)).mono Ioo_subset_Ico_self) nhdsGT_in_Ioo
  apply (endLeft_Ico E).congr'
  filter_upwards [nhdsGT_in_Ioo] with x X
  exact (H x X).deriv.symm

def quadTdGauge (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  -A.V u+(A.a:ℂ)*quadY A z u-(A.a:ℂ)/2*quadMetric A z u

lemma quadTdGaugeC {A:Input} (O:InputOK A) (z:FreeData):
    ContinuousOn (quadTdGauge A z) (Ico 0 1):=
  (O.VC.neg.add ((quadYC O z).const_mul (A.a:ℂ))).sub ((quadMetricC O z).const_mul ((A.a:ℂ)/2))

theorem quadrature_gauge_boundary_derivatives {A:Input} (O:InputOK A) (z:FreeData):
    HasDerivWithinAt (quadTimeGauge A z) (quadTdGauge A z 0) (Ici 0) 0 ∧
    HasDerivWithinAt (quadL A z) (quadLd A z 0) (Ici 0) 0:=by
  refine ⟨boundary_derivative (quadTimeGaugeC O z) (quadTdGaugeC O z) ?_,
    boundary_derivative (quadLC O z) (quadLdC O z) (fun u U=>quadLD O z U)⟩
  intro u U
  exact (quadrature_actual_jet O z U).td

theorem scaled_gauge_boundary_ward {A:Input} (O:InputOK A) {M:BoundaryMetric}
    {G:BoundaryGauge} (B:BoundaryRows A M G):
    let z:=boundaryFree M G
    let Jt:=quadTdGauge A z 0
    let Jx:=quadLd A z 0
    (A.q:ℂ)*Jx+A.w*Jt=(A.a:ℂ)*((A.q:ℂ)*M.X+A.w/2*(M.S-M.T)):=by
  dsimp only
  have q0:(A.q:ℂ)≠0:=ofReal_ne_zero.mpr O.q0
  obtain ⟨S,Y,T,X,t,l⟩:=full_component_boundary O B
  unfold quadTdGauge quadLd
  change quadS A (boundaryFree M G) 0=M.S at S
  change quadY A (boundaryFree M G) 0=M.Y at Y
  change quadMetric A (boundaryFree M G) 0=M.T at T
  change quadX A (boundaryFree M G) 0=M.X at X
  rw [S,Y,T,X,B.f0]
  push_cast
  field_simp [q0]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
