import AdS4CFT3.DiskQESAngularInfiniteCubicSourceContinuity
import AdS4CFT3.DiskQESAngularCompactSliceContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Actual axisymmetric cubic moment of the infinite physical source

Even an entirely positive-frequency leading real graph
can generate a genuine zero-mode through nonlinear
mixing. Average the actual cubic radial current over the
physical angular circle. Its true derivative is the mean
of the actual strong radial cubic source, justified by a
compact-strip parameter-integral bound on that derivative.
The zero-mode regular radial slope is this mean current
divided by the true positive radial Jacobi weight.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def actualCubicMeanCurrent (h : ℝ→ℝ→ℝ) (t : ℝ) :=
  (∫φ in (0:ℝ)..2*π,cubicWeakMultiplier h (t,φ)*linearRadial h t φ)/(2*π)

def actualCubicMeanSlope (h : ℝ→ℝ→ℝ) (t : ℝ) :=
  actualCubicMeanCurrent h t/radialWeight t

theorem actual_cubic_radial_angular_continuous {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    Continuous (fun φ=>cubicWeakMultiplier h (t,φ)*linearRadial h t φ) := by
  have R:Continuous (graphRadial h t):=continuous_iff_continuousAt.mpr fun φ=>(H.pφ t T φ).continuousAt
  have A:Continuous (graphAngular h t):=continuous_iff_continuousAt.mpr fun φ=>(H.qφ t T φ).continuousAt
  unfold cubicWeakMultiplier fullQuad quadratic measuredGraphR measuredGraphA linearRadial
  exact (((((R.pow 2).const_mul (radialWeight t)).add ((A.pow 2).const_mul (angularWeight t))).div_const 2).const_mul (t^2)).mul
    (R.const_mul (radialWeight t))

theorem infinite_actual_cubic_mean_current_derivative {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (actualCubicMeanCurrent (infiniteClosedGraph n α j))
      ((∫φ in (0:ℝ)..2*π,infiniteCubicSourceR n α j t φ)/(2*π)) t := by
  let h:=infiniteClosedGraph n α j
  let r:=t/2
  let s:=(t+1)/2
  let d:=(t+3)/4
  let J:=Icc r s
  let K:=Icc (0:ℝ) (2*π)
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  let F:=fun u φ=>cubicWeakMultiplier h (u,φ)*linearRadial h u φ
  let V:=infiniteCubicSourceR n α j
  have R:0<r:=by dsimp [r];linarith only [T.1]
  have RS:r≤s:=by dsimp [r,s];linarith only [T.1]
  have SD:s<d:=by dsimp [s,d];linarith only [T.2]
  have D:d<1:=by dsimp [d];linarith only [T.2]
  have Z:∀u∈J,u∈Ioo (0:ℝ) 1:=fun u U=>⟨R.trans_le U.1,U.2.trans_lt (SD.trans D)⟩
  have U:J∈𝓝 t:=Icc_mem_nhds (by dsimp [r];linarith only [T.1]) (by dsimp [s];linarith only [T.2])
  have T0:t∈J:=mem_of_mem_nhds U
  have U0:∀ᶠu in 𝓝 t,u∈J:=U
  have VC:ContinuousOn (fun q:ℝ×ℝ=>V q.1 q.2) (J×ˢ univ):=
    (actual_infinite_cubic_source_continuous_on_strip H α R RS SD D).1
  obtain ⟨m,E⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (VC.mono (show J×ˢK⊆J×ˢuniv from fun x X=>⟨X.1,mem_univ _⟩))
  have Cx:Continuous (V t):=compact_joint_angle_slice (VC.mono (show Icc t t ×ˢ univ⊆J×ˢuniv from
    fun x X=>⟨(show x.1=t from le_antisymm X.1.2 X.1.1).symm ▸ T0,X.2⟩))
  have FC:∀u∈J,Continuous (F u):=fun u U=>actual_cubic_radial_angular_continuous (infinite_closed_graph_actual_jets H α) (Z u U)
  have FI:Integrable (F t) μ:=(FC t T0).continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=(0:ℝ)) (b:=2*π)) |>.mono_set Ioc_subset_Icc_self
  have L:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=V) (bound:=fun _=>m) U
    (U0.mono (fun u X=>(FC u X).aestronglyMeasurable)) FI Cx.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) (2*π)) measurableSet_Ioc] with φ X
        intro u Y;exact E (u,φ) ⟨Y,Ioc_subset_Icc_self X⟩)
    (by dsimp [μ];simp)
    (ae_of_all _ fun φ u X=>actual_infinite_cubic_radial_current_derivative H α (Z u X) φ)
  have L0:=L.2.div_const (2*π)
  unfold actualCubicMeanCurrent
  simpa only [intervalIntegral.integral_of_le (show (0:ℝ)≤2*π by positivity),F,V,μ] using L0

theorem infinite_actual_cubic_mean_slope_derivative {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (actualCubicMeanSlope (infiniteClosedGraph n α j))
      (((∫φ in (0:ℝ)..2*π,infiniteCubicSourceR n α j t φ)/(2*π)*radialWeight t-
        actualCubicMeanCurrent (infiniteClosedGraph n α j) t*(-2/t^3))/(radialWeight t)^2) t := by
  have P:HasDerivAt radialWeight (-2/t^3) t:=jacobi_radial_weight_d T
  exact (infinite_actual_cubic_mean_current_derivative H α T).fun_div P (div_pos (ang_pos T) (sq_pos_of_pos T.1)).ne'

theorem actual_cubic_mean_slope_energy_bound {h : ℝ→ℝ→ℝ}
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |actualCubicMeanSlope h t|≤t^2*B*sqrt (2*B)/sqrt (radialWeight t) ∧
      radialWeight t*(actualCubicMeanSlope h t)^2≤2*B^3*t^4 := by
  let p:=radialWeight t
  have P:0<p:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have L:|actualCubicMeanCurrent h t|≤t^2*B*sqrt p*sqrt (2*B):=by
    have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
      (f:=fun φ=>cubicWeakMultiplier h (t,φ)*linearRadial h t φ)
      (C:=t^2*B*sqrt p*sqrt (2*B)) (fun φ _=>by
        have K:=cubic_weak_multiplier_bound D (x:=(t,φ)) T
        have A:cubicWeakMultiplier h (t,φ)≤t^2*B:=mul_le_mul_of_nonneg_left (D (t,φ) T) (sq_nonneg _)
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg K.1]
        have F:=mul_le_mul A (bounded_quad_linear_radial_current B0 D T φ) (abs_nonneg _) (mul_nonneg (sq_nonneg _) B0)
        exact F.trans_eq (by ring))
    rw [sub_zero,abs_of_nonneg (by positivity : 0≤2*π),Real.norm_eq_abs] at E
    unfold actualCubicMeanCurrent
    rw [abs_div,abs_of_pos two_pi_pos]
    exact (div_le_iff₀ two_pi_pos).mpr E
  have E:|actualCubicMeanSlope h t|≤t^2*B*sqrt (2*B)/sqrt p:=by
    unfold actualCubicMeanSlope
    rw [abs_div,abs_of_pos P]
    apply (div_le_iff₀ P).mpr
    calc
      _≤t^2*B*sqrt p*sqrt (2*B):=L
      _=_:=by
        field_simp [(sqrt_pos.mpr P).ne']
        rw [show B*2=2*B by ring]
        linear_combination (t^2*B*sqrt (2*B))*(sq_sqrt P.le)
  refine ⟨E,?_⟩
  have A:0≤t^2*B*sqrt (2*B)/sqrt p:=by positivity
  have F:|actualCubicMeanSlope h t|^2≤(t^2*B*sqrt (2*B)/sqrt p)^2:=(sq_le_sq₀ (abs_nonneg _) A).mpr E
  rw [sq_abs,div_pow,mul_pow,mul_pow,sq_sqrt (mul_nonneg (by norm_num) B0),sq_sqrt P.le] at F
  have G:=mul_le_mul_of_nonneg_left F P.le
  change p*(actualCubicMeanSlope h t)^2≤_
  calc
    _≤p*((t^2)^2*B^2*(2*B)/p):=G
    _=_:=by field_simp [P.ne'] <;>ring

#print axioms infinite_actual_cubic_mean_current_derivative
#print axioms actual_cubic_mean_slope_energy_bound
end AdS4CFT3.DiskQES.Angular
