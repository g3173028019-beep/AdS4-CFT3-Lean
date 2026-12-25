import AdS4CFT3.DiskQESAngularFinitePositiveModeAxisEnergy
import AdS4CFT3.DiskQESAngularFiniteModeRimHardySharp
import AdS4CFT3.DiskQESAngularPositiveModePhysicalExtension
import AdS4CFT3.DiskQESAngularActualPhasePairMeasuredEnergy

/-!
# Global height estimates directly from the true positive-mode energy
The product p w=t⁻⁴ yields 2q |v v′|≤p v′²+q²w v².
The true UV zero trace then implies a uniform full physical
height bound |v|²≤E_q/q with no assumed bound at the
degenerate axis. The sharper radial Hardy estimate yields
|v(t)|²≤(4/9)E_q t³ in the physical rim strip. These
are estimates on actual classical output modes and will
control uniform convergence given an additional physical
angular regularity norm.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_positive_mode_uniform_height_energy {q : ℕ} (Q : 0<q) {u : ℝ→ℝ}
    (U : radialC2 u) (L : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0))
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (q:ℝ)*(u t)^2≤∫x in Ioo (0:ℝ) 1,physicalClassicalModeDensity q u x := by
  let E:=∫x in Ioo (0:ℝ) 1,physicalClassicalModeDensity q u x
  have I:IntegrableOn (physicalClassicalModeDensity q u) (Ioo (0:ℝ) 1) volume:=R.add A
  let f:=fun x=>(q:ℝ)*(u x)^2
  have F:∀x∈Ioo (0:ℝ) 1,HasDerivAt f ((q:ℝ)*(2*u x*deriv u x)) x:=by
    intro x X
    apply (((U x X).1.hasDerivAt.pow 2).const_mul (q:ℝ)).congr_deriv
    ring
  have K:∀r∈Ioo (0:ℝ) t,f t-f r≤E:=by
    intro r rT
    have S:Icc r t⊆Ioo (0:ℝ) 1:=fun x X=>⟨rT.1.trans_le X.1,X.2.trans_lt T.2⟩
    have C:ContinuousOn (fun x=>(q:ℝ)*(2*u x*deriv u x)) (Icc r t):=by
      intro x X
      exact (continuousAt_const.mul ((continuousAt_const.mul (U x (S X)).1.continuousAt).mul
        (U x (S X)).2.continuousAt)).continuousWithinAt
    have I0:IntervalIntegrable (fun x=>(q:ℝ)*(2*u x*deriv u x)) volume r t:=C.intervalIntegrable_of_Icc rT.2.le
    have J0:=I.mono_set (fun x X=>S (Ioc_subset_Icc_self X))
    have J:IntervalIntegrable (physicalClassicalModeDensity q u) volume r t:=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le rT.2.le).mpr J0
    have B:(∫x in r..t,(q:ℝ)*(2*u x*deriv u x))≤∫x in r..t,physicalClassicalModeDensity q u x:=by
      apply intervalIntegral.integral_mono_on rT.2.le I0 J
      intro x X
      have P:=positive_mode_physical_product_bound Q (deriv u x) (u x) (S X)
      have D:deriv u x*u x≤|deriv u x*u x|:=le_abs_self _
      have B:=mul_le_mul_of_nonneg_left D (by positivity : 0≤2*(q:ℝ))
      unfold physicalClassicalModeDensity
      nlinarith only [P,B]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x X=>F x (S (by simpa only [uIcc_of_le rT.2.le] using X))) I0] at B
    rw [intervalIntegral.integral_of_le rT.2.le] at B
    apply B.trans
    apply setIntegral_mono_set I
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
      unfold physicalClassicalModeDensity
      exact add_nonneg (mul_nonneg (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le) (sq_nonneg _))
    · exact ae_of_all _ fun x X=>S (Ioc_subset_Icc_self X)
  have H:Tendsto (fun r=>f t-f r) (𝓝[>] (0:ℝ)) (𝓝 (f t)):=by
    have L0: Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0):=by
      unfold f
      simpa using (L.pow 2).const_mul (q:ℝ)
    simpa only [sub_zero] using tendsto_const_nhds.sub L0
  exact le_of_tendsto H (by filter_upwards [Ioo_mem_nhdsGT T.1] with r X; exact K r X)

theorem actual_positive_mode_rim_height_total_energy {q : ℕ} {u : ℝ→ℝ}
    (U : radialC2 u) (L : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0))
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume)
    {t : ℝ} (T : 0<t) (T1 : t≤1/2):
    (u t)^2≤(∫x in Ioo (0:ℝ) 1,physicalClassicalModeDensity q u x)*(4/9)*t^3 := by
  have B:=finite_radial_mode_actual_sharp_rim_height U L R T T1
  have AN:0≤∫x in Ioo (0:ℝ) 1,(q:ℝ)^2*angularWeight x*(u x)^2:=by
    apply setIntegral_nonneg measurableSet_Ioo
    intro x X
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le) (sq_nonneg _)
  unfold physicalClassicalModeDensity
  rw [integral_add R A]
  have D:=mul_le_mul_of_nonneg_right (show (∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv u x)^2)≤_ from
    le_add_of_nonneg_right AN) (by positivity : 0≤(4/9:ℝ)*t^3)
  nlinarith only [B,D]

#print axioms actual_positive_mode_uniform_height_energy
#print axioms actual_positive_mode_rim_height_total_energy
end AdS4CFT3.DiskQES.Angular
