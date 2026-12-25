import AdS4CFT3.BulkDiskRTMetricResponse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# UV-finite integrated RT area response on the perturbed hemispherical wedge

For f(Rt)=1+η t² s(t) with continuous s, compute the first derivative
of the *actual*, vacuum-subtracted induced area. The same cutoff on
both graphs is essential. Rationalization yields a continuous
integrand even at t=0 and the north pole; it also controls the
parameter neighborhood uniformly where the spatial metric stays
positive. There is no differentiation of a divergent bare area.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular
open AnnularRT

def sizeFactor (s : ℝ→ℝ) (η t : ℝ) := 1+η*t^2*s t
def rawRT (s : ℝ→ℝ) (η t : ℝ) :=
  (sqrt ((1+η*t^2*s t)*(1+η*t^4*s t))-1)/t^2
def responseKernel (s : ℝ→ℝ) (η t : ℝ) :=
  ((1+t^2)*s t+η*t^4*(s t)^2)/(1+sqrt ((1+η*t^2*s t)*(1+η*t^4*s t)))
def responseArea (s : ℝ→ℝ) (η : ℝ) := ∫t in (0:ℝ)..1,rawRT s η t
def responseValue (s : ℝ→ℝ) := ∫t in (0:ℝ)..1,((1+t^2)*s t)/2

theorem true_subtraction {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (s : ℝ→ℝ) (η : ℝ) :
    fgDensity t (sizeFactor s η t) 0 0-fgDensity t 1 0 0=rawRT s η t := by
  have arg (u : ℝ) : fgRootArg t u 0 0=u*(1-t^2+u*t^2) := by simp [fgRootArg,ang]; ring
  unfold fgDensity rawRT; rw [arg,arg]
  have E : sizeFactor s η t*(1-t^2+sizeFactor s η t*t^2)=(1+η*t^2*s t)*(1+η*t^4*s t) := by unfold sizeFactor; ring
  rw [E]; simp; ring

theorem kernel_identity {t η : ℝ} {s : ℝ→ℝ} (T : 0<t) (F : 0≤(1+η*t^2*s t)*(1+η*t^4*s t)) :
    rawRT s η t=η*responseKernel s η t := by
  let w:=sqrt ((1+η*t^2*s t)*(1+η*t^4*s t))
  have D : 0<1+w := by dsimp [w]; positivity
  have H : w^2=(1+η*t^2*s t)*(1+η*t^4*s t) := sq_sqrt F
  unfold rawRT responseKernel; change (w-1)/t^2=η*(((1+t^2)*s t+η*t^4*(s t)^2)/(1+w))
  field_simp [T.ne',D.ne']; nlinarith only [H]

theorem uniform_metric_neighborhood {s : ℝ→ℝ} (C : Continuous s) :
    ∀ᶠ η in 𝓝 (0:ℝ),∀t∈Icc (0:ℝ) 1,0<1+η*t^2*s t ∧ 0<1+η*t^4*s t := by
  obtain ⟨B,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (C.continuousOn (s:=Icc (0:ℝ) 1))
  let k:=1+|B|
  have kp : 0<k := by dsimp [k]; positivity
  have n : 0<1/k := by positivity
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr n) n] with η E
  intro t T
  have e : |η|<1/k := abs_lt.mpr E
  have b : |s t|≤k := by have J:=bd t T; rw [Real.norm_eq_abs] at J; exact J.trans (by dsimp [k]; linarith [le_abs_self B])
  have power (m:ℕ) : |t^m|≤1 := by rw [abs_of_nonneg (pow_nonneg T.1 m)]; exact pow_le_one₀ T.1 T.2
  have prod (m:ℕ) : |η*t^m*s t|<1 := calc
    _= |η| * (|t^m| * |s t|) := by rw [abs_mul,abs_mul]; ring
    _≤ |η| * k := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using mul_le_mul (power m) b (abs_nonneg _) zero_le_one
    _<1 := (lt_div_iff₀ kp).mp e
  exact ⟨by linarith only [(abs_lt.mp (prod 2)).1],by linarith only [(abs_lt.mp (prod 4)).1]⟩

theorem response_kernel_cont {s : ℝ→ℝ} (C : Continuous s) :
    Continuous (fun p:ℝ×ℝ=>responseKernel s p.1 p.2) := by
  unfold responseKernel; fun_prop (disch:=first | positivity | intro p; positivity)

theorem actual_response {s : ℝ→ℝ} (C : Continuous s) :
    HasDerivAt (responseArea s) (responseValue s) 0 := by
  have P := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=responseKernel s) (μ:=volume) (response_kernel_cont C) 0 1
  have H : (∫t in (0:ℝ)..1,responseKernel s 0 t)=responseValue s := by
    unfold responseValue; apply intervalIntegral.integral_congr; intro t _
    unfold responseKernel; simp; ring
  have B : responseArea s 0=0 := by simp [responseArea,rawRT]
  apply hasDerivAt_iff_tendsto_slope.mpr
  have K:=P.continuousAt (x:=(0:ℝ)); rw [←H]
  apply (K.continuousWithinAt (s:={0}ᶜ)).tendsto.congr'
  have U:=(uniform_metric_neighborhood C).filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))
  filter_upwards [U,self_mem_nhdsWithin] with η E N
  have nz : η≠0 := by simpa using N
  have eq : responseArea s η=η*(∫t in (0:ℝ)..1,responseKernel s η t) := by
    unfold responseArea; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo; intro t T; rw [uIoo_of_le zero_le_one] at T
    exact kernel_identity T.1 (mul_nonneg (E t (Ioo_subset_Icc_self T)).1.le (E t (Ioo_subset_Icc_self T)).2.le)
  rw [_root_.slope_def_field,eq,B,sub_zero,sub_zero]; field_simp [nz]

#print axioms actual_response
end AdS4CFT3.BulkDiskModular
