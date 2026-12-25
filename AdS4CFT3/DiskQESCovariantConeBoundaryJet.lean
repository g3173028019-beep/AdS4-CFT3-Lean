import AdS4CFT3.DiskQESCovariantConeModeDictionary
import Mathlib.Analysis.Calculus.LHopital

/-!
# Full near-boundary cone jet of each exact physical Fourier source

Near t=0 the regular radial mode has U=1−n²t²/2+
n(n²−1)t³/3+o(t³). We derive the coefficient from the actual
radial canonical momentum and its *finite* limit. This identifies
both the divergent local curvature contact and the nonlocal
normalizable coefficient in the same cutoff coordinate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.ConeKernel.Spectrum
open AdS4CFT3.DiskQES.Covariant Harmonic Renyi.Disk

theorem radial_velocity_from_current {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℝ) :
    vel n t=t^2/(1-t^2)*J n t := by
  have M:=current n T.1 T.2; rw [(UD n T.1.le T.2).deriv] at M
  unfold p at M; rw [←M]; field_simp [T.1.ne',(gap T.1.le T.2).ne']

theorem radial_remainder_deriv {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℝ) :
    HasDerivAt (fun x=>U n x-1+n^2*x^2/2)
      (t^2*((J n t+n^2/t)-n^2*t)/(1-t^2)) t := by
  apply (((UD n T.1.le T.2).sub_const 1).fun_add ((((hasDerivAt_id' t).fun_pow 2).const_mul (n^2)).div_const 2)).congr_deriv
  rw [radial_velocity_from_current T]; field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;> ring

theorem regular_cubic (n : ℝ) :
    Tendsto (fun t=>(U n t-1+n^2*t^2/2)/t^3) (𝓝[>] 0) (𝓝 (n*(n^2-1)/3)) := by
  have h : Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have A:=((current_finite_symbol n).sub (h.const_mul (n^2))).div (h.pow 2 |>.const_sub 1) (by norm_num : (1:ℝ)-0^2≠0)
  have V:=A.div_const 3
  simp only [mul_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0),div_one] at V
  let F:=fun t=>U n t-1+n^2*t^2/2
  have C : ContinuousAt F 0 := ((UD n le_rfl zero_lt_one).continuousAt.sub continuousAt_const).add
    (((continuousAt_id.pow 2).const_mul (n^2)).div_const 2)
  apply HasDerivAt.lhopital_zero_nhdsGT (f:=F) (g:=fun x:ℝ=>x^3)
    (f':=fun t=>t^2*((J n t+n^2/t)-n^2*t)/(1-t^2)) (g':=fun t=>3*t^2)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T using radial_remainder_deriv T n
  · exact Eventually.of_forall fun t=>by simpa using (hasDerivAt_id' t).fun_pow 3
  · filter_upwards [self_mem_nhdsWithin] with t (T:0<t); positivity
  · simpa [F,U_zero] using C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  · simpa using h.pow 3
  · apply V.congr'; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    change ((J n t+n^2/t-n^2*t)/(1-t^2))/3=_; field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;> ring

theorem physical_cubic (n : ℕ) (b c s φ : ℝ) :
    Tendsto (fun t=>(extension (fun y=>b+wave n c s y) t φ-(b+wave n c s φ)+
      ((n:ℝ)^2*t^2/2)*wave n c s φ)/t^3) (𝓝[>] 0) (𝓝 (((n:ℝ)*((n:ℝ)^2-1)/3)*wave n c s φ)) := by
  apply ((regular_cubic n).mul_const (wave n c s φ)).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
  rw [physical_mode T]; unfold modeCut; ring

#print axioms regular_cubic
#print axioms physical_cubic
end AdS4CFT3.DiskQES.ConeKernel.Spectrum
