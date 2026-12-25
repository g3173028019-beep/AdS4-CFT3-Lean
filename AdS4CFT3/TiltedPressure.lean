import AdS4CFT3.TiltedLiminf
import AdS4CFT3.TiltedUpperPartition

/-! # Sharp imaginary-mass ABJM free energy of the exact canonical gas
At any fixed integer k>0 and |w|<1 the coefficient is
π√(2k(1−w²))/3. No fixed-rank Ward identity, analytic continuation
of a large-N saddle, or derivative interchange is used. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

theorem free_large_N {w:ℝ} (hw:|w|<1) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => free k n w / ((n:ℝ)*Real.sqrt n)) atTop
      (𝓝 ((Real.pi/3)*Real.sqrt (2*(k:ℝ)*gap w))) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hg:0<gap w := (slopes hw).2.2
  let T := Real.pi*Real.sqrt (2*(k:ℝ)*gap w)
  let C := (Real.pi/3)*Real.sqrt (2*(k:ℝ)*gap w)
  let B := Real.log 2+Real.log (4*Real.pi*k)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hT2 : Real.pi^2*k*gap w = T^2/2 := by
    dsimp only [T]; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have hC : C = T/3 := by dsimp [C,T]; ring
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hroot := Real.tendsto_sqrt_atTop.comp hnat
  have hwidth : Tendsto (fun n : ℕ => T*Real.sqrt n) atTop atTop := hroot.const_mul_atTop hT
  have hlogR : Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).tendsto_div_nhds_zero
  have hlog : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := hlogR.comp hnat
  have hconst : Tendsto (fun n : ℕ => B / Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hroot
  have hU : Tendsto (fun n : ℕ => C + B/Real.sqrt n + Real.log n/Real.sqrt n) atTop (𝓝 C) := by
    simpa using ((tendsto_const_nhds (x:=C)).add hconst).add hlog
  have hcomp : ∀ᶠ n : ℕ in atTop, free k n w / ((n:ℝ)*Real.sqrt n) ≤
      C + B/Real.sqrt n + Real.log n/Real.sqrt n := by
    filter_upwards [hwidth.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0:ℕ)] with n hA hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    let r := Real.sqrt (n:ℝ)
    have hr : 0 < r := Real.sqrt_pos.mpr hn'
    have hr2 : (n:ℝ) = r^2 := (Real.sq_sqrt hn'.le).symm
    have hCeil : ceiling w k n (T*r) = C*((n:ℝ)*r)+(n:ℝ)*Real.log 2 := by
      unfold ceiling
      rw [show Real.pi^2*k*(gap w*(2/(3*(T*r))))=(T^2/2)*(2/(3*(T*r))) by rw [←hT2];ring,hC,hr2]
      field_simp
      ring
    have hF := free_upper hw hk n (show 1 ≤ T*r from hA)
    rw [hCeil] at hF
    have hfac : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have hlfac := Real.log_le_log (by positivity) hfac
    rw [Real.log_pow] at hlfac
    change free k n w/((n:ℝ)*r) ≤ C+B/r+Real.log n/r
    apply (div_le_iff₀ (mul_pos hn' hr)).mpr
    calc free k n w ≤ C*((n:ℝ)*r)+(n:ℝ)*B+(n:ℝ)*Real.log n := by
            dsimp only [B]; linarith only [hF,hlfac]
         _ = _ := by field_simp
  apply tendsto_order.2
  refine ⟨fun b hb => largeN_lower hw hk hb, fun b hb => ?_⟩
  filter_upwards [hcomp, hU.eventually (Iio_mem_nhds hb)] with n hl hu
  exact lt_of_le_of_lt hl hu

def rate (k:ℕ) := π/3*sqrt (2*(k:ℝ))
def limitCGF (k:ℕ) (w:ℝ) := rate k*(1-sqrt (gap w))
def size (n:ℕ) := (n:ℝ)*sqrt n
def pressure (k n:ℕ) (w:ℝ) := cgf observable (ensemble k n) w/size n

lemma gap_neg (w:ℝ) : gap (-w)=gap w := by simp [gap]
lemma Zzero (k n:ℕ) : Z k n 0=fredholmCoefficient k n := by simp [Z,maskedMinor,fredholmCoefficient]
lemma cgf_difference {k:ℕ} (hk:0<k) (n:ℕ) {w:ℝ} (hw:|w|<1) :
    cgf observable (ensemble k n) w=canonicalFree k n-free k n (-w) := by
  have := probability hk n
  have hm:=mgf_pos (interior_subset (strip_mem hk n hw))
  unfold cgf canonicalFree free;rw [mgf_identity hk,neg_neg,log_mul (fredholm_pos hk n).ne' hm.ne'];ring

/-- Scaled logarithmic MGF of the *actual* massless ensemble. -/
theorem pressure_limit {k:ℕ} (hk:0<k) {w:ℝ} (hw:|w|<1) :
    Tendsto (fun n:ℕ=>pressure k n w) atTop (𝓝 (limitCGF k w)) := by
  have H:=(canonical_free_large_N hk).sub (free_large_N (w:= -w) (by simpa using hw) hk)
  simp only [gap_neg] at H
  have hval : π/3*sqrt (2*(k:ℝ))-π/3*sqrt (2*(k:ℝ)*gap w)=limitCGF k w := by
    rw [Real.sqrt_mul (show 0≤2*(k:ℝ) by positivity) (gap w)];unfold limitCGF rate;ring
  rw [← hval];apply H.congr';filter_upwards with n
  rw [pressure,cgf_difference hk n hw,sub_div];rfl

end AdS4CFT3.MassGas.Tilt
