import AdS4CFT3.MixedLiminf
import AdS4CFT3.MixedUpper
/-! # Sharp pressure of the exact two-source canonical matrix gas
The scaling limit is taken directly at real m and real |w|<1; the
independent coordinate mass is iw. No analyticity in N is presumed. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas RealMass Tilt Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
theorem matrix_large_N {w a:ℝ} (hw:|w|<1) (ha:0≤a) {k:ℕ} (hk:0<k) :
    Tendsto (fun n:ℕ=>free w a k n/((n:ℝ)*sqrt n)) atTop (𝓝 (sqrt (2*full k a*gap w)/3)) := by
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  let T:=sqrt (2*full k a*gap w)
  let C:=sqrt (2*full k a*gap w)/3
  let B:=Real.log 2+log (cosh a)+Real.log (4*Real.pi*k)
  have hD:=full_pos hk' a;have hg:0<gap w:=(slopes hw).2.2
  have hT:0<T:=sqrt_pos.mpr (by positivity)
  have hT2:full k a*gap w=T^2/2 := by unfold T;rw [sq_sqrt (by positivity)];ring
  have hC:C=T/3:=rfl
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
  have hcomp : ∀ᶠ n : ℕ in atTop, free w a k n / ((n:ℝ)*Real.sqrt n) ≤
      C + B/Real.sqrt n + Real.log n/Real.sqrt n := by
    filter_upwards [hwidth.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0:ℕ)] with n hA hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    let r := Real.sqrt (n:ℝ)
    have hr : 0 < r := Real.sqrt_pos.mpr hn'
    have hr2 : (n:ℝ) = r^2 := (Real.sq_sqrt hn'.le).symm
    have hCeil : ceiling w a k n (T*r) = C*((n:ℝ)*r)+(n:ℝ)*(Real.log 2+log (cosh a)) := by
      unfold ceiling
      rw [show full k a*(gap w*(2/(3*(T*r))))=(T^2/2)*(2/(3*(T*r))) by rw [←hT2];ring,hC,hr2]
      field_simp
      ring
    have hF := free_upper hw ha hk n (show 1 ≤ T*r from hA)
    rw [hCeil] at hF
    have hfac : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have hlfac := Real.log_le_log (by positivity) hfac
    rw [Real.log_pow] at hlfac
    change free w a k n/((n:ℝ)*r) ≤ C+B/r+Real.log n/r
    apply (div_le_iff₀ (mul_pos hn' hr)).mpr
    calc free w a k n ≤ C*((n:ℝ)*r)+(n:ℝ)*B+(n:ℝ)*Real.log n := by
            dsimp only [B]; linarith only [hF,hlfac]
         _ = _ := by field_simp
  apply tendsto_order.2
  refine ⟨fun b hb => largeN_lower hw ha hk hb, fun b hb => ?_⟩
  filter_upwards [hcomp, hU.eventually (Iio_mem_nhds hb)] with n hl hu
  exact lt_of_le_of_lt hl hu



def F (k n:ℕ) (m w:ℝ) := -log (fredholm k n (-π*m) (Complex.I*w)).re
lemma physical {k:ℕ} (hk:0<k) (n:ℕ) (m w:ℝ): F k n m w = free w |(-π*m)/2| k n := by
  rw [F,positive_fredholm hk,Complex.ofReal_re];rfl
theorem fredholm_large_N {k:ℕ} (hk:0<k) (m:ℝ) {w:ℝ} (hw:|w|<1) :
    Tendsto (fun n:ℕ=>F k n m w/((n:ℝ)*sqrt n)) atTop
     (𝓝 ((π/3)*sqrt (2*(k:ℝ))*sqrt (1+m^2)*sqrt (1-w^2))) := by
  let a:=|(-π*m)/2|
  have H:=matrix_large_N hw (abs_nonneg ((-π*m)/2)) hk
  have he:2*full (k:ℝ) a*gap w=π^2*(2*(k:ℝ))*(1+m^2)*(1-w^2) := by unfold full extra a gap;rw [sq_abs];ring
  simp_rw [physical hk]
  change Tendsto _ atTop (𝓝 (sqrt (2*full (k:ℝ) a*gap w)/3)) at H
  rw [he,sqrt_mul (show 0≤π^2*(2*(k:ℝ))*(1+m^2) by positivity),
    sqrt_mul (show 0≤π^2*(2*(k:ℝ)) by positivity),sqrt_mul (sq_nonneg π),sqrt_sq pi_pos.le] at H
  convert H using 2 <;> ring
end AdS4CFT3.MassGas.Mixed
