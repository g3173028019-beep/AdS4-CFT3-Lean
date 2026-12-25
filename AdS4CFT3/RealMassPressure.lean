import AdS4CFT3.RealMassLiminf
import AdS4CFT3.RealMassUpper
/-! # Physical (real) mass-deformed ABJM sphere free energy
For every fixed positive integer k and every fixed real m, the exact
oscillatory localized partition has a strictly positive real representation
whose free energy divided by N^(3/2) tends to π√(2k(1+m²))/3.
No Airy expansion, saddle assumption, or analytic continuation of a
large-N limit is invoked. The QFT localization formula remains the
external bridge between the microscopic quantum field theory and this integral. -/
noncomputable section
namespace AdS4CFT3.MassGas.RealMass
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem matrix_large_N {a:ℝ} (ha:0≤a) {k:ℕ} (hk:0<k) :
    Tendsto (fun n:ℕ=>free a k n/((n:ℝ)*sqrt n)) atTop (𝓝 (sqrt (2*full k a)/3)) := by
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  let T:=sqrt (2*full k a)
  let C:=sqrt (2*full k a)/3
  let B:=Real.log 2+log (cosh a)+Real.log (4*Real.pi*k)
  have hD:=full_pos hk' a
  have hT:0<T:=sqrt_pos.mpr (by positivity)
  have hT2:full k a=T^2/2 := by unfold T;rw [sq_sqrt (by positivity)];ring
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
  have hcomp : ∀ᶠ n : ℕ in atTop, free a k n / ((n:ℝ)*Real.sqrt n) ≤
      C + B/Real.sqrt n + Real.log n/Real.sqrt n := by
    filter_upwards [hwidth.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0:ℕ)] with n hA hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    let r := Real.sqrt (n:ℝ)
    have hr : 0 < r := Real.sqrt_pos.mpr hn'
    have hr2 : (n:ℝ) = r^2 := (Real.sq_sqrt hn'.le).symm
    have hCeil : ceiling a k n (T*r) = C*((n:ℝ)*r)+(n:ℝ)*(Real.log 2+log (cosh a)) := by
      unfold ceiling
      rw [hT2,hC,hr2]
      field_simp
      ring
    have hF := free_upper ha hk n (show 1 ≤ T*r from hA)
    rw [hCeil] at hF
    have hfac : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have hlfac := Real.log_le_log (by positivity) hfac
    rw [Real.log_pow] at hlfac
    change free a k n/((n:ℝ)*r) ≤ C+B/r+Real.log n/r
    apply (div_le_iff₀ (mul_pos hn' hr)).mpr
    calc free a k n ≤ C*((n:ℝ)*r)+(n:ℝ)*B+(n:ℝ)*Real.log n := by
            dsimp only [B]; linarith only [hF,hlfac]
         _ = _ := by field_simp
  apply tendsto_order.2
  refine ⟨fun b hb => largeN_lower ha hk hb, fun b hb => ?_⟩
  filter_upwards [hcomp, hU.eventually (Iio_mem_nhds hb)] with n hl hu
  exact lt_of_le_of_lt hl hu


/-- Leading finite-real-mass answer for the original localized integral;
the finite-rank partition's phase is not simply discarded. -/
theorem physical_large_N {k:ℕ} (hk:0<k) (m:ℝ) :
    Tendsto (fun n:ℕ=>MassGas.free k n m/((n:ℝ)*sqrt n)) atTop
      (𝓝 ((π/3)*sqrt (2*(k:ℝ)*(1+m^2)))) := by
  let a:=|(-π*m)/2|
  have H:=matrix_large_N (abs_nonneg ((-π*m)/2)) hk
  have hF(n:ℕ):MassGas.free k n m=free a k n := by rw [MassGas.free,physical_partition hk,Complex.ofReal_re];rfl
  have he:2*full (k:ℝ) a=π^2*(2*(k:ℝ)*(1+m^2)) := by unfold full extra a;rw [sq_abs];ring
  simp_rw [hF]
  change Tendsto _ atTop (𝓝 (sqrt (2*full (k:ℝ) a)/3)) at H
  rw [he,sqrt_mul (sq_nonneg π),sqrt_sq pi_pos.le] at H
  convert H using 2 <;> ring

theorem physical_pos {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) : 0<(partition k n m).re ∧ (partition k n m).im=0 := by
  rw [physical_partition hk,Complex.ofReal_re,Complex.ofReal_im];exact ⟨Zpos hk _ n,rfl⟩
end AdS4CFT3.MassGas.RealMass
