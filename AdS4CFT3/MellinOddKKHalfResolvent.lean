import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
/-!
# The square-root Stieltjes moment of the odd ABJM discontinuity

After crossing to x=(1−z̄)/z̄ the k=1 odd KK tower contributes a
square root rather than the arctangent shape of its even counterpart.
Evaluate the resulting parameter integral directly, retaining its
positive sign, and justify the exchange of the two integrals by its
finite integrated norm. No spin samples or OPE coefficients enter.
-/
namespace AdS4CFT3.MellinOddKKHalfResolvent
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

abbrev unit : Measure ℝ := volume.restrict (Ioo 0 1)
abbrev ray : Measure ℝ := volume.restrict (Ioi 0)
def rootKernel (t x : ℝ) : ℝ := 1/(sqrt x*(x+t))
def prim (t x : ℝ) : ℝ := 2*arctan (sqrt x/sqrt t)/sqrt t

theorem derivative {t x : ℝ} (ht : 0<t) (hx : 0<x) :
    HasDerivAt (prim t) (rootKernel t x) x := by
  have sqt:=sqrt_pos.mpr ht
  have sqx:=sqrt_pos.mpr hx
  have d:=(((hasDerivAt_arctan (sqrt x/sqrt t)).comp x
    ((hasDerivAt_sqrt hx.ne').div_const (sqrt t))).const_mul 2).div_const (sqrt t)
  convert! d using 1
  unfold rootKernel
  rw [div_pow,sq_sqrt hx.le,sq_sqrt ht.le]
  field_simp [sqt.ne',sqx.ne',ht.ne',show x+t≠0 by positivity]
  nlinarith [sq_sqrt ht.le]

theorem limit_primitive {t : ℝ} (ht : 0<t) :
    Tendsto (prim t) atTop (𝓝 (π/sqrt t)) := by
  have u:Tendsto (fun x:ℝ=>sqrt x/sqrt t) atTop atTop :=
    tendsto_sqrt_atTop.atTop_div_const (sqrt_pos.mpr ht)
  have E:=((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp u).const_mul 2
  convert! E.div_const (sqrt t) using 1
  ring

theorem kernel {t : ℝ} (ht : 0<t) :
    Integrable (rootKernel t) ray ∧ ∫ x, rootKernel t x ∂ray=π/sqrt t := by
  have c : Continuous (prim t) := by unfold prim;fun_prop
  have nonneg (x:ℝ) (hx:x∈Ioi 0) : 0≤rootKernel t x := by
    have pos:0<x:=hx
    unfold rootKernel;positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg c.continuousWithinAt
    (fun _ hx => derivative ht hx) nonneg (limit_primitive ht),?_⟩
  have E:=integral_Ioi_of_hasDerivAt_of_nonneg (a:=(0:ℝ)) c.continuousWithinAt
    (fun _ hx => derivative ht hx) nonneg (limit_primitive ht)
  simpa [prim] using E

def halfPower (k : ℕ) (t : ℝ) : ℝ := t^k/sqrt t
theorem rpow_form (k : ℕ) {t : ℝ} (ht : 0<t) :
    halfPower k t=t^((k:ℝ)-1/2) := by
  rw [rpow_sub ht,Real.rpow_natCast,←sqrt_eq_rpow]
  rfl

theorem elementary (k : ℕ) :
    Integrable (halfPower k) unit ∧
    ∫ t, halfPower k t ∂unit=2/(2*(k:ℝ)+1) := by
  have p : -1<(k:ℝ)-1/2 := by have:=Nat.cast_nonneg (α:=ℝ) k;linarith
  have e : halfPower k=ᵐ[unit] fun t:ℝ=>t^((k:ℝ)-1/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact rpow_form k ht.1
  constructor
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' p)).congr e.symm
  · rw [integral_congr_ae e,←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le zero_le_one,integral_rpow (.inl p)]
    have nz:(k:ℝ)-1/2+1≠0:=by linarith
    rw [Real.one_rpow,Real.zero_rpow nz,sub_zero]
    apply (div_eq_div_iff nz (by positivity)).2
    ring

def mono (k : ℕ) (x : ℝ) : ℝ := ∫ t, t^k/(x+t) ∂unit
def halfMono (k : ℕ) (x : ℝ) : ℝ := mono k x/sqrt x

/-- This nonnegative moment is integrable even at k=0. That endpoint
is precisely where a naive subtraction can hide a divergent integral. -/
theorem moment (k : ℕ) :
    Integrable (halfMono k) ray ∧
    ∫ x, halfMono k x ∂ray=2*π/(2*(k:ℝ)+1) := by
  let a (t x:ℝ):=t^k*rootKernel t x
  have measurable : AEStronglyMeasurable (Function.uncurry a) (unit.prod ray) := by
    unfold a rootKernel;fun_prop
  have inner : ∀ᵐ t ∂unit, Integrable (a t) ray ∧
      (∀ᵐ x ∂ray,0≤a t x) ∧ (∫x,a t x ∂ray)=π*halfPower k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have P:0<t:=ht.1
    refine ⟨(kernel P).1.const_mul _,?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have X:0<x:=hx
      unfold a rootKernel;positivity
    · unfold a;rw [integral_const_mul,(kernel P).2];unfold halfPower;ring
  have joint : Integrable (Function.uncurry a) (unit.prod ray) := by
    apply (integrable_prod_iff measurable).2
    refine ⟨inner.mono (fun _ h=>h.1),((elementary k).1.const_mul π).congr ?_⟩
    filter_upwards [inner] with t ht
    rw [←ht.2.2]
    apply integral_congr_ae
    filter_upwards [ht.2.1] with x hx
    exact (Real.norm_of_nonneg hx).symm
  have reverse (x:ℝ) : (∫t,a t x ∂unit)=halfMono k x := by
    unfold a rootKernel halfMono mono
    rw [←integral_div]
    apply integral_congr_ae
    filter_upwards with t
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,one_mul]
    ring
  have v:(∫x,halfMono k x ∂ray)=2*π/(2*(k:ℝ)+1):=by
    simp_rw [←reverse]
    rw [←integral_integral_swap (f:=a) joint,
      integral_congr_ae (inner.mono (fun _ hx=>hx.2.2)),
      integral_const_mul,(elementary k).2]
    ring
  refine ⟨?_,v⟩
  by_contra bad
  rw [integral_undef bad] at v
  have pos:0<2*π/(2*(k:ℝ)+1):=by positivity
  exact pos.ne' v.symm
#print axioms moment
end
end AdS4CFT3.MellinOddKKHalfResolvent
