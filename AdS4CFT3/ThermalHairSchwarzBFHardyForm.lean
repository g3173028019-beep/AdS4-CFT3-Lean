import AdS4CFT3.ThermalHairSchwarzBFThresholdStability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Dirichlet positivity of the physical radial quadratic form

The time-dependent multiplier excludes growing modes. Independently of
whether a test vector solves the KG equation, integrate the exact real
Hardy square on any finite exterior shell. Its endpoint correction
vanishes for Dirichlet fields. This gives a true quadratic-form
statement on arbitrary C¹ profiles, suitable for comparison with
the explicit negative throat test from the opposite range.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Hardy
open Set Filter Real MeasureTheory
open scoped Topology Interval

def bare (R lam r u v : ℝ):=f R r/r*v^2+effective R lam r/r^3*u^2
def counterJet (e R r u v : ℝ):=coeffD e R r*u^2+2*coeff e R r*u*v

theorem square_identity {e R lam r : ℝ} (ep : 0<e) (crit : 3*e^2=1) (er : e<r) (fr : 0<f R r) (u v : ℝ) :
    bare R lam r u v+counterJet e R r u v=
      f R r/r*(v+r/f R r*coeff e R r*u)^2+corrected e R lam r*u^2 :=by
  have rr:=ep.trans er
  rw [←physical_deformation ep crit er fr.ne' lam]
  dsimp [bare,counterJet];field_simp [rr.ne',fr.ne'] <;> ring

theorem continuous_coefficient_density {e r : ℝ} (ep : 0<e) (er : e<r) (R : ℝ) :
    ContinuousAt (coeffD e R) r :=by
  let x:=r/e;have xp:1<x:=(one_lt_div ep).mpr er
  have xn:r/e≠0:=(zero_lt_one.trans xp).ne';have n:r/e-1≠0:=(sub_pos.mpr xp).ne'
  change ContinuousAt (fun t : ℝ=>dimCd (mass R/e) (t/e)/e^3) r
  simp only [dimCd,dimF,dimFd]
  fun_prop (disch:=first | assumption | positivity | exact mul_ne_zero (by positivity) n)

def AllShellsNonnegative (lam : ℝ) : Prop :=
  ∀R : ℝ,0<R → 1<3*R^2 → ∀a b : ℝ,R<a → a<b → ∀u v : ℝ→ℝ,
    (∀r∈Icc a b,HasDerivAt u (v r) r) → ContinuousOn v (Icc a b) → u a=0 → u b=0 →
      0≤∫r in a..b,bare R lam r (u r) (v r)

theorem positive_all_shells {lam : ℝ} (lp : 1/2≤lam) : AllShellsNonnegative lam :=by
  intro R rp hot a b ra ab u v d c₁ u₀ u₁
  let e:=edge;have ep:0<e:=edge_pos;have crit:3*e^2=1:=edge_law;have hot':e<R:=edge_lt rp hot
  let b₀:=fun r=>bare R lam r (u r) (v r)
  let b₁:=fun r=>counterJet e R r (u r) (v r)
  have cont:ContinuousOn u (Icc a b):=fun r hr=>(d r hr).continuousAt.continuousWithinAt
  have cb:ContinuousOn b₀ (Icc a b):=by
    have rn:∀r∈Icc a b,r≠0:=fun r hr=>(rp.trans_le (ra.le.trans hr.1)).ne'
    dsimp [b₀,bare,f,mass,effective];fun_prop (disch:=first | assumption | intro r hr; exact pow_ne_zero _ (rn r hr) | intro r hr; exact mul_ne_zero (by norm_num) (rn r hr))
  have cc:ContinuousOn (coeff e R) (Icc a b):=fun r hr=>(coefficients_jet ep (hot'.trans_le (ra.le.trans hr.1)) R).continuousAt.continuousWithinAt
  have cd:ContinuousOn (coeffD e R) (Icc a b):=fun r hr=>(continuous_coefficient_density ep (hot'.trans_le (ra.le.trans hr.1)) R).continuousWithinAt
  have c:ContinuousOn b₁ (Icc a b):=by dsimp [b₁,counterJet];fun_prop
  have der (r : ℝ) (hr : r∈uIcc a b):HasDerivAt (fun t=>coeff e R t*(u t)^2) (b₁ r) r:=by
    rw [uIcc_of_le ab.le] at hr
    apply ((coefficients_jet ep (hot'.trans_le (ra.le.trans hr.1)) R).fun_mul ((d r hr).fun_pow 2)).congr_deriv
    dsimp [b₁,counterJet];ring
  have ci:IntervalIntegrable b₁ volume a b:=by
    apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le ab.le] using c
  have bi:IntervalIntegrable b₀ volume a b:=by
    apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le ab.le] using cb
  have zero:(∫r in a..b,b₁ r)=0:=by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der ci,u₀,u₁];ring
  have N:0≤∫r in a..b,b₀ r+b₁ r:=by
    apply intervalIntegral.integral_nonneg ab.le
    intro r hr;have rr:=ra.trans_le hr.1;have f:=physical_speed rp hot rr
    rw [show b₀ r+b₁ r=_ from square_identity ep crit (hot'.trans rr) f (u r) (v r)]
    exact add_nonneg (mul_nonneg (div_nonneg f.le (rp.trans rr).le) (sq_nonneg _))
      (mul_nonneg (corrected_positive ep crit hot' rr lp).le (sq_nonneg _))
  simpa only [intervalIntegral.integral_add bi ci,zero,add_zero] using N

#print axioms square_identity
#print axioms positive_all_shells
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Hardy
