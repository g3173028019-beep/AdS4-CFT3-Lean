import AdS4CFT3.DiskBlackBraneOnShellEntropy
import Mathlib.Analysis.Calculus.Taylor

/-!
# Physical normalization of the neutral planar disk susceptibility

The dimensionless load is μ=mR³ for the blackening function 1−mz³.
The verified on-shell entropy is a *reduced* polar integral; its
physical multiplier is 2πL²/(4G), not πL²/G.  The coefficient of m²
is consequently πL²R⁶/(560G); a second response (Fisher/Hessian
normalization) is twice that number.  The one-sided quotients below
do not assume a negative-mass branch or analyticity of the solution.
Compare Bhattacharya–Grosvenor–Roy, arXiv:1905.02220, (3.1),(3.8),(3.14).
-/
noncomputable section
open Real Set Filter
open scoped Topology Asymptotics
namespace AdS4CFT3.DiskThermal.BlackBrane

def diskPrefactor (L G : ℝ) := 2*π*L^2/(4*G)
def neutralDiskEntropy (L G R m : ℝ) := diskPrefactor L G*onShellArea (m*R^3)
def neutralDiskModular (L G R m : ℝ) := diskPrefactor L G*(m*R^3)/8
def neutralDiskRelative (L G R m : ℝ) := neutralDiskModular L G R m-neutralDiskEntropy L G R m
def taylorCoefficient (L G R : ℝ) := π*L^2*R^6/(560*G)
def fisherResponse (L G R : ℝ) := π*L^2*R^6/(280*G)

theorem reduced_to_physical (L G R m : ℝ) :
    neutralDiskRelative L G R m=diskPrefactor L G*relativeDeficit (m*R^3) := by
  unfold neutralDiskRelative neutralDiskModular neutralDiskEntropy relativeDeficit; ring

theorem positive_dilation {a : ℝ} (A : 0<a) :
    Tendsto (fun x:ℝ=>x*a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have Q : Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using Q.mul_const a
  · filter_upwards [self_mem_nhdsWithin] with t T; exact mul_pos T A

theorem physical_quadratic_coefficient (L G : ℝ) {R : ℝ} (rp : 0<R) :
    Tendsto (fun m=>neutralDiskRelative L G R m/m^2) (𝓝[>] 0) (𝓝 (taylorCoefficient L G R)) := by
  have H:=((small_relative_entropy.comp (positive_dilation (pow_pos rp 3))).const_mul (diskPrefactor L G*R^6))
  have A : diskPrefactor L G*R^6*(1/280)=taylorCoefficient L G R := by unfold diskPrefactor taylorCoefficient; ring
  rw [A] at H; apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with m M
  change (diskPrefactor L G*R^6)*(relativeDeficit (m*R^3)/(m*R^3)^2)=neutralDiskRelative L G R m/m^2
  rw [reduced_to_physical]; field_simp [(show 0<m from M).ne',rp.ne'] <;> ring

theorem fisher_twice (L G R : ℝ) : 2*taylorCoefficient L G R=fisherResponse L G R := by
  unfold taylorCoefficient fisherResponse; ring

/-- One-sided second Peano response. In particular it is *not* the Taylor
coefficient of m². -/
theorem physical_second_response (L G : ℝ) {R : ℝ} (rp : 0<R) :
    Tendsto (fun m=>2*neutralDiskRelative L G R m/m^2) (𝓝[>] 0) (𝓝 (fisherResponse L G R)) := by
  have H:=(physical_quadratic_coefficient L G rp).const_mul 2
  rw [fisher_twice] at H
  exact H.congr (fun m=>by ring)

/-- The right forward second difference gives the same response on the
positive-load branch; vacuum relative entropy is subtracted as zero. -/
theorem forward_second_response (L G : ℝ) {R : ℝ} (rp : 0<R) :
    Tendsto (fun m=>(neutralDiskRelative L G R (m*2)-2*neutralDiskRelative L G R m)/m^2)
      (𝓝[>] 0) (𝓝 (fisherResponse L G R)) := by
  have Q:=physical_quadratic_coefficient L G rp
  have H:=((Q.comp (positive_dilation (by norm_num : (0:ℝ)<2))).const_mul 4).sub (Q.const_mul 2)
  rw [show 4*taylorCoefficient L G R-2*taylorCoefficient L G R=fisherResponse L G R by rw [←fisher_twice];ring] at H
  apply H.congr'; filter_upwards [self_mem_nhdsWithin] with m M
  dsimp only [Function.comp_apply]; field_simp [(show 0<m from M).ne'] <;> ring

/-- For a C² vacuum extension agreeing with the physical positive-mass germ,
the classical Hessian equals the second response. No C² premise is needed
for the two limit theorems above. -/
theorem differentiable_extension_response (L G : ℝ) {R : ℝ} (rp : 0<R) {f : ℝ→ℝ}
    (C : ContDiff ℝ 2 f) (vac : f 0=0) (matchPos : f=ᶠ[𝓝[>] 0] neutralDiskRelative L G R) :
    deriv f 0=0 ∧ iteratedDeriv 2 f 0=fisherResponse L G R := by
  have Q : Tendsto (fun m=>f m/m^2) (𝓝[>] 0) (𝓝 (taylorCoefficient L G R)) :=
    (physical_quadratic_coefficient L G rp).congr' (matchPos.mono fun m hm=>by dsimp only []; rw [hm])
  have Z : Tendsto (fun m:ℝ=>m) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have Q1 : Tendsto (fun m=>f m/m) (𝓝[>] 0) (𝓝 0) := by
    have H:=Q.mul Z; rw [mul_zero] at H; apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with m hm; field_simp [(show 0<m from hm).ne']
  have D:=(hasDerivAt_iff_tendsto_slope.mp ((C.differentiable (by norm_num) 0).hasDerivAt)).mono_left
    (nhdsWithin_mono _ (show Ioi (0:ℝ)⊆{0}ᶜ by intro x h;exact (show 0<x from h).ne'))
  have W : Tendsto (fun x=>f x/x) (𝓝[>] 0) (𝓝 (deriv f 0)) := D.congr (fun x=>by simp [slope_def_field,vac])
  have V : deriv f 0=0 := tendsto_nhds_unique W Q1
  refine ⟨V,?_⟩
  have pol (x:ℝ) : taylorWithinEval f 2 univ 0 x=x^2*iteratedDeriv 2 f 0/2 := by
    rw [taylorWithinEval_succ f 1 univ 0 x,taylorWithinEval_succ f 0 univ 0 x,taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_univ,iteratedDeriv_one,smul_eq_mul,vac,V] <;> ring
  have K0:=Real.taylor_tendsto (x₀:=(0:ℝ)) (n:=2) convex_univ (mem_univ _) C.contDiffOn
  have H : Tendsto (fun x=>(f x-x^2*iteratedDeriv 2 f 0/2)/x^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [pol,sub_zero] using K0.mono_left (nhdsWithin_mono _ (subset_univ (Ioi (0:ℝ))))
  have T:=H.add_const (iteratedDeriv 2 f 0/2); rw [zero_add] at T
  have H2 : Tendsto (fun x=>f x/x^2) (𝓝[>] 0) (𝓝 (iteratedDeriv 2 f 0/2)) := by
    apply T.congr'; filter_upwards [self_mem_nhdsWithin] with x hx
    field_simp [(show 0<x from hx).ne'] <;> ring
  have K:=tendsto_nhds_unique H2 Q
  rw [←fisher_twice]; linarith

#print axioms physical_quadratic_coefficient
#print axioms differentiable_extension_response
end AdS4CFT3.DiskThermal.BlackBrane
