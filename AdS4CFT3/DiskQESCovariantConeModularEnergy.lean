import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Boundary CFT₃ null-cone modular response and null-stress inversion

The standard CFT input is the vacuum modular Hamiltonian on the light
cone (Casini--Testé--Torroba, arXiv:1703.10656, (3.26)). Matrix elements
against a state difference give the real null stress profile T. In d=3
the affine measure is λ² dλ, and b is inverse cut radius. Varying b
moves the true endpoint 1/b. The first boundary term cancels whereas
the second derivative samples the local stress; neither positivity of
renormalized quantum stress nor identification with arbitrary state
entropy is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeModular

def primitive (n : ℕ) (T : ℝ→ℝ) (x : ℝ) := ∫r in (0:ℝ)..x,r^n*T r
def rayCharge (T : ℝ→ℝ) (b : ℝ) := 2*π*∫r in (0:ℝ)..b⁻¹,r^2*(1-b*r)*T r
def rayForce (T : ℝ→ℝ) (b : ℝ) := -2*π*primitive 3 T b⁻¹

theorem charge_split {T : ℝ→ℝ} (C : Continuous T) (b : ℝ) :
    rayCharge T b=2*π*(primitive 2 T b⁻¹-b*primitive 3 T b⁻¹) := by
  have H (n : ℕ) : Continuous (fun r:ℝ=>r^n*T r) := (continuous_id.pow n).mul C
  have E (r : ℝ) : r^2*(1-b*r)*T r=r^2*T r-b*(r^3*T r) := by ring
  unfold rayCharge primitive; simp_rw [E]
  rw [intervalIntegral.integral_sub (f:=fun r=>r^2*T r) (g:=fun r=>b*(r^3*T r)) ((H 2).intervalIntegrable ..)
    (((H 3).const_mul b).intervalIntegrable ..),intervalIntegral.integral_const_mul]

theorem primitive_jet {T : ℝ→ℝ} (C : Continuous T) (n : ℕ) (x : ℝ) :
    HasDerivAt (primitive n T) (x^n*T x) x := by
  have V : Continuous (fun r:ℝ=>r^n*T r) := (continuous_id.pow n).mul C
  exact intervalIntegral.integral_hasDerivAt_right (V.intervalIntegrable ..) V.stronglyMeasurable.stronglyMeasurableAtFilter V.continuousAt

theorem physical_force {T : ℝ→ℝ} (C : Continuous T) {b : ℝ} (p : 0<b) :
    HasDerivAt (rayCharge T) (rayForce T b) b := by
  have j (n : ℕ) := (primitive_jet C n b⁻¹).comp b ((hasDerivAt_id' b).inv p.ne')
  have w:=((j 2).fun_sub ((hasDerivAt_id' b).fun_mul (j 3))).const_mul (2*π)
  have E : rayCharge T=(fun k=>2*π*(primitive 2 T k⁻¹-k*primitive 3 T k⁻¹)) := funext (charge_split C)
  rw [E]; apply w.congr_deriv
  unfold rayForce; simp only [Function.comp_apply]; field_simp [p.ne'] <;> ring

theorem stress_jet {T : ℝ→ℝ} (C : Continuous T) {b : ℝ} (p : 0<b) :
    HasDerivAt (rayForce T) (2*π*(b⁻¹)^5*T b⁻¹) b := by
  have d:=(primitive_jet C 3 b⁻¹).comp b ((hasDerivAt_id' b).inv p.ne')
  apply (d.const_mul (-2*π)).congr_deriv
  field_simp [p.ne'] <;> ring

theorem actual_second {T : ℝ→ℝ} (C : Continuous T) {b : ℝ} (p : 0<b) :
    deriv (deriv (rayCharge T)) b=2*π*(b⁻¹)^5*T b⁻¹ := by
  have E : deriv (rayCharge T) =ᶠ[𝓝 b] rayForce T := by
    filter_upwards [Ioi_mem_nhds p] with x X using (physical_force C X).deriv
  exact ((stress_jet C p).congr_of_eventuallyEq E).deriv

theorem null_stress_from_shapes {T : ℝ→ℝ} (C : Continuous T) {r : ℝ} (R : 0<r) :
    T r=deriv (deriv (rayCharge T)) r⁻¹/(2*π*r^5) := by
  rw [actual_second C (inv_pos.mpr R),inv_inv]; field_simp [pi_pos.ne',R.ne']

theorem modular_radius_response {T : ℝ→ℝ} (C : Continuous T) {r : ℝ} (R : 0<r) :
    HasDerivAt (fun γ=>rayCharge T γ⁻¹) (2*π*primitive 3 T r/r^2) r := by
  apply ((physical_force C (inv_pos.mpr R)).comp r ((hasDerivAt_id' r).inv R.ne')).congr_deriv
  unfold rayForce; rw [inv_inv]; ring

theorem homogeneous_ray (ρ : ℝ) {b : ℝ} (B : 0<b) :
    rayCharge (fun _=>3*ρ/2) b=π*ρ*(b⁻¹)^3/4 := by
  let f:=fun r:ℝ=>(3*ρ/2)*(r^3/3-b*r^4/4)
  have D (r : ℝ) : HasDerivAt f (r^2*(1-b*r)*(3*ρ/2)) r := by
    have d:=hasDerivAt_id' r
    apply (((d.fun_pow 3).div_const 3).fun_sub (((d.fun_pow 4).const_mul b).div_const 4) |>.const_mul (3*ρ/2)).congr_deriv; ring
  have C : Continuous (fun r:ℝ=>r^2*(1-b*r)*(3*ρ/2)) := by fun_prop
  unfold rayCharge; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f) (fun r _=>D r) (C.intervalIntegrable ..)]
  unfold f; field_simp [B.ne'] <;> ring

theorem homogeneous_disk (ρ : ℝ) {R : ℝ} (P : 0<R) :
    (∫_φ in -π..π,rayCharge (fun _=>3*ρ/2) R⁻¹)=π^2*ρ*R^3/2 := by
  rw [homogeneous_ray ρ (inv_pos.mpr P),inv_inv,intervalIntegral.integral_const,sub_neg_eq_add,smul_eq_mul]; ring

#print axioms actual_second
#print axioms null_stress_from_shapes
#print axioms homogeneous_disk
end AdS4CFT3.DiskQES.ConeModular
