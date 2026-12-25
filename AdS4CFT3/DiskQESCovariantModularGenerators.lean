import AdS4CFT3.DiskQESCovariantConeModularEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Actual CFT₃ vacuum modular flow of a null generator

The velocity from the cone modular Hamiltonian is 2πr(1−br),
where b is inverse cut radius. It integrates to a Möbius flow,
or equivalently an ordinary affine dilation on inverse radius.
This verifies the half-sided inclusion of two nested null cuts
generator by generator. These are geometric boundary statements,
not a claim of local modular flow at arbitrary bulk points.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.ConeModular

def velocity (b r : ℝ) := 2*π*r*(1-b*r)
def transported (b c σ : ℝ) := b+exp (-2*π*σ)*(c-b)
def flow (b σ r : ℝ) := (transported b r⁻¹ σ)⁻¹
def ground (b r : ℝ) := 0<r ∧ r≤b⁻¹

theorem transport_identity (b c : ℝ) : transported b c 0=c := by simp [transported]
theorem transport_group (b c σ τ : ℝ) :
    transported b (transported b c σ) τ=transported b c (τ+σ) := by
  unfold transported; rw [mul_add,exp_add]; ring

theorem transport_positive {b c : ℝ} (B : 0<b) (nested : b≤c) (σ : ℝ) :
    0<transported b c σ :=
  add_pos_of_pos_of_nonneg B (mul_nonneg (exp_pos _).le (sub_nonneg.mpr nested))

theorem nested_half_sided {b c σ : ℝ} (B : 0<b) (N : b≤c) (time : 0≤σ) :
    transported b c σ∈Icc b c := by
  have h : exp (-2*π*σ)≤1 := exp_le_one_iff.mpr (by nlinarith only [mul_nonneg pi_pos.le time])
  unfold transported; refine ⟨le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sub_nonneg.mpr N)),?_⟩
  linarith only [mul_le_of_le_one_left (sub_nonneg.mpr N) h]

theorem extent {b r : ℝ} (B : 0<b) (S : ground b r) : b≤r⁻¹ := by
  rw [←one_div,le_div_iff₀ S.1]
  have R:=S.2
  rw [←one_div,le_div_iff₀ B] at R; linarith only [R]

theorem flow_acts {b r : ℝ} (B : 0<b) (S : ground b r) (σ : ℝ) : ground b (flow b σ r) := by
  have J:=extent B S; have H:=transport_positive B J σ
  refine ⟨inv_pos.mpr H,inv_anti₀ B ?_⟩
  exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sub_nonneg.mpr J))

theorem flow_comp (b σ τ r : ℝ) : flow b τ (flow b σ r)=flow b (τ+σ) r := by
  simp only [flow,inv_inv,transport_group]

theorem moebius {b r : ℝ} (B : 0<b) (S : ground b r) (σ : ℝ) :
    flow b σ r=exp (2*π*σ)*r/(1+(exp (2*π*σ)-1)*b*r) := by
  have e:=exp_pos (2*π*σ); have p:=transport_positive B (extent B S) σ
  have n : 0≤1-b*r := by have j:=(le_div_iff₀ S.1).mp (show b≤1/r by rw [one_div]; exact extent B S); linarith only [j]
  have d : 0<1+(exp (2*π*σ)-1)*b*r := by nlinarith only [n,mul_pos (mul_pos e B) S.1]
  unfold flow; rw [inv_eq_one_div,div_eq_div_iff p.ne' d.ne']
  unfold transported; rw [show -2*π*σ= -(2*π*σ) by ring,exp_neg]; field_simp [S.1.ne',e.ne'] <;> ring

theorem trajectory {b r : ℝ} (B : 0<b) (S : ground b r) (σ : ℝ) :
    HasDerivAt (fun τ=>flow b τ r) (velocity b (flow b σ r)) σ := by
  have d:=(((hasDerivAt_id' σ).const_mul (-2*π)).exp.mul_const (r⁻¹-b)).const_add b
  have j:=transport_positive B (extent B S) σ
  apply (d.inv j.ne').congr_deriv
  unfold velocity flow
  let v:=transported b r⁻¹ σ
  have h : v=b+exp (-2*π*σ)*(r⁻¹-b):=rfl
  change _ = 2*π*v⁻¹*(1-b*v⁻¹)
  have e : b+exp (-2*π*σ)*(r⁻¹-b)=v := h.symm
  simp only [mul_one,e]
  field_simp [show v≠0 from j.ne']
  rw [h]; ring

theorem literal_endpoints (b σ : ℝ) : velocity b 0=0 ∧ velocity b b⁻¹=0 ∧ flow b σ b⁻¹=b⁻¹ := by
  refine ⟨by simp [velocity],?_,by simp [flow,transported]⟩
  by_cases B:b=0
  · simp [velocity,B]
  · simp [velocity,B]

theorem drift_bracket (b c r : ℝ) :
    velocity b r*deriv (velocity c) r-velocity c r*deriv (velocity b) r=2*π*(velocity c r-velocity b r) := by
  have j (k : ℝ) : HasDerivAt (velocity k) (2*π*(1-2*k*r)) r := by
    have d:=hasDerivAt_id' r
    apply ((d.const_mul (2*π)).fun_mul ((d.const_mul k).const_sub 1)).congr_deriv; ring
  rw [(j c).deriv,(j b).deriv]; unfold velocity; ring

#print axioms trajectory
#print axioms nested_half_sided
#print axioms drift_bracket
end AdS4CFT3.DiskQES.ConeModular
