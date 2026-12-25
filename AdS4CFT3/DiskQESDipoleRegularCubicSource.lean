import AdS4CFT3.DiskQESDipoleBranches
import AdS4CFT3.DiskQESNonradialHarmonicMixing

/-!
# Exceptional dipole regular-branch nonlinear forcing

The naive ±n Green basis degenerates at n=1, so the previously
verified reduction-of-order mode must be used instead. For its
regular homogeneous exterior u=c sqrt(1-t²), the two physical
geometric energies are exactly c² t² and c². The actual first
harmonic cubic source has an additional axial gap cancellation,
leaving a square-root mode rather than the generic inverse
square-root bound. This is what permits an integrable product
with the exceptional singular logarithmic companion.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic AnnularRT

theorem dipole_regular_energy {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (c : ℝ):
    modeRadialEnergy (fun x=>c*axisSlope x) t=c^2*t^2 ∧
      modeAngularEnergy 1 (fun x=>c*axisMode x) t=c^2 := by
  have V:=axis_positive ⟨T.1.le,T.2⟩
  have A:=axis_square ⟨T.1.le,T.2⟩
  constructor
  · unfold modeRadialEnergy ang axisSlope;rw [←A]
    field_simp [V.ne'] <;>ring
  · unfold modeAngularEnergy ang;rw [←A]
    field_simp [V.ne'] <;>ring

theorem dipole_first_fluxes {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (c : ℝ):
    radOne 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x) t=
      c^3/8*axisMode t*(3*t^2+1)/t ∧
    angOne 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x) t=
      c^3/8*(t^2+3)/(t^2*axisMode t) := by
  have V:=axis_positive ⟨T.1.le,T.2⟩
  have A:=axis_square ⟨T.1.le,T.2⟩
  obtain ⟨R,S⟩:=dipole_regular_energy T c
  constructor
  · unfold radOne;rw [R,S]
    unfold radialWeight ang axisSlope;rw [←A]
    field_simp [V.ne',T.1.ne'] <;>ring
  · unfold angOne;rw [R,S]
    unfold angularWeight ang;rw [←A]
    field_simp [V.ne',T.1.ne'] <;>ring

theorem dipole_third_fluxes {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (c : ℝ):
    radThree 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x) t=
      -(c^3/8)*(axisMode t)^3/t ∧
    angThree 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x) t=
      -(c^3/8)*axisMode t/t^2 := by
  have V:=axis_positive ⟨T.1.le,T.2⟩
  have A:=axis_square ⟨T.1.le,T.2⟩
  obtain ⟨R,S⟩:=dipole_regular_energy T c
  have E:c^2*t^2-c^2= -c^2*(axisMode t)^2:=by rw [A];ring
  constructor
  · unfold radThree;rw [R,S,E]
    unfold radialWeight ang axisSlope;rw [←A]
    field_simp [V.ne',T.1.ne'] <;>ring
  · unfold angThree;rw [R,S,E]
    unfold angularWeight ang;rw [←A]
    field_simp [V.ne',T.1.ne'] <;>ring

theorem dipole_first_source_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (c : ℝ):
    sourceOne 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x) t=
      c^3/4*axisMode t*(3*t^2+1)/t^2 := by
  have V:=axis_positive ⟨T.1.le,T.2⟩
  have A:=axis_square ⟨T.1.le,T.2⟩
  have P:=(((hasDerivAt_id' t).fun_pow 2).const_mul 3).fun_add (hasDerivAt_const t (1:ℝ))
  have D:=(((axis_deriv ⟨T.1.le,T.2⟩).const_mul (c^3/8)).fun_mul P).fun_div
    (hasDerivAt_id' t) T.1.ne'
  have H:deriv (radOne 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x)) t=
      deriv (fun x=>c^3/8*axisMode x*(3*x^2+1)/x) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact (dipole_first_fluxes X c).1
  unfold sourceOne;rw [H,D.deriv,(dipole_first_fluxes T c).2]
  unfold axisSlope
  field_simp [V.ne',T.1.ne']
  have E:=congrArg (fun x:ℝ=>c^3*(1+t^2)*x) A
  norm_num
  linear_combination -12*E

theorem dipole_third_source_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (c : ℝ):
    sourceThree 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x) t=
      -(c^3/4)*(axisMode t)^3/t^2 := by
  have V:=axis_positive ⟨T.1.le,T.2⟩
  have A:=axis_square ⟨T.1.le,T.2⟩
  have D:=(((axis_deriv ⟨T.1.le,T.2⟩).fun_pow 3).const_mul (-(c^3/8))).fun_div
    (hasDerivAt_id' t) T.1.ne'
  have H:deriv (radThree 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x)) t=
      deriv (fun x=> -(c^3/8)*(axisMode x)^3/x) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact (dipole_third_fluxes X c).1
  unfold sourceThree;rw [H,D.deriv,(dipole_third_fluxes T c).2]
  unfold axisSlope
  field_simp [V.ne',T.1.ne']
  have E:=congrArg (fun x:ℝ=>c^3*(axisMode t)^2*x) A
  norm_num
  linear_combination 12*E

#print axioms dipole_first_source_exact
#print axioms dipole_third_source_exact
end AdS4CFT3.DiskQES.Dipole
