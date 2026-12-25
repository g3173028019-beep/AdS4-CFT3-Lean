import AdS4CFT3.M2AllRankOriginalTwoSourceMirror
import AdS4CFT3.M2AllRankIntegratedSourceTower
import AdS4CFT3.M2AllRankMirroredSourceReality
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! # Original ABJM/FI response tower from the color-resolved mirror contacts
The Fourier total-charge variable is unbounded, whereas the displacement
contact is a bounded polynomial on each real thermal cube. The exact
finite-rank source exchange transports the complete response tower,
including all powers of π. At zero sources this directly calibrates
derivatives of the original ABJM mass partition against localized
ordered two- and four-site color data. It does not differentiate an
assumed large-rank limit. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.M2AllRankOrdered
open MassGas Oscillatory Real
variable {N:ℕ}

theorem smooth_on_FI_axis (N:ℕ)(b:ℝ):
    ContDiff ℝ ∞ (fun ζ:ℝ=>shiftedPartition N ζ b):=by
  have e:(fun ζ:ℝ=>shiftedPartition N ζ b)=(fun ζ=>shiftedPartition N (-b/π) ((-π)*ζ)):=
    funext (fun ζ=>actual_two_source_mirror N ζ b)
  rw [e]
  exact (original_partition_is_smooth (N:=N) (-b/π)).comp (contDiff_const.mul contDiff_id)

theorem all_mirrored_FI_responses (N d:ℕ)(ζ b:ℝ):
    iteratedDeriv d (fun u:ℝ=>shiftedPartition N u b) ζ=
      ((-π)^d:ℝ) • unnormalized (-b/π) (fun x:Vec N=>(weightedContact d (-π*ζ) x:ℂ)):=by
  have e:(fun u:ℝ=>shiftedPartition N u b)=(fun u=>shiftedPartition N (-b/π) ((-π)*u)):=
    funext (fun u=>actual_two_source_mirror N u b)
  rw [e,iteratedDeriv_comp_const_smul ((original_partition_is_smooth (N:=N) (-b/π)).of_le (by exact_mod_cast (le_top : (d:WithTop ℕ)≤⊤))) (-π)]
  rw [original_partition_all_orders];rfl

theorem physical_mass_pullback (N:ℕ):
    partition 1 N=(fun m:ℝ=>shiftedPartition N 0 ((-π/2)*m)):=by
  funext m;rw [←original_mass_calibration,show (-π/2)*m= -π*m/2 by ring]

theorem entire_undeformed_ABJM_response (N d:ℕ)(m:ℝ):
    iteratedDeriv d (partition 1 N) m=
      ((-π/2)^d:ℝ) • unnormalized 0 (fun x:Vec N=>(weightedContact d ((-π/2)*m) x:ℂ)):=by
  have smooth:ContDiff ℝ d (shiftedPartition N 0):=(original_partition_is_smooth (N:=N) 0).of_le (by exact_mod_cast (le_top : (d:WithTop ℕ)≤⊤))
  rw [physical_mass_pullback,iteratedDeriv_comp_const_smul smooth (-π/2),original_partition_all_orders];rfl

theorem physical_mass_susceptibility (N:ℕ):iteratedDeriv 2 (partition 1 N) 0=
    -(π^2/2:ℝ) • unnormalized 0 (fun x:Vec N=>(quadraticWick x:ℂ)):=by
  have sm:ContDiff ℝ 2 (shiftedPartition N 0):=(original_partition_is_smooth (N:=N) 0).of_le (by norm_num)
  rw [physical_mass_pullback,iteratedDeriv_comp_const_smul sm (-π/2)]
  simp only [mul_zero]
  rw [iteratedDeriv_eq_iterate]
  change ((-π/2)^2:ℝ) • deriv (deriv (shiftedPartition N 0)) 0=_
  rw [(FI_susceptibility_unnormalized (N:=N) 0).2,Complex.real_smul,Complex.real_smul]
  push_cast;ring

theorem mass_quartic_original_partition (N:ℕ):iteratedDeriv 4 (partition 1 N) 0=
    (π^4/16:ℝ) • unnormalized 0 (fun x:Vec N=>(maskFourth 0 x:ℂ)):=by
  have sm:ContDiff ℝ 4 (shiftedPartition N 0):=(original_partition_is_smooth (N:=N) 0).of_le (by norm_num)
  rw [physical_mass_pullback,iteratedDeriv_comp_const_smul sm (-π/2)]
  simp only [mul_zero]
  rw [iteratedDeriv_eq_iterate]
  change ((-π/2)^4:ℝ) • deriv (deriv (deriv (deriv (shiftedPartition N 0)))) 0=_
  rw [(fourth_shift_response (N:=N) 0 0).deriv]
  congr 1;ring

#print axioms all_mirrored_FI_responses
#print axioms entire_undeformed_ABJM_response
#print axioms mass_quartic_original_partition
end AdS4CFT3.M2AllRankOrdered
