import AdS4CFT3.M2AllRankExtremalTraceMeasurements
import AdS4CFT3.M2AllRankIntegratedStressBox
import AdS4CFT3.M2AllRankMirrorResponseTower
/-! # Physical four-scalar moment measured by a single ABJM mass source
The formal Gaussian square root for two opposite null sources and the
four independently ordered groupings with XXYY polarizations yield
exactly the same finite-rank primitive at every Cartan configuration.
Only then are the old physical S³ mass normalization, FI integral, and
mass derivatives compared. This removes a conjectural graph multiplicity
from the grouped channel. -/
noncomputable section
open scoped Classical ContDiff
namespace AdS4CFT3.M2AllRankOrdered
open Finset MassGas Oscillatory Real M2FIRankTwo.Ordered
variable {N:ℕ}

theorem grouped_box_is_gaussian (x:Vec N):fourPointSewings x separatedDoublet=(extremalMoment x 2:ℂ):=by
  rw [full_box_modes,second_grouped_exact]
  have q:(∑p:Block N,(thermalSquare x p)^2)=quarticContact 0 x:=fast_ring x
  rw [q];push_cast
  have e:2*(quadraticWick x:ℂ)=(sechSum 0 x:ℂ):=by exact_mod_cast norm_from_rows x
  norm_num [separatedDoublet,crossA,crossB,crossC,traceFlavor,eps,flavor]
  rw [←e];ring

theorem arbitrary_FI_grouped_fourth (N:ℕ)(ζ:ℝ):
    unnormalized ζ (fun x:Vec N=>(extremalMoment x 2:ℂ))=(massH4 N ζ-4*massH2 N ζ)/6:=by
  simpa only [grouped_box_is_gaussian] using (extremal_order_four (N:=N) ζ)

/-- Raw partition normalization is never divided out in this identity. -/
theorem calibrated_physical_quartic (N:ℕ):iteratedDeriv 4 (partition 1 N) 0=
    ((π:ℂ)^4/8)*(3*unnormalized 0 (fun x:Vec N=>(extremalMoment x 2:ℂ))-
      4*unnormalized 0 (fun x:Vec N=>(quadraticWick x:ℂ))):=by
  rw [mass_quartic_original_partition,Complex.real_smul,arbitrary_FI_grouped_fourth]
  rw [←(two_point_four_point_inputs (N:=N) 0).2]
  change _=(_)*(3*((massH4 N 0-4*deriv (deriv (shiftedPartition N 0)) 0)/6)-_)
  rw [(FI_susceptibility_unnormalized (N:=N) 0).2]
  push_cast;ring

def microscopicTwo (N:ℕ):ℝ:=(groupedReadout N 1 0).re
def microscopicFour (N:ℕ):ℝ:=(groupedReadout N 2 0).re

theorem normalizing_real_partition (N:ℕ):((partition 1 N 0).re:ℂ)=partition 1 N 0:=by
  have e:=real_biflavored_partition N 0 0
  simpa only [recover_FI_partition,zero_mul,mul_zero] using e

theorem normalized_real_operator (N:ℕ)(F:Vec N→ℂ):
    (normalized 0 F).re=(unnormalized 0 F).re/(partition 1 N 0).re:=by
  rw [normalized,mul_zero,←normalizing_real_partition N,Complex.div_ofReal_re,Complex.ofReal_re]

theorem measured_two_real (N:ℕ):
    microscopicTwo N=(unnormalized 0 (fun x:Vec N=>(quadraticWick x:ℂ))).re/(partition 1 N 0).re:=by
  rw [microscopicTwo,original_two_leg_readout,normalized_real_operator]

theorem measured_four_real (N:ℕ):
    microscopicFour N=(unnormalized 0 (fun x:Vec N=>(extremalMoment x 2:ℂ))).re/(partition 1 N 0).re:=by
  rw [microscopicFour,groupedReadout,normalized_real_operator]

#print axioms grouped_box_is_gaussian
#print axioms calibrated_physical_quartic
end AdS4CFT3.M2AllRankOrdered
