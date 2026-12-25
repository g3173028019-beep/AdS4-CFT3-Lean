import AdS4CFT3.M2TwoCurrentQuarticPolarization
import AdS4CFT3.M2AllRankOriginalMixedMassObservables
import AdS4CFT3.M2AllRankExtremalSourceWard
/-! # Unit-GNO fourth Ward derivative in terms of actual protected operators
Two descriptions of the derivatives are identified by uniqueness of the
*original* two-node Abel limit, not by matching four-point coefficients.
The difference in normalizations between the Fourier electric charge and
the 1d chiral displacement is retained. The resulting diagonal quartic
has a grouped protected four-stress observable, a normal-order contact
subtraction, and a positive raw charge-square × two-stress insertion.
No claim about the sign of the connected four-current logarithm follows. -/
noncomputable section
open scoped Classical ContDiff Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset M2AllRankOrdered
variable {n:ℕ}

theorem partition_two_exact_unit_descriptions (N:ℕ):
    spectralTwoMass 1 N=canonicalTwoMass N:=by
  funext a b
  exact tendsto_nhds_unique (original_two_node_limit (by decide:0<1) N a b) (original_two_mass_Abel_limit N a b)

theorem all_normalized_fourier_operators (N r s:ℕ)(a b:ℝ):
    fullMassMoment 1 N r s a b=originalGraded N s r a b:=by
  rw [←(complete_microscopic_mass_tensor 1 N r s a b).1,partition_two_exact_unit_descriptions]
  exact (full_microscopic_bimass_Ward N s r a b).1

theorem source_axis_fourth_is_grouped_operator (N:ℕ):
    fullMassMoment 1 N 4 0 0 0=
      ((π:ℂ)^4/8)*(3*unnormalized 0 (fun x:Vec N=>(extremalMoment x 2:ℂ))-
        4*unnormalized 0 (fun x:Vec N=>(quadraticWick x:ℂ))):=by
  have F:(fun t=>spectralTwoMass 1 N t 0)=partition 1 N:=
    funext (fun t=>(both_original_mass_axes (by decide:0<1) N t).2)
  rw [←(complete_microscopic_mass_tensor 1 N 4 0 0 0).1,iteratedDeriv_zero]
  rw [F];exact calibrated_physical_quartic N

theorem two_node_charge_square_contact (N:ℕ):
    fullMassMoment 1 N 2 2 0 0=
      ((π^2/(8*(N.factorial:ℝ))*(∫q:Vec N,minor 1 q*(total q)^2*quadraticWick q):ℝ):ℂ):=by
  rw [all_normalized_fourier_operators,positive_mass_mixed_fourth_raw]

theorem original_unit_topological_fourth (N:ℕ):
    iteratedDeriv 4 (fun ξ=>spectralTwoMass 1 N (2*ξ) (2*ξ)) 0=
      (4*(π:ℂ)^4)*(3*unnormalized 0 (fun x:Vec N=>(extremalMoment x 2:ℂ))-
        4*unnormalized 0 (fun x:Vec N=>(quadraticWick x:ℂ)))+
      ((12*π^2/(N.factorial:ℝ)*(∫q:Vec N,minor 1 q*(total q)^2*quadraticWick q):ℝ):ℂ):=by
  have H:=unit_GNO_fourth_original_partition 1 N
  simp only [Nat.cast_one,div_one] at H
  rw [H,source_axis_fourth_is_grouped_operator,two_node_charge_square_contact]
  push_cast;ring

#print axioms all_normalized_fourier_operators
#print axioms original_unit_topological_fourth
end AdS4CFT3.MassGas.TwoSource
