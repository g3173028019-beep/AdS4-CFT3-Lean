import AdS4CFT3.M2ConnectedPhysicalFourCurrent
import AdS4CFT3.M2UnitLevelFIQuarticPhysicalOperators
import AdS4CFT3.M2AllRankConnectedTwoMassCovariance
/-! # Matching the true connected FI four-point function to microscopic stress operators
After identifying the actual level-one electric and displacement
partitions, the same axial two-point coefficient has two independently
normalized realizations: −⟨T²⟩/4 and −π²⟨W⟩/2. This removes precisely
the disconnected ⟨T²⟩⟨W⟩ piece from the mixed diagonal four-current
response. The remaining covariance is on the positive interacting
Cartan determinant; it is not assigned a universal sign. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror M2AllRankOrdered MeasureTheory Real

def measuredAxialTwo (N:ℕ):ℝ:=(rayGrade 1 N 1 0 2 0).re/(partition 1 N 0).re

theorem axial_ray_equals_tensor (k N:ℕ):
    rayGrade k N 1 0 2 0=fullMassMoment k N 2 0 0 0:=by
  have H:=congrFun (iterated_along_genuine_ray k N 1 0 2) 0
  simp only [one_mul,zero_mul] at H
  have D:=(complete_microscopic_mass_tensor k N 2 0 0 0).1
  rw [iteratedDeriv_zero] at D;exact H.symm.trans D

theorem axial_charge_and_contact_same_measure (N:ℕ):
    measuredAxialTwo N= -(1/4:ℝ)*sphereMoment N (fun x=>(total x)^2) ∧
    measuredAxialTwo N= -(π^2/2)*sphereMoment N quadraticWick:=by
  let M:=rankMass N
  have mn:M≠0:=(absolute_chamber_mass_positive (k:=1) (by decide) N).ne'
  have f0:(N.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
  have K:(partition 1 N 0).re=M/(N.factorial:ℝ):=original_sphere_at_zero 1 N
  have a:(rayGrade 1 N 1 0 2 0).re=physicalRealGrade N 0 2 0 0:=
    congrArg Complex.re ((axial_ray_equals_tensor 1 N).trans (all_normalized_fourier_operators N 2 0 0 0))
  have b:(rayGrade 1 N 1 0 2 0).re=physicalRealGrade N 2 0 0 0:=
    congrArg Complex.re ((axial_ray_equals_tensor 1 N).trans
      ((integrated_current_transposition 1 N 2 0 0 0).trans (all_normalized_fourier_operators N 0 2 0 0)))
  constructor
  · rw [measuredAxialTwo,b,real_charge_Hessian,K];unfold sphereMoment;change _= -(1/4:ℝ)*(_/M)
    field_simp [mn,f0] <;>ring
  · rw [measuredAxialTwo,a,real_contact_Hessian,K];unfold sphereMoment;change _= -(π^2/2)*(_/M)
    field_simp [mn,f0] <;>ring

def physicalMixedCovariance (N:ℕ):ℝ:=
  sphereMoment N (fun x=>(total x)^2*quadraticWick x)-
    sphereMoment N (fun x=>(total x)^2)*sphereMoment N quadraticWick

theorem mixed_fourier_cumulant_equals_physical_covariance (N:ℕ):
    (fullMassMoment 1 N 2 2 0 0).re/(partition 1 N 0).re-(measuredAxialTwo N)^2=
      (π^2/8)*physicalMixedCovariance N:=by
  have ax:=axial_charge_and_contact_same_measure N
  have square:(measuredAxialTwo N)^2=
      (π^2/8)*sphereMoment N (fun x=>(total x)^2)*sphereMoment N quadraticWick:=by
    calc _=(-(1/4:ℝ)*sphereMoment N (fun x=>(total x)^2))*
              (-(π^2/2)*sphereMoment N quadraticWick):=by rw [←ax.1,←ax.2,pow_two]
         _=_:=by ring
  have mn:rankMass N≠0:=(absolute_chamber_mass_positive (k:=1) (by decide) N).ne'
  have f0:(N.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
  rw [square,two_node_charge_square_contact,Complex.ofReal_re,original_sphere_at_zero,physicalMixedCovariance]
  unfold sphereMoment;change _=π^2/8*(_/(rankMass N)-_*_)
  change _/(rankMass N/(N.factorial:ℝ))-_ = _
  field_simp [mn,f0] <;>ring

theorem true_unit_GNO_logarithmic_four_stress (N:ℕ):
    connectedFourTensor 1 N 2 2=
      32*(((((π:ℂ)^4/8)*(3*unnormalized 0 (fun x:Vec N=>(extremalMoment x 2:ℂ))-
        4*unnormalized 0 (fun x:Vec N=>(quadraticWick x:ℂ))))).re/(partition 1 N 0).re-
        3*(measuredAxialTwo N)^2)+12*π^2*physicalMixedCovariance N:=by
  have H:=unit_GNO_connected_four (k:=1) (by decide) N
  simp only [Nat.cast_one,div_one] at H
  change connectedFourTensor 1 N 2 2=2^4*(2*(_-3*(measuredAxialTwo N)^2)+
    6*(_-(measuredAxialTwo N)^2)) at H
  rw [mixed_fourier_cumulant_equals_physical_covariance,source_axis_fourth_is_grouped_operator] at H
  rw [H];ring

#print axioms axial_charge_and_contact_same_measure
#print axioms true_unit_GNO_logarithmic_four_stress
end AdS4CFT3.MassGas.TwoSource
