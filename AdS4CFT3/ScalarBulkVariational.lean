import AdS4CFT3.ScalarBulkSpace
import AdS4CFT3.ScalarLegendre

/-! Full off-shell Euclidean variational dictionary, integrating over both
the radial coordinate and the continuum of real Fourier amplitudes. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def bulkFibreAction (s:ℝ)(u:FourierEnergyField)(ξ:E3):=radialEnergy s (physicalFrequencySq ξ) (u.val ξ)
def traceCost (s:ℝ)(u:FourierEnergyField)(ξ:E3):=spectralWeight s ξ*(u.trace ξ)^2/2
def regularMatches (s:ℝ)(u:FourierEnergyField)(J:E3→ℝ):=∀ᵐξ:E3,∀z:ℝ,0<z→u.val ξ z=J ξ*altProfile s (physicalFrequencySq ξ) z
def bulkResidual {s:ℝ}(hs:0<s)(ht:s<1)(u:FourierEnergyField):FourierEnergyField:=u.subField (regularFourierExtension hs ht u.trace u.trace_meas)
@[fun_prop] theorem traceCost_meas (s:ℝ)(u:FourierEnergyField):Measurable (traceCost s u) := by unfold traceCost;fun_prop

private theorem fibre_bounds {s:ℝ}(hs:0<s)(ht:s<1){u:FourierEnergyField}(hi:u.Finite s):∀ᵐξ:E3,
    traceCost s u ξ≤bulkFibreAction s u ξ ∧
    (bulkFibreAction s u ξ=traceCost s u ξ ↔ ∀z:ℝ,0<z→u.val ξ z=u.trace ξ*altProfile s (physicalFrequencySq ξ) z) := by
  filter_upwards [u.radialAC,(u.finite_iff s).mp hi |>.1,u.trace_intrinsic,volume.ae_ne (0:E3)] with ξ hac hfin hj hx
  have H:=radial_Sobolev_principle hs ht (frequency_pos hx) hac hfin
  rw[←hj] at H;unfold traceCost bulkFibreAction spectralWeight;rw[mul_comm (dtnWeight s (physicalFrequencySq ξ))];exact H

/-- Trace theorem for an off-shell continuum field, derived from its
product-measure positive action. Weighted square integrability of its
boundary source is a *conclusion*, not an input. -/
theorem bulk_trace_form_domain {s:ℝ}(hs:0<s)(ht:s<1){u:FourierEnergyField}(hi:u.Finite s):
    DirichletFormDomain s u.trace := by
  have hA:Integrable (bulkFibreAction s u):=((u.finite_iff s).mp hi).2
  apply (hA.const_mul 2).mono' ((spectralWeight_meas s).mul (u.trace_meas.pow_const 2)).aestronglyMeasurable
  filter_upwards [fibre_bounds hs ht hi] with ξ h
  have hp:0≤spectralWeight s ξ*(u.trace ξ)^2:=mul_nonneg (spectralWeight_nonneg hs ht _) (sq_nonneg _)
  change ‖spectralWeight s ξ*(u.trace ξ)^2‖≤2*bulkFibreAction s u ξ
  rw[Real.norm_of_nonneg hp];have hh:=h.1;unfold traceCost at hh;linarith

private theorem fibre_gap {s:ℝ}(hs:0<s)(ht:s<1){u:FourierEnergyField}(hi:u.Finite s):∀ᵐξ:E3,
    radialEnergyFinite s (physicalFrequencySq ξ) ((bulkResidual hs ht u).val ξ) ∧
    bulkFibreAction s u ξ=traceCost s u ξ+bulkFibreAction s (bulkResidual hs ht u) ξ := by
  filter_upwards [u.radialAC,(u.finite_iff s).mp hi |>.1,u.trace_intrinsic,volume.ae_ne (0:E3)] with ξ hac hfin hj hx
  have H:=radial_Sobolev_gap hs ht (frequency_pos hx) hac hfin
  rw[←hj] at H;refine ⟨H.1,?_⟩
  unfold traceCost bulkFibreAction spectralWeight;rw[mul_comm (dtnWeight s (physicalFrequencySq ξ))];exact H.2

/-- Orthogonal action decomposition on the complete half space:
S_B[u]=E_D[Tr u]+S_B[u−Ext(Tr u)]. Both terms on the right are genuinely
finite Lebesgue integrals, including the residual bulk field. -/
theorem offShell_bulk_gap {s:ℝ}(hs:0<s)(ht:s<1){u:FourierEnergyField}(hi:u.Finite s):
    (bulkResidual hs ht u).Finite s ∧ u.action s=DirichletFormAction s u.trace+(bulkResidual hs ht u).action s := by
  let R:=bulkResidual hs ht u;let A:=bulkFibreAction s u;let B:=traceCost s u;let C:=bulkFibreAction s R
  have hA:Integrable A:=((u.finite_iff s).mp hi).2
  have hB:Integrable B:=(bulk_trace_form_domain hs ht hi).div_const 2
  have hFG:=fibre_gap hs ht hi
  have hC:Integrable C := by
    apply (hA.sub hB).congr;filter_upwards [hFG] with ξ h
    change A ξ-B ξ=C ξ;have H:A ξ=B ξ+C ξ:=h.2;linarith
  have hR:R.Finite s:=(R.finite_iff s).mpr ⟨hFG.mono (fun _ hh=>hh.1),hC⟩
  refine ⟨hR,?_⟩
  rw[FourierEnergyField.action_Fubini s hi,FourierEnergyField.action_Fubini s hR]
  change (∫ξ:E3,A ξ)=DirichletFormAction s u.trace+(∫ξ:E3,C ξ)
  have hdir:(∫ξ:E3,B ξ)=DirichletFormAction s u.trace:=by unfold B traceCost DirichletFormAction;rw[integral_div]
  rw[←hdir,←integral_add hB hC];exact integral_congr_ae (hFG.mono fun _ hh=>hh.2)

theorem offShell_bulk_principle {s:ℝ}(hs:0<s)(ht:s<1){u:FourierEnergyField}(hi:u.Finite s):
    DirichletFormAction s u.trace≤u.action s ∧
    (u.action s=DirichletFormAction s u.trace ↔ regularMatches s u u.trace) := by
  let A:=bulkFibreAction s u;let B:=traceCost s u;let G:=fun ξ:E3=>A ξ-B ξ
  have hA:Integrable A:=((u.finite_iff s).mp hi).2
  have hB:Integrable B:=(bulk_trace_form_domain hs ht hi).div_const 2
  have hG:Integrable G:=hA.sub hB;have hcomp:=fibre_bounds hs ht hi
  have hn:0≤ᵐ[volume] G:=hcomp.mono fun _ hh=>sub_nonneg.mpr hh.1
  have hEI:(∫ξ:E3,G ξ)=u.action s-DirichletFormAction s u.trace := by
    change (∫ξ:E3,A ξ-B ξ)=_;rw[integral_sub hA hB,FourierEnergyField.action_Fubini s hi]
    unfold B traceCost DirichletFormAction;rw[integral_div];rfl
  have hGI:=integral_nonneg_of_ae hn;rw[hEI] at hGI
  refine ⟨sub_nonneg.mp hGI,?_⟩
  constructor
  · intro he;have hzero:(∫ξ:E3,G ξ)=0:=by rw[hEI,he,sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hG).mp hzero,hcomp] with ξ hz hξ
    apply hξ.2.mp;exact sub_eq_zero.mp hz
  · intro hmatch
    have hz:G=ᵐ[volume] 0 := by
      filter_upwards [hmatch,hcomp] with ξ hx hξ;exact sub_eq_zero.mpr (hξ.2.mpr hx)
    have hZ:=(integral_eq_zero_iff_of_nonneg_ae hn hG).mpr hz;rw[hEI] at hZ;exact sub_eq_zero.mp hZ

theorem DirichletFormAction_congr {J K:E3→ℝ}(s:ℝ)(he:J=ᵐ[volume] K):DirichletFormAction s J=DirichletFormAction s K := by
  unfold DirichletFormAction;congr 1;apply integral_congr_ae;filter_upwards [he] with ξ hξ;rw[hξ]
theorem dualPairing_congr_source (P:E3→ℝ){J K:E3→ℝ}(he:J=ᵐ[volume] K):dualPairing P J=dualPairing P K := by
  unfold dualPairing;apply integral_congr_ae;filter_upwards [he] with ξ hξ;rw[hξ]

/-- The continuum positive bulk functional, not just a boundary multiplier,
attains its minimum at the AdS regular extension of every finite-energy source. -/
theorem offShell_Dirichlet_attained {s:ℝ}(hs:0<s)(ht:s<1)(J:E3→ℝ)(hJ:Measurable J)(hD:DirichletFormDomain s J):
    IsLeast {A:ℝ|∃u:FourierEnergyField,u.Finite s ∧ u.trace=ᵐ[volume] J ∧ A=u.action s} (DirichletFormAction s J) := by
  obtain ⟨hU,hE⟩:=regularFourierExtension_energy hs ht J hJ hD
  constructor
  · exact ⟨regularFourierExtension hs ht J hJ,hU,regularFourierExtension_trace hs ht J hJ,hE.symm⟩
  · rintro A ⟨u,hi,he,rfl⟩;rw[←DirichletFormAction_congr s he];exact (offShell_bulk_principle hs ht hi).1

/-- The alternate functional is the attained maximum of the true
*off-shell* bulk problem with a Neumann source, optimized jointly over
all boundary traces and interior configurations. -/
theorem offShell_Neumann_attained {s:ℝ}(hs:0<s)(ht:s<1)(P:E3→ℝ)(hP:Measurable P)(hN:NeumannFormDomain s P):
    IsGreatest {A:ℝ|∃u:FourierEnergyField,u.Finite s ∧ A=dualPairing P u.trace-u.action s} (NeumannFormAction s P) := by
  let J:=inverseBoundaryMap s P;have hj:=inverseBoundaryMap_meas s hP;have hd:=inverse_map_domain hs ht hN
  let U:=regularFourierExtension hs ht J hj
  obtain ⟨hU,hE⟩:=regularFourierExtension_energy hs ht J hj hd
  have H:dualPairing P J=DirichletFormAction s J+NeumannFormAction s P:=(boundary_Fenchel_eq_iff hs ht hj hP hd hN).mpr EventuallyEq.rfl
  constructor
  · refine ⟨U,hU,?_⟩;rw[dualPairing_congr_source P (regularFourierExtension_trace hs ht J hj),hE,H];ring
  · rintro A ⟨u,hi,rfl⟩
    have hF:=boundary_Fenchel hs ht u.trace_meas hP (bulk_trace_form_domain hs ht hi) hN
    linarith [(offShell_bulk_principle hs ht hi).1]

/-- Equality has two independent requirements: the field solves the radial
Dirichlet problem a.e. in ξ and the boundary trace equals P/λ a.e. -/
theorem offShell_Neumann_optimizer {s:ℝ}(hs:0<s)(ht:s<1)(P:E3→ℝ)(hP:Measurable P)(hN:NeumannFormDomain s P)
    {u:FourierEnergyField}(hi:u.Finite s):
    dualPairing P u.trace-u.action s=NeumannFormAction s P ↔
      u.trace=ᵐ[volume] inverseBoundaryMap s P ∧ regularMatches s u u.trace := by
  have hd:=bulk_trace_form_domain hs ht hi
  have h1:=boundary_Fenchel hs ht u.trace_meas hP hd hN
  have h2:=offShell_bulk_principle hs ht hi
  have h3:=boundary_Fenchel_eq_iff hs ht u.trace_meas hP hd hN
  constructor
  · intro H;exact ⟨h3.mp (by linarith[h2.1]),h2.2.mp (by linarith[h2.1])⟩
  · rintro ⟨ht,hreg⟩;rw[h3.mpr ht,h2.2.mpr hreg];ring

#print axioms offShell_bulk_gap
#print axioms offShell_Neumann_attained
#print axioms offShell_Neumann_optimizer
end
end AdS4CFT3.Scalar
