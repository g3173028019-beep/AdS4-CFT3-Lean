import AdS4CFT3.ScalarBulkVariational

/-! Relevant double-trace deformation throughout the open scalar window.
The coupling f>0 adds +f/2 times the squared boundary trace to the actual
renormalized bulk action. There is no L² or L¹ assumption on the source P
beyond the natural reciprocal quadratic-form domain. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def robinWeight (s f:ℝ)(ξ:E3):=spectralWeight s ξ+f
def robinMap (s f:ℝ)(P:E3→ℝ)(ξ:E3):=P ξ/robinWeight s f ξ
def RobinFormDomain (s f:ℝ)(J:E3→ℝ):=Integrable (fun ξ:E3=>robinWeight s f ξ*(J ξ)^2)
def RobinDualDomain (s f:ℝ)(P:E3→ℝ):=Integrable (fun ξ:E3=>(P ξ)^2/robinWeight s f ξ)
def robinFormAction (s f:ℝ)(J:E3→ℝ):=(∫ξ:E3,robinWeight s f ξ*(J ξ)^2)/2
def robinDualAction (s f:ℝ)(P:E3→ℝ):=(∫ξ:E3,(P ξ)^2/robinWeight s f ξ)/2
def robinBulkAction (s f:ℝ)(u:FourierEnergyField):=u.action s+f/2*(∫ξ:E3,(u.trace ξ)^2)
def RobinBulkAdmissible (s:ℝ)(u:FourierEnergyField):=u.Finite s ∧ Integrable (fun ξ:E3=>(u.trace ξ)^2)

@[fun_prop] theorem robinWeight_meas (s f:ℝ):Measurable (robinWeight s f):=(spectralWeight_meas _).add measurable_const
@[fun_prop] theorem robinMap_meas (s f:ℝ){P:E3→ℝ}(hp:Measurable P):Measurable (robinMap s f P):=hp.div (robinWeight_meas _ _)
theorem robinWeight_pos {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ξ:E3):0<robinWeight s f ξ:=add_pos_of_nonneg_of_pos (spectralWeight_nonneg hs ht _) hf

/-- Positive coupling makes the trace domain the intersection of the
original homogeneous form domain and ordinary L². -/
theorem robin_form_domain_iff {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f){J:E3→ℝ}(hJ:Measurable J):
    RobinFormDomain s f J ↔ DirichletFormDomain s J ∧ Integrable (fun ξ=>(J ξ)^2) := by
  constructor
  · intro h;constructor
    · apply h.mono' (show Measurable (fun ξ:E3=>spectralWeight s ξ*(J ξ)^2) by fun_prop).aestronglyMeasurable
      filter_upwards with ξ
      rw[Real.norm_of_nonneg (mul_nonneg (spectralWeight_nonneg hs ht ξ) (sq_nonneg (J ξ)))];unfold robinWeight
      nlinarith only[mul_nonneg hf.le (sq_nonneg (J ξ))]
    · apply (h.div_const f).mono' (hJ.pow_const 2).aestronglyMeasurable
      filter_upwards with ξ;rw[Real.norm_of_nonneg (sq_nonneg (J ξ))]
      apply (le_div_iff₀ hf).2;unfold robinWeight
      nlinarith only [mul_nonneg (spectralWeight_nonneg hs ht ξ) (sq_nonneg (J ξ))]
  · rintro ⟨hD,hQ⟩;apply (hD.add (hQ.const_mul f)).congr
    filter_upwards with ξ;change spectralWeight s ξ*(J ξ)^2+f*(J ξ)^2=(spectralWeight s ξ+f)*(J ξ)^2;ring

private theorem robin_cost_split {s f:ℝ}{J:E3→ℝ}(hD:DirichletFormDomain s J)(hQ:Integrable (fun ξ=>(J ξ)^2)):
    robinFormAction s f J=DirichletFormAction s J+f/2*(∫ξ:E3,(J ξ)^2) := by
  have H:(∫ξ:E3,robinWeight s f ξ*(J ξ)^2)=
    (∫ξ:E3,spectralWeight s ξ*(J ξ)^2)+f*(∫ξ:E3,(J ξ)^2) := by
    rw[←integral_const_mul,←integral_add (f:=fun ξ=>spectralWeight s ξ*(J ξ)^2) (g:=fun ξ=>f*(J ξ)^2) hD (hQ.const_mul f)]
    apply integral_congr_ae;filter_upwards with ξ;unfold robinWeight;ring
  unfold robinFormAction DirichletFormAction;rw[H];ring

private theorem robin_selfgap {L:ℝ}(hL:0<L)(P J:ℝ):
    (L*J^2+P^2/L)/2-P*J=L*(J-P/L)^2/2 := by field_simp[hL.ne'];ring
private theorem robin_abs_bound {L:ℝ}(hL:0<L)(P J:ℝ):|P*J|≤(L*J^2+P^2/L)/2 := by
  rw[abs_le];constructor
  · have H:=robin_selfgap hL (-P) J;rw[neg_sq] at H
    have hn:=mul_nonneg hL.le (sq_nonneg (J-(-P)/L));linarith
  · have H:=robin_selfgap hL P J;have hn:=mul_nonneg hL.le (sq_nonneg (J-P/L));linarith

/-- Complete the square under the integral, including finiteness of the
physical source pairing. -/
theorem robin_Fenchel {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f){J P:E3→ℝ}(hJ:Measurable J)(hP:Measurable P)
    (hD:RobinFormDomain s f J)(hN:RobinDualDomain s f P):
    Integrable (fun ξ:E3=>P ξ*J ξ) ∧ dualPairing P J≤robinFormAction s f J+robinDualAction s f P ∧
    (dualPairing P J=robinFormAction s f J+robinDualAction s f P ↔ J=ᵐ[volume] robinMap s f P) := by
  let L:=robinWeight s f
  let A:=fun ξ:E3=>L ξ*(J ξ)^2;let B:=fun ξ:E3=>(P ξ)^2/L ξ;let C:=fun ξ:E3=>P ξ*J ξ
  let G:=fun ξ:E3=>L ξ*(J ξ-robinMap s f P ξ)^2/2
  have hL(ξ:E3):0<L ξ:=robinWeight_pos hs ht hf ξ
  have hAB:Integrable (fun ξ=>(A ξ+B ξ)/2) :=(hD.add hN).div_const 2
  have hC:Integrable C:=hAB.mono' (hP.mul hJ).aestronglyMeasurable (Eventually.of_forall (fun ξ=>robin_abs_bound (hL ξ) (P ξ) (J ξ)))
  have he:(fun ξ:E3=>(A ξ+B ξ)/2-C ξ)=ᵐ[volume] G:=Eventually.of_forall (fun ξ=>robin_selfgap (hL ξ) (P ξ) (J ξ))
  have hG:Integrable G:=(hAB.sub hC).congr he
  have hn:0≤G:=fun ξ=>div_nonneg (mul_nonneg (hL ξ).le (sq_nonneg _)) (by norm_num)
  have hGap:(∫ξ:E3,G ξ)=robinFormAction s f J+robinDualAction s f P-dualPairing P J := by
    rw[←integral_congr_ae he,integral_sub (f:=fun ξ=>(A ξ+B ξ)/2) (g:=C) hAB hC,integral_div,integral_add (f:=A) (g:=B) hD hN]
    change ((∫ξ:E3,A ξ)+(∫ξ:E3,B ξ))/2-(∫ξ:E3,C ξ)=(∫ξ:E3,A ξ)/2+(∫ξ:E3,B ξ)/2-(∫ξ:E3,C ξ);ring
  have hnI:0≤∫ξ:E3,G ξ :=integral_nonneg hn
  refine ⟨hC,by linarith,?_⟩
  have hzI:=integral_eq_zero_iff_of_nonneg hn hG
  constructor
  · intro hx;have hz:(∫ξ:E3,G ξ)=0:=by linarith
    filter_upwards [hzI.mp hz] with ξ he0
    change L ξ*(J ξ-robinMap s f P ξ)^2/2=0 at he0
    have heq: (J ξ-robinMap s f P ξ)^2=0:=(mul_eq_zero.mp (show L ξ*(J ξ-robinMap s f P ξ)^2=0 by linarith)).resolve_left (hL ξ).ne'
    nlinarith
  · intro heq;have Hz:G=ᵐ[volume] 0:=by filter_upwards [heq] with ξ hx;change L ξ*(J ξ-robinMap s f P ξ)^2/2=0;rw[hx];simp
    have H:=hzI.mpr Hz;linarith

theorem robin_map_domain {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f){P:E3→ℝ}(hN:RobinDualDomain s f P):
    RobinFormDomain s f (robinMap s f P) := by
  apply hN.congr;filter_upwards with ξ
  change (P ξ)^2/robinWeight s f ξ = robinWeight s f ξ*(P ξ/robinWeight s f ξ)^2
  field_simp[(robinWeight_pos hs ht hf ξ).ne']

/-- Finite positive-coupling regular source obeys flux + f·trace = P
at each Fourier frequency, including ξ=0. -/
theorem robin_source_equation {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(P:E3→ℝ)(ξ:E3):
    forwardBoundaryMap s (robinMap s f P) ξ+f*robinMap s f P ξ=P ξ := by
  unfold forwardBoundaryMap robinMap;rw[←add_mul];change robinWeight s f ξ*(P ξ/robinWeight s f ξ)=P ξ
  field_simp[(robinWeight_pos hs ht hf ξ).ne']

private theorem robin_bulk_lower {s f:ℝ}(hs:0<s)(ht:s<1){u:FourierEnergyField}(hu:RobinBulkAdmissible s u):
    robinFormAction s f u.trace≤robinBulkAction s f u ∧
    (robinBulkAction s f u=robinFormAction s f u.trace ↔ regularMatches s u u.trace) := by
  have H:=offShell_bulk_principle hs ht hu.1
  rw[robin_cost_split (bulk_trace_form_domain hs ht hu.1) hu.2];unfold robinBulkAction
  exact ⟨by linarith[H.1],by rw[add_left_inj];exact H.2⟩

/-- The genuine attained Robin variational value over all interior
fields: J=P/(λ+f), not a boundary rule imposed independently. -/
theorem offShell_Robin_maximum {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(P:E3→ℝ)(hP:Measurable P)(hN:RobinDualDomain s f P):
    IsGreatest {A:ℝ|∃u:FourierEnergyField,RobinBulkAdmissible s u ∧ A=dualPairing P u.trace-robinBulkAction s f u}
      (robinDualAction s f P) := by
  let J:=robinMap s f P;have hJ:=robinMap_meas s f hP
  have hJR:=robin_map_domain hs ht hf hN;obtain ⟨hD,hQ⟩:=(robin_form_domain_iff hs ht hf hJ).mp hJR
  let U:=regularFourierExtension hs ht J hJ
  have hUe:=regularFourierExtension_energy hs ht J hJ hD
  have hUt:U.trace=ᵐ[volume] J:=regularFourierExtension_trace hs ht J hJ
  have hUad:RobinBulkAdmissible s U:=⟨hUe.1,hQ.congr (hUt.mono fun ξ hx=>by change (J ξ)^2=(U.trace ξ)^2;rw[hx])⟩
  have hF:=((robin_Fenchel hs ht hf hJ hP hJR hN).2.2).mpr EventuallyEq.rfl
  have hUr:robinBulkAction s f U=robinFormAction s f J:=by
    unfold robinBulkAction;rw[hUe.2,robin_cost_split hD hQ,integral_congr_ae (hUt.mono fun ξ hx=>congrArg (fun x:ℝ=>x^2) hx)]
  constructor
  · refine ⟨U,hUad,?_⟩;rw[dualPairing_congr_source P hUt,hUr];linarith
  · rintro _ ⟨u,hu,rfl⟩
    have h:=robin_Fenchel hs ht hf u.trace_meas hP ((robin_form_domain_iff hs ht hf u.trace_meas).mpr ⟨bulk_trace_form_domain hs ht hu.1,hu.2⟩) hN
    linarith [h.2.1,(robin_bulk_lower hs ht (f:=f) hu).1]

theorem offShell_Robin_optimizer {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(P:E3→ℝ)(hP:Measurable P)(hN:RobinDualDomain s f P)
    {u:FourierEnergyField}(hu:RobinBulkAdmissible s u):
    dualPairing P u.trace-robinBulkAction s f u=robinDualAction s f P ↔
      u.trace=ᵐ[volume] robinMap s f P ∧ regularMatches s u u.trace := by
  have h:=robin_Fenchel hs ht hf u.trace_meas hP ((robin_form_domain_iff hs ht hf u.trace_meas).mpr ⟨bulk_trace_form_domain hs ht hu.1,hu.2⟩) hN
  have hb:=robin_bulk_lower hs ht (f:=f) hu
  constructor
  · intro H;exact ⟨h.2.2.mp (by linarith[h.2.1,hb.1]),hb.2.mp (by linarith[h.2.1,hb.1])⟩
  · rintro ⟨h1,h2⟩;rw[h.2.2.mpr h1,hb.2.mpr h2];ring

#print axioms offShell_Robin_maximum
#print axioms offShell_Robin_optimizer
end
end AdS4CFT3.Scalar
