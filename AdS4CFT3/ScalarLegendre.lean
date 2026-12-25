import AdS4CFT3.ScalarAlternateAction

/-! A proper Legendre–Fenchel variational dictionary for both scalar
quantizations in the open BF window. The primal quadratic action has
already been derived from the physical bulk action, not defined by duality. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def NeumannFormDomain (s:ℝ)(P:E3→ℝ):=Integrable (fun ξ:E3=>(P ξ)^2/spectralWeight s ξ)
def NeumannFormAction (s:ℝ)(P:E3→ℝ):=(∫ξ:E3,(P ξ)^2/spectralWeight s ξ)/2
def dualPairing (P J:E3→ℝ):=∫ξ:E3,P ξ*J ξ
def inverseBoundaryMap (s:ℝ)(P:E3→ℝ)(ξ:E3):=P ξ/spectralWeight s ξ
def forwardBoundaryMap (s:ℝ)(J:E3→ℝ)(ξ:E3):=spectralWeight s ξ*J ξ
@[fun_prop] theorem inverseBoundaryMap_meas (s:ℝ){P:E3→ℝ}(h:Measurable P):Measurable (inverseBoundaryMap s P):=h.div (spectralWeight_meas s)
@[fun_prop] theorem forwardBoundaryMap_meas (s:ℝ){J:E3→ℝ}(h:Measurable J):Measurable (forwardBoundaryMap s J):=(spectralWeight_meas s).mul h

private theorem point_gap {l:ℝ}(hl:0<l)(J P:ℝ):
    (l*J^2+P^2/l)/2-P*J=l*(J-P/l)^2/2 := by field_simp[hl.ne'];ring
private theorem point_dom {l:ℝ}(hl:0<l)(J P:ℝ): |P*J|≤(l*J^2+P^2/l)/2 := by
  rw[abs_le];constructor
  · have H:=point_gap hl J (-P);have hpos:=div_nonneg (mul_nonneg hl.le (sq_nonneg (J-(-P)/l))) (by norm_num:(0:ℝ)≤2)
    rw [neg_sq] at H;linarith
  · have H:=point_gap hl J P;have hpos:=div_nonneg (mul_nonneg hl.le (sq_nonneg (J-P/l))) (by norm_num:(0:ℝ)≤2);linarith

theorem form_pair_integrable {s:ℝ}(hs:0<s)(hs':s<1){J P:E3→ℝ}
    (hJ:Measurable J)(hP:Measurable P)(hD:DirichletFormDomain s J)(hN:NeumannFormDomain s P):
    Integrable (fun ξ:E3=>P ξ*J ξ) := by
  apply ((hD.add hN).div_const 2).mono' (hP.mul hJ).aestronglyMeasurable
  filter_upwards [spectralWeight_ae_pos hs hs'] with ξ hξ using point_dom hξ (J ξ) (P ξ)

private def formGap (s:ℝ)(J P:E3→ℝ)(ξ:E3):=spectralWeight s ξ*(J ξ-inverseBoundaryMap s P ξ)^2/2
private theorem formGapEq {s:ℝ}(hs:0<s)(hs':s<1)(J P:E3→ℝ):
    (fun ξ:E3=>(spectralWeight s ξ*(J ξ)^2+(P ξ)^2/spectralWeight s ξ)/2-P ξ*J ξ)=ᵐ[volume] formGap s J P := by
  filter_upwards [spectralWeight_ae_pos hs hs'] with ξ hξ using point_gap hξ (J ξ) (P ξ)

private theorem formGapInt {s:ℝ}(hs:0<s)(hs':s<1){J P:E3→ℝ}
    (hJ:Measurable J)(hP:Measurable P)(hD:DirichletFormDomain s J)(hN:NeumannFormDomain s P):Integrable (formGap s J P) :=
  (((hD.add hN).div_const 2).sub (form_pair_integrable hs hs' hJ hP hD hN)).congr (formGapEq hs hs' J P)
private theorem formGapIdentity {s:ℝ}(hs:0<s)(hs':s<1){J P:E3→ℝ}
    (hJ:Measurable J)(hP:Measurable P)(hD:DirichletFormDomain s J)(hN:NeumannFormDomain s P):
    DirichletFormAction s J+NeumannFormAction s P-dualPairing P J=∫ξ:E3,formGap s J P ξ := by
  let D:=fun ξ:E3=>spectralWeight s ξ*(J ξ)^2
  let N:=fun ξ:E3=>(P ξ)^2/spectralWeight s ξ
  let B:=fun ξ:E3=>P ξ*J ξ
  have hsum : Integrable (fun ξ=>D ξ+N ξ) := hD.add hN
  have hhalf : Integrable (fun ξ=>(D ξ+N ξ)/2) := hsum.div_const 2
  rw [←integral_congr_ae (formGapEq hs hs' J P)]
  change (∫ξ:E3,D ξ)/2+(∫ξ:E3,N ξ)/2-(∫ξ:E3,B ξ)=∫ξ:E3,(D ξ+N ξ)/2-B ξ
  rw [integral_sub (f:=fun ξ=>(D ξ+N ξ)/2) (g:=B) hhalf (form_pair_integrable hs hs' hJ hP hD hN),integral_div,integral_add (f:=D) (g:=N) hD hN];ring

/-- Sharp Young/Fenchel inequality on the natural weighted L² domains. -/
theorem boundary_Fenchel {s:ℝ}(hs:0<s)(hs':s<1){J P:E3→ℝ}
    (hJ:Measurable J)(hP:Measurable P)(hD:DirichletFormDomain s J)(hN:NeumannFormDomain s P):
    dualPairing P J≤DirichletFormAction s J+NeumannFormAction s P := by
  apply sub_nonneg.mp;rw [formGapIdentity hs hs' hJ hP hD hN]
  exact integral_nonneg (fun ξ=>div_nonneg (mul_nonneg (spectralWeight_nonneg hs hs' _) (sq_nonneg _)) (by norm_num))

/-- Equality iff the Neumann datum is the actual forward multiplier, or
equivalently J=P/λ almost everywhere (the isolated zero mode is harmless). -/
theorem boundary_Fenchel_eq_iff {s:ℝ}(hs:0<s)(hs':s<1){J P:E3→ℝ}
    (hJ:Measurable J)(hP:Measurable P)(hD:DirichletFormDomain s J)(hN:NeumannFormDomain s P):
    dualPairing P J=DirichletFormAction s J+NeumannFormAction s P ↔ J=ᵐ[volume] inverseBoundaryMap s P := by
  have hnon : 0≤formGap s J P := fun ξ=>div_nonneg (mul_nonneg (spectralWeight_nonneg hs hs' _) (sq_nonneg _)) (by norm_num)
  have hiff:=integral_eq_zero_iff_of_nonneg hnon (formGapInt hs hs' hJ hP hD hN)
  have hi:=formGapIdentity hs hs' hJ hP hD hN
  constructor
  · intro he;have hz:(∫ξ:E3,formGap s J P ξ)=0 := by linarith
    filter_upwards [hiff.mp hz,spectralWeight_ae_pos hs hs'] with ξ hzero hp
    change spectralWeight s ξ*(J ξ-inverseBoundaryMap s P ξ)^2/2=0 at hzero
    have H:(J ξ-inverseBoundaryMap s P ξ)^2=0 := by
      apply (mul_eq_zero.mp (show spectralWeight s ξ*(J ξ-inverseBoundaryMap s P ξ)^2=0 by linarith)).resolve_left hp.ne'
    nlinarith
  · intro he
    have hzero:formGap s J P=ᵐ[volume] 0 := by filter_upwards [he] with ξ hξ;change spectralWeight s ξ*(J ξ-inverseBoundaryMap s P ξ)^2/2=0;rw[hξ];simp
    have hz:=hiff.mpr hzero;linarith

theorem inverse_map_domain {s:ℝ}(hs:0<s)(hs':s<1){P:E3→ℝ}(hN:NeumannFormDomain s P):
    DirichletFormDomain s (inverseBoundaryMap s P) := by
  apply hN.congr
  filter_upwards [spectralWeight_ae_pos hs hs'] with ξ hp
  change (P ξ)^2/spectralWeight s ξ=spectralWeight s ξ*(P ξ/spectralWeight s ξ)^2;field_simp[hp.ne']
theorem forward_map_domain {s:ℝ}(hs:0<s)(hs':s<1){J:E3→ℝ}(hD:DirichletFormDomain s J):
    NeumannFormDomain s (forwardBoundaryMap s J) := by
  apply hD.congr
  filter_upwards [spectralWeight_ae_pos hs hs'] with ξ hp
  change spectralWeight s ξ*(J ξ)^2=(spectralWeight s ξ*J ξ)^2/spectralWeight s ξ;field_simp[hp.ne']

theorem map_inverse_ae {s:ℝ}(hs:0<s)(hs':s<1)(P:E3→ℝ):forwardBoundaryMap s (inverseBoundaryMap s P)=ᵐ[volume] P := by
  filter_upwards [spectralWeight_ae_pos hs hs'] with ξ hp
  change spectralWeight s ξ*(P ξ/spectralWeight s ξ)=P ξ;field_simp[hp.ne']
theorem inverse_map_ae {s:ℝ}(hs:0<s)(hs':s<1)(J:E3→ℝ):inverseBoundaryMap s (forwardBoundaryMap s J)=ᵐ[volume] J := by
  filter_upwards [spectralWeight_ae_pos hs hs'] with ξ hp
  change spectralWeight s ξ*J ξ/spectralWeight s ξ=J ξ;field_simp[hp.ne']

/-- Not an exponent swap: the supremum is attained, with unique a.e.
optimizer P/λ. The concave on-shell convention W_N=E_D−∫PJ equals −E_D*. -/
theorem alternate_is_Legendre_maximum {s:ℝ}(hs:0<s)(hs':s<1){P:E3→ℝ}(hP:Measurable P)(hN:NeumannFormDomain s P):
    IsGreatest {v:ℝ | ∃J:E3→ℝ, Measurable J ∧ DirichletFormDomain s J ∧ v=dualPairing P J-DirichletFormAction s J} (NeumannFormAction s P) := by
  constructor
  · let J:=inverseBoundaryMap s P;have hm:=inverseBoundaryMap_meas s hP;have hd:=inverse_map_domain hs hs' hN
    refine ⟨J,hm,hd,?_⟩
    have H:=(boundary_Fenchel_eq_iff hs hs' hm hP hd hN).2 Filter.EventuallyEq.rfl
    dsimp[J];linarith
  · rintro _ ⟨J,hJ,hD,rfl⟩
    linarith [boundary_Fenchel hs hs' hJ hP hD hN]

/-- Dirichlet first variation in every finite-energy direction: the conjugate
source is P=λJ. Together with the supremum, this fixes the Legendre map. -/
theorem Dirichlet_first_variation {s:ℝ}(hs:0<s)(hs':s<1){J h:E3→ℝ}
    (hJ:Measurable J)(hh:Measurable h)(hD:DirichletFormDomain s J)(hH:DirichletFormDomain s h):
    HasDerivAt (fun t:ℝ=>DirichletFormAction s (fun ξ=>J ξ+t*h ξ)) (dualPairing (forwardBoundaryMap s J) h) 0 := by
  let P:=forwardBoundaryMap s J
  have hpi:=form_pair_integrable hs hs' hh (forwardBoundaryMap_meas s hJ) hH (forward_map_domain hs hs' hD)
  have H(t:ℝ):DirichletFormAction s (fun ξ=>J ξ+t*h ξ)=DirichletFormAction s J+t*dualPairing P h+t^2*DirichletFormAction s h := by
    have he:(∫ξ:E3,spectralWeight s ξ*(J ξ+t*h ξ)^2)=
        (∫ξ:E3,spectralWeight s ξ*(J ξ)^2)+(2*t)*(∫ξ:E3,P ξ*h ξ)+t^2*(∫ξ:E3,spectralWeight s ξ*(h ξ)^2) := by
      let A:=fun ξ:E3=>spectralWeight s ξ*(J ξ)^2
      let B:=fun ξ:E3=>P ξ*h ξ
      let C:=fun ξ:E3=>spectralWeight s ξ*(h ξ)^2
      have hb:Integrable (fun ξ=>(2*t)*B ξ) :=hpi.const_mul (2*t)
      have hc:Integrable (fun ξ=>t^2*C ξ) :=hH.const_mul (t^2)
      have hab:Integrable (fun ξ=>A ξ+(2*t)*B ξ) :=hD.add hb
      calc
        _ = ∫ξ:E3,(A ξ+(2*t)*B ξ)+t^2*C ξ := by
          apply integral_congr_ae;refine Eventually.of_forall (fun ξ=>?_);unfold A B C P forwardBoundaryMap;ring
        _ = _ := by rw[integral_add (f:=fun ξ=>A ξ+(2*t)*B ξ) (g:=fun ξ=>t^2*C ξ) hab hc,integral_add (f:=A) (g:=fun ξ=>(2*t)*B ξ) hD hb,integral_const_mul,integral_const_mul]
    unfold DirichletFormAction dualPairing;rw[he];ring
  rw [show (fun t:ℝ=>DirichletFormAction s (fun ξ=>J ξ+t*h ξ))=fun t=>DirichletFormAction s J+t*dualPairing P h+t^2*DirichletFormAction s h from funext H]
  apply (((hasDerivAt_const 0 _).add ((hasDerivAt_id 0).mul_const _)).add ((hasDerivAt_pow 2 0).mul_const _)).congr_deriv;norm_num <;> rfl

/-- General continuous-source trace for Fourier packets; the Fourier
amplitude is L¹, without requiring its position-space transform to be L¹. -/
theorem Fourier_source_trace {s:ℝ}(hs:0<s)(x:E3){g θ:E3→ℝ}(hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ) :
    Tendsto (fun z:ℝ=>z^(3/2+s-3)*sourcedField (3/2+s) (fourierPacket g θ) x z) (𝓝[>]0) (𝓝 (fourierPacket g θ x)) := by
  let A:=spectralAmplitude g θ x
  have hAm:=amplitude_meas hgm hθ x
  have H:=tendsto_integral_filter_of_dominated_convergence (l:=𝓝[>] (0:ℝ))
    (F:=fun (z:ℝ)(ξ:E3)=>A ξ*modeProfile s (physicalFrequencySq ξ*z^2)) (f:=A) (fun ξ:E3=>|g ξ|)
    (Eventually.of_forall (fun z=>(hAm.mul ((modeProfile_measurable s).comp (show Measurable (fun ξ:E3=>physicalFrequencySq ξ*z^2) by fun_prop))).aestronglyMeasurable)) (Eventually.of_forall (fun z=>Eventually.of_forall (fun ξ=>by
      have hbd:=modeProfile_mem_unit hs (mul_nonneg (frequency_nonneg ξ) (sq_nonneg z))
      rw[Real.norm_eq_abs,abs_mul,abs_of_nonneg hbd.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hbd.2).trans (amplitude_abs g θ x ξ)))) hg.norm (by
        filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
        have hh:=((modeProfile_boundary hs).comp (frequency_cutoff_tendsto (frequency_pos hξ))).const_mul (A ξ)
        simpa only [mul_one,Function.comp_apply] using hh)
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with z hz using (finite_packet_profile hs hz x hg hθ).symm

private theorem inverse_packet_moment {s:ℝ}(hs:0<s)(hs':s<1){P:E3→ℝ}(hi:Integrable P):
    HasSpectralMoment (inverseBoundaryMap s P) s := by
  let K:=2*(Gamma (1-s)/Gamma s)
  have hK:0<K:=mul_pos (by norm_num) (div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos hs))
  apply (hi.norm.div_const K).congr
  filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
  let w:=physicalFrequencySq ξ;have hw:0<w:=frequency_pos hξ
  change |P ξ|/K=|P ξ/(K*w^s)| *w^s
  rw [abs_div,abs_of_pos (mul_pos hK (rpow_pos_of_pos hw _))];field_simp[hK.ne',(rpow_pos_of_pos hw _).ne']

/-- The variational optimizer supplies a single *actual* regular bulk field
whose UV trace is J=P/λ, and whose outward canonical momentum is the given
Neumann source P. The extra two L¹ assumptions are only for pointwise Fourier
reconstruction, not for the weighted Hilbert-form Legendre theorem. -/
theorem alternate_trace_and_flux {s:ℝ}(hs:0<s)(hs':s<1)(x:E3){P θ:E3→ℝ}
    (hP:Measurable P)(hi:Integrable P)(hJ:Integrable (inverseBoundaryMap s P))(hθ:Measurable θ):
    Tendsto (fun z:ℝ=>z^(3/2+s-3)*sourcedField (3/2+s) (fourierPacket (inverseBoundaryMap s P) θ) x z)
        (𝓝[>]0) (𝓝 (fourierPacket (inverseBoundaryMap s P) θ x)) ∧
    Tendsto (fun z:ℝ=> -subtractedRadialResponse (3/2+s) (sourcedField (3/2+s) (fourierPacket (inverseBoundaryMap s P) θ) x) z)
        (𝓝[>]0) (𝓝 (fourierPacket P θ x)) := by
  let J:=inverseBoundaryMap s P;have hjm:=inverseBoundaryMap_meas s hP
  refine ⟨Fourier_source_trace hs x hjm hJ hθ,?_⟩
  have H:=(canonical_fourier_packet hs hs' x hjm hJ hθ (inverse_packet_moment hs hs' hi)).neg
  have hc(ξ:E3):(-2*s)*spectralResponse s ξ=spectralWeight s ξ := by
    unfold spectralResponse spectralWeight dtnWeight physicalFrequencySq;field_simp[hs.ne']
  have he: -((2*s)*∫ξ:E3,J ξ*spectralResponse s ξ*phasedCos θ x ξ)=fourierPacket P θ x := by
    unfold fourierPacket
    rw [←neg_mul,←integral_const_mul]
    apply integral_congr_ae;filter_upwards [map_inverse_ae hs hs' P] with ξ hx
    have hy:spectralWeight s ξ*J ξ=P ξ:=hx
    calc
      _ = ((-2*s)*spectralResponse s ξ)*J ξ*phasedCos θ x ξ := by ring
      _ = _ := by rw [hc,hy]
  rw[he] at H;exact H

theorem Neumann_action_at_inverse {s:ℝ}(hs:0<s)(hs':s<1)(P:E3→ℝ):
    NeumannFormAction s P=DirichletFormAction s (inverseBoundaryMap s P) := by
  unfold NeumannFormAction DirichletFormAction;congr 1;apply integral_congr_ae
  filter_upwards [spectralWeight_ae_pos hs hs'] with ξ hp
  change (P ξ)^2/spectralWeight s ξ=spectralWeight s ξ*(P ξ/spectralWeight s ξ)^2;field_simp[hp.ne']

/-- The reverse variational derivative gives the inverse boundary datum. -/
theorem Neumann_first_variation {s:ℝ}(hs:0<s)(hs':s<1){P Q:E3→ℝ}
    (hP:Measurable P)(hQ:Measurable Q)(hN:NeumannFormDomain s P)(hM:NeumannFormDomain s Q):
    HasDerivAt (fun t:ℝ=>NeumannFormAction s (fun ξ=>P ξ+t*Q ξ)) (dualPairing Q (inverseBoundaryMap s P)) 0 := by
  let J:=inverseBoundaryMap s P;let h:=inverseBoundaryMap s Q
  have H:=Dirichlet_first_variation hs hs' (inverseBoundaryMap_meas s hP) (inverseBoundaryMap_meas s hQ)
    (inverse_map_domain hs hs' hN) (inverse_map_domain hs hs' hM)
  have he(t:ℝ):NeumannFormAction s (fun ξ=>P ξ+t*Q ξ)=DirichletFormAction s (fun ξ=>J ξ+t*h ξ) := by
    rw[Neumann_action_at_inverse hs hs'];congr 1;funext ξ;change (P ξ+t*Q ξ)/spectralWeight s ξ=P ξ/spectralWeight s ξ+t*(Q ξ/spectralWeight s ξ);ring
  rw [show (fun t:ℝ=>NeumannFormAction s (fun ξ=>P ξ+t*Q ξ))=fun t=>DirichletFormAction s (fun ξ=>J ξ+t*h ξ) from funext he]
  apply H.congr_deriv;unfold dualPairing;apply integral_congr_ae
  filter_upwards [map_inverse_ae hs hs' P] with ξ hξ
  change forwardBoundaryMap s (inverseBoundaryMap s P) ξ*inverseBoundaryMap s Q ξ=Q ξ*inverseBoundaryMap s P ξ
  rw [hξ];unfold inverseBoundaryMap;ring

#print axioms alternate_is_Legendre_maximum
#print axioms Neumann_first_variation
#print axioms alternate_trace_and_flux
end
end AdS4CFT3.Scalar
