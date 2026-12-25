import AdS4CFT3.BulkScalarPowerRegulator

/-!
# Weighted zero-flux virial theorem down to the scalar unitarity bound

The unregularized vector field need not be continuous on the UV plane.
We first use the genuine divergence theorem for a smooth positive
weight, then take the limit of the field and its Euler (not ordinary)
derivative in the physical three-volume. This yields the boundary
coefficient s in the shape response without a postulated UV flux.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

def softField (q : Three→ℝ) (s ε : ℝ) (p : Three) := soft s ε (p 2)*q p

theorem soft_field_smooth {q : Three→ℝ} (Q : ContDiff ℝ 1 q) (s : ℝ) {ε : ℝ} (ep : 0<ε) :
    ContDiff ℝ 1 (softField q s ε) :=
  ((soft_smooth s ep).comp (ContinuousLinearMap.proj 2 : Three→L[ℝ]ℝ).contDiff).mul Q

theorem soft_product_virial {q : Three→ℝ} (Q : ContDiff ℝ 1 q) (s vx vy : ℝ) {ε : ℝ}
    (ep : 0<ε) (p : Three) :
    virialDensity (softField q s ε) vx vy p =
      soft s ε (p 2)*virialDensity q vx vy p+softEuler s ε (p 2)*((1-originSq 0 0 p)*q p) := by
  have Z : HasFDerivAt (fun y:Three=>y 2) (ContinuousLinearMap.proj 2) p :=
    (ContinuousLinearMap.proj 2 : Three→L[ℝ]ℝ).hasFDerivAt
  have W:=(soft_jet s ep (p 2)).comp_hasFDerivAt p Z
  have J:=W.fun_mul (Q.differentiable one_ne_zero p).hasFDerivAt
  have H : fderiv ℝ (softField q s ε) p=_ := J.fderiv
  have v : (p+translate vx vy) 2=p 2 := by change p 2+0=p 2; ring
  unfold virialDensity; rw [H]; unfold softField softEuler frac
  change (1-originSq 0 0 p)*(soft s ε (p 2)*fderiv ℝ q p (p+translate vx vy)+
    q p*((s*p 2*soft s ε (p 2)/(p 2^2+ε^2))*(p+translate vx vy) 2))+_ = _
  rw [v]; ring

theorem kernel_limit {s : ℝ} (sp : -1<s) (w : ℝ→ℝ→ℝ) (v : ℝ→ℝ) (K : ℝ)
    (cont : ∀ ε,0<ε→Continuous (w ε))
    (bound : ∀ ε,0<ε→ε≤1→∀z,0<z→z≤1→|w ε z|≤K*(2+z^s))
    (lim : ∀z,0<z→Tendsto (fun ε=>w ε z) (𝓝[>] 0) (𝓝 (v z)))
    (f : Three→ℝ) (C : Continuous f) :
    Tendsto (fun ε=>∫p in capRegion 0 0 1,w ε (p 2)*f p) (𝓝[>] 0)
      (𝓝 (∫p in capRegion 0 0 1,v (p 2)*f p)) := by
  have Kc : IsCompact enclosing := isCompact_Icc
  obtain ⟨A,hA⟩:=Kc.exists_bound_of_continuousOn C.continuousOn
  have I : IntegrableOn (fun p:Three=>(2:ℝ)+(p 2)^s) (capRegion 0 0 1) :=
    (integrableOn_const unit_meas_finite.ne).add (cap_power_integrable sp)
  apply tendsto_integral_filter_of_dominated_convergence (fun p=>A*(K*(2+(p 2)^s)))
  · filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
    exact (((cont ε ep).comp (continuous_apply 2)).mul C).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
      with ε (ep:0<ε) (e1:ε<1)
    filter_upwards [ae_restrict_mem (capRegion_meas 0 0 1)] with p hp
    have b:=bound ε ep e1.le (p 2) hp.1 ((unit_enclosed hp).2 2)
    rw [norm_mul,mul_comm A]; exact mul_le_mul b (hA p (unit_enclosed hp)) (norm_nonneg _) ((abs_nonneg _).trans b)
  · exact (I.const_mul K).const_mul A
  · filter_upwards [ae_restrict_mem (capRegion_meas 0 0 1)] with p hp using (lim (p 2) hp.1).mul_const (f p)

theorem euler_cont (s : ℝ) {ε : ℝ} (ep : 0<ε) : Continuous (softEuler s ε) := by
  have C : Continuous (frac ε) := (continuous_id.pow 2).div ((continuous_id.pow 2).add continuous_const)
    (fun z=>(add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos ep)).ne')
  exact (C.const_mul s).mul (soft_smooth s ep).continuous

def capFactor (q : Three→ℝ) (p : Three) := (1-originSq 0 0 p)*q p

theorem cap_factor_cont {q : Three→ℝ} (Q : Continuous q) : Continuous (capFactor q) := by
  unfold capFactor originSq; fun_prop

theorem fractional_virial {q : Three→ℝ} (Q : ContDiff ℝ 1 q) {s : ℝ} (sp : -1<s) (s1 : s≤1)
    (vx vy : ℝ) :
    (∫p in capRegion 0 0 1,(p 2)^s*(virialDensity q vx vy p+s*capFactor q p))=0 := by
  let A:=virialDensity q vx vy; let B:=capFactor q
  have AC : Continuous A := virial_cont Q vx vy
  have BC : Continuous B := cap_factor_cont Q.continuous
  have limA:=kernel_limit sp (soft s) (fun z=>z^s) 1 (fun _ e=>(soft_smooth s e).continuous)
    (fun _ e e1 _ h h1=>by rw [abs_of_pos (soft_pos s e _),one_mul]; exact soft_majorant s1 e e1 h h1)
    (fun _ h=>soft_limit s h) A AC
  have limB:=kernel_limit sp (softEuler s) (fun z=>s*z^s) |s| (fun _ e=>euler_cont s e)
    (fun _ e e1 _ h h1=>euler_majorant s1 e e1 h h1) (fun _ h=>euler_limit s h) B BC
  have original : Tendsto (fun ε=>∫p in capRegion 0 0 1,virialDensity (softField q s ε) vx vy p)
      (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε) using (integrated_virial (soft_field_smooth Q s ep) vx vy).symm
  have filtered := (limA.add limB).congr' (f₂:=fun ε=>∫p in capRegion 0 0 1,virialDensity (softField q s ε) vx vy p) (by
    filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
    change (∫p in capRegion 0 0 1,soft s ε (p 2)*A p)+(∫p in capRegion 0 0 1,softEuler s ε (p 2)*B p)=_
    have I : IntegrableOn (fun p:Three=>soft s ε (p 2)*A p) (capRegion 0 0 1) :=
      local_integrability ((((soft_smooth s ep).continuous).comp (continuous_apply 2)).mul AC)
    have J : IntegrableOn (fun p:Three=>softEuler s ε (p 2)*B p) (capRegion 0 0 1) :=
      local_integrability (((euler_cont s ep).comp (continuous_apply 2)).mul BC)
    rw [←integral_add I J]
    exact setIntegral_congr_fun (capRegion_meas 0 0 1) (fun p _=>(soft_product_virial Q s vx vy ep p).symm))
  have V:=tendsto_nhds_unique filtered original
  have IA:=integrable_weight_times _ A (cap_power_integrable sp) AC
  have IB : IntegrableOn (fun p:Three=>s*(p 2)^s*B p) (capRegion 0 0 1) :=
    integrable_weight_times _ B ((cap_power_integrable sp).const_mul s) BC
  change (∫p in capRegion 0 0 1,(p 2)^s*A p)+(∫p in capRegion 0 0 1,s*(p 2)^s*B p)=0 at V
  rw [←integral_add IA IB] at V
  apply Eq.trans _ V
  exact setIntegral_congr_fun (capRegion_meas 0 0 1) (fun p _=>by change (p 2)^s*(A p+s*B p)=_; ring)

#print axioms fractional_virial
end AdS4CFT3.ScalarPacket.Shape
