import AdS4CFT3.ThermalHairBaldRealGeneralCanonical

/-!
# Exact large-radius coefficient bounds at general Schwarzschild radius

After the BF rescaling the canonical kinetic coefficient is 1/r
plus an order r^(-3) defect; the ordinary potential is order
r^(-3), with coefficient z²+λ+3/4. The following estimates are
derived from the true blackening function, not from postulated BF
falloff or convergent wave expansions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

theorem inverse_speed_relative_limit (R : ℝ):
    Tendsto (fun r=>r^2/RealWeyl.f R r) atTop (𝓝 1):=by
  have T: Tendsto (fun r=>(RealWeyl.f R r/r^2)⁻¹) atTop (𝓝 (1:ℝ)⁻¹):=
    (RealWeyl.speed_relative_limit R).inv₀ one_ne_zero
  simpa [inv_div] using T

theorem angular_limit (R lam : ℝ):
    Tendsto (RealWeyl.angular R lam) atTop (𝓝 (lam+3/4)):=by
  have T: Tendsto (fun r=>lam+3/4+(9*R*(R^2-1)/4)*r⁻¹) atTop (𝓝 (lam+3/4)):=by
    simpa using (tendsto_inv_atTop_zero.const_mul (9*R*(R^2-1)/4)).const_add (lam+3/4)
  apply T.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r n
  unfold RealWeyl.angular;field_simp [n] <;> ring

theorem potential_scaled_limit {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lam z : ℝ):
    Tendsto (fun r=>r^3*RealWeyl.potential R lam z r) atTop (𝓝 (z^2+lam+3/4)):=by
  have j:=((inverse_speed_relative_limit R).const_mul (z^2)).add (angular_limit R lam)
  have T:Tendsto (fun r=>z^2*(r^2/RealWeyl.f R r)+RealWeyl.angular R lam r)
      atTop (𝓝 (z^2+lam+3/4)):=by simpa [add_assoc] using j
  apply T.congr'
  filter_upwards [eventually_gt_atTop R] with r h
  have p:=rp.trans h
  have f:=RealWeyl.exterior_speed_pos rp hot h
  dsimp [RealWeyl.potential];field_simp [p.ne',f.ne'] <;> ring

theorem kinetic_defect_scaled_limit {R : ℝ} (rp : 0<R) (hot : 1<3*R^2):
    Tendsto (fun r=>r^3*(RealWeyl.kinetic R r-1/r)) atTop (𝓝 1):=by
  have A:Tendsto (fun r=>1+mass R*r⁻¹) atTop (𝓝 1):=by
    simpa using (tendsto_inv_atTop_zero.const_mul (mass R)).const_add 1
  have T:= (inverse_speed_relative_limit R).mul A
  apply (show Tendsto (fun r=>r^2/RealWeyl.f R r*(1+mass R*r⁻¹)) atTop (𝓝 1) by simpa using T).congr'
  filter_upwards [eventually_gt_atTop R] with r h
  have p:=rp.trans h
  have f:=RealWeyl.exterior_speed_pos rp hot h
  dsimp [RealWeyl.kinetic,mass]
  field_simp [p.ne',f.ne'];unfold RealWeyl.f
  field_simp [p.ne'] <;> ring

structure UVEnvelope (R lam z a K : ℝ):Prop where
  cut : R<a
  unit : 1≤a
  bound_pos : 0<K
  kinetic : ∀r≥a,0<RealWeyl.kinetic R r ∧ RealWeyl.kinetic R r≤2/r
  defect : ∀r≥a,|RealWeyl.kinetic R r-1/r|≤K/r^3
  potential : ∀r≥a,0<RealWeyl.potential R lam z r ∧ RealWeyl.potential R lam z r≤K/r^3

theorem actual_UV_envelope {R lam z : ℝ} (rp : 0<R) (hot : 1<3*R^2)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2):
    ∃a K,UVEnvelope R lam z a K:=by
  let K:=max (z^2+lam+3/4+1) 2
  have kp:0<K:=lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_right _ _)
  have p:= (potential_scaled_limit rp hot lam z).eventually
    (Iio_mem_nhds (lt_add_one (z^2+lam+3/4)))
  have e:= (kinetic_defect_scaled_limit rp hot).abs.eventually
    (Iio_mem_nhds (by norm_num : |(1:ℝ)|<2))
  have k:∀ᶠ r in atTop,r^2/RealWeyl.f R r<2:=
    (inverse_speed_relative_limit R).eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨b,B⟩:=eventually_atTop.mp ((p.and e).and k)
  let a:=max (max b 1) (R+1)
  have ca:R<a:=(lt_add_one _).trans_le (le_max_right _ _)
  have au:1≤a:=(le_max_right ..).trans (le_max_left ..)
  have ab:b≤a:=(le_max_left ..).trans (le_max_left ..)
  refine ⟨a,K,ca,au,kp,?_,?_,?_⟩
  · intro r h
    have er:=ca.trans_le h
    have rr:=rp.trans er
    have f:=RealWeyl.exterior_speed_pos rp hot er
    have pr:=B r (ab.trans h)
    refine ⟨div_pos rr f,?_⟩
    apply (le_div_iff₀ rr).mpr
    unfold RealWeyl.kinetic
    convert pr.2.le using 1 <;> ring
  · intro r h
    have er:=ca.trans_le h
    have rr:=rp.trans er
    have pr:=B r (ab.trans h)
    rw [abs_mul,abs_of_pos (pow_pos rr 3)] at pr
    apply (le_div_iff₀ (pow_pos rr 3)).mpr
    have j: r^3*|RealWeyl.kinetic R r-1/r|≤K:=pr.1.2.le.trans (le_max_right _ _)
    simpa [mul_comm] using j
  · intro r h
    have er:=ca.trans_le h
    have rr:=rp.trans er
    have pr:=B r (ab.trans h)
    refine ⟨(RealWeyl.both_coeff_positive (z:=z) rp hot lp er warm).2,?_⟩
    apply (le_div_iff₀ (pow_pos rr 3)).mpr
    have j:r^3*RealWeyl.potential R lam z r≤K:=pr.1.1.le.trans (le_max_left _ _)
    simpa [mul_comm] using j

#print axioms potential_scaled_limit
#print axioms kinetic_defect_scaled_limit
#print axioms actual_UV_envelope
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
