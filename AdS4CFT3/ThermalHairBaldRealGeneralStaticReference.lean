import AdS4CFT3.ThermalHairBaldRealGeneralStrongBF
import AdS4CFT3.ThermalHairJostBFCoefficients

/-!
# True static BF reference for general-radius holomorphic scattering

A previously constructed real positive static incoming KG mode
is lifted to the complex original scalar pencil. The two actual
strong physical BF data become exactly the archived Jost trace
variables. In the positive warm sector the source is nonzero and
the scalar is nodeless throughout the exterior, so the reference
required by the analytic UV scattering theorem is now an output,
not an additional assumption on the background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

def lift (φ : ℝ→ℝ) (r : ℝ):ℂ:=(φ r:ℂ)

theorem lift_jet {φ : ℝ→ℝ} {r v : ℝ} (H : HasDerivAt φ v r):
    HasDerivAt (lift φ) (v:ℂ) r:=H.ofReal_comp

theorem weight_is_canonical {r : ℝ} (rp : 0<r):
    Jost.bfWeight r=((r*sqrt r:ℝ):ℂ):=by
  unfold Jost.bfWeight
  exact_mod_cast (show r^(3/2:ℝ)=r*sqrt r by
    rw [sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add rp,Real.rpow_one])

theorem lift_physical_momentum {R lam z : ℝ} {φ mom : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (H : PhysicalScalar R lam z φ mom) {r : ℝ} (hr : R<r):
    Jost.momentum (Jost.principal (RealWeyl.f R)) (lift φ) r=(mom r:ℂ):=by
  have p:=rp.trans hr
  have f:=RealWeyl.exterior_speed_pos rp hot hr
  rw [Jost.momentum,(lift_jet (H.value r hr)).deriv]
  unfold Jost.principal;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr p.ne',Complex.ofReal_ne_zero.mpr f.ne']

theorem static_reference_wave {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2)
    (M : Incoming R lam 0):
    Jost.StaticWave R 0 (RealWeyl.f R) (load lam) (lift M.phi):=by
  constructor
  · intro r h
    exact (lift_jet (M.equations.value r h)).differentiableAt
  · intro r h
    have J:HasDerivAt (lift M.mom) ((load lam r*M.phi r:ℝ):ℂ) r:=by
      apply lift_jet
      simpa using M.equations.normal r h
    have C:=J.congr_of_eventuallyEq (show Jost.momentum (Jost.principal (RealWeyl.f R)) (lift M.phi) =ᶠ[𝓝 r] lift M.mom by
      filter_upwards [Ioi_mem_nhds h] with t ht
      exact lift_physical_momentum rp hot M.equations ht)
    apply C.congr_deriv
    simp [lift]

theorem actual_lift_value {φ : ℝ→ℝ} {r : ℝ} (p : 0<r):
    Jost.bfX (lift φ) r=(canonicalY φ r:ℂ):=by
  rw [Jost.bfX,weight_is_canonical p];unfold lift canonicalY;push_cast;rfl

theorem actual_lift_normal {R lam z : ℝ} {φ mom : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (H : PhysicalScalar R lam z φ mom) {r : ℝ} (h : R<r):
    Jost.bfY (lift φ) r=(originalN R φ mom r:ℂ):=by
  have p:=rp.trans h
  have f:=RealWeyl.exterior_speed_pos rp hot h
  unfold Jost.bfY
  rw [actual_lift_value p,weight_is_canonical p,(lift_jet (H.value r h)).deriv]
  unfold canonicalY originalN
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr p.ne',Complex.ofReal_ne_zero.mpr f.ne'] <;> ring

theorem static_reference_trace {R lam α β : ℝ} (rp : 0<R) (hot : 1<3*R^2)
    (M : Incoming R lam 0)
    (B : RealWeyl.StrongBF (fun r=>log r) (canonicalY M.phi) (originalN R M.phi M.mom) α β):
    Jost.BFTrace (lift M.phi) (α:ℂ) (β:ℂ):=by
  constructor
  · have j:=Complex.continuous_ofReal.continuousAt.tendsto.comp B.finite
    change Tendsto (fun r=>((canonicalY M.phi r-log r*α:ℝ):ℂ)) atTop (𝓝 (β:ℂ)) at j
    apply j.congr'
    filter_upwards [eventually_gt_atTop R] with r h
    rw [actual_lift_value (rp.trans h)];unfold Jost.logC;push_cast;ring
  · have j:=Complex.continuous_ofReal.continuousAt.tendsto.comp B.normal
    change Tendsto (fun r=>((log r*(originalN R M.phi M.mom r-α):ℝ):ℂ)) atTop (𝓝 (0:ℂ)) at j
    apply j.congr'
    filter_upwards [eventually_gt_atTop R] with r h
    rw [actual_lift_normal rp hot M.equations h];unfold Jost.logC;push_cast;rfl

theorem actual_static_reference_exists {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2):
    ∃ M : Incoming R lam 0,∃α β : ℝ,0<α ∧
      Jost.StaticWave R 0 (RealWeyl.f R) (load lam) (lift M.phi) ∧
      (∀r>R, lift M.phi r≠0) ∧ Jost.BFTrace (lift M.phi) (α:ℂ) (β:ℂ):=by
  obtain ⟨M⟩:=actual_real_incoming (lam:=lam) (z:=0) rp hot le_rfl
  obtain ⟨α,β,ap,B⟩:=M.strong_physical_BF rp hot lp warm le_rfl zero_lt_one
  simp only [div_one] at B
  refine ⟨M,α,β,ap,static_reference_wave rp hot M,?_,static_reference_trace rp hot M B⟩
  intro r h
  have p:=rp.trans h
  have j:(0:ℝ)<canonicalY M.phi r:=(M.globally_positive rp hot lp warm le_rfl r h).1
  have phi:0<M.phi r:=by
    unfold canonicalY at j
    rcases mul_pos_iff.mp j with k|k
    · exact k.2
    · exact False.elim ((not_lt_of_ge (mul_pos p (sqrt_pos.mpr p)).le) k.1)
  exact Complex.ofReal_ne_zero.mpr phi.ne'

#print axioms actual_static_reference_exists
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
