import AdS4CFT3.ThermalHairBaldRealGeneralComplexBoundary

/-!
# The actual radial KG current on the complex retarded scalar family

For the original static-coordinate scalar and canonical KG normal,
the imaginary Lagrange charge has derivative
Im(z²) (r²/f) |φ|². This uses the true BF mass and the real
background potential; no positive deformed-potential hypothesis is
needed. At positive real growth the selected regular advance-time
field and ordinary momentum both tend to zero, so the current
has the required zero horizon limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real Complex ComplexConjugate
open scoped Topology

def kgCurrent (R : ℝ) (ψ : ℝ→ℂ) (r : ℝ):ℝ:=
  (conj (ψ r)*Jost.momentum (Jost.principal (RealWeyl.f R)) ψ r).im

theorem actual_current_jet {R lam : ℝ} {v : ℂ} {ψ : ℝ→ℂ}
    (S : Jost.StaticWave R (v^2) (RealWeyl.f R) (load lam) ψ) {r : ℝ} (hr : R<r):
    HasDerivAt (kgCurrent R ψ) ((v^2).im*Jost.density (RealWeyl.f R) r*Complex.normSq (ψ r)) r:=by
  have q:=S.field r hr
  have c:HasDerivAt (fun t=>conj (ψ t)) (conj (deriv ψ r)) r:=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r q.hasDerivAt
  have j:=c.fun_mul (S.kg r hr)
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r j).congr_deriv
  unfold Jost.momentum
  simp only [Complex.imCLM_apply,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_im,Complex.conj_re,Complex.normSq_apply]
  ring

theorem actual_clock_complex_norm (R : ℝ) (v : ℂ) (r : ℝ):
    ‖Jost.clockFactor v (optical R) r‖=Real.exp (v.re*optical R r):=by
  rw [Jost.clockFactor,Complex.norm_exp]
  simp [Complex.mul_re]

theorem actual_clock_complex_tip {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) {v : ℂ} (vp : 0<v.re):
    Tendsto (Jost.clockFactor v (optical R)) (𝓝[>]R) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have T:=Real.tendsto_exp_atBot.comp ((optical_horizon rp hot).const_mul_atBot vp)
  apply T.congr'
  filter_upwards with r
  exact (actual_clock_complex_norm R v r).symm

theorem selected_complex_tip {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2) {v : ℂ} (vp : 0<v.re):
    let G:=actual_background (lam:=lam) rp hot
    let ψ:=Jost.outgoingField G 1 v
    Tendsto ψ (𝓝[>]R) (𝓝 0) ∧
      Tendsto (Jost.momentum (Jost.principal (RealWeyl.f R)) ψ) (𝓝[>]R) (𝓝 0):=by
  let G:=actual_background (lam:=lam) rp hot
  let h:=Jost.selected G 1 v
  let ψ:=Jost.outgoingField G 1 v
  obtain ⟨E,M⟩:=Jost.selected_spec G 1 vp.le
  have H:Tendsto h (𝓝[>]R) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D:=E.regular_derivative G vp.le
  have t:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_id.mono_left nhdsWithin_le_nhds)
  have f:=Complex.continuous_ofReal.continuousAt.tendsto.comp (RealWeyl.horizon_f_zero rp)
  have C:=actual_clock_complex_tip rp hot vp
  constructor
  · change Tendsto (fun r=>Jost.clockFactor v (optical R) r*h r) (𝓝[>]R) (𝓝 0)
    simpa using C.mul H
  · have T:=C.mul ((((t.pow 2).mul f).mul D).add (((t.pow 2).const_mul v).mul H))
    have j:Tendsto (fun r=>Jost.clockFactor v (optical R) r*
      ((r:ℂ)^2*(RealWeyl.f R r:ℂ)*deriv h r+v*(r:ℂ)^2*h r)) (𝓝[>]R) (𝓝 0):=by
      simpa using T
    apply j.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r hr
    unfold Jost.outgoingField
    rw [Jost.staticField_momentum G M hr]
    unfold Jost.momentum Jost.principal;push_cast;ring

theorem selected_current_horizon {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2) {v : ℂ} (vp : 0<v.re):
    Tendsto (kgCurrent R (Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 v))
      (𝓝[>]R) (𝓝 0):=by
  have T:=selected_complex_tip (lam:=lam) rp hot vp
  have c:=Complex.continuous_conj.continuousAt.tendsto.comp T.1
  have j:=Complex.continuous_im.continuousAt.tendsto.comp (c.mul T.2)
  change Tendsto (kgCurrent R (Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 v)) (𝓝[>]R) (𝓝 (conj (0:ℂ)*0).im) at j
  simpa using j

#print axioms actual_current_jet
#print axioms selected_current_horizon
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
