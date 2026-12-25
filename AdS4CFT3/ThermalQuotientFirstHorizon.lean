import AdS4CFT3.ThermalQuotientFirstFamily
import AdS4CFT3.ThermalQuotientFirstUV
/-! Read the circulating surface variation at a moving regular horizon.
The fixed-coordinate mass variation is *not* the derivative of M(R(s));
the displacement of the horizon supplies exactly the T δS term. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
def qRGrad (m h:ℝ):QSR→L[ℝ]ℝ:=m • ContinuousLinearMap.fst ℝ ℝ ℝ+h • ContinuousLinearMap.snd ℝ ℝ ℝ
lemma qVacMass_jet (R:ℝ):HasDerivAt qVacMass ((3*R^2-1)/2) R:=by
  apply (((hasDerivAt_id' R).fun_pow 3).fun_sub (hasDerivAt_id' R)).div_const 2 |>.congr_deriv
  simp
theorem moving_horizon_variation {s m h dR:ℝ}{R:ℝ→ℝ}{M:QSR→ℝ}
    (D:HasFDerivAt M (qRGrad m h) (s,R s))(U:HasDerivAt R dR s)
    (H:∀ᶠ z:ℝ in 𝓝 s,M (z,R z)=qVacMass (R z)):
    m=((3*(R s)^2-1)/2-h)*dR:=by
  have K:=D.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk U)
  have L:=((qVacMass_jet (R s)).comp s U).congr_of_eventuallyEq H
  have E:=K.unique L;change m*1+h*dR=(3*(R s)^2-1)/2*dR at E;linear_combination E
lemma qCurrent_end {g γ R dR:ℝ}(A:0<R)(Y:γ≠0){M χ φ dm w:ℝ→ℝ}
    (H:M R=qVacMass R)(D:dm R=((3*R^2-1)/2-γ*R^2*qPotential g (φ R))*dR):
    qFirstFlux γ M χ φ dm w R/γ=
    (Real.exp (-(χ R))*((3-2*γ*qPotential g (φ R))*R-1/R)/(4*Real.pi))*(2*Real.pi*R*dR/γ):=by
  have Z:qAF M R=0:=by rw[qAF,H,qBlack,qVacMass];field_simp[A.ne'] <;> ring
  unfold qFirstFlux qKGSurface;rw[D,Z];field_simp[Y,A.ne',Real.pi_ne_zero] <;> ring
lemma qFlux_at_horizon {γ R J:ℝ}(A:0<R){M χ φ dm w:ℝ→ℝ}
    (C:ContinuousWithinAt M (Ioi R) R)(L:ContinuousWithinAt χ (Ioi R) R)
    (P:ContinuousWithinAt (deriv φ) (Ioi R) R)(D:ContinuousWithinAt dm (Ioi R) R)(W:ContinuousWithinAt w (Ioi R) R)
    (K:∀r,R<r→qFirstFlux γ M χ φ dm w r=J):qFirstFlux γ M χ φ dm w R=J:=by
  have F:ContinuousWithinAt (qAF M) (Ioi R) R:=((continuousWithinAt_id.pow 2).sub continuousWithinAt_const).sub ((continuousWithinAt_const.mul C).div continuousWithinAt_id A.ne')
  have S:ContinuousWithinAt (qKGSurface M χ φ) (Ioi R) R:=(((Real.continuous_exp.continuousAt.comp_continuousWithinAt L.neg).mul (continuousWithinAt_id.pow 2)).mul F).mul P
  have T:ContinuousWithinAt (qFirstFlux γ M χ φ dm w) (Ioi R) R:=((Real.continuous_exp.continuousAt.comp_continuousWithinAt L.neg).mul D).sub ((continuousWithinAt_const.mul S).mul W)
  exact tendsto_nhds_unique T (tendsto_const_nhds.congr' (by filter_upwards[self_mem_nhdsWithin] with r B using (K r B).symm))
/-- The varied *renormalized cutoff Hamiltonian*. β=κα removes the
scalar work at fixed κ; a moving κ contributes α² δκ/2. This explicitly
keeps the order of variation and UV limit. -/
theorem mixed_first_law {μ γ R α β δ J κ dκ T dS:ℝ}(U:0<μ)(Y:γ≠0){M χ φ dm w:ℝ→ℝ}
    (K:∀r,R<r→qFirstFlux γ M χ φ dm w r=J)(H:J/γ=T*dS)
    (C:Tendsto χ atTop (𝓝 0))(B:Tendsto (fun r=>qRadBF φ r-α*qRadLog μ r) atTop (𝓝 β))
    (F:Tendsto (fun r=>qRadLog μ r*(qRadBFY φ r-α)) atTop (𝓝 0))
    (D:Tendsto (fun r=>qRadBF w r/qRadLog μ r) atTop (𝓝 δ))
    (G:Tendsto (fun r=>(qAF M r/r^2-1)*(qRadLog μ r)^2) atTop (𝓝 0)):
    Tendsto (fun r=>qVarMassCut μ γ φ dm w r+(κ*α*δ+dκ*α^2/2)) atTop
      (𝓝 (T*dS+(κ*α-β)*δ+α^2*dκ/2)):=by
  have E:=(first_mass_at_infinity U Y K C B F D G).add_const (κ*α*δ+dκ*α^2/2)
  rw[H] at E;convert E using 1 <;> first|rfl|congr 1 <;> ring_nf
#print axioms moving_horizon_variation
#print axioms mixed_first_law
end
end AdS4CFT3.Scalar.Thermal
