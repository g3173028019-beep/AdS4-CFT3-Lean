import AdS4CFT3.ThermalHairIngoingPhase

/-!
# Exact future-horizon scalar current, including real-frequency absorption

The rotation through ωr* has no limit for nonzero ω; its Wronskian
does. Cancel the rotating quadratures *before* taking the limit.
For positive Laplace real part the current vanishes; on its imaginary
axis it is R² ω times the horizon amplitude squared. A static no-flux
boundary at the future horizon cannot be used for the scattering case.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

private lemma qEF_current_algebra (r F E s ω θ h k dh dk : ℝ) (n : F≠0) :
    let X:=qEFRotX θ h k; let Y:=qEFRotY θ h k
    let U:=qEFRotX θ dh dk; let V:=qEFRotY θ dh dk
    r^2*F*(E*X*(E*(s*F⁻¹)*Y+E*(V+ω*F⁻¹*X))-E*Y*(E*(s*F⁻¹)*X+E*(U-ω*F⁻¹*Y)))=
      r^2*E^2*(ω*(h^2+k^2)+F*(h*dk-k*dh)) := by
  dsimp only
  calc
    _ =r^2*E^2*(ω*((qEFRotX θ h k)^2+(qEFRotY θ h k)^2)+
      F*(qEFRotX θ h k*qEFRotY θ dh dk-qEFRotY θ h k*qEFRotX θ dh dk)) := by field_simp [n]; ring
    _ =_ := by rw [qEFRot_norm,qEFRot_area]

theorem qEF_current_exterior {R s ω r : ℝ} {u v h k : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (U : R<r) (H : DifferentiableAt ℝ h r) (K : DifferentiableAt ℝ k r)
    (Z : ∀ x, R<x → u x=qEFStaticX R s ω h k x ∧ v x=qEFStaticY R s ω h k x) :
    qBFPhysicalPairFlux (fun _=>1) (qSchwF R) u v r=
      r^2*(qSchwLaplaceFactor R s r)^2*(ω*((h r)^2+(k r)^2)+qSchwF R r*(h r*deriv k r-k r*deriv h r)) := by
  have X:=(qEFStaticX_jet (s:=s) (ω:=ω) P N U H K).congr_of_eventuallyEq
    (qSchwExterior_germ U (fun x p=>(Z x p).1))
  have Y:=(qEFStaticY_jet (s:=s) (ω:=ω) P N U H K).congr_of_eventuallyEq
    (qSchwExterior_germ U (fun x p=>(Z x p).2))
  unfold qBFPhysicalPairFlux; rw [one_mul,X.deriv,Y.deriv,(Z r U).1,(Z r U).2]
  exact qEF_current_algebra _ _ _ _ _ _ _ _ _ _ (qSchwF_pos P N U).ne'

/-- Both frequency regimes follow from one regularized current. We
state this intermediate limit for an arbitrary finite Laplace factor
so that zero-frequency and zero-amplitude cases need no division. -/
theorem qEF_current_tip {R s ω a b l : ℝ} {u v : ℝ→ℝ} (P : 0<R) (N : 1<3*R^2)
    (I : QSchwIngoingPair R s ω u v a b) (L : Tendsto (qSchwLaplaceFactor R s) (𝓝[>]R) (𝓝 l)) :
    Tendsto (qBFPhysicalPairFlux (fun _=>1) (qSchwF R) u v) (𝓝[>]R) (𝓝 (R^2*l^2*(ω*(a^2+b^2)))) := by
  obtain ⟨h,k,H,K,A,B,Z⟩:=I
  obtain ⟨_,dh,_,J⟩:=H.tip
  obtain ⟨_,dk,_,V⟩:=K.tip
  have Y : Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have T:=((Y.pow 2).mul (L.pow 2)).mul ((((A.pow 2).add (B.pow 2)).const_mul ω).add
    ((qSchwBlack_horizon P).mul ((A.mul V).sub (B.mul J))))
  simp only [zero_mul,add_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with r p using (qEF_current_exterior P N p (H.diff r p) (K.diff r p) Z).symm

theorem qEF_growing_current_zero {R s ω a b : ℝ} {u v : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (S : 0<s) (I : QSchwIngoingPair R s ω u v a b) :
    Tendsto (qBFPhysicalPairFlux (fun _=>1) (qSchwF R) u v) (𝓝[>]R) (𝓝 0) := by
  simpa using qEF_current_tip P N I (qSchwLaplaceFactor_tip P N S)

theorem qEF_scattering_horizon_absorption {R ω a b : ℝ} {u v : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (I : QSchwIngoingPair R 0 ω u v a b) :
    Tendsto (qBFPhysicalPairFlux (fun _=>1) (qSchwF R) u v) (𝓝[>]R) (𝓝 (R^2*ω*(a^2+b^2))) := by
  have H : Tendsto (qSchwLaplaceFactor R 0) (𝓝[>]R) (𝓝 1) := by
    change Tendsto (fun r=>Real.exp (0*qSchwTortoise R r)) _ _; simp
  have E:=qEF_current_tip P N I H
  simpa [mul_assoc] using E

#print axioms qEF_growing_current_zero
#print axioms qEF_scattering_horizon_absorption
end
end AdS4CFT3.Scalar.Thermal
