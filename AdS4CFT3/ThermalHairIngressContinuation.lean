import AdS4CFT3.ThermalHairVolterraRigidity

/-!
# Propagation of the singular-tip uniqueness to the whole exterior

Once the Volterra estimate excludes an independent dark ingoing
solution near the nonextremal horizon, the nonsingular radial system
propagates this vanishing to every finite exterior radius. This
requires neither a Robin condition at infinity nor positive scalar
potential. Consequently a regular Laplace-axis solution is uniquely
determined by its horizon normalization if it exists.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R s κh Uh : ℝ} {D F U h k : ℝ→ℝ}

def qIngressTransferEnergy (D F h : ℝ→ℝ) (r : ℝ) := (h r)^2+(qBFRadialMomentum D F h r)^2
def qIngressTransferCoeff (s : ℝ) (D F U : ℝ→ℝ) (r : ℝ) := (qBFJacobiPrincipal D F r)⁻¹+U r-2*s*r

lemma qIngress_principal_positive (N : QArealOpticalEnd R D F) {r : ℝ} (p : R<r) :
    0<qBFJacobiPrincipal D F r := by
  unfold qBFJacobiPrincipal; rw [mul_right_comm]; exact mul_pos (N.positive r p) (sq_pos_of_pos (N.radius.trans p))

lemma qIngress_energy_jet (N : QArealOpticalEnd R D F) (Q : QIngressMode R s D F U h) {r : ℝ} (p : R<r) :
    HasDerivAt (qIngressTransferEnergy D F h) (2*qIngressTransferCoeff s D F U r*h r*qBFRadialMomentum D F h r-
        (4*s*r^2/qBFJacobiPrincipal D F r)*(qBFRadialMomentum D F h r)^2) r := by
  apply (((Q.field.diff r p).hasDerivAt.fun_pow 2).fun_add ((Q.kg r p).fun_pow 2)).congr_deriv
  unfold qIngressTransferCoeff qIngressLoad
  have Z:qBFRadialMomentum D F h r=qBFJacobiPrincipal D F r*deriv h r:=rfl
  rw [Z]; field_simp [(qIngress_principal_positive N p).ne']; ring

private lemma qIngress_cross_le (c x y : ℝ) : 2*c*x*y≤|c| *(x^2+y^2) := by
  have z:|2*x*y|≤x^2+y^2:=abs_le.mpr ⟨by nlinarith only [sq_nonneg (x+y)],by nlinarith only [sq_nonneg (x-y)]⟩
  calc
    _ = c*(2*x*y) := by ring
    _ ≤ |c*(2*x*y)| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left z (abs_nonneg c)

lemma qIngress_energy_upper (N : QArealOpticalEnd R D F) (S : 0≤s) (Q : QIngressMode R s D F U h) {r : ℝ} (p : R<r) :
    deriv (qIngressTransferEnergy D F h) r≤|qIngressTransferCoeff s D F U r| *qIngressTransferEnergy D F h r := by
  rw [(qIngress_energy_jet N Q p).deriv]
  apply (sub_le_self _ (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) S) (sq_nonneg _))
    (qIngress_principal_positive N p).le) (sq_nonneg _))).trans
  exact qIngress_cross_le _ _ _

lemma qIngress_coeff_cont (N : QArealOpticalEnd R D F) (J : ContinuousOn U (Ioi R)) :
    ContinuousOn (qIngressTransferCoeff s D F U) (Ioi R) := by
  have P:ContinuousOn (qBFJacobiPrincipal D F) (Ioi R):=by
    apply ((continuousOn_id.pow 2).mul N.continuous).congr
    intro x _; change D x*x^2*F x=x^2*(D x*F x); ring
  exact ((P.inv₀ (fun _ x=>(qIngress_principal_positive N x).ne')).add J).sub (continuousOn_id.const_mul (2*s))

theorem qIngress_horizon_normalization_unique (G : QCharNormalGeometry R κh Uh D F U) (pos : 0<κh) (S : 0≤s)
    (Q : QIngressMode R s D F U h) (J : ContinuousOn U (Ioi R)) (Z : Tendsto h (𝓝[>]R) (𝓝 0)) :
    ∀ r,R<r → h r=0 := by
  obtain ⟨b,hb,goal⟩:=qIngress_local_kernel_zero G pos S Q J Z
  let a:=(R+b)/2
  have l:R<a:=by dsimp [a]; linarith
  have m:a<b:=by dsimp [a]; linarith
  have az:h a=0:=goal a ⟨l,m.le⟩
  have germ:h=ᶠ[𝓝 a] (fun _=>0):=(show ∀ᶠ x in 𝓝 a,x∈Ioo R b from Ioo_mem_nhds l m).mono (fun x H=>goal x ⟨H.1,H.2.le⟩)
  have dp:deriv h a=0:=(germ.deriv_eq).trans (deriv_const _ _)
  have Ea:qIngressTransferEnergy D F h a=0:=by simp [qIngressTransferEnergy,qBFRadialMomentum,az,dp]
  intro r p; by_cases g:r≤b
  · exact goal r ⟨p,g⟩
  have ar:a<r:=m.trans (not_le.mp g)
  obtain ⟨bound,B⟩:=(isCompact_Icc (a:=a) (b:=r)).bddAbove_image
    ((qIngress_coeff_cont (s:=s) G.optical J).abs.mono (fun x q=>l.trans_le q.1))
  have zero:=qWave_zero_tip_on_slab ar (fun x hx=>(qIngress_energy_jet G.optical Q (l.trans hx)).differentiableAt)
    (Ea ▸ (qIngress_energy_jet G.optical Q l).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi a)))
    (fun x q=>(qIngress_energy_upper G.optical S Q (l.trans q.1)).trans (mul_le_mul_of_nonneg_right
      (B ⟨x,⟨q.1.le,q.2⟩,rfl⟩) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold qIngressTransferEnergy at zero
  nlinarith only [zero,sq_nonneg (qBFRadialMomentum D F h r),sq_nonneg (h r)]

#print axioms qIngress_horizon_normalization_unique
end
end AdS4CFT3.Scalar.Thermal
