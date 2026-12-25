import AdS4CFT3.BulkBallRadialBianchi

/-!
# Boundary Ward coefficients of normalizable radial FG constraints

For h_ab=z³ H_ab on a flat Lorentzian boundary, the linearized radial
Codazzi equation reads E_zi=½∂z(∂ᵃh_ai−∂i tr h)−8πG T_zi, while the
radial Gauss equation reads E_zz=−(∂z tr h)/z−R_lin[h]/2−8πG T_zz.
Their exact leading coefficients below give the momentum and trace Ward
data needed by the Bianchi transport. The functions may have arbitrary
radial dependence; no polynomial truncation is made.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.BulkBallGravity

def fgDerivative (u : ℝ→ℝ) (z : ℝ) := deriv (fun t=>t^3*u t) z
def codazziResidual (G : ℝ) (m matter : ℝ→ℝ) (z : ℝ) :=
  fgDerivative m z/2-8*π*G*matter z
def gaussResidual (G : ℝ) (tr scalarCurv matter : ℝ→ℝ) (z : ℝ) :=
  -fgDerivative tr z/z-z^3*scalarCurv z/2-8*π*G*matter z

theorem fg_radial_product {u : ℝ→ℝ} {z : ℝ} (D : DifferentiableAt ℝ u z) :
    fgDerivative u z=3*z^2*u z+z^3*deriv u z := by
  unfold fgDerivative; rw [(((hasDerivAt_id' z).fun_pow 3).fun_mul D.hasDerivAt).deriv]; ring

theorem normalized_codazzi (G : ℝ) (m matter : ℝ→ℝ) {z : ℝ} (Z : 0<z) (D : DifferentiableAt ℝ m z) :
    codazziResidual G m matter z/z^2=(3*m z+z*deriv m z)/2-8*π*G*(matter z/z^2) := by
  unfold codazziResidual; rw [fg_radial_product D]; field_simp [Z.ne'] <;> ring

theorem normalized_gauss (G : ℝ) (tr scalarCurv matter : ℝ→ℝ) {z : ℝ} (Z : 0<z) (D : DifferentiableAt ℝ tr z) :
    gaussResidual G tr scalarCurv matter z/z= -(3*tr z+z*deriv tr z)-z^2*scalarCurv z/2-8*π*G*(matter z/z) := by
  unfold gaussResidual; rw [fg_radial_product D]; field_simp [Z.ne'] <;> ring

theorem momentum_coefficient {m matter : ℝ→ℝ} (C : ContDiff ℝ 1 m) (G b : ℝ)
    (T : Tendsto (fun z=>matter z/z^2) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun z=>codazziResidual G m matter z/z^2) (𝓝[>] 0) (𝓝 (3*m 0/2-8*π*G*b)) := by
  have D := C.continuous_deriv (by norm_num)
  have Z : Tendsto (fun z:ℝ=>z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have U:=C.continuous.continuousAt.tendsto.comp Z
  have V:=D.continuousAt.tendsto.comp Z
  have J:=(((tendsto_const_nhds (x:=(3:ℝ))).mul U).add (Z.mul V)).div_const (2:ℝ)
  have H:=J.sub ((tendsto_const_nhds (x:=8*π*G)).mul T)
  apply Filter.Tendsto.congr' _ (by simpa using (H : Tendsto _ _ (𝓝 ((3*m 0+0*deriv m 0)/2-(8*π*G)*b))))
  filter_upwards [self_mem_nhdsWithin] with z h
  exact (normalized_codazzi G m matter h (C.differentiable one_ne_zero z)).symm

theorem trace_coefficient {tr scalarCurv matter : ℝ→ℝ} (C : ContDiff ℝ 1 tr) (K : ContinuousAt scalarCurv 0)
    (G b : ℝ) (T : Tendsto (fun z=>matter z/z) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun z=>gaussResidual G tr scalarCurv matter z/z) (𝓝[>] 0) (𝓝 (-(3*tr 0)-8*π*G*b)) := by
  have D:=C.continuous_deriv (by norm_num)
  have Z : Tendsto (fun z:ℝ=>z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have U:=C.continuous.continuousAt.tendsto.comp Z
  have V:=D.continuousAt.tendsto.comp Z
  have J:=(((tendsto_const_nhds (x:=(3:ℝ))).mul U).add (Z.mul V)).neg.sub (((Z.pow 2).mul (K.tendsto.comp Z)).div_const (2:ℝ))
  have H:=J.sub ((tendsto_const_nhds (x:=8*π*G)).mul T)
  apply Filter.Tendsto.congr' _ (by simpa using (H : Tendsto _ _ (𝓝 (-(3*tr 0+0*deriv tr 0)-(0:ℝ)^2*scalarCurv 0/2-(8*π*G)*b))))
  filter_upwards [self_mem_nhdsWithin] with z h
  rw [normalized_gauss G tr scalarCurv matter h (C.differentiable one_ne_zero z)]; ring

structure BoundaryJet (G : ℝ) (E : Residual) where
  momentum : Four→Fin 3→ℝ→ℝ
  zMatter : Four→Fin 3→ℝ→ℝ
  trace : Four→ℝ→ℝ
  intrinsic : Four→ℝ→ℝ
  normalMatter : Four→ℝ→ℝ
  momentumC : ∀p j,ContDiff ℝ 1 (momentum p j)
  traceC : ∀p,ContDiff ℝ 1 (trace p)
  curvatureC : ∀p,ContinuousAt (intrinsic p) 0
  momentumSource : Four→Fin 3→ℝ
  traceSource : Four→ℝ
  matterM : ∀p j,Tendsto (fun z=>zMatter p j z/z^2) (𝓝[>] 0) (𝓝 (momentumSource p j))
  matterT : ∀p,Tendsto (fun z=>normalMatter p z/z) (𝓝[>] 0) (𝓝 (traceSource p))
  radialCodazzi : ∀p j z,0<z→E (rayAt p z) 3 j.castSucc=codazziResidual G (momentum p j) (zMatter p j) z
  radialGauss : ∀p z,0<z→E (rayAt p z) 3 3=gaussResidual G (trace p) (intrinsic p) (normalMatter p) z

theorem ward_from_coefficients {E : Residual} {G : ℝ} (B : BoundaryJet G E)
    (momentum : ∀p j,3*(B.momentum p j 0)/2=8*π*G*B.momentumSource p j)
    (trace : ∀p,-(3*B.trace p 0)=8*π*G*B.traceSource p) : MomentumWardUV E ∧ TraceWardUV E := by
  constructor
  · intro p j
    have U:=momentum_coefficient (B.momentumC p j) G _ (B.matterM p j)
    rw [momentum,sub_self] at U
    apply U.congr'; filter_upwards [self_mem_nhdsWithin] with z Z; rw [B.radialCodazzi _ _ _ Z]
  · intro p
    have U:=trace_coefficient (B.traceC p) (B.curvatureC p) G _ (B.matterT p)
    rw [trace,sub_self] at U
    apply U.congr'; filter_upwards [self_mem_nhdsWithin] with z Z; rw [B.radialGauss _ _ Z]

#print axioms ward_from_coefficients
end AdS4CFT3.BulkBallGravity
