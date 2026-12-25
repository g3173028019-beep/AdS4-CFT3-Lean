import AdS4CFT3.ThermalHairOrderedOpticalEnd
import AdS4CFT3.ThermalHairWaveReduction

/-!
# Ingoing coupled scalar data in the finite-hair optical geometry

In areal gauge the background optical speed is D F and the scalar
momentum is r²(D F)w'. Two regular ingoing quadratures give an exact
rotated expression for both momenta. In particular Re(z)>0 kills the
physical horizon symplectic flux without assuming an ingoing field has
a bounded radial derivative in the exterior chart. The construction
is uniform in the normalization of the black-hole lapse.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qOptEnvelope (R s : ℝ) (D F : ℝ→ℝ) (r : ℝ) := Real.exp (s*qArealTortoise R D F r)
def qOptPhase (R ω : ℝ) (D F : ℝ→ℝ) (r : ℝ) := ω*qArealTortoise R D F r

def qOptX (R s ω : ℝ) (D F h k : ℝ→ℝ) (r : ℝ) :=
  qOptEnvelope R s D F r*qEFRotX (qOptPhase R ω D F r) (h r) (k r)
def qOptY (R s ω : ℝ) (D F h k : ℝ→ℝ) (r : ℝ) :=
  qOptEnvelope R s D F r*qEFRotY (qOptPhase R ω D F r) (h r) (k r)

def QArealIngoingPair (R s ω : ℝ) (D F u v : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∃ h k : ℝ→ℝ, QSchwRegularRadial R h ∧ QSchwRegularRadial R k ∧ Tendsto h (𝓝[>]R) (𝓝 a) ∧
    Tendsto k (𝓝[>]R) (𝓝 b) ∧ ∀ r,R<r → u r=qOptX R s ω D F h k r ∧ v r=qOptY R s ω D F h k r

def qOptPReal (s ω : ℝ) (D F h k : ℝ→ℝ) (r : ℝ) :=
  s*h r-ω*k r+qArealSpeed D F r*deriv h r
def qOptPImag (s ω : ℝ) (D F h k : ℝ→ℝ) (r : ℝ) :=
  s*k r+ω*h r+qArealSpeed D F r*deriv k r

lemma qOptEnvelope_tip {R s : ℝ} {D F : ℝ→ℝ} (A : QArealOpticalEnd R D F) (S : 0<s) :
    Tendsto (qOptEnvelope R s D F) (𝓝[>]R) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((qArealTortoise_tip A).const_mul_atBot S)

lemma qRadialMomentum_speed (D F u : ℝ→ℝ) (r : ℝ) :
    qBFRadialMomentum D F u r=r^2*qArealSpeed D F r*deriv u r := by
  unfold qBFRadialMomentum qArealSpeed; ring

theorem qOpt_momenta {R s ω r : ℝ} {D F u v h k : ℝ→ℝ} (A : QArealOpticalEnd R D F) (U : R<r)
    (H : DifferentiableAt ℝ h r) (K : DifferentiableAt ℝ k r)
    (E : ∀ x,R<x → u x=qOptX R s ω D F h k x ∧ v x=qOptY R s ω D F h k x) :
    let θ:=qOptPhase R ω D F r; let e:=qOptEnvelope R s D F r
    let px:=qOptPReal s ω D F h k r; let py:=qOptPImag s ω D F h k r
    qBFRadialMomentum D F u r=r^2*e*qEFRotX θ px py ∧
    qBFRadialMomentum D F v r=r^2*e*qEFRotY θ px py := by
  have J:=qArealTortoise_jet A U
  have V:HasDerivAt (qOptEnvelope R s D F) (qOptEnvelope R s D F r*(s*(qArealSpeed D F r)⁻¹)) r:=(J.const_mul s).exp
  have O:HasDerivAt (qOptPhase R ω D F) (ω*(qArealSpeed D F r)⁻¹) r:=J.const_mul ω
  have X:=(V.fun_mul (qEFRotX_jet O H.hasDerivAt K.hasDerivAt)).congr_of_eventuallyEq
    (qSchwExterior_germ U (fun t p=>(E t p).1))
  have Y:=(V.fun_mul (qEFRotY_jet O H.hasDerivAt K.hasDerivAt)).congr_of_eventuallyEq
    (qSchwExterior_germ U (fun t p=>(E t p).2))
  dsimp only
  rw [qRadialMomentum_speed,qRadialMomentum_speed,X.deriv,Y.deriv]
  unfold qOptPReal qOptPImag qEFRotX qEFRotY
  constructor <;> field_simp [(A.positive r U).ne'] <;> ring

theorem qOpt_current_exterior {R s ω r : ℝ} {D F u v h k : ℝ→ℝ} (A : QArealOpticalEnd R D F) (U : R<r)
    (H : DifferentiableAt ℝ h r) (K : DifferentiableAt ℝ k r)
    (E : ∀ x,R<x → u x=qOptX R s ω D F h k x ∧ v x=qOptY R s ω D F h k x) :
    qBFPhysicalPairFlux D F u v r=
      r^2*(qOptEnvelope R s D F r)^2*(ω*((h r)^2+(k r)^2)+qArealSpeed D F r*(h r*deriv k r-k r*deriv h r)) := by
  obtain ⟨X,Y⟩:=qOpt_momenta A U H K E
  rw [qBFPhysicalPairFlux_momenta,X,Y,(E r U).1,(E r U).2]
  unfold qOptX qOptY
  have g:=qEFRot_area (qOptPhase R ω D F r) (h r) (k r) (qOptPReal s ω D F h k r) (qOptPImag s ω D F h k r)
  unfold qOptPReal qOptPImag at g ⊢
  linear_combination (norm:=ring_nf) (r^2*(qOptEnvelope R s D F r)^2)*g

theorem qOpt_current_tip {R s ω a b e : ℝ} {D F u v : ℝ→ℝ} (A : QArealOpticalEnd R D F)
    (I : QArealIngoingPair R s ω D F u v a b) (L : Tendsto (qOptEnvelope R s D F) (𝓝[>]R) (𝓝 e)) :
    Tendsto (qBFPhysicalPairFlux D F u v) (𝓝[>]R) (𝓝 (R^2*e^2*(ω*(a^2+b^2)))) := by
  obtain ⟨h,k,H,K,X,Y,G⟩:=I
  obtain ⟨_,hd,_,dh⟩:=H.tip
  obtain ⟨_,kd,_,dk⟩:=K.tip
  have V:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have J:=((V.pow 2).mul (L.pow 2)).mul ((((X.pow 2).add (Y.pow 2)).const_mul ω).add
    (A.tip_zero.mul ((X.mul dk).sub (Y.mul dh))))
  simp only [zero_mul,add_zero] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with r p using (qOpt_current_exterior A p (H.diff r p) (K.diff r p) G).symm

theorem qOpt_growing_current {R s ω a b : ℝ} {D F u v : ℝ→ℝ} (A : QArealOpticalEnd R D F)
    (S : 0<s) (I : QArealIngoingPair R s ω D F u v a b) :
    Tendsto (qBFPhysicalPairFlux D F u v) (𝓝[>]R) (𝓝 0) := by
  simpa using qOpt_current_tip A I (qOptEnvelope_tip A S)

#print axioms qOpt_momenta
#print axioms qOpt_growing_current
end
end AdS4CFT3.Scalar.Thermal
