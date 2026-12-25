import AdS4CFT3.ThermalHairIngoingReal

/-!
# The regular advanced-time quadratures of a complex frequency

For z=s+iω the static-time radial pair is the rotation through ωr*
of two regular advanced-time quadratures, multiplied by e^(s r*).
Real and imaginary parts are kept separate so the symplectic sign and
the effect of changing Fourier conventions cannot disappear into a
complex norm. Tip limits are prescribed for the *regular* functions,
not for the oscillatory static-time factors.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qEFRotX (θ a b : ℝ) := Real.cos θ*a-Real.sin θ*b
def qEFRotY (θ a b : ℝ) := Real.sin θ*a+Real.cos θ*b

def qEFAngle (R ω r : ℝ) := ω*qSchwTortoise R r

lemma qEFRot_norm (θ a b : ℝ) :
    (qEFRotX θ a b)^2+(qEFRotY θ a b)^2=a^2+b^2 := by
  unfold qEFRotX qEFRotY
  linear_combination (a^2+b^2)*(Real.sin_sq_add_cos_sq θ)

lemma qEFRot_area (θ a b c d : ℝ) :
    qEFRotX θ a b*qEFRotY θ c d-qEFRotY θ a b*qEFRotX θ c d=a*d-b*c := by
  unfold qEFRotX qEFRotY
  linear_combination (a*d-b*c)*(Real.sin_sq_add_cos_sq θ)

lemma qEFRotX_jet {θ h k : ℝ→ℝ} {r t u v : ℝ} (T : HasDerivAt θ t r)
    (H : HasDerivAt h u r) (K : HasDerivAt k v r) :
    HasDerivAt (fun x=>qEFRotX (θ x) (h x) (k x))
      (qEFRotX (θ r) u v-t*qEFRotY (θ r) (h r) (k r)) r := by
  apply ((T.cos.fun_mul H).fun_sub (T.sin.fun_mul K)).congr_deriv
  unfold qEFRotX qEFRotY; ring

lemma qEFRotY_jet {θ h k : ℝ→ℝ} {r t u v : ℝ} (T : HasDerivAt θ t r)
    (H : HasDerivAt h u r) (K : HasDerivAt k v r) :
    HasDerivAt (fun x=>qEFRotY (θ x) (h x) (k x))
      (qEFRotY (θ r) u v+t*qEFRotX (θ r) (h r) (k r)) r := by
  apply ((T.sin.fun_mul H).fun_add (T.cos.fun_mul K)).congr_deriv
  unfold qEFRotX qEFRotY; ring

def qEFStaticX (R s ω : ℝ) (h k : ℝ→ℝ) (r : ℝ) :=
  qSchwLaplaceFactor R s r*qEFRotX (qEFAngle R ω r) (h r) (k r)
def qEFStaticY (R s ω : ℝ) (h k : ℝ→ℝ) (r : ℝ) :=
  qSchwLaplaceFactor R s r*qEFRotY (qEFAngle R ω r) (h r) (k r)

def QSchwIngoingPair (R s ω : ℝ) (u v : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∃ h k : ℝ→ℝ, QSchwRegularRadial R h ∧ QSchwRegularRadial R k ∧
    Tendsto h (𝓝[>]R) (𝓝 a) ∧ Tendsto k (𝓝[>]R) (𝓝 b) ∧
    ∀ r, R<r → u r=qEFStaticX R s ω h k r ∧ v r=qEFStaticY R s ω h k r

lemma qEFAngle_jet {R ω r : ℝ} (P : 0<R) (N : 1<3*R^2) (U : R<r) :
    HasDerivAt (qEFAngle R ω) (ω*(qSchwF R r)⁻¹) r :=
  (qSchwTortoise_jet P N U).const_mul ω

lemma qEFStaticX_jet {R s ω r : ℝ} {h k : ℝ→ℝ} (P : 0<R) (N : 1<3*R^2) (U : R<r)
    (H : DifferentiableAt ℝ h r) (K : DifferentiableAt ℝ k r) :
    let A:=qEFAngle R ω r; let E:=qSchwLaplaceFactor R s r; let F:=qSchwF R r
    HasDerivAt (qEFStaticX R s ω h k)
      (E*(s*F⁻¹)*qEFRotX A (h r) (k r)+E*(qEFRotX A (deriv h r) (deriv k r)-ω*F⁻¹*qEFRotY A (h r) (k r))) r := by
  dsimp only
  exact (qSchwLaplaceFactor_jet P N U).fun_mul (qEFRotX_jet (qEFAngle_jet P N U) H.hasDerivAt K.hasDerivAt)

lemma qEFStaticY_jet {R s ω r : ℝ} {h k : ℝ→ℝ} (P : 0<R) (N : 1<3*R^2) (U : R<r)
    (H : DifferentiableAt ℝ h r) (K : DifferentiableAt ℝ k r) :
    let A:=qEFAngle R ω r; let E:=qSchwLaplaceFactor R s r; let F:=qSchwF R r
    HasDerivAt (qEFStaticY R s ω h k)
      (E*(s*F⁻¹)*qEFRotY A (h r) (k r)+E*(qEFRotY A (deriv h r) (deriv k r)+ω*F⁻¹*qEFRotX A (h r) (k r))) r := by
  dsimp only
  exact (qSchwLaplaceFactor_jet P N U).fun_mul (qEFRotY_jet (qEFAngle_jet P N U) H.hasDerivAt K.hasDerivAt)

lemma qEFStatic_real_axis {R s : ℝ} {u v : ℝ→ℝ} {a b : ℝ}
    (I : QSchwIngoingPair R s 0 u v a b) : QSchwIngoingReal R s u ∧ QSchwIngoingReal R s v := by
  obtain ⟨h,k,H,K,_,_,E⟩:=I
  refine ⟨⟨h,H,fun r p=>?_⟩,⟨k,K,fun r p=>?_⟩⟩
  · simpa [qEFStaticX,qEFRotX,qEFAngle] using (E r p).1
  · simpa [qEFStaticY,qEFRotY,qEFAngle] using (E r p).2

#print axioms qEFStaticX_jet
#print axioms qEFRot_area
end
end AdS4CFT3.Scalar.Thermal
