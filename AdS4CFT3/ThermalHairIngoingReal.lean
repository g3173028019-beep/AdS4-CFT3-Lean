import AdS4CFT3.ThermalHairSchwarzschildTortoise

/-!
# Future-horizon regularity for a real growing frequency

With advanced time v=t+r*, a separated smooth profile e^(s v)H(r)
has static radial factor u=e^(s r*)H. For s>0 a smooth ingoing field
can have a singular *Schwarzschild-coordinate* derivative, so requiring
u' to be finite at the horizon would incorrectly discard physical
modes. The geometric momentum p u', rather than u', tends to zero.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

structure QSchwRegularRadial (R : ℝ) (h : ℝ→ℝ) : Prop where
  diff : ∀ r, R<r → DifferentiableAt ℝ h r
  tip : ∃ a b : ℝ, Tendsto h (𝓝[>]R) (𝓝 a) ∧ Tendsto (deriv h) (𝓝[>]R) (𝓝 b)

def qSchwLaplaceFactor (R s r : ℝ) := Real.exp (s*qSchwTortoise R r)

def QSchwIngoingReal (R s : ℝ) (u : ℝ→ℝ) : Prop :=
  ∃ h : ℝ→ℝ, QSchwRegularRadial R h ∧ ∀ r, R<r → u r=qSchwLaplaceFactor R s r*h r

lemma qSchwExterior_germ {R r : ℝ} {α : Type*} {f g : ℝ→α} (U : R<r) (H : ∀ x, R<x → f x=g x) :
    f=ᶠ[𝓝 r] g := by filter_upwards [Ioi_mem_nhds U] with x p using H x p

lemma qSchwBlack_horizon {R : ℝ} (P : 0<R) : Tendsto (qSchwF R) (𝓝[>]R) (𝓝 0) := by
  have h:=(qSchwF_cont (R:=R) P.ne').tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi R))
  simpa [qSchwF_factor P.ne'] using h

lemma qSchwLaplaceFactor_tip {R s : ℝ} (P : 0<R) (N : 1<3*R^2) (S : 0<s) :
    Tendsto (qSchwLaplaceFactor R s) (𝓝[>]R) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((qSchwTortoise_horizon P N).const_mul_atBot S)

lemma qSchwLaplaceFactor_jet {R s r : ℝ} (P : 0<R) (N : 1<3*R^2) (U : R<r) :
    HasDerivAt (qSchwLaplaceFactor R s) (qSchwLaplaceFactor R s r*(s*(qSchwF R r)⁻¹)) r :=
  ((qSchwTortoise_jet P N U).const_mul s).exp

theorem qSchwIngoingReal_momentum {R s r : ℝ} {u h : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (U : R<r) (D : DifferentiableAt ℝ h r)
    (E : ∀ x, R<x → u x=qSchwLaplaceFactor R s x*h x) :
    qBFRadialMomentum (fun _=>1) (qSchwF R) u r=
      r^2*qSchwLaplaceFactor R s r*(s*h r+qSchwF R r*deriv h r) := by
  have J:=((qSchwLaplaceFactor_jet (s:=s) P N U).fun_mul D.hasDerivAt).congr_of_eventuallyEq (qSchwExterior_germ U E)
  unfold qBFRadialMomentum; rw [J.deriv]
  field_simp [(qSchwF_pos P N U).ne']

theorem qSchwIngoingReal_horizon {R s : ℝ} {u : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (S : 0<s) (I : QSchwIngoingReal R s u) :
    Tendsto u (𝓝[>]R) (𝓝 0) ∧ Tendsto (qBFRadialMomentum (fun _=>1) (qSchwF R) u) (𝓝[>]R) (𝓝 0) := by
  obtain ⟨h,D,E⟩:=I
  obtain ⟨a,b,H,K⟩:=D.tip
  have Z:=qSchwLaplaceFactor_tip P N S
  have V:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨?_,?_⟩
  · apply (show Tendsto (fun r=>qSchwLaplaceFactor R s r*h r) (𝓝[>]R) (𝓝 0) by simpa using Z.mul H).congr'
    filter_upwards [self_mem_nhdsWithin] with r p using (E r p).symm
  · have J:=((V.pow 2).mul Z).mul ((H.const_mul s).add ((qSchwBlack_horizon P).mul K))
    apply (show Tendsto (fun r=>r^2*qSchwLaplaceFactor R s r*(s*h r+qSchwF R r*deriv h r)) (𝓝[>]R) (𝓝 0) by
      simpa only [mul_zero,zero_mul,zero_add,add_zero] using J).congr'
    filter_upwards [self_mem_nhdsWithin] with r p using (qSchwIngoingReal_momentum P N p (D.diff r p) E).symm

theorem qSchwIngoingReal_selfFlux {R s : ℝ} {u : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (S : 0<s) (I : QSchwIngoingReal R s u) :
    Tendsto (qBFSelfFlux (fun _=>1) (qSchwF R) u) (𝓝[>]R) (𝓝 0) := by
  obtain ⟨a,b⟩:=qSchwIngoingReal_horizon P N S I
  change Tendsto (fun r=>u r*qBFRadialMomentum (fun _=>1) (qSchwF R) u r) _ _
  simpa using a.mul b

#print axioms qSchwIngoingReal_horizon
end
end AdS4CFT3.Scalar.Thermal
