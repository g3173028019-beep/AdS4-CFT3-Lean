import AdS4CFT3.ThermalHairOrderedRealAxis

/-!
# Endpoint terms for passive response in the open Laplace half-plane

An oscillatory ingoing phase has no pointwise horizon limit in general.
Use the rotation-invariant scalar amplitude and scalar/momentum inner
product; the envelope supplies two powers of exp(s r*) for Re(s)>0.
At the UV end the difference of self-flux and ground-state primitive
is already finite: the two divergent BF counterterms cancel exactly.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R μ s ω a b : ℝ} {D F U f u v : ℝ→ℝ} {z x y : QBFTrace}

lemma qEFRot_inner (θ a b c d : ℝ) :
    qEFRotX θ a b*qEFRotX θ c d+qEFRotY θ a b*qEFRotY θ c d=a*c+b*d := by
  unfold qEFRotX qEFRotY
  linear_combination (norm:=ring_nf) (a*c+b*d)*(Real.sin_sq_add_cos_sq θ)

lemma qOpt_norm_pair {h k : ℝ→ℝ} (n : ℝ) :
    (qOptX R s ω D F h k n)^2+(qOptY R s ω D F h k n)^2=
      (qOptEnvelope R s D F n)^2*((h n)^2+(k n)^2) := by
  unfold qOptX qOptY
  rw [mul_pow,mul_pow,←mul_add,qEFRot_norm]

lemma qOpt_real_momentum_pair (N : QArealOpticalEnd R D F) {h k : ℝ→ℝ} {r : ℝ} (p : R<r)
    (H : DifferentiableAt ℝ h r) (K : DifferentiableAt ℝ k r)
    (G : ∀ n,R<n → u n=qOptX R s ω D F h k n ∧ v n=qOptY R s ω D F h k n) :
    qBFSelfFlux D F u r+qBFSelfFlux D F v r=
      r^2*(qOptEnvelope R s D F r)^2*
        (s*((h r)^2+(k r)^2)+qArealSpeed D F r*(h r*deriv h r+k r*deriv k r)) := by
  obtain ⟨i,j⟩:=qOpt_momenta N p H K G
  unfold qBFSelfFlux; rw [i,j,(G r p).1,(G r p).2]
  unfold qOptX qOptY
  have e:=qEFRot_inner (qOptPhase R ω D F r) (h r) (k r) (qOptPReal s ω D F h k r) (qOptPImag s ω D F h k r)
  unfold qOptPReal qOptPImag at e ⊢
  linear_combination (norm:=ring_nf) (r^2*(qOptEnvelope R s D F r)^2)*e

theorem qOpt_norm_real_tip (N : QArealOpticalEnd R D F) (S : 0<s) (I : QArealIngoingPair R s ω D F u v a b) :
    Tendsto (fun r=>(u r)^2+(v r)^2) (𝓝[>]R) (𝓝 0) ∧
      Tendsto (fun r=>qBFSelfFlux D F u r+qBFSelfFlux D F v r) (𝓝[>]R) (𝓝 0) := by
  obtain ⟨h,k,H,K,X,Y,G⟩:=I
  obtain ⟨_,_,_,dh⟩:=H.tip; obtain ⟨_,_,_,dk⟩:=K.tip
  have E:=(qOptEnvelope_tip N S).pow 2
  have L:=(X.pow 2).add (Y.pow 2)
  have V:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have P:=E.mul L
  have J:=((V.pow 2).mul E).mul ((L.const_mul s).add (N.tip_zero.mul ((X.mul dh).add (Y.mul dk))))
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero,add_zero] at P J
  constructor
  · apply P.congr'
    filter_upwards [self_mem_nhdsWithin] with r p
    rw [(G r p).1,(G r p).2,qOpt_norm_pair]
  · apply J.congr'
    filter_upwards [self_mem_nhdsWithin] with r p using (qOpt_real_momentum_pair N p (H.diff r p) (K.diff r p) G).symm

def qOptGroundExcess (D F f u : ℝ→ℝ) (r : ℝ) := qBFSelfFlux D F u r-qBFGroundPrimitive D F f u r

theorem qOpt_ground_excess_uv (A : QBFStabilityReference R μ D F U f z) (X : QBFScalarTraceAt μ u x) :
    Tendsto (qOptGroundExcess D F f u) atTop (𝓝 ((z.response/z.source)*x.source^2-x.source*x.response)) := by
  have j:=(bf_self_flux_renormalized A.scale X A.metricTrace).sub (bf_picone_finite_surface (κ:=0) A.scale A.source A.trace X.response A.metricTrace)
  convert j.congr' ?_ using 2
  · ring
  · filter_upwards with r
    unfold qOptGroundExcess qBFPiconeSurface; ring

theorem qOpt_ground_excess_ir (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (S : 0<s) (I : QArealIngoingPair R s ω D F u v a b) :
    Tendsto (fun r=>qOptGroundExcess D F f u r+qOptGroundExcess D F f v r) (𝓝[>]R) (𝓝 0) := by
  obtain ⟨hd,hf,hp,n,X,Y,Z,G⟩:=A.horizon
  obtain ⟨amplitude,current⟩:=qOpt_norm_real_tip N S I
  have T:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have rflux:=(((X.mul (T.pow 2)).mul Y).mul G).div Z n
  have e:=current.sub (rflux.mul amplitude)
  simp only [mul_zero,zero_mul,zero_div,sub_zero] at e
  apply e.congr'
  filter_upwards with r
  unfold qOptGroundExcess qBFGroundPrimitive qBFRadialMomentum; simp only [Pi.div_apply]; ring

#print axioms qOpt_ground_excess_uv
#print axioms qOpt_ground_excess_ir
end
end AdS4CFT3.Scalar.Thermal
