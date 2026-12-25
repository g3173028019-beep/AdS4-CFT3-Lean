import AdS4CFT3.ScalarRobinLocality

/-! The positive-frequency Wightman function and the retarded function
were constructed independently. Their discontinuity identity now implies
true distributional spacelike commutativity of the mixed generalized free
scalar two-point function, without imposing local commutativity as an axiom. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter
open scoped Topology SchwartzMap ENNReal
noncomputable section

def invertSpaceTime : Momentum≃L[ℝ]Momentum := (LinearIsometryEquiv.neg ℝ (E:=Momentum)).toContinuousLinearEquiv
def reverseTest : 𝓢(Momentum,ℂ)→L[ℂ]𝓢(Momentum,ℂ):=SchwartzMap.compCLMOfContinuousLinearEquiv ℂ invertSpaceTime
def reversed (D:𝓢'(Momentum,ℂ)):𝓢'(Momentum,ℂ):=PointwiseConvergenceCLM.precomp ℂ reverseTest D

theorem mass_neg (k:Momentum):massSquared (-k)=massSquared k:=by simp only[massSquared,Prod.fst_neg,Prod.snd_neg,neg_sq,norm_neg]
def jumpUnit:ℂ:=2*(π:ℂ)*Complex.I
theorem jumpUnit_ne:jumpUnit≠0:=by unfold jumpUnit;exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero)) Complex.I_ne_zero

/-- At every momentum, including spacelike, null and zero, the difference
between the retarded and advanced multipliers is precisely the signed
positive-energy spectral weight. -/
theorem commutator_jump {s c:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(f:ℝ)(k:Momentum):
    boundaryResponse s f c k-boundaryResponse s f c (-k)=jumpUnit*((wightmanDensity s f c k:ℂ)-(wightmanDensity s f c (-k):ℂ)) := by
  classical
  by_cases h:0<massSquared k
  · have h':0<massSquared (-k):=by rwa[mass_neg]
    have h0:k.1≠0:=by intro H;unfold massSquared at h;rw[H] at h;nlinarith[sq_nonneg ‖k.2‖]
    have hD:= (div_eq_iff jumpUnit_ne).mp (cut_discontinuity hs ht hc h f)
    by_cases hE:0<k.1
    · have hK: k∈futureCone:=(future_iff k).2 ⟨hE,h⟩
      have hN: -k∉futureCone:=fun H=> (not_lt_of_ge hE.le) (neg_pos.mp ((future_iff (-k)).1 H).1)
      simp only[boundaryResponse,wightmanDensity,ite_eq_left h,ite_eq_left hK,ite_eq_right hN,mass_neg,Complex.ofReal_zero,sub_zero]
      rw[hD,mul_comm]
    · have hK:k∉futureCone:=fun H=>hE ((future_iff k).1 H).1
      have hN: -k∈futureCone:=(future_iff (-k)).2 ⟨neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hE) h0),h'⟩
      simp only[boundaryResponse,wightmanDensity,ite_eq_left h,ite_eq_right hK,ite_eq_left hN,mass_neg,Complex.ofReal_zero,zero_sub]
      linear_combination -hD
  · have h':¬0<massSquared (-k):=by rwa[mass_neg]
    have hK:k∉futureCone:=fun H=>h (positive_mass H)
    have hN: -k∉futureCone:=fun H=>h' (positive_mass H)
    simp [boundaryResponse,wightmanDensity,h,hK,hN,mass_neg]

local instance momHaarC : (volume (α:=Momentum)).IsAddHaarMeasure := by
  change ((volume (α:=ℝ)).prod (volume (α:=Plane))).IsAddHaarMeasure
  infer_instance

private theorem peak_bound {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(k:Momentum):
    ‖(wightmanDensity s f c k:ℂ)‖≤peak s f:=by
  by_cases h:k∈futureCone
  · rw[Complex.norm_real,wightmanDensity,ite_eq_left h,Real.norm_of_nonneg (density_pos hs ht hc (positive_mass h) f).le]
    exact density_le_peak hs ht hf hc (positive_mass h)
  · rw[wightmanDensity,ite_eq_right h,Complex.ofReal_zero,norm_zero];exact (peak_pos hs ht hf).le

private theorem physical_m:Measurable physical:=by unfold physical;fun_prop
private theorem Wm (s f c:ℝ):Measurable (fun k:Momentum=>(wightmanDensity s f c (physical k):ℂ)):=
  Complex.measurable_ofReal.comp ((wightman_meas s f c).comp physical_m)
private theorem memW {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):
    MemLp (fun k:Momentum=>(wightmanDensity s f c (physical k):ℂ)) ⊤ volume:=
  memLp_top_of_bound (Wm _ _ _).aestronglyMeasurable _ (Eventually.of_forall (fun k=>peak_bound hs ht hf hc (physical k)))

/-- Positive-energy two-point in position space; its definition uses
the independent Wightman reconstruction only, not retarded data. -/
def wightmanPosition {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):𝓢'(Momentum,ℂ):=
  PointwiseConvergenceCLM.precomp ℂ minkFourierCLM <|
    Lp.toTemperedDistribution ((memW hs ht hf hc).toLp (fun k=>(wightmanDensity s f c (physical k):ℂ)))
theorem wightmanPosition_apply {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(φ:𝓢(Momentum,ℂ)):
    wightmanPosition hs ht hf hc φ=∫k:Momentum,minkFourierCLM φ k*(wightmanDensity s f c (physical k):ℂ) := by
  change Lp.toTemperedDistribution ((memW hs ht hf hc).toLp (fun k:Momentum=>(wightmanDensity s f c (physical k):ℂ))) (minkFourierCLM φ)=_
  rw[Lp.toTemperedDistribution_apply];apply integral_congr_ae
  filter_upwards [(memW hs ht hf hc).coeFn_toLp] with k hk;rw[hk];rfl

/-- Translationally reduced commutator, W(x)−W(−x). -/
def commutatorPosition {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):𝓢'(Momentum,ℂ):=
  wightmanPosition hs ht hf hc - reversed (wightmanPosition hs ht hf hc)

private theorem reverse_pair (D:𝓢'(Momentum,ℂ))(a:Momentum→ℂ)
    (h:∀φ:𝓢(Momentum,ℂ),D φ=∫k:Momentum,minkFourierCLM φ k*a (physical k))(φ:𝓢(Momentum,ℂ)):
    reversed D φ=∫k:Momentum,minkFourierCLM φ k*a (-physical k) := by
  change D (reverseTest φ)=_;rw[h]
  have H:=(lorentz_volume invertSpaceTime mass_neg).integral_comp invertSpaceTime.toHomeomorph.measurableEmbedding
    (fun k:Momentum=>minkFourierCLM φ k*a (-physical k))
  apply Eq.trans _ H;apply integral_congr_ae;filter_upwards with k
  change minkFourierCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ invertSpaceTime φ) k*a (physical k)=minkFourierCLM φ (-k)*a (-physical (-k))
  rw[minkFourier_covariance invertSpaceTime mass_neg];simp only[physical,smul_neg,neg_neg];rfl

private theorem weighted_integrable (φ:𝓢(Momentum,ℂ)){a:Momentum→ℂ}(hm:Measurable a){C:ℝ}(ha:∀k,‖a k‖≤C):
    Integrable (fun k:Momentum=>minkFourierCLM φ k*a k) := by
  let G:=minkFourierCLM φ
  exact (G.integrable.norm.mul_const C).mono' (G.continuous.measurable.mul hm).aestronglyMeasurable
    (Eventually.of_forall (fun k=>by change ‖G k*a k‖≤_;rw[norm_mul];exact mul_le_mul_of_nonneg_left (ha k) (norm_nonneg _)))

/-- Fully distributional discontinuity relation, with normalization fixed
by the positive-energy Wightman density's dE convention. -/
theorem retarded_minus_advanced {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):
    retardedPosition hs ht hf hc - reversed (retardedPosition hs ht hf hc)=jumpUnit • commutatorPosition hs ht hf hc := by
  let B:=boundaryResponse s f c;let W:=fun k:Momentum=>(wightmanDensity s f c k:ℂ)
  let N:= fun k:Momentum=> -physical k
  have hN:Measurable N:=physical_m.neg
  have hB:=boundary_meas hs ht hf hc
  have hW:Measurable W:=Complex.measurable_ofReal.comp (wightman_meas _ _ _)
  ext φ
  change retardedPosition hs ht hf hc φ - reversed (retardedPosition hs ht hf hc) φ =
    jumpUnit*(wightmanPosition hs ht hf hc φ-reversed (wightmanPosition hs ht hf hc) φ)
  rw[reverse_pair _ B (retardedPosition_apply hs ht hf hc),reverse_pair _ W (wightmanPosition_apply hs ht hf hc),retardedPosition_apply,wightmanPosition_apply]
  change (∫k:Momentum,minkFourierCLM φ k*(boundaryResponse s f c ∘ physical) k)-
      (∫k:Momentum,minkFourierCLM φ k*(boundaryResponse s f c ∘ N) k)=
    jumpUnit*((∫k:Momentum,minkFourierCLM φ k*(W ∘ physical) k)-(∫k:Momentum,minkFourierCLM φ k*(W ∘ N) k))
  rw[←integral_sub (weighted_integrable φ (hB.comp physical_m) (fun k=>boundR hs ht hf hc (physical k))) (weighted_integrable φ (hB.comp hN) (fun k=>boundR hs ht hf hc (N k))),
    ←integral_sub (weighted_integrable φ (hW.comp physical_m) (fun k=>peak_bound hs ht hf hc (physical k))) (weighted_integrable φ (hW.comp hN) (fun k=>peak_bound hs ht hf hc (N k))),←integral_const_mul]
  apply integral_congr_ae;filter_upwards with k
  change minkFourierCLM φ k*B (physical k)-minkFourierCLM φ k*B (-physical k) =
    jumpUnit*(minkFourierCLM φ k*W (physical k)-minkFourierCLM φ k*W (-physical k))
  rw[←mul_sub,←mul_sub];unfold B W;rw[commutator_jump hs ht hc];ring

def closedLightCone :Set Momentum:={x|‖x.2‖≤|x.1|}
private theorem reverse_support (φ:𝓢(Momentum,ℂ)):tsupport (reverseTest φ)= (fun x:Momentum=> -x) ⁻¹' tsupport φ := by
  exact tsupport_comp_eq_preimage (φ:Momentum→ℂ) invertSpaceTime.toHomeomorph

/-- The vacuum expectation of the boundary commutator vanishes throughout
the spacelike region, in the actual native distributional support sense.
For this generalized free two-point distribution no contact behavior at
the light cone is inadvertently ruled out. -/
theorem wightman_microcausality {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):
    Distribution.dsupport (commutatorPosition hs ht hf hc)⊆closedLightCone := by
  intro x hx;by_contra hn
  have hSp:|x.1|<‖x.2‖:=lt_of_not_ge hn
  have hOut:x∉closedFuture:=not_le.mpr ((le_abs_self x.1).trans_lt hSp)
  have hOutN: -x∉closedFuture:=by
    change ¬ ‖-x.2‖≤ -x.1;rw[norm_neg];exact not_le.mpr ((neg_le_abs x.1).trans_lt hSp)
  let R:=retardedPosition hs ht hf hc
  have hR:Distribution.dsupport R⊆closedFuture:=retarded_light_cone hs ht hf hc
  obtain ⟨A,hA,oA,xA⟩:=(Distribution.notMem_dsupport_iff (f:=(R:𝓢(Momentum,ℂ)→ℂ)) x).mp (mt (@hR x) hOut)
  obtain ⟨Z,hZ,oZ,xZ⟩:=(Distribution.notMem_dsupport_iff (f:=(R:𝓢(Momentum,ℂ)→ℂ)) (-x)).mp (mt (@hR (-x)) hOutN)
  let O:=A ∩ (fun y:Momentum=> -y) ⁻¹' Z
  apply (Distribution.notMem_dsupport_iff x).mpr ⟨O,?_,oA.inter (oZ.preimage continuous_neg),⟨xA,xZ⟩⟩ hx
  intro φ hφ
  have hplus:R φ=0:=hA φ (fun _ h=>(hφ h).1)
  have hminus:R (reverseTest φ)=0:=by
    apply hZ;rw[reverse_support];intro y hy
    have H: -(-y)∈Z:=(hφ hy).2
    simpa only[neg_neg] using H
  have he:=congrArg (fun D:𝓢'(Momentum,ℂ)=>D φ) (retarded_minus_advanced hs ht hf hc)
  change R φ-R (reverseTest φ)=jumpUnit*(commutatorPosition hs ht hf hc φ) at he
  rw[hplus,hminus,sub_self] at he;exact (mul_eq_zero.mp he.symm).resolve_left jumpUnit_ne

#print axioms retarded_minus_advanced
#print axioms wightman_microcausality
end
end AdS4CFT3.Scalar.RobinSpectral
