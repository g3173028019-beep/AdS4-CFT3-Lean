import AdS4CFT3.ThermalHairBaldNullspace

/-!
# The complete horizon-regular static response line

A horizon-regular static solution is not assumed to extremize a
quadratic form with any specific Robin boundary condition. The
Wronskian instead shows directly that it is a multiple of a nodeless
regular reference. Consequently the Robin boundary-value problem
reduces exactly to scalar linear algebra, even without constructing
a self-adjoint completion of the Hilbert space.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

structure QBFRegularStatic (R μ : ℝ) (D F U v : ℝ→ℝ) (z : QBFTrace) : Prop where
  mode : QBFLoadedMode R D F (fun r => U r*v r) v
  uv : QBFScalarTraceAt μ v z
  horizon : ∃ vh dh : ℝ, Tendsto v (𝓝[>]R) (𝓝 vh) ∧ Tendsto (deriv v) (𝓝[>]R) (𝓝 dh)

lemma QBFStabilityReference.regular {R μ : ℝ} {D F U f : ℝ→ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) : QBFRegularStatic R μ D F U f z := by
  obtain ⟨_,k,d,_,_,_,v,h⟩ := A.horizon
  exact ⟨A.mode,A.trace,⟨k,d,v,h⟩⟩

lemma QBFRegularStatic.toTrial {R μ : ℝ} {D F U v f : ℝ→ℝ} {z w : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (B : QBFRegularStatic R μ D F U v w)
    (N : ∀ r, R<r → qBFJacobiPrincipal D F r≠0) : QBFQuadraticTrial R μ v w.source w.response := by
  obtain ⟨k,_,h,_⟩ := B.horizon
  refine ⟨B.mode.scalar,?_,⟨k,h⟩,B.uv.response⟩
  have P : ContinuousOn (qBFRadialMomentum D F v) (Ioi R) :=
    fun r p => (B.mode.equation r p).continuousAt.continuousWithinAt
  apply (P.div A.principalCont N).congr
  intro r p
  change deriv v r=(qBFJacobiPrincipal D F r*deriv v r)/qBFJacobiPrincipal D F r
  field_simp [N r p]

lemma QBFRegularStatic.rescale {R μ : ℝ} {D F U v : ℝ→ℝ} {w : QBFTrace}
    (B : QBFRegularStatic R μ D F U v w) (c : ℝ) :
    QBFRegularStatic R μ D F U (fun r => c*v r) (w.smul c) := by
  have E (r : ℝ) : deriv (fun x => c*v x) r=c*deriv v r := deriv_const_mul_field c
  refine ⟨⟨fun r p => ((B.mode.scalar r p).hasDerivAt.const_mul c).differentiableAt,?_⟩,⟨?_,?_⟩,?_⟩
  · intro r p
    apply ((B.mode.equation r p).const_mul c).congr_of_eventuallyEq _ |>.congr_deriv
    · ring
    · apply Eventually.of_forall; intro x
      unfold qBFRadialMomentum; rw [E]; ring
  · apply (B.uv.response.const_mul c).congr'
    filter_upwards with r
    unfold QBFTrace.smul qBFScaledX; dsimp; ring
  · apply (show Tendsto (fun r => c*(qCutScaleLog μ r*(qBFScaledY v r-w.source))) atTop (𝓝 0) by
      simpa using B.uv.slope.const_mul c).congr'
    filter_upwards with r
    unfold QBFTrace.smul qBFScaledY qBFScaledX; dsimp; rw [E]; ring
  · obtain ⟨vh,dh,H,G⟩ := B.horizon
    exact ⟨c*vh,c*dh,H.const_mul c,(G.const_mul c).congr' (Eventually.of_forall fun r => (E r).symm)⟩

/-- Strong regularity of both endpoints of the nonextremal *static*
horizon problem sets the Wronskian of two solutions to zero. The
reference's source plays no role in this purely interior assertion. -/
theorem bf_regular_static_line {R μ : ℝ} {D F U f v : ℝ→ℝ} {z w : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (B : QBFRegularStatic R μ D F U v w)
    (N : ∀ r, R<r → qBFJacobiPrincipal D F r≠0) :
    ∃ c : ℝ, (∀ r, R<r → v r=c*f r) ∧ w=z.smul c := by
  have K : ∀ r, R<r → HasDerivAt (qBFPhysicalPairFlux D F f v) 0 r := by
    intro r p; exact (bf_loaded_green_jet p A.mode B.mode).congr_deriv (by ring)
  obtain ⟨J,h⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r p => (K r p).differentiableAt.differentiableWithinAt) (fun r p => (K r p).deriv)
  obtain ⟨d,fh,df,_,dH,fH,hf,hdf⟩ := A.horizon
  obtain ⟨_,_,hv,hdv⟩ := B.horizon
  have Z := bf_pair_flux_regular_horizon dH fH hf hv hdf hdv
  have j : J=0 := tendsto_nhds_unique (show Tendsto (qBFPhysicalPairFlux D F f v) (𝓝[>]R) (𝓝 J) from
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with r p using (h r p).symm)) Z
  have X : ∀ r, R<r → HasDerivAt (fun x => v x/f x) 0 r := by
    intro r p
    have H := h r p; rw [j] at H
    change qBFJacobiPrincipal D F r*(f r*deriv v r-v r*deriv f r)=0 at H
    have V := (mul_eq_zero.mp H).resolve_left (N r p)
    apply ((B.mode.scalar r p).hasDerivAt.fun_div (A.mode.scalar r p).hasDerivAt (A.nodeless r p)).congr_deriv
    rw [mul_comm (deriv v r) (f r),V,zero_div]
  obtain ⟨c,C⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r p => (X r p).differentiableAt.differentiableWithinAt) (fun r p => (X r p).deriv)
  have E : ∀ r, R<r → v r=c*f r := fun r p => (div_eq_iff (A.nodeless r p)).mp (C r p)
  obtain ⟨a,b⟩ := bf_trial_proportional_traces A.scale (B.toTrial A N) A.test_mode E
  exact ⟨c,E,QBFTrace.ext a b⟩

/-- The off-shell imposed mixed source has sign convention
j=κα−β, so the static source response is positive above threshold. -/
def qBFRobinDrive (κ : ℝ) (z : QBFTrace) := κ*z.source-z.response

lemma qBFRobinDrive_rescale (κ c : ℝ) (z : QBFTrace) :
    qBFRobinDrive κ (z.smul c)=c*qBFRobinDrive κ z := by
  unfold qBFRobinDrive QBFTrace.smul; ring

lemma qBFRobinDrive_factor {κ : ℝ} {z : QBFTrace} (Z : z.source≠0) :
    qBFRobinDrive κ z=(κ-z.response/z.source)*z.source := by
  unfold qBFRobinDrive; field_simp [Z]

/-- At the resonance a nonzero external mixed forcing is incompatible
with a regular homogeneous interior equation; any regular zero-drive
solution is exactly a multiple of the reference. -/
theorem bf_regular_resonance {R μ : ℝ} {D F U f v : ℝ→ℝ} {z w : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (B : QBFRegularStatic R μ D F U v w)
    (N : ∀ r, R<r → qBFJacobiPrincipal D F r≠0) :
    qBFRobinDrive (z.response/z.source) w=0 := by
  obtain ⟨c,_,W⟩ := bf_regular_static_line A B N
  rw [W,qBFRobinDrive_rescale,qBFRobinDrive_factor A.source,sub_self,zero_mul,mul_zero]

#print axioms bf_regular_static_line
#print axioms bf_regular_resonance
end
end AdS4CFT3.Scalar.Thermal
