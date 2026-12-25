import AdS4CFT3.ThermalHairHorizonIndicial

/-!
# Singular-endpoint Volterra representation for an ingoing Laplace mode

The integrating factor e^(2s r*) collapses at the horizon; dividing by
it before taking the horizon limit is not justified. First integrate
the regular weighted momentum on [l,r], then prove that the lower
term vanishes as l↓R. This yields a Volterra equation with no arbitrary
outgoing integration constant. Its kernel admits an exterior bound
uniform in the vanishing optical envelope.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {R s κh Uh : ℝ} {D F U h : ℝ→ℝ}

def qIngressEnvelope (R s : ℝ) (D F : ℝ→ℝ) (r : ℝ) := qOptEnvelope R (2*s) D F r
def qIngressLoad (s : ℝ) (U h : ℝ→ℝ) (r : ℝ) := (U r-2*s*r)*h r
def qIngressPrimitive (R s : ℝ) (D F h : ℝ→ℝ) (r : ℝ) :=
  qIngressEnvelope R s D F r*qBFRadialMomentum D F h r
def qIngressIntegrand (R s : ℝ) (D F U h : ℝ→ℝ) (r : ℝ) :=
  qIngressEnvelope R s D F r*qIngressLoad s U h r

structure QIngressMode (R s : ℝ) (D F U h : ℝ→ℝ) : Prop where
  field : QSchwRegularRadial R h
  kg : ∀ r,R<r → HasDerivAt (qBFRadialMomentum D F h)
    (qIngressLoad s U h r-2*s*r^2*deriv h r) r

lemma qIngress_envelope_jet (N : QArealOpticalEnd R D F) {r : ℝ} (p : R<r) :
    HasDerivAt (qIngressEnvelope R s D F) (qIngressEnvelope R s D F r*(2*s*(qArealSpeed D F r)⁻¹)) r :=
  ((qArealTortoise_jet N p).const_mul (2*s)).exp

lemma qIngress_envelope_monotone (N : QArealOpticalEnd R D F) (S : 0≤s) :
    MonotoneOn (qIngressEnvelope R s D F) (Ioi R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
  · exact fun r p=>(qIngress_envelope_jet N p).continuousAt.continuousWithinAt
  · exact fun r p=>(qIngress_envelope_jet N (interior_subset p)).differentiableAt.differentiableWithinAt
  · intro r p; rw [(qIngress_envelope_jet N (interior_subset p)).deriv]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (by norm_num) S) (inv_nonneg.mpr (N.positive r (interior_subset p)).le))

theorem qIngress_weighted_jet (N : QArealOpticalEnd R D F) (Q : QIngressMode R s D F U h) {r : ℝ} (p : R<r) :
    HasDerivAt (qIngressPrimitive R s D F h) (qIngressIntegrand R s D F U h r) r := by
  apply ((qIngress_envelope_jet N p).fun_mul (Q.kg r p)).congr_deriv
  unfold qIngressIntegrand
  rw [qRadialMomentum_speed]
  field_simp [(N.positive r p).ne']; ring

lemma qIngress_envelope_tip (N : QArealOpticalEnd R D F) (S : 0≤s) :
    ∃ e:ℝ,Tendsto (qIngressEnvelope R s D F) (𝓝[>]R) (𝓝 e) := by
  rcases S.eq_or_lt with e|p
  · subst s; exact ⟨1,by unfold qIngressEnvelope qOptEnvelope; simp⟩
  · exact ⟨0,qOptEnvelope_tip N (mul_pos (by norm_num) p)⟩

lemma qIngress_weighted_tip (N : QArealOpticalEnd R D F) (S : 0≤s) (Q : QIngressMode R s D F U h) :
    Tendsto (qIngressPrimitive R s D F h) (𝓝[>]R) (𝓝 0) := by
  obtain ⟨_,_,_,g⟩:=Q.field.tip; obtain ⟨_,e⟩:=qIngress_envelope_tip N S
  have T:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have J:=e.mul (((T.pow 2).mul N.tip_zero).mul g)
  simp only [mul_zero,zero_mul] at J
  apply J.congr'; filter_upwards with r; unfold qIngressPrimitive; rw [qRadialMomentum_speed]

lemma qIngress_integrand_cont (N : QArealOpticalEnd R D F) (Q : QIngressMode R s D F U h)
    (B : ContinuousOn U (Ioi R)) : ContinuousOn (qIngressIntegrand R s D F U h) (Ioi R) := by
  intro r p
  exact ((qIngress_envelope_jet N p).continuousAt.mul (((B.continuousAt (Ioi_mem_nhds p)).sub
    (continuousAt_id.const_mul (2*s))).mul (Q.field.diff r p).continuousAt)).continuousWithinAt

theorem qIngress_improper_volterra (N : QArealOpticalEnd R D F) (S : 0≤s) (Q : QIngressMode R s D F U h)
    (B : ContinuousOn U (Ioi R)) {r : ℝ} (p : R<r) :
    Tendsto (fun l=>∫x in l..r,qIngressIntegrand R s D F U h x) (𝓝[>]R) (𝓝 (qIngressPrimitive R s D F h r)) := by
  have j:=(qIngress_weighted_tip N S Q).const_sub (qIngressPrimitive R s D F h r)
  rw [sub_zero] at j
  apply j.congr'
  filter_upwards [Ioo_mem_nhdsGT p] with l a
  have e:[[l,r]]⊆Ioi R:=by rw [uIcc_of_le a.2.le]; exact fun _ k=>a.1.trans_le k.1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x i=>qIngress_weighted_jet N Q (e i))
    (((qIngress_integrand_cont N Q B).mono e).intervalIntegrable)).symm

theorem qIngress_volterra_slope_bound (N : QArealOpticalEnd R D F) (S : 0≤s) (Q : QIngressMode R s D F U h)
    (J : ContinuousOn U (Ioi R)) {r M : ℝ} (p : R<r) (C : ∀ x∈Ioc R r,|qIngressLoad s U h x|≤M) :
    qBFJacobiPrincipal D F r*|deriv h r|≤M*(r-R) := by
  let e:=qIngressEnvelope R s D F r
  have ep:0<e:=Real.exp_pos _
  have lim:=qIngress_improper_volterra N S Q J p
  have hi:Tendsto (fun l=>e*M*(r-l)) (𝓝[>]R) (𝓝 (e*M*(r-R))):=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_sub r).const_mul (e*M)
  have b:=le_of_tendsto_of_tendsto lim.norm hi (by
    filter_upwards [Ioo_mem_nhdsGT p] with l a
    have K:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=e*M) (a:=l) (b:=r) (f:=qIngressIntegrand R s D F U h) (by
      intro x v; rw [uIoc_of_le a.2.le] at v
      have ex:=qIngress_envelope_monotone N S (a.1.trans v.1) p v.2
      rw [qIngressIntegrand,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<qIngressEnvelope R s D F x from Real.exp_pos _)]
      exact mul_le_mul ex (C x ⟨a.1.trans v.1,v.2⟩) (abs_nonneg _) ep.le)
    simpa only [abs_of_nonneg (sub_nonneg.mpr a.2.le)] using K)
  rw [Real.norm_eq_abs,qIngressPrimitive,abs_mul,abs_of_pos ep] at b
  have pr:0<qBFJacobiPrincipal D F r:=by unfold qBFJacobiPrincipal; rw [mul_right_comm]; exact mul_pos (N.positive r p) (sq_pos_of_pos (N.radius.trans p))
  change e*|qBFJacobiPrincipal D F r*deriv h r|≤e*M*(r-R) at b
  rw [abs_mul,abs_of_pos pr,mul_assoc e M] at b
  exact le_of_mul_le_mul_left b ep

#print axioms qIngress_improper_volterra
#print axioms qIngress_volterra_slope_bound
end
end AdS4CFT3.Scalar.Thermal
