import AdS4CFT3.ThermalHairBaldRealGeneralStaticReference
import AdS4CFT3.ThermalHairJostAnalyticConnection
import AdS4CFT3.ThermalHairJostClosedSlab

/-!
# Actual general-R holomorphic BF data and closed-frequency continuity

The explicitly constructed true static positive scalar is now
eligible as the reference of the archived complex UV scattering
theorem. Relative continuity of both trace coefficients follows
from the finite-radius closed-half-plane continuum together with
the integrable transfer envelope and its uniform terminal estimate.
This avoids the unrelated historical finite-hair reference closure.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter MeasureTheory
open scoped Topology

theorem real_background_transfer_continuity
    {a : ℝ} {Ω : Set ℂ} {A B Y J : ℂ→ℝ→ℂ} {cap : ℝ→ℝ}
    (F : ∀ z∈Ω,Jost.Transfer a (A z) (B z) (Y z) (J z))
    (C0 : ∀r,0≤cap r) (CI : IntegrableOn cap (Ioi a))
    (M : ∀ z∈Ω,∀r>a,Jost.coeffCap (A z) (B z) r≤cap r)
    (D : ∀r>a,ContinuousOn (fun z=>Jost.state (Y z) (J z) r) Ω):
    ContinuousOn (fun z=>(limUnder atTop (Y z),limUnder atTop (J z))) Ω:=by
  intro v v0
  have T:Tendsto (fun d : ℝ=>∫x in Ioi d,cap x) atTop (𝓝 0):=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨d,ad,half⟩:=((eventually_gt_atTop a).and
    (T.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  let P:=fun z=>Jost.state (Y z) (J z) d
  let K:=‖P v‖+1
  have V:ContinuousWithinAt P Ω v:=D d ad v v0
  have N:∀ᶠ z in 𝓝[Ω]v,‖P z‖<K:=V.norm (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r,rp,ball⟩:=Metric.mem_nhdsWithin_iff.mp (show {z | ‖P z‖<K} ∈ 𝓝[Ω]v from N)
  let E:=Ω∩Metric.ball v r
  have sub:E⊆Ω:=fun _ e=>e.1
  have base:∀z∈E,‖P z‖≤K:=fun z h=>(ball ⟨h.2,h.1⟩).le
  have u:=Jost.transfer_uniform_uv (fun z hz=>F z (sub hz)) ad C0 (CI.mono_set (Ioi_subset_Ioi ad.le))
    (fun z hz x px=>M z (sub hz) x (ad.trans px)) half.le base
  have c:=u.continuousOn (((eventually_gt_atTop a).mono (fun s e=>(D s e).mono sub)).frequently)
  exact (continuousWithinAt_inter (Metric.ball_mem_nhds v rp)).mp (c v ⟨v0,Metric.mem_ball_self rp⟩)

variable {R lam : ℝ}

theorem actual_complex_data_continuous (rp : 0<R) (hot : 1<3*R^2)
    {M : Incoming R lam 0} {α β : ℝ}
    (ap : 0<α)
    (N : ∀r>R,lift M.phi r≠0)
    (H : Jost.BFTrace (lift M.phi) (α:ℂ) (β:ℂ)):
    ContinuousOn (Jost.sourceData (actual_background (lam:=lam) rp hot) 1 (lift M.phi) (α:ℂ)) Jost.retardedDomain ∧
      ContinuousOn (Jost.responseData (actual_background (lam:=lam) rp hot) 1 (lift M.phi) (α:ℂ) (β:ℂ)) Jost.retardedDomain:=by
  let G:=actual_background (lam:=lam) rp hot
  let f:=lift M.phi
  have F:=static_reference_wave rp hot M
  have an:(α:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
  have fin {r : ℝ} (h : R<r):
      ContinuousOn (fun z=>Jost.state (Jost.quotient f (Jost.outgoingField G 1 z))
        (Jost.bracket (RealWeyl.f R) f (Jost.outgoingField G 1 z)) r) Jost.retardedDomain:=by
    have q:ContinuousOn (fun z=>Jost.quotient f (Jost.outgoingField G 1 z) r) Jost.retardedDomain:=
      (Jost.static_selected_continuous_spectrum G 1 h).div_const (f r)
    have j:ContinuousOn (fun z=>Jost.bracket (RealWeyl.f R) f (Jost.outgoingField G 1 z) r) Jost.retardedDomain:=
      (continuousOn_const.mul (Jost.momentum_selected_continuous_spectrum G 1 h)).sub
        ((Jost.static_selected_continuous_spectrum G 1 h).mul continuousOn_const)
    exact q.prodMk j
  have t:ContinuousOn (fun z=>(Jost.quotientData G 1 f z,Jost.currentData G 1 f z)) Jost.retardedDomain:=by
    intro v hv
    obtain ⟨d,cap,rd,T,C0,CI,cmp⟩:=Jost.bounded_transfer_family G F N
      (RealWeyl.speed_relative_limit R) H an 1 (Jost.edge_window_bound v)
    have c:=real_background_transfer_continuity T C0 CI cmp
      (fun r p=>(fin (rd.trans p)).mono (fun _ h=>h.1))
    exact (continuousWithinAt_inter (Metric.ball_mem_nhds v zero_lt_one)).mp
      (c v ⟨hv,Metric.mem_ball_self zero_lt_one⟩)
  have y:=continuous_fst.comp_continuousOn t
  have j:=continuous_snd.comp_continuousOn t
  exact ⟨continuousOn_const.mul y,(continuousOn_const.mul y).sub (j.div_const (α:ℂ))⟩

theorem actual_general_complex_trace_family (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (warm : 6≤4*lam+9*R^2):
    ∃ A B : ℂ→ℂ,ContinuousOn A Jost.retardedDomain ∧ ContinuousOn B Jost.retardedDomain ∧
      (∀v : ℂ,0<v.re → AnalyticAt ℂ A v ∧ AnalyticAt ℂ B v) ∧
      ∀v : ℂ,0≤v.re → Jost.BFTrace (Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 v) (A v) (B v):=by
  obtain ⟨M,α,β,ap,F,N,H⟩:=actual_static_reference_exists rp hot lp warm
  let G:=actual_background (lam:=lam) rp hot
  let f:=lift M.phi
  have an:(α:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
  obtain ⟨CA,CB⟩:=actual_complex_data_continuous rp hot ap N H
  refine ⟨Jost.sourceData G 1 f (α:ℂ),Jost.responseData G 1 f (α:ℂ) (β:ℂ),CA,CB,?_,?_⟩
  · intro v h
    exact Jost.bf_data_holomorphic G F N (RealWeyl.speed_relative_limit R) H an 1 h
  · intro v h
    exact Jost.bf_data_trace G F N (RealWeyl.speed_relative_limit R) H an 1 v h

#print axioms actual_complex_data_continuous
#print axioms actual_general_complex_trace_family
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
