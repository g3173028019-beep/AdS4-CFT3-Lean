import AdS4CFT3.ThermalHairJostClosedSlab
import AdS4CFT3.ThermalHairJostAnalyticConnection
import AdS4CFT3.ThermalHairJostBoundaryGreen

/-!
# Limiting absorption for the strongly subtracted BF data

The interior holomorphic field tends to the actual oscillatory ingoing
solution at each nonzero real frequency, including its source and its
strongly subtracted response at the infinite AdS boundary. Uniform UV
tail control is essential here: iterating fixed-radius continuity
without it would not justify exchanging the two limits.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory
open scoped Topology

lemma continuous_transfer_constants {a : ℝ} {Ω : Set ℂ} {A B Y J : ℂ→ℝ→ℂ} {cap : ℝ→ℝ}
    (F : ∀ z∈Ω,Transfer a (A z) (B z) (Y z) (J z)) (C0 : ∀ x,0≤cap x)
    (CI : IntegrableOn cap (Ioi a)) (M : ∀ z∈Ω,∀ x,a<x → coeffCap (A z) (B z) x≤cap x)
    (D : ∀ r,a<r → ContinuousOn (fun z=>state (Y z) (J z) r) Ω) :
    ContinuousOn (fun z=>(limUnder atTop (Y z),limUnder atTop (J z))) Ω := by
  intro v v0
  have T:Tendsto (fun d : ℝ=>∫x in Ioi d,cap x) atTop (𝓝 0):=tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨d,ad,half⟩:=((eventually_gt_atTop a).and (T.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  let P:=fun z=>state (Y z) (J z) d
  let K:=‖P v‖+1
  have V:ContinuousWithinAt P Ω v:=D d ad v v0
  have N:∀ᶠ z in 𝓝[Ω] v,‖P z‖<K:=V.norm (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r,rp,ball⟩:=Metric.mem_nhdsWithin_iff.mp (show {z | ‖P z‖<K} ∈ 𝓝[Ω] v from N)
  let V':=Ω ∩ Metric.ball v r
  have sub:V'⊆Ω:=fun _ e=>e.1
  have base:∀ z∈V',‖P z‖≤K:=fun z h=>(ball ⟨h.2,h.1⟩).le
  have u:=transfer_uniform_uv (fun z hz=>F z (sub hz)) ad C0 (CI.mono_set (Ioi_subset_Ioi ad.le))
    (fun z hz x px=>M z (sub hz) x (ad.trans px)) half.le base
  have c:=u.continuousOn (((eventually_gt_atTop a).mono (fun s e=>(D s e).mono sub)).frequently)
  exact (continuousWithinAt_inter (Metric.ball_mem_nhds v rp)).mp (c v ⟨v0,Metric.mem_ball_self rp⟩)

variable {R k U0 : ℝ} {S U τ : ℝ→ℝ} {f : ℝ→ℂ} {α β : ℂ}

lemma finite_transfer_continuous (G : Background R k U0 S U τ) (a : ℂ) (f : ℝ→ℂ) {r : ℝ} (rx : R<r) :
    ContinuousOn (fun z=>state (quotient f (outgoingField G a z)) (bracket S f (outgoingField G a z)) r) retardedDomain := by
  have q:ContinuousOn (fun z=>quotient f (outgoingField G a z) r) retardedDomain:=
    (static_selected_continuous_spectrum G a rx).div_const (f r)
  have j:ContinuousOn (fun z=>bracket S f (outgoingField G a z) r) retardedDomain:=
    (continuousOn_const.mul (momentum_selected_continuous_spectrum G a rx)).sub
      ((static_selected_continuous_spectrum G a rx).mul continuousOn_const)
  exact q.prodMk j

theorem closed_bf_data (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (nonvan : ∀ x,R<x → f x≠0) (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (N : α≠0) (a : ℂ) :
    ContinuousOn (sourceData G a f α) retardedDomain ∧ ContinuousOn (responseData G a f α β) retardedDomain := by
  have t:ContinuousOn (fun z=>(quotientData G a f z,currentData G a f z)) retardedDomain:=by
    intro v vp
    obtain ⟨d,cap,rd,T,C0,CI,compare⟩:=bounded_transfer_family G F nonvan V H N a (edge_window_bound v)
    have c:=continuous_transfer_constants T C0 CI compare
      (fun r p=>(finite_transfer_continuous G a f (rd.trans p)).mono (fun _ h=>h.1))
    exact (continuousWithinAt_inter (Metric.ball_mem_nhds v zero_lt_one)).mp (c v ⟨vp,Metric.mem_ball_self zero_lt_one⟩)
  have y:=continuous_fst.comp_continuousOn t
  have j:=continuous_snd.comp_continuousOn t
  exact ⟨continuousOn_const.mul y,(continuousOn_const.mul y).sub (j.div_const α)⟩

#print axioms closed_bf_data
end AdS4CFT3.Scalar.Thermal.Jost

namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

variable {R k U0 μ κ : ℝ} {D F U f τ : ℝ→ℝ} {x : QBFTrace}

theorem qJost_boundary_values (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (T : QBFStabilityReference R 1 D F U f x) (μ : ℝ) :
    ContinuousOn (qJostSource G f x) Jost.retardedDomain ∧ ContinuousOn (qJostResponseAt G f x μ) Jost.retardedDomain := by
  obtain ⟨A,B⟩:=Jost.closed_bf_data G (qJost_reference_static T)
    (fun r h=>Complex.ofReal_ne_zero.mpr (T.nodeless r h)) (qJost_reference_unit_clock T)
    (qJost_reference_BF T) (Complex.ofReal_ne_zero.mpr T.source) 1
  exact ⟨A,B.add (continuousOn_const.mul A)⟩

theorem qJost_green_limiting_absorption (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (T : QBFStabilityReference R 1 D F U f x) {v : ℂ} (p : 0≤v.re) (n : qJostDrive G f x μ κ v≠0) :
    Tendsto (qJostGreen G f x μ κ) (𝓝[Jost.retardedDomain]v) (𝓝 (qJostGreen G f x μ κ v)) := by
  obtain ⟨A,B⟩:=qJost_boundary_values G T μ
  have d:ContinuousOn (qJostDrive G f x μ κ) Jost.retardedDomain:=(continuousOn_const.mul A).sub B
  exact (A v p).div (d v p) n

#print axioms qJost_green_limiting_absorption
end AdS4CFT3.Scalar.Thermal
