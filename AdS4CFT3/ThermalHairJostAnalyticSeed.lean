import AdS4CFT3.ThermalHairJostRadialAnalyticity
import AdS4CFT3.ThermalHairJostJacobiSystem

/-!
# Holomorphic ingoing field and flux at every finite areal radius

There is one family selected by horizon amplitude, not a possible
unrelated branch at each parameter. Uniqueness on overlapping slabs
removes all dependence on the local Picard realization. Both the
radial derivative and static-coordinate canonical momentum retain
interior holomorphy.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter
open scoped Topology

variable {R k U0 : ℝ} {S U τ : ℝ→ℝ}

def selected (G : Background R k U0 S U τ) (a : ℂ) (z : ℂ) : ℝ→ℂ :=
  if H:0≤z.re then Classical.choose (G.exists_master_seed H a) else fun _=>0

lemma selected_spec (G : Background R k U0 S U τ) (a : ℂ) {z : ℂ} (H : 0≤z.re) :
    ExteriorSeed R (phase z τ) (load z U) (principal S) a (selected G a z) ∧ Master R z S U (selected G a z) := by
  rw [selected,dif_pos H]; exact Classical.choose_spec (G.exists_master_seed H a)

lemma selected_window (G : Background R k U0 S U τ) {b : ℝ} (rb : R<b) (v : ℂ) (pos : 0<v.re) :
    ∃ r : ℝ,0<r ∧ Nonempty (Window R b S U τ (Metric.ball v r)) ∧ ∀ z∈Metric.ball v r,0≤z.re := by
  obtain ⟨r,rp,D⟩:=interior_window v pos
  exact ⟨r,rp,G.common_window rb (show 0≤‖v‖+r by positivity) D,fun z hz=>(D z hz).1⟩

lemma selected_analytic (G : Background R k U0 S U τ) (a : ℂ) {v : ℂ} (pos : 0<v.re) {x : ℝ} (e : R≤x) :
    AnalyticAt ℂ (fun z=>selected G a z x) v := by
  let b:=x+1
  have rb:R<b:=e.trans_lt (lt_add_one _)
  obtain ⟨r,rp,⟨W⟩,K⟩:=selected_window G rb v pos
  have d:=W.seed_analytic (a:=a) Metric.isOpen_ball (fun z h=>(selected_spec G a (K z h)).1.slab b rb)
    (show x∈Icc R b from ⟨e,(lt_add_one _).le⟩)
  exact (d.analyticOnNhd Metric.isOpen_ball) v (Metric.mem_ball_self rp)

theorem selected_slope_analytic (G : Background R k U0 S U τ) (a : ℂ) {v : ℂ} (pos : 0<v.re) {x : ℝ} (e : R<x) :
    AnalyticAt ℂ (fun z=>deriv (selected G a z) x) v := by
  let b:=x+1
  have rb:R<b:=e.trans (lt_add_one _)
  have xx:x∈Ioo R b:=⟨e,lt_add_one _⟩
  obtain ⟨r,rp,⟨W⟩,K⟩:=selected_window G rb v pos
  have q (z : ℂ) (hz : z∈Metric.ball v r):= (selected_spec G a (K z hz)).1.slab b rb
  let L:=damping W.M W.c
  let M:=2*‖a‖*weight L R b
  have B (z : ℂ) (hz : z∈Metric.ball v r) (u : ℝ) (g : u∈Ioc R b) : ‖selected G a z u‖≤M:=
    (solution_cap (W.patches z hz) (q z hz) u ⟨g.1.le,g.2⟩).trans
      (mul_le_mul_of_nonneg_left (weight_mono (W.patches z hz).damping_pos.le R g.2)
        (mul_nonneg (by norm_num) (norm_nonneg _)))
  have M0:0≤M:=mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (weight_pos ..).le
  have dr:=W.flux_parameter Metric.isOpen_ball M0 (fun z hz=>(q z hz).continuous)
    (fun y hy=>W.seed_analytic Metric.isOpen_ball q (show y∈Icc R b from ⟨hy.1.le,hy.2⟩)) B (show x∈Ioc R b from ⟨e,xx.2.le⟩)
  have E (z : ℂ) (hz : z∈Metric.ball v r) :
      deriv (selected G a z) x=flux R b (phase z τ) (load z U) (principal S) (selected G a z) x:=by
    rw [((q z hz).field_jet (W.patches z hz) xx).deriv,flux,trim,if_pos (show x∈Ioc R b from ⟨e,xx.2.le⟩)]
  exact ((dr.congr E).analyticOnNhd Metric.isOpen_ball) v (Metric.mem_ball_self rp)

lemma static_selected_analytic (G : Background R k U0 S U τ) (a : ℂ) {v : ℂ} (pos : 0<v.re) {x : ℝ} (e : R<x) :
    AnalyticAt ℂ (fun z=>staticField z τ (selected G a z) x) v := by
  have c:AnalyticAt ℂ (fun z=>clockFactor z τ x) v:=by unfold clockFactor; fun_prop
  exact c.fun_mul (selected_analytic G a pos e.le)

lemma momentum_selected_analytic (G : Background R k U0 S U τ) (a : ℂ) {v : ℂ} (pos : 0<v.re) {x : ℝ} (e : R<x) :
    AnalyticAt ℂ (fun z=>momentum (principal S) (staticField z τ (selected G a z)) x) v := by
  have c:AnalyticAt ℂ (fun z=>clockFactor z τ x) v:=by unfold clockFactor; fun_prop
  have m:AnalyticAt ℂ (fun z=>momentum (principal S) (selected G a z) x) v:=
    analyticAt_const.fun_mul (selected_slope_analytic G a pos e)
  have d:AnalyticAt ℂ (fun z=>z*(x:ℂ)^2) v:=analyticAt_id.fun_mul analyticAt_const
  apply (c.fun_mul (m.fun_add (d.fun_mul (selected_analytic G a pos e.le)))).congr
  filter_upwards [Complex.continuous_re.continuousAt (x:=v) (Ioi_mem_nhds pos)] with z hz
  exact (staticField_momentum G (selected_spec G a (show 0<z.re from hz).le).2 e).symm

#print axioms selected_slope_analytic
#print axioms momentum_selected_analytic
end AdS4CFT3.Scalar.Thermal.Jost
