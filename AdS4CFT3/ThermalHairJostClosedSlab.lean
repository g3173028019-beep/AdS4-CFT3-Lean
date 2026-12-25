import AdS4CFT3.ThermalHairJostRealFrequencyLimit

/-!
# Closure of the physical ingoing family on the entire Laplace half-plane

The canonical field, its finite-radius derivative and its complex
canonical momentum have the real-frequency mode as their actual
one-sided limit. All are proved in the relative topology, so arbitrary
oblique approaches from positive real part are included.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter
open scoped Topology

def retardedDomain : Set ℂ := {z | 0≤z.re}
def edgeWindow (v : ℂ) := retardedDomain ∩ Metric.ball v 1

variable {R k U0 : ℝ} {S U τ : ℝ→ℝ}

lemma edge_window_bound (v : ℂ) : ∀ z∈edgeWindow v,0≤z.re ∧ ‖z‖≤‖v‖+1 := by
  intro z hz
  have d:‖z-v‖<1:=by simpa only [Metric.mem_ball,dist_eq_norm] using hz.2
  exact ⟨hz.1,(norm_le_norm_sub_add z v).trans (by linarith)⟩

theorem selected_continuous_spectrum (G : Background R k U0 S U τ) (a : ℂ) {x : ℝ} (e : R≤x) :
    ContinuousOn (fun z=>selected G a z x) retardedDomain := by
  intro v pv; let b:=x+1
  have rb:R<b:=e.trans_lt (lt_add_one _)
  obtain ⟨W⟩:=G.common_window rb (show 0≤‖v‖+1 by positivity) (edge_window_bound v)
  have h:=W.relative_seed a (fun z hz=>(selected_spec G a hz.1).1.slab b rb)
    (show x∈Icc R b from ⟨e,(lt_add_one _).le⟩)
  exact (continuousWithinAt_inter (Metric.ball_mem_nhds v zero_lt_one)).mp
    (h v ⟨pv,Metric.mem_ball_self zero_lt_one⟩)

theorem selected_deriv_continuous_spectrum (G : Background R k U0 S U τ) (a : ℂ) {x : ℝ} (e : R<x) :
    ContinuousOn (fun z=>deriv (selected G a z) x) retardedDomain := by
  intro v pv; let b:=x+1
  have rb:R<b:=e.trans (lt_add_one _)
  have xx:x∈Ioo R b:=⟨e,lt_add_one _⟩
  obtain ⟨W⟩:=G.common_window rb (show 0≤‖v‖+1 by positivity) (edge_window_bound v)
  have Q (z : ℂ) (hz : z∈edgeWindow v):=(selected_spec G a (show 0≤z.re from hz.1)).1.slab b rb
  let M:=2*‖a‖*weight (damping W.M W.c) R b
  have B (z : ℂ) (hz : z∈edgeWindow v) (u : ℝ) (g : u∈Ioc R b) : ‖selected G a z u‖≤M:=
    (solution_cap (W.patches z hz) (Q z hz) u ⟨g.1.le,g.2⟩).trans
      (mul_le_mul_of_nonneg_left (weight_mono (W.patches z hz).damping_pos.le R g.2)
        (mul_nonneg (by norm_num) (norm_nonneg _)))
  have D:=W.relative_flux (fun z hz=>(Q z hz).continuous)
    (fun y hy=>(selected_continuous_spectrum G a hy.1.le).mono (fun _ i=>i.1))
    B (show x∈Ioc R b from ⟨e,xx.2.le⟩)
  have E (z : ℂ) (hz : z∈edgeWindow v) :
      deriv (selected G a z) x=flux R b (phase z τ) (load z U) (principal S) (selected G a z) x:=by
    rw [((Q z hz).field_jet (W.patches z hz) xx).deriv,flux,trim,if_pos (show x∈Ioc R b from ⟨e,xx.2.le⟩)]
  exact (continuousWithinAt_inter (Metric.ball_mem_nhds v zero_lt_one)).mp
    ((D.congr E) v ⟨pv,Metric.mem_ball_self zero_lt_one⟩)

lemma static_selected_continuous_spectrum (G : Background R k U0 S U τ) (a : ℂ) {r : ℝ} (p : R<r) :
    ContinuousOn (fun z=>staticField z τ (selected G a z) r) retardedDomain := by
  have c:Continuous (fun z=>clockFactor z τ r):=by unfold clockFactor; fun_prop
  exact c.continuousOn.mul (selected_continuous_spectrum G a p.le)

lemma momentum_selected_continuous_spectrum (G : Background R k U0 S U τ) (a : ℂ) {r : ℝ} (p : R<r) :
    ContinuousOn (fun z=>momentum (principal S) (staticField z τ (selected G a z)) r) retardedDomain := by
  have c:Continuous (fun z=>clockFactor z τ r):=by unfold clockFactor; fun_prop
  have m:ContinuousOn (fun z=>momentum (principal S) (selected G a z) r) retardedDomain:=
    continuousOn_const.mul (selected_deriv_continuous_spectrum G a p)
  have d:Continuous (fun z : ℂ=>z*(r:ℂ)^2):=by fun_prop
  exact (c.continuousOn.mul (m.add (d.continuousOn.mul (selected_continuous_spectrum G a p.le)))).congr
    (fun z h=>staticField_momentum G (selected_spec G a h).2 p)

#print axioms selected_continuous_spectrum
#print axioms momentum_selected_continuous_spectrum
end AdS4CFT3.Scalar.Thermal.Jost
