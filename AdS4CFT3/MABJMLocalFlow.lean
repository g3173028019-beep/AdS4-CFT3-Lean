import AdS4CFT3.MABJMForward
import Mathlib.Analysis.ODE.ExistUnique
/-! Local well-posedness of the true two-scalar BPS vector field.
Its physical chamber lies in the open analytic domain |t|<1, X<1,
including the two fixed points. Picard–Lindelöf is invoked only
after explicit C¹ verification of the physical vector field. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

def vectorField (p:ℝ×ℝ):ℝ×ℝ:=(flowT p.1 p.2,flowX p.1 p.2)

theorem vectorField_smooth {p:ℝ×ℝ}(ht:|p.1|<1)(hx:p.2≠1):
    ContDiffAt ℝ 1 vectorField p:=by
  have h:=abs_lt.mp ht
  have hp:0<1-p.1^2:=by nlinarith [mul_pos (show 0<1+p.1 by linarith [h.1]) (show 0<1-p.1 by linarith [h.2])]
  have A:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>K x.1) p:=by
    unfold K
    apply contDiffAt_const.div
    · apply ContDiffAt.pow
      apply ContDiffAt.sqrt
      · fun_prop
      · exact hp.ne'
    · exact pow_ne_zero _ (sqrt_pos.mpr hp).ne'
  have B:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>1/(1-x.2)) p:=by
    apply contDiffAt_const.div
    · fun_prop
    · exact sub_ne_zero.mpr hx.symm
  unfold vectorField flowT flowX F H
  apply ContDiffAt.prodMk
  · have E:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>K x.1/(1-x.2)) p:=by
      apply A.div
      · fun_prop
      · exact sub_ne_zero.mpr hx.symm
    fun_prop
  · fun_prop

theorem BPS_local_solution {t x:ℝ}(h:chamber t x):
    ∃ T X:ℝ→ℝ, T 0=t ∧ X 0=x ∧ ∃ ε>0,∀ r∈Ioo (-ε) ε,
      HasDerivAt T (flowT (T r) (X r)) r ∧ HasDerivAt X (flowX (T r) (X r)) r:=by
  have h1:|(t,x).1|<1:=abs_lt.mpr
    ⟨warner_range.1.trans_le h.1.1,by linarith [h.1.2]⟩
  have h2:(t,x).2≠1:=ne_of_lt (h.2.2.trans_lt (nullcline_bounds h.1).2)
  obtain ⟨α,hα,ε,hε,hd⟩:=(vectorField_smooth h1 h2).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨fun r=>(α r).1,fun r=>(α r).2,congrArg Prod.fst hα,congrArg Prod.snd hα,ε,hε,?_⟩
  intro r hr
  have d:=hd r (by simpa using hr)
  exact ⟨d.fst,d.snd⟩

theorem interior_local_flow {t x:ℝ}(h:openChamber t x):
    ∃ T X:ℝ→ℝ, T 0=t ∧ X 0=x ∧ ∃ ε>0,∀ r∈Ioo (-ε) ε,
      openChamber (T r) (X r) ∧
      HasDerivAt T (flowT (T r) (X r)) r ∧ HasDerivAt X (flowX (T r) (X r)) r:=by
  obtain ⟨T,X,t0,x0,ε,hε,hd⟩:=BPS_local_solution ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have dt:ContinuousAt T 0:=(hd 0 ⟨by linarith,hε⟩).1.continuousAt
  have dx:ContinuousAt X 0:=(hd 0 ⟨by linarith,hε⟩).2.continuousAt
  have nt:ContinuousAt nullcline (T 0):=(nullcline_deriv (by rw [t0];linarith [h.1.2])).continuousAt
  have gap:ContinuousAt (fun r=>nullcline (T r)-X r) 0:=(nt.comp dt).sub dx
  have tt:Tendsto T (𝓝 0) (𝓝 t):=by simpa [t0] using dt.tendsto
  have xx:Tendsto X (𝓝 0) (𝓝 x):=by simpa [x0] using dx.tendsto
  have gg:Tendsto (fun r=>nullcline (T r)-X r) (𝓝 0) (𝓝 (nullcline t-x)):=by simpa [t0,x0] using gap.tendsto
  have ev:∀ᶠ r in 𝓝 (0:ℝ),openChamber (T r) (X r) ∧ r∈Ioo (-ε) ε:=by
    filter_upwards [tt.eventually (Ioo_mem_nhds h.1.1 h.1.2),xx.eventually (eventually_gt_nhds h.2.1),
      gg.eventually (eventually_gt_nhds (sub_pos.mpr h.2.2)),
      Ioo_mem_nhds (show -ε<0 by linarith) hε] with r a b c d
    exact ⟨⟨a,⟨b,sub_pos.mp c⟩⟩,d⟩
  obtain ⟨δ,hδ,hh⟩:=Metric.mem_nhds_iff.mp ev
  refine ⟨T,X,t0,x0,δ,hδ,fun r hr=>?_⟩
  have rb:r∈Metric.ball 0 δ:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact hr
  have e:=hh rb
  exact ⟨e.1,hd r e.2⟩

#print axioms interior_local_flow
#print axioms BPS_local_solution
end AdS4CFT3.MABJM
