import AdS4CFT3.TwistedFlavorJointTools
import AdS4CFT3.TwistedFlavorEscape
import AdS4CFT3.TwistedFlavorPhysicalLaw
/-! # Genuine joint real/imaginary Cartan distribution for arbitrary flavors
On the original isolated finite Bethe vacua, the scaled common radial
coordinate and the actual relative gauge holonomy converge jointly to the
BHZ graph, including the positive-mass saturated angular tails. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate Baryonic RadialBethe Physical
open scoped Topology
theorem genuine_marked_law {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N)){F:ℝ×ℝ→ℝ}(hc:Continuous F){B:ℝ}(bd:∀z,|F z|≤B):
    let D:=sortedD p η
    Tendsto (fun N=>(∑i,F (position (w N) i,voltage η (w N) i))/(N:ℝ)) atTop
      (𝓝 (∫t:ℝ,F (t,phaseLevel D k t)*rhoLevel D k t)):=by
  intro D;let R:=chartRadius D k;let G:=fun t=>F (t,phaseLevel D k t)
  have H:D.positive:=sorted_pos h;have ho:D.ordered:=sorted_order p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  have bp:0≤B:=(abs_nonneg _).trans (bd (0,0));have rp:0<R:=chart_pos D k
  have ab:-R≤R:=by linarith
  have cg:Continuous G:=hc.comp (continuous_id.prodMk (voltage_cont H ho))
  have base:=genuine_radial_law hk h w S cg (fun t=>bd (t,phaseLevel D k t))
  let Box:=Set.Icc (-R) R ×ˢ Set.Icc (-D.c) D.a
  have cx:IsCompact Box:=isCompact_Icc.prod isCompact_Icc
  apply Metric.tendsto_nhds.mpr;intro ε ep
  have en:0<ε/4:=by linarith
  obtain ⟨δ,dp,modu⟩:=Metric.uniformContinuousOn_iff.mp (cx.uniformContinuousOn_of_continuous hc.continuousOn) (ε/4) en
  let O:=fun N=>outsideSet (w N) R;let U:=fun N=>offProfile D k η (-R) R δ (w N)
  have TO:Tendsto (fun N=>((O N).card:ℝ)/(N:ℝ)) atTop (𝓝 0):=outside_vanish hk h w S
  have TU:Tendsto (fun N=>((U N).card:ℝ)/(N:ℝ)) atTop (𝓝 0):=true_voltage_in_measure hk h w S ab dp
  have t:Tendsto (fun N=>(2*B)*(((O N).card:ℝ)/(N:ℝ)+((U N).card:ℝ)/(N:ℝ))) atTop (𝓝 0):=by simpa using (TO.add TU).const_mul (2*B)
  filter_upwards [eventually_gt_atTop (0:ℕ),t.eventually_lt_const en,Metric.tendsto_nhds.mp base (ε/4) en] with N hn nerr berr
  let x:=position (w N);let v:=voltage η (w N);let g:=fun i=>F (x i,v i);let u:=fun i=>G (x i)
  have cap(i:Fin N):|g i-u i|≤2*B:=by
    have a:=bd (x i,v i);have b:=bd (x i,phaseLevel D k (x i))
    exact (abs_sub ..).trans (by dsimp only [g,u,G];linarith)
  have small(i:Fin N)(iO:i∉O N)(iU:i∉U N):|g i-u i|≤ε/4:=by
    have xt:x i∈Set.Icc (-R) R:=by by_contra no;exact iO (mem_filter.mpr ⟨mem_univ _,no⟩)
    have close:|v i-phaseLevel D k (x i)|<δ:=lt_of_not_ge (fun far=>iU (mem_filter.mpr ⟨mem_univ _,xt,far⟩))
    have vt:v i∈Set.Icc (-D.c) D.a:=voltage_inside (S N) i
    have pt:phaseLevel D k (x i)∈Set.Icc (-D.c) D.a:=(level_point H kp (x i)).angle
    have d:dist (x i,v i) (x i,phaseLevel D k (x i))<δ:=by
      rw [Prod.dist_eq];change max (dist (x i) (x i)) (dist (v i) (phaseLevel D k (x i)))<δ
      rw [dist_self,Real.dist_eq,max_eq_right (abs_nonneg (v i-phaseLevel D k (x i)))];exact close
    exact (modu (x i,v i) ⟨xt,vt⟩ (x i,phaseLevel D k (x i)) ⟨xt,pt⟩ d).le
  have cmp:=rare_error hn g u (O N) (U N) en.le (show 0≤2*B by linarith) cap small
  rw [Real.dist_eq] at berr ⊢
  change |(∑i,u i)/(N:ℝ)-average D k G|<ε/4 at berr
  change |(∑i,g i)/(N:ℝ)-average D k G|<ε
  exact (abs_sub_le _ ((∑i,u i)/(N:ℝ)) _).trans_lt (by linarith only [cmp,berr,nerr,ep])
theorem full_simplex_joint_law (k:ℕ)(hk:0<k)(F:Fin 4→ℝ)(pos:∀i,0<F i)(total:∑i,F i=2*Real.pi):
    let p:=physicalRegion F pos total;let η:=physicalMean F;let D:=sortedD p η
    ∃z:∀N,Point N,(∀N,fullActive k p η (z N) ∧ ∀u,fourRows k 1 (physicalY F) (hol (z N)) u=1) ∧
      ∀(f:ℝ×ℝ→ℝ),Continuous f→(∃B:ℝ,∀x,|f x|≤B)→
        Tendsto (fun N=>(∑i,f ((gaugeU (z N) (low i)).im/Real.sqrt N,(gaugeU (z N) (high i)).re-(gaugeU (z N) (low i)).re))/(N:ℝ)) atTop
          (𝓝 (∫t:ℝ,f (t,phaseLevel D k t)*rhoLevel D k t)):=by
  intro p η D;obtain ⟨h,pe⟩:=physical_relabel F pos total;have h':Independent.allowed p η:=h
  obtain ⟨z,A,_⟩:=full_simplex_radial_law k hk F pos total
  refine ⟨z,A,?_⟩
  let w:=fun N=>chosen N hk p η
  have S(N:ℕ):Baryonic.State p (levelTime k hk) η (w N):=chosen_state N hk h'
  have eq(N:ℕ):z N=physicalPoint k η (w N):=fullInj p (by exact_mod_cast hk.ne':(k:ℝ)≠0) η (A N).1.1 (physical_window k (S N)) (funext fun i=>((A N).1.2.1 i).trans (logPhysical hk (S N) i).symm)
  intro f hf ⟨B,bd⟩;simp_rw [eq,←radius_observable,physical_voltage (S _)];exact genuine_marked_law hk h' w S hf bd
#print axioms genuine_marked_law
#print axioms full_simplex_joint_law
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
