import AdS4CFT3.StripThermalIR
/-! At large widths, the thermal mutual-information critical separation
approaches a fixed finite positive distance. Its defining equation
uses the actual subleading thermal RT constant, rather than a fitted
large-strip expansion. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set Filter MeasureTheory
open scoped Topology

def criticalGap (a b:ℝ):ℝ :=
  if ha:0<a then if hb:0<b then Classical.choose (unique_transition ha hb).exists else 0 else 0
theorem critical_spec {a b:ℝ}(ha:0<a)(hb:0<b):
    0<criticalGap a b ∧ connected a b (criticalGap a b)=disconnected a b:=by
  unfold criticalGap
  rw [dif_pos ha,dif_pos hb]
  exact Classical.choose_spec (unique_transition ha hb).exists

def asymptoticEquation (d:ℝ):ℝ:=finiteEntropy d+d
theorem asymptotic_strict {x y:ℝ}(hx:0<x)(hy:0<y)(h:x<y):
    asymptoticEquation x<asymptoticEquation y:=by
  have l:=entropy_strict hx hy h
  unfold asymptoticEquation;linarith

theorem asymptotic_root : ∃! d:ℝ,0<d ∧ asymptoticEquation d=thermalConstant:=by
  have ev:=entropy_small.eventually (eventually_le_atBot (thermalConstant-2))
  have e:∀ᶠ d:ℝ in 𝓝[>]0,0<d ∧ d<1 ∧ asymptoticEquation d<thermalConstant:=by
    filter_upwards [ev,self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with d hd d0 d1
    exact ⟨d0,d1,by unfold asymptoticEquation;linarith⟩
  obtain ⟨lo,lo0,lo1,loH⟩:=e.exists
  have L:=entropy_large.eventually (eventually_ge_atTop (thermalConstant+1))
  have E:∀ᶠ d:ℝ in atTop,1<d ∧ thermalConstant<asymptoticEquation d:=by
    filter_upwards [L,eventually_gt_atTop (1:ℝ)] with d hd d1
    exact ⟨d1,by unfold asymptoticEquation;linarith⟩
  obtain ⟨hi,hi1,hiH⟩:=E.exists
  have h:lo≤hi:=by linarith
  have c:ContinuousOn asymptoticEquation (Icc lo hi):=
    ((entropy_continuous.add continuous_id.continuousOn).mono (fun x hx=>lo0.trans_le hx.1))
  obtain ⟨d,hd,eq⟩:=intermediate_value_Icc h c (show thermalConstant∈Icc (asymptoticEquation lo) (asymptoticEquation hi) from ⟨loH.le,hiH.le⟩)
  have dp:0<d:=lo0.trans_le hd.1
  refine ⟨d,⟨dp,eq⟩,?_⟩
  intro t ht
  rcases lt_trichotomy t d with l|e|g
  · have H:=asymptotic_strict ht.1 dp l;rw [ht.2,eq] at H;exact (lt_irrefl _ H).elim
  · exact e
  · have H:=asymptotic_strict dp ht.1 g;rw [ht.2,eq] at H;exact (lt_irrefl _ H).elim

noncomputable def limitGap:ℝ:=Classical.choose asymptotic_root.exists
theorem limitGap_spec:0<limitGap ∧ asymptoticEquation limitGap=thermalConstant:=
  Classical.choose_spec asymptotic_root.exists

theorem asymptotic_gap_difference {α:Type*}{l:Filter α}{a b:α→ℝ}
    (ha:Tendsto a l atTop)(hb:Tendsto b l atTop)(d:ℝ):
    Tendsto (fun x=>disconnected (a x) (b x)-connected (a x) (b x) d)
      l (𝓝 (thermalConstant-asymptoticEquation d)):=by
  have hab:Tendsto (fun x=>a x+b x+d) l atTop:=by
    apply tendsto_atTop.2;intro M
    filter_upwards [ha.eventually (eventually_ge_atTop M),hb.eventually (eventually_ge_atTop (-d))] with x h1 h2
    linarith
  have H:=((boundary_ir.comp ha).add (boundary_ir.comp hb)).sub (boundary_ir.comp hab)
  have h:=H.sub_const (asymptoticEquation d)
  have eq:thermalConstant+thermalConstant-thermalConstant-asymptoticEquation d=thermalConstant-asymptoticEquation d:=by ring
  rw [eq] at h
  apply h.congr'
  exact Eventually.of_forall (fun x=>by
    change finiteEntropy (a x)-a x+(finiteEntropy (b x)-b x)-
      (finiteEntropy (a x+b x+d)-(a x+b x+d))-asymptoticEquation d=_
    unfold disconnected connected asymptoticEquation;ring)

theorem wide_gap_limit {α:Type*}{l:Filter α}{a b:α→ℝ}
    (ha:Tendsto a l atTop)(hb:Tendsto b l atTop):
    Tendsto (fun x=>criticalGap (a x) (b x)) l (𝓝 limitGap):=by
  have ha0:=ha.eventually (eventually_gt_atTop (0:ℝ))
  have hb0:=hb.eventually (eventually_gt_atTop (0:ℝ))
  have hL:=limitGap_spec
  apply tendsto_order.mpr
  constructor
  · intro c hc
    by_cases cp:0<c
    · have h:=asymptotic_strict cp hL.1 hc
      rw [hL.2] at h
      have H:0<thermalConstant-asymptoticEquation c:=sub_pos.mpr h
      have ev:∀ᶠ x in l,0<disconnected (a x) (b x)-connected (a x) (b x) c:=
        (asymptotic_gap_difference ha hb c).eventually (eventually_gt_nhds H)
      filter_upwards [ha0,hb0,ev] with x hax hbx hx
      have hp:=critical_spec hax hbx
      have s:connected (a x) (b x) c<connected (a x) (b x) (criticalGap (a x) (b x)):=by rw [hp.2];linarith
      by_contra! k
      rcases eq_or_lt_of_le k with e|e
      · rw [e] at s;exact (lt_irrefl _ s).elim
      · exact (not_lt_of_gt (connected_mono hax hbx hp.1 cp e)) s
    · filter_upwards [ha0,hb0] with x hax hbx
      exact (not_lt.mp cp).trans_lt (critical_spec hax hbx).1
  · intro c hc
    have cp:=hL.1.trans hc
    have h:=asymptotic_strict hL.1 cp hc
    rw [hL.2] at h
    have H:thermalConstant-asymptoticEquation c<0:=sub_neg.mpr h
    have ev:∀ᶠ x in l,disconnected (a x) (b x)-connected (a x) (b x) c<0:=
      (asymptotic_gap_difference ha hb c).eventually (eventually_lt_nhds H)
    filter_upwards [ha0,hb0,ev] with x hax hbx hx
    have hp:=critical_spec hax hbx
    have s:connected (a x) (b x) (criticalGap (a x) (b x))<connected (a x) (b x) c:=by rw [hp.2];linarith
    by_contra! k
    rcases eq_or_lt_of_le k with e|e
    · rw [e] at s;exact (lt_irrefl _ s).elim
    · exact (not_lt_of_gt (connected_mono hax hbx cp hp.1 e)) s

#print axioms asymptotic_root
#print axioms wide_gap_limit
end AdS4CFT3.StripThermal
