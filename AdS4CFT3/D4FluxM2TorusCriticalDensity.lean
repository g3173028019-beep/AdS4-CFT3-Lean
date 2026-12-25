import AdS4CFT3.D4FluxM2TorusCosineChart
import AdS4CFT3.D4FluxM2TorusChargeRange

/-! # The nonzero limiting angular current at a collapsed toroidal meridian

As C approaches its minimum, both radii tend to log√(2w). The two-ended
mean-value formula puts its remaining curvature sample inside that same
shrinking window. Consequently the resolved angular density approaches
the constant 4√(w(1+2w)), uniformly across the open angular chart.
There is no endpoint-dominated extra current. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusCriticalDensity
open Real Filter Set
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusMovingWindow (Modulus shell left_bounds right_bounds)
open D4FluxM2TorusFoldIntegrability (pivot_inside)
open D4FluxM2TorusCosineChart (sample coord resolved mean_rep)
open D4FluxM2TorusCollapseCurvature (curvature)
open D4FluxM2TorusCanonicalDensities (jNum)
def bottom (w:ℝ):ℝ:=shape w (pivot w)
def limitDensity (w:ℝ):ℝ:=4*sqrt (w*(1+2*w))
theorem shoulders {ι:Type*} {L:Filter ι} {w:ℝ} (h:0<w) {c:ι→Modulus w}
    (hc:Tendsto (fun i=>(c i:ℝ)) L (nhds (bottom w))) :
    Tendsto (fun i=>(shell h (c i)).lo) L (nhds (pivot w)) ∧
    Tendsto (fun i=>(shell h (c i)).hi) L (nhds (pivot w)) := by
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro a p
      have s:=D4FluxM2TorusMeridian.strict_min h p.ne
      filter_upwards [(tendsto_order.mp hc).2 _ s] with i e
      exact ((left_bounds (b:=a) h (shell h (c i))).1 p).mpr e
    · exact fun b p=>Eventually.of_forall fun i=>(pivot_inside h (shell h (c i))).1.trans p
  · apply tendsto_order.mpr
    constructor
    · exact fun a p=>Eventually.of_forall fun i=>p.trans (pivot_inside h (shell h (c i))).2
    · intro b p
      have s:=D4FluxM2TorusMeridian.strict_min h p.ne'
      filter_upwards [(tendsto_order.mp hc).2 _ s] with i e
      exact ((right_bounds (a:=b) h (shell h (c i))).2 p).mpr e
theorem numeric {w:ℝ} (h:0<w):sample w (bottom w) (pivot w) (pivot w)=limitDensity w := by
  let r:=exp (pivot w)
  have radial:r^2=2*w:=(radial_square (pivot w)).symm.trans (exp_pivot h)
  have rpos:0<r:=exp_pos _
  have g:0<1+2*w:=by positivity
  have A:amplitude w (bottom w) (pivot w)=1:=by simp [amplitude,bottom]
  have N:2*jNum w (bottom w) (pivot w)=4*r:=by
    rw [jNum,A,one_pow,mul_one]
    change 2*(2*(w+1/2)*r^3/(w*(1+r^2)))=4*r
    rw [pow_succ r 2,radial];field_simp [h.ne',g.ne'];ring
  have V: -curvature w (bottom w) (pivot w)/2=2/(1+2*w):=by
    rw [bottom,D4FluxM2TorusCollapseCurvature.critical h];ring
  have e:0<2/(1+2*w):=by positivity
  rw [sample,N,V,limitDensity]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt e.le,mul_pow,radial,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp [g.ne']
theorem critical_cont {w:ℝ} (h:0<w) :
    ContinuousAt (fun p:ℝ×ℝ×ℝ=>sample w p.1 p.2.1 p.2.2)
      (bottom w,pivot w,pivot w) := by
  have cur:Continuous (fun p:ℝ×ℝ×ℝ=>curvature w p.1 p.2.2):=
    D4FluxM2TorusCollapseCurvature.curvature_cont h continuous_fst (continuous_snd.comp continuous_snd)
  have cg:Continuous (fun p:ℝ×ℝ×ℝ=>sqrt (-curvature w p.1 p.2.2/2)):=
    continuous_sqrt.comp (cur.neg.div_const 2)
  apply ((continuous_const.mul (D4FluxM2TorusSquareCharts.num_cont h continuous_fst
    (continuous_fst.comp continuous_snd))).continuousAt.div cg.continuousAt)
  change sqrt (-curvature w (shape w (pivot w)) (pivot w)/2)≠0
  rw [D4FluxM2TorusCollapseCurvature.critical h,show -(-4/(1+2*w))/2=2/(1+2*w) by ring];exact (sqrt_pos.mpr (by positivity)).ne'
private theorem trap {l u x p δ:ℝ} (L:dist l p<δ) (U:dist u p<δ) (X:x∈Icc l u):dist x p<δ := by
  rw [Real.dist_eq,abs_lt] at L U ⊢;constructor <;>linarith [X.1,X.2]
private theorem metric_cube (G:ℝ×ℝ×ℝ→ℝ) (a b:ℝ) (H:ContinuousAt G (a,b,b)) (ε:ℝ) (positive:0<ε) :
    ∃δ>0,∀x y z:ℝ,dist x a<δ→dist y b<δ→dist z b<δ→dist (G (x,y,z)) (G (a,b,b))<ε := by
  obtain ⟨δ,v,N⟩:=Metric.continuousAt_iff.mp H ε positive
  refine ⟨δ,v,?_⟩;intro x y z hx hy hz;apply N
  simp only [Prod.dist_eq,max_lt_iff]
  exact ⟨hx,hy,hz⟩
private theorem neighborhood {w:ℝ} (h:0<w) {ε:ℝ} (positive:0<ε) :
    ∃δ>0,∀C x ξ:ℝ,dist C (bottom w)<δ→dist x (pivot w)<δ→dist ξ (pivot w)<δ→
      dist (sample w C x ξ) (limitDensity w)<ε := by
  let G:ℝ×ℝ×ℝ→ℝ:=fun p=>sample w p.1 p.2.1 p.2.2
  have K:ContinuousAt G (bottom w,pivot w,pivot w):=critical_cont h
  obtain ⟨δ,pos,N⟩:=metric_cube G (bottom w) (pivot w) K ε positive
  refine ⟨δ,pos,?_⟩
  intro C x ξ hc hx hξ
  rw [←numeric h]
  exact N C x ξ hc hx hξ
private theorem band {w C δ ε:ℝ} (h:0<w) (W:D4FluxM2TorusTopology.Window w C)
    (x0:dist W.lo (pivot w)<δ) (x1:dist W.hi (pivot w)<δ)
    (test:∀x ξ:ℝ,dist x (pivot w)<δ→dist ξ (pivot w)<δ→dist (sample w C x ξ) (limitDensity w)<ε)
    {t:ℝ} (T:t∈Ioo 0 π):dist (resolved W t) (limitDensity w)<ε := by
  obtain ⟨ξ,I,re⟩:=mean_rep (t:=t) h W T
  obtain ⟨a,b⟩:=D4FluxM2TorusCosineChart.interior (t:=t) W T
  rw [re]
  exact test _ ξ (trap x0 x1 ⟨a.le,b.le⟩) (trap x0 x1 ⟨I.1.le,I.2.le⟩)
theorem uniform {ι:Type*} {L:Filter ι} {w:ℝ} (h:0<w) {c:ι→Modulus w}
    (hc:Tendsto (fun i=>(c i:ℝ)) L (nhds (bottom w))) {ε:ℝ} (positive:0<ε) :
    ∀ᶠ i in L,∀t∈Ioo 0 π,dist (resolved (shell h (c i)) t) (limitDensity w)<ε := by
  obtain ⟨δ,δpos,N⟩:=neighborhood h positive
  obtain ⟨left,right⟩:=shoulders (ι:=ι) (L:=L) (c:=c) h hc
  filter_upwards [Metric.tendsto_nhds.mp hc δ δpos,Metric.tendsto_nhds.mp left δ δpos,
    Metric.tendsto_nhds.mp right δ δpos] with i C A B
  exact fun t T=>band h (shell h (c i)) A B (fun x ξ=>N (c i) x ξ C) T
end AdS4CFT3.D4FluxM2TorusCriticalDensity
#print axioms AdS4CFT3.D4FluxM2TorusCriticalDensity.uniform
