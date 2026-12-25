import AdS4CFT3.HorizonSoundOperator
import Mathlib.Topology.MetricSpace.Contracting
/-! # Unique normalized ingoing Volterra solution and genuine frequency continuity -/
noncomputable section
open Filter Set
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hor.SoundK
def phi(s:ℝ)(hs:1≤s)(Y:X):X:=1-op s hs Y
lemma contraction{s:ℝ}(hs:1≤s):ContractingWith (1/2:ℝ≥0) (phi s hs):=by
  refine ⟨by norm_num,?_⟩
  apply LipschitzWith.of_dist_le_mul;intro Y Z
  have d:phi s hs Y-phi s hs Z= -(op s hs (Y-Z)):=by
    ext u;change 1 - V s Y u - (1 - V s Z u) = - V s (Y-Z) u
    rw [subV s hs Y Z u.property];ring
  rw [dist_eq_norm,dist_eq_norm,d,norm_neg];exact normV s hs (Y-Z)
def mode(s:ℝ):X:=if h:1≤s then (contraction h).fixedPoint (phi s h) else 1
lemma fixed{s:ℝ}(hs:1≤s):phi s hs (mode s)=mode s:=by
 rw [mode,dif_pos hs];exact (contraction hs).fixedPoint_isFixedPt
lemma only{s:ℝ}(hs:1≤s)(Y:X)(h:phi s hs Y=Y):Y=mode s:=by
 rw [mode,dif_pos hs];exact (contraction hs).fixedPoint_unique h
def y(s u:ℝ):=1-V s (mode s) u
lemma radial{s:ℝ}(hs:1≤s)(u:DC.Dom):mode s u=y s u:=congrArg (fun Z:X=>Z u) (fixed hs).symm
lemma y1(s:ℝ):y s 1=1:=by simp[y,V,base,tail]
lemma change_norm{s t:ℝ}(hs:1≤s)(ht:1≤t):‖mode s-mode t‖≤‖s-t‖*‖mode t‖:=by
  have d:mode t-phi s hs (mode t)=op s hs (mode t)-op t ht (mode t):=by
    nth_rw 1 [←fixed ht];unfold phi;abel
  have g:dist (mode t) (phi s hs (mode t))≤(1/2)*‖s-t‖*‖mode t‖:=by rw [dist_eq_norm,d];exact vary hs ht _
  have b:dist (mode t) (mode s)≤dist (mode t) (phi s hs (mode t))/(1-(1/2:ℝ)):=by
    change dist (mode t) (mode s)≤dist (mode t) (phi s hs (mode t))/(1-((1/2:ℝ≥0):ℝ))
    rw [show mode s=(contraction hs).fixedPoint (phi s hs) by simpa only [mode,dif_pos hs] ]
    exact (contraction hs).dist_fixedPoint_le (mode t)
  rw [←dist_eq_norm,dist_comm];norm_num at b;linarith
lemma mode_cont{t:ℝ}(ht:1<t):ContinuousAt mode t:=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) ?_
    (show Tendsto (fun s:ℝ=>‖s-t‖*‖mode t‖) (𝓝 t) (𝓝 0) by
      simpa using (((continuous_id.sub (continuous_const (y:=t))).norm.continuousAt (x:=t)).tendsto.mul_const ‖mode t‖))
  filter_upwards [lt_mem_nhds ht] with s hs using change_norm hs.le ht.le
lemma radial_cont(s:ℝ)(hs:1≤s):ContinuousOn (y s) (Icc (0:ℝ) 1):=by
  unfold y;apply continuousOn_const.sub;exact continuousOn_iff_continuous_restrict.mpr (VC hs _)
lemma boundary_cont{t:ℝ}(ht:1<t):ContinuousAt (fun s=>y s 0) t:=by
  let z:DC.Dom:=⟨0,by norm_num⟩
  have h:ContinuousAt (fun s:ℝ=>mode s z) t:=(continuous_eval_const z).continuousAt.comp (mode_cont ht)
  apply h.congr_of_eventuallyEq;filter_upwards [lt_mem_nhds ht] with s hs
  exact (radial hs.le z).symm
end AdS4CFT3.Planar.Hor.SoundK
