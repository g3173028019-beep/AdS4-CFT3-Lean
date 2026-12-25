import AdS4CFT3.RenyiDisplacement
import Mathlib.Analysis.Calculus.DerivativeTest
/-! # Maximum principle and forced Riccati equation for non-BPS shape modes
No positivity, asymptotic derivative, or displacement data are imposed on
the Dirichlet mode. This part applies to the real Euclidean RN family
whenever the designated bolt bounds a positive exterior. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.General
open Filter Real Set
open scoped Topology
def flux(M Q:ℝ)(y:ℝ→ℝ)(r:ℝ):=r^2*f M Q r*deriv y r
def defect(M Q:ℝ)(y:ℝ→ℝ)(r:ℝ):=flux M Q y r-(r+M)*y r
structure Dirichlet (H M Q:ℝ)(y:ℝ→ℝ):Prop where
  d:∀r,H<r→DifferentiableAt ℝ y r
  eqn:∀r,H<r→HasDerivAt (flux M Q y) (r^2/f M Q r*y r) r
  ir:Tendsto y (𝓝[>] H) (𝓝 0)
  uv:Tendsto y atTop (𝓝 1)
lemma defectD {H M Q r:ℝ}{y:ℝ→ℝ}(m:Dirichlet H M Q y)(hr:H<r)(hp:0<r)(hf:0<f M Q r):
    HasDerivAt (defect M Q y) ((Q^2-M^2)*y r/(r^2*f M Q r)-W M r/f M Q r*defect M Q y r) r:=by
  apply ((m.eqn r hr).fun_sub (((hasDerivAt_id' r).add_const M).fun_mul (m.d r hr).hasDerivAt)).congr_deriv
  unfold defect flux W
  have id:=Shape.rigidity (M:=M) (Q:=Q) hp
  unfold W at id;field_simp [hp.ne',hf.ne'] at id ⊢
  linear_combination (norm:=ring) -(y r)*id
lemma critical {H M Q r:ℝ}{y:ℝ→ℝ}(m:Dirichlet H M Q y)(hr:H<r)(hp:0<r)(hf:0<f M Q r)
    (z:deriv y r=0):HasDerivAt (deriv y) (y r/(f M Q r)^2) r:=by
  have den:=((hasDerivAt_id' r).fun_pow 2).fun_mul (f_deriv M Q hp.ne')
  have k:=(m.eqn r hr).fun_div den (mul_ne_zero (pow_ne_zero 2 hp.ne') hf.ne')
  apply (k.congr_of_eventuallyEq ?_).congr_deriv
  · unfold flux;rw [z];field_simp [hp.ne',hf.ne'] <;> ring
  · filter_upwards [eventually_ne_nhds hp.ne',((f_deriv M Q hp.ne').continuousAt.eventually_ne hf.ne')] with s hs hF
    unfold flux;field_simp [hs,hF]
theorem nonnegative {H M Q r:ℝ}{y:ℝ→ℝ}(hH:0<H)(ex:∀s,H<s→0<f M Q s)
    (m:Dirichlet H M Q y)(hr:H<r):0≤y r:=by
  by_contra! bad
  obtain ⟨a,ha,har,ay⟩:∃a,H<a ∧ a<r ∧ y r<y a:=by
    have e:∀ᶠ a in 𝓝[>] H,H<a ∧ a<r ∧ y r<y a:=by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr),m.ir (Ioi_mem_nhds bad)] with a ha h1 v using ⟨ha,h1,v⟩
    exact e.exists
  obtain ⟨b,hrb,byb⟩:∃b,r<b ∧ y r<y b:=by
    have e:∀ᶠ b in atTop,r<b ∧ y r<y b:=(eventually_gt_atTop r).and (m.uv (Ioi_mem_nhds (bad.trans zero_lt_one)))
    exact e.exists
  have atR:r∈Icc a b:=⟨har.le,hrb.le⟩
  have c:ContinuousOn y (Icc a b):=fun x hx=>(m.d x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmin⟩:=isCompact_Icc.exists_isMinOn ⟨r,atR⟩ c
  have low:y x≤y r:=hmin atR
  have left:a<x:=lt_of_le_of_ne hx.1 (by rintro rfl;linarith)
  have right:x<b:=lt_of_le_of_ne hx.2 (by rintro rfl;linarith)
  have min:IsLocalMin y x:=hmin.isLocalMin (Icc_mem_nhds left right)
  have z:=min.deriv_eq_zero
  have ext:=ha.trans left
  have H:=critical m ext (hH.trans ext) (ex x ext) z
  have neg:deriv (deriv y) x<0:=by rw [H.deriv];exact div_neg_of_neg_of_pos (low.trans_lt bad) (sq_pos_of_pos (ex x ext))
  have mx:=isLocalMax_of_deriv_deriv_neg neg z (m.d x ext).continuousAt
  have localConst:y=ᶠ[𝓝 x] (fun _=>y x):=by filter_upwards [min,mx] with t l u using le_antisymm u l
  have flat:=localConst.deriv.deriv_eq;simp only [deriv_const'] at flat
  exact (ne_of_lt neg) (by simpa using flat)
end AdS4CFT3.Renyi.Shape.General
