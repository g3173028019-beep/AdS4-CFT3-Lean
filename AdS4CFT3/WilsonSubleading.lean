import AdS4CFT3.WilsonEnsemble
import AdS4CFT3.WilsonFluctuation
/-! # An ensemble-dependent nonzero canonical Wilson correction
At fixed k>2 the coefficient is −π(k²+32)/(24√2 k√k).
It does not equal the two-loop correction of the supersymmetric M2 in its
grand-canonical ensemble. The exact inverse Laplace map in WilsonEnsemble
already generates this coefficient from a single exponential insertion.
Nonperturbative completions require correspondingly stronger accuracy than
the leading-order relative→1 interface in WilsonMatching. -/
noncomputable section
namespace AdS4CFT3.Wilson
open Filter
open scoped Topology
theorem SqrtJet.congr {f g:ℝ→ℝ}{A:ℝ}(hf:SqrtJet f A)(H:f=ᶠ[atTop]g):SqrtJet g A:=
  ⟨hf.1.congr' H,hf.2.congr' (by filter_upwards [H] with x hx;rw [hx])⟩
theorem airy_jet {c:ℝ}(hc:0<c)(a b:ℝ):
    SqrtJet (fun x=>(airy (c*(x-b))/airy (c*(x-a)))/Real.exp (c*Real.sqrt c*(b-a)*Real.sqrt x))
      (c*Real.sqrt c*(-(b-a)*(a+b)/4)) := by
  let g:=fun x:ℝ=>c*Real.sqrt c*((2/3:ℝ)*(scale3 (x-a)-scale3 (x-b))-(b-a)*Real.sqrt x)
  have hg0:Tendsto g atTop (𝓝 0):=by
    simpa [g] using (exponent_remainder a b).const_mul (c*Real.sqrt c)
  have hg1:Tendsto (fun x=>Real.sqrt x*g x) atTop (𝓝 (c*Real.sqrt c*(-(b-a)*(a+b)/4))):=by
    apply ((exponent_jet a b).const_mul (c*Real.sqrt c)).congr;intro x;dsimp [g];ring
  have jR: SqrtJet (fun x=>airyFluct (c*(x-b))/airyFluct (c*(x-a))) 0 := by
    have j:=(fluct_jet hc b).div (fluct_jet hc a);rw [sub_zero] at j
    apply j.congr;apply Filter.Eventually.of_forall;intro x
    simp [div_div_div_cancel_right₀,show Real.sqrt Real.pi≠0 by positivity]
  have j:=((SqrtJet.exp hg0 hg1).mul (fourth_jet a b)).mul jR
  simp only [add_zero] at j;apply j.congr
  filter_upwards [eventually_gt_atTop a,eventually_gt_atTop b] with x ha hb
  exact airy_ratio_factors hc ha hb
def canonicalCoeff (k:ℝ):ℝ:= -Real.pi*(k^2+32)/(24*Real.sqrt 2*k*Real.sqrt k)
theorem canonical_coeff {k:ℝ}(hk:0<k):
    airyScale k*Real.sqrt (airyScale k)*(-windingShift k*(baseShift k+(baseShift k+windingShift k))/4)=
      canonicalCoeff k:=by
  rw [show airyScale k*Real.sqrt (airyScale k)*(-windingShift k*(baseShift k+(baseShift k+windingShift k))/4)=
    -(airyScale k*Real.sqrt (airyScale k)*windingShift k)*(baseShift k+(baseShift k+windingShift k))/4 by ring,airy_slope hk]
  unfold baseShift windingShift canonicalCoeff
  rw [Real.sqrt_div (by norm_num:(0:ℝ)≤2)]
  have hs:Real.sqrt (2:ℝ)^2=2:=Real.sq_sqrt (by norm_num)
  field_simp [hk.ne',show Real.sqrt k≠0 by positivity,show Real.sqrt (2:ℝ)≠0 by positivity]
  nlinarith only [hs,congrArg (fun u:ℝ=>Real.pi*k^2*u) hs,congrArg (fun u:ℝ=>Real.pi*u) hs]
def normalizedCanonical (k n:ℝ):ℝ:=pertWilson k n/
  (loopFactor k*Real.exp (Real.pi*Real.sqrt (2/k)*Real.sqrt n))
theorem canonical_first_correction {k:ℝ}(hk:2<k):SqrtJet (normalizedCanonical k) (canonicalCoeff k):=by
  have hk0:0<k:=by linarith
  have hc:0<airyScale k:=Real.rpow_pos_of_pos (by positivity) _
  have h:=airy_jet hc (baseShift k) (baseShift k+windingShift k)
  rw [add_sub_cancel_left,canonical_coeff hk0,airy_slope hk0] at h
  apply h.congr;apply Filter.Eventually.of_forall;intro x
  unfold normalizedCanonical pertWilson;field_simp [(loop_positive hk).ne'] <;> ring
/-- The *canonical ratio of grand-contour integrals*, not only the named Airy
function, has this nonzero first correction even though its grand insertion
is exactly p exp(δ μ). -/
theorem grand_to_canonical_correction {k:ℝ}(hk:2<k)(A:ℝ):
    Tendsto (fun n:ℝ=>Real.sqrt n*
      ((canonical (airyScale k) n (fun μ=>cubicGrand (airyScale k) A (baseShift k) μ*
          grandInsertion (loopFactor k) (windingShift k) μ)/
        canonical (airyScale k) n (cubicGrand (airyScale k) A (baseShift k)))/
        (loopFactor k*Real.exp (Real.pi*Real.sqrt (2/k)*Real.sqrt n))-1)) atTop (𝓝 (canonicalCoeff k)):=by
  apply (canonical_first_correction hk).2.congr'
  filter_upwards [eventually_gt_atTop (baseShift k+windingShift k)] with n hn
  rw [canonical_wilson hk A n hn];rfl
theorem canonical_coeff_negative {k:ℝ}(hk:0<k):canonicalCoeff k<0:=by unfold canonicalCoeff;apply div_neg_of_neg_of_pos <;> first | positivity | apply mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos);positivity
#print axioms airy_jet
#print axioms canonical_first_correction
#print axioms grand_to_canonical_correction
end AdS4CFT3.Wilson
