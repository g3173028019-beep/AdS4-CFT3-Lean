import AdS4CFT3.BulkRobinWindow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Bulk coincident-resolvent trace and double-trace relative determinant
variation in each Euclidean momentum channel. No functional determinant
identity is postulated: the trace is an actual radial Lebesgue integral. -/
namespace AdS4CFT3.Scalar.BulkWindow
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def normDensity (s w z:ℝ):ℝ:=weight s z*(altProfile s w z)^2
def modeNorm (s w:ℝ):ℝ:=∫z in Ioi 0,normDensity s w z
def lambdaSlope (s w:ℝ):ℝ:=2*(Gamma (1-s)/Gamma s)*(s*w^(s-1))

theorem norm_integrable {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w):IntegrableOn (normDensity s w) (Ioi 0):=by
  let P:=altProfile s w
  have M:Measurable P:=(modeProfile_measurable s).comp (show Measurable (fun z:ℝ=>w*z^2) by fun_prop)
  have N:Measurable (fun z=>2*w*(weight s z*(P z)^2)):=by unfold weight;fun_prop
  have E:IntegrableOn (weightedDirichletDensity s w P) (Ioi 0):=(regular_radial_energy hs ht hw).1
  have H:IntegrableOn (fun z=>2*w*(weight s z*(P z)^2)) (Ioi 0):=by
    apply E.mono' N.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    have hA:0≤weight s z:=rpow_nonneg (show 0<z from hz).le _
    rw[norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hA (sq_nonneg _)))];unfold weightedDirichletDensity
    change 2*w*(weight s z*(P z)^2)≤weight s z*((deriv P z)^2+4*w*(P z)^2)/2
    nlinarith only [mul_nonneg hA (sq_nonneg (deriv P z))]
  apply (H.const_mul (2*w)⁻¹).congr
  filter_upwards with z;change (2*w)⁻¹*(2*w*(weight s z*(P z)^2))=weight s z*(P z)^2
  field_simp[hw.ne']

/-- The action of the *fixed* minimizing profile at w changes affinely under
a change of the bulk operator to a different momentum x. -/
theorem momentum_action_shift {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(x:ℝ):
    radialEnergyFinite s x (altProfile s w) ∧
    radialEnergy s x (altProfile s w)=dtnWeight s w/2+2*(x-w)*modeNorm s w :=by
  let P:=altProfile s w
  have E:=regular_radial_energy hs ht hw
  have N:=norm_integrable hs ht hw
  have eqF:weightedDirichletDensity s x P=fun z=>weightedDirichletDensity s w P z+2*(x-w)*normDensity s w z:=by
    funext z;unfold weightedDirichletDensity normDensity weight P;ring
  constructor
  · change IntegrableOn (weightedDirichletDensity s x P) (Ioi 0);rw[eqF];exact E.1.add (N.const_mul _)
  · change (∫z in Ioi 0,weightedDirichletDensity s x P z)=_;rw[eqF,integral_add E.1 (N.const_mul _),integral_const_mul];change radialEnergy s w P+2*(x-w)*modeNorm s w=_;rw[E.2]

private theorem lD (s:ℝ){w:ℝ}(hw:0<w):HasDerivAt (dtnWeight s) (lambdaSlope s w) w:=
  (Real.hasDerivAt_rpow_const (p:=s) (Or.inl hw.ne')).const_mul _

/-- Continuum Feynman–Hellmann theorem for the nonnormalizable unit-source
bulk mode in its *finite* z^(1−2s) norm. Follow from variational stationarity,
without differentiating an unevaluated improper integral under the sign. -/
theorem holographic_mode_norm {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w):4*modeNorm s w=lambdaSlope s w :=by
  let N:=modeNorm s w
  let V:=fun x:ℝ=>2*(x-w)*N-dtnWeight s x/2
  have min:IsLocalMin V w:=by
    change ∀ᶠ x in 𝓝 w,V w≤V x
    filter_upwards [lt_mem_nhds hw] with x hx
    obtain ⟨hi,he⟩:=momentum_action_shift hs ht hw x
    have H:=(radial_Dirichlet_principle hs ht hx (fun z hz=>(altProfile_derivative hs ht hw hz).differentiableAt) (altProfile_rightContinuous hs hw) hi).1
    rw[altProfile_at_zero hs,one_pow,one_mul,he] at H;dsimp[V,N];linarith
  have D:=(((((hasDerivAt_id w).sub_const w).const_mul 2).mul_const N).sub ((lD s hw).div_const 2))
  have H:=min.hasDerivAt_eq_zero D;change _=lambdaSlope s w;dsimp[N] at H;linarith

/-- Per-momentum AdS resolvent insertion. In original fields the measure
z⁻⁴, momentum variation z² and field factors z^(3−2s) give exactly this weight. -/
def diagonal (s w f g z:ℝ):ℝ:=weight s z*(robin s w f z z-robin s w g z z)
def bulkTrace (s f g w:ℝ):ℝ:=∫z in Ioi 0,diagonal s w f g z
def logRatio (s f g w:ℝ):ℝ:=log (dtnWeight s w+f)-log (dtnWeight s w+g)

private theorem diag_eq (s w f g z:ℝ):diagonal s w f g z=((dtnWeight s w+f)⁻¹-(dtnWeight s w+g)⁻¹)*normDensity s w z:=by
  unfold diagonal robin normDensity;rw[krein_formula s w (dtnWeight s w+f)⁻¹ z z,krein_formula s w (dtnWeight s w+g)⁻¹ z z];ring

theorem trace_formula {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(f g:ℝ):
    IntegrableOn (diagonal s w f g) (Ioi 0) ∧
    4*bulkTrace s f g w=lambdaSlope s w*((dtnWeight s w+f)⁻¹-(dtnWeight s w+g)⁻¹) :=by
  have H:=holographic_mode_norm hs ht hw
  refine ⟨?_,?_⟩
  · have he:diagonal s w f g=fun z=>((dtnWeight s w+f)⁻¹-(dtnWeight s w+g)⁻¹)*normDensity s w z:=funext fun z=>diag_eq ..
    rw[he];exact (norm_integrable hs ht hw).const_mul _
  · unfold bulkTrace;simp_rw[diag_eq];rw[integral_const_mul,←H];unfold modeNorm;ring

/-- The true radial trace, not a formal symbol, is the logarithmic variation
of the boundary ratio. The assumptions explicitly exclude both Robin poles. -/
theorem relative_determinant_variation {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(f g:ℝ)(hf:dtnWeight s w+f≠0)(hg:dtnWeight s w+g≠0):
    HasDerivAt (logRatio s f g) (4*bulkTrace s f g w) w:=by
  have D:=(((lD s hw).add_const f).log hf).sub (((lD s hw).add_const g).log hg)
  apply D.congr_deriv;rw[(trace_formula hs ht hw f g).2];ring

/-- Integrating over momentum squared returns the finite relative determinant
change between two reference momenta. This is modewise, *not* an already
renormalized determinant integrated over the full boundary momentum space. -/
theorem relative_determinant_interval {s l u:ℝ}(hs:0<s)(ht:s<1)(hl:0<l)(hu:l≤u)(f g:ℝ)(hf:0≤f)(hg:0≤g):
    (∫x in l..u,4*bulkTrace s f g x)=logRatio s f g u-logRatio s f g l:=by
  let S:=uIcc l u
  have sx {x:ℝ}(hx:x∈S):0<x:=by change x∈uIcc l u at hx;rw[uIcc_of_le hu] at hx;exact hl.trans_le hx.1
  have hF {x:ℝ}(hx:x∈S):0<dtnWeight s x+f:=add_pos_of_pos_of_nonneg (dtnWeight_pos hs ht (sx hx)) hf
  have hG {x:ℝ}(hx:x∈S):0<dtnWeight s x+g:=add_pos_of_pos_of_nonneg (dtnWeight_pos hs ht (sx hx)) hg
  have clambda:ContinuousOn (dtnWeight s) S:=fun x hx=>(lD s (sx hx)).continuousAt.continuousWithinAt
  have cL:ContinuousOn (lambdaSlope s) S:=fun x hx=>((continuousAt_const.mul (continuousAt_const.mul (continuousAt_rpow_const x (s-1) (Or.inl (sx hx).ne'))))).continuousWithinAt
  have C:ContinuousOn (fun x=>4*bulkTrace s f g x) S:=by
    apply (cL.mul (((clambda.add continuousOn_const).inv₀ (fun x hx=>(hF hx).ne')).sub ((clambda.add continuousOn_const).inv₀ (fun x hx=>(hG hx).ne')))).congr
    exact fun x hx=>(trace_formula hs ht (sx hx) f g).2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>relative_determinant_variation hs ht (sx hx) f g (hF hx).ne' (hG hx).ne') C.intervalIntegrable

#print axioms holographic_mode_norm
#print axioms relative_determinant_variation
#print axioms relative_determinant_interval
end
end AdS4CFT3.Scalar.BulkWindow
