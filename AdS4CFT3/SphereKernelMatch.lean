import AdS4CFT3.SphereDoubleTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Independent boundary computation: actual Funk--Hecke angular integral of
the Δ=1 chordal covariance on round S³. Not inferred from the bulk DtN. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- S³ = SU(2) has normalized zonal measure (2/π)sin²θ dθ, character
sin((ℓ+1)θ)/sin θ and irrep dimension ℓ+1. The kernel at Δ=1 is the inverse
squared chordal distance 1/[2(1−cos θ)]. All constants are included. -/
def chord (t:ℝ):ℝ:=1/(2*(1-cos t))
def angularNumerator (l:ℕ)(t:ℝ):ℝ:=sin t*sin (((l:ℝ)+1)*t)/(1-cos t)
def angularCov (l:ℕ):ℝ:=2/(π*((l:ℝ)+1))*∫t in 0..π,sin t*sin (((l:ℝ)+1)*t)*chord t
def cosPoly:ℕ→ℝ→ℝ
  | 0,t=>1+cos t
  | n+1,t=>cosPoly n t+cos (((n:ℝ)+2)*t)+cos (((n:ℝ)+1)*t)
theorem polyC (l:ℕ):Continuous (cosPoly l):=by induction l with
  | zero=>exact continuous_const.add continuous_cos
  | succ n h=>exact (h.add (continuous_cos.comp (continuous_const.mul continuous_id))).add (continuous_cos.comp (continuous_const.mul continuous_id))

theorem angular_eq {t:ℝ}(ht:0<t)(hp:t≤π)(l:ℕ):angularNumerator l t=cosPoly l t:=by
  have C:cos t<1:=by simpa using cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by norm_num) hp ht
  have D:1-cos t≠0:=sub_ne_zero.mpr C.ne'
  induction l with
  | zero=>simp only[angularNumerator,cosPoly,Nat.cast_zero,zero_add,one_mul];field_simp[D];nlinarith only[sin_sq_add_cos_sq t]
  | succ n ih=>
    simp only[angularNumerator,cosPoly,Nat.cast_succ] at *
    rw[←ih,show ((n:ℝ)+1+1)*t=((n:ℝ)+1)*t+t by ring,show ((n:ℝ)+2)*t=((n:ℝ)+1)*t+t by ring,sin_add,cos_add]
    field_simp[D];linear_combination (cos (((n:ℝ)+1)*t))*(sin_sq_add_cos_sq t)

private theorem cosI {n:ℕ}(hn:n≠0):(∫t in (0:ℝ)..π,cos ((n:ℝ)*t))=0:=by
  have hN:(n:ℝ)≠0:=by exact_mod_cast hn
  have DD (t:ℝ):HasDerivAt (fun x:ℝ=>sin ((n:ℝ)*x)/(n:ℝ)) (cos ((n:ℝ)*t)) t:=by
    apply ((((hasDerivAt_id t).const_mul (n:ℝ)).sin).div_const (n:ℝ)).congr_deriv;simp[id_eq,hN]
  rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>DD t) ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)];simp[sin_nat_mul_pi]

private theorem polyI (l:ℕ):(∫t in (0:ℝ)..π,cosPoly l t)=π:=by
  induction l with
  | zero=>simp only[cosPoly];rw[intervalIntegral.integral_add (intervalIntegrable_const) (continuous_cos.intervalIntegrable _ _)]
          simp[intervalIntegral.integral_const]
  | succ n ih=>
    simp only[cosPoly]
    have A:Continuous (fun t:ℝ=>cos (((n:ℝ)+2)*t)):=continuous_cos.comp (continuous_const.mul continuous_id)
    have B:Continuous (fun t:ℝ=>cos (((n:ℝ)+1)*t)):=continuous_cos.comp (continuous_const.mul continuous_id)
    rw[intervalIntegral.integral_add (f:=fun t=>cosPoly n t+cos (((n:ℝ)+2)*t)) (g:=fun t=>cos (((n:ℝ)+1)*t)) (((polyC n).add A).intervalIntegrable _ _) (B.intervalIntegrable _ _),intervalIntegral.integral_add (f:=cosPoly n) (g:=fun t=>cos (((n:ℝ)+2)*t)) ((polyC n).intervalIntegrable _ _) (A.intervalIntegrable _ _),ih]
    have ha:=cosI (n:=n+2) (by omega);have hb:=cosI (n:=n+1) (by omega);push_cast at ha hb;rw[ha,hb];ring

/-- The apparently singular endpoint is integrable: the numerator has a
continuous representative on the closed interval. Its integral is π at every ℓ. -/
theorem angular_average (l:ℕ):IntervalIntegrable (angularNumerator l) volume 0 π ∧ (∫t in 0..π,angularNumerator l t)=π:=by
  have eq:∀ᵐ t:ℝ ∂volume,t∈uIoc 0 π→angularNumerator l t=cosPoly l t:=by
    filter_upwards with t ht;rw[uIoc_of_le pi_pos.le] at ht;exact angular_eq ht.1 ht.2 l
  constructor
  · apply (intervalIntegrable_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr eq)).2;exact (polyC l).intervalIntegrable _ _
  · rw[intervalIntegral.integral_congr_ae eq,polyI]

theorem boundary_cov_eigenvalue (l:ℕ):angularCov l=1/((l:ℝ)+1):=by
  have X:(fun t:ℝ=>sin t*sin (((l:ℝ)+1)*t)*chord t)=fun t=>angularNumerator l t/2:=by funext t;unfold chord angularNumerator;simp only[one_div,div_eq_mul_inv,mul_inv_rev];ring
  unfold angularCov;rw[X,intervalIntegral.integral_div,(angular_average l).2];field_simp[pi_ne_zero,show (l:ℝ)+1≠0 by positivity]

/-- A nontrivial two-sided check: the independently integrated dimension-1
CFT covariance is the inverse of the actual bulk FG normal derivative on each
spherical harmonic. This is not a definition of one side in terms of the other. -/
theorem sphere_bulk_boundary_inverse (l:ℕ):(-deriv (rescaledMode l) 0)*angularCov l=1:=by
  rw[(sphere_DtN l).2,boundary_cov_eigenvalue];field_simp [show (l:ℝ)+1≠0 by positivity]

/-- Constant normalization/radius drops out because the boundary dimension is odd:
ζ_P(0)=0. No assignment of an ordinary sum to the divergent mode count is made. -/
theorem sphere_scale_independent {R:ℝ}(hR:0<R):
    deriv (fun v:ℂ=>(R:ℂ)^v*sphereZeta v) 0=deriv sphereZeta 0:=by
  have N:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne';letI : NeZero (R:ℂ):=⟨N⟩
  have DZ:DifferentiableAt ℂ sphereZeta 0:=by
    change DifferentiableAt ℂ (fun z:ℂ=>riemannZeta (z-2)) 0
    rw[differentiableAt_comp_sub_const];exact differentiableAt_riemannZeta (by norm_num)
  have Z:sphereZeta 0=0:=by unfold sphereZeta;rw[zero_sub];simpa using riemannZeta_neg_two_mul_nat_add_one 0
  rw[deriv_fun_mul (differentiableAt_const_cpow_of_neZero (R:ℂ) 0) DZ,Z];simp

#print axioms sphere_bulk_boundary_inverse
#print axioms sphere_scale_independent
end
end AdS4CFT3.Scalar.SphereFlow
