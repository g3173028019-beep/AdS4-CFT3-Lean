import AdS4CFT3.RPSevenMellinSum
/-! Reusable rigorous Mellin continuation for signed spherical
Dirac kernels with binomial growth and an independent smooth heat
generating function. All assumptions here will be discharged for the
finite free lens quotient. -/
noncomputable section
namespace AdS4CFT3.SignedMellinContinuation
open MeasureTheory Filter Set Asymptotics RPSevenMellinSum
open scoped Topology

structure Data where
  a:ℕ→ℂ
  K:ℝ→ℂ
  smooth:Differentiable ℝ K
  decay:K =O[atTop] (fun u:ℝ=>Real.exp (-1*u))
  series:∀u:ℝ,0<u→HasSum (fun d:ℕ=>a d*(Real.exp (-(mass d*u)):ℂ)) (K u)
  bound:∀d,‖a d‖≤|coefficient d|

variable (D:Data)
def remd (u:ℝ):ℂ:=D.K u-D.K 0*(Real.exp (-u):ℂ)
def eta (s:ℂ):ℂ:=D.K 0+(Complex.Gamma s)⁻¹*mellin (remd D) s

theorem rem_smooth:Differentiable ℝ (remd D):=by
  apply D.smooth.sub;exact (differentiable_const (D.K 0)).mul (Complex.ofRealCLM.differentiable.comp (Real.differentiable_exp.comp differentiable_neg))
theorem bottom:remd D =O[𝓝[>] (0:ℝ)] (fun t:ℝ=>t^(-(-1:ℝ))):=by
  have h:=((rem_smooth D 0).isBigO_sub).mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have z:remd D 0=0:=by simp [remd]
  simpa [z] using h
theorem top:remd D =O[atTop] (fun t:ℝ=>Real.exp (-1*t)):=by
  have h:(fun u:ℝ=>D.K 0*(Real.exp (-u):ℂ)) =O[atTop] (fun t:ℝ=>Real.exp (-1*t)):=by
    apply isBigO_iff.mpr;refine ⟨‖D.K 0‖,Filter.Eventually.of_forall ?_⟩;intro u
    rw [norm_mul,Complex.norm_real,neg_one_mul]
  exact D.decay.sub h

theorem regular {s:ℂ} (hs:-1<s.re):DifferentiableAt ℂ (eta D) s:=by
  have hc:LocallyIntegrableOn (remd D) (Ioi 0):=(rem_smooth D).continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi
  exact (differentiableAt_const _).add ((Complex.differentiable_one_div_Gamma s).mul (mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hc (top D) (bottom D) hs))
theorem zero:eta D 0=D.K 0:=by simp [eta,Complex.Gamma_zero]

theorem mellin_decomp {s:ℂ} (hs:0<s.re):mellin D.K s=mellin (remd D) s+D.K 0*Complex.Gamma s:=by
  have hR:MellinConvergent (remd D) s:=mellinConvergent_of_isBigO_rpow_exp zero_lt_one
    ((rem_smooth D).continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi) (top D) (bottom D) (by linarith)
  have hE:IntegrableOn (fun t:ℝ=>D.K 0*integrand s 1 t) (Ioi 0):=(integrable hs zero_lt_one).const_mul _
  have hI:(∫t:ℝ in Ioi 0,D.K 0*integrand s 1 t)=D.K 0*Complex.Gamma s:=by rw [integral_const_mul,integral_term hs zero_lt_one];simp
  rw [←hI,mellin,mellin,←integral_add hR hE];apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht;simp only [remd,integrand,smul_eq_mul,one_mul];ring

theorem termwise {s:ℂ} (hs:7<s.re):HasSum (fun d:ℕ=>D.a d*(1/(mass d:ℂ))^s*Complex.Gamma s) (mellin D.K s):=by
  have hs':0<s.re:=by linarith
  let F:=fun (n:ℕ) (u:ℝ)=>D.a n*integrand s (mass n) u
  have hi (n:ℕ):IntegrableOn (F n) (Ioi 0):=(integrable hs' (mass_pos n)).const_mul _
  have ha:Summable fun n:ℕ=>‖D.a n‖*(1/mass n)^s.re:=(absolute hs).of_nonneg_of_le (fun _=>mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (one_div_nonneg.mpr (mass_pos _).le) _)) (fun n=>mul_le_mul_of_nonneg_right (D.bound n) (Real.rpow_nonneg (one_div_nonneg.mpr (mass_pos _).le) _))
  have hn (n:ℕ):(∫u in Ioi 0,‖F n u‖)=‖D.a n‖*((1/mass n)^s.re*Real.Gamma s.re):=by
    simp_rw [F,norm_mul,integral_const_mul,integral_norm hs' (mass_pos n)]
  have H:=hasSum_integral_of_summable_integral_norm hi (by simp_rw [hn,←mul_assoc];exact ha.mul_right _)
  convert H using 1
  · funext n;simp_rw [F,integral_const_mul,integral_term hs' (mass_pos n),mul_assoc]
  · apply setIntegral_congr_fun measurableSet_Ioi;intro u hu
    have q:=(D.series u hu).mul_left ((u:ℂ)^(s-1))
    change (u:ℂ)^(s-1)*D.K u=∑'n,F n u
    rw [←q.tsum_eq];apply tsum_congr;intro n;unfold F integrand;ring

theorem dirichlet {s:ℂ} (hs:7<s.re):HasSum (fun n:ℕ=>D.a n*(1/(mass n:ℂ))^s) (eta D s):=by
  have hs':0<s.re:=by linarith
  have H:=(termwise D hs).mul_right (Complex.Gamma s)⁻¹
  have hn:=Complex.Gamma_ne_zero_of_re_pos hs'
  convert H using 1
  · funext n;field_simp
  · rw [mellin_decomp D hs'];unfold eta;field_simp;ring

end AdS4CFT3.SignedMellinContinuation
#print axioms AdS4CFT3.SignedMellinContinuation.dirichlet
