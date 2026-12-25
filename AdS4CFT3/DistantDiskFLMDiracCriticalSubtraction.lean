import AdS4CFT3.DistantDiskFLMDiracBesselBoundary
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# The critical spinor Gamma pole yields the logarithmic momentum response

As m→1/2 from the open alternate-quantization window the
source-normalized regular coefficient has a simple local pole
proportional to p. Its residue is −p/2 in ε=1/2−m. The difference
at two positive momenta cancels this local pole precisely:
C(p,1/2−ε) − (p/q) C(q,1/2−ε) → p log(p/q).
This is the finite, subtraction-scale-dependent momentum
coefficient, with a local linear-in-p ambiguity. It agrees with
the independently derived logarithmic bulk source mode.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

def criticalPrefactor (ε : ℝ) := (2:ℝ)^(2*ε-1)*Gamma (1+ε)/Gamma (1-ε)
def momentumFactor (p ε : ℝ) := exp (-2*ε*log p)

theorem critical_prefactor_limit :
    Tendsto criticalPrefactor (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
  have A : ContinuousAt Gamma (1:ℝ):=(hasDerivAt_Gamma_of_pos one_pos).continuousAt
  have C : ContinuousAt (fun ε:ℝ=>Gamma (1+ε)) 0 := by
    exact A.comp_of_eq (f:=fun ε:ℝ=>1+ε) (by fun_prop) (by norm_num)
  have D : ContinuousAt (fun ε:ℝ=>Gamma (1-ε)) 0 := by
    exact A.comp_of_eq (f:=fun ε:ℝ=>1-ε) (by fun_prop) (by norm_num)
  have E : Continuous (fun ε:ℝ=>(2:ℝ)^(2*ε-1)) := by fun_prop
  have F := (E.continuousAt.mul C).div D (by simp [Gamma_one])
  have G : criticalPrefactor 0=1/2 := by norm_num [criticalPrefactor,Gamma_one,Real.rpow_neg]
  rw [←G]; exact F.continuousWithinAt.tendsto

theorem momentum_at_zero (p : ℝ) : momentumFactor p 0=1 := by simp [momentumFactor]

theorem momentum_d (p ε : ℝ) :
    HasDerivAt (momentumFactor p) ((-2*log p)*momentumFactor p ε) ε := by
  have J:=((hasDerivAt_id' ε).const_mul (-2:ℝ)).mul_const (log p)
  unfold momentumFactor
  apply J.exp.congr_deriv; simp; ring

set_option maxHeartbeats 500000 in
theorem momentum_difference {p q : ℝ} (P : 0<p) (Q : 0<q) :
    Tendsto (fun ε:ℝ=>(momentumFactor p ε-momentumFactor q ε)/ε)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*log (p/q))) := by
  have H:=(momentum_d p 0).fun_sub (momentum_d q 0)
  rw [momentum_at_zero,momentum_at_zero,mul_one,mul_one,←mul_sub,←log_div P.ne' Q.ne'] at H
  have S := H.tendsto_slope_zero_right
  apply S.congr'
  exact Eventually.of_forall fun ε=>by simp only [zero_add,momentum_at_zero,sub_self,sub_zero,smul_eq_mul,div_eq_mul_inv]; ring

theorem critical_exact {p ε : ℝ} (P : 0<p) (E : ε∈Ioo (0:ℝ) 1) :
    standardCoefficient p (1/2-ε)= -p*criticalPrefactor ε*momentumFactor p ε/ε := by
  rw [standard_gamma_ratio P (by linarith only [E.2]) (by linarith only [E.1])]
  unfold criticalPrefactor momentumFactor
  rw [show -2*(1/2-ε)=2*ε-1 by ring,show 2*(1/2-ε)=1+(-2*ε) by ring]
  rw [show (1:ℝ)/2-(1/2-ε)=ε by ring,show (1:ℝ)/2+(1/2-ε)=1-ε by ring]
  rw [rpow_add P,rpow_one,rpow_def_of_pos P,show (1:ℝ)+ε=ε+1 by ring,Gamma_add_one E.1.ne']
  have N : Gamma (1-ε)≠0 := (Gamma_pos_of_pos (by linarith only [E.2])).ne'
  field_simp [E.1.ne',N] <;> ring

theorem local_pole_residue {p : ℝ} (P : 0<p) :
    Tendsto (fun ε:ℝ=>ε*standardCoefficient p (1/2-ε)) (𝓝[>] (0:ℝ)) (𝓝 (-p/2)) := by
  have H:=((momentum_d p 0).continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)))
  rw [momentum_at_zero] at H
  have D:=(critical_prefactor_limit.const_mul (-p)).mul H
  have Z : -p*(1/2:ℝ)*1= -p/2 := by ring
  rw [Z] at D
  apply D.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε E
  rw [critical_exact P E]; field_simp [E.1.ne']

theorem momentum_subtraction {p q : ℝ} (P : 0<p) (Q : 0<q) :
    Tendsto (fun ε:ℝ=>standardCoefficient p (1/2-ε)-(p/q)*standardCoefficient q (1/2-ε))
      (𝓝[>] (0:ℝ)) (𝓝 (p*log (p/q))) := by
  have H:=(critical_prefactor_limit.const_mul (-p)).mul (momentum_difference P Q)
  rw [show -p*(1/2:ℝ)*(-2*log (p/q))=p*log (p/q) by ring] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε E
  rw [critical_exact P E,critical_exact Q E]
  field_simp [E.1.ne',Q.ne'] <;> ring

#print axioms local_pole_residue
#print axioms momentum_subtraction
end AdS4CFT3.DistantDiskFLM.DiracBessel
