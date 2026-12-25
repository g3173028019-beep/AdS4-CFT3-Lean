import AdS4CFT3.M2TwoSourceHolomorphicKernel
import Mathlib.Analysis.Normed.Operator.Prod
/-! # Joint holomorphy of the normalized two-source ABJM moment hierarchy
The derivative is a true complex Fréchet derivative on ℂ², not an
appeal to formal equality of two real partial derivatives. Its two
components insert the corresponding upper and lower dual charges.
A rectangular integrable envelope controls the operator norm on each
open neighborhood strictly inside |Im m_A|, |Im m_B| < 1. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset
variable {n:ℕ}

def sourceCovector (x y:ℂ):(Prod ℂ ℂ) →L[ℂ] ℂ:=
  x • (ContinuousLinearMap.fst ℂ ℂ ℂ)+y • (ContinuousLinearMap.snd ℂ ℂ ℂ)

def tensorGradient (l:ℝ)(ρ:Perm n)(r s:ℕ)(z:Prod ℂ ℂ)(w:DVec n):(Prod ℂ ℂ) →L[ℂ] ℂ:=
  sourceCovector (massTubeTerm l ρ (r+1) s z.1 z.2 w) (massTubeTerm l ρ r (s+1) z.1 z.2 w)

theorem covector_action (x y:ℂ)(v:Prod ℂ ℂ):sourceCovector x y v=x*v.1+y*v.2:=by
  simp [sourceCovector,smul_eq_mul]

theorem covector_bound (x y:ℂ):‖sourceCovector x y‖≤‖x‖+‖y‖:=by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))

theorem two_charge_local_differential (l:ℝ)(ρ:Perm n)(r s:ℕ)(z:Prod ℂ ℂ)(w:DVec n):
    HasFDerivAt (fun p:Prod ℂ ℂ=>massTubeTerm l ρ r s p.1 p.2 w) (tensorGradient l ρ r s z w) z:=by
  let A:=ContinuousLinearMap.fst ℂ ℂ ℂ
  let B:=ContinuousLinearMap.snd ℂ ℂ ℂ
  have da:=(elementary_holomorphic_step z.1 w.2).hasFDerivAt.comp z A.hasFDerivAt
  have db:=(elementary_holomorphic_step z.2 w.1).hasFDerivAt.comp z B.hasFDerivAt
  have D:=((da.mul db).const_mul (pairKernel l ρ w)).mul_const (oneElectric w.2^r*oneElectric w.1^s)
  apply D.congr_fderiv
  apply ContinuousLinearMap.ext;intro v
  simp [A,B,tensorGradient,covector_action,massTubeTerm,pow_succ,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  ring

theorem gradient_spatial (l:ℝ)(ρ:Perm n)(r s:ℕ)(z:Prod ℂ ℂ):Continuous (tensorGradient l ρ r s z):=by
  unfold tensorGradient sourceCovector
  exact ((spatial_complex_charge l ρ (r+1) s z.1 z.2).smul continuous_const).add
    ((spatial_complex_charge l ρ r (s+1) z.1 z.2).smul continuous_const)

theorem derivative_under_original_double_integral (l:ℝ)(ρ:Perm n)(r s:ℕ){z:Prod ℂ ℂ}
    (ha:|z.1.im|<1)(hb:|z.2.im|<1):
    HasFDerivAt (fun p:Prod ℂ ℂ=>∫w:DVec n,massTubeTerm l ρ r s p.1 p.2 w)
      (∫w:DVec n,tensorGradient l ρ r s z w) z:=by
  let δ:ℝ:=(|z.1.im|+1)/2;let ε:ℝ:=(|z.2.im|+1)/2
  have da:|z.1.im|<δ:=by dsimp [δ];linarith
  have db:|z.2.im|<ε:=by dsimp [ε];linarith
  have a1:δ<1:=by dsimp [δ];linarith
  have b1:ε<1:=by dsimp [ε];linarith
  have ia:=rectangular_envelope_integrable n (r+1) s ((abs_nonneg _).trans da.le) a1 ((abs_nonneg _).trans db.le) b1
  have ib:=rectangular_envelope_integrable n r (s+1) ((abs_nonneg _).trans da.le) a1 ((abs_nonneg _).trans db.le) b1
  let U: Set (Prod ℂ ℂ):={p| |p.1.im|<δ}∩{p| |p.2.im|<ε}
  have dom:U∈𝓝 z:=inter_mem
    ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).mem_nhds da)
    ((isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const).mem_nhds db)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=fun (p:Prod ℂ ℂ) w=>massTubeTerm l ρ r s p.1 p.2 w)
    (F':=tensorGradient l ρ r s) (μ:=volume)
    (bound:=rectangularEnvelope n (r+1) s δ ε+rectangularEnvelope n r (s+1) δ ε) dom
  · exact .of_forall fun p=>(spatial_complex_charge l ρ r s p.1 p.2).aestronglyMeasurable
  · exact two_complex_charges_integrable _ _ _ _ _ _ ha hb
  · exact (gradient_spatial l ρ r s z).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro w p hp
    exact (covector_bound _ _).trans (add_le_add
      (full_compact_tensor_bound l ρ (r+1) s p.1 p.2 hp.1.le hp.2.le w)
      (full_compact_tensor_bound l ρ r (s+1) p.1 p.2 hp.1.le hp.2.le w))
  · exact ia.add ib
  · exact .of_forall fun w p _=>two_charge_local_differential l ρ r s p w

theorem all_finite_rank_two_mass_holomorphic (k n r s:ℕ):
    DifferentiableOn ℂ (fun p:Prod ℂ ℂ=>massTubeMoment k n r s p.1 p.2)
      {p:Prod ℂ ℂ| |p.1.im|<1 ∧ |p.2.im|<1}:=by
  intro z hz;apply DifferentiableAt.differentiableWithinAt
  unfold massTubeMoment
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum;intro ρ _
  exact (derivative_under_original_double_integral (csLevel k) ρ r s hz.1 hz.2).differentiableAt.const_mul (sgn ρ)

theorem two_mass_physical_continuation {k:ℕ}(hk:0<k)(n:ℕ):
    DifferentiableOn ℂ (fun p:Prod ℂ ℂ=>massTubeMoment k n 0 0 p.1 p.2)
        {p:Prod ℂ ℂ| |p.1.im|<1 ∧ |p.2.im|<1} ∧
      ∀a b:ℝ,Tendsto (doubleAbel k n (-π*a) (-π*b)) (𝓝[>] 0) (𝓝 (massTubeMoment k n 0 0 a b)):=by
  refine ⟨all_finite_rank_two_mass_holomorphic k n 0 0,?_⟩
  intro a b
  rw [real_tube_is_measured_moment,empty_double_insertion_original]
  exact original_two_node_limit hk n a b

#print axioms derivative_under_original_double_integral
#print axioms two_mass_physical_continuation
end AdS4CFT3.MassGas.TwoSource
