import AdS4CFT3.ThermalHairPolarExteriorPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

/-!
# Liouville identity of the actual five-field exterior flow

This determinant is that of the *unconstrained* five-component Cauchy
matrix, not the two-source incoming determinant. Its trace contains no
harmonic eigenvalue, scalar potential, or Hessian. On a true
Einstein–KG background the only nongradient remainder is
2z²/(S Z), which is integrable at the AdS boundary. This identity is
why five independent renormalized UV data cannot all miss a solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
open Set Filter Matrix
open scoped Topology

abbrev Five := Matrix (Fin 5) (Fin 5) ℂ

def detML (ι : Type*) [Fintype ι] [DecidableEq ι] : ContinuousMultilinearMap ℝ (fun _ : ι => ι→ℂ) ℂ where
  toMultilinearMap := (Matrix.detRowAlternating : (ι→ℂ) [⋀^ι]→ₗ[ℂ] ℂ).toMultilinearMap.restrictScalars ℝ
  cont := by
    have h : Continuous (fun v : ι → ι → ℂ => (Matrix.of v).det) :=
      (continuous_id (X:=ι→ι→ℂ)).matrixOf.matrix_det
    apply h.congr
    intro v;rfl

theorem determinant_flow {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ℝ→Matrix ι ι ℂ} {x : ℝ} (A : Matrix ι ι ℂ)
    (j : ∀i j,HasDerivAt (fun r=>Y r i j) (∑k,A i k*Y x k j) x) :
    HasDerivAt (fun r=>(Y r).det) (A.trace*(Y x).det) x := by
  let B:ι→ι→ℂ:=fun i=>∑k,A i k • Y x k
  let C:ℝ→ι→ι→ℂ:=fun r i k=>Y r i k
  have J:HasDerivAt C B x:=by
    apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro k
    simpa only [B,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using j i k
  have L:=(((detML ι).hasFDerivAt (C x)).comp_hasDerivAt x J)
  have e:((detML ι).linearDeriv (C x)) B=A.trace*(Y x).det:=by
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    trans ∑i,((Y x).updateRow i (∑k,A i k • Y x k)).det
    · apply Finset.sum_congr rfl;intro i _;rfl
    · simp only [Matrix.det_updateRow_sum,smul_eq_mul]
      rw [Matrix.trace,Finset.sum_mul];rfl
  rw [e] at L
  change HasDerivAt (fun r=>detML ι (C r)) (A.trace*(Y x).det) x
  exact L

def pencil (r d s Z p b M γ lam z : ℂ) : Five :=
  fun i j=>polynomialVelocity r d s Z p b M γ lam z (Pi.single j 1) i

def traceLoad (r d s Z p γ z : ℂ) :=
  -2*Z/s+(2*(d+s)/r^2-2*γ*s*p^2+2*z^2/s)/Z

theorem physical_trace {r : ℂ} (rn : r≠0) (d s Z p b M γ lam z : ℂ) :
    (pencil r d s Z p b M γ lam z).trace=traceLoad r d s Z p γ z := by
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  dsimp [pencil,polynomialVelocity,hamiltonLoad,pack,traceLoad]
  norm_num [Pi.single_apply]
  field_simp [rn] <;> ring

theorem pencil_times_column (r d s Z p b M γ lam z : ℂ) (w : Cell) (i : Fin 5) :
    ∑k,pencil r d s Z p b M γ lam z i k*w k=polynomialVelocity r d s Z p b M γ lam z w i := by
  let L : Cell→ₗ[ℂ]Cell := {
    toFun:=polynomialVelocity r d s Z p b M γ lam z
    map_add':=fun v u=>by simpa using exterior_preserves_linear r d s Z p b M γ lam z 1 1 v u
    map_smul':=fun k v=>by simpa using exterior_preserves_linear r d s Z p b M γ lam z k 0 v v }
  have eq:(∑k : Fin 5,w k • Pi.single k (1:ℂ):Cell)=w:=by funext a;simp [Pi.single_apply]
  have e:=congrArg (fun v=>L v i) eq
  change (∑k,L (Pi.single k 1) i*w k)=L w i
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using e

theorem physical_determinant_jet {Y : ℝ→Five} {x : ℝ} (xn : (x:ℂ)≠0) (d s Z p b M γ lam z : ℂ)
    (j : ∀i k,HasDerivAt (fun r=>Y r i k)
      (polynomialVelocity x d s Z p b M γ lam z (fun t=>Y x t k) i) x) :
    HasDerivAt (fun r=>(Y r).det) (traceLoad x d s Z p γ z*(Y x).det) x := by
  rw [←physical_trace xn d s Z p b M γ lam z]
  exact determinant_flow _ (fun i k=>(j i k).congr_deriv (pencil_times_column ..).symm)

#print axioms determinant_flow
#print axioms physical_determinant_jet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
