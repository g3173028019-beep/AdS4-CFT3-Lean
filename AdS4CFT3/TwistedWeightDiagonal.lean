import AdS4CFT3.TwistedWeightKernels
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
/-! # Exact cyclotomic diagonal of the genus-three handle
The open quantiles give every nontrivial (N+1)-st root once. This computes
the ostensibly singular diagonal contribution instead of discarding it. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Finset
theorem diagonal_log (N i:ℕ):logFac N i i=Real.log ‖node (2*Real.pi*openQuantile N i) 0‖:=by
  unfold logFac;rw [matter_norm]
  have A:wtAngle N i i=2*Real.pi*openQuantile N i:=by unfold wtAngle pairAngle openQuantile;ring
  simp [A,wtT,signedRadius,vectorFac]
theorem cyclotomic_diagonal (N:ℕ):(∑i∈range N,logFac N i i)=Real.log ((N:ℝ)+1):=by
  let u:=Complex.exp (2*(Real.pi:ℂ)*I/(N+1:ℕ))
  have hu:IsPrimitiveRoot u (N+1):=Complex.isPrimitiveRoot_exp (N+1) (by omega)
  have e (i:ℕ):node (2*Real.pi*openQuantile N i) 0=(1-u^(i+1)):=by
    unfold node;rw [Real.exp_zero,Complex.ofReal_one,one_mul,unit_cis]
    dsimp only [u];rw [←Complex.exp_natCast_mul];congr 2
    unfold openQuantile origin;push_cast;ring
  have nz (i:ℕ)(hi:i∈range N):‖node (2*Real.pi*openQuantile N i) 0‖≠0:=by
    apply norm_ne_zero_iff.mpr;apply Complex.slitPlane_ne_zero;apply nSlit_public
    have h:=wtAngle_mem (mem_range.mp hi) (mem_range.mp hi)
    have a:wtAngle N i i=2*Real.pi*openQuantile N i:=by unfold wtAngle pairAngle openQuantile;ring
    rw [←a];exact h
  simp_rw [diagonal_log];rw [←Real.log_prod nz,←norm_prod];simp_rw [e]
  rw [hu.prod_one_sub_pow_eq_order]
  have C:((N:ℂ)+1)=((N:ℝ)+1:ℝ):=by push_cast;rfl
  rw [C,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
#print axioms cyclotomic_diagonal
end AdS4CFT3.Twisted.RadialBethe
