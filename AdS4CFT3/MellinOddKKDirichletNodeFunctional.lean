import AdS4CFT3.MellinOddKKPrimaryAngularNormalization
import Mathlib.LinearAlgebra.Lagrange
/-!
# A finite signed beta functional for four-leg Mack sums

Angular Newton nodes require the second beta parameter −m. No
probability density with that negative parameter is assumed. The
functional is defined algebraically on polynomials of degree ≤J
by interpolation at rational nodes. Its mixed moments agree with
the Dirichlet recurrence whenever u+v>0. This gives a concrete
tool for removing the auxiliary row variable from the full
leading radial Mack contraction at all spins.
-/
namespace AdS4CFT3.MellinOddKKDirichletNodeFunctional
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

def B (u v:ℚ) (a b:ℕ):ℚ:=poch u a*poch v b/poch (u+v) (a+b)

theorem zero (u v:ℚ):B u v 0 0=1:=by norm_num [B,poch]

/-- Valid also at terminating negative and zero numerator parameters. -/
theorem raising {u v:ℚ} (H:0<u+v) (a b:ℕ):
    B u v a (b+1)=B u v a b-B u v (a+1) b:=by
  have d:poch (u+v) (a+b)≠0:=(positive H _).ne'
  have z:u+v+(a+b:ℕ)≠0:=by positivity
  unfold B
  rw [show a+(b+1)=a+b+1 by omega,show a+1+b=a+b+1 by omega]
  simp only [poch]
  field_simp [d,z];push_cast;ring

def node (i:ℕ):ℚ:=i

def rule (J:ℕ) (u v:ℚ):(ℕ→ℚ)→ₗ[ℚ]ℚ:=
  (∑n∈range (J+1),(B u v n 0) • Polynomial.lcoeff ℚ n).comp
    (Lagrange.interpolate (range (J+1)) node)

/-- The interpolation basis is used only as the definition of a
linear functional. It is not an extra fit to any CFT coefficient. -/
theorem power {n J:ℕ} (hn:n≤J) (u v:ℚ):
    rule J u v (fun i=>(node i)^n)=B u v n 0:=by
  have I:Set.InjOn node (range (J+1)):=by
    intro a _ b _ e;change (a:ℚ)=(b:ℚ) at e;exact_mod_cast e
  have D:(X^n:ℚ[X]).degree<(range (J+1)).card:=by
    simp only [degree_X_pow,card_range]
    exact_mod_cast (show n<J+1 by omega)
  have P: X^n=Lagrange.interpolate (range (J+1)) node (fun i=>(node i)^n):=by
    simpa only [eval_pow,eval_X] using Lagrange.eq_interpolate I D
  unfold rule;rw [LinearMap.comp_apply,←P]
  simp [LinearMap.sum_apply,Polynomial.coeff_X_pow,Finset.mem_range,show n<J+1 by omega]

theorem mixed {u v:ℚ} (H:0<u+v) (J a b:ℕ) (hj:a+b≤J):
    rule J u v (fun i=>node i^a*(1-node i)^b)=B u v a b:=by
  induction b generalizing a with
  | zero=>simpa only [pow_zero,mul_one] using power (by omega:a≤J) u v
  | succ b ih=>
    have F:(fun i=>node i^a*(1-node i)^(b+1))=
      (fun i=>node i^a*(1-node i)^b)-(fun i=>node i^(a+1)*(1-node i)^b):=by
      funext i;change node i^a*(1-node i)^(b+1)=node i^a*(1-node i)^b-node i^(a+1)*(1-node i)^b
      rw [pow_succ,pow_succ];ring
    rw [F,map_sub,ih a (by omega),ih (a+1) (by omega),raising H]

theorem one (u v:ℚ) (J:ℕ):rule J u v (fun _=>1)=1:=by
  have T:=power (Nat.zero_le J) u v
  simpa only [pow_zero,zero] using T

theorem constant (J:ℕ) (u v c:ℚ):rule J u v (fun _=>c)=c:=by
  have F:(fun _:ℕ=>c)=c • (fun _:ℕ=>(1:ℚ)):=by ext;simp
  rw [F,map_smul,one,smul_eq_mul,mul_one]

theorem scalar (J:ℕ) (u v c:ℚ) (f:ℕ→ℚ):
    rule J u v (fun i=>c*f i)=c*rule J u v f:=by
  exact (rule J u v).map_smul c f

#print axioms mixed
end
end AdS4CFT3.MellinOddKKDirichletNodeFunctional
