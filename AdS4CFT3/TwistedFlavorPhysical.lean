import AdS4CFT3.TwistedAbelianFlavor
import AdS4CFT3.TwistedFlavorCurvature
/-! # Physical genus-three handle for four unequal flavors at every finite rank
The ordinary Jacobian below differentiates the four-chiral Bethe products
with respect to log gauge holonomies, including the row multipliers *off*
shell. The relative topological fugacity tau multiplies the second written
row (the opposite flux orientation is the reciprocal convention). Flavor
lifts have product of half-fugacities -1, i.e. sum Delta = 2 pi; universal
fluxes n_a=-1. On this lift at equal flavors the original finite handle,
including its complex phase, is recovered. Cf. arXiv:2612.24878 (7)-(10)
and the odd-genus localization prescription arXiv:2609.09273 §2.4. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
open Complex Finset Filter Abelian
open scoped Topology Matrix
def logPrime (Y:Four)(r:ℂ):ℂ:=
  -Y 2/(1-Y 2*r)-Y 3/(1-Y 3*r)+1/(Y 0-r)+1/(Y 1-r)
def score (Y:Four)(r:ℂ):ℂ:=r*logPrime Y r
private theorem logmul {f g:ℂ→ℂ}{t a b:ℂ}(A:HasDerivAt f (f t*a) t)(B:HasDerivAt g (g t*b) t):
    HasDerivAt (fun s=>f s*g s) ((f t*g t)*(a+b)) t:=by apply (A.mul B).congr_deriv;ring
private theorem logdiv {f g:ℂ→ℂ}{t a b:ℂ}(A:HasDerivAt f (f t*a) t)(B:HasDerivAt g (g t*b) t)(nz:g t≠0):
    HasDerivAt (fun s=>f s/g s) ((f t/g t)*(a-b)) t:=by apply (A.div B nz).congr_deriv;field_simp <;>ring
theorem scattering_deriv {Y:Four}{r:ℂ}(R:reg Y r):
    HasDerivAt (scattering Y) (scattering Y r*logPrime Y r) r:=by
  have A(a:ℂ)(n:1-a*r≠0):HasDerivAt (fun s:ℂ=>1-a*s) ((1-a*r)*(-a/(1-a*r))) r:=by
    apply (((hasDerivAt_id' r).const_mul a).const_sub 1).congr_deriv;field_simp
  have B(a:ℂ)(n:a-r≠0):HasDerivAt (fun s:ℂ=>a-s) ((a-r)*(-1/(a-r))) r:=by
    apply ((hasDerivAt_id' r).const_sub a).congr_deriv;field_simp
  have dn:=logdiv (logmul (A (Y 2) (left_ne_zero_of_mul R.1)) (A (Y 3) (right_ne_zero_of_mul R.1)))
    (logmul (B (Y 0) (left_ne_zero_of_mul R.2)) (B (Y 1) (right_ne_zero_of_mul R.2))) R.2
  apply (dn.const_mul (Y 0*Y 1)).congr_deriv
  unfold scattering numer denom logPrime;ring
def fourRows {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point N)(u:Cartan N):ℂ:=match u with
  | .inl i=>z (low i)^k*(∏j,scattering Y (z (high j)/z (low i)))
  | .inr j=>τ*(z (high j)^k*(∏i,scattering Y (z (high j)/z (low i))))
def pairScore {N:ℕ}(Y:Four)(z:Point N)(i j:Fin N):ℂ:=score Y (z (high j)/z (low i))
def ordinaryFour {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point N):Matrix (Cartan N) (Cartan N) ℂ:=
  Matrix.diagonal (fourRows k τ Y z)*jMatrix k (pairScore Y z)
def regularFour {N:ℕ}(Y:Four)(z:Point N):Prop:=∀i j:Fin N,reg Y (z (high j)/z (low i))
def fourMatter {N:ℕ}(Y:Four)(z:Point N)(i j:Fin N):ℂ:=
  (z (high j)-Y 0*z (low i))*(z (high j)-Y 1*z (low i))*(z (low i)-Y 2*z (high j))*(z (low i)-Y 3*z (high j))
def denominator {N:ℕ}(z:Point N):ℂ:=cartanAt z*(∏i,∏j,vectorAt z i j)
def fourHandle {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point N):ℂ:=(-1:ℂ)^(N^2)*(ordinaryFour k τ Y z).det^2*
  (∏i,∏j,fourMatter Y z i j)/(denominator z)^2
theorem fourRows_chart {N:ℕ}(k:ℕ)(p:Mass)(z:Point N):fourRows k 1 (fug p) z=rows k p z:=by
  funext u;cases u <;>simp [fourRows,rows,physical_scattering,low,high]
private theorem power_jet (x v:ℂ)(k:ℕ):HasDerivAt (fun t:ℂ=>(FiniteBethe.wiggle x v t)^k) (x^k*(k*v)) 0:=by
  have p:= (FiniteBethe.log_directions (x:=(1:ℂ)) (y:=x) one_ne_zero (hasDerivAt_const (x/(1:ℂ)) (1:ℂ)) k 0 v).2
  simpa only [FiniteBethe.H,mul_one,one_mul,one_pow,mul_zero,zero_mul,zero_add,add_zero,mul_assoc,mul_left_comm,mul_comm] using p
theorem actual_four_derivative {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z v:Point N)(nz:∀u,z u≠0)(R:regularFour Y z)(u:Cartan N):
    HasDerivAt (fun s:ℂ=>fourRows k τ Y (flow z v s) u) ((ordinaryFour k τ Y z).mulVec v u) 0:=by
  let f:=fun (i j:Fin N)(t:ℂ)=>scattering Y (flow z v t (high j)/flow z v t (low i))
  have E:flow z v 0=z:=by funext i;simp [flow,FiniteBethe.wiggle]
  have pair(i j:Fin N):HasDerivAt (f i j) (f i j 0*(pairScore Y z i j*(v (high j)-v (low i)))) 0:=by
    have d:=(FiniteBethe.log_directions (nz (low i)) (scattering_deriv (R i j)) 0 (v (low i)) (v (high j))).1
    simp only [FiniteBethe.F,pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_add] at d
    apply d.congr_deriv;dsimp only [f];rw [E];unfold pairScore score;ring
  rw [ordinaryFour,←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,jac_action]
  cases u with
  | inl i=>
    have P:=finite_score univ (fun j=>f i j) (fun j=>pairScore Y z i j*(v (high j)-v (low i))) (fun j _=>pair i j)
    apply ((power_jet (z (low i)) (v (low i)) k).mul P).congr_deriv
    simp only [f,E,flow,FiniteBethe.wiggle,zero_mul,Complex.exp_zero,mul_one,Matrix.mulVec_diagonal,fourRows,tangent,low];ring
  | inr j=>
    have P:=finite_score univ (fun i=>f i j) (fun i=>pairScore Y z i j*(v (high j)-v (low i))) (fun i _=>pair i j)
    apply (((power_jet (z (high j)) (v (high j)) k).mul P).const_mul τ).congr_deriv
    simp only [f,E,flow,FiniteBethe.wiggle,zero_mul,Complex.exp_zero,mul_one,Matrix.mulVec_diagonal,fourRows,tangent,high];ring
theorem four_score_zero {r:ℂ}(m:1-I*r≠0)(p:1+I*r≠0):score (fug 0) r=scatter r:=by
  have eq:scattering (fug 0)=FiniteBethe.hyper:=funext fun s=>(physical_scattering 0 s).symm.trans (kernel_zero s)
  have h:FiniteBethe.hyper r≠0:=div_ne_zero (pow_ne_zero _ m) (pow_ne_zero _ p)
  have R:reg (fug 0) r:=(scattering_nz (fug_nz 0)).mp (eq ▸ h)
  have d:=scattering_deriv R;rw [eq] at d
  have j:=d.unique (deriv_hyper p)
  apply mul_left_cancel₀ h
  rw [←deriv_ratio m p,←j];unfold score;ring
theorem four_jacobian_zero {N:ℕ}(k:ℕ){z:Point N}(sc:noScatteringZero z):ordinaryFour k 1 (fug 0) z=ordinaryAt k z:=by
  have e:pairScore (fug 0) z=G z:=by funext i j;exact four_score_zero (sc i j).1 (sc i j).2
  unfold ordinaryFour ordinaryAt;rw [fourRows_chart,rows_zero,e]
theorem handle_zero {N:ℕ}(k:ℕ){z:Point N}(sc:noScatteringZero z):fourHandle k 1 (fug 0) z=handleAt k z:=by
  have e(i j:Fin N):fourMatter (fug 0) z i j=matterAt z i j^2:=by simp [fourMatter,fug,fourth,matterAt];ring
  unfold fourHandle handleAt denominator;rw [four_jacobian_zero k sc];simp_rw [e,Finset.prod_pow];ring
#print axioms actual_four_derivative
#print axioms handle_zero
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
