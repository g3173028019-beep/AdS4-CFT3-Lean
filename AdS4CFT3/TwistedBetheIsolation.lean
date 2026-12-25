import AdS4CFT3.TwistedPairedJacobian
import AdS4CFT3.TwistedWeylCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
/-! # Nonsingular actual Bethe zeros are isolated in all complex coordinates
Smoothness of the finite rational equations is proved on their open domain.
The verified directional perturbation identifies the full Frechet derivative
after scaling logarithmic coordinates. The inverse-function theorem then
gives isolation in the entire Cartan space, not just in a trial ansatz. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Filter Set
open scoped Topology Matrix
theorem bethe_smooth {N:ℕ}(k:ℕ)(z:Point N)(nz:∀u,z u≠0)(reg:noScatteringZero z):
    ContDiffAt ℂ 1 (multiplicative (N:=N) k) z:=by
  have P(i j:Fin N):ContDiffAt ℂ 1 (fun w:Point N=>FiniteBethe.hyper (w (high j)/w (low i))) z:=by
    unfold FiniteBethe.hyper
    fun_prop (disch:=first | exact nz _ | exact pow_ne_zero _ (reg i j).2 | exact (reg i j).2)
  apply contDiffAt_pi.mpr;intro u;cases u with
  | inl i=>
    change ContDiffAt ℂ 1 (fun w:Point N=>w (low i)^k*(∏j,FiniteBethe.hyper (w (high j)/w (low i)))) z
    apply ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun j _=>P i j))
  | inr j=>
    change ContDiffAt ℂ 1 (fun w:Point N=>w (high j)^k*(∏i,FiniteBethe.hyper (w (high j)/w (low i)))) z
    apply ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun i _=>P i j))
theorem genuine_fderiv {N:ℕ}(k:ℕ)(z v:Point N)(nz:∀u,z u≠0)(reg:noScatteringZero z):
    fderiv ℂ (multiplicative k) z (fun u=>z u*v u)=(ordinaryAt k z).mulVec v:=by
  have D:HasDerivAt (flow z v) (fun u=>z u*v u) 0:=by
    apply hasDerivAt_pi.mpr;intro u
    have e:HasDerivAt (fun t:ℂ=>t*v u) (v u) 0:=by simpa using (hasDerivAt_id (0:ℂ)).mul_const (v u)
    simpa [flow,FiniteBethe.wiggle] using e.cexp.const_mul (z u)
  have f0:flow z v 0=z:=by funext u;simp [flow,FiniteBethe.wiggle]
  have f:=((bethe_smooth k z nz reg).differentiableAt one_ne_zero).hasFDerivAt
  have H:=f.comp_hasDerivAt_of_eq (0:ℂ) D f0.symm
  apply H.unique;apply hasDerivAt_pi.mpr;intro u
  have e:=finite_log_derivative k z v nz reg u
  simpa only [Function.comp_def,ordinaryAt,←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal] using e
theorem nonsingular_isolated {N k:ℕ}{z:Point N}(nz:∀u,z u≠0)(reg:noScatteringZero z)(sol:z∈solutionSet N k)
    (det:(ordinaryAt k z).det≠0):IsolatedAt (solutionSet N k) z:=by
  let d:=fderiv ℂ (multiplicative k) z
  have injJ:Function.Injective (ordinaryAt k z).mulVec:=
    Matrix.mulVec_injective_iff_isUnit.mpr ((ordinaryAt k z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det))
  have inj:Function.Injective d:=by
    intro a b E
    let v:=fun u=>a u/z u;let w:=fun u=>b u/z u
    have aeq:(fun u=>z u*v u)=a:=by funext u;dsimp [v];field_simp [nz]
    have beq:(fun u=>z u*w u)=b:=by funext u;dsimp [w];field_simp [nz]
    have H:(ordinaryAt k z).mulVec v=(ordinaryAt k z).mulVec w:=by
      rw [←genuine_fderiv k z v nz reg,←genuine_fderiv k z w nz reg,aeq,beq];exact E
    rw [←aeq,injJ H,beq]
  let e:Point N≃L[ℂ]Point N:=((d:Point N→ₗ[ℂ]Point N).linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  have H:ContDiffAt ℂ 1 (multiplicative k) z:=bethe_smooth k z nz reg
  have D:HasFDerivAt (multiplicative k) (e:Point N→L[ℂ]Point N) z:=(H.differentiableAt one_ne_zero).hasFDerivAt
  have S:=H.hasStrictFDerivAt D one_ne_zero
  have Q:=S.eventually_left_inverse
  refine ⟨sol,?_⟩;filter_upwards [Q] with y hy;intro yy
  have h:multiplicative k y=multiplicative k z:=funext (fun u=>(yy u).trans (sol u).symm)
  rw [h,S.localInverse_apply_image] at hy;exact hy.symm
#print axioms nonsingular_isolated
end AdS4CFT3.Twisted.AlgebraicBethe
