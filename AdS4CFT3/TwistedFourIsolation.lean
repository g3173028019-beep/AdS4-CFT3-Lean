import AdS4CFT3.TwistedFlavorPhysical
/-! # Isolation in the entire original, independent-flavor Cartan space
The finite holonomy roots certified by the ordinary four-flavor Jacobian
are isolated among all complex solutions, not merely along a paired slice. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
open Complex Finset Filter Set Abelian
open scoped Topology Matrix
def fourSolutions (N k:ℕ)(τ:ℂ)(Y:Four):Set (Point N):={z|∀u,fourRows k τ Y z u=1}
theorem smoothFour {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point N)(nz:∀u,z u≠0)(R:regularFour Y z):
    ContDiffAt ℂ 1 (fourRows (N:=N) k τ Y) z:=by
  have P(i j:Fin N):ContDiffAt ℂ 1 (fun w:Point N=>scattering Y (w (high j)/w (low i))) z:=by
    unfold scattering numer denom
    fun_prop (disch:=first | exact nz _ | exact (R i j).2)
  apply contDiffAt_pi.mpr;intro u;cases u with
  | inl i=>exact ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun j _=>P i j))
  | inr j=>exact contDiffAt_const.mul (ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun i _=>P i j)))
theorem coordinateDerivative {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z v:Point N)(nz:∀u,z u≠0)(R:regularFour Y z):
    fderiv ℂ (fourRows k τ Y) z (fun u=>z u*v u)=(ordinaryFour k τ Y z).mulVec v:=by
  have D:HasDerivAt (flow z v) (fun u=>z u*v u) 0:=by
    apply hasDerivAt_pi.mpr;intro u
    have e:HasDerivAt (fun t:ℂ=>t*v u) (v u) 0:=by simpa using (hasDerivAt_id (0:ℂ)).mul_const (v u)
    simpa [flow,FiniteBethe.wiggle] using e.cexp.const_mul (z u)
  have f0:flow z v 0=z:=by funext u;simp [flow,FiniteBethe.wiggle]
  have DD:=((smoothFour k τ Y z nz R).differentiableAt one_ne_zero).hasFDerivAt
  have H:=DD.comp_hasDerivAt_of_eq (0:ℂ) D f0.symm
  apply H.unique;apply hasDerivAt_pi.mpr;intro u
  exact actual_four_derivative k τ Y z v nz R u
theorem isolateFour {N k:ℕ}{τ:ℂ}{Y:Four}{z:Point N}(nz:∀u,z u≠0)(R:regularFour Y z)(sol:z∈fourSolutions N k τ Y)
    (det:(ordinaryFour k τ Y z).det≠0):IsolatedAt (fourSolutions N k τ Y) z:=by
  let d:=fderiv ℂ (fourRows k τ Y) z
  have injJ:Function.Injective (ordinaryFour k τ Y z).mulVec:=
    Matrix.mulVec_injective_iff_isUnit.mpr ((ordinaryFour k τ Y z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det))
  have inj:Function.Injective d:=by
    intro a b E
    let v:=fun u=>a u/z u;let w:=fun u=>b u/z u
    have aeq:(fun u=>z u*v u)=a:=by funext u;dsimp [v];field_simp [nz]
    have beq:(fun u=>z u*w u)=b:=by funext u;dsimp [w];field_simp [nz]
    have H:(ordinaryFour k τ Y z).mulVec v=(ordinaryFour k τ Y z).mulVec w:=by
      rw [←coordinateDerivative k τ Y z v nz R,←coordinateDerivative k τ Y z w nz R,aeq,beq];exact E
    rw [←aeq,injJ H,beq]
  let e:Point N≃L[ℂ]Point N:=((d:Point N→ₗ[ℂ]Point N).linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  have H:=smoothFour k τ Y z nz R
  have D:HasFDerivAt (fourRows k τ Y) (e:Point N→L[ℂ]Point N) z:=(H.differentiableAt one_ne_zero).hasFDerivAt
  have S:=H.hasStrictFDerivAt D one_ne_zero
  refine ⟨sol,?_⟩;filter_upwards [S.eventually_left_inverse] with y hy;intro yy
  have h:fourRows k τ Y y=fourRows k τ Y z:=funext fun u=>(yy u).trans (sol u).symm
  rw [h,S.localInverse_apply_image] at hy;exact hy.symm
#print axioms isolateFour
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical

