import AdS4CFT3.TwistedFlavorFullPolynomial
import AdS4CFT3.TwistedFourIsolation
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-! # Preservation of the actual off-window four-flavor vacua
The deformation is the same for all regular vacua and is imposed on the
cleared polynomial equations, not independently on different roots. The
Jacobian used for persistence is the ordinary 2N by 2N complex Bethe
Jacobian, including row multipliers. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Filter Finset Set Abelian Physical
open scoped Topology Matrix
theorem regular_near_four {N:ℕ}{Y:Four}{z:Point N}(nz:∀u,z u≠0)(rg:regularFour Y z):
  ∀ᶠ w:Point N in 𝓝 z,(∀u,w u≠0) ∧ regularFour Y w:=by
  have n:∀ᶠ w:Point N in 𝓝 z,∀u,w u≠0:=Filter.eventually_all.mpr
    (fun u=>(continuous_apply u).continuousAt.eventually_ne (nz u))
  apply n.and;apply Filter.eventually_all.mpr;intro i;apply Filter.eventually_all.mpr;intro j
  have f:ContinuousAt (fun w:Point N=>w (high j)/w (low i)) z:=
    (continuous_apply _).continuousAt.div (continuous_apply _).continuousAt (nz _)
  have a:Continuous (numer Y):=by unfold numer;fun_prop
  have b:Continuous (denom Y):=by unfold denom;fun_prop
  exact ((a.continuousAt.comp f).eventually_ne (rg i j).1).and ((b.continuousAt.comp f).eventually_ne (rg i j).2)

theorem full_ordinary_invertible {N k:ℕ}{τ:ℂ}{Y:Four}{z:Point N}(nz:∀u,z u≠0)(rg:regularFour Y z)
    (det:(ordinaryFour k τ Y z).det≠0):(fderiv ℂ (fourRows k τ Y) z).IsInvertible:=by
  let d:=fderiv ℂ (fourRows k τ Y) z
  have J:Function.Injective (ordinaryFour k τ Y z).mulVec:=
    Matrix.mulVec_injective_iff_isUnit.mpr ((ordinaryFour k τ Y z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det))
  have inj:Function.Injective d:=by
    intro a b E
    let v:=fun (h:Point N) u=>h u/z u
    have eq(h:Point N):(fun u=>z u*v h u)=h:=by funext u;dsimp [v];field_simp [nz]
    have H:(ordinaryFour k τ Y z).mulVec (v a)=(ordinaryFour k τ Y z).mulVec (v b):=by
      rw [←coordinateDerivative k τ Y z _ nz rg,←coordinateDerivative k τ Y z _ nz rg,eq,eq];exact E
    rw [←eq a,J H,eq]
  exact ⟨((d:Point N→ₗ[ℂ]Point N).linearEquivOfInjective inj rfl).toContinuousLinearEquiv,rfl⟩

def normalizedPower {N:ℕ}(D:ℕ)(Y:Four)(z:Point N)(u:Cartan N):ℂ:=z u^D/edgeArm (denEdge Y) z u

theorem power_smooth {N:ℕ}(D:ℕ){Y:Four}{z:Point N}(nz:∀u,z u≠0)(rg:regularFour Y z):
    ContDiffAt ℂ 1 (normalizedPower D Y) z:=by
  apply contDiffAt_pi.mpr;intro u
  have e(i j:Fin N):ContDiffAt ℂ 1 (fun w:Point N=>denEdge Y (w (low i)) (w (high j))) z:=by
    unfold denEdge;fun_prop
  have den:ContDiffAt ℂ 1 (fun w:Point N=>edgeArm (denEdge Y) w u) z:=by
    cases u with
    | inl i=>exact contDiffAt_prod (fun j _=>e i j)
    | inr j=>exact contDiffAt_prod (fun i _=>e i j)
  exact (show ContDiffAt ℂ 1 (fun w:Point N=>w u^D) z by fun_prop).div den (pole_arm_ne nz rg u)

set_option maxHeartbeats 800000 in
/-- Single shared perturbation t * z_u^D of each polynomial row. -/
theorem physical_root_persistence {N k:ℕ}(D:ℕ){τ:ℂ}{Y:Four}{z:Point N}
    (nz:∀u,z u≠0)(rg:regularFour Y z)(sol:∀u,fourRows k τ Y z u=1)
    (det:(ordinaryFour k τ Y z).det≠0):
    ∃v:ℂ→Point N,Tendsto v (𝓝 0) (𝓝 z) ∧ ∀ᶠ h in 𝓝 (0:ℂ),
      ∀u,MvPolynomial.eval (v h) (fieldRow N k τ Y u)+h*(v h u)^D=0:=by
  let B:=fourRows (N:=N) k τ Y
  let V:=normalizedPower (N:=N) D Y
  let H:=fun w:ℂ×Point N=>B w.2+w.1 • V w.2
  let O:ℂ×Point N:=(0,z)
  have cb:ContDiffAt ℂ 1 B z:=smoothFour k τ Y z nz rg
  have c:ContDiffAt ℂ 1 H O:=(cb.comp O contDiffAt_snd).add
    (contDiffAt_fst.smul ((power_smooth D nz rg).comp O contDiffAt_snd))
  let d:=fderiv ℂ H O
  have jet:HasFDerivAt H d O:=(c.differentiableAt one_ne_zero).hasFDerivAt
  have strict:=c.hasStrictFDerivAt jet one_ne_zero
  let r:=ContinuousLinearMap.inr ℂ ℂ (Point N)
  have rest:HasFDerivAt (fun x=>H (r x)) (d.comp r) z:=jet.comp z r.hasFDerivAt
  have eq:(fun x=>H (r x))=B:=by funext x;simp [H,r]
  rw [eq] at rest
  have inv:(d.comp r).IsInvertible:=by rw [←rest.fderiv];exact full_ordinary_invertible nz rg det
  let v:=strict.implicitFunctionOfProdDomain inv
  have vt:Tendsto v (𝓝 0) (𝓝 z):=strict.tendsto_implicitFunctionOfProdDomain inv
  have law:∀ᶠ h in 𝓝 (0:ℂ),B (v h)+h • V (v h)=B z:=by
    simpa only [v,H,O,zero_smul,add_zero] using strict.eventually_apply_implicitFunctionOfProdDomain inv
  refine ⟨v,vt,?_⟩
  filter_upwards [law,vt.eventually (regular_near_four nz rg)] with t he hr;intro u
  have E:=congrFun he u
  change fourRows k τ Y (v t) u+t*((v t u)^D/edgeArm (denEdge Y) (v t) u)=fourRows k τ Y z u at E
  rw [sol u] at E;rw [physical_clearing k τ hr.1 hr.2]
  field_simp [pole_arm_ne hr.1 hr.2 u] at E;linear_combination E

#print axioms physical_root_persistence
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
