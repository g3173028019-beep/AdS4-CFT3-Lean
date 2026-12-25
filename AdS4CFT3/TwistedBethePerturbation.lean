import AdS4CFT3.TwistedBetheIsolation
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-! # Holomorphic persistence under a common pure-power perturbation
Every nonsingular physical Bethe root survives the same one-parameter
deformation of the actual cleared polynomial equations. No transversality is
postulated and no new vacua are assumed to arise generically. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Filter Set Finset
open scoped Topology
private theorem nonsing_differential {N k:ℕ}{z:Point N}(nz:∀u,z u≠0)(reg:noScatteringZero z)
    (det:(ordinaryAt k z).det≠0):(fderiv ℂ (multiplicative k) z).IsInvertible:=by
  let d:=fderiv ℂ (multiplicative k) z
  have J:Function.Injective (ordinaryAt k z).mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr ((ordinaryAt k z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det))
  have inj:Function.Injective d:=by
    intro a b e
    let inv:=fun (v:Point N) u=>v u/z u
    have back (v): (fun u=>z u*inv v u)=v:=by funext u;dsimp [inv];field_simp [nz]
    have q:(ordinaryAt k z).mulVec (inv a)=(ordinaryAt k z).mulVec (inv b):=by
      rw [←genuine_fderiv k z _ nz reg,←genuine_fderiv k z _ nz reg,back,back];exact e
    rw [←back a,J q,back]
  exact ⟨((d:Point N→ₗ[ℂ]Point N).linearEquivOfInjective inj rfl).toContinuousLinearEquiv,rfl⟩
private theorem perturb_local {N:ℕ}(F V:Point N→Point N)(z:Point N)(cf:ContDiffAt ℂ 1 F z)(cv:ContDiffAt ℂ 1 V z)
    (inv:(fderiv ℂ F z).IsInvertible):∃y:ℂ→Point N,Tendsto y (𝓝 0) (𝓝 z) ∧ ∀ᶠ t in 𝓝 (0:ℂ), F (y t)+t • V (y t)=F z:=by
  let G:=fun p:ℂ×Point N=>F p.2+p.1 • V p.2
  let O:ℂ×Point N:=(0,z)
  have cg:ContDiffAt ℂ 1 G O:=(cf.comp O contDiffAt_snd).add (contDiffAt_fst.smul (cv.comp O contDiffAt_snd))
  let d:=fderiv ℂ G O
  have D:HasFDerivAt G d O:=(cg.differentiableAt one_ne_zero).hasFDerivAt
  have S:=cg.hasStrictFDerivAt D one_ne_zero
  let r:=ContinuousLinearMap.inr ℂ ℂ (Point N)
  have c:HasFDerivAt (fun y=>G (r y)) (d.comp r) z:=D.comp z r.hasFDerivAt
  have e:(fun y=>G (r y))=F:=by funext y;simp [G,r]
  rw [e] at c
  have id:(d.comp r).IsInvertible:=by rw [←c.fderiv];exact inv
  have h:=S.eventually_apply_implicitFunctionOfProdDomain id
  refine ⟨_,S.tendsto_implicitFunctionOfProdDomain id,?_⟩
  simpa [G,O] using h
private theorem pair_fraction {N:ℕ}(z:Point N)(i j:Fin N)(nz:z (low i)≠0):
    FiniteBethe.hyper (z (high j)/z (low i))=pair false z i j^2/pair true z i j^2:=by
  unfold pair FiniteBethe.hyper;simp only [ite_true,ite_false,Bool.false_eq_true]
  rw [show 1-I*(z (high j)/z (low i))=(z (low i)-I*z (high j))/z (low i) by field_simp,
    show 1+I*(z (high j)/z (low i))=(z (low i)+I*z (high j))/z (low i) by field_simp,
    div_pow,div_pow,div_div_div_cancel_right₀ (pow_ne_zero 2 nz)]
theorem den_ne {N:ℕ}{z:Point N}(R:regular z)(u:Cartan N):prodArm true z u≠0:=by
  cases u <;>apply Finset.prod_ne_zero_iff.mpr <;>intro i _ <;>exact pow_ne_zero _ (R.2 _ _)
theorem cleared_polynomial {N k:ℕ}{z:Point N}(R:regular z)(u:Cartan N):
    MvPolynomial.eval z (equation N k u)=prodArm true z u*(multiplicative k z u-1):=by
  have he:multiplicative k z u=z u^k*(prodArm false z u/prodArm true z u):=by
    cases u <;>unfold multiplicative prodArm <;>simp_rw [pair_fraction z _ _ (R.1 _),Finset.prod_div_distrib]
  rw [eval_eq,he];field_simp [den_ne R u]
def boxVector {N:ℕ}(D:ℕ)(z:Point N)(u:Cartan N):ℂ:=z u^D/prodArm true z u
private theorem boxVector_smooth {N:ℕ}(D:ℕ){z:Point N}(R:regular z):ContDiffAt ℂ 1 (boxVector D) z:=by
  apply contDiffAt_pi.mpr;intro u
  have part (i j:Fin N):ContDiffAt ℂ 1 (fun y:Point N=>pair true y i j^2) z:=by unfold pair;simp only [ite_true];fun_prop
  have den:ContDiffAt ℂ 1 (fun y:Point N=>prodArm true y u) z:=by
    cases u with
    | inl i=>exact contDiffAt_prod fun j _=>part i j
    | inr j=>exact contDiffAt_prod fun i _=>part i j
  exact (show ContDiffAt ℂ 1 (fun y:Point N=>y u^D) z by fun_prop).div den (den_ne R u)
theorem polynomial_persistence {N k:ℕ}(D:ℕ){z:Point N}(R:regular z)(rg:noScatteringZero z)(sol:z∈solutionSet N k)
    (dt:(ordinaryAt k z).det≠0):∃y:ℂ→Point N,Tendsto y (𝓝 0) (𝓝 z) ∧
    ∀ᶠ t in 𝓝 (0:ℂ),∀u,MvPolynomial.eval (y t) (equation N k u)+t*(y t u)^D=0:=by
  obtain ⟨y,c,loc⟩:=perturb_local (multiplicative k) (boxVector D) z (bethe_smooth k z R.1 rg) (boxVector_smooth D R) (nonsing_differential R.1 rg dt)
  refine ⟨y,c,?_⟩
  filter_upwards [loc,c.eventually (regular_near R)] with t h r;intro u
  have H:=congrFun h u
  change multiplicative k (y t) u+t*((y t u)^D/prodArm true (y t) u)=multiplicative k z u at H
  rw [sol u] at H;rw [cleared_polynomial r]
  have nn:=den_ne r u;field_simp [nn] at H;linear_combination H
theorem nonsingular_bethe_fderiv {N k:ℕ}{z:Point N}(nz:∀u,z u≠0)(reg:noScatteringZero z)(det:(ordinaryAt k z).det≠0):
    (fderiv ℂ (multiplicative k) z).IsInvertible:=nonsing_differential nz reg det
#print axioms polynomial_persistence
end AdS4CFT3.Twisted.AlgebraicBethe
