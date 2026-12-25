import AdS4CFT3.TwistedFlavorGenuine
import AdS4CFT3.TwistedGeneralLevelPositive
/-! # Weyl-inequivalent center partners of genuine split-flavor vacua
The on-shell scalar is written with the physical Jacobian; this is only
equal to the ordinary four-flavor definition when the Bethe products are
one. Its homogeneity under any common nonzero rotation is proved separately. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Chamber Chamber.Homotopy Physical Abelian
def satHandle {N:ℕ}(k:ℕ)(Y:Four)(z:Point N):ℂ:=(-1:ℂ)^(N^2)*(jMatrix k (pairScore Y z)).det^2*(∏i,∏j,fourMatter Y z i j)/(denominator z)^2
theorem satOnShell {N k:ℕ}{τ:ℂ}{Y:Four}{z:Point N}(sol:∀u,fourRows k τ Y z u=1):
    fourHandle k τ Y z=satHandle k Y z:=by
  have d:Matrix.diagonal (fourRows k τ Y z)=(1:Matrix (Cartan N) (Cartan N) ℂ):=by
    ext i j;by_cases e:i=j <;>simp [Matrix.diagonal_apply,Matrix.one_apply,e,sol]
  simp only [fourHandle,satHandle,ordinaryFour,d,one_mul]
theorem centerRows {N k:ℕ}(τ:ℂ)(Y:Four)(z:Point N){u:ℂ}(nu:u≠0)(i:Cartan N):
    fourRows k τ Y (centerRotate u z) i=u^k*fourRows k τ Y z i:=by
  cases i with
  | inl i=>
    change (u*z (low i))^k*(∏j,scattering Y (centerRotate u z (high j)/centerRotate u z (low i)))=u^k*(z (low i)^k*(∏j,scattering Y (z (high j)/z (low i))))
    simp_rw [rotate_ratio z nu];rw [mul_pow,mul_assoc]
  | inr j=>
    change τ*((u*z (high j))^k*(∏i,scattering Y (centerRotate u z (high j)/centerRotate u z (low i))))=u^k*(τ*(z (high j)^k*(∏i,scattering Y (z (high j)/z (low i)))))
    simp_rw [rotate_ratio z nu];rw [mul_pow];ring
theorem satRotate {N k:ℕ}(Y:Four)(z:Point N){u:ℂ}(nu:u≠0):
    satHandle k Y (centerRotate u z)=satHandle k Y z:=by
  have m(i j:Fin N):fourMatter Y (centerRotate u z) i j=u^4*fourMatter Y z i j:=by unfold fourMatter centerRotate;ring
  have c(i:Fin N):(centerRotate u z (low i)*centerRotate u z (high i))^N=(u^2)^N*(z (low i)*z (high i))^N:=by
    rw [←mul_pow];congr 1;unfold centerRotate;ring
  have v(i j:Fin N):vectorAt (centerRotate u z) i j=vectorAt z i j:=by by_cases h:i=j <;>simp [vectorAt,h,rotate_ratio z nu]
  have d:denominator (centerRotate u z)=u^(2*N*N)*denominator z:=by
    unfold denominator cartanAt;simp_rw [c,v,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul];ring
  have M:(∏i,∏j,fourMatter Y (centerRotate u z) i j)=(u^(2*N*N))^2*(∏i,∏j,fourMatter Y z i j):=by
    simp_rw [m,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul];rw [show 4*N*N=2*N*N*2 by ring]
  have g:pairScore Y (centerRotate u z)=pairScore Y z:=by funext i j;unfold pairScore;rw [rotate_ratio z nu]
  unfold satHandle;rw [g,d,M,mul_pow,mul_left_comm _ ((u^(2*N*N))^2),mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ nu))]
theorem sumNonzero {N:ℕ}(hN:0<N){m t:ℝ}{w:Point N}(S:mState m t w): (∑i:Fin N,hol w (low i))≠0:=by
  have ang:=stateAngles (abs_nonneg m) (state_abs.mpr S)
  have b:height |m|≤Real.pi/4:=by unfold height;linarith [abs_nonneg m]
  have e:(∑i:Fin N,hol w (low i)).re<0:=by
    rw [Complex.re_sum];apply Finset.sum_neg _ ⟨⟨0,hN⟩,mem_univ _⟩
    intro i _;have a:=ang i;unfold apart at a;unfold hol;rw [Complex.exp_re]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _);apply Real.cos_neg_of_pi_div_two_lt_of_lt <;>linarith [a.1,a.2,Real.pi_pos]
  intro eq;rw [eq,Complex.zero_re] at e;exact lt_irrefl _ e
theorem rotatedCanonical {N k:ℕ}(hk:0<k){m:ℝ}{w:Point N}(S:mState m (levelTime k hk) w):
    let v:=hol (shiftPoint (levelShift k) w)
    (∀u,fourRows k 1 (fug (mass m)) v u=1) ∧ fourHandle k 1 (fug (mass m)) v=satHandle k (fug (mass m)) (hol w):=by
  intro v
  have h:space m (shiftPoint (levelShift k) w):=shiftedSpace S.1 _
  have sol:∀u,fourRows k 1 (fug (mass m)) v u=1:=by rw [fourRows_chart];exact canonicalSol h (shiftedLog hk S)
  refine ⟨sol,?_⟩;rw [satOnShell sol];dsimp only [v];rw [shifted_hol,satRotate _ _ (Complex.exp_ne_zero _)]
theorem orbit_family (N k:ℕ)(hN:0<N)(hk:0<k){m:ℝ}(hm:|m|<Real.pi/2):
    ∃(z:rootsOfUnity k ℂ→Point N)(H:ℂ),H≠0 ∧ (∀a,(∀u,fourRows k 1 (fug (mass m)) (z a) u=1) ∧ fourHandle k 1 (fug (mass m)) (z a)=H) ∧
      ∀a b,∀g q:Weyl N,act g (z a)=act q (z b)→a=b:=by
  obtain ⟨w,S,_⟩:=everyFlavor N hm (levelTime k hk)
  let v:=hol (shiftPoint (levelShift k) w)
  have sol:= (rotatedCanonical hk S).1
  have H:fourHandle k 1 (fug (mass m)) v≠0:=actualHandle hk (shiftedSpace S.1 _) (canonicalSol (shiftedSpace S.1 _) (shiftedLog hk S)) (levelSeparated hk S)
  have nz:(∑i:Fin N,v (low i))≠0:=by dsimp [v,hol,shiftPoint];simp_rw [Complex.exp_add];rw [←Finset.sum_mul];exact mul_ne_zero (sumNonzero hN S) (Complex.exp_ne_zero _)
  refine ⟨fun a=>centerRotate (a.val:ℂ) v,_,H,?_,?_⟩
  · intro a;have n:=Units.ne_zero a.val
    have p:(a.val:ℂ)^k=1:=congrArg (fun z:ℂˣ=>(z:ℂ)) a.property
    have zsol:∀u,fourRows k 1 (fug (mass m)) (centerRotate (a.val:ℂ) v) u=1:=by intro u;rw [centerRows _ _ _ n,p,one_mul];exact sol u
    exact ⟨zsol,by rw [satOnShell zsol,satRotate _ _ n,satOnShell sol]⟩
  · intro a b g q e;apply Subtype.ext;apply Units.ext;exact distinct_rotations nz e
#print axioms orbit_family
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

