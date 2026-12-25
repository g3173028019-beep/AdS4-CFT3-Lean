import AdS4CFT3.TwistedIndependentMatter
/-! # Equal positive weights for a genuine two-parameter family of Weyl-inequivalent vacua
Positivity is proved for the original complex genus-three weight at its
shifted on-shell representative. It is not a positivity theorem for the
complete index or other branches. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Finset Set Chamber Chamber.Homotopy Physical
theorem coeffFlip (p:Region)(z:ℂ):coeff p (Chamber.flip z)= -starRingEnd ℂ (coeff p z):=by
  have E(c:ℝ):pole c (Chamber.flip z)= -starRingEnd ℂ (pole c z):=by unfold pole Chamber.flip bar;simp only [Complex.sinh_neg,Complex.sinh_conj,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I];ring
  have C:Complex.cosh (Chamber.flip z)=starRingEnd ℂ (Complex.cosh z):=by rw [Chamber.flip,Complex.cosh_neg,bar,Complex.cosh_conj]
  unfold coeff;rw [C,E,E,map_sub,map_div₀,map_div₀];ring
theorem detReal {N k:ℕ}{p:Region}{w:Point N}(h:space p w)(pair:w=reflect w):
    starRingEnd ℂ (jMatrix k (pairScore (fug (lift p)) (hol w))).det=(jMatrix k (pairScore (fug (lift p)) (hol w))).det:=by
  let g:=pairScore (fug (lift p)) (hol w)
  have E(i j:Fin N):g i j=coeff p (dif w i j):=by unfold g pairScore;rw [holRat,score_slope (h i j)]
  have reflection(i j:Fin N):dif w j i=Chamber.flip (dif w i j):=by calc
    dif w j i=dif (reflect w) j i:=congrArg (fun u=>dif u j i) pair
    _=_:=dif_reflect w j i
  have G(i j:Fin N):starRingEnd ℂ (g i j)= -g j i:=by rw [E,E,reflection i j,coeffFlip,neg_neg]
  have mat:(starRingEnd ℂ).mapMatrix (jMatrix k g)=(jMatrix k g).submatrix (exch N) (exch N):=by ext u v;exact Strip.conjugateJacEntry g G u v
  change starRingEnd ℂ (jMatrix k g).det=(jMatrix k g).det;rw [RingHom.map_det,mat,Matrix.det_submatrix_equiv_self]
theorem holPaired {N:ℕ}{w:Point N}(P:w=reflect w):hol w=paired (fun i=>hol w (low i)):=by
  funext u;cases u with
  | inl i=>rfl
  | inr i=>
    have F:w (high i)=bar (w (low i))+period:=congrFun P (high i)
    change Complex.exp (w (high i))=starRingEnd ℂ (Complex.exp (w (low i)))
    rw [F,Complex.exp_add]
    have per:Complex.exp period=1:=Complex.exp_eq_one_iff.mpr ⟨1,by simp [period]⟩
    rw [per,mul_one];exact Complex.exp_conj _
theorem pairedAngles {N:ℕ}{p:Region}{w:Point N}(sp:space p w)(P:w=reflect w)(i:Fin N):allowed p (2*apart w i):=by
  have F:w (high i)=bar (w (low i))+period:=congrFun P (high i)
  have E:=sp i i;change lower p< -(w (high i)-w (low i)).im ∧ -(w (high i)-w (low i)).im<upper p at E
  rw [F] at E;simp [bar,period,Complex.mul_im] at E;constructor <;>unfold apart <;>linarith [E.1,E.2]
theorem pairedSatNonneg {N k:ℕ}{p:Region}{w:Point N}(sp:space p w)(P:w=reflect w):
    ∃v:ℝ,0≤v ∧ Strip.satHandle k (fug (lift p)) (hol w)=(v:ℂ):=by
  let x:=fun i=>hol w (low i)
  let D:ℂ:=(jMatrix k (pairScore (fug (lift p)) (hol w))).det
  let V:=denominator (hol w)
  have Dj:(D.re:ℂ)=D:=Complex.conj_eq_iff_re.mp (detReal sp P)
  have Vj:(V.re:ℂ)=V:=by apply Complex.conj_eq_iff_re.mp;dsimp only [V];rw [holPaired P];exact Strip.realPairedDenominator x
  obtain ⟨r,r0,H⟩:=signedMatter (pairedAngles sp P)
  have A:(-1:ℂ)^(N^2)*(∏i,∏j,fourMatter (fug (lift p)) (hol w) i j)=(r:ℂ):=by simpa only [←holPaired P] using H
  refine ⟨D.re^2*r/V.re^2,by positivity,?_⟩
  unfold Strip.satHandle;change (-1:ℂ)^(N^2)*D^2*_ / V^2=_
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,Dj,Vj,←A];ring
theorem pairedSumNz {N:ℕ}(hN:0<N){p:Region}{w:Point N}(sp:space p w)(P:w=reflect w):
    (∑i:Fin N,hol w (low i))≠0:=by
  have E:(∑i:Fin N,hol w (low i)).re<0:=by
    rw [Complex.re_sum];apply Finset.sum_neg _ ⟨⟨0,hN⟩,mem_univ _⟩;intro i _
    have a:=angles (pairedAngles sp P i);unfold apart at a;unfold hol;rw [Complex.exp_re]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _);apply Real.cos_neg_of_pi_div_two_lt_of_lt <;>linarith [a.1,a.2,Real.pi_pos]
  intro eq;rw [eq,Complex.zero_re] at E;exact lt_irrefl _ E
theorem actualPositive {N k:ℕ}{p:Region}(hk:0<k){w:Point N}(S:mState p (levelTime k hk) w):
    let z:=hol (shiftPoint (levelShift k) w)
    ∃H:ℝ,0<H ∧ fourHandle k 1 (fug (lift p)) z=(H:ℂ):=by
  intro z;have v:=shiftedSpace S.1 (levelShift k);have sol:=canonicalSol v (shiftedLog hk S)
  have eq:∀u,fourRows k 1 (fug (lift p)) z u=1:=by rw [fourRows_chart];exact sol
  have nz:fourHandle k 1 (fug (lift p)) z≠0:=actualHandle hk v sol (levelSeparated hk S)
  obtain ⟨H,h,Hs⟩:=pairedSatNonneg (k:=k) S.1 (statePaired S)
  have E:fourHandle k 1 (fug (lift p)) z=(H:ℂ):=by rw [Strip.satOnShell eq];dsimp only [z];rw [shifted_hol,Strip.satRotate _ _ (Complex.exp_ne_zero _)];exact Hs
  rw [E,Complex.ofReal_ne_zero] at nz;exact ⟨H,lt_of_le_of_ne h nz.symm,E⟩
theorem independentPositiveFamily (N k:ℕ)(hN:0<N)(hk:0<k)(p:Split):
    ∃(z:rootsOfUnity k ℂ→Point N)(H:ℝ),0<H ∧ (∀a,(∀u,fourRows k 1 (fug (lift p)) (z a) u=1) ∧ fourHandle k 1 (fug (lift p)) (z a)=(H:ℂ)) ∧
      ∀a b,∀g q:Weyl N,act g (z a)=act q (z b)→a=b:=by
  obtain ⟨w,S,_⟩:=uniqueStage N p (levelTime k hk)
  let z:=hol (shiftPoint (levelShift k) w)
  obtain ⟨H,h,eq⟩:=actualPositive hk S
  have sol:∀u,fourRows k 1 (fug (lift p)) z u=1:=by rw [fourRows_chart];exact canonicalSol (shiftedSpace S.1 _) (shiftedLog hk S)
  have nz:(∑i:Fin N,z (low i))≠0:=by dsimp [z,hol,shiftPoint];simp_rw [Complex.exp_add];rw [←Finset.sum_mul];exact mul_ne_zero (pairedSumNz hN S.1 (statePaired S)) (Complex.exp_ne_zero _)
  refine ⟨fun a=>centerRotate (a.val:ℂ) z,H,h,?_,?_⟩
  · intro a;have n:=Units.ne_zero a.val
    have pow:(a.val:ℂ)^k=1:=congrArg (fun u:ℂˣ=>(u:ℂ)) a.property
    have zsol:∀u,fourRows k 1 (fug (lift p)) (centerRotate (a.val:ℂ) z) u=1:=by intro u;rw [Strip.centerRows _ _ _ n,pow,one_mul];exact sol u
    refine ⟨zsol,?_⟩;rw [Strip.satOnShell zsol,Strip.satRotate _ _ n,←Strip.satOnShell sol];exact eq
  · intro a b g q e;apply Subtype.ext;apply Units.ext;exact distinct_rotations nz e
#print axioms independentPositiveFamily
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
