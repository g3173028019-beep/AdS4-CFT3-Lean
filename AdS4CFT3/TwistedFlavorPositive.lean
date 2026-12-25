import AdS4CFT3.TwistedFlavorPairedMatter
import AdS4CFT3.TwistedFlavorCenterFamily
/-! # Positive canonical genus-three handle away from equal fugacities
The shifted k-level representative need not itself be conjugate-paired.
We first remove the on-shell Jacobian row factors and cancel the homogeneous
common rotation. On the reflected pre-shift state the *deformed* Jacobian
has real determinant, both signed matter arrays are positive, and the
Cartan/vector denominator has real square. This does not assign a phase to
other chambers or suppress destructive interference in the complete index. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Chamber Chamber.Homotopy Physical
private theorem scatterFlip (a:ℂ):scatter (Complex.exp (Chamber.flip a))= -starRingEnd ℂ (scatter (Complex.exp a)):=by
  have f:Complex.exp (Chamber.flip a)=(starRingEnd ℂ (Complex.exp a))⁻¹:=by rw [Chamber.flip,bar,Complex.exp_neg,Complex.exp_conj]
  rw [f,scatter_reciprocal (by simp [Complex.exp_ne_zero]),scatter_conj,neg_neg]
theorem slopeFlip (m:ℝ)(z:ℂ):slope m (Chamber.flip z)= -starRingEnd ℂ (slope m z):=by
  have p:Chamber.flip (z+imShift m)=Chamber.flip z+imShift m:=by unfold Chamber.flip bar imShift;simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I];ring
  have q:Chamber.flip (z-imShift m)=Chamber.flip z-imShift m:=by unfold Chamber.flip bar imShift;simp only [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I];ring
  simp only [slope,←p,←q,scatterFlip,map_div₀,map_add,map_ofNat];ring
private theorem abstractEntry {N k:ℕ}(g:Fin N→Fin N→ℂ)(G:∀i j,starRingEnd ℂ (g i j)= -g j i)(u v:Cartan N):
    starRingEnd ℂ (jMatrix k g u v)=jMatrix k g (exch N u) (exch N v):=by
  cases u <;>cases v <;>simp [jMatrix,exch,apply_ite,map_sub,map_add,map_sum,G,Finset.sum_neg_distrib] <;>split_ifs <;>simp_all [sub_eq_add_neg]
theorem detReal {N k:ℕ}{m t:ℝ}{w:Point N}(S:mState m t w):
    starRingEnd ℂ (jMatrix k (pairScore (fug (mass m)) (hol w))).det=(jMatrix k (pairScore (fug (mass m)) (hol w))).det:=by
  let g:=pairScore (fug (mass m)) (hol w)
  have h(i j:Fin N):g i j=slope m (dif w i j):=by unfold g pairScore;rw [holRat,score_slope (S.1 i j)]
  have reflection(i j:Fin N):dif w j i=Chamber.flip (dif w i j):=by calc
    dif w j i=dif (reflect w) j i:=congrArg (fun u=>dif u j i) (statePaired S)
    _=_:=dif_reflect w j i
  have G(i j:Fin N):starRingEnd ℂ (g i j)= -g j i:=by rw [h,h,reflection i j,slopeFlip,neg_neg]
  have mat:(starRingEnd ℂ).mapMatrix (jMatrix k g)=(jMatrix k g).submatrix (exch N) (exch N):=by
    ext u v;change starRingEnd ℂ (jMatrix k g u v)=jMatrix k g (exch N u) (exch N v)
    exact abstractEntry g G u v
  change starRingEnd ℂ (jMatrix k g).det=(jMatrix k g).det;rw [RingHom.map_det,mat,Matrix.det_submatrix_equiv_self]
theorem holPaired {N:ℕ}{m t:ℝ}{w:Point N}(S:mState m t w):hol w=paired (fun i=>hol w (low i)):=by
  funext u;cases u with
  | inl i=>rfl
  | inr i=>
    change Complex.exp (w (high i))=starRingEnd ℂ (Complex.exp (w (low i)))
    rw [stateHigh S i,Complex.exp_add]
    have per:Complex.exp period=1:=Complex.exp_eq_one_iff.mpr ⟨1,by simp [period]⟩
    rw [per,mul_one];exact Complex.exp_conj _
private theorem denReal {N:ℕ}(x:Fin N→ℂ):starRingEnd ℂ (denominator (paired x))=denominator (paired x):=by
  have V(i j:Fin N):starRingEnd ℂ (vectorAt (paired x) i j)=vectorAt (paired x) i j:=by
    by_cases h:i=j
    · simp [vectorAt,h]
    · change starRingEnd ℂ (if i=j then 1 else (1-x j/x i)*(1-starRingEnd ℂ (x j)/starRingEnd ℂ (x i)))=_
      simp [h,vectorAt,paired,low,high,map_mul,map_sub,map_div₀,mul_comm]
  have C:starRingEnd ℂ (cartanAt (paired x))=cartanAt (paired x):=by simp [cartanAt,paired,low,high,map_mul,map_pow,map_prod,mul_comm]
  unfold denominator;rw [map_mul,C];simp only [map_prod,V]
theorem sat_nonnegative {N k:ℕ}{m t:ℝ}{w:Point N}(S:mState m t w):
    ∃v:ℝ,0≤v ∧ satHandle k (fug (mass m)) (hol w)=(v:ℂ):=by
  let x:=fun i=>hol w (low i)
  let D:ℂ:=(jMatrix k (pairScore (fug (mass m)) (hol w))).det
  let V:=denominator (hol w)
  have Dj:(D.re:ℂ)=D:=Complex.conj_eq_iff_re.mp (detReal S)
  have Vj:(V.re:ℂ)=V:=by apply Complex.conj_eq_iff_re.mp;dsimp only [V];rw [holPaired S];exact denReal x
  obtain ⟨p,pp,P⟩:=signedMatter_positive S
  have H:(-1:ℂ)^(N^2)*(∏i,∏j,fourMatter (fug (mass m)) (hol w) i j)=(p:ℂ):=by simpa only [←holPaired S] using P
  refine ⟨D.re^2*p/V.re^2,by positivity,?_⟩
  unfold satHandle;change (-1:ℂ)^(N^2)*D^2*_ / V^2=_
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,Dj,Vj,←H];ring
theorem actualPositive {N k:ℕ}{m:ℝ}(hk:0<k){w:Point N}(S:mState m (levelTime k hk) w):
    let z:=hol (shiftPoint (levelShift k) w)
    0<(fourHandle k 1 (fug (mass m)) z).re ∧ (fourHandle k 1 (fug (mass m)) z).im=0:=by
  intro z
  have nz:fourHandle k 1 (fug (mass m)) z≠0:=actualHandle hk (shiftedSpace S.1 _) (canonicalSol (shiftedSpace S.1 _) (shiftedLog hk S)) (levelSeparated hk S)
  obtain ⟨a,p,E⟩:=sat_nonnegative (k:=k) S
  have eq:fourHandle k 1 (fug (mass m)) z=(a:ℂ):=(rotatedCanonical hk S).2.trans E
  rw [eq] at nz ⊢;simp only [Complex.ofReal_ne_zero,Complex.ofReal_re,Complex.ofReal_im,and_true] at nz ⊢
  exact lt_of_le_of_ne p nz.symm
theorem positiveFlavorFamily (N k:ℕ)(hN:0<N)(hk:0<k){m:ℝ}(hm:|m|<Real.pi/2):
    ∃(z:rootsOfUnity k ℂ→Point N)(H:ℝ),0<H ∧ (∀a,(∀u,fourRows k 1 (fug (mass m)) (z a) u=1) ∧ fourHandle k 1 (fug (mass m)) (z a)=(H:ℂ)) ∧
      ∀a b,∀g q:Weyl N,act g (z a)=act q (z b)→a=b:=by
  obtain ⟨w,S,_⟩:=everyFlavor N hm (levelTime k hk)
  let z:=hol (shiftPoint (levelShift k) w);let H:=fourHandle k 1 (fug (mass m)) z
  have P:0<H.re ∧ H.im=0:=actualPositive hk S
  have HR:H=(H.re:ℂ):=by apply Complex.ext <;>simp [P.2]
  have sol:= (rotatedCanonical hk S).1
  have nz:(∑i:Fin N,z (low i))≠0:=by dsimp [z,hol,shiftPoint];simp_rw [Complex.exp_add];rw [←Finset.sum_mul];exact mul_ne_zero (sumNonzero hN S) (Complex.exp_ne_zero _)
  refine ⟨fun a=>centerRotate (a.val:ℂ) z,H.re,P.1,?_,?_⟩
  · intro a;have n:=Units.ne_zero a.val
    have p:(a.val:ℂ)^k=1:=congrArg (fun u:ℂˣ=>(u:ℂ)) a.property
    have zsol:∀u,fourRows k 1 (fug (mass m)) (centerRotate (a.val:ℂ) z) u=1:=by intro u;rw [centerRows _ _ _ n,p,one_mul];exact sol u
    refine ⟨zsol,?_⟩;rw [←HR,satOnShell zsol,satRotate _ _ n];exact (satOnShell sol).symm
  · intro a b g q e;apply Subtype.ext;apply Units.ext;exact distinct_rotations nz e
/-- A conjugate-transpose antisymmetric scattering score suffices; no equal-flavor formula. -/
theorem conjugateJacEntry {N k:ℕ}(g:Fin N→Fin N→ℂ)(G:∀i j,starRingEnd ℂ (g i j)= -g j i)(u v:Cartan N):
    starRingEnd ℂ (jMatrix k g u v)=jMatrix k g (exch N u) (exch N v):=abstractEntry g G u v
theorem realPairedDenominator {N:ℕ}(x:Fin N→ℂ):starRingEnd ℂ (denominator (paired x))=denominator (paired x):=denReal x
#print axioms positiveFlavorFamily
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

