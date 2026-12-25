import AdS4CFT3.TwistedBaryonicGenuine
/-! # Positive center orbits with the original individual fugacities
This interface also transports full finite weights under the two independent
within-pair flavor permutations. No flavor ordering is a physical assumption. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Finset Set Chamber Chamber.Homotopy Independent Physical Abelian
def CertFamily (N k:ℕ)(Y:Four):Prop:=∃(z:rootsOfUnity k ℂ→Point N)(H:ℝ),0<H ∧
  (∀j,(∀u,z j u≠0) ∧ (∀u,fourRows k 1 Y (z j) u=1) ∧ regularFour Y (z j) ∧ separated (z j) ∧
    (ordinaryFour k 1 Y (z j)).det≠0 ∧ IsolatedAt (fourSolutions N k 1 Y) (z j) ∧ fourHandle k 1 Y (z j)=(H:ℂ)) ∧
  ∀a b,∀g q:Weyl N,act g (z a)=act q (z b)→a=b
theorem fullFamily (N k:ℕ)(hN:0<N)(hk:0<k)(p:Region){η:ℝ}(he:allowed p η):CertFamily N k (fug (fullMass p η)):=by
  have t0:0<(levelTime k hk:ℝ):=inv_pos.mpr (by exact_mod_cast hk)
  obtain ⟨w,S,_⟩:=threeFlavorState N p t0 he
  let Y:=fug (fullMass p η); let z:=hol (physicalPoint k η w)
  obtain ⟨H,h,Hv⟩:=positiveHandle hk S
  have sol:=physical_equations hk S
  have v(i:Fin N):z (low i)=hol w (low i)*Complex.exp (levelShift k-Strip.imShift (η/2)):=by
    change Complex.exp (w (low i)+levelShift k-Strip.imShift (η/2))=Complex.exp (w (low i))*_
    rw [←Complex.exp_add];congr 1;ring
  have nz:(∑i:Fin N,z (low i))≠0:=by simp_rw [v,←Finset.sum_mul];exact mul_ne_zero (pairedSumNz hN S.1 (reflection S)) (Complex.exp_ne_zero _)
  refine ⟨fun a=>centerRotate (a.val:ℂ) z,H,h,?_,?_⟩
  · intro j;have n:=Units.ne_zero j.val;have pow:(j.val:ℂ)^k=1:=congrArg (fun u:ℂˣ=>(u:ℂ)) j.property
    let V:=centerRotate (j.val:ℂ) z
    have cc:∀u,V u≠0:=fun _=>mul_ne_zero n (Complex.exp_ne_zero _)
    have rr:∀u,fourRows k 1 Y V u=1:=by intro u;dsimp only [V];rw [Strip.centerRows _ _ _ n,pow,one_mul];exact sol u
    have eq:fourHandle k 1 Y V=(H:ℂ):=by rw [Strip.satOnShell rr];dsimp only [V];rw [Strip.satRotate _ _ n,←Strip.satOnShell sol];exact Hv
    obtain ⟨R,sep,det,iso⟩:=activeConsequences (fug_nz _) cc (by rw [eq,Complex.ofReal_ne_zero];exact h.ne') rr
    exact ⟨cc,rr,R,sep,det,iso,eq⟩
  · intro a b g q e;apply Subtype.ext;apply Units.ext;exact distinct_rotations nz e
def PairPerm (Y Z:Four):Prop:=
  ((Y 0=Z 0 ∧ Y 1=Z 1) ∨ (Y 0=Z 1 ∧ Y 1=Z 0)) ∧ ((Y 2=Z 2 ∧ Y 3=Z 3) ∨ (Y 2=Z 3 ∧ Y 3=Z 2))
private theorem permScatter {Y Z:Four}(h:PairPerm Y Z)(r:ℂ):scattering Y r=scattering Z r:=by
  rcases h.1 with ⟨e,f⟩|⟨e,f⟩ <;>rcases h.2 with ⟨x,y⟩|⟨x,y⟩ <;>simp [scattering,numer,denom,e,f,x,y,mul_comm,mul_left_comm,mul_assoc]
private theorem permScore {Y Z:Four}(h:PairPerm Y Z)(r:ℂ):score Y r=score Z r:=by
  rcases h.1 with ⟨e,f⟩|⟨e,f⟩ <;>rcases h.2 with ⟨x,y⟩|⟨x,y⟩ <;>simp only [score,logPrime,e,f,x,y] <;>ring
theorem permRows {N k:ℕ}{Y Z:Four}(h:PairPerm Y Z)(z:Point N):fourRows k 1 Y z=fourRows k 1 Z z:=by
  funext u;cases u <;>simp only [fourRows,permScatter h]
theorem permHandle {N k:ℕ}{Y Z:Four}(h:PairPerm Y Z)(z:Point N):fourHandle k 1 Y z=fourHandle k 1 Z z:=by
  have J:pairScore Y z=pairScore Z z:=by funext i j;exact permScore h _
  have M(i j):fourMatter Y z i j=fourMatter Z z i j:=by
    rcases h.1 with ⟨e,f⟩|⟨e,f⟩ <;>rcases h.2 with ⟨x,y⟩|⟨x,y⟩ <;>simp only [fourMatter,e,f,x,y] <;>ring
  simp only [fourHandle,ordinaryFour,permRows h,J,M]
theorem transportFamily {N k:ℕ}{Y Z:Four}(h:PairPerm Y Z)(nz:∀j,Z j≠0)(F:CertFamily N k Y):CertFamily N k Z:=by
  obtain ⟨z,H,hH,E,U⟩:=F;refine ⟨z,H,hH,?_,U⟩;intro j
  obtain ⟨n,r,_,_,_,_,v⟩:=E j
  have R:∀u,fourRows k 1 Z (z j) u=1:=by rw [←permRows h];exact r
  have V:fourHandle k 1 Z (z j)=(H:ℂ):=by rw [←permHandle h];exact v
  obtain ⟨re,sep,det,iso⟩:=activeConsequences nz n (by rw [V,Complex.ofReal_ne_zero];exact hH.ne') R
  exact ⟨n,R,re,sep,det,iso,V⟩
#print axioms fullFamily
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
