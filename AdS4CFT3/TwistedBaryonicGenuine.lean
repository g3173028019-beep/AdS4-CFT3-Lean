import AdS4CFT3.TwistedBaryonicContinuation
import AdS4CFT3.TwistedBaryonicDictionary
import AdS4CFT3.TwistedIndependentPositive
import AdS4CFT3.TwistedFourIsolation
/-! # The fixed-topological-fugacity, three-angle *physical* vacuum and its weight
For every allowed baryonic η and independent splittings α,β, the selected
branch has a strictly positive original genus-three handle. Its deformed
gauge representative and auxiliary topological phase are undone explicitly;
the final equations have τ=1. The kernel conditions are imposed on all
finite Cartan entries, not just on a trial density. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Finset Set Chamber Chamber.Homotopy Independent Physical Abelian
private theorem lifted_sep {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:State p (levelTime k hk) η w):separated w:=by
  have lo:Function.Injective (w∘low):=by
    intro i j e;change w (low i)=w (low j) at e
    have g:logBAE p k w (low i)=logBAE p k w (low j):=by
      change (k:ℂ)*w (low i)+(∑l,logChi p (w (high l)-w (low i)))=(k:ℂ)*w (low j)+(∑l,logChi p (w (high l)-w (low j)));rw [e]
    rw [baseLog hk S,baseLog hk S] at g
    have per:period≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have G:(canonical (low i):ℂ)*period=(canonical (low j):ℂ)*period:=by
      change _ + _ + (k:ℂ)*Strip.imShift (η/2)=_ + _ + (k:ℂ)*Strip.imShift (η/2) at g;linear_combination g
    have Q:canonical (low i)=canonical (low j):=by exact_mod_cast mul_right_cancel₀ per G
    change -((i:ℕ):ℤ)= -((j:ℕ):ℤ) at Q;apply Fin.ext;omega
  refine ⟨lo,?_⟩;intro i j e;change w (high i)=w (high j) at e
  rw [highEq S i,highEq S j] at e;exact lo ((starRingEnd ℂ).injective (add_right_cancel e))
private theorem stripInj {x y:ℂ}(a:x.im∈Set.Ioo 0 (2*Real.pi))(b:y.im∈Set.Ioo 0 (2*Real.pi))(F:Complex.exp x=Complex.exp y):x=y:=by
  have c:Homotopy.center.im=Real.pi:=by simp [Homotopy.center,Complex.mul_im]
  apply sub_left_injective (b:=Homotopy.center)
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
  · rw [Complex.sub_im,c];linarith [a.1]
  · rw [Complex.sub_im,c];linarith [a.2]
  · rw [Complex.sub_im,c];linarith [b.1]
  · rw [Complex.sub_im,c];linarith [b.2]
  · rw [Complex.exp_sub,Complex.exp_sub,F]
theorem sepHol {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:State p (levelTime k hk) η w):separated (hol w):=by
  constructor
  · intro i j e;apply (lifted_sep hk S).1;exact stripInj (chart S _) (chart S _) e
  · intro i j e;apply (lifted_sep hk S).2;exact stripInj (chart S _) (chart S _) e
theorem holDress {N k:ℕ}(η:ℝ)(w:Point N):
    hol (physicalPoint k η w)=move (Strip.phaseM η) (centerRotate (Strip.phaseM (-(η/2))) (hol (shiftPoint (levelShift k) w))):=by
  funext u;cases u with
  | inl i=>
    change Complex.exp (w (low i)+levelShift k-Strip.imShift (η/2))=Strip.phaseM (-(η/2))*Complex.exp (w (low i)+levelShift k)
    rw [Strip.phaseM,←Complex.exp_add];congr 1;unfold Strip.imShift;push_cast;ring
  | inr i=>
    change Complex.exp (w (high i)+levelShift k- -Strip.imShift (η/2))=Strip.phaseM η*(Strip.phaseM (-(η/2))*Complex.exp (w (high i)+levelShift k))
    rw [Strip.phaseM,Strip.phaseM,←Complex.exp_add,←Complex.exp_add];congr 1;unfold Strip.imShift;push_cast;ring
theorem positiveHandle {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:State p (levelTime k hk) η w):
    ∃H:ℝ,0<H ∧ fourHandle k 1 (fug (fullMass p η)) (hol (physicalPoint k η w))=(H:ℂ):=by
  let q:=Strip.phaseM η;let r:=Strip.phaseM (-(η/2));let X:=hol w;let Y:=fug (lift p)
  let U:=centerRotate r (hol (shiftPoint (levelShift k) w))
  have qn:q≠0:=Strip.phase_nz _;have rn:r≠0:=Strip.phase_nz _
  have eq:=physical_equations hk S
  rw [holDress,←mass_dress] at eq ⊢
  have τ:q^k/q^k=(1:ℂ):=div_self (pow_ne_zero _ qn)
  have sol:∀i,fourRows k (q^k) Y U i=1:=by
    have A:=shifted_rows (q:=q) (k:=k) qn (q^k) Y U
    rw [τ] at A;intro i;rw [←A];exact eq i
  have HH:fourHandle k 1 (dress q Y) (move q U)=Strip.satHandle k Y X:=by
    have A:=shifted_handle (q:=q) (k:=k) qn (q^k) Y U;rw [τ,Strip.satOnShell sol] at A
    rw [A];dsimp only [U];rw [Strip.satRotate _ _ rn,shifted_hol,Strip.satRotate _ _ (Complex.exp_ne_zero _)]
  have scoreE:pairScore Y X=fun i j=>coeff p (dif w i j):=by
    funext i j;unfold Y X pairScore;rw [holRat,score_slope (S.1 i j)]
  have det:(jMatrix k (pairScore Y X)).det≠0:=by rw [scoreE];exact det_ne_zero_dissipative (k:=(k:ℝ)) (by exact_mod_cast hk.ne') (fun i j=>dissipative (S.1 i j))
  have nz:Strip.satHandle k Y X≠0:=by
    unfold Strip.satHandle;apply div_ne_zero _ (pow_ne_zero _ (Strip.den_nonzero (fun _=>Complex.exp_ne_zero _) (sepHol hk S)))
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ det))
    exact prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>Strip.matter_nonzero (fun _=>Complex.exp_ne_zero _) (regular_chart S.1) i j
  obtain ⟨H,P,E⟩:=pairedSatNonneg (k:=k) S.1 (reflection S)
  have val:Strip.satHandle k Y X=(H:ℂ):=E
  rw [val,Complex.ofReal_ne_zero] at nz
  exact ⟨H,lt_of_le_of_ne P nz.symm,HH.trans val⟩
theorem activeConsequences {N k:ℕ}{τ:ℂ}{Y:Four}{z:Point N}(yn:∀a,Y a≠0)(nz:∀u,z u≠0)(H:fourHandle k τ Y z≠0)(sol:∀u,fourRows k τ Y z u=1):
    regularFour Y z ∧ separated z ∧ (ordinaryFour k τ Y z).det≠0 ∧ IsolatedAt (fourSolutions N k τ Y) z:=by
  have R:regularFour Y z:=by
    intro i j;apply (scattering_nz yn).mp
    have g:=sol (low i);change z (low i)^k*(∏l,scattering Y (z (high l)/z (low i)))=1 at g
    have n:(∏l,scattering Y (z (high l)/z (low i)))≠0:=by intro e;rw [e,mul_zero] at g;exact zero_ne_one g
    exact prod_ne_zero_iff.mp n j (mem_univ j)
  have det:(ordinaryFour k τ Y z).det≠0:=by intro e;apply H;simp [fourHandle,e]
  have dn:denominator z≠0:=by intro e;apply H;simp [fourHandle,e]
  have vn(i j:Fin N):vectorAt z i j≠0:=(prod_ne_zero_iff.mp ((prod_ne_zero_iff.mp (right_ne_zero_of_mul dn)) i (mem_univ i))) j (mem_univ j)
  have sep:separated z:=by
    constructor <;>intro i j e <;>by_contra bad
    · have V:=vn i j;rw [vectorAt,if_neg bad] at V
      have h:z (low i)=z (low j):=e;rw [←h,div_self (nz _),sub_self,zero_mul] at V;exact V rfl
    · have V:=vn i j;rw [vectorAt,if_neg bad] at V
      have h:z (high i)=z (high j):=e;rw [←h,div_self (nz _),sub_self,mul_zero] at V;exact V rfl
  exact ⟨R,sep,det,isolateFour nz R sol det⟩
def fullActive {N:ℕ}(k:ℕ)(p:Region)(η:ℝ)(v:Point N):Prop:=fullWindow p η v ∧ fullLabel k p η v ∧
  let z:=hol v;let Y:=fug (fullMass p η)
  (∀u,fourRows k 1 Y z u=1) ∧ regularFour Y z ∧ separated z ∧ (ordinaryFour k 1 Y z).det≠0 ∧
    IsolatedAt (fourSolutions N k 1 Y) z ∧ ∃r:ℝ,0<r ∧ fourHandle k 1 Y z=(r:ℂ)
theorem fullPositiveCanonical (N k:ℕ)(hk:0<k)(p:Region){η:ℝ}(he:allowed p η):∃!v:Point N,fullActive k p η v:=by
  have t0:0<(levelTime k hk:ℝ):=inv_pos.mpr (by exact_mod_cast hk)
  obtain ⟨w,S,_⟩:=threeFlavorState N p t0 he
  let v:=physicalPoint k η w;let Y:=fug (fullMass p η)
  have l:=logPhysical hk S;have C:=physical_window k S;have sol:=physical_equations hk S
  obtain ⟨H,p0,Hv⟩:=positiveHandle hk S
  have nz:fourHandle k 1 Y (hol v)≠0:=by rw [Hv,Complex.ofReal_ne_zero];exact p0.ne'
  obtain ⟨reg,sep,det,isol⟩:=activeConsequences (fug_nz _) (fun _=>Complex.exp_ne_zero _) nz sol
  refine ⟨v,⟨C,l,sol,reg,sep,det,isol,H,p0,Hv⟩,?_⟩;intro x e
  exact fullInj p (by exact_mod_cast hk.ne':(k:ℝ)≠0) η e.1 C (funext fun u=>(e.2.1 u).trans (l u).symm)
#print axioms fullPositiveCanonical
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
