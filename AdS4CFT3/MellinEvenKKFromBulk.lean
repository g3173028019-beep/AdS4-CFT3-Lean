import AdS4CFT3.MellinKKContactTransform
/-! # Even 22pp R⁴ weighted anomalous dimensions inferred from the bulk log

At all physical charges and twists, separate the common scalar Barnes
kernel, then use the superblock triangular hierarchy to rule out *all*
positive even spins. The factor 1/2 is the derivative of U^(t/2), not
an adjustable relative normalization between the odd and even branches. -/
namespace AdS4CFT3.MellinEvenKKFromBulk
open Real Finset MellinOddKKChu MellinOddKKAllOPE MellinKKContactTransform
open MellinEvenKKSource MellinEvenKKR4Physical
noncomputable section
theorem hp (b:ℕ):1<ch b:=by unfold ch;linarith [Nat.cast_nonneg (α:=ℝ) b]
theorem et (b r:ℕ):ch (b+r)=T (ch b) r:=by unfold T ch;push_cast;ring
theorem first (k:ℝ)(b r n:ℕ):logRow k b (r+2) n=(raw (ch b) k (sgn b) r*angular b (r+2) n:ℝ):=by
  rw [MellinEvenKKSource.direct];apply congrArg ((↑):ℝ→ℂ)
  have u:h b (r+2)=A (ch b)+r:=by unfold h A;push_cast;ring
  rw [u,Nat.cast_add,Nat.cast_ofNat,source_pol,Nat.factorial_succ,Nat.factorial_succ];push_cast
  unfold raw common w
  field_simp [show (r:ℝ)+1≠0 by positivity,show (r:ℝ)+1+1≠0 by positivity] <;>ring
theorem tree (k:ℝ)(b r:ℕ):treeΓ b (ch b) (ch (b+r)) k=vertex (ch b) k (sgn b) r:=by
  unfold treeΓ vertex;rw [et]
  rw [show (ch b+T (ch b) r+5)/2=ch b+r+5/2 by unfold T;ring,
    show (-ch b+T (ch b) r+2)/2=(r:ℝ)+1 by unfold T;ring,Gamma_nat_eq_factorial,
    show T (ch b) r/2+2=A (T (ch b) r) by rfl,
    show T (ch b) r/2+4=A (T (ch b) r)+2 by unfold A;ring]
  rw [show (2:ℝ)^(ch b+T (ch b) r+25/3)=dy (ch b)*dy (T (ch b) r)*dy (1/3)*256 by
    change dy (ch b+T (ch b) r+25/3)=_
    rw [show ch b+T (ch b) r+25/3=ch b+T (ch b) r+1/3+8 by ring,
      MellinOddKKAllOPE.add,MellinOddKKAllOPE.add,MellinOddKKAllOPE.add];norm_num [dy]]
  unfold C₄ sgn dy;ring
def W (b r:ℕ):ℝ:=let t:=T (ch b) r;128*(t-1)/(3*(t+3)*4^(2*(b+r)+6))
theorem scalar_block (b r:ℕ):let t:=T (ch b) r;
    W b r*Gamma (t+4)/Gamma (A t)^4=MellinKKContactTransform.scalar t:=by
  dsimp only
  have g:1<T (ch b) r:=by unfold T;linarith [hp b,Nat.cast_nonneg (α:=ℝ) r]
  have d (m:ℕ):dy (ch m)=(2:ℝ)^(2*m+2):=by unfold dy;rw [show ch m=((2*m+2:ℕ):ℝ) by unfold ch;push_cast;ring,Real.rpow_natCast]
  have pwr:(4:ℝ)^(2*(b+r)+6)=256*dy (T (ch b) r)^2:=by
    rw [←et,d,←show (2:ℝ)^2=4 by norm_num,←pow_mul,←pow_mul]
    rw [show (2:ℝ)^(2*(2*(b+r)+6))=2^((2*(b+r)+2)*2+8) by congr 1 <;>omega,pow_add];norm_num;ring
  unfold W MellinKKContactTransform.scalar;dsimp only;rw [dnorm _ g,pwr]
  field_simp [(dpos _).ne',(sqrt_pos.mpr pi_pos).ne',(Gamma_pos_of_pos (show 0<A (T (ch b) r) by unfold A;linarith)).ne',
    (show T (ch b) r+3≠0 by linarith)] <;>ring
def diag (b m j:ℕ):ℝ:=let t:=T (ch b) m;let J:=MellinOddKKBulkCut.J j;let L:ℝ:=J;let D:=2*(b+m)+6+J;
  (MellinTwistFourOPE.hf J:ℝ)/(4^D*J.factorial)*
    (128*(t+1)*(t-1)*(t+2*L)*(t+2*L+2)/(3*(t+2)*t*(t+2*L+1)*(t+2*L+3)))/2
theorem diag_pos (b m j:ℕ):0<diag b m j:=by
  have h:1<T (ch b) m:=by unfold T;linarith [hp b,Nat.cast_nonneg (α:=ℝ) m]
  have v:0<T (ch b) m:=by linarith
  have y:0<(MellinTwistFourOPE.hf (MellinOddKKBulkCut.J j):ℝ):=MellinProtectedTower.hf_pos _
  unfold diag;dsimp only;positivity
theorem angl (b m:ℕ):0<angular b (m+2) 0:=by
  have h':0<h b (m+2):=by unfold h ch;positivity
  unfold angular;simp only [Nat.cast_zero,add_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
  exact div_pos (mul_pos (sq_pos_of_pos (Gamma_pos_of_pos h')) (sq_pos_of_pos (Gamma_pos_of_pos h')))
    (Gamma_pos_of_pos (by positivity))
structure Expansion (k:ℝ)(b:ℕ)(scalarPrim:ℕ→ℝ)(higher:ℕ→ℕ→ℝ) where
  block : ℕ→ℕ→ℕ→ℕ→ℝ
  diagonal : ∀m j,block m j m (MellinOddKKBulkCut.J j)=diag b m j
  rows : ∀m n,logRow k b (m+2) n=((MellinOddKKInverse.K (B (ch b))
    (fun i=>MellinKKContactTransform.scalar (T (ch b) i)/2*scalarPrim i) m*
    angular b (m+2) n+∑i∈range (m+1),∑j∈range (n/2+(m-i)),higher i j*block i j m n:ℝ):ℂ)
theorem purity {k:ℝ}{b:ℕ}{f:ℕ→ℝ}{H:ℕ→ℕ→ℝ}(E:Expansion k b f H):
    (∀m j,H m j=0) ∧ (∀r,f r=treeΓ b (ch b) (ch (b+r)) k):=by
  let q:=fun i=>MellinKKContactTransform.scalar (T (ch b) i)/2*f i
  let F:=MellinOddKKInverse.K (B (ch b)) q
  have all (m:ℕ):raw (ch b) k (sgn b) m=F m ∧ ∀j,H m j=0:=by
    induction m using Nat.strong_induction_on with
    | ind m ih=>
      have cut (n:ℕ):raw (ch b) k (sgn b) m*angular b (m+2) n=F m*angular b (m+2) n+
          ∑j∈range (n/2),H m j*E.block m j m n:=by
        have e:=E.rows m n;rw [first] at e;have z:=Complex.ofReal_inj.mp e
        rw [sum_range_succ,show (∑i∈range m,∑j∈range (n/2+(m-i)),H i j*E.block i j m n)=0 by
          apply sum_eq_zero;intro i hi;apply sum_eq_zero;intro j hj;rw [(ih i (mem_range.mp hi)).2 j,zero_mul],
          zero_add,Nat.sub_self,Nat.add_zero] at z
        exact z
      have e:raw (ch b) k (sgn b) m=F m:=by
        apply mul_right_cancel₀ (angl b m).ne';simpa using cut 0
      refine ⟨e,?_⟩;intro j
      induction j using Nat.strong_induction_on with
      | ind j inner=>
        have u:=cut (MellinOddKKBulkCut.J j)
        rw [e,show MellinOddKKBulkCut.J j / 2=j+1 by unfold MellinOddKKBulkCut.J;omega,sum_range_succ,
          show (∑q∈range j,H m q*E.block m q m (MellinOddKKBulkCut.J j))=0 by
            apply sum_eq_zero;intro q hq;rw [inner q (mem_range.mp hq),zero_mul],zero_add,E.diagonal] at u
        exact (mul_eq_zero.mp (by linarith: H m j*diag b m j=0)).resolve_right (diag_pos ..).ne'
  refine ⟨fun m=>(all m).2,?_⟩;intro r
  have e:=transform (ch b) k (sgn b) (hp b) r
  rw [show raw (ch b) k (sgn b)=MellinOddKKInverse.K (B (ch b)) q by funext i;exact (all i).1,
    MellinOddKKInverse.inverse _ (by unfold B;linarith [hp b]),←tree] at e
  apply mul_left_cancel₀ _ e
  exact (div_pos (positive_scalar _ (by unfold T;linarith [hp b,Nat.cast_nonneg (α:=ℝ) r])) (by norm_num)).ne'
#print axioms purity
end
end AdS4CFT3.MellinEvenKKFromBulk
