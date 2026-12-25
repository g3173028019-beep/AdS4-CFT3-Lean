import AdS4CFT3.MellinOddGravitySymbolicSource
import AdS4CFT3.MellinOddGravitySecondExcited
/-! # Symbolic Mellin primary spectrum for every fixed spin and radial gap
This is a single charge expression, with a rational germ at infinity, for each
pair of radial and spin indices. Evaluating it at every physical p=2b+3 recovers
the tree coefficient obtained from the actual contours and Mack matrices.
Outside the physical charge lattice it is a mathematical continuation only. -/
namespace AdS4CFT3.MellinOddGravitySymbolicSpectrum
open Finset Filter Polynomial Asymptotics
open MellinKKChargeAlgebra (Profile)
open MellinOddGravitySymbolicSource (rising)
open MellinOddGravitySecondBlocks (W hr θ mag bb evalP)
open MellinOddGravityMackIntegral (mesh node moment)
open MellinOddGravityFirstExcited (p)
noncomputable section
theorem hrQ (i J:ℕ):Profile (fun z=>hr z i J):=by unfold hr W;dsimp only;base_profile
theorem mgQ {F:ℚ→ℚ}(h:Profile F)(J d:ℕ):Profile (fun z=>mag (F z) J d):=by unfold mag;dsimp only;source_profile
theorem mr (x:ℚ)(n:ℕ):MellinEvenKKMackQ.r x n=MellinOddGravityJetQ.R n x:=by induction n with
  | zero=>rfl
  | succ n ih=>rw [MellinEvenKKMackQ.r,MellinOddGravityJetQ.R,ih]
theorem valQ {H E T V:ℚ→ℚ}(h:Profile H)(e:Profile E)(t:Profile T)(v:Profile V)(J:ℕ):
    Profile (fun z=>MellinEvenKKMackQ.value (H z) (E z) (T z) (V z) J):=by
  unfold MellinEvenKKMackQ.value;apply MellinKKChargeAlgebra.sum;intro n hn
  apply MellinKKChargeAlgebra.times
  · unfold MellinEvenKKMackQ.wQ MellinEvenKKMackQ.waveQ;simp only [mr];source_profile
  · apply MellinKKChargeAlgebra.sum;intro k hk
    unfold MellinEvenKKMackQ.aQ MellinEvenKKMackQ.fQ;dsimp only;simp only [mr];source_profile
theorem profile_congr {F G:ℚ→ℚ}(q:F=ᶠ[atTop]G)(h:Profile G):Profile F:=by
  obtain ⟨P,Q,n,e⟩:=h;exact ⟨P,Q,n,(q.and e).mono fun _ v=>v.1.trans v.2⟩
theorem blockQ (i J d n:ℕ):Profile (fun z=>bb z i J d n):=by
  have a:Profile (fun z=>θ z i):=by unfold θ;base_profile
  unfold bb;dsimp only;apply MellinKKChargeAlgebra.times (MellinKKChargeAlgebra.times (hrQ i J) (mgQ a J d))
  unfold mesh;apply MellinKKChargeAlgebra.sum;intro k hk
  apply MellinKKChargeAlgebra.times
  · unfold MellinEvenKKNewton.newton;apply MellinKKChargeAlgebra.div _ (MellinKKChargeAlgebra.cn _)
    apply MellinKKChargeAlgebra.sum;intro m hm;apply MellinKKChargeAlgebra.times (MellinKKChargeAlgebra.cn _)
    have e:∀ᶠ z:ℚ in atTop,evalP (θ z i) J d (-(θ z i+d)/2-m)=
        MellinEvenKKMackQ.value (3/2) (3/2-(2*θ z i+J)) (2*(θ z i+d)) (-(θ z i+d)/2-m) J:=by
      filter_upwards [eventually_gt_atTop (0:ℚ)] with z hz
      exact (MellinOddGravitySecondBlocks.eval_eq (by unfold θ;linarith [Nat.cast_nonneg (α:=ℚ) i]) J d _).symm
    apply profile_congr e
    apply valQ <;>base_profile
  · unfold moment;source_profile
def solution (z:ℚ)(q l:ℕ):ℚ:=
    (MellinOddGravitySymbolicSource.Q z q (2*l)-
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),solution z i j*bb z i (2*j) (q-i) (2*l))-
    (∑j:Fin l,solution z q j*bb z q (2*j) 0 (2*l)))/hr z q (2*l)
termination_by (q,l)
decreasing_by
  all_goals first | apply Prod.Lex.left;exact Fin.is_lt _ | apply Prod.Lex.right;exact Fin.is_lt _
theorem physical (b q l:ℕ):solution (p b) q l=MellinOddGravitySpectrum.solve b q l:=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q iq=>
    induction l using Nat.strong_induction_on with
    | ind l il=>
      rw [solution,MellinOddGravitySecondExcited.relative,MellinOddGravitySymbolicSource.physical]
      have e (i:Fin q)(j:ℕ):solution (p b) i j=MellinOddGravitySpectrum.solve b i j:=iq i i.isLt j
      have u (j:Fin l):solution (p b) q j=MellinOddGravitySpectrum.solve b q j:=il j j.isLt
      simp only [e,u]
theorem symbolic (q l:ℕ):Profile (fun z=>solution z q l):=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q iq=>
    induction l using Nat.strong_induction_on with
    | ind l il=>
      conv in (fun z=>_) => intro z;rw [solution]
      apply MellinKKChargeAlgebra.div _ (hrQ q (2*l))
      apply MellinKKChargeAlgebra.sub
      · apply MellinKKChargeAlgebra.sub (MellinOddGravitySymbolicSource.symbolic q (2*l))
        apply MellinKKChargeAlgebra.sum;intro i _;apply MellinKKChargeAlgebra.sum;intro j _
        exact MellinKKChargeAlgebra.times (iq i i.isLt j) (blockQ ..)
      · apply MellinKKChargeAlgebra.sum;intro j _;exact MellinKKChargeAlgebra.times (il j j.isLt) (blockQ ..)
theorem pt:Tendsto p atTop atTop:=by
  unfold p;exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:0<(2:ℚ))).atTop_add (tendsto_const_nhds (x:=(3:ℚ)))
/-- Every fixed spin/radial OPE ratio has a single rational leading power or is
eventually zero. No finite data have been fitted and no uniform-in-gap claim is made. -/
theorem high_charge (q l:ℕ):(∀ᶠ b in atTop,MellinOddGravitySpectrum.solve b q l=0) ∨
    ∃c:ℚ,∃d:ℤ,c≠0 ∧ (fun b=>MellinOddGravitySpectrum.solve b q l)~[atTop](fun b=>c*p b^d):=by
  rcases MellinKKChargeAlgebra.leading (symbolic q l) with z|⟨c,d,n,e⟩
  · left;simpa only [physical] using pt.eventually z
  · right;refine ⟨c,d,n,?_⟩
    simpa only [Function.comp_def,physical] using e.comp_tendsto pt
/-- Agreement with all sufficiently large physical odd charges uniquely determines
the rational germ, but does not claim a physical even-charge monodromy. -/
theorem unique {F:ℚ→ℚ}(h:Profile F)(q l:ℕ)(E:∀ᶠ b in atTop,F (p b)=MellinOddGravitySpectrum.solve b q l):
    F=ᶠ[atTop](fun z=>solution z q l):=by
  apply MellinKKChargeAlgebra.rigid h (symbolic q l)
  rw [frequently_atTop]
  intro t;obtain ⟨b,⟨v,e⟩⟩:=(E.and (pt.eventually (eventually_ge_atTop t))).exists
  exact ⟨p b,e,(physical ..).symm ▸ v⟩
#print axioms physical
#print axioms high_charge
#print axioms unique
end
end AdS4CFT3.MellinOddGravitySymbolicSpectrum
