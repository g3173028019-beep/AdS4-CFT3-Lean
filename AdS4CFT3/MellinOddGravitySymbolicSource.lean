import AdS4CFT3.MellinKKChargeAlgebra
import AdS4CFT3.MellinOddGravitySecondSource
/-! # Symbolic uncut Einstein source with independent external charge z
The charge is now a free rational variable in the normalized angular and radial source,
not a kernel computation restarted from large z-dependent factorials. The physical
odd-charge samples are exactly the direct, normalized Mellin contour residues. -/
namespace AdS4CFT3.MellinOddGravitySymbolicSource
open Finset
open MellinKKChargeAlgebra (Profile)
open MellinOddGravityJetQ (R)
open MellinOddGravityJetCrossing (act w)
open MellinOddGravityFirstExcited (p)
open MellinEvenKKR4Sum (f)
noncomputable section
def B (z:ℚ):ℚ:=(z+3)/2
def a (z:ℚ):ℚ:=(z+4)/2
def c (z:ℚ):ℕ→ℕ→ℚ
  | 0,k=>if k=0 then 1 else 0
  | r+1,0=>MellinOddGravityJetPoles.keep r 0*c z r 0
  | r+1,k+1=>MellinOddGravityJetPoles.keep r (k+1)*c z r (k+1)+(2*(r:ℚ)+B z-k)*c z r k
def wt (z:ℚ)(r k:ℕ):ℚ:=B z*R r (a z)*c z r k*R k (B z)/(f r*R (2*r) (2*B z))
def U (z:ℚ)(r n:ℕ):ℚ:=∑k∈range (r+1),wt z r k*MellinOddGravityDisplacedPole.source (a z+r) (B z+2*r-k) n
def Q (z:ℚ)(r n:ℕ):ℚ:=(act (a z+r) (U z r) n+U z r n)/2
theorem Bp (b:ℕ):B (p b)=MellinOddGravityThresholdU.BQ b:=by unfold B p MellinOddGravityThresholdU.BQ;ring
theorem ap (b:ℕ):a (p b)=MellinOddGravityJetQ.aQ b:=by unfold a p MellinOddGravityJetQ.aQ;ring
theorem cp (b r k:ℕ):c (p b) r k=MellinOddGravityJetPoles.c b r k:=by
  induction r generalizing k with
  | zero=>rfl
  | succ r ih=>cases k <;> simp only [c,MellinOddGravityJetPoles.c,ih,Bp,MellinOddGravityJetPoles.lift]
theorem up (b r:ℕ):U (p b) r=MellinOddGravitySecondSource.U b r:=by
  funext n;unfold U wt MellinOddGravitySecondSource.U MellinOddGravitySecondSource.wt MellinOddGravityPositiveJets.A MellinOddGravityPositiveJets.X'
  simp only [cp,Bp,ap]
theorem physical (b r n:ℕ):Q (p b) r n=MellinOddGravityJetQ.Q b r n:=by
  rw [MellinOddGravitySecondSource.emit];unfold Q MellinOddGravityPositiveJets.A;rw [up,ap]
syntax "base_profile" : tactic
macro_rules | `(tactic|base_profile)=>`(tactic|first
  | assumption | exact MellinKKChargeAlgebra.cn _ | exact MellinKKChargeAlgebra.var
  | apply MellinKKChargeAlgebra.plus <;>base_profile
  | apply MellinKKChargeAlgebra.sub <;>base_profile
  | apply MellinKKChargeAlgebra.times <;>base_profile
  | apply MellinKKChargeAlgebra.div <;>base_profile
  | apply MellinKKChargeAlgebra.minus <;>base_profile
  | apply MellinKKChargeAlgebra.pow <;>base_profile)
theorem rising (n:ℕ){F:ℚ→ℚ}(hf:Profile F):Profile (fun z=>R n (F z)):=by
  induction n with
  | zero=>simp [R];exact MellinKKChargeAlgebra.cn 1
  | succ n ih=>simp only [R];base_profile
theorem cpQ (r k:ℕ):Profile (fun z=>c z r k):=by
  induction r generalizing k with
  | zero=>exact MellinKKChargeAlgebra.cn _
  | succ r ih=>
    cases k with
    | zero=> simp only [c];exact MellinKKChargeAlgebra.times (MellinKKChargeAlgebra.cn _) (ih 0)
    | succ k=>simp only [c,B];have v:=ih k;have u:=ih (k+1);base_profile
syntax "source_profile" : tactic
macro_rules | `(tactic|source_profile)=>`(tactic|first
  | assumption | exact MellinKKChargeAlgebra.cn _ | exact MellinKKChargeAlgebra.var | exact cpQ _ _
  | apply rising <;>source_profile
  | apply MellinKKChargeAlgebra.plus <;>source_profile
  | apply MellinKKChargeAlgebra.sub <;>source_profile
  | apply MellinKKChargeAlgebra.times <;>source_profile
  | apply MellinKKChargeAlgebra.div <;>source_profile
  | apply MellinKKChargeAlgebra.minus <;>source_profile
  | apply MellinKKChargeAlgebra.pow <;>source_profile)
theorem uQ (r n:ℕ):Profile (fun z=>U z r n):=by
  unfold U;apply MellinKKChargeAlgebra.sum;intro k hk
  unfold wt MellinOddGravityDisplacedPole.source B a;source_profile
theorem symbolic (r n:ℕ):Profile (fun z=>Q z r n):=by
  unfold Q;apply MellinKKChargeAlgebra.div _ (MellinKKChargeAlgebra.cn 2)
  apply MellinKKChargeAlgebra.plus _ (uQ r n);unfold act
  apply MellinKKChargeAlgebra.sum;intro k hk
  apply MellinKKChargeAlgebra.times _ (uQ r k);unfold w a;source_profile
#print axioms physical
#print axioms symbolic
end
end AdS4CFT3.MellinOddGravitySymbolicSource
