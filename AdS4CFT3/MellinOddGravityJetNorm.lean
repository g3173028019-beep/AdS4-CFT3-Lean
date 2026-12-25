import AdS4CFT3.MellinOddGravityJets
import AdS4CFT3.MellinOddGravityJetQ
/-! # Full rational normalization of odd 22pp spectral jets

Each actual projected Mellin coefficient is its own p-dependent
threshold residue, not an unknown normalization, times an explicitly
kernel-computable rational. No p, radial shell, or angular Taylor order
is cut off. These coefficients are data for conformal-block subtraction,
rather than individual OPE eigenvalues. -/
namespace AdS4CFT3.MellinOddGravityJetNorm
open Real MellinOddGravityJets MellinOddGravityJetBarnes MellinOddGravityJetQ
open MellinOddGravityTower MellinOddKKR4 MellinOddKKThreshold
open MellinOddGravitySource (K)
open MellinOddKKSource (rising)
open MellinEvenKKR4Sum (f)
noncomputable section
theorem ppA (b:ℕ):0<a b:=by unfold a B;positivity
theorem power (b r:ℕ):(-1:ℝ)^r*Gamma (1-aR b r)*rising r (a b)=Gamma (1-a b):=by
  have k:=MellinOddKKDiagonal.pref b r
  have u:=MellinOddKKDiagonal.pref b 0
  have e:MellinOddKKChu.A (o b)=a b:=by unfold MellinOddKKChu.A a B o;ring
  rw [e] at k u;simp only [Nat.cast_zero,add_zero,pow_zero,one_mul] at u
  rw [←u,positive_shift (ppA b) r] at k
  apply mul_right_cancel₀ (Gamma_pos_of_pos (ppA b)).ne'
  unfold aR;linear_combination k
theorem phys_reduce (b r:ℕ):phys b r=4*K b*Gamma (1-a b)/((f r:ℝ)*rising r (a b)):=by
  unfold phys rad s;rw [←power b r,show (f r:ℝ)=(r.factorial:ℝ) by rfl,
    show (r+2).factorial=(r+2)*(r+1)*r.factorial by rw [Nat.factorial_succ,Nat.factorial_succ];ring,pow_add]
  push_cast
  field_simp [(MellinOddGravityResolvent.rp (ppA b) r).ne',show (r.factorial:ℝ)≠0 by positivity,
    show (r:ℝ)+2≠0 by positivity,show (r:ℝ)+1≠0 by positivity] <;>ring
theorem normalized (b r n:ℕ):src b r n=((W b*MellinOddGravityThreshold.G b*(Q b r n:ℝ):ℝ):ℂ):=by
  rw [MellinOddGravityJets.measured];apply congrArg ((↑):ℝ→ℂ)
  have th:W b*MellinOddGravityThreshold.G b=2*K b*Gamma (1-a b)/π*answer b:=
    Complex.ofReal_inj.mp ((MellinOddGravityThreshold.joined b).symm.trans (MellinOddGravitySource.source_eq b))
  have e:Gamma (aR b r+n)=rising (r+n) (a b)*Gamma (a b):=by
    unfold aR;rw [show a b+(r:ℝ)+n=a b+((r+n:ℕ):ℝ) by push_cast;ring,positive_shift (ppA b)]
  have h:Gamma (aR b r)=rising r (a b)*Gamma (a b):=positive_shift (ppA b) r
  have ab:0<B b:=by unfold B;positivity
  have gB:Gamma (B b)=(f (b+2):ℝ):=by
    rw [show B b=((b+3:ℕ):ℝ) by unfold B;push_cast;rfl,gnat _ (by omega),show b+3-1=b+2 by omega]
  have gA:Gamma (2*a b)=(f (2*b+6):ℝ):=by
    rw [show 2*a b=((2*b+7:ℕ):ℝ) by unfold a B;push_cast;ring,gnat _ (by omega),show 2*b+7-1=2*b+6 by omega]
  rw [th];unfold result Q value const answer
  simp only [if_true,if_false,Bool.false_eq_true,ite_false,ite_true]
  push_cast;rw [castR,castR,castA,castRZ,castRZ,e,h,gB,gA]
  rw [phys_reduce,show (n.factorial:ℝ)=(f n:ℝ) by rfl]
  have fp (i:ℕ):0<(f i:ℝ):=by exact_mod_cast MellinEvenKKR4Sum.fp i
  field_simp [pi_ne_zero,(fp _).ne',(MellinOddGravityResolvent.rp (ppA b) r).ne'] <;>ring
#print axioms normalized
end
end AdS4CFT3.MellinOddGravityJetNorm
