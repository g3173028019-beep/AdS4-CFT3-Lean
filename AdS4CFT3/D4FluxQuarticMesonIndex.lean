import AdS4CFT3.D4FluxQuarticColorProjection
import AdS4CFT3.D4FluxFirstMonopoleIndexCharacter

/-! # Complete weight-two neutral trace, and full ordinary index for k≥3

The fourth coefficient in the square-root grading is the product of two
symmetric-square letter characters, traced at both compact gauge nodes,
minus the mixed scalar–fermion contractions. There is one color channel
at rank one but two independent contraction permutations at rank ≥2.
At level three parity forbids the only admissible nonzero monopoles;
at level four both unit-flux thresholds must be added. No high-level or
large-rank assumption is made in the neutral determinant calculation. -/
noncomputable section
namespace AdS4CFT3.D4FluxQuarticMesonIndex
open MeasureTheory
open scoped ComplexConjugate
open D4FluxQuarticColorProjection (Angle I)
open D4FluxQuarticAngularWaves (fundamentalWeight coefficient symmetric)
open D4FluxQuarticColorDeterminant (B F scalars)
open D4FluxTwoBoxUnitaryGram (forward norm trace)
open D4FluxNonabelianOrdinaryIndexShell (Flux loop)
open D4FluxNonabelianHolonomyShell (projected division)
open D4FluxIndexHaarProjection (probability char_zero)
open D4FluxCompleteIndexFiniteSum (full)
open D4FluxAnyRankResidualWeylIntegral (density Color)
open D4FluxRankTwoGroundCharacter (chi)
theorem cont_trace (n:ℕ) (b:Bool):Continuous (@trace n b) := by
  cases b
  · exact (continuous_finsetSum _ (fun j _=>(RankOneBF.ch 1).continuous.comp (continuous_apply j))).pow 2
  · change Continuous (fun x:D4FluxResidualWeylAlternant.Cartan n=>∑j:Fin n,RankOneBF.ch 2 (x j))
    exact continuous_finsetSum _ (fun j _=>(RankOneBF.ch 2).continuous.comp (continuous_apply j))
theorem cont_forward (n:ℕ) (b:Bool):Continuous (@forward n b):=by
  have node (i:Bool):Continuous (@D4FluxUnitaryMesonColorTrace.node n i):=continuous_pi fun j=>continuous_apply (i,j)
  exact (continuous_star.comp ((cont_trace n b).comp (node false))).mul ((cont_trace n b).comp (node true))
theorem contractions (n:ℕ) (b c:Bool):I (fun x:Angle n=>forward b x*conj (forward c x))=norm n b c^2 := by
  rw [I];simp_rw [←mul_assoc (density _) (forward b _)];rw [D4FluxTwoBoxUnitaryGram.both]
  have N:(n.factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp
def boseTrace (n:ℕ) (r s:ℂ):ℂ:=(1/4:ℂ)*∑b:Bool,∑c:Bool,coefficient b r*coefficient c s*norm n b c^2
theorem bosons (n:ℕ) (r s:ℂ):I (fun x:Angle n=>(B r s x).coeff 4)=boseTrace n r s := by
  rw [D4FluxQuarticColorProjection.bosonic]
  let Z (b c:Bool) (x:Angle n):=(coefficient b r*coefficient c s)*(forward b x*conj (forward c x))
  have C (b c:Bool):Continuous (Z b c):=continuous_const.mul ((cont_forward n b).mul (continuous_star.comp (cont_forward n c)))
  have E (x:Angle n):(scalars true r x).coeff 2*(scalars false s x).coeff 2=(1/4:ℂ)*∑b:Bool,∑c:Bool,Z b c x:=by
    rw [symmetric,symmetric];simp only [Z,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false];ring
  simp_rw [E];rw [D4FluxQuarticColorProjection.smul,D4FluxQuarticColorProjection.sum _ _ (fun b _=>continuous_finsetSum _ (fun c _=>C b c))]
  unfold boseTrace;congr 1;apply Finset.sum_congr rfl;intro b _
  rw [D4FluxQuarticColorProjection.sum _ _ (fun c _=>C b c)]
  apply Finset.sum_congr rfl;intro c _
  dsimp only [Z];rw [D4FluxQuarticColorProjection.smul,contractions]
def neutral (n:ℕ) (r s:ℂ):ℂ:=boseTrace n r s-fundamentalWeight r^2-fundamentalWeight s^2
theorem fixed (n k:ℕ) (r s:ℂ):projected 4 k (0:Flux (n+1)) 0 r s=neutral (n+1) r s := by
  have b (j:ℕ):Continuous (fun x:Angle (n+1)=>(B r s x).coeff j):=by
    simp only [B,Polynomial.coeff_mul];apply continuous_finsetSum;intro a _
    exact (D4FluxQuarticColorProjection.coeff_cont _ _ _).mul (D4FluxQuarticColorProjection.coeff_cont _ _ _)
  have f:Continuous (@F (n+1) r s):=(D4FluxQuarticColorProjection.spin_cont _ _).add (D4FluxQuarticColorProjection.spin_cont _ _)
  unfold projected;simp only [D4FluxIndexPerturbativeWindow.free_phase,char_zero,one_mul,D4FluxQuarticColorDeterminant.actual,
    division,D4FluxCompleteIndexVacuum.group_order,←pow_two]
  change I (fun x:Angle (n+1)=>(B r s x).coeff 4-F r s x*(B r s x).coeff 1)=_
  rw [D4FluxQuarticColorProjection.sub (fun x=>(B r s x).coeff 4) (fun x=>F r s x*(B r s x).coeff 1) (b 4) (f.mul (b 1)),bosons,D4FluxQuarticColorProjection.pauli,neutral];ring
theorem high_level (n k:ℕ) [NeZero k] (K:4<k) (r s:ℂ):full (n+1) k 4 r s=neutral (n+1) r s:=by
  rw [D4FluxIndexPerturbativeWindow.perturbative _ _ _ K,fixed]
theorem level_four (n:ℕ) (r s:ℂ):full (n+1) 4 4 r s=neutral (n+1) r s+chi 4 r+chi 4 s:=by
  rw [D4FluxFirstMonopoleIndexCharacter.onset,fixed]
theorem level_three (n:ℕ) (r s:ℂ):full (n+1) 3 4 r s=neutral (n+1) r s:=by
  rw [D4FluxFirstMagneticIndexWindow.three_sectors _ _ _ (by decide) (by decide),fixed]
  have U:=D4FluxFirstMagneticIndexWindow.up_charge n
  have D:=D4FluxFirstMagneticIndexWindow.down_charge n
  rw [D4FluxArbitraryGNOSectorParity.vanishes _ _ _ _ _ _ (by rw [U];decide),
      D4FluxArbitraryGNOSectorParity.vanishes _ _ _ _ _ _ (by rw [D];decide),add_zero,add_zero]
theorem one (r s:ℂ):neutral 1 r s=
    (1/4:ℂ)*(coefficient false r+coefficient true r)*(coefficient false s+coefficient true s)-
      fundamentalWeight r^2-fundamentalWeight s^2:=by simp [neutral,boseTrace,D4FluxTwoBoxUnitaryGram.norm,Fintype.sum_bool];ring
theorem stable (n:ℕ) (r s:ℂ):neutral (n+2) r s=
    coefficient false r*coefficient false s+coefficient true r*coefficient true s-fundamentalWeight r^2-fundamentalWeight s^2 := by
  have P:n+2≠0:=by omega
  have Q:n+2≠1:=by omega
  simp [neutral,boseTrace,D4FluxTwoBoxUnitaryGram.norm,Fintype.sum_bool,P,Q];ring
theorem finite_rank:neutral 1 1 1=1 ∧ ∀n,neutral (n+2) 1 1=12 :=by
  constructor
  · rw [one];norm_num [coefficient,fundamentalWeight]
  · intro n;rw [stable];norm_num [coefficient,fundamentalWeight]
end AdS4CFT3.D4FluxQuarticMesonIndex
#print axioms AdS4CFT3.D4FluxQuarticMesonIndex.fixed
#print axioms AdS4CFT3.D4FluxQuarticMesonIndex.level_four
