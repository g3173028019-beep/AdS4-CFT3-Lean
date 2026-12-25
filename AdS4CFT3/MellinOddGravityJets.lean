import AdS4CFT3.MellinOddGravityJetBarnes
import AdS4CFT3.MellinOddGravityThreshold
import AdS4CFT3.MellinMackMoments
/-! # All genuine [0040] local Mellin coefficients of odd 22pp Einstein trees

Project ACR 2207.11138v3 (2.15), select the radial pole s=p+4+2r and
the coefficient of (1−V)^n from the inverse-Mellin power.  The two
crossed propagators are not contact approximations. The angular Pochhammer,
the external simple Gamma pole, both sums and their normalizations
are kept. The result below is a finite recursion independent of any OPE table. -/
namespace AdS4CFT3.MellinOddGravityJets
open Real Filter MeasureTheory BarnesProfile BarnesAsym MellinOddKKR4
open MellinOddGravityJetBarnes MellinOddGravityTower MellinOddGravityResolvent
open MellinOddGravitySource (K bare)
open BarnesFirst (P)
open scoped Topology
noncomputable section
def s (b r:ℕ):ℝ:=o b+4+2*r
def tl (b r:ℕ)(y:ℝ):ℂ:=(o b:ℂ)/2+1+2*(-(A0 b r:ℂ)+(y:ℂ)*Complex.I)
theorem kinematics (b r m:ℕ)(y:ℝ):
    4*(m:ℂ)+o b-2*tl b r y=4*den (A0 b r) (X b r m) y ∧
    (o b:ℂ)+2-s b r-tl b r y=tl b r (-y):=by
  unfold tl den z X x A0 aR a B s o;push_cast;constructor <;>ring
/-- Coefficient n of V^(-A+iy), expanded in 1−V, multiplies the
unshifted line by (A−iy)_n/n!. -/
def line (b r n m:ℕ)(y:ℝ):ℂ:=(bare b m:ℂ)*MellinMackMoments.rise (z (A0 b r) (-y)) n*
    P (A0 b r) (A0 b r) (A0 b r) (A0 b r) y*
    ((4*(m:ℂ)+o b-2*tl b r y)⁻¹+(4*(m:ℂ)+o b-2*tl b r (-y))⁻¹)
theorem uv (b r n m:ℕ):line b r n m=fun y=>
    ((w b m/(4*π):ℝ):ℂ)*(U (A0 b r) (beta true b r n) (chi true b r n) (A0 b r) (X b r m) 0 y+
    U (A0 b r) (beta false b r n) (chi false b r n) (A0 b r) (X b r m) 0 (-y)):=by
  funext y;unfold line U
  rw [(kinematics b r m y).1,(kinematics b r m (-y)).1,MellinOddGravitySource.bare_eq]
  simp only [beta,chi,Bool.false_eq_true,ite_false,ite_true,MellinOddKKSource.rising,Nat.cast_zero,add_zero,
    Complex.ofReal_one,one_mul,neg_neg]
  unfold P;rw [MellinMackMoments.addNatG (ap b r) (-y) n];push_cast
  simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem integral (b r n m:ℕ):BarnesFirst.B (line b r n m)=
    1/(4*(π:ℂ))*(measured' true b r n m+measured' false b r n m):=by
  have i (t:Bool):=intU (ap b r) (bp t b r n) (cp t b r n) (ap b r) (gap b r m) 0
  unfold measured' BarnesFirst.B;rw [uv,integral_const_mul,integral_add (i true) (i false).comp_neg,integral_neg_eq_self]
  push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring
def rad (b r:ℕ):ℝ:=(-1)^(r+2)/((r+2).factorial:ℝ)*Gamma (1-aR b r)
theorem pole (b r:ℕ):Tendsto (fun z:ℂ=>z*Complex.Gamma (z-(r+2:ℕ))*Complex.Gamma (z+((1-aR b r:ℝ):ℂ)))
    (𝓝[≠] 0) (𝓝 (rad b r:ℂ)):=by
  have e:MellinOddKKSource.a b (r+2)=aR b r:=by unfold MellinOddKKSource.a aR a B o;push_cast;ring
  simpa [MellinOddKKSource.radialVal,e,rad] using MellinOddKKSource.simple_pole b (r+2) (0:Fin 5)
def phys (b r:ℕ):ℝ:=(o b-s b r)*(o b-s b r+2)*K b*rad b r
def src (b r n:ℕ):ℂ:=∑'m,(phys b r:ℂ)*BarnesFirst.B (line b r n m)/(n.factorial:ℂ)
def result (b r n:ℕ):ℝ:=phys b r/(4*π*n.factorial)*(value true b r n+value false b r n)
theorem measured (b r n:ℕ):src b r n=(result b r n:ℂ):=by
  have h (m:ℕ):((phys b r:ℂ)*BarnesFirst.B (line b r n m)/(n.factorial:ℂ))=
      ((phys b r/(4*π*n.factorial):ℝ):ℂ)*(measured' true b r n m+measured' false b r n m):=by
    rw [integral];push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring
  unfold src result;simp_rw [h];rw [tsum_mul_left,((all true b r n).add (all false b r n)).tsum_eq];push_cast;rfl
theorem old (b:ℕ):src b 0 0=MellinOddGravitySource.source b:=by
  unfold src MellinOddGravitySource.source
  apply tsum_congr;intro m
  have f:line b 0 0 m=MellinOddGravitySource.line b m:=by
    funext y;unfold line MellinOddGravitySource.line tl MellinOddGravitySource.tline A0 aR A
    simp [MellinMackMoments.rise]
  rw [f];unfold phys s rad aR MellinOddGravitySource.radial
  norm_num [Nat.factorial];ring_nf <;>simp
#print axioms pole
#print axioms measured
end
end AdS4CFT3.MellinOddGravityJets
