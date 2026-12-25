import AdS4CFT3.D4FluxQuarticColorDeterminant
import AdS4CFT3.D4FluxTwoBoxUnitaryGram
import AdS4CFT3.D4FluxSymmetricSquareHaarLetters

/-! Four-letter scalar exchange, with the two SU(2) flavors kept independent.
The two finite symmetric power traces for either orientation are decomposed into
the identity contraction and one double winding, without assuming diagonal
colors or replacing covariant Bose statistics by distinguishable particles. -/
noncomputable section
namespace AdS4CFT3.D4FluxQuarticAngularWaves
open scoped ComplexConjugate
open D4FluxQuarticColorDeterminant (Osc orientation w scalars spin)
open D4FluxIndexHaarProjection (character edge at_edge Holonomy)
open D4FluxAnyRankResidualWeylIntegral (Color density)
open D4FluxTwoBoxUnitaryWaves (winding)
open D4FluxTwoBoxUnitaryGram (forward trace)
open D4FluxUnitaryMesonColorTrace (node)
open D4FluxUnitaryFundamentalPieri (fundamental)
open D4FluxUnitChargeScalarPair (boson degree)
def fundamentalWeight (u:ℂ):ℂ:=u+u⁻¹
def coefficient (b:Bool) (u:ℂ):ℂ:=if b then u^2+(u⁻¹)^2 else (fundamentalWeight u)^2
def edgeTrace {n:ℕ} (q:ℤ) (x:Holonomy (Color n)):ℂ:=∑i:Fin n,∑j:Fin n,character (edge (true,j) (false,i) q) x
theorem reversed {n:ℕ} (q:ℤ) (x:Holonomy (Color n)):edgeTrace (-q) x=conj (edgeTrace q x):=by
  simp [edgeTrace,at_edge,map_sum,AddCircle.fourier_neg]
theorem split_nodes {n:ℕ} (q:ℤ) (x:Holonomy (Color n)):
    edgeTrace q x=conj (winding q (node false x))*winding q (node true x) := by
  simp only [edgeTrace,at_edge,RankOneBF.ch_sub,AddCircle.fourier_neg,winding,node,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
theorem one_color {n:ℕ} (x:Holonomy (Color n)):(edgeTrace 1 x)^2=forward false x:=by
  rw [split_nodes];simp [forward,trace,fundamental,winding,mul_pow,map_pow,D4FluxResidualWeylAlternant.wave]
theorem two_color {n:ℕ} (x:Holonomy (Color n)):edgeTrace 2 x=forward true x:=split_nodes 2 x
theorem linear {n:ℕ} (o:Bool) (u:ℂ) (x:Holonomy (Color n)):
    spin o u x=fundamentalWeight u*edgeTrace (orientation o) x := by
  simp only [spin,w,Fintype.sum_prod_type,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,edgeTrace,
    fundamentalWeight,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
theorem doubles {n:ℕ} (o:Bool) (u:ℂ) (x:Holonomy (Color n)):
    (∑a:Osc n,(w o u a x)^2)=coefficient true u*edgeTrace (2*orientation o) x := by
  have step (i j:Fin n):(character (edge (true,j) (false,i) (orientation o)) x)^2=
      character (edge (true,j) (false,i) (2*orientation o)) x:=by
    simp only [at_edge];exact D4FluxAbelianIndexOneLoop.power _ 2 _
  simp only [w,Fintype.sum_prod_type,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,edgeTrace,coefficient,mul_pow,step,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
theorem cycle {n:ℕ} (o:Bool) (u:ℂ) (x:Holonomy (Color n)):
    2*(scalars o u x).coeff 2=(spin o u x)^2+coefficient true u*edgeTrace (2*orientation o) x := by
  have h:=D4FluxPauliWindowFour.products (d:=2) (Finset.univ:Finset (Osc n)) (fun a=>boson 4 (w o u a x)) (fun a=>boson 2 (w o u a x)) (fun a _=>D4FluxPauliWindowFour.bose_cut (by decide) _)
  change 2*(∏a:Osc n,boson 4 (w o u a x)).coeff 2=_
  rw [h 2 le_rfl,←doubles];exact D4FluxSymmetricSquareHaarLetters.cycle_index _ _
theorem symmetric {n:ℕ} (o:Bool) (u:ℂ) (x:Holonomy (Color n)):
    (scalars o u x).coeff 2=(1/2:ℂ)*∑b:Bool,coefficient b u*(if o then forward b x else conj (forward b x)) := by
  have E:=cycle o u x;rw [linear,mul_pow] at E
  cases o
  · simp only [orientation,Bool.false_eq_true,ite_false,mul_neg,one_mul,mul_one,reversed,←map_pow,one_color,two_color] at E
    simp only [ite_false,Fintype.sum_bool,coefficient,Bool.false_eq_true,ite_true] at E ⊢
    linear_combination E/2
  · simp only [orientation,ite_true,mul_one,one_color,two_color] at E
    simp only [ite_true,Fintype.sum_bool,coefficient,Bool.false_eq_true,ite_false] at E ⊢
    linear_combination E/2
theorem first {n:ℕ} (o:Bool) (u:ℂ) (x:Holonomy (Color n)):
    (scalars o u x).coeff 1=spin o u x := by
  change (∏a:Osc n,boson 4 (w o u a x)).coeff 1=_
  rw [D4FluxPerturbativeFirstLetters.first];simp [degree,spin];intro i;simp [degree]
theorem zero {n:ℕ} (o:Bool) (u:ℂ) (x:Holonomy (Color n)):(scalars o u x).coeff 0=1 := by
  apply D4FluxPerturbativeFirstLetters.normalized;intro i;simp [degree]
theorem mixed (n:ℕ):
    (∫x:Holonomy (Color (n+1)),density x*(edgeTrace 1 x*edgeTrace (-1) x) ∂D4FluxIndexHaarProjection.probability (Color (n+1)))=
      ((n+1).factorial:ℂ)^2 := D4FluxUnitaryMesonColorTrace.mixed n
end AdS4CFT3.D4FluxQuarticAngularWaves
#print axioms AdS4CFT3.D4FluxQuarticAngularWaves.symmetric
