import AdS4CFT3.D4FluxSymmetricSquareHaarLetters
import AdS4CFT3.D4FluxGaugeBlockFubini

/-! # Exact determinant-twisted compact trace of two positive magnetic colors

Put two unit magnetic eigenvalues on both U(2) nodes at level one.
In the saturated scalar determinant, the two Bose contractions
couple the left and right compact Cartans. Their normalized color
integrals are both one: the minus sign of the exchanged trace at
one gauge node is paired with the other minus sign. Both scalar
flavors together give the complete triplet, χ₂(r), rather than the
unprojected dimensions of a 2×2 matrix pair. -/
noncomputable section
namespace AdS4CFT3.D4FluxRepeatedPairAngularTrace
open MeasureTheory
open scoped ComplexConjugate
open D4FluxDoubleChargeWeylMoments (kernel determinant traces coefficient one_group)
open D4FluxUnitaryMesonColorTrace (node)
open D4FluxIndexHaarProjection (Holonomy probability)
open D4FluxAnyRankResidualWeylIntegral (Color density)
open D4FluxUnitaryBlockDenominator (block fourier two_nodes)
open D4FluxResidualWeylAlternant (wave)
open D4FluxSymmetricSquareHaarLetters (total physical)
open D4FluxRankTwoGroundCharacter (chi hom)
def cs (x:Holonomy (Color 2)):ℂ:=determinant (node false x)*conj (determinant (node true x))
def color (b:Bool) (x:Holonomy (Color 2)):ℂ:=conj (kernel b (node false x))*kernel b (node true x)
theorem color_factor (b:Bool) (x:Holonomy (Color 2)):
    color b x=cs x*density x*conj (traces b (node false x))*traces b (node true x):=by
  have R (z:D4FluxResidualWeylAlternant.Cartan 2):conj (block z)=block z:=by rw [D4FluxUnitaryBlockDenominator.fourier,map_mul,Complex.conj_conj,mul_comm]
  have D:density x=block (node false x)*block (node true x):=two_nodes x
  rw [color,kernel,kernel,cs,D,map_mul,map_mul,R,Complex.conj_conj];ring
theorem numerator (b:Bool):(∫x,color b x ∂probability (Color 2))=4 := by
  unfold color
  change (∫x:Holonomy (Color 2),(fun u=>conj (kernel b u)) (fun i=>x (false,i))*kernel b (fun i=>x (true,i)) ∂probability (Color 2))=4
  rw [D4FluxGaugeBlockFubini.nodes (n:=2) (fun u=>conj (kernel b u)) (kernel b),integral_conj,one_group]
  have C:conj (2:ℂ)=2:=by exact_mod_cast (map_natCast (starRingEnd ℂ) 2)
  cases b <;>norm_num [coefficient,C]
theorem continuous_kernel (b:Bool):Continuous (kernel b) := by
  have W (j:Fin 2):Continuous (fun x:D4FluxResidualWeylAlternant.Cartan 2=>wave (x j)):= (RankOneBF.ch 1).continuous.comp (continuous_apply j)
  have B:Continuous (@block 2):=by
    change Continuous (fun x:D4FluxResidualWeylAlternant.Cartan 2=>∏i,∏j,if i≠j then D4FluxUnitaryBlockDenominator.factor (x i) (x j) else 1)
    apply continuous_finsetProd;intro i _;apply continuous_finsetProd;intro j _;split_ifs
    · exact continuous_const.sub ((W i).mul (continuous_star.comp (W j)))
    · exact continuous_const
  have D:Continuous determinant:=(W 0).mul (W 1)
  have T:Continuous (traces b):=by cases b;exact ((W 0).add (W 1)).pow 2;exact ((W 0).pow 2).add ((W 1).pow 2)
  exact (B.mul (continuous_star.comp D)).mul T
theorem integrable_color (b:Bool):Integrable (color b) (probability (Color 2)) := by
  have t (c:Bool):Continuous (@node 2 c):=continuous_pi fun i=>continuous_apply (c,i)
  have h:Continuous (color b):=(continuous_star.comp ((continuous_kernel b).comp (t false))).mul ((continuous_kernel b).comp (t true))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem trace (r:ℂ):
    (4:ℂ)⁻¹*(∫x,cs x*density x*(total r x).coeff 2 ∂probability (Color 2))=chi 2 r := by
  have e (x:Holonomy (Color 2)):cs x*density x*(total r x).coeff 2=
      (2:ℂ)⁻¹*((r+r⁻¹)^2*color false x+(r^2+(r⁻¹)^2)*color true x):=by
    rw [color_factor,color_factor];linear_combination (cs x*density x/2)*(physical r x)
  simp_rw [e];rw [integral_const_mul,integral_add ((integrable_color false).const_mul _) ((integrable_color true).const_mul _),
    integral_const_mul,integral_const_mul,numerator,numerator]
  norm_num [chi,hom,Finset.sum_range_succ];ring
end AdS4CFT3.D4FluxRepeatedPairAngularTrace
#print axioms AdS4CFT3.D4FluxRepeatedPairAngularTrace.trace
