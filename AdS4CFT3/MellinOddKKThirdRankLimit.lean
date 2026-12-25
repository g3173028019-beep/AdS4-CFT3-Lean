import AdS4CFT3.MellinOddKKChargeSignBands
import AdS4CFT3.MellinOddKKLargeChargeObservables
import Mathlib.LinearAlgebra.Matrix.Rank
/-!
# Full matrix rank of three resolved radial and angular channels

Despite strong high-charge factorization, the three by three array is
nonsingular at every odd charge. Its row/column-invariant determinant
vanishes cubically, not quadratically, in 1/p, with exact coefficient
16/15015. This reconciles finite-label linear independence with the
rank-one limiting leading approximation.
-/
namespace AdS4CFT3.MellinOddKKThirdRankLimit
open Real Filter
open scoped Topology
open MellinOddKKThirdEdgeShape
open MellinOddKKFourthTriangle (table)
open MellinOddKKThreeChannelDeterminant (det diag discriminant coeff num den horner resolved)
open MellinOddKKLargeChargeObservables (charge inverse_charge charge_positive)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section
set_option maxHeartbeats 3000000

def block (g:ℕ→ℕ→ℝ):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>g i.val j.val

def realDet (g:ℕ→ℕ→ℝ):ℝ:=(block g).det

theorem block_det (g:ℕ→ℕ→ℚ):realDet (fun i j=>(g i j:ℝ))=(det g:ℝ) := by
  rw [realDet,Matrix.det_fin_three]
  change (g 0 0:ℝ)*g 1 1*g 2 2-g 0 0*g 1 2*g 2 1-g 0 1*g 1 0*g 2 2+
    g 0 1*g 1 2*g 2 0+g 0 2*g 1 0*g 2 1-g 0 2*g 1 1*g 2 0=_
  unfold det;push_cast;ring

theorem rank_at_odd (b:ℕ):(block (fun i j=>(table (oddCharge b) i j:ℝ))).rank=3 := by
  let T:=block (fun i j=>(table (oddCharge b) i j:ℝ))
  have nz:T.det≠0:=by
    change realDet _≠0
    rw [block_det]
    exact_mod_cast MellinOddKKChargeSignBands.nonsingular b
  have unit:IsUnit T:=(Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr nz)
  simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit T unit

def numerator:List ℤ→ℝ→ℝ|[],_=>0|a::s,u=>(a:ℝ)+u*numerator s u

def divider (u:ℝ):ℝ:=15*(1+u)*(1+3*u)*(1+4*u)*(1+7*u)*(1+8*u)*(1+10*u)*
  (2+7*u)*(2+9*u)*(2+11*u)*(2+13*u)*(2+15*u)^2*(7+38*u)*
  (143+2990*u+19096*u^2+34096*u^3)

def scaled (u:ℝ):ℝ:=128*numerator coeff.reverse u/divider u

theorem reciprocal {p:ℚ} (hp:1<p):
    (p:ℝ)^3*(discriminant (table p):ℝ)=scaled (1/(p:ℝ)) := by
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  rw [resolved hp]
  norm_num [scaled,divider,numerator,num,den,horner,coeff]
  field_simp (disch:=positivity)
  ring

theorem germ:ContinuousAt scaled 0 := by
  have h (s:List ℤ):Continuous (numerator s):=by
    induction s with
    | nil=>exact continuous_const
    | cons a s ih=>exact continuous_const.add (continuous_id.mul ih)
  have n:Continuous (fun u:ℝ=>128*numerator coeff.reverse u):=
    continuous_const.mul (h coeff.reverse)
  have v:Continuous divider:=by unfold divider;fun_prop
  exact n.continuousAt.div v.continuousAt (by norm_num [divider])

theorem limit:
    Tendsto (fun b:ℕ=>charge b^3*(discriminant (table (oddCharge b)):ℝ)) atTop (𝓝 (16/15015)) := by
  have e (b:ℕ):charge b^3*(discriminant (table (oddCharge b)):ℝ)=scaled (charge b)⁻¹:=by
    rw [charge,reciprocal (show 1<oddCharge b by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]),one_div]
  have v:scaled 0=16/15015:=by norm_num [scaled,divider,numerator,coeff]
  have lim:=germ.tendsto.comp (inverse_charge.mono_right nhdsWithin_le_nhds)
  simpa only [Function.comp_def,e,v] using lim

#print axioms rank_at_odd
#print axioms limit
end
end AdS4CFT3.MellinOddKKThirdRankLimit
