import AdS4CFT3.LensDiracCharacter
import Mathlib.Analysis.Normed.Ring.InfiniteSum
/-! The exact residual-character generating series of each spin state,
summed by a justified Cauchy product (not by formal rearrangement). -/
noncomputable section
namespace AdS4CFT3.LensDiracMolien
open Gravity HopfClifford LensDiracCharacter LensReynolds HopfWeightedDensity HopfChargedHarmonics
open scoped BigOperators
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k

def side (v:ℂ) (n:ℕ):ℂ:=choose3 n*v^n
theorem side_sum {v:ℂ} (h:‖v‖<1):HasSum (side v) (1/(1-v)^4):=hasSum_choose_mul_geometric_of_norm_lt_one 3 h
theorem side_norm {v:ℂ} (h:‖v‖<1):Summable fun n:ℕ=>‖side v n‖:=by
  have z:=hasSum_choose_mul_geometric_of_norm_lt_one 3 (by rwa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v)] : ‖‖v‖‖<1)
  convert z.summable using 1;funext n;simp [side,choose3,norm_mul,norm_pow]

def conv (g:Circle) (z:ℂ) (d:ℕ):ℂ:=∑a:Fin (d+1),side ((g:ℂ)*z) a.val*side ((g:ℂ)⁻¹*z) (d-a.val)
def denom (g:Circle) (z:ℂ):ℂ:=(1/(1-(g:ℂ)*z)^4)*(1/(1-(g:ℂ)⁻¹*z)^4)
theorem conv_sum (g:Circle) {z:ℂ} (hz:‖z‖<1):HasSum (conv g z) (denom g z):=by
  have h₁:‖(g:ℂ)*z‖<1:=by simpa [norm_mul] using hz
  have h₂:‖(g:ℂ)⁻¹*z‖<1:=by simpa [norm_mul] using hz
  have h:=hasSum_sum_range_mul_of_summable_norm (side_norm h₁) (side_norm h₂)
  rw [(side_sum h₁).tsum_eq,(side_sum h₂).tsum_eq] at h
  convert h using 1
  funext d;exact Fin.sum_univ_eq_sum_range (fun a:ℕ=>side ((g:ℂ)*z) a*side ((g:ℂ)⁻¹*z) (d-a)) (d+1)
  rfl

theorem char_split {k:ℕ} (g:HopfGroup k) (t:ℤ) (s:State) (a j:ℕ):
  HopfWeightedDensity.weight (residue t s a j) g=HopfWeightedDensity.weight (-(t+HopfClifford.weight s)) g*(g.val:ℂ)^a*((g.val:ℂ)⁻¹)^j:=by
  simp only [HopfWeightedDensity.weight,residue,zpow_sub₀ (Circle.coe_ne_zero _),zpow_neg,zpow_natCast,div_eq_mul_inv,inv_pow];ring

theorem term (k:ℕ) [NeZero k] (t:ℤ) (s:State) (d:ℕ) (z:ℂ):part k t s d*z^d=
    𝔼 g:HopfGroup k,HopfWeightedDensity.weight (-(t+HopfClifford.weight s)) g*conv g.val z d:=by
  unfold part conv charMean
  rw [Finset.sum_mul];simp_rw [Finset.mul_sum];rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl;intro a _
  simp_rw [Finset.expect_mul];apply Finset.expect_congr rfl;intro g _
  have h:z^d=z^a.val*z^(d-a.val):=by rw [←pow_add];congr 1;omega
  rw [char_split,h];simp only [side,mul_pow];ring

theorem average_sum {ι:Type*} [Fintype ι] {f:ι→ℕ→ℂ} {s:ι→ℂ} (h:∀i,HasSum (f i) (s i)):
    HasSum (fun d=>𝔼 i:ι,f i d) (𝔼 i:ι,s i):=by
  simp only [Finset.expect,NNRat.smul_def];exact (hasSum_sum (fun i (_:i∈Finset.univ)=>h i)).mul_left _

theorem component (k:ℕ) [NeZero k] (t:ℤ) (s:State) {z:ℂ} (hz:‖z‖<1):HasSum
    (fun d:ℕ=>part k t s d*z^d) (𝔼 g:HopfGroup k,HopfWeightedDensity.weight (-(t+HopfClifford.weight s)) g*denom g.val z):=by
  simp_rw [term];exact average_sum (fun g=>(conv_sum g.val hz).mul_left _)

end AdS4CFT3.LensDiracMolien
#print axioms AdS4CFT3.LensDiracMolien.component
