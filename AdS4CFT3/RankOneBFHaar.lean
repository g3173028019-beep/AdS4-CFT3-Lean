import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
/-! Compact holonomy and quantized BF characters at rank one. This is
an identity of ordinary normalized Haar integrals, not a choice of JK
contour or an equality of the physical path integral. -/
noncomputable section
namespace AdS4CFT3.RankOneBF
open MeasureTheory Complex Filter
open scoped BigOperators Topology ComplexConjugate
abbrev T:=AddCircle (1:ℝ)
abbrev μ : Measure T:=AddCircle.haarAddCircle
abbrev ch (n:ℤ):C(T,ℂ):=AddCircle.fourier n
theorem ch_add (n:ℤ) (a b:T):ch n (a+b)=ch n a*ch n b:=by
  simp only [ch,AddCircle.fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
theorem ch_neg (n:ℤ) (t:T):ch n (-t)=ch (-n) t:=by
  simp only [ch,AddCircle.fourier_apply,smul_neg,neg_smul]
theorem ch_sub (n:ℤ) (a b:T):ch n (a-b)=ch n a*ch (-n) b:=by rw [sub_eq_add_neg,ch_add,ch_neg]
theorem ch_mean (n:ℤ):(∫s:T,ch n s ∂μ)=if n=0 then 1 else 0:=by
  split_ifs with h
  · subst n;simp only [ch,AddCircle.fourier_zero,integral_const,probReal_univ,one_smul]
  · exact integral_eq_zero_of_add_right_eq_neg (μ:=μ) (AddCircle.fourier_add_half_inv_index h zero_lt_one)
def cs (k:ℕ) (m mt:ℤ) (s t:T):ℂ:=ch (k*m) (s+t)*ch (-(k:ℤ)*mt) s
theorem cs_split (k:ℕ) (m mt:ℤ) (s t:T):cs k m mt s t=ch (k*(m-mt)) s*ch (k*m) t:=by
  unfold cs;rw [ch_add,show (k:ℤ)*(m-mt)= (k:ℤ)*m+ -(k:ℤ)*mt by ring,AddCircle.fourier_add];ring
theorem common_holonomy (k:ℕ) [NeZero k] (m mt:ℤ) (f:ℤ→T→ℂ) (t:T):
    (∫s:T,cs k m mt s t*f (m-mt) t ∂μ)=if m=mt then ch (k*m) t*f 0 t else 0:=by
  simp_rw [cs_split,mul_assoc];rw [integral_mul_const,ch_mean]
  have nz:(k:ℤ)≠0:=by exact_mod_cast NeZero.ne k
  by_cases e:m=mt <;>simp [e,nz,NeZero.ne k,sub_eq_zero]
def roots (k:ℕ) (a:T) (j:ℕ):T:=a+((j/(k:ℝ):ℝ):T)
def rootMean (k:ℕ) (a:T) (f:T→ℂ):ℂ:=(k:ℂ)⁻¹*∑j∈Finset.range k,f (roots k a j)
def unitRoot (k:ℕ):ℂ:=exp (2*(Real.pi:ℂ)*I/k)
theorem root_character (k:ℕ) (n:ℤ) (a:T) (j:ℕ):ch n (roots k a j)=ch n a*(unitRoot k^n)^j:=by
  rw [roots,ch_add,AddCircle.fourier_coe_apply]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one,div_one]
  rw [unitRoot,←Complex.exp_int_mul,←Complex.exp_nat_mul];congr 2;ring
theorem unit_filter (k:ℕ) [NeZero k] (n:ℤ):
    (k:ℂ)⁻¹*(∑j∈Finset.range k,(unitRoot k^n)^j)=if (k:ℤ)∣n then 1 else 0:=by
  have prim:=Complex.isPrimitiveRoot_exp k (NeZero.ne k)
  have nz:(k:ℂ)≠0:=by exact_mod_cast NeZero.ne k
  by_cases h:(k:ℤ)∣n
  · have e:unitRoot k^n=1:=(prim.zpow_eq_one_iff_dvd n).2 h
    simp [h,e,nz]
  · have e:unitRoot k^n≠1:=fun h'=>h ((prim.zpow_eq_one_iff_dvd n).1 h')
    have powk:(unitRoot k^n)^k=1:=by rw [←zpow_natCast,←zpow_mul,Int.mul_comm,zpow_mul,zpow_natCast,show unitRoot k^k=1 from prim.pow_eq_one,one_zpow]
    rw [if_neg h,geom_sum_eq e,powk,sub_self,zero_div,mul_zero]
theorem mean_character (k:ℕ) [NeZero k] (n:ℤ) (a:T):
    rootMean k a (ch n)=if (k:ℤ)∣n then ch n a else 0:=by
  unfold rootMean;simp_rw [root_character];rw [←Finset.mul_sum,mul_left_comm,unit_filter];split_ifs <;>simp
end AdS4CFT3.RankOneBF
#print axioms AdS4CFT3.RankOneBF.common_holonomy
#print axioms AdS4CFT3.RankOneBF.mean_character
