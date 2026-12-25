import AdS4CFT3.MellinMixedKKSevenMomentCone
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-!
# Positive weights for four-node cubatures of the seven mixed KK moments

A Vandermonde solve of the first four moments determines signed weights.
Once the optical recurrence extends exactness through degree six, those
weights turn out strictly positive, independently of any delicate interval
bound on a root or weight. The proof uses the strictly positive, exact
Hankel form of the seven moments on all nonzero cubics.
-/
namespace AdS4CFT3.MellinMixedKKRadauSevenWeights
open Finset
open MellinMixedKKSevenMomentCone (data)
noncomputable section
def moment (v w:Fin 4→ℝ) (k:ℕ):ℝ := ∑j,w j*v j^k
def d : ℕ→ℝ | 0=>1 | 1=>2/3 | 2=>7/15 | 3=>12/35 | 4=>83/315 | 5=>146/693 | 6=>523/3003 | _=>0
theorem fits (i:Fin 7) : d i=data i :=by fin_cases i <;> rfl

theorem first_four {v:Fin 4→ℝ} (iv:Function.Injective v) :
    ∃w:Fin 4→ℝ,∀k:Fin 4,moment v w k=d k := by
  have U:IsUnit (Matrix.vandermonde v) := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr iv))
  obtain ⟨w,hw⟩:=Matrix.vecMul_surjective_iff_isUnit.mpr U (fun k:Fin 4=>d k)
  exact ⟨w,fun k=>congrFun hw k⟩

def gram (c:Fin 4→ℝ):ℝ := ∑i,∑j,c i*c j*d (i.val+j.val)
theorem ldlt (c:Fin 4→ℝ) : gram c =
    (c 0+2/3*c 1+7/15*c 2+12/35*c 3)^2+
    (c 1+10/7*c 2+11/7*c 3)^2/45+
    4*(c 2+24/11*c 3)^2/11025+4*(c 3)^2/693693 := by
  norm_num [gram,d,Fin.sum_univ_succ];ring

theorem gram_positive {c:Fin 4→ℝ} (nontrivial:c≠0) : 0<gram c := by
  rw [ldlt]
  by_contra! h
  have P:=sq_nonneg (c 0+2/3*c 1+7/15*c 2+12/35*c 3)
  have Q:=sq_nonneg (c 1+10/7*c 2+11/7*c 3)
  have R:=sq_nonneg (c 2+24/11*c 3)
  have S:=sq_nonneg (c 3)
  have D:c 3=0:=by nlinarith only [P,Q,R,S,h]
  rw [D] at h
  have C:c 2=0:=by nlinarith only [h,sq_nonneg (c 0+2/3*c 1+7/15*c 2),sq_nonneg (c 1+10/7*c 2)]
  rw [C] at h
  have B:c 1=0:=by nlinarith only [h,sq_nonneg (c 0+2/3*c 1)]
  rw [B] at h
  have A:c 0=0:=by nlinarith only [h]
  apply nontrivial;funext i;fin_cases i <;> assumption

def atNode (c:Fin 4→ℝ) (y:ℝ):ℝ:=∑i,c i*y^(i:ℕ)
theorem quadrature_gram {v w:Fin 4→ℝ} (M:∀k,k≤6→moment v w k=d k) (c:Fin 4→ℝ) :
    ∑j,w j*(atNode c (v j))^2=gram c := by
  calc
    _=∑j,∑i,∑k,(c i*c k)*(w j*v j^(i.val+k.val)) := by
      apply sum_congr rfl;intro j _
      simp only [atNode,pow_two,sum_mul,mul_sum,pow_add]
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro k _;ring
    _=∑i,∑k,c i*c k*moment v w (i.val+k.val) := by
      rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm]
      simp only [moment,mul_sum]
    _=gram c := by
      unfold gram;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
      rw [M _ (by have:=i.isLt;have:=j.isLt;omega)]

theorem weight_positive {v w:Fin 4→ℝ} (iv:Function.Injective v) (M:∀k,k≤6→moment v w k=d k)
    (j:Fin 4) : 0<w j := by
  classical
  have U:IsUnit (Matrix.vandermonde v) := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr iv))
  obtain ⟨c,H⟩:=Matrix.mulVec_surjective_iff_isUnit.mpr U (fun i:Fin 4=>if i=j then (1:ℝ) else 0)
  have E (i:Fin 4): atNode c (v i)=if i=j then 1 else 0 := by
    simpa only [atNode,Matrix.mulVec,Matrix.vandermonde_apply,dotProduct,mul_comm] using congrFun H i
  have nz:c≠0:=by intro Z;have e:=E j;rw [Z] at e;simp [atNode] at e
  have g:=quadrature_gram M c
  simp [E] at g
  simpa only [←g] using gram_positive nz
#print axioms weight_positive
end
end AdS4CFT3.MellinMixedKKRadauSevenWeights
