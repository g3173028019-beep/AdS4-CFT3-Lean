import AdS4CFT3.M2HiggsCenterFactorization
import Mathlib.Algebra.MvPolynomial.Expand
/-! # Intrinsic two-brane relative cone in microscopic coordinates
The two actual trace-free brane positions are negatives. Consequently
the three quadrics in the half-differences are the entire relative
chiral algebra, not only three operators satisfying a candidate
relation. Their roots are not chosen inside a quotient. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsRankTwo
open AdS4CFT3.M2HiggsMixedTrace Finset MvPolynomial
abbrev Cover:=MvPolynomial Bool ℂ

theorem twice_half {σ:Type*}:(2:MvPolynomial σ ℂ)*C (1/2:ℂ)=1:=by
  calc
    _=C ((2:ℂ)*(1/2)):=by rw [map_mul];rw [show (C (2:ℂ):MvPolynomial σ ℂ)=2 from map_natCast (C:ℂ→+*MvPolynomial σ ℂ) 2]
    _=1:=by norm_num

def gap (s:Bool):Functions 2:=relativeVariable ((0:Fin 2),s)
theorem two_gaps_opposite (s:Bool):relativeVariable ((1:Fin 2),s)= -gap s:=by
  simp [gap,relativeVariable,barycenter,Fin.sum_univ_two]
  push_cast
  have half:=twice_half (σ:=Coordinate 2)
  simp only [one_div] at half ⊢
  linear_combination -(X ((0:Fin 2),s)+X ((1:Fin 2),s))*half

theorem gaps_are_half_differences (s:Bool):
    gap s=C (1/2:ℂ)*(X ((0:Fin 2),s)-X ((1:Fin 2),s)):=by
  unfold gap relativeVariable barycenter
  rw [Fin.sum_univ_two]
  norm_num
  linear_combination -(X ((0:Fin 2),s))*(twice_half (σ:=Coordinate 2))

def pullback:Cover→ₐ[ℂ]Functions 2:=MvPolynomial.aeval gap
def slice:Functions 2→ₐ[ℂ]Cover:=
  MvPolynomial.aeval (fun c:Coordinate 2=>if c.1=0 then X c.2 else -(X c.2))
theorem read_gap (s:Bool):slice (gap s)=X s:=by
  rw [gaps_are_half_differences,map_mul,map_sub,show slice (C (1/2:ℂ))=C (1/2:ℂ) from slice.commutes _]
  simp [slice]
  have half:=twice_half (σ:=Bool)
  simp only [one_div] at half ⊢
  linear_combination (X s)*half

theorem independent_gaps (P:Cover):slice (pullback P)=P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [show pullback (C c)=C c from pullback.commutes _,show slice (C c)=C c from slice.commutes _]
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P s p=>rw [map_mul,map_mul,p,show pullback (X s)=gap s by simp [pullback],read_gap]

theorem pullback_injective:Function.Injective pullback:=fun P Q e=>
  (independent_gaps P).symm.trans ((congrArg slice e).trans (independent_gaps Q))

def A:Functions 2:=(gap false)^2
def B:Functions 2:=gap false*gap true
def D:Functions 2:=(gap true)^2

theorem all_rank_two_traces (a b:ℕ):relativeTrace 2 (a,b)=
    (gap false)^a*(gap true)^b+(-gap false)^a*(-gap true)^b:=by
  rw [relative_trace_eigenvalues,Fin.sum_univ_two]
  simp only [two_gaps_opposite];rfl

theorem quadratic_traces:relativeTrace 2 (2,0)=A+A ∧ relativeTrace 2 (1,1)=B+B ∧
    relativeTrace 2 (0,2)=D+D:=by
  simp [all_rank_two_traces,A,B,D]

def quadrics:Subalgebra ℂ (Functions 2):=Algebra.adjoin ℂ ({A,B,D}:Set (Functions 2))

theorem quadrics_relative:quadrics ≤ relativeRing 2:=by
  have half {P:Functions 2}(hm:P+P∈relativeRing 2):P∈relativeRing 2:=by
    have z:((2:ℂ)⁻¹) • (P+P)∈relativeRing 2:=(relativeRing 2).smul_mem hm _
    have e:((2:ℂ)⁻¹) • (P+P)=P:=by rw [←two_smul ℂ P,smul_smul];norm_num
    rwa [e] at z
  apply Algebra.adjoin_le;intro F hf
  rcases hf with rfl|rfl|h
  · apply half;rw [←quadratic_traces.1];exact relative_trace_in_relative _
  · apply half;rw [←quadratic_traces.2.1];exact relative_trace_in_relative _
  · rw [Set.mem_singleton_iff] at h;subst F;apply half;rw [←quadratic_traces.2.2];exact relative_trace_in_relative _

private theorem small_weights (a b:ℕ)(le:a+b≤2):
    (a,b)=(0,0) ∨ (a,b)=(0,1) ∨ (a,b)=(0,2) ∨ (a,b)=(1,0) ∨ (a,b)=(1,1) ∨ (a,b)=(2,0):=by
  have aa:a=0 ∨ a=1 ∨ a=2:=by omega
  have bb:b=0 ∨ b=1 ∨ b=2:=by omega
  rcases aa with rfl|rfl|rfl <;>rcases bb with rfl|rfl|rfl <;>simp_all

set_option maxHeartbeats 500000 in
theorem entire_two_brane_cone:quadrics=relativeRing 2:=by
  apply le_antisymm quadrics_relative
  rw [←entire_relative_ring]
  apply Algebra.adjoin_le
  rintro _ ⟨⟨a,b⟩,le,rfl⟩
  change a+b≤2 at le
  have aa:a≤2:=by omega
  have bb:b≤2:=by omega
  have ha:A∈quadrics:=Algebra.subset_adjoin (by simp)
  have hb:B∈quadrics:=Algebra.subset_adjoin (by simp)
  have hd:D∈quadrics:=Algebra.subset_adjoin (by simp)
  have v20:relativeTrace 2 (2,0)∈quadrics:=by rw [quadratic_traces.1];exact quadrics.add_mem ha ha
  have v11:relativeTrace 2 (1,1)∈quadrics:=by rw [quadratic_traces.2.1];exact quadrics.add_mem hb hb
  have v02:relativeTrace 2 (0,2)∈quadrics:=by rw [quadratic_traces.2.2];exact quadrics.add_mem hd hd
  have v00:relativeTrace 2 (0,0)∈quadrics:=by simpa [all_rank_two_traces] using quadrics.add_mem quadrics.one_mem quadrics.one_mem
  have v01:relativeTrace 2 (0,1)∈quadrics:=by simpa [all_rank_two_traces] using quadrics.zero_mem
  have v10:relativeTrace 2 (1,0)∈quadrics:=by simpa [all_rank_two_traces] using quadrics.zero_mem
  rcases small_weights a b le with h|h|h|h|h|h
  · rw [h];exact v00
  · rw [h];exact v01
  · rw [h];exact v02
  · rw [h];exact v10
  · rw [h];exact v11
  · rw [h];exact v20

theorem relation:B^2=A*D:=by unfold A B D;ring

#print axioms pullback_injective
#print axioms entire_two_brane_cone
end AdS4CFT3.M2HiggsRankTwo

