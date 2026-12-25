import AdS4CFT3.TwistedVacuumProbeMesh
/-! # Positive differentiated probes for true microscopic pair counts
The centered second finite difference of the quadratic positive-part
probe equals the interval indicator away from an explicit transition
strip and stays between zero and one everywhere. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
def localPairForm {N:ℕ}(w:Point N)(f:ℝ→ℝ):(ℝ→ℝ)→ₗ[ℝ]ℝ where
  toFun F:=(∑i,∑j,f (radialX w i)*F |rpart w i-rpart w j|)/((N:ℝ)*Real.sqrt N)
  map_add' F G:=by simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' c F:=by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_div_assoc];congr 1
    rw [Finset.mul_sum];apply sum_congr rfl;intro i _;rw [Finset.mul_sum];apply sum_congr rfl;intro j _;ring
theorem localPairForm_mono {N:ℕ}(w:Point N)(f:ℝ→ℝ)(fp:∀x,0≤f x){F G:ℝ→ℝ}(mono:∀s,0≤s→F s≤G s):localPairForm w f F≤localPairForm w f G:=by
  apply div_le_div_of_nonneg_right _ (by positivity);apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  exact mul_le_mul_of_nonneg_left (mono _ (abs_nonneg _)) (fp _)
def secondProbe (x h:ℝ):ℝ→ℝ:=(h^2)⁻¹ • (probe (x+h)-2 • probe x+probe (x-h))
theorem second_eval (x h s:ℝ):secondProbe x h s=(probe (x+h) s-2*probe x s+probe (x-h) s)/h^2:=by
  unfold secondProbe;simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,two_smul];ring
theorem second_edges {x h s:ℝ}(hp:0<h)(xh:h≤x)(sp:0≤s):
    secondProbe x h s∈Set.Icc 0 1 ∧ (s≤x-h→secondProbe x h s=1) ∧ (x+h<s→secondProbe x h s=0):=by
  have xp:h≤x:=xh
  rw [second_eval,probe_eval (by linarith:0≤x+h) sp,probe_eval (by linarith:0≤x) sp,probe_eval (by linarith:0≤x-h) sp]
  have hp2:=sq_pos_of_pos hp
  by_cases a:s≤x-h
  · rw [max_eq_left (by linarith:0≤x+h-s),max_eq_left (by linarith:0≤x-s),max_eq_left (by linarith:0≤x-h-s)]
    have e:((x+h-s)^2/2-2*((x-s)^2/2)+(x-h-s)^2/2)/h^2=1:=by field_simp [hp.ne'] <;>ring
    rw [e];exact ⟨⟨zero_le_one,le_rfl⟩,fun _=>rfl,fun H=>by linarith⟩
  have a':x-h<s:=lt_of_not_ge a
  rw [max_eq_right (by linarith:x-h-s≤0)]
  by_cases b:s≤x
  · rw [max_eq_left (by linarith:0≤x+h-s),max_eq_left (by linarith:0≤x-s)];simp only [zero_pow (by decide:2≠0),zero_div,add_zero]
    have z:(s-x+h)^2≤h^2:=(sq_le_sq₀ (by linarith) hp.le).mpr (by linarith)
    constructor
    · constructor;apply div_nonneg _ hp2.le;nlinarith only [z,hp2]
      apply (div_le_iff₀ hp2).mpr;nlinarith only [sq_nonneg (s-x+h)]
    exact ⟨fun H=>(a H).elim,fun H=>by linarith⟩
  have b':x<s:=lt_of_not_ge b
  rw [max_eq_right (by linarith:x-s≤0)];simp only [zero_pow (by decide:2≠0),zero_div,mul_zero,sub_zero,add_zero]
  by_cases c:s≤x+h
  · rw [max_eq_left (by linarith:0≤x+h-s)]
    have z:(x+h-s)^2≤h^2:=(sq_le_sq₀ (by linarith) hp.le).mpr (by linarith)
    refine ⟨⟨by positivity,(div_le_iff₀ hp2).mpr (by nlinarith only [z,hp2])⟩,fun H=>(a H).elim,fun H=>by linarith⟩
  · rw [max_eq_right (by linarith:x+h-s≤0)];simp [a]
theorem positive_probe_sandwich {R h s:ℝ}(hp:0<h)(small:2*h≤R)(sp:0≤s):
    secondProbe (R-h) h s≤(if s≤R then (1:ℝ) else 0) ∧ (if s≤R then (1:ℝ) else 0)≤secondProbe (R+h) h s:=by
  have lo:=second_edges (x:=R-h) hp (by linarith) sp
  have hi:=second_edges (x:=R+h) hp (by linarith) sp
  split_ifs with z
  · exact ⟨lo.1.2,(hi.2.1 (by linarith)).ge⟩
  · exact ⟨(lo.2.2 (by linarith)).le,hi.1.1⟩
theorem centered_stat {N:ℕ}(w:Point N)(f:ℝ→ℝ)(R h:ℝ):
    localPairForm w f (secondProbe R h)=(pairObservable w f (R+h)-2*pairObservable w f R+pairObservable w f (R-h))/h^2:=by
  unfold secondProbe;rw [map_smul,map_add,map_sub,map_nsmul];simp only [two_nsmul,smul_eq_mul]
  change (h^2)⁻¹*((pairObservable w f (R+h)-(pairObservable w f R+pairObservable w f R))+pairObservable w f (R-h))=_
  ring
#print axioms positive_probe_sandwich
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

