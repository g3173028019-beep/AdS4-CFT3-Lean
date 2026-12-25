import AdS4CFT3.MellinEvenKKDescendantKinematics
/-! # Elastic D⁶R⁴: all-twist, finite two-spin reconstruction of the tree

After actual lower-twist conformal descendants are removed, all remaining
elastic long data are given by a triangular rational recursion. The OPE
equality and the conformal superblock convention are explicit hypotheses;
the output is the OPE-weighted sum, not a resolved mixing eigenvalue. -/
namespace AdS4CFT3.MellinEvenKKElasticRecursion
open Finset MellinEvenKKOPE MellinEvenKKDescendantKinematics MellinEvenKKPolyBarnes
noncomputable section
def solution (m i:ℕ):ℚ:=
    (raw m (2*i) - ∑t:Fin m,
      (solution t.val 0*sub t.val m 0 (2*i)+solution t.val 1*sub t.val m 2 (2*i)))/lead m (2*i)
termination_by m
theorem lead_ne (m j:ℕ):(lead m j:ℂ)≠0:=by
  have e:lead m j≠0:=by
    intro h;have z:=lead_real m j;rw [h,Rat.cast_zero] at z;exact (lead_pos m j).ne z
  exact_mod_cast e
theorem phys_row (E:Expansion 0 MellinEvenKKElastic.logAt)(hw:E.w=phys)(m i:ℕ):
    (raw m (2*i):ℂ)=(lead m (2*i):ℂ)*E.a m i+∑t∈range m,
      (E.a t 0*(sub t m 0 (2*i):ℂ)+E.a t 1*(sub t m 2 (2*i):ℂ)):=by
  have e:=E.row m i
  simp only [Nat.zero_add,hw,MellinEvenKKOPE.diag,raw_actual] at e
  have w:(leadWeight m (2*i):ℂ)=(lead m (2*i):ℂ):=by rw [←lead_real];norm_cast
  rw [w] at e;rw [e];congr 1;apply sum_congr rfl;intro t ht
  rw [tsum_eq_sum (s:=range 2) (by intro l hl;rw [MellinEvenKKElastic.cutoff E t l (by simpa using hl),zero_mul])]
  simp [sum_range_succ,sub_actual]
theorem reconstruct (E:Expansion 0 MellinEvenKKElastic.logAt)(hw:E.w=phys)(m i:ℕ):
    E.a m i=(solution m i:ℂ):=by
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih=>
    rw [solution];push_cast
    apply (eq_div_iff (lead_ne m (2*i))).2
    rw [phys_row E hw,←Fin.sum_univ_eq_sum_range]
    have z (t:Fin m):E.a t.val 0=(solution t.val 0:ℂ) ∧ E.a t.val 1=(solution t.val 1:ℂ):=
      ⟨ih t.val t.isLt 0,ih t.val t.isLt 1⟩
    simp only [fun t:Fin m=>(z t).1,fun t:Fin m=>(z t).2];ring
#print axioms reconstruct
end
end AdS4CFT3.MellinEvenKKElasticRecursion
