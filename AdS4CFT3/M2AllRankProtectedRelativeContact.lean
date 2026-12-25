import AdS4CFT3.M2AllRankProtectedExchangeSources
import Mathlib.Data.Matrix.Basis
/-!
# The genuine traceless-sector contact, after removing the free center

The projection is the same exact matrix source projection used by the
original localized covariance, not a classical eigenvalue reduction.
A full color contraction of the projected two-source contact leaves
N²−1 rather than N², and is nonzero for every N≥2 and nonzero flavor
bracket. This is a finite-rank quantum contact check on the relative
sector, not an identification of every ABJM multiplet.
-/
noncomputable section
open scoped Classical
open Finset Matrix
open AdS4CFT3.M2FIRankTwo.Ordered
namespace AdS4CFT3.M2AllRankOrdered
variable {N r:ℕ}

lemma projected_trace_product (h:0<N) (C D:ColorMatrix N):
    (traceless D*traceless C).trace=(D*C).trace-D.trace*C.trace/(N:ℂ):=by
  have NZ:(N:ℂ)≠0:=by exact_mod_cast h.ne'
  simp only [traceless,centralPiece,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
    smul_eq_mul]
  field_simp
  ring

theorem actual_projected_source_contact (h:0<N) (y:Fin r→Spinor)
    (A B:Fin r) (adj:B.val=A.val+1) (C D:ColorMatrix N):
    normalized 0 (fun x=>matrixPair x y A B (traceless C) (traceless D))-
      normalized 0 (fun x=>matrixPair x (exchangeSpinors A B y) B A
        (traceless C) (traceless D))=
        ((D*C).trace-D.trace*C.trace/(N:ℂ))*flavor (y A) (y B):=by
  rw [actual_localized_matrix_contact y A B adj,projected_trace_product h]

def relativeColorProbe (x:Fin N→ℝ) (y:Fin r→Spinor) (s t:Fin r):ℂ:=
  ∑a:Fin N,∑b:Fin N,matrixPair x y s t
    (traceless (Matrix.single a b (1:ℂ))) (traceless (Matrix.single b a (1:ℂ)))

lemma trace_matrix_unit (a b:Fin N):
    (Matrix.single a b (1:ℂ)).trace=if a=b then 1 else 0:=by
  by_cases H:a=b
  · subst b; simp
  · simp [H]

lemma relative_color_contact_weight (h:0<N):
    (∑a:Fin N,∑b:Fin N,
      (traceless (Matrix.single b a (1:ℂ))*traceless (Matrix.single a b (1:ℂ))).trace)=
      (N:ℂ)^2-1:=by
  simp_rw [projected_trace_product h,Matrix.single_mul_single_same,one_mul,
    Matrix.trace_single_eq_same,trace_matrix_unit]
  have E:(∑a:Fin N,∑b:Fin N,
      (1-(if b=a then (1:ℂ) else 0)*(if a=b then 1 else 0)/(N:ℂ)))=
      ∑a:Fin N,∑b:Fin N,(1-(if a=b then (N:ℂ)⁻¹ else 0)):=by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases H:a=b
    · simp [H]
    · simp [H,Ne.symm H]
  rw [E]
  simp only [sum_sub_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Finset.sum_ite_eq,mem_univ,ite_true]
  have NZ:(N:ℂ)≠0:=by exact_mod_cast h.ne'
  field_simp

theorem true_relative_color_exchange (h:0<N) (x:Fin N→ℝ)
    (y:Fin r→Spinor) (A B:Fin r) (adj:B.val=A.val+1):
    relativeColorProbe x y A B=
      relativeColorProbe x (exchangeSpinors A B y) B A+
        ((N:ℂ)^2-1)*flavor (y A) (y B):=by
  have C:crossContact y A B A B=flavor (y A) (y B):=by simp [crossContact]
  unfold relativeColorProbe
  simp_rw [actual_matrix_source_contact x y A B A B adj,Equiv.swap_apply_left,
    Equiv.swap_apply_right,C,sum_add_distrib,←Finset.sum_mul]
  rw [relative_color_contact_weight h]

lemma relative_color_tame (y:Fin r→Spinor) (s t:Fin r):
    Tame (fun x:Fin N→ℝ=>relativeColorProbe x y s t):=by
  unfold relativeColorProbe
  apply tame_sum
  intro a _
  apply tame_sum
  intro b _
  exact trace_source_tame _ _ _ _ _

theorem actual_relative_color_exchange (h:0<N) (y:Fin r→Spinor)
    (A B:Fin r) (adj:B.val=A.val+1):
    normalized (N:=N) 0 (fun x=>relativeColorProbe x y A B)-
      normalized (N:=N) 0 (fun x=>relativeColorProbe x (exchangeSpinors A B y) B A)=
        ((N:ℂ)^2-1)*flavor (y A) (y B):=by
  rw [show (fun x:Fin N→ℝ=>relativeColorProbe x y A B)=
      (fun x=>relativeColorProbe x (exchangeSpinors A B y) B A+
        ((N:ℂ)^2-1)*flavor (y A) (y B)) from
        funext (fun x=>true_relative_color_exchange h x y A B adj)]
  rw [actual_normalized_contact_add 0 _ _ (relative_color_tame _ _ _) (tame_const _),
    actual_constant_probe]
  ring

theorem actual_relative_noncommutative (h:2≤N) (y:Fin r→Spinor)
    (A B:Fin r) (adj:B.val=A.val+1) (q:flavor (y A) (y B)≠0):
    normalized (N:=N) 0 (fun x=>relativeColorProbe x y A B)≠
      normalized (N:=N) 0 (fun x=>relativeColorProbe x (exchangeSpinors A B y) B A):=by
  intro E
  have H:=actual_relative_color_exchange (N:=N) (by omega) y A B adj
  rw [E,sub_self] at H
  have K:((N:ℂ)^2-1)≠0:=by
    have P:0<(N:ℝ)^2-1:=by
      have L:(2:ℝ)≤N:=by exact_mod_cast h
      nlinarith
    exact_mod_cast P.ne'
  exact (mul_ne_zero K q) H.symm

end AdS4CFT3.M2AllRankOrdered
