import AdS4CFT3.MellinEvenKKMack
/-! # Barnes annihilation of any fixed-energy polynomial below the projected spin

We first construct the shifted rising-factorial expansion of every polynomial,
then apply the genuine absolutely-convergent gamma-line projector. This covers
all Mack descendant polynomials, not just an even quartic test shape. -/
namespace AdS4CFT3.MellinEvenKKPolyBarnes
open Finset Polynomial MellinMackMoments MellinEvenKKBarnes MellinEvenKKMack
open MeasureTheory BarnesFirst MellinQuadrature MellinEvenKKSupport
noncomputable section
def rp (z:ℂ)(i:ℕ):ℂ[X]:=rising (X+C z) i
theorem top (z:ℂ)(i:ℕ):(rp z i).Monic ∧ (rp z i).natDegree=i:=by
  induction i with
  | zero=>simp [rp,rising]
  | succ i ih=>
    have e:rp z (i+1)=rp z i*(X+C (z+i)):=by simp only [rp,rising,map_add,add_assoc]
    rw [e];exact ⟨ih.1.mul (monic_X_add_C _),by rw [natDegree_mul ih.1.ne_zero (monic_X_add_C _).ne_zero,ih.2,natDegree_X_add_C]⟩
theorem eva (z:ℂ)(i:ℕ)(u:ℂ):(rp z i).eval u=rise (z+u) i:=by simp [rp,rising_eval,add_comm]
theorem spanning (z:ℂ)(n:ℕ)(P:ℂ[X])(hp:P.natDegree≤n):
    ∃w:ℕ→ℂ,∀v:ℂ,P.eval v=∑i∈range (n+1),w i*rise (z+v) i:=by
  induction n generalizing P with
  | zero=>
    refine ⟨fun _=>P.coeff 0,fun v=>?_⟩
    rw [show P.eval v=P.coeff 0 by rw [eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega),eval_C];simp]
    simp [rise]
  | succ n ih=>
    let U:=rp z (n+1);let c:=P.coeff (n+1);let Q:=P-C c*U
    have htop:U.coeff (n+1)=1:=by
      rw [←(top z (n+1)).2];exact (top z (n+1)).1
    have deg:Q.natDegree≤n:=by
      apply natDegree_le_iff_coeff_eq_zero.mpr;intro i hi
      change (P-C c*U).coeff i=0
      rw [coeff_sub,coeff_C_mul]
      by_cases e:i=n+1
      · subst i;simp only [htop,mul_one,c,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega)),coeff_eq_zero_of_natDegree_lt
          (show U.natDegree < i by change (rp z (n+1)).natDegree < i;rw [(top ..).2];omega)];ring
    obtain ⟨w,h⟩:=ih Q deg
    refine ⟨fun i=>if i=n+1 then c else w i,fun v=>?_⟩
    rw [sum_range_succ];dsimp only;rw [if_pos rfl]
    have e:(∑i∈range (n+1),(if i=n+1 then c else w i)*rise (z+v) i)=∑i∈range (n+1),w i*rise (z+v) i:=by
      apply sum_congr rfl;intro i hi;rw [if_neg (Nat.ne_of_lt (mem_range.mp hi))]
    rw [e,←h v]
    simp only [Q,eval_sub,eval_mul,eval_C,U,eva];ring
def input (m:ℕ)(P:ℂ[X])(l:ℕ)(r:ℝ):ℂ:=K m r*P.eval (v r)*binomC (v r-(d m:ℂ)) l
def projection (m j:ℕ)(P:ℂ[X]):=proj m j (input m P)
theorem weighted (m:ℕ)(P:ℂ[X])(n:ℕ)(w:ℕ→ℂ)
    (e:∀u:ℂ,P.eval u=∑i∈range (n+1),w i*rise ((d m:ℂ)+u) i)(l:ℕ)(r:ℝ):
    input m P l r=∑i∈range (n+1),w i*basis m i l r:=by
  rw [input,e,mul_sum,sum_mul];apply sum_congr rfl;intro i hi
  simp only [basis,show BarnesProfile.z (d m) r=(d m:ℂ)+v r from rfl];ring
theorem analytic (m:ℕ)(P:ℂ[X])(l:ℕ):Integrable (input m P l):=by
  obtain ⟨w,e⟩:=spanning (d m) P.natDegree P le_rfl
  rw [show input m P l=_ from funext (weighted m P _ w e l)]
  apply integrable_finsetSum;intro i hi;exact (contour m i l).1.const_mul _
theorem annihilate (m j:ℕ)(P:ℂ[X])(deg:P.natDegree<j):projection m j P=0:=by
  obtain ⟨w,e⟩:=spanning (d m) P.natDegree P le_rfl
  have K (l:ℕ):B (input m P l)=∑i∈range (P.natDegree+1),w i*B (basis m i l):=by
    rw [show input m P l=_ from funext (weighted m P _ w e l)]
    exact weighted_integral _ _ _ (fun i _=>(contour m i l).1)
  calc
    projection m j P=∑i∈range (P.natDegree+1),w i*proj m j (basis m i):=by
      simp only [projection,proj,K,mul_sum];rw [sum_comm]
      apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro l hl;ring
    _=0:=by apply sum_eq_zero;intro i hi;rw [MellinEvenKKBarnes.orthogonal m j i (by have :=mem_range.mp hi;omega),mul_zero]
#print axioms analytic
#print axioms annihilate
end
end AdS4CFT3.MellinEvenKKPolyBarnes
