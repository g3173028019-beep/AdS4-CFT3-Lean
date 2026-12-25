import AdS4CFT3.MellinEvenKKMackQ
/-! # Exact finite angular quadrature of the genuine Mellin line integral

For twist-eight spin-two in the [0040] block, a twist-four spin-six descendant can contribute. Seven-point Newton quadrature extends the exact degree-four kernel to that case. -/
namespace AdS4CFT3.MellinEvenKKNewtonSix
open Finset Polynomial MellinMackMoments MellinEvenKKBarnes MellinEvenKKPolyBarnes MellinEvenKKSupport BarnesFirst
noncomputable section
open MellinEvenKKNewton (newton)
theorem coords (d:ℂ)(P:ℂ[X])(w:ℕ→ℂ)(e:∀v:ℂ,P.eval v=∑i∈range 7,w i*rise (d+v) i)
    (l:ℕ)(hl:l<7):newton (fun r:ℕ=>P.eval (-d-r)) l=w l:=by
  have z (r:ℕ):P.eval (-d-r)=∑i∈range 7,w i*rise (-(r:ℂ)) i:=by rw [e,show d+(-d-r)= -(r:ℂ) by ring]
  interval_cases l <;>norm_num [newton,z,Finset.sum_range_succ,rise,Nat.choose,Nat.factorial] <;>ring
def numeric (b J:ℕ)(f:ℕ→ℚ):ℚ:=∑n∈range 7,newton f n*MellinEvenKKOrthogonal.projected b J n
theorem formula (b J:ℕ)(P:ℂ[X])(hp:P.natDegree≤6)(f:ℕ→ℚ)
    (hf:∀k:ℕ,k<7→P.eval (-(d b:ℂ)-k)=(f k:ℂ)):
    projection b J P=(numeric b J f:ℂ):=by
  obtain ⟨w,e⟩:=spanning (d b) 6 P hp
  have c (n:ℕ)(hn:n<7):w n=((newton (K:=ℚ) f n:ℚ):ℂ):=by
    rw [←coords _ P w e _ hn];unfold newton;push_cast;congr 1
    apply sum_congr rfl;intro l hl;rw [hf l (by have :=mem_range.mp hl;omega)]
  have Bp (l:ℕ):B (input b P l)=∑i∈range 7,w i*B (basis b i l):=by
    rw [show input b P l=_ from funext (weighted b P 6 w e l)]
    exact weighted_integral _ _ _ (fun i _=>(contour b i l).1)
  simp only [projection,numeric,Rat.cast_sum,Rat.cast_mul,←MellinEvenKKBarnes.measured,proj,Bp,mul_sum]
  rw [sum_comm];apply sum_congr rfl;intro i hi;rw [c i (mem_range.mp hi)]
  apply sum_congr rfl;intro l hl;ring
def mackSum (b J L:ℕ)(h η τ:ℚ):ℚ:=numeric b L (fun i=>MellinEvenKKMackQ.value h η τ (-(((b:ℚ)+1)/2)-i) J)
theorem mack_integral (b J L:ℕ)(h η τ:ℚ)(hj:J≤6):
    projection b L (MellinEvenKKMack.mack h η τ J)=(mackSum b J L h η τ:ℂ):=by
  apply formula b L _ ((MellinEvenKKMack.degree ..).trans hj)
  intro i hi
  rw [MellinEvenKKMackQ.evaluates];congr 1;unfold MellinEvenKKBarnes.d;push_cast;rfl
#print axioms mack_integral
end
end AdS4CFT3.MellinEvenKKNewtonSix
