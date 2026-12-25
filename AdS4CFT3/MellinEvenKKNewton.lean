import AdS4CFT3.MellinEvenKKPolyBarnes
/-! # Exact finite angular quadrature of the genuine Mellin line integral

A degree-four residue is determined by five Newton evaluations at v=−d−r.
The matrix converting them to Pochhammer coefficients is the finite binomial
difference, so actual Barnes projectors reduce to exact rational arithmetic
when all kinematic parameters are rational. -/
namespace AdS4CFT3.MellinEvenKKNewton
open Finset Polynomial MellinMackMoments MellinEvenKKBarnes MellinEvenKKPolyBarnes MellinEvenKKSupport BarnesFirst
noncomputable section
def newton {K:Type*}[Field K][CharZero K](f:ℕ→K)(n:ℕ):K:=
  (∑r∈range (n+1),(-1:K)^r*(n.choose r:K)*f r)/(n.factorial:K)
theorem coords (d:ℂ)(P:ℂ[X])(w:ℕ→ℂ)(e:∀v:ℂ,P.eval v=∑i∈range 5,w i*rise (d+v) i)
    (l:ℕ)(hl:l<5):newton (fun r:ℕ=>P.eval (-d-r)) l=w l:=by
  have z (r:ℕ):P.eval (-d-r)=∑i∈range 5,w i*rise (-(r:ℂ)) i:=by rw [e,show d+(-d-r)= -(r:ℂ) by ring]
  interval_cases l <;>norm_num [newton,z,Finset.sum_range_succ,rise,Nat.choose,Nat.factorial] <;>ring
def numeric (b J:ℕ)(f:ℕ→ℚ):ℚ:=∑n∈range 5,newton f n*MellinEvenKKOrthogonal.projected b J n
theorem formula (b J:ℕ)(P:ℂ[X])(hp:P.natDegree≤4)(f:ℕ→ℚ)
    (hf:∀k:ℕ,k<5→P.eval (-(d b:ℂ)-k)=(f k:ℂ)):
    projection b J P=(numeric b J f:ℂ):=by
  obtain ⟨w,e⟩:=spanning (d b) 4 P hp
  have c (n:ℕ)(hn:n<5):w n=((newton (K:=ℚ) f n:ℚ):ℂ):=by
    rw [←coords _ P w e _ hn];unfold newton;push_cast;congr 1
    apply sum_congr rfl;intro l hl;rw [hf l (by have :=mem_range.mp hl;omega)]
  have Bp (l:ℕ):B (input b P l)=∑i∈range 5,w i*B (basis b i l):=by
    rw [show input b P l=_ from funext (weighted b P 4 w e l)]
    exact weighted_integral _ _ _ (fun i _=>(contour b i l).1)
  simp only [projection,numeric,Rat.cast_sum,Rat.cast_mul,←MellinEvenKKBarnes.measured,proj,Bp,mul_sum]
  rw [sum_comm];apply sum_congr rfl;intro i hi;rw [c i (mem_range.mp hi)]
  apply sum_congr rfl;intro l hl;ring
#print axioms formula
end
end AdS4CFT3.MellinEvenKKNewton
