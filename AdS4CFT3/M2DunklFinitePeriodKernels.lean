import AdS4CFT3.M2DunklFiniteTraceCensus
/-! # Cancellation of triple traces in the cubic hierarchy census
With d=n+1, two cut orders give a two-trace weight symmetric in
s+t=n−2. For triple traces indexed by s+t+u=n−2 it is essential
to take the cyclic sum before claiming cancellation. These identities
are coefficient calculations; they do not assume independence of the
power traces at small rank. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite.TraceCensus
open Finset

def cubicTripleWeight (s t u:ℕ):ℂ:=
  cuts (s+t+u+2) (fun q k=>if s+t+2≤q then (if t<k then (1:ℂ) else 0) else 0)
def cubicDoubleWeight (s t:ℕ):ℂ:=
  cuts (s+t+2) (fun q k=>(if s+2≤q then (k:ℂ) else 0)+
    (if s<k then ((q:ℂ)-1-s) else 0))

theorem cyclic_triple_weight (s t u:ℕ):
    cubicTripleWeight s t u+cubicTripleWeight t u s+cubicTripleWeight u s t=
      ((s:ℂ)+t+u+3)*(s+t+u+4)/2:=by
  simp only [cubicTripleWeight,triple_count];ring

theorem double_weight (s t:ℕ):
    cubicDoubleWeight s t=(((s:ℂ)+t+2)*(s+t+3)*(s+t+4)-risingThree s+2*risingThree t)/6:=by
  have split:cubicDoubleWeight s t=
    cuts (s+t+2) (fun q k=>if s+2≤q then (k:ℂ) else 0)+
      cuts (s+t+2) (fun q k=>if s<k then ((q:ℂ)-1-s) else 0):=by
    simp only [cubicDoubleWeight,cuts,Finset.sum_add_distrib]
  rw [split,outer_double_tail,inner_double_tail];push_cast;ring

theorem symmetric_double_residual (s t:ℕ):
    (((s:ℂ)+t+3)*((2*(s+t+2)-1-s)+(2*(s+t+2)-1-t)))*
      ((s:ℂ)+t+4)-6*(cubicDoubleWeight s t+cubicDoubleWeight t s)=
      3*((s:ℂ)+t+4)*(s+1)*(t+1):=by
  rw [double_weight,double_weight];unfold risingThree;ring

theorem cyclic_triple_residual (s t u:ℕ):
    3*((s:ℂ)+t+u+3)*(s+t+u+4)-
      6*(cubicTripleWeight s t u+cubicTripleWeight t u s+cubicTripleWeight u s t)=0:=by
  rw [cyclic_triple_weight];ring

/-- Multiply the final single-trace coefficient by n+2 to avoid
division by a polynomial model parameter. -/
theorem normalized_single_residual (c:ℂ)(n:ℕ):
    ((n:ℂ)+2)*((n:ℂ)+1)*((1+c)^2*n*(n-1)-c*n*(n-1)/2)-
      6*((1+c)^2*cuts n (fun q k=>(k:ℂ)*((q:ℂ)-1))-
        c*cuts n (fun _ k=>(k:ℂ)*((k:ℂ)-1)/2))=
       ((n:ℂ)+2)*(n+1)*n*(n-1)*(1+c+c^2)/4:=by
  rw [first_single,second_single];ring

#print axioms normalized_single_residual
#print axioms cyclic_triple_residual
#print axioms symmetric_double_residual
end AdS4CFT3.M2DunklFinite.TraceCensus
