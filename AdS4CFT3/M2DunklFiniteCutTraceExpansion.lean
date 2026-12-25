import AdS4CFT3.M2DunklFiniteExactCubicTrace
import AdS4CFT3.M2DunklFiniteTraceCensus
/-! # Single-, double-, and triple-trace channels of one true cubic cut
Before the Weyl-order average the three-trace channel is nonzero
and is kept explicitly. All traces are in the finite-rank polynomial
model: no algebraic independence or formal large-N rank is presumed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def pairTrace (N m s:ℕ):Wave N:=powerSum N s*powerSum N (m-s)
def tripleTrace (N m t s:ℕ):Wave N:=powerSum N t*powerSum N s*powerSum N (m-t-s)

theorem unified_drift (c:ℂ)(a l:ℕ):
    driftTrace N c a l=C ((1+c)*(l:ℂ))*powerSum N (a+l-1)-
      C c*∑s∈range l,pairTrace N (a+l-1) s:=by
  cases l with
  | zero=>simp [driftTrace]
  | succ l=>
    unfold driftTrace
    rw [show a+(l+1)-1=a+l by omega]
    have window:(∑s∈range (l+1),powerSum N s*powerSum N (a+(l-s)))=
        ∑s∈range (l+1),pairTrace N (a+l) s:=by
      apply Finset.sum_congr rfl;intro s h
      rw [pairTrace,show a+l-s=a+(l-s) by have g:=mem_range.mp h;omega]
    rw [←window]

theorem cut_spectator_expanded (c:ℂ)(a b r t:ℕ)(h:t≤r):
    powerSum N t*driftTrace N c a (b+(r-t))+(t:Wave N)*powerSum N (a+b+r-1)=
      C (1+c)*((b+r-t:ℕ):Wave N)*pairTrace N (a+b+r-1) t-
      C c*(∑s∈range (b+r-t),tripleTrace N (a+b+r-1) t s)+
      (t:Wave N)*powerSum N (a+b+r-1):=by
  have deg:a+(b+(r-t))-1=(a+b+r-1)-t:=by omega
  rw [unified_drift,deg,show b+(r-t)=b+r-t by omega]
  have row:powerSum N t*(∑s∈range (b+r-t),pairTrace N (a+b+r-1-t) s)=
        ∑s∈range (b+r-t),tripleTrace N (a+b+r-1) t s:=by
    simp only [Finset.mul_sum,pairTrace,tripleTrace,mul_assoc]
  rw [←row];simp only [pairTrace,map_mul,C_eq_natCast];ring

theorem sum_color_naturals (r:ℕ):
    (∑t∈range (r+1),(t:Wave N))=C ((r:ℂ)*(r+1)/2):=by
  have h:=congrArg (fun z:ℂ=>(C z:Wave N)) (TraceCensus.sum_linear r)
  simpa only [map_sum,C_eq_natCast] using h

theorem scalar_cut_in_three_channels (c:ℂ)(a b r:ℕ):
    scalarPlacement N c a b (r+1)=
      C ((1+c)^2*((r+1:ℕ):ℂ)*((b+r:ℕ):ℂ)-c*((r:ℂ)*(r+1)/2))*powerSum N (a+b+r-1)-
      C (c*(1+c))*(
        (((r+1:ℕ):Wave N)*(∑s∈range (b+r),pairTrace N (a+b+r-1) s))+
        (∑t∈range (r+1),((b+r-t:ℕ):Wave N)*pairTrace N (a+b+r-1) t))+
      C (c^2)*(∑t∈range (r+1),∑s∈range (b+r-t),tripleTrace N (a+b+r-1) t s):=by
  have e:=Finset.sum_congr (s₁:=range (r+1)) rfl fun t h=>
    cut_spectator_expanded (N:=N) c a b r t (by have k:=mem_range.mp h;omega)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc (C (1+c)),←Finset.mul_sum,
    ←Finset.sum_mul,sum_color_naturals] at e
  rw [scalarPlacement,Finset.sum_add_distrib,←Finset.sum_mul,sum_color_naturals,e,unified_drift,show a+(b+r)-1=a+b+r-1 by omega]
  simp only [map_sub,map_mul,map_pow,C_eq_natCast];ring

#print axioms scalar_cut_in_three_channels
end AdS4CFT3.M2DunklFinite
