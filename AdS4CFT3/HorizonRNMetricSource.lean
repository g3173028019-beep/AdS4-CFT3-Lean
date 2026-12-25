import AdS4CFT3.HorizonRNSourceMap
/-! # Solving the actual two-channel holographic pure-metric source problem
Both infalling amplitudes and the electric momentum are constructed, not
assumed to exist. h is the metric gauge invariant, with zero electric source
and hᵧᵧ=0. ht can in particular be the pure energy-density source −h/K. -/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hor.RN.UV
def metric (K c e h A S U T:ℂ):=K*h/(6*(c-e))*(c*(A/S)-e*(U/T))
theorem pure_exists {K c e ν A B U V s:ℂ}(hk:K≠0)(hn:ν≠0)(hd:c≠e)(hs:source s A B≠0)(ht:source s U V≠0)
 (a h z:ℂ):
 ∃R J j:ℂ,EJL a K c ν h 0 (metric K c e h A (source s A B) U (source s U V)) j 0 z A B s R ∧
 EJL a K e ν h 0 (metric K c e h A (source s A B) U (source s U V)) j 0 z U V s J:=by
 let S:=source s A B;let T:=source s U V
 let r:=K*src c ν h 0/S;let q:=K*src e ν h 0/T
 let p:=metric K c e h A S U T
 let j:=(-(3/4:ℂ)*c*p-a*K/2*z-r*A)/(ν*K)
 have s0:S≠0:=hs;have t0:T≠0:=ht;have d0:c-e≠0:=sub_ne_zero.mpr hd
 have first:r*A=resp c ν K p j+localTerm a K c 0 z:=by unfold j resp localTerm;field_simp[hn,hk];ring
 have diff:r*A-q*U= -(3/4:ℂ)*(c-e)*p:=by unfold p r q metric src;field_simp[d0,s0,t0];ring
 refine ⟨r,q,j,⟨first,?_⟩,⟨?_,?_⟩⟩
 · change r*S=_;exact div_mul_cancel₀ _ s0
 · change q*U=resp e ν K p j+localTerm a K e 0 z
   unfold resp localTerm at first ⊢;linear_combination (norm:=ring) first-diff
 · change q*T=_;exact div_mul_cancel₀ _ t0
end AdS4CFT3.Planar.Hor.RN.UV
