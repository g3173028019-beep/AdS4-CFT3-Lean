import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic

/-!
# A second horizon derivative at a simple zero of the KG coefficient

If (A P)'=B, A vanishes simply, and P has a finite horizon limit p,
the next normal derivative is not free data. L'Hôpital applies to
[B A−A′(A P)]/A². The apparent singular derivative collapses because
the two B A′ terms cancel *before* division by A. This lemma only
needs jets of A and B that have finite limits; it does not assume a
priori regularity of P′ at the singular endpoint.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

theorem simple_zero_second_jet {R a aa b bb p : ℝ} {A A1 A2 B B1 P : ℝ→ℝ}
    (a0 : a≠0) (An : ∀ r,R<r → A r≠0)
    (dA : ∀ r,R<r → HasDerivAt A (A1 r) r)
    (ddA : ∀ r,R<r → HasDerivAt A1 (A2 r) r)
    (dB : ∀ r,R<r → HasDerivAt B (B1 r) r)
    (flux : ∀ r,R<r → HasDerivAt (fun t=>A t*P t) (B r) r)
    (hA : Tendsto A (𝓝[>]R) (𝓝 0)) (hA1 : Tendsto A1 (𝓝[>]R) (𝓝 a))
    (hA2 : Tendsto A2 (𝓝[>]R) (𝓝 aa)) (hB : Tendsto B (𝓝[>]R) (𝓝 b))
    (hB1 : Tendsto B1 (𝓝[>]R) (𝓝 bb)) (hP : Tendsto P (𝓝[>]R) (𝓝 p)) :
    Tendsto (deriv P) (𝓝[>]R) (𝓝 ((bb-aa*p)/(2*a))) := by
  let N:=fun r=>B r*A r-A1 r*(A r*P r)
  let Q:=fun r=>A r^2
  have j (r : ℝ) (e : R<r) : HasDerivAt N (A r*(B1 r-A2 r*P r)) r:=by
    apply (((dB r e).fun_mul (dA r e)).fun_sub ((ddA r e).fun_mul (flux r e))).congr_deriv
    ring
  have k (r : ℝ) (e : R<r) : HasDerivAt Q (2*A r*A1 r) r:=by
    simpa [Q] using (dA r e).fun_pow 2
  have eq (r : ℝ) (e : R<r) : deriv P r=N r/Q r:=by
    have E:P=ᶠ[𝓝 r] (fun t=>(A t*P t)/A t):=by
      filter_upwards [Ioi_mem_nhds e] with t p
      field_simp [An t p]
    have H:=((flux r e).fun_div (dA r e) (An r e)).congr_of_eventuallyEq E
    convert H.deriv using 1 <;> dsimp [N,Q] <;> ring
  have hn:∀ᶠ r in 𝓝[>]R,A1 r≠0:=hA1.eventually (isOpen_ne.mem_nhds a0)
  have qn:∀ᶠ r in 𝓝[>]R,2*A r*A1 r≠0:=by
    filter_upwards [self_mem_nhdsWithin,hn] with r e n using mul_ne_zero (mul_ne_zero two_ne_zero (An r e)) n
  have dN:∀ᶠ r in 𝓝[>]R,HasDerivAt N (A r*(B1 r-A2 r*P r)) r:=
    by filter_upwards [self_mem_nhdsWithin] with r e using j r e
  have dQ:∀ᶠ r in 𝓝[>]R,HasDerivAt Q (2*A r*A1 r) r:=
    by filter_upwards [self_mem_nhdsWithin] with r e using k r e
  have n0:Tendsto N (𝓝[>]R) (𝓝 0):=by simpa [N] using (hB.mul hA).sub (hA1.mul (hA.mul hP))
  have q0:Tendsto Q (𝓝[>]R) (𝓝 0):=by simpa [Q] using hA.pow 2
  have h:Tendsto (fun r=>(A r*(B1 r-A2 r*P r))/(2*A r*A1 r))
      (𝓝[>]R) (𝓝 ((bb-aa*p)/(2*a))):=by
    apply ((hB1.sub (hA2.mul hP)).div (hA1.const_mul 2) (mul_ne_zero two_ne_zero a0)).congr'
    filter_upwards [self_mem_nhdsWithin,hn] with r e n
    dsimp only [Pi.div_apply];field_simp [An r e,n] <;> ring
  exact (HasDerivAt.lhopital_zero_nhdsGT dN dQ qn n0 q0 h).congr'
    (by filter_upwards [self_mem_nhdsWithin] with r e using (eq r e).symm)

#print axioms simple_zero_second_jet
end AdS4CFT3.Scalar.Thermal.Polar
