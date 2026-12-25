import AdS4CFT3.MellinQuadrature
/-! # Hypergeometric projection of the higher-spin long-multiplet log
Standard lightcone projector (Chester eqs. 25–26, 38–39). The finite
polynomial in the actual gamma-contour kernel and its integral are checked.
In particular the result is not a transcription of the tabulated moments. -/
namespace AdS4CFT3.MellinProjection
open Real MeasureTheory BarnesProfile BarnesFirst MellinExchangeMoment MellinQuadrature MellinRCurrent
noncomputable section
def lp (n:ℕ):=taylor 1 (-1) n
def rp (n:ℕ):=taylor (-1) 0 n
def both (n:ℕ):=add (lp n) (rp n)
def pk (n:ℕ):=add (scale (-6) (lp n)) (scale (-1/9) (add (scale 8 (both n)) (scale 2 (mulZ 0 (both n)))))
def px (n:ℕ):=scale (-4) (both n)
def coeffR (n:ℕ):ℚ:=moment 1 0 (pk n)-moment 2 0 (px n)

/-- In the t chart V^{t/2−1}; in the u chart V^{-u/2}. The two
binomial polynomials are the coefficients of those actual external powers. -/
def pointCoeff (n:ℕ) (v:ℝ):ℂ:=
  let q:=line v;let q':=MellinAnomalous.complement v
  let z':=z (1/4) v;
  (-K₀ v)*(binomC (z'-1) n*(D 2 q q'+C 2 q q'+T 2 q q')+
    binomC (-z') n*U 2 q' q)
theorem reduces (n:ℕ) (v:ℝ):pointCoeff n v=
    (π:ℂ)*(evalAt (z (1/4) v) 0 (pk n)*B₀ v)+evalAt (z (1/4) v) 0 (px n)*Bx v:=by
  have h:=MellinAnomalous.qa v
  have hs:=MellinAnomalous.sum v
  have hq:=crossed hs h.2.1 h.2.2 h.1
  simp only [pointCoeff,direct,contactS _ _ hs,hq.1,hq.2,B₀,Bx,pk,px,both,lp,rp,eval_add,eval_scale,eval_z,eval_taylor]
  push_cast;unfold line;ring_nf

theorem contour (n:ℕ):B (pointCoeff n)=(π:ℂ)*(coeffR n:ℂ):=by
  let f (y:ℝ):=evalAt (z (1/4) y) 0 (pk n)*B₀ y
  let g (y:ℝ):=evalAt (z (1/4) y) 0 (px n)*Bx y
  have e : pointCoeff n=fun y=>(π:ℂ)*f y+g y:=funext (reduces n)
  have eq:B (fun y=>(π:ℂ)*f y+g y)=(π:ℂ)*B f+B g:=by
    have hi:Integrable f:=integrand B₀ ki 0 (pk n)
    have hj:Integrable g:=integrand Bx xi 0 (px n)
    unfold B;rw [integral_add (hi.const_mul _) hj,integral_const_mul];ring
  rw [e,eq];dsimp only [f,g];rw [(exact_quadrature _).1,(exact_quadrature _).2,coeffR];push_cast;ring

/-- Coefficients of F_{−h}(1−V) in powers of V−1. -/
def anti (h k:ℕ):ℚ:=(h.choose k:ℚ)^2/((2*h).choose k:ℚ)
def coeffBlock (j:ℕ):ℚ:=∑ k∈Finset.range (j+3),anti (j+2) k*coeffR (j+2-k)
def integralBlock (j:ℕ):ℂ:=∑ k∈Finset.range (j+3),(anti (j+2) k:ℂ)*B (pointCoeff (j+2-k))
theorem block (j:ℕ):integralBlock j=(π:ℂ)*(coeffBlock j:ℂ):=by
  simp only [integralBlock,coeffBlock,contour,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _;ring

#print axioms block
end
end AdS4CFT3.MellinProjection
