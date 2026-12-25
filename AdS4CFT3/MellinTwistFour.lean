import AdS4CFT3.MellinTwistFourPole
import AdS4CFT3.MellinHyperProjector
/-! # Exact twist-four Y11 Barnes data before conformal descendant subtraction
Physically the u chart is V^{-1-z}, unlike twist two. The Gamma density brings
z². The two changes are included before any Taylor/Barnes projection. -/
namespace AdS4CFT3.MellinTwistFour
open Real MeasureTheory BarnesProfile BarnesFirst MellinExchangeMoment MellinQuadrature MellinRCurrent
open MellinTwistFourPole MellinProjection
noncomputable section
abbrev Zp (p:List ℚ):=mulZ 0 p
def cc (p:List ℚ):=add (scale (2/9) (Zp (Zp (Zp p)))) (add (scale (4/3) (Zp (Zp p))) (scale (8/3) (Zp p)))
def xx (p:List ℚ):=add (scale 4 (Zp (Zp p))) (scale (16/3) (Zp p))
def left (n:ℕ):=MellinQuadrature.taylor 1 (-1) n
def right (n:ℕ):=MellinQuadrature.taylor (-1) (-1) n
def pair (n:ℕ):=add (left n) (right n)
def pk4 (n:ℕ):=add (scale (-8) (Zp (Zp (left n)))) (scale (-1) (cc (pair n)))
def px4 (n:ℕ):=scale (-1) (xx (pair n))
def row (n:ℕ):ℚ:=moment 1 0 (pk4 n)-moment 2 0 (px4 n)
def point (n:ℕ)(v:ℝ):ℂ:=
  let q:=line v;let z':=z (1/4) v;
  (-(MellinDoublePole.outer q 4))*(binomC (z'-1) n*(D 4 q (-q)+C 4 q (-q)+T 4 q (-q))+
    binomC (-z'-1) n*U 4 (-q) q)
theorem reduce (n:ℕ)(v:ℝ):point n v=
    (π:ℂ)*(evalAt (z (1/4) v) 0 (pk4 n)*B₀ v)+evalAt (z (1/4) v) 0 (px4 n)*Bx v:=by
  have h:=MellinAnomalous.qa v
  have e:=crossed4 h.2.1 h.2.2 h.1
  rw [show line v/2=z (1/4) v by unfold line;ring] at e
  simp only [point,outer4,direct4,contact4,zero_add,B₀,Bx,pk4,px4,pair,cc,xx,Zp,left,right,
    eval_add,eval_scale,eval_z,eval_taylor]
  push_cast;unfold MellinTwistFourPole.px pc at e
  simp only [one_mul,neg_one_mul] 
  linear_combination -(K₀ v*binomC (z (1/4) v-1) n)*e.1-(K₀ v*binomC (-(z (1/4) v)-1) n)*e.2
theorem contour (n:ℕ):B (point n)=(π:ℂ)*(row n:ℂ):=by
  let f (v:ℝ):=evalAt (z (1/4) v) 0 (pk4 n)*B₀ v
  let g (v:ℝ):=evalAt (z (1/4) v) 0 (px4 n)*Bx v
  have e:point n=fun y=>(π:ℂ)*f y+g y:=funext (reduce n)
  have eq:B (fun y=>(π:ℂ)*f y+g y)=(π:ℂ)*B f+B g:=by
    unfold B;rw [integral_add ((integrand B₀ ki 0 (pk4 n)).const_mul _) (integrand Bx xi 0 (px4 n)),integral_const_mul];ring
  rw [e,eq];dsimp only [f,g];rw [(exact_quadrature _).1,(exact_quadrature _).2,row];push_cast;ring
/-- Correct second-twist power: h=j+3 in F_{−h}, Taylor coefficient h−1. -/
def block4 (j:ℕ):ℚ:=∑ k∈Finset.range (j+3),anti (j+3) k*row (j+2-k)
def integral4 (j:ℕ):ℂ:=∑ k∈Finset.range (j+3),(anti (j+3) k:ℂ)*B (point (j+2-k))
theorem block (j:ℕ):integral4 j=(π:ℂ)*(block4 j:ℂ):=by
  simp only [integral4,block4,contour,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _;ring
#print axioms block
end
end AdS4CFT3.MellinTwistFour
