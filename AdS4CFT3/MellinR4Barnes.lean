import AdS4CFT3.MellinR4Ward
/-! # Barnes measurement of three M-theory higher-derivative tree slices
Choose the physical R⁴ vertex orientation with *positive* flat polarization
square. Wilson coefficients multiply these unit-coefficient observables
separately. This choice yields the standard CPY (1804.00949) γ₂₀=−192
rather than assuming γ₂₀ to normalize a contact diagram. -/
namespace AdS4CFT3.MellinR4Barnes
open Real MeasureTheory BarnesProfile BarnesFirst MellinR4Vertex MellinRCurrent
open MellinExchangeMoment MellinQuadrature MellinProjection MellinAllSpin MellinTwistFour
noncomputable section
inductive Slice | lead | elastic | mixed deriving DecidableEq
def weights (i:Slice)(p:List ℚ):List ℚ:=match i with
 | .lead=>scale (-1536/35) (add (scale 3 (Zp (Zp p))) (add (scale (-3) (Zp p)) p))
 | .elastic=>scale (-256/105) (add (scale 119 (Zp (Zp (Zp (Zp p))))) (scale 19 (Zp (Zp p))))
 | .mixed=>scale (1280/21) (add (scale 5 (Zp (Zp (Zp (Zp p))))) (Zp (Zp p)))
def vertex (i:Slice)(q:ℂ):ℂ:=match i with
 | .lead=>R (times (-1) (two 1 2 q))
 | .elastic=>R (times (-1) (two 1 4 q))
 | .mixed=>R (times (-1) (four 1 4 (1+q)))
theorem select (v:ℂ):
    vertex .lead (2*v)=1536/35*(3*v^2-3*v+1) ∧
    vertex .elastic (2*v)=256/105*(119*v^2+19) ∧
    vertex .mixed (2*v)=1280/21*(5*v^2+1):=by
  simp only [vertex,R,times,two,four,aa,ab,ba,bb,bc,bd];constructor <;>(try constructor) <;>ring
def outer (i:Slice)(v:ℝ):ℂ:=match i with
 | .lead=> -MellinDoublePole.outer (line v) 2
 | .elastic=> -MellinDoublePole.outer (line v) 4
 | .mixed=> MellinMixedBarnes.outerMix (1+line v) 4
theorem out₂(v:ℝ):MellinDoublePole.outer (line v) 2=K₀ v:=by
  rw [MellinDoublePole.outer,show 1-(4-(2:ℂ)-line v)/2=line v/2 by ring,kernel]
def point (i:Slice)(n:ℕ)(v:ℝ):=outer i v*vertex i (line v)*binomC (z (1/4) v-1) n
def row (i:Slice)(n:ℕ):=moment 1 0 (weights i (MellinProjection.lp n))
theorem reduce (i:Slice)(n:ℕ)(v:ℝ):point i n v=evalAt (z (1/4) v) 0 (weights i (MellinProjection.lp n))*B₀ v:=by
  have hh:=select (z (1/4) v);have E:line v=2*z (1/4) v:=rfl
  rw [←E] at hh
  cases i <;>simp only [point,outer,out₂,MellinTwistFourPole.outer4,MellinMixedBarnes.kout,hh.1,hh.2.1,hh.2.2,
     B₀,weights,Zp,MellinProjection.lp,eval_add,eval_scale,eval_z,eval_taylor] <;>push_cast <;>ring
theorem contour (i:Slice)(n:ℕ):B (point i n)=(row i n:ℂ):=by
  rw [show point i n= _ from funext (reduce i n)];exact (exact_quadrature _).1
def h (i:Slice)(j:ℕ):=match i with |.lead=>j+2| _=>j+3
def raw (i:Slice)(j:ℕ):ℚ:=∑k∈Finset.range (j+3),anti (h i j) k*row i (j+2-k)
def integral (i:Slice)(j:ℕ):ℂ:=∑k∈Finset.range (j+3),(anti (h i j) k:ℂ)*B (point i (j+2-k))
theorem measured (i:Slice)(j:ℕ):integral i j=(raw i j:ℂ):=by
  simp only [integral,raw,contour,Rat.cast_sum,Rat.cast_mul]
theorem zeroes:raw .lead 0= -256/175 ∧ raw .elastic 0= -2176/875 ∧ raw .mixed 0=128/49:=by decide +kernel
#print axioms measured
end
end AdS4CFT3.MellinR4Barnes
