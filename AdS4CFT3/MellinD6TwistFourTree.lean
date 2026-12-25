import AdS4CFT3.MellinD6Spectrum
/-! # Actual finite-radius 2222 D⁶R⁴ projection one twist higher
The s=4 elastic Mellin residue carries the extra v² from its shifted Barnes
density. It fixes a diagonal matrix element in the two-dimensional
twist-four double-trace space, not either mixing eigenvalue. -/
namespace AdS4CFT3.MellinD6TwistFourTree
open Real MeasureTheory Finset MellinWard MellinRCurrent BarnesProfile BarnesFirst
open MellinExchangeMoment MellinQuadrature MellinTwistFour MellinProjection
noncomputable section
def a₆ (v:ℂ):= -256*(v-1)*(329*v^4-896*v^3+1374*v^2-1423*v+418)/77
def b₆ (v:ℂ):=256*(v-1)*(21*v^3-49*v^2+16*v+14)/77
def a₇ (v:ℂ):= -256*(v-1)*(6716*v^4-18232*v^3+30183*v^2-33247*v+9902)/143
def b₇ (v:ℂ):=512*(v-1)*(18*v^3-42*v^2+13*v+13)/11
def m₆ (v:ℂ):Quad ℂ:=⟨128*(v^2-1)*(77*v^4-56*v^2-244)/77,a₆ v,a₆ (-v),b₆ v,-512*(21*v^4+65*v^2-14)/77,b₆ (-v)⟩
def m₇ (v:ℂ):Quad ℂ:=⟨128*(v^2-1)*(1573*v^4-462*v^2-6420)/143,a₇ v,a₇ (-v),b₇ v,-1024*(18*v^4+55*v^2-13)/11,b₇ (-v)⟩
def V (v:ℂ):= -1352960/9*MellinR4Barnes.vertex .elastic (2*v)-220528*R (m₆ v)+16016*R (m₇ v)
theorem projection (v:ℂ):V v= -327680/27*(15120*v^4+22897*v^2+2417):=by
  unfold V;rw [(MellinR4Barnes.select v).2.1];unfold R m₆ m₇ a₆ b₆ a₇ b₇;ring
def M (p:List ℚ):List ℚ:=Zp (Zp p)
def ws (p:List ℚ):List ℚ:=add (scale (792002560/27) (M p)) (add (scale (7502888960/27) (M (M p))) (scale 183500800 (M (M (M p)))))
def row (n:ℕ):ℚ:=moment 1 0 (ws (MellinProjection.lp n))
def point (n:ℕ)(r:ℝ):ℂ:= -MellinDoublePole.outer (line r) 4*V (z (1/4) r)*binomC (z (1/4) r-1) n
theorem analytic (n:ℕ):B (point n)=(row n:ℂ):=by
  have eq (r:ℝ):point n r=evalAt (z (1/4) r) 0 (ws (MellinProjection.lp n))*B₀ r:=by
    simp only [point,MellinTwistFourPole.outer4,projection,B₀,ws,M,MellinProjection.lp,Zp,eval_add,eval_scale,eval_z,eval_taylor]
    push_cast;ring
  rw [show point n=_ from funext eq];exact (exact_quadrature _).1
def raw (j:ℕ):ℚ:=∑i∈range (j+3),anti (j+3) i*row (j+2-i)
def integral (j:ℕ):ℂ:=∑i∈range (j+3),(anti (j+3) i:ℂ)*B (point (j+2-i))
theorem measured (j:ℕ):integral j=(raw j:ℂ):=by simp only [integral,raw,analytic,Rat.cast_sum,Rat.cast_mul]
theorem low:raw 0= -10780672/45 ∧ raw 2=131072000/693:=by decide +kernel
#print axioms measured
#print axioms low
end
end AdS4CFT3.MellinD6TwistFourTree
