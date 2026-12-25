import AdS4CFT3.MellinR4Data
/-! # A finite-radius D⁶R⁴ tree observable, without any higher KK data
For the twist-two pole at s=2, insert the 2222 higher-derivative contact
amplitudes of Chester–Pufu–Yin, arXiv:1804.00949 App. B, into the actual
complex Barnes contour. The Binder–Chester–Pufu localization coefficients
(2107.10274 Eq. 2.31, normalized by 6^(2/3)/(π^(10/3)k^(4/3))) are inputs.
Neither the spin shifts nor the one-loop answer are inputs. -/
namespace AdS4CFT3.MellinD6Tree
open Real MeasureTheory Finset MellinWard MellinRCurrent BarnesProfile BarnesFirst
open MellinExchangeMoment MellinQuadrature MellinTwistFour MellinProjection
noncomputable section
/-- Factorized 2222 contact tensors on s=2, t=2v, u=2−2v. -/
def m₆ (v:ℂ):Quad ℂ:=
  ⟨128*v*(v-1)*(77*v^4-154*v^3-14*v^2+91*v+18)/77,
   -512*(v-1)*(2*v-3)*(63*v^3-175*v^2+158*v-48)/77,
   512*v*(2*v+1)*(63*v^3-14*v^2-3*v+2)/77,0,0,0⟩
def m₇ (v:ℂ):Quad ℂ:=
  ⟨128*v*(v-1)*(132*v^4-264*v^3-29*v^2+161*v+34)/11,
   -2048*(v-1)*(2*v-3)*(3*v-4)*(9*v^2-13*v+5)/11,
   2048*v*(2*v+1)*(3*v+1)*(9*v^2-5*v+1)/11,0,0,0⟩
def V (v:ℂ):= -1352960/9*MellinR4Barnes.vertex .lead (2*v)-220528*R (m₆ v)+16016*R (m₇ v)
theorem projection (v:ℂ):V v=(-68157440/3)+94535680*v-160481280*v^2+131891200*v^3-65945600*v^4:=by
  unfold V;rw [(MellinR4Barnes.select v).1];unfold R m₆ m₇;ring
def ws (p:List ℚ):List ℚ:=add (scale (68157440/3) p)
  (add (scale (-94535680) (Zp p)) (add (scale 160481280 (Zp (Zp p)))
    (add (scale (-131891200) (Zp (Zp (Zp p)))) (scale 65945600 (Zp (Zp (Zp (Zp p))))))))
def row (n:ℕ):ℚ:=moment 1 0 (ws (MellinProjection.lp n))
def point (n:ℕ)(r:ℝ):ℂ:= -MellinDoublePole.outer (line r) 2*V (z (1/4) r)*binomC (z (1/4) r-1) n
theorem analytic (n:ℕ):B (point n)=(row n:ℂ):=by
  have eq (r:ℝ):point n r=evalAt (z (1/4) r) 0 (ws (MellinProjection.lp n))*B₀ r:=by
    simp only [point,MellinR4Barnes.out₂,projection,B₀,ws,MellinProjection.lp,Zp,eval_add,eval_scale,eval_z,eval_taylor]
    push_cast;ring
  rw [show point n=_ from funext eq];exact (exact_quadrature _).1
def raw (j:ℕ):ℚ:=MellinAllSpin.project (j+2) row
def integral (j:ℕ):ℂ:=∑i∈range (j+3),(anti (j+2) i:ℂ)*B (point (j+2-i))
theorem measured (j:ℕ):integral j=(raw j:ℂ):=by simp only [integral,raw,MellinAllSpin.project,analytic,Rat.cast_sum,Rat.cast_mul]
theorem low:raw 0=32768/9 ∧ raw 2=753664/21:=by decide +kernel
#print axioms measured
#print axioms low
end
end AdS4CFT3.MellinD6Tree
