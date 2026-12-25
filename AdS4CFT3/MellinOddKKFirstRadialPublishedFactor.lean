import AdS4CFT3.MellinOddKKFirstRadialClosedSource
import Mathlib.Tactic
/-!
# Closed first inward primary ratio from the two physical transfers

This module contains the final rational identity, *not* the
yet separate proof of the original depth-one Mack coefficients.
Let A=a₀(p), J=2l. After factoring the leading angular weight,
the q=1 Ward equation subtracts a same-spin and a J+2 descendant.
The formula reduces exactly to the independently recorded
first-inward primary ratio, at every continuous regular p,J.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialPublishedFactor
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def X (A J:ℚ):ℚ:=(A+J)^2*(2*A+J)*(2*A+J-1)/
  (2*(2*A+2*J-1)*(2*A+2*J+1)*(4*A+2*J-1))

def Y (J:ℚ):ℚ:=-2*J*(J-1)/(2*J-1)

def shiftA (A J:ℚ):ℚ:=(A+J)*(A+1/2)/(A*(A+J+1/2))

def shiftJ (A J:ℚ):ℚ:=(A+J)*(A+J+1)/(16*(A+J+1/2)*(A+J+3/2))

def bare (A J:ℚ):ℚ:=(A-1/2)/(16*(A-1/2+J)*(A+3/2+J))+
  (A-1/2)^2/(4*(A+1/2))

def ward (p J:ℚ):ℚ:=128*(p+1)*(p-1)*(p+2*J)*(p+2*J+2)/
  (3*(p+2)*p*(p+2*J+1)*(p+2*J+3))

def primaryRatio (p J:ℚ):ℚ:=
  let A:=(p+4)/2
  (shiftA A J*bare A J-X A J-shiftJ A J*Y (J+2))*16*ward p J/ward (p+2) J

def published (J p:ℚ):ℚ:=
  2*(p-1)*(p+2)*(p+2*J)*((2*J+3)*p+2*J^2+10*J+10)/
    ((2*J+3)*p*(p+2*J+1)*(2*p+2*J+7))

def angularDifference (A J:ℚ):ℚ:=
  (A-1)*(A+J)*(2*A-1)*(2*A*J+3*A+J^2+J-1)/
    (2*A*(2*J+3)*(2*A+2*J+1)*(4*A+2*J-1))

theorem angular_reduced {A J:ℚ} (hA:1<A) (hJ:0≤J):
    shiftA A J*bare A J-X A J-shiftJ A J*Y (J+2)=angularDifference A J:=by
  have A0:0<A:=by linarith
  have H1:0<A-1/2+J:=by linarith
  have H2:0<2*A+2*J-1:=by linarith
  have H3:0<4*A+2*J-1:=by linarith
  unfold shiftA bare X shiftJ Y angularDifference
  rw [show 2*(J+2)-1=2*J+3 by ring]
  have d1:A-1/2+J≠0:=by linarith
  have d2:2*A+2*J-1≠0:=by linarith
  have d3:4*A+2*J-1≠0:=by linarith
  field_simp [d1,d2,d3] <;> ring_nf
  have N1:-1+A*2+J*2≠0:=by linarith
  have N2:-1+A*4+J*2≠0:=by linarith
  have N3:1-A*6+A*J*12+A^2*8-J*4+J^2*4≠0:=by
    rw [show 1-A*6+A*J*12+A^2*8-J*4+J^2*4=(2*A+2*J-1)*(4*A+2*J-1) by ring]
    exact mul_ne_zero d2 d3
  field_simp [N1,N2,N3] <;> ring

def headRatio (p J:ℚ):ℚ:=
  (p-1)*(p+4)*(p+2*J)*(p+2*J+5)/
    (p*(p+3)*(p+2*J+1)*(p+2*J+4))

theorem head_reduced {p J:ℚ} (hp:1<p) (hJ:0≤J):ward p J/ward (p+2) J=headRatio p J:=by
  have hp0:0<p:=by linarith
  have hp1:0<p-1:=by linarith
  unfold ward headRatio
  rw [show p+2-1=p+1 by ring]
  field_simp (disch:=positivity) <;> ring

theorem reduced {p J:ℚ} (hp:1<p) (hJ:0≤J):primaryRatio p J=published J p:=by
  have hp0:0<p:=by linarith
  have hp1:0<p-1:=by linarith
  unfold primaryRatio;dsimp only
  rw [angular_reduced (by linarith) hJ]
  rw [show angularDifference ((p+4)/2) J*16*ward p J/ward (p+2) J=
       angularDifference ((p+4)/2) J*16*(ward p J/ward (p+2) J) by ring,
    head_reduced hp hJ]
  unfold angularDifference headRatio published
  have N:4*((p+4)/2)+2*J-1≠0:=by linarith
  field_simp [N] <;> ring_nf
  have M:14+p*4+J*4≠0:=by linarith
  field_simp [M] <;> ring

#print axioms reduced
end AdS4CFT3.MellinOddKKFirstRadialPublishedFactor
