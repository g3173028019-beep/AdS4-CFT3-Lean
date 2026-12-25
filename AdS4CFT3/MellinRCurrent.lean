import AdS4CFT3.MellinMackMoments
import AdS4CFT3.MellinUnprotectedBridge
/-! # The Y₁₁ component of the actual s=2 double-pole amplitude
This channel sees a unique leading-twist unprotected multiplet for each
even spin through its (j+4,j+2) conformal primary, per the standard N=8
superblock decomposition. The two crossed projections agree in their own
nonpinched channel coordinate. -/
namespace AdS4CFT3.MellinRCurrent
open MellinWard MellinSinglet MellinSpin MellinScalarTower MellinTree
open Real MeasureTheory BarnesProfile BarnesFirst MellinExchangeMoment
noncomputable section
def R (P:Quad ℂ):=(P.xy+P.xz)/2+(4*(P.yy+P.zz)+P.yz)/18
def select (f:ℂ→ℂ→ℂ→ℂ):=R (components f)
theorem harmonic (i a b c d e:ℂ):R (harmonics i a b c d e)=b:=by unfold R harmonics;ring
def D (s t u:ℂ):=select (exchange 1 s t u)
def T (s t u:ℂ):=select (fun x y z=>exchange 1 t s u z y x)
def U (s t u:ℂ):=select (fun x y z=>exchange 1 u t s y x z)
def C (s t u:ℂ):=select (contact 1 s t u)
theorem parts (l s t u:ℂ):select (amplitude l s t u)=l*(D s t u+T s t u+U s t u+C s t u):=by
  unfold D T U C select components R amplitude exchange contact;ring
theorem channels (s t u:ℂ) :
    D s t u=4*F s ∧ T s t u=2*F t+16/9*V t (s-u)+2/27*G t (s-u) ∧
    U s t u=2*F u-16/9*V u (t-s)+2/27*G u (t-s) :=by
  unfold D T U select R components exchange scalarColor vectorColor;constructor;ring
  constructor <;>ring
theorem direct (t u:ℂ):D 2 t u=0:=by
  have h:F 2=0:=by simpa using MellinShift.even_zero 0
  rw [(channels 2 t u).1,h,mul_zero]
theorem contactS (t u:ℂ) (h:t+u=2):C 2 t u=6*(π:ℂ):=by
  have hu:u=2-t:=by linear_combination h
  rw [hu];unfold C select components R contact;ring
theorem crossed {q a:ℂ} (h:q+a=2) (h₀:q≠0) (h₂:q+2≠0) (hr:Regular q):
    T 2 q a=4*F q+(π:ℂ)*(8+q)/9 ∧ U 2 a q=4*F q+(π:ℂ)*(8+q)/9:=by
  constructor
  · rw [(channels 2 q a).2.1,show 2-a=q by linear_combination -h,(spin_diag h₀ h₂ hr).1,(spin_diag h₀ h₂ hr).2];ring
  · rw [(channels 2 a q).2.2,show a-2= -q by linear_combination h,(parity q q).1,(parity q q).2,(spin_diag h₀ h₂ hr).1,(spin_diag h₀ h₂ hr).2];ring
#print axioms crossed
end
end AdS4CFT3.MellinRCurrent
