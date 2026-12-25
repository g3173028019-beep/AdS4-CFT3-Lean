import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Two initial compatibility rows generate the full polar Einstein residuals

The six component transport of EJL (3.15), (3.17), (3.23),
(3.24), together with the two physical invariants, admits
arbitrary component initial values. Those values generally
do *not* solve the five remaining Einstein equations.

Here use scaled Maxwell components t=ν a_t, l=ν a_x and
V=ν A, with ν=a/μ. The physical metric invariant is Φ.
The inverse radius x and the nonzero background values f,H
are independent algebra inputs. Their radial jets are fixed
by the true RN identities f'=x(K−H), H'=(H−K)/x−4ax,
K=a q². These identities alone suffice for the following
elimination, so no approximate background expansion is used.

Two explicit initial residuals C,D are enough: every one
of (3.18)–(3.22) is their linear combination. In particular
the static mixed equation imposes no extra division by w.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure Background where
  a : ℂ
  q : ℂ
  w : ℂ
  x : ℂ
  f : ℂ
  H : ℂ

def Background.K (b:Background):ℂ:=b.a*b.q^2
def Background.fp (b:Background):ℂ:=b.x*(b.K-b.H)
def Background.Hd (b:Background):ℂ:=(b.H-b.K)/b.x-4*b.a*b.x
def Background.fpp (b:Background):ℂ:=2*(b.K-b.H)+4*b.a*b.x^2
def Background.Hdd (b:Background):ℂ:= -8*b.a
def Background.α (b:Background):ℂ:=b.K+8*b.a*b.f/b.H
def Background.β (b:Background):ℂ:=
  -(b.K*b.x+b.fp)/b.H+2*b.f*b.Hd/b.H^2

structure Nonzero (b:Background):Prop where
  a : b.a≠0
  q : b.q≠0
  x : b.x≠0
  f : b.f≠0
  H : b.H≠0

structure State where
  S : ℂ
  Y : ℂ
  T : ℂ
  X : ℂ
  t : ℂ
  l : ℂ
  Φ : ℂ
  Φd : ℂ
  V : ℂ
  Vd : ℂ

def State.W (b:Background) (p:State):ℂ:=b.q*p.t+b.w*p.l

/-- Slopes of the physical component and invariant transport. -/
def first (b:Background) (p:State):State:=
  let sd:=b.x*b.H/b.f*(b.x*p.Φ-p.Y)
  let yd:=p.Vd/b.a+sd/2+b.q*p.W b/b.f
  let xd:=b.fp/b.f*(p.X+b.w/(2*b.q)*p.S)-b.w/b.q*sd
  let td:=b.w/(b.q*b.f)*xd-b.fp/(2*b.f)*p.T-4*b.x^2*p.W b/(b.q*b.f)-yd
  let t':= -p.V+b.a*p.Y-b.a/2*p.T
  let l':=(b.w*p.V+b.a*b.w*(p.S/2-p.Y)+b.a*b.q*p.X)/(b.q*b.f)
  let phidd:=((-b.a*b.w^2/b.f+b.α+b.Hd*b.β)*p.Φ+4*b.β*p.V-b.fp*p.Φd)/b.f
  let vdd:=((-b.a*b.w^2/b.f+b.α)*p.V+b.a*(b.H*b.β+b.fp)*p.Φ+
    2*b.a*b.f*p.Φd-b.fp*p.Vd)/b.f
  ⟨sd,yd,td,xd,t',l',p.Φd,phidd,p.Vd,vdd⟩

structure Second where
  S : ℂ
  Y : ℂ
  T : ℂ
  X : ℂ

/-- Second metric slopes obtained by differentiating the original
first order component transport. Φ'',V'' enter only through first. -/
def second (b:Background) (p:State):Second:=
  let d:=first b p
  let sd:=((b.H+b.x*b.Hd)*b.f-b.x*b.H*b.fp)/b.f^2*(b.x*p.Φ-p.Y)+
    b.x*b.H/b.f*(p.Φ+b.x*p.Φd-d.Y)
  let yd:=d.Vd/b.a+sd/2+b.q*d.W b/b.f-b.q*p.W b*b.fp/b.f^2
  let xd:=b.fpp/b.f*(p.X+b.w/(2*b.q)*p.S)-b.w/(2*b.q)*b.fp/b.f*d.S-b.w/b.q*sd
  let td:=b.w/(b.q*b.f)*xd-b.w*b.fp/(b.q*b.f^2)*d.X-
    (b.fpp*b.f-b.fp^2)/(2*b.f^2)*p.T-b.fp/(2*b.f)*d.T-
    4/b.q*((2*b.x/b.f-b.x^2*b.fp/b.f^2)*p.W b+b.x^2/b.f*d.W b)-yd
  ⟨sd,yd,td,xd⟩

def compatC (b:Background) (p:State):ℂ:=
  b.x*(b.Hd*p.Φ+b.H*p.Φd)-b.K/2*(first b p).S-
    b.H*p.Vd/b.a-b.H*b.q*p.W b/b.f+4*b.x*p.V

def radialFactor (b:Background):ℂ:=1+4*b.x^2/b.q^2

def sumFactor (b:Background):ℂ:=b.fp/4-b.f/(2*b.x)+b.w^2/(b.q^2*b.x)

def invCombination (b:Background) (p:State):ℂ:=
  (-b.K*b.x/2+b.f*b.Hd/b.H)*p.Φ+b.f*p.Φd+4*b.f/b.H*p.V

def metricCombination (b:Background) (p:State):ℂ:=
  p.T-b.w^2/(b.q^2*b.f)*p.S-2*b.w/(b.q*b.f)*p.X

/-- Second compatibility row, with the first row eliminated from
the yy Einstein equation so D contains no electromagnetic potentials. -/
def compatD (b:Background) (p:State):ℂ:=
  radialFactor b*invCombination b p+2*b.x^2*p.V-
    4*b.f*b.x/b.K*p.Vd+sumFactor b*(first b p).S-b.H/2*metricCombination b p

def yyMix (b:Background):ℂ:=
  b.x/2+b.f/(b.x*b.H)*(1-4*b.x^2/b.q^2)

/-- EJL (3.18), multiplied by x²/f after inverse-radius conversion. -/
def eqTT (b:Background) (p:State):ℂ:=
  let d:=first b p
  let e:=second b p
  2*b.f*e.T+(3*b.fp-6*b.f/b.x)*d.T+(b.fp-2*b.f/b.x)*d.S+
    8*b.x^2*d.t+(4*b.a*b.x^2-2*b.K)*p.T+
    2*b.a*b.w^2/b.f*p.S+4*b.a*b.q*b.w/b.f*p.X

/-- EJL (3.19), with h^x_x=S−Y. -/
def eqXX (b:Background) (p:State):ℂ:=
  let d:=first b p
  let e:=second b p
  b.f*(e.S-e.Y)+(b.fp-3*b.f/b.x)*(d.S-d.Y)-b.f/b.x*(d.T+d.Y)+
    b.a*b.w^2/b.f*(p.S-p.Y)-(2*b.a*b.x^2+b.K)*p.T-
    b.K*p.Y+2*b.a*b.q*b.w/b.f*p.X-4*b.x^2*d.t

/-- EJL (3.20) transverse metric row. -/
def eqYY (b:Background) (p:State):ℂ:=
  let d:=first b p
  let e:=second b p
  b.f*e.Y+(b.fp-2*b.f/b.x)*d.Y-b.f/b.x*(d.T+d.S)-
    2*b.a*b.x^2*p.T+(b.a*b.w^2/b.f-b.K)*p.Y-4*b.x^2*d.t

/-- EJL (3.21), static included, with the common f/x² divided out. -/
def eqTX (b:Background) (p:State):ℂ:=
  let d:=first b p
  let e:=second b p
  e.X-2*d.X/b.x+b.a*b.q*b.w/b.f*p.Y-4*b.x^2*d.l

/-- EJL (3.22), multiplied by x² after inverse radius. -/
def eqRR (b:Background) (p:State):ℂ:=
  let d:=first b p
  let e:=second b p
  2*b.f*(e.T+e.S)+(b.fp-2*b.f/b.x)*(d.T+d.S)+
    2*b.fp*d.T+4*b.a*b.x^2*p.T+8*b.x^2*d.t

def ttMix (b:Background):ℂ:=
  -b.x-2*b.w^2*b.x/(b.q^2*b.f)-6*b.f/(b.x*b.H)-8*b.f*b.x/(b.q^2*b.H)

def rrMix (b:Background):ℂ:=
  -2*yyMix b+2*b.x*(1-b.w^2/(b.q^2*b.f))

set_option maxHeartbeats 600000 in
theorem yy_factor (b:Background) (N:Nonzero b) (p:State):
    eqYY b p=compatD b p+yyMix b*compatC b p:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [eqYY,compatD,yyMix,compatC,radialFactor,invCombination,sumFactor,
    metricCombination,second,first,State.W,Background.K,Background.fp,Background.Hd,
    Background.α,Background.β,Background.fpp] at *
  field_simp [a0,q0,x0,f0,H0]
  ring

set_option maxHeartbeats 600000 in
theorem xx_yy_factor (b:Background) (N:Nonzero b) (p:State):
    eqXX b p-eqYY b p= -4*b.f/(b.x*b.H)*compatC b p:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [eqXX,eqYY,compatC,second,first,State.W,Background.K,Background.fp,
    Background.Hd,Background.α,Background.β,Background.fpp] at *
  field_simp [a0,q0,x0,f0,H0]
  ring

set_option maxHeartbeats 600000 in
theorem tt_factor (b:Background) (N:Nonzero b) (p:State):
    eqTT b p=2*compatD b p+ttMix b*compatC b p:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [eqTT,compatD,ttMix,compatC,radialFactor,invCombination,sumFactor,
    metricCombination,second,first,State.W,Background.K,Background.fp,Background.Hd,
    Background.α,Background.β,Background.fpp] at *
  field_simp [a0,q0,x0,f0,H0]
  ring

set_option maxHeartbeats 600000 in
theorem rr_factor (b:Background) (N:Nonzero b) (p:State):
    eqRR b p= -2*compatD b p+rrMix b*compatC b p:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [eqRR,compatD,rrMix,yyMix,compatC,radialFactor,invCombination,sumFactor,
    metricCombination,second,first,State.W,Background.K,Background.fp,Background.Hd,
    Background.α,Background.β,Background.fpp] at *
  field_simp [a0,q0,x0,f0,H0]
  ring

set_option maxHeartbeats 600000 in
theorem tx_factor (b:Background) (N:Nonzero b) (p:State):
    eqTX b p= -b.w*b.x/(b.q*b.f)*compatC b p:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [eqTX,compatC,second,first,State.W,Background.K,Background.fp,
    Background.Hd,Background.α,Background.β,Background.fpp] at *
  field_simp [a0,q0,x0,f0,H0]
  ring

/-- Two vanishing compatibility rows are equivalent to the five
remaining Einstein equations at each actual physical radius,
even at w=0. Necessity uses xx−yy, not division by frequency. -/
theorem remaining_einstein_iff (b:Background) (N:Nonzero b) (p:State):
    (eqTT b p=0 ∧ eqXX b p=0 ∧ eqYY b p=0 ∧ eqTX b p=0 ∧ eqRR b p=0) ↔
      compatC b p=0 ∧ compatD b p=0:=by
  constructor
  · rintro ⟨_,X,Y,_,_⟩
    have E:=xx_yy_factor b N p
    rw [X,Y,sub_zero] at E
    have h: -4*b.f/(b.x*b.H)≠0:=div_ne_zero (mul_ne_zero (by norm_num) N.f)
      (mul_ne_zero N.x N.H)
    have C:compatC b p=0:=(mul_eq_zero.mp E.symm).resolve_left h
    rw [yy_factor b N p,C,mul_zero,add_zero] at Y
    exact ⟨C,Y⟩
  · rintro ⟨C,D⟩
    have Y:eqYY b p=0:=by rw [yy_factor b N p,C,D,mul_zero,add_zero]
    have X:eqXX b p=0:=by
      have E:=xx_yy_factor b N p
      rw [Y,C,mul_zero,sub_zero] at E
      exact E
    exact ⟨by rw [tt_factor b N p,C,D];ring,X,Y,
      by rw [tx_factor b N p,C,mul_zero],by rw [rr_factor b N p,C,D];ring⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
