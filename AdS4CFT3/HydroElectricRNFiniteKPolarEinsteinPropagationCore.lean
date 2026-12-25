import AdS4CFT3.HydroElectricRNFiniteKPolarEinsteinRowsCore
/-!
# Exact homogeneous propagation of the two Einstein compatibility rows

On the actual coupled invariant equations and six-component
transport, the two residuals C,D obey a simple closed homogeneous
2×2 system. Thus vanishing compatible initial data propagate.
This is an exact differential algebra identity, with the
actual derivative interpretation supplied separately.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def cDiag (b:Background):ℂ:=b.Hd/b.H-b.fp/b.f-b.K*b.x/(2*b.f)
def cFromD (b:Background):ℂ:= -b.K/b.f
def dDiag (b:Background):ℂ:=b.Hd/b.H-b.fp/(2*b.f)
def dFromC (b:Background):ℂ:=
  b.x*b.fp/(4*b.f)-1-2*b.x^2/b.q^2+b.w^2/(b.q^2*b.f)

/-- Product-rule expansion of the derivative of C. -/
def cDerivative (b:Background) (p:State):ℂ:=
  let d:=first b p
  let e:=second b p
  b.Hd*p.Φ+b.H*p.Φd+b.x*(b.Hdd*p.Φ+2*b.Hd*p.Φd+b.H*d.Φd)-
    b.K/2*e.S-(b.Hd*p.Vd+b.H*d.Vd)/b.a-
    b.q*(b.Hd*b.f-b.H*b.fp)/b.f^2*p.W b-
    b.H*b.q/b.f*d.W b+4*p.V+4*b.x*p.Vd

def radialFactorD (b:Background):ℂ:=8*b.x/b.q^2
def sumFactorD (b:Background):ℂ:=
  b.fpp/4-b.fp/(2*b.x)+b.f/(2*b.x^2)-b.w^2/(b.q^2*b.x^2)

/-- Product-rule expansion of the forcing combination inside D. -/
def invCombinationD (b:Background) (p:State):ℂ:=
  let d:=first b p
  (-b.K/2+(b.fp*b.Hd+b.f*b.Hdd)/b.H-b.f*b.Hd^2/b.H^2)*p.Φ+
    (-b.K*b.x/2+b.f*b.Hd/b.H)*p.Φd+b.fp*p.Φd+b.f*d.Φd+
    4*((b.fp*b.H-b.f*b.Hd)/b.H^2*p.V+b.f/b.H*p.Vd)

/-- Derivative of the three-component metric combination. -/
def metricCombinationD (b:Background) (p:State):ℂ:=
  let d:=first b p
  d.T-b.w^2/(b.q^2*b.f)*d.S+b.w^2*b.fp/(b.q^2*b.f^2)*p.S-
    2*b.w/(b.q*b.f)*d.X+2*b.w*b.fp/(b.q*b.f^2)*p.X

def dDerivative (b:Background) (p:State):ℂ:=
  let d:=first b p
  let e:=second b p
  radialFactorD b*invCombination b p+radialFactor b*invCombinationD b p+
    4*b.x*p.V+2*b.x^2*p.Vd-
    4*((b.fp*b.x+b.f)/b.K*p.Vd+b.f*b.x/b.K*d.Vd)+
    sumFactorD b*d.S+sumFactor b*e.S-
    b.Hd/2*metricCombination b p-b.H/2*metricCombinationD b p

set_option maxHeartbeats 800000 in
theorem c_propagation (b:Background) (N:Nonzero b) (p:State):
    cDerivative b p=cDiag b*compatC b p+cFromD b*compatD b p:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [cDerivative,cDiag,cFromD,compatC,compatD,radialFactor,
    invCombination,sumFactor,metricCombination,second,first,State.W,
    Background.K,Background.fp,Background.Hd,Background.Hdd,
    Background.α,Background.β,Background.fpp] at *
  field_simp [a0,q0,x0,f0,H0]
  ring

set_option maxHeartbeats 800000 in
theorem d_propagation (b:Background) (N:Nonzero b) (p:State):
    dDerivative b p=dFromC b*compatC b p+dDiag b*compatD b p:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [dDerivative,dDiag,dFromC,radialFactorD,sumFactorD,invCombinationD,
    metricCombinationD,compatC,compatD,radialFactor,invCombination,sumFactor,
    metricCombination,second,first,State.W,Background.K,Background.fp,
    Background.Hd,Background.Hdd,Background.α,Background.β,Background.fpp] at *
  field_simp [a0,q0,x0,f0,H0]
  ring

/-- No compatibility forcing survives the physical coupled wave equations. -/
theorem no_constraint_forcing (b:Background) (N:Nonzero b) (p:State)
    (C:compatC b p=0) (D:compatD b p=0):
    cDerivative b p=0 ∧ dDerivative b p=0:=by
  rw [c_propagation b N p,d_propagation b N p,C,D]
  simp

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
