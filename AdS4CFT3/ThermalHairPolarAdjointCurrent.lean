import AdS4CFT3.ThermalHairPolarArealConstraints

/-!
# An exact adjoint current for the reduced five-component polar flow

A residual initial value would be a spurious fifth degree of freedom.
Multiplying the remaining t–r Einstein residual by Z r² S produces
a polynomial covector E. Below its derivative along the *actual*
background equations is checked against the reduced wave matrix by
direct algebra in all five components. This independently verifies
the constraint transport law, instead of assuming a linearized
Bianchi or constraint-propagation principle.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton
abbrev Vec := Fin 5→ℂ

def row0 (r d s Z p V γ lam z : ℂ) :=
  ((z*s)*((((r*Z)+(lam*d))+((-2)*s))+((((2*γ)*(r*r))*(p*p))*s)))

def row1 (r d s Z p V γ lam z : ℂ) :=
  (s*((((lam*d)*Z)/2)+((2*r)*(z*z))))

def row2 (r d s Z p V γ lam z : ℂ) :=
  (z*(((((r*r)*(Z*Z))-(((2*r)*s)*Z))-((4*(r*r))*(z*z)))-(((2*s)*d)*(lam+2))))

def row3 (r d s Z p V γ lam z : ℂ) :=
  (z*(((((((4*γ)*(r*r))*s)*d)*V)-((((8*γ)*r)*(s*s))*p))-(((((2*γ)*(r*r))*s)*p)*Z)))

def row4 (r d s Z p V γ lam z : ℂ) :=
  (((((-4)*γ)*z)*s)*p)

def slope0 (r d s Z p V dr dd ds dZ dp dV γ lam z : ℂ) :=
  (((z*ds)*((((r*Z)+(lam*d))+((-2)*s))+((((2*γ)*(r*r))*(p*p))*s)))+((z*s)*(((((dr*Z)+(r*dZ))+(lam*dd))+((-2)*ds))+((((((2*γ)*((dr*r)+(r*dr)))*(p*p))+(((2*γ)*(r*r))*((dp*p)+(p*dp))))*s)+((((2*γ)*(r*r))*(p*p))*ds)))))

def slope1 (r d s Z p V dr dd ds dZ dp dV γ lam z : ℂ) :=
  ((ds*((((lam*d)*Z)/2)+((2*r)*(z*z))))+(s*(((((lam*dd)*Z)+((lam*d)*dZ))/2)+((2*dr)*(z*z)))))

def slope2 (r d s Z p V dr dd ds dZ dp dV γ lam z : ℂ) :=
  (z*(((((((dr*r)+(r*dr))*(Z*Z))+((r*r)*((dZ*Z)+(Z*dZ))))-(((((2*dr)*s)+((2*r)*ds))*Z)+(((2*r)*s)*dZ)))-((4*((dr*r)+(r*dr)))*(z*z)))-((((2*ds)*d)+((2*s)*dd))*(lam+2))))

def slope3 (r d s Z p V dr dd ds dZ dp dV γ lam z : ℂ) :=
  (z*((((((((((4*γ)*((dr*r)+(r*dr)))*s)+(((4*γ)*(r*r))*ds))*d)+((((4*γ)*(r*r))*s)*dd))*V)+(((((4*γ)*(r*r))*s)*d)*dV))-((((((8*γ)*dr)*(s*s))+(((8*γ)*r)*((ds*s)+(s*ds))))*p)+((((8*γ)*r)*(s*s))*dp)))-((((((((2*γ)*((dr*r)+(r*dr)))*s)+(((2*γ)*(r*r))*ds))*p)+((((2*γ)*(r*r))*s)*dp))*Z)+(((((2*γ)*(r*r))*s)*p)*dZ))))

def slope4 (r d s Z p V dr dd ds dZ dp dV γ lam z : ℂ) :=
  ((((((-4)*γ)*z)*ds)*p)+(((((-4)*γ)*z)*s)*dp))

def covector (r d s Z p V γ lam z : ℂ) : Vec :=
  ![row0 r d s Z p V γ lam z,row1 r d s Z p V γ lam z,row2 r d s Z p V γ lam z,
    row3 r d s Z p V γ lam z,row4 r d s Z p V γ lam z]

def directional (r d s Z p V dr dd ds dZ dp dV γ lam z : ℂ) : Vec :=
  ![slope0 r d s Z p V dr dd ds dZ dp dV γ lam z,slope1 r d s Z p V dr dd ds dZ dp dV γ lam z,
    slope2 r d s Z p V dr dd ds dZ dp dV γ lam z,slope3 r d s Z p V dr dd ds dZ dp dV γ lam z,
    slope4 r d s Z p V dr dd ds dZ dp dV γ lam z]

def dLapse (r d p γ : ℂ) := d*γ*r*p^2
def dSpeed (r s Z p γ : ℂ) := Z-γ*r*p^2*s
def dRedshift (r d s p γ : ℂ) := 2*(d+s)/r^2-2*γ*p^2*s
def dProfile (r d s Z p V γ : ℂ) := d*V/s-2*p/r-Z*p/s+γ*r*p^3

def contracted (a v : Vec) := a 0*v 0+a 1*v 1+a 2*v 2+a 3*v 3+a 4*v 4

def transverseSlope (r d s Z p V γ lam z : ℂ) (w : Vec) :=
  ((2*z^2/s+d*(lam+2)/r^2)*w 2-(lam*d/2-s*(1-γ*r^2*p^2))*w 0/r^2-
    z*w 1/r-(2*γ*d*V-4*γ*s*p/r)*w 3+2*γ*p*w 4/r^2)/Z

def vectorField (r d s Z p V U γ lam z : ℂ) (w : Vec) : Vec :=
  let cp:=transverseSlope r d s Z p V γ lam z w
  ![(z*w 1+2*s*cp+4*γ*s*p*w 3-Z*w 0)/s,(z*(w 0+2*w 2)-Z*w 1)/s,
    cp,w 4/(r^2*s),(z^2*r^2/s+d*(lam+r^2*U)+4*γ*r^2*s*p^2)*w 3-r^2*(p*Z-d*V)*w 0]

def transportRate (r d s Z p γ z : ℂ) := (dRedshift r d s p γ+2*z^2/s)/Z

def covectorRate (r d s Z p V U γ lam z : ℂ) :=
  directional r d s Z p V 1 (dLapse r d p γ) (dSpeed r s Z p γ) (dRedshift r d s p γ)
    (dProfile r d s Z p V γ) (U*p) γ lam z

set_option maxHeartbeats 1200000 in
theorem adjoint_transport {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0) (d p V U γ lam z : ℂ) (w : Vec) :
    contracted (covectorRate r d s Z p V U γ lam z) w+
      contracted (covector r d s Z p V γ lam z) (vectorField r d s Z p V U γ lam z w)=
      transportRate r d s Z p γ z*contracted (covector r d s Z p V γ lam z) w := by
  dsimp [contracted,covectorRate,covector,directional,vectorField,transverseSlope,transportRate,
    dLapse,dSpeed,dRedshift,dProfile,row0,row1,row2,row3,row4,slope0,slope1,slope2,slope3,slope4]
  field_simp [rn,sn,en]
  ring

#print axioms adjoint_transport
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
