import AdS4CFT3.MellinOddKKThirdRadialAngularForm
/-!
# Explicit exact rational observations of the third-depth source

These expressions arise from the original finite sextic,
quartic and quadratic marked angular polynomial. Each required
Taylor displacement is certified separately in the associated
module, preserving all actual source normalization factors.
The formulas are valid at arbitrary even J≥6 and regular A.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialObservationForms
noncomputable section
def v00 (A J:ℚ):ℚ:=-15*J*(J-5)*(J-4)*(J-3)*(J-2)*(J-1)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)/(512*A^3*(A+1)^3*(A+2)^3*(2*A+2*J-5)*(2*A+2*J-3)*(2*A+2*J-1))

def v01 (A J:ℚ):ℚ:=-15*J*(J-5)*(J-4)*(J-3)*(J-2)*(J-1)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)/(512*A^3*(A+1)^3*(A+2)^3*(2*A+2*J-5)*(2*A+2*J-3)*(2*A+2*J-1))

def v02 (A J:ℚ):ℚ:=3*J*(J-3)*(J-2)*(J-1)*(4*A+2*J+1)*(4*A+2*J+3)*(24*A^3-20*A^2*J^2+204*A^2*J-304*A^2-30*A*J^3+261*A*J^2-423*A*J-84*A-10*J^4+85*J^3-153*J^2-22*J+40)/(512*A^3*(A+1)^3*(A+2)^3*(A+J-2)*(2*A+2*J-3)*(2*A+2*J-1)*(2*A+2*J+1))

def v03 (A J:ℚ):ℚ:=3*J*(J-3)*(J-2)*(J-1)*(4*A+2*J+1)*(4*A+2*J+3)*(72*A^3-20*A^2*J^2+252*A^2*J-112*A^2-30*A*J^3+253*A*J^2-159*A*J-52*A-10*J^4+75*J^3-64*J^2-21*J+20)/(512*A^3*(A+1)^3*(A+2)^3*(A+J-1)*(2*A+2*J-3)*(2*A+2*J-1)*(2*A+2*J+1))

def v04 (A J:ℚ):ℚ:=-3*J*(J-1)*(4*A+2*J+3)*(384*A^5-576*A^4*J^2+3264*A^4*J-768*A^4+80*A^3*J^4-1984*A^3*J^3+6592*A^3*J^2+1840*A^3*J-3552*A^3+160*A^2*J^5-2272*A^2*J^4+5040*A^2*J^3+5584*A^2*J^2-4768*A^2*J-2304*A^2+100*A*J^6-1072*A*J^5+1603*A*J^4+3854*A*J^3-2159*A*J^2-2326*A*J+72*A+20*J^7-180*J^6+171*J^5+819*J^4-309*J^3-687*J^2+46*J+120)/(512*A^3*(A+1)^3*(A+2)^3*(A+J-1)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+3))

def v10 (A J:ℚ):ℚ:=3*(J-5)*(J-4)*(J-3)*(J-2)*(4*A+2*J-1)*(4*A+2*J+1)/(64*(A+1)^3*(A+2)^3*(2*A+2*J-5)*(2*A+2*J-3))

def v11 (A J:ℚ):ℚ:=3*(J-5)*(J-4)*(J-3)*(J-2)*(4*A+2*J-1)*(4*A+2*J+1)/(64*(A+1)^3*(A+2)^3*(2*A+2*J-5)*(2*A+2*J-3))

def v12 (A J:ℚ):ℚ:=-(J-3)*(J-2)*(4*A+2*J+1)*(16*A^3-12*A^2*J^2+124*A^2*J-192*A^2-18*A*J^3+169*A*J^2-359*A*J+140*A-6*J^4+57*J^3-145*J^2+106*J-24)/(64*(A+1)^3*(A+2)^3*(A+J-2)*(2*A+2*J-3)*(2*A+2*J-1))

def v13 (A J:ℚ):ℚ:=-3*(J-3)*(J-2)*(4*A+2*J+1)*(16*A^2-4*A*J^2+36*A*J-16*A-2*J^3+15*J^2-13*J+4)/(64*(A+1)^3*(A+2)^3*(2*A+2*J-3)*(2*A+2*J-1))

def v14 (A J:ℚ):ℚ:=3*(128*A^4-128*A^3*J^2+640*A^3*J+16*A^2*J^4-288*A^2*J^3+848*A^2*J^2+192*A^2*J-64*A^2+16*A*J^5-192*A*J^4+432*A*J^3+192*A*J^2-64*A*J+4*J^6-40*J^5+75*J^4+54*J^3-23*J^2-6*J+8)/(64*(A+1)^3*(A+2)^3*(2*A+2*J-1)*(2*A+2*J+1))

def v20 (A J:ℚ):ℚ:=-(J-5)*(J-4)*(4*A+2*J-1)/(8*(A+2)^3*(2*A+2*J-5))

def v21 (A J:ℚ):ℚ:=-(J-5)*(J-4)*(4*A+2*J-1)/(8*(A+2)^3*(2*A+2*J-5))

def v22 (A J:ℚ):ℚ:=(8*A^2-4*A*J^2+36*A*J-48*A-2*J^3+17*J^2-31*J+12)/(8*(A+2)^3*(2*A+2*J-3))

def value (A J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>v00 A J
  | 0,1=>v01 A J
  | 0,2=>v02 A J
  | 0,3=>v03 A J
  | 0,4=>v04 A J
  | 1,0=>v10 A J
  | 1,1=>v11 A J
  | 1,2=>v12 A J
  | 1,3=>v13 A J
  | 1,4=>v14 A J
  | 2,0=>v20 A J
  | 2,1=>v21 A J
  | 2,2=>v22 A J
  | _,_=>0
end
end AdS4CFT3.MellinOddKKThirdRadialObservationForms
