import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Exact time-dependent areal geometry of the constant compact harmonic

The nonexceptional scalar/polar system divides by its positive compact
harmonic eigenvalue and cannot be specialized to lambda=0. Instead use
the original homogeneous diagonal areal metric

    ds² = -A(t,r) dt² + B(t,r) dr² + r² h_ij dy^i dy^j,
    A = D² F,  B = 1/F,

where the fixed two-dimensional compact hyperbolic metric is taken in
an intrinsic fiber normal frame at the evaluation point. No static
assumption is made on A,B. The two-dimensional orbit Ricci tr and
mixed-diagonal difference cancel exactly. The two angular connection
traces give the remaining 4D corrections 2 Gamma^r_ab / r and thus
the true momentum and radial density Einstein equations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Finset

abbrev Orbit:=Fin 2
abbrev Coord:=Orbit ⊕ Orbit

structure OrbitMetricJet where
  A : ℝ
  B : ℝ
  dA : Orbit→ℝ
  dB : Orbit→ℝ
  ddA : Orbit→Orbit→ℝ
  ddB : Orbit→Orbit→ℝ

def diagonal (i j:Orbit):ℝ:=if i=j then 1 else 0

def orbitMetric (J:OrbitMetricJet) (i j:Orbit):ℝ:=
  if i=j then if i=0 then -J.A else J.B else 0

def orbitInv (J:OrbitMetricJet) (i:Orbit):ℝ:=if i=0 then -J.A⁻¹ else J.B⁻¹

def orbitPartial (J:OrbitMetricJet) (k i j:Orbit):ℝ:=
  if i=j then if i=0 then -J.dA k else J.dB k else 0

def orbitKoszul (J:OrbitMetricJet) (c a b:Orbit):ℝ:=
  orbitInv J c/2*(orbitPartial J a b c+orbitPartial J b a c-orbitPartial J c a b)

def orbitNumerator (J:OrbitMetricJet) (c a b:Orbit):ℝ:=
  if c=0 then
    if a=0∧b=0 then J.dA 0 else if a=1∧b=1 then J.dB 0 else J.dA 1
  else if a=0∧b=0 then J.dA 1 else if a=1∧b=1 then J.dB 1 else J.dB 0

def orbitDenominator (J:OrbitMetricJet) (c:Orbit):ℝ:=2*(if c=0 then J.A else J.B)

def orbitConn (J:OrbitMetricJet) (c a b:Orbit):ℝ:=
  orbitNumerator J c a b/orbitDenominator J c

theorem exact_orbit_connection (J:OrbitMetricJet) (c a b:Orbit):
    orbitKoszul J c a b=orbitConn J c a b:=by
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [orbitKoszul,orbitInv,orbitPartial,orbitConn,orbitNumerator,orbitDenominator,div_eq_mul_inv] <;> ring

/-- The derivatives of the numerator are the corresponding second
metric jets; the order dr dt is kept explicit until symmetry is used. -/
def orbitNumeratorD (J:OrbitMetricJet) (k c a b:Orbit):ℝ:=
  if c=0 then
    if a=0∧b=0 then J.ddA k 0 else if a=1∧b=1 then J.ddB k 0 else J.ddA k 1
  else if a=0∧b=0 then J.ddA k 1 else if a=1∧b=1 then J.ddB k 1 else J.ddB k 0

def orbitDenominatorD (J:OrbitMetricJet) (k c:Orbit):ℝ:=
  2*(if c=0 then J.dA k else J.dB k)

def orbitConnD (J:OrbitMetricJet) (k c a b:Orbit):ℝ:=
  (orbitNumeratorD J k c a b*orbitDenominator J c-
      orbitNumerator J c a b*orbitDenominatorD J k c)/(orbitDenominator J c)^2

def orbitRicci (J:OrbitMetricJet) (a b:Orbit):ℝ:=
  (∑ c:Orbit,(orbitConnD J c c a b-orbitConnD J b c a c))+
  ∑ c:Orbit,∑ e:Orbit,(orbitConn J c c e*orbitConn J e a b-
    orbitConn J c b e*orbitConn J e a c)

theorem exact_two_dimensional_orbit_Ricci_tr (J:OrbitMetricJet)
    (an:J.A≠0) (bn:J.B≠0)
    (sa:J.ddA 0 1=J.ddA 1 0) (sb:J.ddB 0 1=J.ddB 1 0):
    orbitRicci J 0 1=0:=by
  simp [orbitRicci,Fin.sum_univ_two,orbitConnD,orbitNumeratorD,orbitDenominatorD,
    orbitConn,orbitNumerator,orbitDenominator,sa,sb]
  field_simp [an,bn] <;> ring

theorem exact_two_dimensional_orbit_Ricci_difference (J:OrbitMetricJet)
    (an:J.A≠0) (bn:J.B≠0):
    orbitRicci J 1 1/J.B+orbitRicci J 0 0/J.A=0:=by
  simp [orbitRicci,Fin.sum_univ_two,orbitConnD,orbitNumeratorD,orbitDenominatorD,
    orbitConn,orbitNumerator,orbitDenominator]
  field_simp [an,bn] <;> ring

def metric4 (r:ℝ) (J:OrbitMetricJet):Coord→Coord→ℝ
  | .inl i,.inl j=>orbitMetric J i j
  | .inr i,.inr j=>r^2*diagonal i j
  | _,_=>0

def inv4 (r:ℝ) (J:OrbitMetricJet):Coord→ℝ
  | .inl i=>orbitInv J i
  | .inr _=>(r^2)⁻¹

/-- In intrinsic angular normal coordinates, first angular
derivatives of h vanish. The first derivatives of r² h do not. -/
def partial4 (r:ℝ) (J:OrbitMetricJet):Coord→Coord→Coord→ℝ
  | .inl k,.inl i,.inl j=>orbitPartial J k i j
  | .inl k,.inr i,.inr j=>(if k=1 then 2*r else 0)*diagonal i j
  | _,_,_=>0

def connection4 (r:ℝ) (J:OrbitMetricJet) (c a b:Coord):ℝ:=
  inv4 r J c/2*(partial4 r J a b c+partial4 r J b a c-partial4 r J c a b)

def warpedConnection (r:ℝ) (J:OrbitMetricJet):Coord→Coord→Coord→ℝ
  | .inl c,.inl a,.inl b=>orbitConn J c a b
  | .inl c,.inr i,.inr j=>if c=1 then -r/J.B*diagonal i j else 0
  | .inr i,.inl a,.inr j=>if a=1 then diagonal i j/r else 0
  | .inr i,.inr j,.inl a=>if a=1 then diagonal i j/r else 0
  | _,_,_=>0

theorem exact_time_dependent_warped_connection (r:ℝ) (rn:r≠0)
    (J:OrbitMetricJet) (an:J.A≠0) (bn:J.B≠0) (c a b:Coord):
    connection4 r J c a b=warpedConnection r J c a b:=by
  cases c with
  | inl c =>
    cases a with
    | inl a =>
      cases b with
      | inl b => exact exact_orbit_connection J c a b
      | inr b => simp [connection4,inv4,partial4,warpedConnection]
    | inr a =>
      cases b with
      | inl b => simp [connection4,inv4,partial4,warpedConnection]
      | inr b =>
        fin_cases c <;> simp [connection4,inv4,partial4,warpedConnection,orbitInv] <;>
          field_simp [an,bn,rn] <;> ring
  | inr c =>
    cases a with
    | inl a =>
      cases b with
      | inl b => simp [connection4,inv4,partial4,warpedConnection]
      | inr b =>
        fin_cases a <;> fin_cases c <;> fin_cases b <;> simp [connection4,inv4,partial4,warpedConnection,diagonal] <;>
          field_simp [rn] <;> ring
    | inr a =>
      cases b with
      | inl b =>
        fin_cases b <;> fin_cases c <;> fin_cases a <;> simp [connection4,inv4,partial4,warpedConnection,diagonal] <;>
          field_simp [rn] <;> ring
      | inr b => simp [connection4,inv4,partial4,warpedConnection]

def connectionProducts4 (r:ℝ) (J:OrbitMetricJet) (a b:Orbit):ℝ:=
  ∑ c:Coord,∑ e:Coord,
    (warpedConnection r J c c e*warpedConnection r J e (.inl a) (.inl b)-
    warpedConnection r J c (.inl b) e*warpedConnection r J e (.inl a) c)

def orbitProducts (J:OrbitMetricJet) (a b:Orbit):ℝ:=
  ∑ c:Orbit,∑ e:Orbit,(orbitConn J c c e*orbitConn J e a b-
    orbitConn J c b e*orbitConn J e a c)

theorem actual_warped_connection_products (r:ℝ) (rn:r≠0)
    (J:OrbitMetricJet) (a b:Orbit):
    connectionProducts4 r J a b=orbitProducts J a b+
      2*orbitConn J 1 a b/r-(if a=1∧b=1 then 2/r^2 else 0):=by
  fin_cases a <;> fin_cases b <;>
    simp [connectionProducts4,orbitProducts,Fintype.sum_sum_type,Fin.sum_univ_two,
      warpedConnection,diagonal] <;> field_simp [rn] <;> ring

/-- The sole extra differentiated connection trace on orbit-orbit
Ricci is the radial derivative of 2/r. Angular intrinsic curvature
never contributes to these slots. -/
def warpTraceDerivative (r:ℝ) (a b:Orbit):ℝ:=if a=1∧b=1 then 2/r^2 else 0

def arealRicciOrbit (r:ℝ) (J:OrbitMetricJet) (a b:Orbit):ℝ:=
  (∑ c:Orbit,(orbitConnD J c c a b-orbitConnD J b c a c))+
    warpTraceDerivative r a b+connectionProducts4 r J a b

theorem actual_four_dimensional_areal_Ricci (r:ℝ) (rn:r≠0)
    (J:OrbitMetricJet) (a b:Orbit):
    arealRicciOrbit r J a b=orbitRicci J a b+2*orbitConn J 1 a b/r:=by
  rw [arealRicciOrbit,actual_warped_connection_products r rn,orbitRicci]
  unfold warpTraceDerivative
  unfold orbitProducts
  ring

theorem exact_four_dimensional_areal_Ricci_tr (r:ℝ) (rn:r≠0)
    (J:OrbitMetricJet) (an:J.A≠0) (bn:J.B≠0)
    (sa:J.ddA 0 1=J.ddA 1 0) (sb:J.ddB 0 1=J.ddB 1 0):
    arealRicciOrbit r J 0 1=J.dB 0/(r*J.B):=by
  rw [actual_four_dimensional_areal_Ricci r rn,exact_two_dimensional_orbit_Ricci_tr J an bn sa sb]
  simp [orbitConn,orbitNumerator,orbitDenominator]
  field_simp [rn,bn] <;> ring

theorem exact_four_dimensional_areal_Ricci_difference (r:ℝ) (rn:r≠0)
    (J:OrbitMetricJet) (an:J.A≠0) (bn:J.B≠0):
    arealRicciOrbit r J 1 1/J.B+arealRicciOrbit r J 0 0/J.A=
      (J.dB 1/J.B+J.dA 1/J.A)/(r*J.B):=by
  rw [actual_four_dimensional_areal_Ricci r rn,actual_four_dimensional_areal_Ricci r rn]
  have K:=exact_two_dimensional_orbit_Ricci_difference J an bn
  simp [orbitConn,orbitNumerator,orbitDenominator]
  linear_combination (norm:=field_simp [rn,an,bn] <;> ring) K

/-- Exact time-dependent substitutions A=D²F and B=1/F.
No perturbative field equations have been used yet. -/
theorem actual_areal_DF_ricci_readouts {r D F Dt Dr Ft Fr:ℝ}
    (rn:r≠0) (dn:D≠0) (fn:F≠0)
    (J:OrbitMetricJet)
    (a:J.A=D^2*F) (b:J.B=F⁻¹)
    (a_t:J.dA 0=2*D*Dt*F+D^2*Ft) (ar:J.dA 1=2*D*Dr*F+D^2*Fr)
    (bt:J.dB 0= -Ft/F^2) (br:J.dB 1= -Fr/F^2)
    (sa:J.ddA 0 1=J.ddA 1 0) (sb:J.ddB 0 1=J.ddB 1 0):
    arealRicciOrbit r J 0 1= -Ft/(r*F)∧
    arealRicciOrbit r J 1 1/J.B+arealRicciOrbit r J 0 0/J.A=2*F*Dr/(r*D):=by
  have an:J.A≠0:=by rw [a];exact mul_ne_zero (pow_ne_zero _ dn) fn
  have bn:J.B≠0:=by rw [b];exact inv_ne_zero fn
  constructor
  · rw [exact_four_dimensional_areal_Ricci_tr r rn J an bn sa sb,bt,b]
    field_simp [rn,fn] <;> ring
  · rw [exact_four_dimensional_areal_Ricci_difference r rn J an bn,br,ar,a,b]
    field_simp [rn,dn,fn] <;> ring

/-- In the intrinsic fiber normal frame the differentiated purely
angular connection terms are the actual Ricci_h=K h. The time/radial
warp corrections follow by differentiating Gamma^r_ij=-r/B h_ij
and contracting the same connection that gave the orbit rows. -/
def fiberConnectionProducts4 (r:ℝ) (J:OrbitMetricJet) (i j:Orbit):ℝ:=
  ∑ c:Coord,∑ e:Coord,
    (warpedConnection r J c c e*warpedConnection r J e (.inr i) (.inr j)-
    warpedConnection r J c (.inr j) e*warpedConnection r J e (.inr i) c)

theorem exact_fiber_warp_products (r:ℝ) (rn:r≠0) (J:OrbitMetricJet)
    (bn:J.B≠0) (an:J.A≠0) (i j:Orbit):
    fiberConnectionProducts4 r J i j=
      (-r/J.B)*(J.dA 1/(2*J.A)+J.dB 1/(2*J.B))*diagonal i j:=by
  fin_cases i <;> fin_cases j <;>
    simp [fiberConnectionProducts4,Fintype.sum_sum_type,Fin.sum_univ_two,
      warpedConnection,orbitConn,orbitNumerator,orbitDenominator,diagonal] <;>
      field_simp [an,bn,rn] <;> ring

def arealRicciFiber (K r:ℝ) (J:OrbitMetricJet) (i j:Orbit):ℝ:=
  (K-1/J.B+r*J.dB 1/J.B^2)*diagonal i j+fiberConnectionProducts4 r J i j

theorem actual_four_dimensional_areal_fiber_Ricci (K r:ℝ) (rn:r≠0)
    (J:OrbitMetricJet) (an:J.A≠0) (bn:J.B≠0) (i j:Orbit):
    arealRicciFiber K r J i j=
      (K-1/J.B+r*J.dB 1/(2*J.B^2)-r*J.dA 1/(2*J.A*J.B))*diagonal i j:=by
  rw [arealRicciFiber,exact_fiber_warp_products r rn J bn an]
  field_simp [an,bn] <;> ring

theorem actual_areal_DF_fiber_readout {K r D F Dr Fr:ℝ}
    (rn:r≠0) (dn:D≠0) (fn:F≠0)
    (J:OrbitMetricJet)
    (a:J.A=D^2*F) (b:J.B=F⁻¹)
    (ar:J.dA 1=2*D*Dr*F+D^2*Fr)
    (br:J.dB 1= -Fr/F^2) (i j:Orbit):
    arealRicciFiber K r J i j=(K-F-r*Fr-r*F*Dr/D)*diagonal i j:=by
  have an:J.A≠0:=by rw [a];exact mul_ne_zero (pow_ne_zero _ dn) fn
  have bn:J.B≠0:=by rw [b];exact inv_ne_zero fn
  rw [actual_four_dimensional_areal_fiber_Ricci K r rn J an bn,ar,br,a,b]
  field_simp [dn,fn] <;> ring

#print axioms exact_four_dimensional_areal_Ricci_tr
#print axioms exact_four_dimensional_areal_Ricci_difference
#print axioms actual_areal_DF_ricci_readouts
#print axioms actual_areal_DF_fiber_readout
end AdS4CFT3.Scalar.Thermal.Homogeneous
