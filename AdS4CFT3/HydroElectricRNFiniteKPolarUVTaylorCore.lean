import AdS4CFT3.HydroElectricRNFiniteKPolarEinsteinRowsCore
/-!
# Raw component UV Taylor coefficients from the two invariant traces

The six global reconstructed electric RN components have
a regular AdS boundary. The actual quadrature equations fix
each low-order coefficient explicitly. Here derive the exact
coefficient algebra at x=0, preserving μ=a/ν in the original
gauge variables; the published EJL (4.9),(4.10) also admit a
μ=1 normalization. We distinguish these conventions.

Metric source h is the invariant combination of S,Y,T,X.
The two independent bulk normal data E and J are the raw
energy and electric-density normal coefficients. Φ0,V0
are their actual master trace rows. The other four raw
normal coefficients are derived below rather than supplied
as a Ward hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure UVData where
  a : ℂ
  q : ℂ
  w : ℂ
  μ : ℂ
  S : ℂ
  Y : ℂ
  T : ℂ
  X : ℂ
  atSource : ℂ
  axSource : ℂ
  E : ℂ
  J : ℂ
  Φ0 : ℂ
  Φ1 : ℂ
  V0 : ℂ
  V1 : ℂ

def UVData.K (b:UVData):ℂ:=b.a*b.q^2
def UVData.L (b:UVData):ℂ:=3*(1+b.a)
def UVData.ν (b:UVData):ℂ:=b.a/b.μ
def UVData.h (b:UVData):ℂ:=
  b.a*(2*b.w*b.q*b.X+b.w^2*b.S+(b.q^2-2*b.w^2)*b.Y-b.q^2*b.T)
def UVData.z (b:UVData):ℂ:= b.a*b.q*(b.q*b.atSource+b.w*b.axSource)
def UVData.W (b:UVData):ℂ:= b.ν*(b.q*b.atSource+b.w*b.axSource)

structure UVRelations (b:UVData):Prop where
  a0:b.a≠0
  q0:b.q≠0
  μ0:b.μ≠0
  Φtrace:b.K*b.Φ0= -3*b.E+b.L*b.Y
  Vtrace:b.V0= -b.ν*b.J+b.a*b.Y-b.a/2*b.T
  Φsource:b.Φ1+b.L/b.K*b.Φ0+4/b.K*b.V0= -b.h/2
  Vsource:b.V1= -b.ν*b.z

/-- Physical normal coefficient of the master metric invariant,
computed from its actual second derivative equation at x=0. -/
def phi2 (b:UVData):ℂ:=
  ((-b.a*b.w^2+b.K+8*b.a/b.K+2*b.L^2/b.K^2)*b.Φ0+8*b.L/b.K^2*b.V0)/2

/-- Physical electric invariant quadratic coefficient. -/
def v2 (b:UVData):ℂ:=
  ((-b.a*b.w^2+b.K+8*b.a/b.K)*b.V0+2*b.a*b.L/b.K*b.Φ0+2*b.a*b.Φ1)/2

/-- First nontrivial metric source corrections and cubic coefficients,
obtained from the true U,S,Ξ quadrature slopes. -/
def y2 (b:UVData):ℂ:=
  (b.Φ1+b.L/b.K*b.Φ0+4/b.K*b.V0)/2
def y3 (b:UVData):ℂ:=
  (2*phi2 b+b.L/b.K*b.Φ1-(b.L^2/b.K^2+8*b.a/b.K)*b.Φ0+
    4/b.K*b.V1-4*b.L/b.K^2*b.V0-b.L/2*b.Y)/3

def s2 (b:UVData):ℂ:= -b.K/2*b.Y
def s3 (b:UVData):ℂ:=(b.K*b.Φ0-b.L*b.Y)/3
def x2 (b:UVData):ℂ:= -b.w/b.q*s2 b
def x3 (b:UVData):ℂ:= -b.L/3*(b.X+b.w/(2*b.q)*b.S)-b.w/b.q*s3 b

/-- Radial Einstein energy constraint determines time metric jets. -/
def t2 (b:UVData):ℂ:=b.w/b.q*x2 b-y2 b
def t3 (b:UVData):ℂ:=b.w/b.q*x3 b+b.L/6*b.T-4/(3*b.q)*b.W-y3 b

def rawAt1 (b:UVData):ℂ:=(-b.V0+b.a*b.Y-b.a/2*b.T)/b.ν
def rawAx1 (b:UVData):ℂ:=
  (b.w*b.V0+b.a*b.w*(b.S/2-b.Y)+b.a*b.q*b.X)/(b.ν*b.q)

lemma UVRelations.K0 {b:UVData} (R:UVRelations b):b.K≠0:=mul_ne_zero R.a0 (pow_ne_zero 2 R.q0)
lemma UVRelations.ν0 {b:UVData} (R:UVRelations b):b.ν≠0:=div_ne_zero R.a0 R.μ0

theorem uv_metric_source_corrections (b:UVData) (R:UVRelations b):
    y2 b= -b.h/4 ∧
    x2 b=b.a*b.q*b.w*b.Y/2 ∧
    s2 b-y2 b=b.h/4-b.K/2*b.Y ∧
    t2 b=b.a*b.w^2*b.Y/2+b.h/4:=by
  have y:y2 b= -b.h/4:=by unfold y2;linear_combination R.Φsource/2
  have x:x2 b=b.a*b.q*b.w*b.Y/2:=by
    unfold x2 s2 UVData.K
    field_simp [R.q0] <;> ring
  refine ⟨y,x,?_,?_⟩
  · rw [y];unfold s2;ring
  · rw [t2,x,y];field_simp [R.q0];ring

theorem uv_s_trace (b:UVData) (R:UVRelations b):s3 b= -b.E:=by
  unfold s3
  linear_combination R.Φtrace/3

theorem uv_tx_trace (b:UVData) (R:UVRelations b):
    x3 b=b.w/b.q*b.E-(1+b.a)*(b.X+b.w/(2*b.q)*b.S):=by
  unfold x3
  rw [uv_s_trace b R]
  unfold UVData.L
  ring

lemma y3_reduced (b:UVData) (R:UVRelations b):
    y3 b=((b.K-b.a*b.w^2)*b.Φ0-b.L*b.h/(2*b.K)+4*b.V1/b.K-b.L/2*b.Y)/3:=by
  unfold y3 phi2
  field_simp [R.K0]
  have h:=R.Φsource
  field_simp [R.K0] at h
  linear_combination (norm:=ring) b.L*h

/-- Physical raw transverse pressure normal coefficient. The
electric source coefficient is ν=a/μ, as required by (3.24). -/
theorem uv_yy_trace (b:UVData) (R:UVRelations b):
    y3 b=(1+b.a)/2*b.T-4*b.ν/(3*b.q)*(b.q*b.atSource+b.w*b.axSource)-
      b.E+b.w/b.q*x3 b:=by
  rw [y3_reduced b R,uv_tx_trace b R,R.Vsource]
  have eph:b.Φ0=(-3*b.E+b.L*b.Y)/b.K:=(eq_div_iff R.K0).mpr
    (by linear_combination R.Φtrace)
  rw [eph]
  unfold UVData.K UVData.L UVData.h UVData.z UVData.ν
  field_simp [R.a0,R.q0,R.μ0]
  ring

theorem uv_tt_trace (b:UVData) (R:UVRelations b):t3 b=b.E:=by
  unfold t3
  rw [uv_yy_trace b R]
  unfold UVData.L UVData.W
  field_simp [R.q0]
  ring

theorem uv_raw_density (b:UVData) (R:UVRelations b):rawAt1 b=b.J:=by
  unfold rawAt1
  rw [R.Vtrace]
  field_simp [R.ν0]
  ring

theorem uv_raw_spatial_current (b:UVData) (R:UVRelations b):
    rawAx1 b=b.μ*(b.X+b.w/(2*b.q)*(b.S-b.T))-b.w/b.q*b.J:=by
  unfold rawAx1
  rw [R.Vtrace]
  unfold UVData.ν
  field_simp [R.a0,R.q0,R.μ0]
  ring

/-- All four raw Ward coefficients, including the exact
general-μ version of the first two printed EJL rows. -/
theorem raw_component_Ward (b:UVData) (R:UVRelations b):
    b.q*rawAx1 b+b.w*rawAt1 b=b.μ*(b.q*b.X+b.w/2*(b.S-b.T)) ∧
    b.q*y3 b+b.q*t3 b-b.w*x3 b=(1+b.a)/2*b.q*b.T-
      4*b.ν/3*(b.q*b.atSource+b.w*b.axSource) ∧
    b.q*x3 b+b.w*s3 b= -(1+b.a)/2*(2*b.q*b.X+b.w*b.S) ∧
    t3 b+s3 b=0:=by
  rw [uv_raw_spatial_current b R,uv_raw_density b R,uv_yy_trace b R,
    uv_tt_trace b R,uv_s_trace b R,uv_tx_trace b R]
  refine ⟨?_,?_,?_,?_⟩ <;>field_simp [R.q0] <;>ring

/-- The first two printed rows agree literally when μ=1.
The invariant energy and density relations need no such
restriction. -/
theorem printed_Ward_mu_one (b:UVData) (R:UVRelations b) (M:b.μ=1):
    b.q*rawAx1 b+b.w*rawAt1 b=b.q*b.X+b.w/2*(b.S-b.T) ∧
    b.q*y3 b+b.q*t3 b-b.w*x3 b=(1+b.a)/2*b.q*b.T-
      4*b.a/3*(b.q*b.atSource+b.w*b.axSource):=by
  have H:=raw_component_Ward b R
  unfold UVData.ν at H
  rw [M,one_mul,div_one] at H
  exact ⟨H.1,H.2.1⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
