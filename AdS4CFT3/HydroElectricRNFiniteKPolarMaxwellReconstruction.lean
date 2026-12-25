import AdS4CFT3.HydroElectricRNFiniteKPolarComponentTransport
/-!
# Full Maxwell subsystem from the component reconstruction transport

The radial-gauge reconstruction already includes Maxwell Gauss
and temporal equations in the differentiated invariant formulation.
Here prove that an actual differentiable component trajectory
of that transport satisfies all three published Maxwell component
equations (3.15)–(3.17), including the non-independent spatial
equation obtained by differentiating Gauss. No assumption about
Einstein dynamical rows is used in this implication.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

structure ComponentCurves where
  S : ℝ→ℂ
  Y : ℝ→ℂ
  T : ℝ→ℂ
  X : ℝ→ℂ
  atField : ℝ→ℂ
  axField : ℝ→ℂ

def ComponentCurves.point (P:ComponentCurves) (u:ℝ):ComponentPoint:=
  ⟨P.S u,P.Y u,P.T u,P.X u,P.atField u,P.axField u⟩

def ComponentCurves.slope (P:ComponentCurves) (u:ℝ):ComponentSlope:=
  ⟨P.S u,P.Y u,P.T u,P.X u,P.atField u,P.axField u⟩

structure ComponentDerivative (P D:ComponentCurves) (u:ℝ):Prop where
  S : HasDerivAt P.S (D.S u) u
  Y : HasDerivAt P.Y (D.Y u) u
  T : HasDerivAt P.T (D.T u) u
  X : HasDerivAt P.X (D.X u) u
  atField : HasDerivAt P.atField (D.atField u) u
  axField : HasDerivAt P.axField (D.axField u) u

def maxwellTemporalRow (a μ q w f:ℂ) (P:ComponentPoint) (D:ComponentSlope) (A2:ℂ):ℂ:=
  2*f*A2-2*a*q*compElectric q w P+μ*f*(D.T-D.S)

def maxwellSpatialRow (a μ q w f:ℂ) (P:ComponentPoint) (D:ComponentSlope) (PaxD:ℂ):ℂ:=
  f*PaxD+a*w*compElectric q w P-μ*f*D.X

def maxwellGaussRow (μ q w f:ℂ) (P:ComponentPoint) (D:ComponentSlope):ℂ:=
  -2*(w*D.atField+q*f*D.axField)-μ*w*(P.T-P.S)+2*μ*q*P.X

/-- Actual component Maxwell equations in inverse-radius coordinates. -/
structure MaxwellComponentEquations (a μ:ℝ) (q w:ℂ) (P D:ComponentCurves):Prop where
  temporal:∀u∈Ioo (0:ℝ) 1,∃A2:ℂ,HasDerivAt D.atField A2 u ∧
    maxwellTemporalRow a μ q w (f a u) (P.point u) (D.slope u) A2=0
  spatial:∀u∈Ioo (0:ℝ) 1,∃Ax2:ℂ,
    HasDerivAt (fun x=> (f a x:ℂ)*D.axField x) Ax2 u ∧
    maxwellSpatialRow a μ q w (f a u) (P.point u) (D.slope u) Ax2=0
  gauss:∀u∈Ioo (0:ℝ) 1,maxwellGaussRow μ q w (f a u) (P.point u) (D.slope u)=0

lemma gauss_derivative_spatial {a μ q w f:ℂ} (q0:q≠0)
    (P:ComponentPoint) (D:ComponentSlope) (A2 Ax2:ℂ)
    (T:maxwellTemporalRow a μ q w f P D A2=0)
    (G: -2*(w*A2+q*Ax2)-μ*w*(D.T-D.S)+2*μ*q*D.X=0):
    maxwellSpatialRow a μ q w f P D Ax2=0:=by
  have Z:q*maxwellSpatialRow a μ q w f P D Ax2=0:=by
    unfold maxwellSpatialRow maxwellTemporalRow at *
    linear_combination (norm:=ring) -(f*G+w*T)/2
  exact (mul_eq_zero.mp Z).resolve_left q0

/-- A strong component trajectory of the explicit reconstruction
transport includes the two original invariants and their constraints
on every radial point. The invariant A derivative is fed as forcing. -/
structure StrongTransport (a K μ:ℝ) (q w:ℂ) (Φ A Ad:ℝ→ℂ)
    (P D:ComponentCurves):Prop where
  derivative:∀u∈Ioo (0:ℝ) 1,ComponentDerivative P D u
  forcedDerivative:∀u∈Ioo (0:ℝ) 1,HasDerivAt A (Ad u) u
  rows:∀u∈Ioo (0:ℝ) 1,ReconstructionRows a μ q w u (f a u)
    (fp a u) (invariantDen a K u) (Φ u) (A u) (Ad u) (P.point u) (D.slope u)
  axialMomentumDifferentiable:∀u∈Ioo (0:ℝ) 1,
    DifferentiableAt ℝ (fun x=>(f a x:ℂ)*D.axField x) u

lemma temporal_from_transport {a K μ:ℝ} {q w:ℂ} {Φ A Ad:ℝ→ℂ} {P D:ComponentCurves}
    (S:StrongTransport a K μ q w Φ A Ad P D) {u:ℝ} (U:u∈Ioo 0 1):
    ∃A2:ℂ,HasDerivAt D.atField A2 u ∧
      maxwellTemporalRow a μ q w (f a u) (P.point u) (D.slope u) A2=0:=by
  let A2:ℂ:= -Ad u+(μ:ℂ)*D.Y u-(μ:ℂ)/2*D.T u
  have der:=S.derivative u U
  have eq: D.atField =ᶠ[𝓝 u] fun x=> -A x+(μ:ℂ)*P.Y x-(μ:ℂ)/2*P.T x:=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    have R:=(S.rows x X).invariantElectric
    change A x= -D.atField x+(μ:ℂ)*P.Y x-(μ:ℂ)/2*P.T x at R
    linear_combination (norm:=ring) R
  refine ⟨A2,(((S.forcedDerivative u U).neg.add (der.Y.const_mul (μ:ℂ))).sub
    (der.T.const_mul ((μ:ℂ)/2))).congr_of_eventuallyEq eq,?_⟩
  have R:=(S.rows u U).maxwellDerivative
  unfold maxwellTemporalRow A2 ComponentCurves.slope at *
  linear_combination (norm:=ring) R

theorem actual_transport_maxwell {a K μ:ℝ} {q w:ℂ} (q0:q≠0)
    {Φ A Ad:ℝ→ℂ} {P D:ComponentCurves}
    (S:StrongTransport a K μ q w Φ A Ad P D):
    MaxwellComponentEquations a μ q w P D:=by
  refine ⟨fun u U=>temporal_from_transport S U,?_,fun u U=>(S.rows u U).maxwellGauss⟩
  intro u U
  obtain ⟨A2,T,te⟩:=temporal_from_transport S U
  let H:=fun x:ℝ=>(f a x:ℂ)*D.axField x
  have HD:HasDerivAt H (deriv H u) u:=(S.axialMomentumDifferentiable u U).hasDerivAt
  let Ax2:=deriv H u
  refine ⟨Ax2,HD,?_⟩
  apply gauss_derivative_spatial q0 _ _ A2 Ax2 te
  have der:=S.derivative u U
  have G:HasDerivAt (fun x=>maxwellGaussRow μ q w (f a x) (P.point x) (D.slope x))
      (-2*(w*A2+q*Ax2)-(μ:ℂ)*w*(D.T u-D.S u)+2*(μ:ℂ)*q*D.X u) u:=by
    unfold maxwellGaussRow ComponentCurves.point ComponentCurves.slope
    have H₀:=(((T.const_mul w).add (HD.const_mul q)).const_mul (-2:ℂ)).sub
      (((der.T.sub der.S).const_mul ((μ:ℂ)*w)))
    apply (H₀.add (der.X.const_mul (2*(μ:ℂ)*q))).congr_of_eventuallyEq
    filter_upwards [] with x
    unfold H
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have G₀:HasDerivAt (fun x=>maxwellGaussRow μ q w (f a x) (P.point x) (D.slope x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (S.rows x X).maxwellGauss
  exact G.unique G₀

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

