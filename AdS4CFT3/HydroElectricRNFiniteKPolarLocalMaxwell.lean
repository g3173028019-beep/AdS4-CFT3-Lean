import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantForcing
/-!
# Actual local six-component trajectory satisfies the complete Maxwell system

Connect the real physical invariant forcing to the actual local
component IVP (not a merely supplied strong trajectory). The
spatial Maxwell momentum is differentiable directly from the
explicit transport expression. Thus every interior point admits
an actual component solution of the invariant definitions,
Einstein radial constraints, and all three published linearized
Maxwell equations. The five remaining Einstein dynamical rows,
their compatibility constraints and singular endpoints are not
asserted here.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def vecCurves (g:ℝ→ComponentVector):ComponentCurves:=
  ⟨fun x=>(g x).1,fun x=>(g x).2.1,fun x=>(g x).2.2.1,
    fun x=>(g x).2.2.2.1,fun x=>(g x).2.2.2.2.1,fun x=>(g x).2.2.2.2.2⟩

lemma vector_component_derivative {g d:ℝ→ComponentVector} {x:ℝ}
    (H:HasDerivAt g (d x) x):ComponentDerivative (vecCurves g) (vecCurves d) x:=
  ⟨H.fst,H.snd.fst,H.snd.snd.fst,H.snd.snd.snd.fst,H.snd.snd.snd.snd.fst,H.snd.snd.snd.snd.snd⟩

/-- Local version of the original three component Maxwell rows. -/
structure MaxwellOn (a μ:ℝ) (q w:ℂ) (P D:ComponentCurves) (J:Set ℝ):Prop where
  temporal:∀u∈J,∃A2:ℂ,HasDerivAt D.atField A2 u ∧
    maxwellTemporalRow a μ q w (f a u) (P.point u) (D.slope u) A2=0
  spatial:∀u∈J,∃Ax2:ℂ,HasDerivAt (fun x=>(f a x:ℂ)*D.axField x) Ax2 u ∧
    maxwellSpatialRow a μ q w (f a u) (P.point u) (D.slope u) Ax2=0
  gauss:∀u∈J,maxwellGaussRow μ q w (f a u) (P.point u) (D.slope u)=0

theorem local_transport_maxwell {a K μ:ℝ} {q w:ℂ} (q0:q≠0)
    {Φ A Ad:ℝ→ℂ} {P D:ComponentCurves} {J:Set ℝ} (jo:IsOpen J)
    (F:∀u∈J,f a u≠0)
    (der:∀u∈J,ComponentDerivative P D u)
    (ad:∀u∈J,HasDerivAt A (Ad u) u)
    (rows:∀u∈J,ReconstructionRows a μ q w u (f a u) (fp a u) (invariantDen a K u)
      (Φ u) (A u) (Ad u) (P.point u) (D.slope u)):
    MaxwellOn a μ q w P D J:=by
  have atD:∀u∈J,∃A2:ℂ,HasDerivAt D.atField A2 u ∧
      maxwellTemporalRow a μ q w (f a u) (P.point u) (D.slope u) A2=0:=by
    intro u U
    let A2:ℂ:= -Ad u+(μ:ℂ)*D.Y u-(μ:ℂ)/2*D.T u
    have H:=der u U
    have e:D.atField=ᶠ[𝓝 u] fun x=> -A x+(μ:ℂ)*P.Y x-(μ:ℂ)/2*P.T x:=by
      filter_upwards [jo.mem_nhds U] with x X
      have R:=(rows x X).invariantElectric
      change A x= -D.atField x+(μ:ℂ)*P.Y x-(μ:ℂ)/2*P.T x at R
      linear_combination (norm:=ring) R
    refine ⟨A2,(((ad u U).neg.add (H.Y.const_mul (μ:ℂ))).sub
      (H.T.const_mul ((μ:ℂ)/2))).congr_of_eventuallyEq e,?_⟩
    have R:=(rows u U).maxwellDerivative
    unfold maxwellTemporalRow A2 ComponentCurves.slope at *
    linear_combination (norm:=ring) R
  refine ⟨atD,?_,fun u U=>(rows u U).maxwellGauss⟩
  intro u U
  obtain ⟨A2,T,te⟩:=atD u U
  have H:=der u U
  let Ax2:ℂ:=(w*Ad u+(μ:ℂ)*w*(D.S u/2-D.Y u)+(μ:ℂ)*q*D.X u)/q
  have e:(fun x=>(f a x:ℂ)*D.axField x)=ᶠ[𝓝 u]
      fun x=>(w*A x+(μ:ℂ)*w*(P.S x/2-P.Y x)+(μ:ℂ)*q*P.X x)/q:=by
    filter_upwards [jo.mem_nhds U] with x X
    have R:=(rows x X).maxwellGauss
    have B:=(rows x X).invariantElectric
    unfold ComponentCurves.point ComponentCurves.slope at R B
    apply (eq_div_iff q0).mpr
    linear_combination (norm:=ring) -R/2-w*B
  have axD:HasDerivAt (fun x=>(f a x:ℂ)*D.axField x) Ax2 u:=
    (((((ad u U).const_mul w).add (((H.S.div_const 2).sub H.Y).const_mul ((μ:ℂ)*w))).add
      (H.X.const_mul ((μ:ℂ)*q))).div_const q).congr_of_eventuallyEq e
  refine ⟨Ax2,axD,gauss_derivative_spatial q0 _ _ A2 Ax2 te ?_⟩
  have G:HasDerivAt (fun x=>maxwellGaussRow μ q w (f a x) (P.point x) (D.slope x))
      (-2*(w*A2+q*Ax2)-(μ:ℂ)*w*(D.T u-D.S u)+2*(μ:ℂ)*q*D.X u) u:=by
    unfold maxwellGaussRow ComponentCurves.point ComponentCurves.slope
    apply (((((T.const_mul w).add (axD.const_mul q)).const_mul (-2:ℂ)).sub
      ((H.T.sub H.S).const_mul ((μ:ℂ)*w))).add (H.X.const_mul (2*(μ:ℂ)*q))).congr_of_eventuallyEq
    filter_upwards [] with x
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have G₀:HasDerivAt (fun x=>maxwellGaussRow μ q w (f a x) (P.point x) (D.slope x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [jo.mem_nhds U] with x X
    exact (rows x X).maxwellGauss
  exact G.unique G₀

theorem physical_local_transport_rows {μ q:ℝ} (μ0:0<μ) (hot:μ^2<3) (q0:q≠0)
    {w:ℂ} {Φ A Ad:ℝ→ℂ} {g:ℝ→ComponentVector} {J:Set ℝ}
    (jo:IsOpen J) (Jp:J⊆Ioo (0:ℝ) 1)
    (ad:∀u∈J,HasDerivAt A (Ad u) u)
    (G:∀u∈J,HasDerivAt g (transportVector (μ^2) ((μ*q)^2) μ q w Φ A Ad u (g u)) u):
    let P:=vecCurves g
    let D:=vecCurves (fun x=>transportVector (μ^2) ((μ*q)^2) μ q w Φ A Ad x (g x))
    MaxwellOn (μ^2) μ q w P D J ∧
    ∀u∈J,ReconstructionRows (μ^2:ℝ) μ q w u (f (μ^2) u) (fp (μ^2) u)
      (invariantDen (μ^2) ((μ*q)^2) u) (Φ u) (A u) (Ad u) (P.point u) (D.slope u):=by
  dsimp only
  have fne:∀u∈J,f (μ^2) u≠0:=fun x X=>(exterior_positive (sq_nonneg μ) hot
    ⟨(Jp X).1.le,(Jp X).2⟩).ne'
  have hne:∀u∈J,invariantDen (μ^2) ((μ*q)^2) u≠0:=fun x X=>(invariant_den_positive
    (sq_nonneg μ) hot (sq_pos_of_ne_zero (mul_ne_zero μ0.ne' q0)) ⟨(Jp X).1.le,(Jp X).2.le⟩).ne'
  have R:∀u∈J,ReconstructionRows (μ^2:ℝ) μ q w u (f (μ^2) u) (fp (μ^2) u)
      (invariantDen (μ^2) ((μ*q)^2) u) (Φ u) (A u) (Ad u) ((vecCurves g).point u)
      ((vecCurves (fun x=>transportVector (μ^2) ((μ*q)^2) μ q w Φ A Ad x (g x))).slope u):=by
    intro x X
    exact component_transport_spec (ofReal_ne_zero.mpr μ0.ne') (ofReal_ne_zero.mpr q0)
      (ofReal_ne_zero.mpr (Jp X).1.ne') (ofReal_ne_zero.mpr (fne x X))
      (ofReal_ne_zero.mpr (hne x X)) _
  exact ⟨local_transport_maxwell (ofReal_ne_zero.mpr q0) jo fne
    (fun u U=>vector_component_derivative (G u U)) ad R,R⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

