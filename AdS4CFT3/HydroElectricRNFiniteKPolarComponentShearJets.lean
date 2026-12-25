import AdS4CFT3.HydroElectricRNFiniteKPolarComponentShearConstraint
/-!
# Actual second mixed metric derivative and Einstein residual

The pointwise factorization of the EJL tx Einstein equation
is connected to actual differentiable reconstructed component
trajectories. The radial Einstein constraint uniquely supplies
the second derivative of the mixed metric, while the metric
invariant definition supplies a genuine second derivative of
the metric sum S. Hence the static tx equation follows on actual
trajectories, and nonstatic compatibility is an exact analytic
residual, not merely a formal relation among independent jets.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

lemma predicted_tx_actual {a K μ:ℝ} {q w:ℂ} (q0:q≠0)
    {Φ A Ad:ℝ→ℂ} {P D:ComponentCurves} {J:Set ℝ}
    (jo:IsOpen J) (Jp:J⊆Ioo (0:ℝ) 1)
    (ha:0≤a) (hot:a<3) (K0:0<K) (μ0:μ≠0)
    (der:∀u∈J,ComponentDerivative P D u)
    (phid:∀u∈J,DifferentiableAt ℝ Φ u)
    (rows:∀u∈J,ReconstructionRows a μ q w u (f a u) (fp a u) (invariantDen a K u)
      (Φ u) (A u) (Ad u) (P.point u) (D.slope u))
    {u:ℝ} (U:u∈J):
    ∃Sdd:ℂ,HasDerivAt D.S Sdd u ∧ HasDerivAt D.X
      (predictedTxSecond q w (f a u) (fp a u) (fppRN a u) (P.point u) (D.slope u) Sdd) u:=by
  have Ui:=Jp U
  have fn:∀x∈J,(f a x:ℂ)≠0:=fun x X=>ofReal_ne_zero.mpr
    (exterior_positive ha hot ⟨(Jp X).1.le,(Jp X).2⟩).ne'
  have hne:∀x∈J,(invariantDen a K x:ℂ)≠0:=fun x X=>ofReal_ne_zero.mpr
    (invariant_den_positive ha hot K0 ⟨(Jp X).1.le,(Jp X).2.le⟩).ne'
  have Dp:∀x∈J,D.slope x=componentTransport a μ q w x (f a x) (fp a x)
      (invariantDen a K x) (Φ x) (A x) (Ad x) (P.point x):=fun x X=>
    component_transport_unique (ofReal_ne_zero.mpr μ0) q0 (ofReal_ne_zero.mpr (Jp X).1.ne')
      (fn x X) (hne x X) _ _ (rows x X)
  have e:D.S=ᶠ[𝓝 u] fun x:ℝ=>sumSlope x (f a x) (invariantDen a K x) (Φ x) (P.point x):=by
    filter_upwards [jo.mem_nhds U] with x X
    exact congrArg ComponentSlope.S (Dp x X)
  have Dx:=der u U
  have SS:DifferentiableAt ℝ (fun x:ℝ=>sumSlope x (f a x) (invariantDen a K x) (Φ x) (P.point x)) u:=by
    have r:DifferentiableAt ℝ (fun x:ℝ=>(x:ℂ)) u:=Complex.ofRealCLM.differentiableAt
    have F:DifferentiableAt ℝ (fun x=>(f a x:ℂ)) u:=(fp_is_deriv a u).ofReal_comp.differentiableAt
    have C:DifferentiableAt ℝ (fun x=>(invariantDen a K x:ℂ)) u:=by
      apply Complex.ofRealCLM.differentiableAt.comp
      change DifferentiableAt ℝ (fun x:ℝ=>K+c0 a*x-4*a*x^2) u
      fun_prop
    unfold sumSlope ComponentCurves.point
    exact ((r.mul C).div F (fn u U)).mul ((r.mul (phid u U)).sub Dx.Y.differentiableAt)
  let Sdd:=deriv (fun x:ℝ=>sumSlope x (f a x) (invariantDen a K x) (Φ x) (P.point x)) u
  have SD:HasDerivAt D.S Sdd u:=SS.hasDerivAt.congr_of_eventuallyEq e
  refine ⟨Sdd,SD,?_⟩
  have eX:D.X=ᶠ[𝓝 u] fun x=>txSlope q w (f a x) (fp a x) (D.S x) (P.point x):=by
    filter_upwards [jo.mem_nhds U] with x X
    have s:=congrArg ComponentSlope.S (Dp x X)
    have t:=congrArg ComponentSlope.X (Dp x X)
    change D.S x=sumSlope x (f a x) (invariantDen a K x) (Φ x) (P.point x) at s
    change D.X x=txSlope q w (f a x) (fp a x)
      (sumSlope x (f a x) (invariantDen a K x) (Φ x) (P.point x)) (P.point x) at t
    rw [←s] at t;exact t
  have eq:D.X u=txSlope q w (f a u) (fp a u) (D.S u) (P.point u):=
    eX.eq_of_nhds
  have fD:HasDerivAt (fun x=>(f a x:ℂ)) (fp a u:ℂ) u:=(fp_is_deriv a u).ofReal_comp
  have fpD:HasDerivAt (fun x=>(fp a x:ℂ)) (fppRN a u:ℂ) u:=(fppRN_deriv a u).ofReal_comp
  have bD:=fpD.fun_div fD (fn u U)
  have M:HasDerivAt (fun x=>(fp a x:ℂ)/(f a x:ℂ)*P.X x+
      w/q*((fp a x:ℂ)/(f a x:ℂ)/2*P.S x-D.S x))
      ((((fppRN a u:ℂ)*(f a u:ℂ)-(fp a u:ℂ)*(fp a u:ℂ))/(f a u:ℂ)^2)*P.X u+
        (fp a u:ℂ)/(f a u:ℂ)*D.X u+
        w/q*((((fppRN a u:ℂ)*(f a u:ℂ)-(fp a u:ℂ)*(fp a u:ℂ))/(f a u:ℂ)^2)/2*P.S u+
          (fp a u:ℂ)/(f a u:ℂ)/2*D.S u-Sdd)) u:=by
    exact ((bD.mul Dx.X).add (((((bD.div_const 2).mul Dx.S).sub SD)).const_mul (w/q))).congr_deriv (by ring)
  have M₂:HasDerivAt (fun x=>txSlope q w (f a x) (fp a x) (D.S x) (P.point x))
      (predictedTxSecond q w (f a u) (fp a u) (fppRN a u) (P.point u) (D.slope u) Sdd) u:=by
    apply (M.congr_of_eventuallyEq ?_).congr_deriv
    · unfold predictedTxSecond ComponentCurves.point ComponentCurves.slope
      rw [eq]
      unfold txSlope ComponentCurves.point
      field_simp [q0,fn u U] <;>ring
    · filter_upwards [jo.mem_nhds U] with x X
      unfold txSlope ComponentCurves.point
      field_simp [fn x X] <;>ring
  exact M₂.congr_of_eventuallyEq eX

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

