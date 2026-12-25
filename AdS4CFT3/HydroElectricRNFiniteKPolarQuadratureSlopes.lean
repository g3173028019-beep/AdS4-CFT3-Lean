import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureTemporal
/-!
# Actual derivatives of the four quadrature component fields

The compatible initial row C reduces the transverse metric
slope to the square-root scalar equation. The other three
quadratures already have their true first derivatives by
FTC. This proves that the four explicitly integrated
component curves satisfy their original transport slopes
throughout the physical open exterior. The two remaining
temporal slopes are supplied by tangency.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

lemma compatible_y_slope (b:Background) (N:Nonzero b) (p:State) (C:compatC b p=0):
    (first b p).Y=b.fp/(2*b.f)*(p.Y-b.x*p.Φ)-
      (b.K+4*b.a*b.x^2)*p.Φ/b.H+4*b.x*p.V/b.H+p.Φ+b.x*p.Φd:=by
  have E: p.W b=electricalTarget b p:=(compatibleC_iff b N p).mp C
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  unfold first
  dsimp only
  rw [E]
  dsimp [electricalTarget,metricSumD,Background.K,Background.fp,Background.Hd,State.W] at *
  field_simp [a0,q0,x0,f0,H0]
  ring

theorem quadrature_y_deriv {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (quadY A z) ((quadProfile A z).d u).Y u:=by
  have e:=compatible_y_slope (A.b u) (O.nonzero U) ((quadProfile A z).p u)
    (quad_compatible O z U).1
  apply ((quadUD O z U).add ((clockD u).mul (O.φd u U))).congr_deriv
  change _=(first (A.b u) ((quadProfile A z).p u)).Y
  rw [e]
  unfold uSource Input.b Background.K Input.K quadProfile Profile.p quadY
  push_cast
  ring

theorem quadrature_x_deriv {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (quadX A z) ((quadProfile A z).d u).X u:=by
  apply (((O.fpD U).mul (quadΞD O z U)).sub
    ((quadSD O z U).const_mul (A.w/(2*(A.q:ℂ))))).congr_deriv
  have E:=quadProfile_Sd A z u
  change _=(A.b u).fp/(A.f u:ℂ)*(quadX A z u+A.w/(2*(A.q:ℂ))*quadS A z u)-
    A.w/(A.q:ℂ)*((quadProfile A z).d u).S
  rw [E]
  unfold quadX quadΞd
  have f0:(A.f u:ℂ)≠0:=(O.nonzero U).f
  have q0:(A.q:ℂ)≠0:=(O.nonzero U).q
  field_simp [f0,q0]
  ring

theorem quadrature_s_deriv {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (quadS A z) ((quadProfile A z).d u).S u:=by
  rw [quadProfile_Sd A z u]
  exact quadSD O z U

theorem quadrature_l_deriv {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (quadL A z) ((quadProfile A z).d u).l u:=
  quadLD O z U

lemma quadrature_phi_deriv {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt A.Φ ((quadProfile A z).d u).Φ u:=
  O.φd u U
lemma quadrature_v_deriv {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt A.V ((quadProfile A z).d u).V u:=
  O.vd u U

lemma quadrature_phi_second {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt A.Φd ((quadProfile A z).d u).Φd u:=by
  apply (O.φdd u U).congr_deriv
  change _=((-(A.a:ℂ)*A.w^2/(A.f u:ℂ)+(A.b u).α+(A.b u).Hd*(A.b u).β)*A.Φ u+
    4*(A.b u).β*A.V u-(A.b u).fp*A.Φd u)/(A.f u:ℂ)
  ring
lemma quadrature_v_second {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt A.Vd ((quadProfile A z).d u).Vd u:=by
  apply (O.vdd u U).congr_deriv
  change _=((-(A.a:ℂ)*A.w^2/(A.f u:ℂ)+(A.b u).α)*A.V u+
    (A.a:ℂ)*((A.b u).H*(A.b u).β+(A.b u).fp)*A.Φ u+
    2*(A.a:ℂ)*(A.f u:ℂ)*A.Φd u-(A.b u).fp*A.Vd u)/(A.f u:ℂ)
  ring

/-- The input background's explicitly continuous H' function
is genuinely differentiable in the entire open exterior. -/
lemma InputOK.Hd_differentiable {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    DifferentiableAt ℝ (fun x=>(A.Hd x:ℂ)) u:=by
  have x0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have h:HasDerivAt (fun x:ℝ=>((A.H x:ℂ)-(A.K:ℂ))/(x:ℂ)-4*(A.a:ℂ)*(x:ℂ))
      (((A.b u).Hd*(u:ℂ)-(A.H u:ℂ)+(A.K:ℂ))/(u:ℂ)^2-4*(A.a:ℂ)) u:=by
    apply ((((O.HDComplex U).sub (hasDerivAt_const u (A.K:ℂ))).fun_div (clockD u) x0).sub
      ((clockD u).const_mul (4*(A.a:ℂ)))).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have E:(fun x=>(A.Hd x:ℂ))=ᶠ[𝓝 u]
      (fun x:ℝ=>((A.H x:ℂ)-(A.K:ℂ))/(x:ℂ)-4*(A.a:ℂ)*(x:ℂ)):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    rw [O.Hd_eq X]
    simp [Input.b,Background.Hd,Input.K,Background.K]
  exact (h.congr_of_eventuallyEq E).differentiableAt

/-- Differentiability of each regular arithmetic combination
which determines the two temporal components. All denominators
are strictly nonzero at each selected physical radius. -/
theorem temporal_differentiable {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    DifferentiableAt ℝ (quadTimeGauge A z) u ∧ DifferentiableAt ℝ (quadMetric A z) u:=by
  have f0:(A.f u:ℂ)≠0:=(O.nonzero U).f
  have H0:(A.H u:ℂ)≠0:=(O.nonzero U).H
  have q0:(A.q:ℂ)≠0:=(O.nonzero U).q
  have x: DifferentiableAt ℝ (fun x:ℝ=>(x:ℂ)) u:=(clockD u).differentiableAt
  have f: DifferentiableAt ℝ (fun x=>(A.f x:ℂ)) u:=(O.fpD U).differentiableAt
  have H: DifferentiableAt ℝ (fun x=>(A.H x:ℂ)) u:=(O.HDComplex U).differentiableAt
  have Hd:=O.Hd_differentiable U
  have φ: DifferentiableAt ℝ A.Φ u:=(O.φd u U).differentiableAt
  have φd: DifferentiableAt ℝ A.Φd u:=(O.φdd u U).differentiableAt
  have v: DifferentiableAt ℝ A.V u:=(O.vd u U).differentiableAt
  have vd: DifferentiableAt ℝ A.Vd u:=(O.vdd u U).differentiableAt
  have U₁: DifferentiableAt ℝ (quadU A z) u:=(quadUD O z U).differentiableAt
  have S: DifferentiableAt ℝ (quadS A z) u:=(quadSD O z U).differentiableAt
  have X: DifferentiableAt ℝ (quadX A z) u:=(quadrature_x_deriv O z U).differentiableAt
  have L: DifferentiableAt ℝ (quadL A z) u:=(quadLD O z U).differentiableAt
  have fp: DifferentiableAt ℝ (fun x=>(A.b x).fp) u:=by
    change DifferentiableAt ℝ (fun x:ℝ=>(x:ℂ)*((A.a:ℂ)*(A.q:ℂ)^2-(A.H x:ℂ))) u
    fun_prop
  have Sd: DifferentiableAt ℝ (quadSd A z) u:=by
    unfold quadSd
    fun_prop (disch := exact f0)
  have W: DifferentiableAt ℝ (quadW A z) u:=by
    unfold quadW
    fun_prop (disch := exact mul_ne_zero H0 q0)
  have metricInv: DifferentiableAt ℝ (quadInvTerm A) u:=by
    unfold quadInvTerm
    fun_prop (disch := exact H0)
  have sumTerm: DifferentiableAt ℝ (quadSumTerm A z) u:=by
    exact (((((x.neg.mul H).mul fp).div (f.const_mul 4) (mul_ne_zero (by norm_num) f0)).add
      (H.div_const 2)).sub ((H.mul_const (A.w^2)).div
        (f.const_mul ((A.q:ℂ)^2)) (mul_ne_zero (pow_ne_zero 2 q0) f0))).mul U₁
  constructor
  · unfold quadTimeGauge
    fun_prop
  · unfold quadMetric
    fun_prop (disch := first | exact H0 | exact mul_ne_zero q0 f0 |
      exact mul_ne_zero (pow_ne_zero 2 q0) f0)

theorem quadrature_partial_jet {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    PartialJet (quadProfile A z) u (deriv (quadMetric A z) u) (deriv (quadTimeGauge A z) u):=by
  obtain ⟨t,T⟩:=temporal_differentiable O z U
  exact ⟨O.nonzero U,O.fpD U,O.HDComplex U,quadrature_s_deriv O z U,
    quadrature_y_deriv O z U,T.hasDerivAt,quadrature_x_deriv O z U,t.hasDerivAt,
    quadrature_l_deriv O z U,quadrature_phi_deriv O z U,quadrature_phi_second O z U,
    quadrature_v_deriv O z U,quadrature_v_second O z U⟩

/-- The actual global six original components solve the entire
first-order transport over (0,1), starting from four boundary
source values. The remaining two component derivative equations
follow from exact compatibility tangency. -/
theorem quadrature_actual_jet {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    ActualJet (quadProfile A z) u:=by
  apply (quadrature_partial_jet O z U).complete
  · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (quad_compatible O z X).1
  · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (quad_compatible O z X).2

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
