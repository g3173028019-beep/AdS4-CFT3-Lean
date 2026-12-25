import AdS4CFT3.HydroElectricRNDyonicAnglePositivity
/-!
# The base energy-source Jacobian from central Darboux data

For fixed physical momentum the ingoing Darboux transform has
A(0,z)=zL(z), D(0,z)=z(M(z)−sL(z)). The Jacobian uses only L(0)
and M(0); their frequency derivatives cancel. This identifies the
input needed to apply the finite-B theorem from genuine master traces,
without making the existence of pole-skipping a premise.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.FullAngle
open Longitudinal Longitudinal.Collision Longitudinal.Orientation
open Longitudinal.MagneticCrossing

def axis (z:ℂ):Plane:=(0,z)
def horizontal (z:ℂ):Plane:=(z,0)
lemma axisD:HasDerivAt axis (0,1) 0:=(hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' _)
lemma horizontalD:HasDerivAt horizontal (1,0) 0:=(hasDerivAt_id' _).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ))

/-- This is source data read off at a single ingoing radial solution:
the momentum coordinate η, central master value/flux, and the first
frequency derivatives of the even values. No Green-function pole or
zero appears among the inputs. -/
structure AxisData (g:Chart):Prop where
  eta : g.η=Prod.fst
  k : g.K 0= -(SeedMoment.χ:ℂ)
  root : g.C=(SeedMoment.χ:ℂ)
  value : HasDerivAt (fun z=>g.A (axis z)) (centralL:ℂ) 0
  robin : HasDerivAt (fun z=>g.D (axis z))
    ((centralM-centralFreq*centralL:ℝ):ℂ) 0
  oddValue : g.B 0=((-2*centralFreq+centralL/2:ℝ):ℂ)
  oddRobin : g.F 0=((centralM/2-centralFreq*(-2*centralFreq+centralL/2):ℝ):ℂ)

theorem darbouxdiff {L M S A D:ℂ→ℂ} {l m s:ℂ}
    (la:AnalyticAt ℂ L 0) (ma:AnalyticAt ℂ M 0) (sa:AnalyticAt ℂ S 0)
    (lv:L 0=l) (mv:M 0=m) (sv:S 0=s)
    (v:A=ᶠ[𝓝 0] fun z=>z*L z)
    (r:D=ᶠ[𝓝 0] fun z=>z*(M z-S z*L z)):
    HasDerivAt A l 0 ∧ HasDerivAt D (m-s*l) 0:=by
  have yy:=((hasDerivAt_id' (0:ℂ)).fun_mul la.differentiableAt.hasDerivAt).congr_of_eventuallyEq v
  have zz:=((hasDerivAt_id' (0:ℂ)).fun_mul
    ((ma.fun_sub (sa.fun_mul la)).differentiableAt.hasDerivAt)).congr_of_eventuallyEq r
  constructor
  · simpa [lv] using yy
  · simpa [lv,mv,sv] using zz

/-- A holomorphic map is nonsingular if its vertical derivative is
nonzero and horizontal in target, while its horizontal derivative has
nonzero source component. No unknown horizontal energy derivative is
evaluated or assumed to vanish. -/
theorem crossed_directions {F:Plane→Plane} (a:AnalyticAt ℂ F 0) {x y:ℂ}
    (nx:x≠0) (ny:y≠0)
    (vert:HasDerivAt (fun z=>F (axis z)) (x,0) 0)
    (hor:HasDerivAt (fun z=>(F (horizontal z)).2) y 0):
    ∃L:Plane≃L[ℂ]Plane,HasStrictFDerivAt F (L:Plane→L[ℂ]Plane) 0:=by
  let j:=fderiv ℂ F 0
  have d:HasFDerivAt F j 0:=a.differentiableAt.hasFDerivAt
  have v:j (0,1)=(x,0):=(d.comp_hasDerivAt (f:=axis) 0 axisD).unique vert
  have d2:=hasFDerivAt_snd.comp (0:Plane) d
  have h:(j (1,0)).2=y:=(d2.comp_hasDerivAt (f:=horizontal) 0 horizontalD).unique hor
  let w:=(j (1,0)).1
  have rep (p:Plane):j p=(w*p.1+x*p.2,y*p.1):=by
    have e:p=p.1 • ((1,0):Plane)+p.2 • ((0,1):Plane):=by ext <;> simp
    conv_lhs=>rw [e,map_add,map_smul,map_smul,v]
    apply Prod.ext
    · change p.1*(j (1,0)).1+p.2*x=w*p.1+x*p.2;unfold w;ring
    · change p.1*(j (1,0)).2+p.2*0=y*p.1;rw [h];ring
  let back:=fun p:Plane=>(p.2/y,(p.1-w*(p.2/y))/x)
  have l:Function.LeftInverse back j:=by
    intro p;rw [rep];apply Prod.ext <;> dsimp [back] <;> field_simp [nx,ny] <;> ring
  have r:Function.RightInverse back j:=by
    intro p;rw [rep];apply Prod.ext <;> dsimp [back] <;> field_simp [nx,ny] <;> ring
  exact ⟨ContinuousLinearEquiv.ofBijective j (LinearMap.ker_eq_bot.mpr l.injective)
    (LinearMap.range_eq_top.mpr r.surjective),a.hasStrictFDerivAt⟩

theorem original_from_seed {g:Chart} (reg:Regular g 0) (D:AxisData g):
    ∃L:Plane≃L[ℂ]Plane, HasStrictFDerivAt g.base (L:Plane→L[ℂ]Plane) 0:=by
  have ss:AnalyticAt ℂ (fun i=>src (g.x i)) 0:=
    (reg.d.pow 2).fun_sub (reg.eta.fun_mul (reg.f.pow 2))
  have avv:AnalyticAt ℂ (fun i=>av (g.x i)) 0:=
    (reg.a.fun_mul reg.d).fun_sub ((reg.eta.fun_mul reg.b).fun_mul reg.f)
  have di:AnalyticAt ℂ (fun i=>dif (g.x i)) 0:=
    (reg.b.fun_mul reg.d).fun_sub (reg.a.fun_mul reg.f)
  have nn:AnalyticAt ℂ (fun i=>(g.base i).1) 0:=
    (reg.k.fun_div analyticAt_const (by norm_num)).fun_mul ((analyticAt_const.fun_mul di).fun_add avv)
  have a:AnalyticAt ℂ g.base 0:=nn.prod ss
  let M:ℂ:=((SeedMoment.χ^2*centralFreq*centralM/3:ℝ):ℂ)
  have m0:centralM≠0:= by
    unfold centralM;exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by norm_num [SeedMoment.χ])))
      (SeedMoment.actual.pos 0 (by norm_num)).ne'
  have Mn:M≠0:=by
    apply Complex.ofReal_ne_zero.mpr;apply div_ne_zero _ (by norm_num)
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by norm_num [SeedMoment.χ]))
      (by norm_num [centralFreq,SeedMoment.χ])) m0
  have pull {p:Plane→ℂ} (h:AnalyticAt ℂ p 0) {v:ℂ→Plane} {v':Plane}
      (d:HasDerivAt v v' 0) (t0:v 0=0):
      HasDerivAt (fun z=>p (v z)) (fderiv ℂ p 0 v') 0:=by
    have q:HasFDerivAt p (fderiv ℂ p 0) (v 0):=t0 ▸ h.differentiableAt.hasFDerivAt
    exact q.comp_hasDerivAt 0 d
  apply crossed_directions a Mn (neg_ne_zero.mpr (pow_ne_zero 2 reg.nonzeroRobinOdd))
  · have hi:HasDerivAt (fun z=>g.η (axis z)) 0 0:=by rw [D.eta];exact hasDerivAt_const _ _
    have v:=physical_jet hi D.value (pull reg.b axisD rfl) D.robin (pull reg.f axisD rfl)
      (pull reg.k axisD rfl) (pull reg.admittance axisD rfl)
      reg.eta0 reg.a0 reg.d0 reg.nonzeroMomentum reg.nonzeroRobinOdd g.C 1 0
    apply v.2.1.congr_deriv;apply Prod.ext
    · change g.K 0/6*(g.C*(g.B 0*(_ :ℂ)-(centralL:ℂ)*g.F 0)-0*g.B 0*g.F 0)=M
      rw [D.k,D.root,D.oddValue,D.oddRobin];unfold M centralFreq;push_cast;ring
    · dsimp only;ring
  · have hi:HasDerivAt (fun z=>g.η (horizontal z)) 1 0:=by rw [D.eta];exact hasDerivAt_id' _
    have ds:=first_traces hi (pull reg.a horizontalD rfl) (pull reg.b horizontalD rfl)
      (pull reg.d horizontalD rfl) (pull reg.f horizontalD rfl) reg.eta0 reg.a0 reg.d0
    apply ds.1.congr_deriv;change -1*(g.F 0)^2= -((g.F 0)^2);ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.FullAngle
