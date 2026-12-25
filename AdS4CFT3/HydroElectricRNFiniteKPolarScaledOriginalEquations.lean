import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureBoundary
/-!
# All ten original electric RN polar component equations

The raw gauge components are scaled by ν=a/μ, exactly as
in the independent compatibility derivation. We connect the
six reconstructed component trajectories and true second
derivatives to the original Maxwell and Einstein equations
(3.15)–(3.24) of EJL in inverse-radius coordinates.

No retained dynamical Einstein row is merely assumed:
(3.18)–(3.22) follow from the two exact compatibility rows.
The two radial metric constraints, both invariant definitions,
and the three Maxwell equations follow directly from the
transport. All derivatives below are ordinary actual radial
derivatives on the open exterior.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def gaussRow (b:Background) (p:State):ℂ:=
  let d:=first b p;
  -2*(b.w*d.t+b.q*b.f*d.l)-b.a*b.w*(p.T-p.S)+2*b.a*b.q*p.X

def maxwellTSecond (b:Background) (p:State):ℂ:=
  let d:=first b p;
  -p.Vd+b.a*d.Y-b.a/2*d.T

def maxwellLPDerivative (b:Background) (p:State):ℂ:=
  let d:=first b p;
  (b.w*p.Vd+b.a*b.w*(d.S/2-d.Y)+b.a*b.q*d.X)/b.q

def temporalMaxwellRow (b:Background) (p:State):ℂ:=
  let d:=first b p;
  2*b.f*maxwellTSecond b p-2*b.a*b.q*p.W b+b.a*b.f*(d.T-d.S)

def spatialMaxwellRow (b:Background) (p:State):ℂ:=
  b.f*maxwellLPDerivative b p+b.a*b.w*p.W b-b.a*b.f*(first b p).X

def radialMomentumRow (b:Background) (p:State):ℂ:=
  let d:=first b p;
  2*b.w*b.f*d.S+2*b.q*b.f*d.X-b.w*b.fp*p.S-2*b.q*b.fp*p.X

def radialEnergyRow (b:Background) (p:State):ℂ:=
  let d:=first b p;
  2*b.q*b.f*(d.T+d.Y)-2*b.w*d.X+b.q*b.fp*p.T+8*b.x^2*p.W b

theorem first_rows (b:Background) (N:Nonzero b) (p:State):
    gaussRow b p=0 ∧ temporalMaxwellRow b p=0 ∧ spatialMaxwellRow b p=0 ∧
    radialMomentumRow b p=0 ∧ radialEnergyRow b p=0 ∧
    p.Φ=p.Y/b.x+b.f/(b.x^2*b.H)*(first b p).S ∧
    p.V= -(first b p).t+b.a*p.Y-b.a/2*p.T:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [gaussRow,temporalMaxwellRow,spatialMaxwellRow,maxwellTSecond,maxwellLPDerivative,
    radialMomentumRow,radialEnergyRow,first,State.W,Background.K,Background.fp] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>try field_simp [a0,q0,x0,f0,H0] <;>ring

lemma ActualJet.maxwellTSecond_actual {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>(A.d r).t) (maxwellTSecond (A.b u) (A.p u)) u:=by
  apply (((J.vd.neg).add (J.Yd.const_mul A.a)).sub (J.Td.const_mul (A.a/2))).congr_deriv
  rfl

lemma profile_l_momentum {A:Profile} {J:Set ℝ} (H:∀u∈J,ActualJet A u) {u:ℝ} (U:u∈J):
    A.f u*(A.d u).l=(A.w*A.V u+A.a*A.w*(A.S u/2-A.Y u)+A.a*A.q*A.X u)/A.q:=by
  have q0:A.q≠0:=(H u U).regular.q
  have F:A.f u≠0:=(H u U).regular.f
  dsimp [Profile.d,Profile.p,Profile.b,first]
  field_simp [F,q0] <;> ring

lemma actual_spatial_momentum {A:Profile} {J:Set ℝ} (jo:IsOpen J)
    (H:∀u∈J,ActualJet A u) {u:ℝ} (U:u∈J):
    HasDerivAt (fun r=>A.f r*(A.d r).l) (maxwellLPDerivative (A.b u) (A.p u)) u:=by
  have D:=H u U
  have e:(fun r=>A.f r*(A.d r).l)=ᶠ[𝓝 u]
      (fun r=>(A.w*A.V r+A.a*A.w*(A.S r/2-A.Y r)+A.a*A.q*A.X r)/A.q):=by
    filter_upwards [jo.mem_nhds U] with x X
    exact profile_l_momentum H X
  apply (((((D.vd.const_mul A.w).add (((D.Sd.div_const 2).sub D.Yd).const_mul (A.a*A.w))).add
    (D.Xd.const_mul (A.a*A.q))).div_const A.q).congr_of_eventuallyEq e).congr_deriv
  have e₀:(A.d u).V=A.Vd u:=rfl
  change (A.w*(A.d u).V+A.a*A.w*((A.d u).S/2-(A.d u).Y)+A.a*A.q*(A.d u).X)/A.q=
    (A.w*A.Vd u+A.a*A.w*((A.d u).S/2-(A.d u).Y)+A.a*A.q*(A.d u).X)/A.q
  rw [e₀]

/-- Full actual original polar component equations at all regular
radii of a solution. The displayed algebraic equations are
literally the scaled inverse-radius EJL rows; the second slopes
appearing in them are now proven actual derivatives. -/
structure FullScaledComponentSolution (A:Profile) (J:Set ℝ):Prop where
  jet:∀u∈J,ActualJet A u
  metricSecond:∀u∈J,
    HasDerivAt (fun x=>(A.d x).S) (A.e u).S u ∧
    HasDerivAt (fun x=>(A.d x).Y) (A.e u).Y u ∧
    HasDerivAt (fun x=>(A.d x).T) (A.e u).T u ∧
    HasDerivAt (fun x=>(A.d x).X) (A.e u).X u
  maxwellSecond:∀u∈J,HasDerivAt (fun x=>(A.d x).t) (maxwellTSecond (A.b u) (A.p u)) u ∧
    HasDerivAt (fun x=>A.f x*(A.d x).l) (maxwellLPDerivative (A.b u) (A.p u)) u
  allOriginalRows:∀u∈J,
    gaussRow (A.b u) (A.p u)=0 ∧
    temporalMaxwellRow (A.b u) (A.p u)=0 ∧
    spatialMaxwellRow (A.b u) (A.p u)=0 ∧
    radialMomentumRow (A.b u) (A.p u)=0 ∧
    radialEnergyRow (A.b u) (A.p u)=0 ∧
    eqTT (A.b u) (A.p u)=0 ∧ eqXX (A.b u) (A.p u)=0 ∧
    eqYY (A.b u) (A.p u)=0 ∧ eqTX (A.b u) (A.p u)=0 ∧ eqRR (A.b u) (A.p u)=0
  originalInvariantRows:∀u∈J,
    A.Φ u=A.Y u/(u:ℂ)+A.f u/((u:ℂ)^2*A.H u)*(A.d u).S ∧
    A.V u= -(A.d u).t+A.a*A.Y u-A.a/2*A.T u

theorem quadrature_full_original_equations {A:Input} (O:InputOK A) (z:FreeData):
    FullScaledComponentSolution (quadProfile A z) (Ioo (0:ℝ) 1):=by
  let P:=quadProfile A z
  have J:∀u∈Ioo (0:ℝ) 1,ActualJet P u:=fun u U=>quadrature_actual_jet O z U
  refine ⟨J,?_,?_,?_,?_⟩
  · intro u U
    exact ⟨(J u U).sumSlopeD,(J u U).ySlopeD,(J u U).tSlopeD,(J u U).xSlopeD⟩
  · intro u U
    exact ⟨(J u U).maxwellTSecond_actual,actual_spatial_momentum isOpen_Ioo J U⟩
  · intro u U
    obtain ⟨g,t,l,m,e,_,_⟩:=first_rows (P.b u) (J u U).regular (P.p u)
    exact ⟨g,t,l,m,e,(quad_all_einstein O z u U).2⟩
  · intro u U
    obtain ⟨_,_,_,_,_,φ,v⟩:=first_rows (P.b u) (J u U).regular (P.p u)
    exact ⟨φ,v⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
