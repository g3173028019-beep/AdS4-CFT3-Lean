import AdS4CFT3.RenyiShapeTensorMetric
import AdS4CFT3.RenyiShapeTensorMaxwell
import AdS4CFT3.RenyiRNPhase
/-! # Constructive charged shape response of the actual Einstein–Maxwell boundary problem
Regularity at a simple bolt and the unit shape source select a unique response.
The solution here solves all coordinate Einstein tensor variations and all four
Maxwell divergences. In the converse, only C² interior regularity and the two
endpoint values are stipulated, not the separated radial master equation. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Tensor
open Graviton General Filter Real
open scoped Topology
def actualE(M Q e:ℝ)(y:ℝ→ℝ)(x:Point)(i j:I):ℝ:=
  let field:=deform (bg M Q) (pert y (deriv y) (deriv (deriv y))) e
  coordinateRic field x i j-matter M Q x.r (rows field x) i j
structure BoundaryProblem(H M Q:ℝ)(y:ℝ→ℝ):Prop where
  c1:∀r,H<r→DifferentiableAt ℝ y r
  c2:∀r,H<r→DifferentiableAt ℝ (deriv y) r
  einstein:∀x:Point,H<x.r→0<x.ρ→∀i j:I,deriv (fun e=>actualE M Q e y x i j) 0=0
  gauge:∀x:Point,H<x.r→0<x.ρ→∀j:I,deriv (fun e=>maxD M Q e y x j) 0=0
  ir:Tendsto y (𝓝[>] H) (𝓝 0)
  uv:Tendsto y atTop (𝓝 1)
lemma radial_flux {M Q r:ℝ}{y:ℝ→ℝ}(hr:r≠0)(d:DifferentiableAt ℝ (deriv y) r):
    HasDerivAt (flux M Q y) ((2*r*f M Q r+r^2*fp M Q r)*deriv y r+r^2*f M Q r*deriv (deriv y) r) r:=by
  apply ((((hasDerivAt_id' r).fun_pow 2).fun_mul (f_deriv M Q hr)).fun_mul d.hasDerivAt).congr_deriv;ring
lemma regular_second {H M Q r:ℝ}{y:ℝ→ℝ}(b:Exterior H M Q)(sol:Dirichlet H M Q y)(hr:H<r):
    DifferentiableAt ℝ (deriv y) r ∧ response r (f M Q r) (fp M Q r) (y r) (deriv y r) (deriv (deriv y) r)=0:=by
  have rp:0<r:=b.positive.trans hr;have f0:=b.outside r hr
  have den:=((hasDerivAt_id' r).fun_pow 2).fun_mul (f_deriv M Q rp.ne')
  have quotient:=(sol.eqn r hr).fun_div den (mul_ne_zero (pow_ne_zero 2 rp.ne') f0.ne')
  have h:DifferentiableAt ℝ (deriv y) r:=by
    apply quotient.differentiableAt.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds rp.ne',(f_deriv M Q rp.ne').continuousAt.eventually_ne f0.ne'] with t ht hf
    unfold flux;field_simp [ht,hf]
  refine ⟨h,?_⟩;have z:=(radial_flux rp.ne' h).unique (sol.eqn r hr)
  unfold response;linarith
/-- Full metric and gauge boundary problem is equivalent to, not an assumption behind, the reduced ODE. -/
theorem equivalence {H M Q:ℝ}{y:ℝ→ℝ}(b:Exterior H M Q):BoundaryProblem H M Q y ↔ Dirichlet H M Q y:=by
  constructor
  · intro p;refine ⟨p.c1,?_,p.ir,p.uv⟩;intro r hr
    let x:Point:=⟨r,0,1⟩;have rp:0<r:=b.positive.trans hr
    have he:=p.einstein x hr zero_lt_one 2 2
    have h:=field_equation (x:=x) (M:=M) (Q:=Q) rp.ne' one_ne_zero (b.outside r hr).ne' (p.c1 r hr).hasDerivAt (p.c2 r hr).hasDerivAt 2 2
    change deriv (fun e=>actualE M Q e y x 2 2) 0=_ at he
    change HasDerivAt (fun e=>actualE M Q e y x 2 2) _ 0 at h
    rw [h.deriv] at he
    have t:response r (f M Q r) (fp M Q r) (y r) (deriv y r) (deriv (deriv y) r)=0:=by simpa [x,orient,comp] using he
    apply (radial_flux rp.ne' (p.c2 r hr)).congr_deriv;unfold response at t;linarith
  · intro p
    refine ⟨p.d,fun r hr=>(regular_second b p hr).1,?_,?_,p.ir,p.uv⟩
    · intro x hr hz i j
      obtain ⟨d,z⟩:=regular_second b p hr
      have h:=field_equation (M:=M) (Q:=Q) (b.positive.trans hr).ne' hz.ne' (b.outside _ hr).ne' (p.d _ hr).hasDerivAt d.hasDerivAt i j
      change HasDerivAt (fun e=>actualE M Q e y x i j) _ 0 at h
      rw [h.deriv,z];ring
    · intro x hr hz j;exact (maxwell (M:=M) (Q:=Q) (b.positive.trans hr).ne' hz.ne' (b.outside _ hr).ne' (p.d _ hr).hasDerivAt j).deriv
theorem bulk_selected {H M Q q L G:ℝ}(b:RN.Bolt H M Q)(hq:0<q)(hL:L≠0)(hG:0<G):
    (∃y:ℝ→ℝ,BoundaryProblem H M Q y) ∧
    (∀y:ℝ→ℝ,BoundaryProblem H M Q y→∀r,H<r→y r=RN.mode b r) ∧
    ∃!β:ℝ,UVcoefficient (RN.mode b) β ∧ RN.Comparison q L G M β (M^2-Q^2):=
  ⟨⟨_,(equivalence b.toExterior).2 (RN.physical b)⟩,fun _ p _ hr=>RN.any_selected b ((equivalence b.toExterior).1 p) hr,RN.selected b hq hL hG⟩
theorem charged {q η L G:ℝ}(hq:0<q)(a:η^2≤1/4)(hL:L≠0)(hG:0<G):
    ∃y:ℝ→ℝ,BoundaryProblem (Chemical.R q η) (Chemical.M q η) (Chemical.Q q η) y ∧
      ∃!β:ℝ,UVcoefficient y β ∧ RN.Comparison q L G (Chemical.M q η) β (RN.threshold q η):=by
  obtain ⟨d,r,z⟩:=RN.safe hq a;let b:=RN.chemBolt hq d.le r z
  exact ⟨_,(equivalence b.toExterior).2 (RN.physical b),RN.physical_crossing hq d.le r z hL hG⟩
end AdS4CFT3.Renyi.Shape.Tensor
