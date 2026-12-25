import AdS4CFT3.HydroElectricRNDyonicChaosPolarizations
/-!
# Ordinary derivative interpretation of the finite-field pole-skipping row

The first-jet index calculation applies to any differentiable realization
of the local ingoing metric and its inverse jets, including all induced
Maxwell variations. An explicit affine realization also demonstrates
that the class of representing jets is nonempty. Exact inverse metrics
of a smooth spacetime family agree to this order when they represent
the same jets; no finite-amplitude use of an affine inverse is implied.
-/
noncomputable section
set_option maxHeartbeats 330000
open AdS4CFT3.Planar.Hor
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChaosHorizon
namespace Measure

def lift (x:D) (e:ℂ):ℂ:=x.fst+e*x.snd
theorem realizes (x:D):Rep (lift x) x:=⟨by simp [lift],
  (((hasDerivAt_id' (0:ℂ)).mul_const x.snd).const_add x.fst).congr_deriv (one_mul _)⟩

def family (G:Frame D) (e:ℂ):Frame ℂ:=
  ⟨fun i k=>lift (G.g i k) e,fun i k=>lift (G.gi i k) e,
   fun m i k=>lift (G.dg m i k) e,fun m i k=>lift (G.dgi m i k) e,
   fun a b i k=>lift (G.dd a b i k) e⟩
theorem family_rep (G:Frame D):Represents (family G) G:=
  ⟨fun _ _=>realizes _,fun _ _=>realizes _,fun _ _ _=>realizes _,
   fun _ _ _=>realizes _,fun _ _ _ _=>realizes _⟩

def up (g:Frame ℂ) (f:Idx→Idx→ℂ) (i k:Idx):ℂ:=S fun l=>f i l*g.gi l k
def norm (g:Frame ℂ) (f:Idx→Idx→ℂ):ℂ:=S fun i=>S fun k=>up g f i k*up g f k i
def vv (g:Frame ℂ) (f:Idx→Idx→ℂ):ℂ:=S fun i=>f 0 i*up g f 0 i
def residual (g:Frame ℂ) (f:Idx→Idx→ℂ):ℂ:=2*fourRic g 0 0+24*g.g 0 0-(4*vv g f+g.g 0 0*norm g f)

theorem applies {G:Frame D} {g:ℂ→Frame ℂ} (rep:Represents g G) (n b:ℂ) (da:Idx→Idx→ℂ)
    {f:ℂ→Idx→Idx→ℂ} (fr:∀i k,Rep (fun e=>f e i k) (F n b da i k)):
    Rep (fun e=>residual (g e) (f e)) (einstein G n b da):=by
  have U (i k:Idx):Rep (fun e=>up (g e) (f e) i k) (raisedF G n b da i k):=
    RS (fun l=>Rmul (fr i l) (rep.gi l k))
  have N:Rep (fun e=>norm (g e) (f e)) (normF G n b da):=
    RS (fun i=>RS (fun k=>Rmul (U i k) (U k i)))
  have M:Rep (fun e=>vv (g e) (f e)) (vvF G n b da):=RS fun i=>Rmul (fr 0 i) (U 0 i)
  exact Rsub (Radd (Rmul (Rconst 2) (rep.ric 0 0)) (Rmul (Rconst 24) (rep.g 0 0)))
    (Radd (Rmul (Rconst 4) M) (Rmul (rep.g 0 0) N))

theorem actual_row {A:Sound} {o:Full.Odd} {g:ℂ→Frame ℂ} (gr:Represents g (Full.metric A o))
    (n b a:ℂ) (p:A.p=3-a) (dd:A.b=4*a) (weight:n^2+b^2=4*a) (da:Idx→Idx→ℂ)
    {f:ℂ→Idx→Idx→ℂ} (fr:∀i k,Rep (fun e=>f e i k) (F n b da i k)):
    HasDerivAt (fun e=>residual (g e) (f e)) (4*row ((3-a)/2) A.s A.q A.h.v A.x.v A.t.v A.u.v) 0:=
  (applies gr n b da fr).2.congr_deriv (Full.complete_vv A o n b a p dd weight da)

theorem local_measurement (A:Sound) (o:Full.Odd) (n b a:ℂ)
    (p:A.p=3-a) (dd:A.b=4*a) (weight:n^2+b^2=4*a) (da:Idx→Idx→ℂ):
    HasDerivAt (fun e=>residual (family (Full.metric A o) e) (fun i k=>lift (F n b da i k) e))
      (4*row ((3-a)/2) A.s A.q A.h.v A.x.v A.t.v A.u.v) 0:=
  actual_row (family_rep _) n b a p dd weight da (fun _ _=>realizes _)

end Measure
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChaosHorizon
