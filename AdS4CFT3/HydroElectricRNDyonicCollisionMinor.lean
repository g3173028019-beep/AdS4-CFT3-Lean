import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
/-!
# Physical RN sound response descends without an eigenvector branch choice

Near the charged eigenchannel collision the actual two even-channel UV
values and Robin sources have the form A±tB and D±tF, with η=t² a
physical multiple of k²−k*². Eliminating the ingoing amplitudes gives
four single-valued numerators. Their determinant has a **proved** factor
of the common Robin denominator. Thus a finite-B Dirichlet projection
has a single, not double, candidate pole, and needs no choice of t.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
namespace Collision

structure Traces where
  eta : ℂ
  A : ℂ
  B : ℂ
  D : ℂ
  F : ℂ

def src (x:Traces):ℂ:=x.D^2-x.eta*x.F^2
def av (x:Traces):ℂ:=x.A*x.D-x.eta*x.B*x.F
def dif (x:Traces):ℂ:=x.B*x.D-x.A*x.F
def normV (x:Traces):ℂ:=x.A^2-x.eta*x.B^2

theorem resultant (x:Traces):av x^2-x.eta*dif x^2=src x*normV x:=by
  unfold av dif src normV;ring

theorem on_sheets {x:Traces} {t:ℂ} (tt:t^2=x.eta)
    (nz:src x≠0):
    let p:=(x.A+t*x.B)/(x.D+t*x.F)
    let m:=(x.A-t*x.B)/(x.D-t*x.F)
    p=(av x+t*dif x)/src x ∧ m=(av x-t*dif x)/src x:=by
  have E:(x.D+t*x.F)*(x.D-t*x.F)=src x:=by unfold src;rw [←tt];ring
  have d: (x.D+t*x.F)*(x.D-t*x.F)≠0:=E ▸ nz
  dsimp only;unfold av dif;rw [←E,←tt]
  constructor <;> field_simp [left_ne_zero_of_mul d,right_ne_zero_of_mul d] <;> ring

/-- The four entries have a common analytic denominator, not four
independent meromorphic continuation hypotheses. -/
def num (x:Traces) (a K ν C:ℂ):Readout where
  energyMetric:=K/6*(C*dif x+av x)
  energyElectric:=4*K*ν/3*dif x
  densityMetric:=a/(2*ν*K)*src x-(C^2-x.eta)/(8*ν)*dif x
  densityElectric:=av x-C*dif x

theorem represents {x:Traces} {t:ℂ} (tt:t^2=x.eta)
    (nz:src x≠0) (nt:t≠0) {K ν:ℂ} (nk:K≠0) (nv:ν≠0) (a C:ℂ):
    let p:=(x.A+t*x.B)/(x.D+t*x.F)
    let m:=(x.A-t*x.B)/(x.D-t*x.F)
    let R:=response a K ν (C+t) (C-t) p m
    let N:=num x a K ν C
    R.energyMetric=N.energyMetric/src x ∧ R.energyElectric=N.energyElectric/src x ∧
    R.densityMetric=N.densityMetric/src x ∧ R.densityElectric=N.densityElectric/src x:=by
  obtain ⟨u,v⟩:=on_sheets tt nz
  dsimp only at u v ⊢;rw [u,v]
  dsimp [response,num];rw [show C+t-(C-t)=2*t by ring,←tt]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [nt,nz,nv,nk] <;> ring

def minor (x:Traces) (a K:ℂ):ℂ:=K/6*normV x-2*a/3*dif x

theorem common_factor {K ν:ℂ} (hk:K≠0) (hn:ν≠0) (x:Traces) (a C:ℂ):
    let N:=num x a K ν C
    N.energyMetric*N.densityElectric-N.energyElectric*N.densityMetric=src x*minor x a K:=by
  dsimp [num,minor]
  calc
    _ = K/6*(av x^2-x.eta*dif x^2)-2*a/3*dif x*src x:=by field_simp [hk,hn];ring
    _ = _:=by rw [resultant];ring

/-- At the physical exceptional point A=D=η=0, so all four responses
and the reduced minor have vanishing numerators, even though B and F
are generically nonzero. This is stronger than the energy entry alone. -/
theorem centre {x:Traces} (hc:x.eta=0) (ha:x.A=0) (hd:x.D=0)
    (a K ν C:ℂ):
    src x=0 ∧ (num x a K ν C).energyMetric=0 ∧
    (num x a K ν C).energyElectric=0 ∧
    (num x a K ν C).densityMetric=0 ∧ (num x a K ν C).densityElectric=0 ∧
    minor x a K=0:=by simp [src,num,av,dif,normV,minor,hc,ha,hd]

end Collision
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
