import AdS4CFT3.HydroElectricRNDyonicEnergyDiffusivity
/-!
# Coupled leading-order magnetohydrodynamic spectrum of the dyonic CFT

The input is first-order relativistic MHD at fixed external B, not an
exact finite-momentum bulk QNM. The two momentum components must be
retained even when the perturbation varies only along x. In particular
the transverse current in the longitudinal Lorentz force cannot be
set to zero by hand. See Jeong et al., arXiv:2203.02642, §2.
-/
noncomputable section
set_option maxHeartbeats 310000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MHD

/-- Actual susceptibilities on the grand-canonical RN state are inserted separately.
eT and eM are energy derivatives, nT and chi are charge derivatives. -/
structure Data where
  T:ℝ
  μ:ℝ
  n:ℝ
  b:ℝ
  s:ℝ
  sig:ℝ
  eta:ℝ
  eT:ℝ
  eM:ℝ
  nT:ℝ
  chi:ℝ

namespace Data
def w (a:Data):ℝ:=a.s*a.T+a.μ*a.n
def C (a:Data):ℝ:=a.n^2+a.b^2*a.sig^2
def jac (a:Data):ℝ:=a.eT*a.chi-a.eM*a.nT
def de (a:Data) (t m:ℝ):ℝ:=a.eT*t+a.eM*m
def dn (a:Data) (t m:ℝ):ℝ:=a.nT*t+a.chi*m
def dp (a:Data) (t m:ℝ):ℝ:=a.s*t+a.n*m
def grad (a:Data) (t m:ℝ):ℝ:=m-a.μ*t/a.T
def jx (a:Data) (t m x y:ℝ):ℝ:=a.n*x+a.sig*(a.b*y-a.grad t m)
def jy (a:Data) (x y:ℝ):ℝ:=a.n*y-a.sig*a.b*x
def friction (a:Data) (q D:ℝ):ℝ:=q*(a.eta-a.w*D)

/-- Fourier convention exp(ikx−d t), q=k², d=qD; velocity amplitudes are
i k times x,y. These are energy, charge and both Lorentz Ward equations. -/
def system (a:Data) (q D t m x y:ℝ):Prop:=
  D*a.de t m+a.w*x=0 ∧ D*a.dn t m+a.jx t m x y=0 ∧
  a.friction q D*x+a.dp t m-a.b*a.jy x y=0 ∧ a.friction q D*y+a.b*a.jx t m x y=0

def vx (a:Data) (D t m:ℝ):ℝ:= -D*a.de t m/a.w
def vy (a:Data) (D t m:ℝ):ℝ:=
  (a.sig*a.grad t m-D*a.dn t m+a.n*D*a.de t m/a.w)/(a.sig*a.b)
def longitudinal (a:Data) (q D t m:ℝ):ℝ:=
  a.w/a.T*t-D*((a.friction q D+a.C/a.sig)*a.de t m/a.w-a.n*a.dn t m/a.sig)
def transverse (a:Data) (q D t m:ℝ):ℝ:=
  a.friction q D*(a.grad t m-D*a.dn t m/a.sig+a.n*D*a.de t m/(a.w*a.sig))-a.b^2*D*a.dn t m

theorem reconstruct (a:Data) (w0:a.w≠0) (b0:a.b≠0) (s0:a.sig≠0) (T0:a.T≠0) (q D t m:ℝ):
    let x:=a.vx D t m;let y:=a.vy D t m
    D*a.de t m+a.w*x=0 ∧ a.jx t m x y= -D*a.dn t m ∧
      a.friction q D*x+a.dp t m-a.b*a.jy x y=a.longitudinal q D t m ∧
      a.b*(a.friction q D*y+a.b*a.jx t m x y)=a.transverse q D t m:=by
  have J:a.jx t m (a.vx D t m) (a.vy D t m)= -D*a.dn t m:=by
    unfold jx vx vy;field_simp [w0,b0,s0] <;>ring
  dsimp only
  refine ⟨by unfold vx;field_simp [w0] <;>ring,J,?_,?_⟩
  · unfold vx vy jy longitudinal C dp grad;field_simp [w0,b0,s0,T0];unfold w;ring
  · rw [J];unfold transverse vy;field_simp [w0,b0,s0] <;>ring

theorem eliminate (a:Data) (w0:a.w≠0) (b0:a.b≠0) (s0:a.sig≠0) (T0:a.T≠0) (q D t m x y:ℝ):
    a.system q D t m x y ↔
      x=a.vx D t m ∧ y=a.vy D t m ∧ a.longitudinal q D t m=0 ∧ a.transverse q D t m=0:=by
  obtain ⟨en,J,L,Y⟩:=a.reconstruct w0 b0 s0 T0 q D t m
  constructor
  · rintro ⟨e,j,l,z⟩
    have X:x=a.vx D t m:=by
      apply (mul_left_cancel₀ w0);linear_combination (norm:=ring) e-en
    subst x
    have YY:y=a.vy D t m:=by
      apply (mul_left_cancel₀ (mul_ne_zero s0 b0))
      unfold jx at j J;linear_combination (norm:=ring) j-J
    subst y
    exact ⟨rfl,rfl,L.symm.trans l,Y.symm.trans (by rw [z,mul_zero])⟩
  · rintro ⟨rfl,rfl,l,z⟩
    exact ⟨en,by rw [J];ring,L.trans l,(mul_eq_zero.mp (Y.trans z)).resolve_left b0⟩

def det₂ (l t:ℝ→ℝ→ℝ):ℝ:=l 1 0*t 0 1-l 0 1*t 1 0
def determinant (a:Data) (q D:ℝ):ℝ:=det₂ (a.longitudinal q D) (a.transverse q D)
def hasMode (a:Data) (q D:ℝ):Prop:=∃t m x y:ℝ,(t≠0 ∨ m≠0) ∧ a.system q D t m x y

theorem kernel₂ (a b c d:ℝ): (∃x y:ℝ,(x≠0 ∨ y≠0) ∧ a*x+b*y=0 ∧ c*x+d*y=0) ↔a*d-b*c=0:=by
  constructor
  · rintro ⟨x,y,h,L,M⟩
    rcases h with h|h
    · apply (mul_eq_zero.mp (show (a*d-b*c)*x=0 by linear_combination (norm:=ring) d*L-b*M)).resolve_right h
    · apply (mul_eq_zero.mp (show (a*d-b*c)*y=0 by linear_combination (norm:=ring) a*M-c*L)).resolve_right h
  · intro h;by_cases A:a=0
    · by_cases B:b=0
      · subst a;subst b;by_cases D:d=0
        · exact ⟨0,1,Or.inr one_ne_zero,by ring,by simp [D]⟩
        · exact ⟨-d,c,Or.inl (neg_ne_zero.mpr D),by ring,by ring⟩
      · exact ⟨-b,a,Or.inl (neg_ne_zero.mpr B),by ring,by linear_combination (norm:=ring) h⟩
    · exact ⟨-b,a,Or.inr A,by ring,by linear_combination (norm:=ring) h⟩

theorem mode_iff (a:Data) (w0:a.w≠0) (b0:a.b≠0) (s0:a.sig≠0) (T0:a.T≠0) (q D:ℝ):
    a.hasMode q D ↔ a.determinant q D=0:=by
  let l:=a.longitudinal q D;let r:=a.transverse q D
  have L (t m:ℝ):l t m=l 1 0*t+l 0 1*m:=by dsimp only [l,longitudinal,de,dn];ring
  have R (t m:ℝ):r t m=r 1 0*t+r 0 1*m:=by dsimp only [r,transverse,de,dn,grad];ring
  change _↔l 1 0*r 0 1-l 0 1*r 1 0=0
  rw [←kernel₂]
  constructor
  · rintro ⟨t,m,x,y,N,M⟩;obtain ⟨_,_,X,Y⟩:=(a.eliminate w0 b0 s0 T0 ..).mp M
    exact ⟨t,m,N,(L t m).symm.trans X,(R t m).symm.trans Y⟩
  · rintro ⟨t,m,N,X,Y⟩;exact ⟨t,m,_,_,N,(a.eliminate w0 b0 s0 T0 ..).mpr ⟨rfl,rfl,(L t m).trans X,(R t m).trans Y⟩⟩

end Data
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MHD
