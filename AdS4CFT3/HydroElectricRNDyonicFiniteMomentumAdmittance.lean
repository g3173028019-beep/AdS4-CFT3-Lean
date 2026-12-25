import AdS4CFT3.HydroElectricRNDyonicPolarEnergyGraph
/-!
# The dyonic longitudinal, transverse and Hall admittances at finite k

Relative to the momentum along x, a pure-electric parity-invariant
brane has independent longitudinal L and transverse U electric
response functions. For physical E_i=−F_vi, its induction components
are (E_y,−E_x). This converts the general UV source/flux graph into
the explicit common denominator c²+s²LU. The metric-energy block is
retained; dropping it before the duality rotation changes the
finite-density energy observable. These are pointwise relations of
linear response, conditional on input values L,U,V,W,S.
-/
noncomputable section
set_option maxHeartbeats 340000
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality
namespace FiniteK
open EnergyGraph

def parity (L U v w S:ℂ):Block:=⟨⟨0,-L,U,0⟩,![v,0],0,-w,S⟩
def magneticSource (Ex Ey:ℂ):V:=![Ey,-Ex]
def den (L U c s:ℂ):ℂ:=c^2+s^2*L*U
def hall (L U c s:ℂ):ℂ:=c*s*(1-L*U)/den L U c s

theorem determinant (L U v w S c s:ℂ):
    det (P (parity L U v w S) c s)=den L U c s:=by unfold parity P det den;ring

theorem source_mix (L U v w S c s Ex Ey h:ℂ):
    let y:=originalSource (parity L U v w S) c s (magneticSource Ex Ey) h
    y 0=(c*(Ey+s*h*v)+s*L*Ex)/den L U c s ∧
    y 1=(s*U*(Ey+s*h*v)-c*Ex)/den L U c s:=by
  dsimp only;unfold originalSource solve;rw [determinant]
  norm_num [P,parity,magneticSource];constructor <;>ring

theorem conductivity (L U v w S c s Ex Ey h:ℂ) (unit:c^2+s^2=1) (nz:den L U c s≠0) (j:V) (e:ℂ):
    graph (parity L U v w S) c s (magneticSource Ex Ey) h j e ↔
      j 0=L/den L U c s*Ex+hall L U c s*Ey+c*v/den L U c s*h ∧
      j 1=U/den L U c s*Ey-hall L U c s*Ex+s*U*v/den L U c s*h ∧
      e=c*w/den L U c s*Ex-s*w*U/den L U c s*Ey+(S-s^2*w*U*v/den L U c s)*h:=by
  let a:=parity L U v w S;let x:=originalSource a c s (magneticSource Ex Ey) h
  have p:det (P a c s)≠0:=(determinant L U v w S c s).trans_ne nz
  have ⟨X,Y⟩:=source_mix L U v w S c s Ex Ey h
  change x 0=(c*(Ey+s*h*v)+s*L*Ex)/den L U c s at X
  change x 1=(s*U*(Ey+s*h*v)-c*Ex)/den L U c s at Y
  have J0:act (R a c s) x 0+c*h*a.mix 0=
      L/den L U c s*Ex+hall L U c s*Ey+c*v/den L U c s*h:=by
    have raw:act (R a c s) x 0+c*h*a.mix 0=s*x 0-c*L*x 1+c*h*v:=by simp [act,R,a,parity];ring
    rw [raw,X,Y];unfold hall;field_simp [nz];try unfold den
    linear_combination (norm:=ring) (L*Ex+c*h*v)*unit
  have J1:act (R a c s) x 1+c*h*a.mix 1=
      U/den L U c s*Ey-hall L U c s*Ex+s*U*v/den L U c s*h:=by
    have raw:act (R a c s) x 1+c*h*a.mix 1=c*U*x 0+s*x 1:=by simp [act,R,a,parity] <;>ring
    rw [raw,X,Y];unfold hall;field_simp [nz];try unfold den
    linear_combination (norm:=ring) (U*Ey+s*U*v*h)*unit
  have energy:T a x h=c*w/den L U c s*Ex-s*w*U/den L U c s*Ey+
      (S-s^2*w*U*v/den L U c s)*h:=by
    change 0*x 0+(-w)*x 1+S*h=_;rw [Y];ring
  have g:=constitutive_graph a c s p (magneticSource Ex Ey) h j e
  dsimp only at g
  change graph a c s (magneticSource Ex Ey) h j e ↔ _
  rw [g]
  constructor
  · rintro ⟨f,g⟩;exact ⟨(congrFun f 0).trans J0,(congrFun f 1).trans J1,g.trans energy⟩
  · rintro ⟨f,g,q⟩;refine ⟨?_,q.trans energy.symm⟩
    funext i;fin_cases i
    · exact f.trans J0.symm
    · exact g.trans J1.symm

/-- Positive-real *unrotated* scalar eigen-admittances prohibit an
additional zero of the laboratory source denominator at that frequency.
This is pointwise; positivity on an entire complex domain is not assumed. -/
theorem passive_no_extra {L U:ℂ} (lp:0<L.re) (up:0<U.re) {c s:ℝ} (unit:c^2+s^2=1):
    den L U c s≠0:=by
  have nz:L≠0:=fun h=>by rw [h] at lp;exact (not_lt_of_ge le_rfl) lp
  by_cases S:s=0
  · have cp:c≠0:=by intro e;rw [e,S] at unit;norm_num at unit
    simpa [den,S] using (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr cp))
  · intro D;have sr:=Complex.ofReal_ne_zero.mpr S
    have E:U= -((c^2/s^2:ℝ):ℂ)*L⁻¹:=by
      unfold den at D;push_cast;field_simp [sr,nz] at D ⊢
      linear_combination (norm:=ring) D
    have v:=congrArg Complex.re E
    simp only [Complex.neg_re,Complex.neg_im,neg_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.inv_re] at v
    have k:0≤c^2/s^2:=by positivity
    have norm:0≤Complex.normSq L:=Complex.normSq_nonneg L
    have r:0≤L.re/Complex.normSq L:=div_nonneg lp.le norm
    nlinarith only [v,up,mul_nonneg k r]

theorem self_dual (L U:ℂ) (self:L*U=1) (c s:ℂ) (unit:c^2+s^2=1):
    den L U c s=1 ∧ hall L U c s=0:=by
  have D:den L U c s=1:=by unfold den;rw [mul_assoc,self,mul_one,unit]
  exact ⟨D,by simp [hall,self]⟩

end FiniteK
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality
