import AdS4CFT3.PlanarDyonicEquations
import AdS4CFT3.PlanarKubo
/-! # Dyonic Ohm tensor from the two true infalling polarized electric solutions
The physical source rotates with the current: rotating J alone is not the
conductivity transformation. The boundary metric perturbation has zero source.
A duality rotation is made before eliminating the original boundary electric field. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon
open Complex Filter Set
open scoped Topology
def el(μ f H U E x y:ℂ):Pair:=metricPair f (x*H) (y*H) ⟨μ,-x*E,-y*E,0,-y*U,x*U⟩
lemma electric_flux(μ f H U E x y:ℂ):
    Ex (el μ f H U E x y)=x*E ∧ Ey (el μ f H U E x y)=y*E ∧
    Jx (el μ f H U E x y)=x*(f*U+E-μ*H) ∧ Jy (el μ f H U E x y)=y*(f*U+E-μ*H):=by
  simp only [el,metricPair,Hodge_coeffs,Ex,Ey,Jx,Jy];exact ⟨by ring,by ring,by ring,by ring⟩
def SU{a:ℝ}(ha:0≤a)(ht:a<3)(μ ω:ℝ)(x y:ℂ)(u:ℝ):=el μ (f a u) (DC.grav ha ht μ ω u) (deriv (DC.psi ha ht ω) u)
  (I*ω*DC.psi ha ht ω u) x y
def E0{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ):=I*ω*DC.source ha ht ω
lemma true_polarizations {a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<DC.radius a)(μ:ℝ)(x y:ℂ):
    Tendsto (fun u=>Ex (SU ha ht μ ω x y u)) (𝓝[>] 0) (𝓝 (x*E0 ha ht ω)) ∧
    Tendsto (fun u=>Ey (SU ha ht μ ω x y u)) (𝓝[>] 0) (𝓝 (y*E0 ha ht ω)) ∧
    Tendsto (fun u=>Jx (SU ha ht μ ω x y u)) (𝓝[>] 0) (𝓝 (x*DC.J0 ha ht ω)) ∧
    Tendsto (fun u=>Jy (SU ha ht μ ω x y u)) (𝓝[>] 0) (𝓝 (y*DC.J0 ha ht ω)):=by
  have p:Tendsto (DC.psi ha ht ω) (𝓝[>] 0) (𝓝 (DC.source ha ht ω)):=by
    have h:DC.psi ha ht ω 0=DC.source ha ht ω:=by simp [DC.psi,DC.source,DC.reducedMode]
    rw [←h];exact (DC.psiC ha ht ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have j:=DC.boundary_flux ha ht hw μ;have e:=p.const_mul (I*ω)
  exact ⟨(e.const_mul x).congr (fun u=>(electric_flux ..).1.symm),(e.const_mul y).congr (fun u=>(electric_flux ..).2.1.symm),
    (j.const_mul x).congr (fun u=>(electric_flux ..).2.2.1.symm),(j.const_mul y).congr (fun u=>(electric_flux ..).2.2.2.symm)⟩
def de(c s S:ℂ):=c^2+s^2*S^2
def xx(c s S:ℂ):=S/de c s S
def xy(c s S:ℂ):=c*s*(S^2-1)/de c s S
def rx(c s S x y:ℂ):=c*x-s*S*y
def ry(c s S x y:ℂ):=c*y+s*S*x
def jx(c s S x y:ℂ):=c*S*x-s*y
def jy(c s S x y:ℂ):=c*S*y+s*x
theorem constitutive{c s:ℂ}(cs:c^2+s^2=1){S:ℂ}(nz:de c s S≠0)(x y:ℂ):
    jx c s S x y=xx c s S*rx c s S x y+xy c s S*ry c s S x y ∧
    jy c s S x y= -xy c s S*rx c s S x y+xx c s S*ry c s S x y:=by
  constructor <;> simp only [jx,jy,xx,xy,rx,ry] <;> field_simp [nz] <;> unfold de
  · linear_combination (norm:=ring) (c*S*x-s*S^2*y)*cs
  · linear_combination (norm:=ring) (c*S*y+s*S^2*x)*cs
theorem sources_surjective {c s S:ℂ}(nz:de c s S≠0)(X Y:ℂ):
    ∃x y:ℂ,rx c s S x y=X ∧ ry c s S x y=Y:=by
  refine ⟨(c*X+s*S*Y)/de c s S,(c*Y-s*S*X)/de c s S,?_,?_⟩ <;>
    simp only [rx,ry] <;> field_simp [nz] <;> unfold de <;> ring
lemma rotate_electric(μ f H U E c s x y:ℂ):
    let p:=rotate c s (el μ f H U E x y)
    Ex p=c*(x*E)-s*(y*(f*U+E-μ*H)) ∧ Ey p=c*(y*E)+s*(x*(f*U+E-μ*H)) ∧
    Jx p=c*(x*(f*U+E-μ*H))-s*(y*E) ∧ Jy p=c*(y*(f*U+E-μ*H))+s*(x*E):=by
  obtain ⟨_,_,a,b,d,e⟩:=boundary_rotation c s (el μ f H U E x y)
  obtain ⟨e0,e1,j0,j1⟩:=electric_flux μ f H U E x y
  exact ⟨by simpa only [e0,e1,j0,j1] using a,by simpa only [e0,e1,j0,j1] using b,
    by simpa only [e0,e1,j0,j1] using d,by simpa only [e0,e1,j0,j1] using e⟩
end AdS4CFT3.Planar.Dyon
