import AdS4CFT3.PlanarDyonicOhm
/-! # Boundary inverse problem for the dyonic conductivity tensor
For every prescribed pair of boundary sources we exhibit real-frequency EF
polarizations whose rotated canonical fluxes give both entries of Ohm's law. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon
open Complex Filter Set
open scoped Topology
def grounded{a:ℝ}(ha:0≤a)(ht:a<3)(c s:ℂ)(μ ω:ℝ)(x y:ℂ)(u:ℝ):Pair:=
  rotate c s (SU ha ht μ ω (x/E0 ha ht ω) (y/E0 ha ht ω) u)
lemma incoming {a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<DC.radius a)(nw:ω≠0):
    E0 ha ht ω≠0 ∧ DC.J0 ha ht ω=DC.optical ha ht 1 ω*E0 ha ht ω:=by
  have ec:E0 ha ht ω≠0:=mul_ne_zero (mul_ne_zero I_ne_zero (by exact_mod_cast nw)) (DC.boundary_nonzero ha ht hw)
  have k:=DC.kubo_value (g:=1) ha ht hw nw
  simp only [Complex.ofReal_one,one_pow,inv_one,one_mul] at k
  exact ⟨ec,(div_eq_iff ec).1 k⟩
theorem rotated_limits {a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<DC.radius a)(nw:ω≠0)(μ:ℝ)(c s x y:ℂ):
    let P:=grounded ha ht c s μ ω x y
    let S:=DC.optical ha ht 1 ω
    Tendsto (fun u=>Ex (P u)) (𝓝[>] 0) (𝓝 (rx c s S x y)) ∧
    Tendsto (fun u=>Ey (P u)) (𝓝[>] 0) (𝓝 (ry c s S x y)) ∧
    Tendsto (fun u=>Jx (P u)) (𝓝[>] 0) (𝓝 (jx c s S x y)) ∧
    Tendsto (fun u=>Jy (P u)) (𝓝[>] 0) (𝓝 (jy c s S x y)):=by
  dsimp only
  obtain ⟨ne,j⟩:=incoming ha ht hw nw
  obtain ⟨ex,ey,jx0,jy0⟩:=true_polarizations ha ht hw μ (x/E0 ha ht ω) (y/E0 ha ht ω)
  rw [div_mul_cancel₀ x ne] at ex
  rw [div_mul_cancel₀ y ne] at ey
  rw [j,show x/E0 ha ht ω*(DC.optical ha ht 1 ω*E0 ha ht ω)=DC.optical ha ht 1 ω*x by field_simp [ne] <;> ring] at jx0
  rw [j,show y/E0 ha ht ω*(DC.optical ha ht 1 ω*E0 ha ht ω)=DC.optical ha ht 1 ω*y by field_simp [ne] <;> ring] at jy0
  let e := fun u:ℝ => boundary_rotation c s (SU ha ht μ ω (x/E0 ha ht ω) (y/E0 ha ht ω) u)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show rx c s (DC.optical ha ht 1 ω) x y=c*x-s*((DC.optical ha ht 1 ω)*y) by unfold rx;ring]
    exact ((ex.const_mul c).sub (jy0.const_mul s)).congr (fun u=>(e u).2.2.1.symm)
  · rw [show ry c s (DC.optical ha ht 1 ω) x y=c*y+s*((DC.optical ha ht 1 ω)*x) by unfold ry;ring]
    exact ((ey.const_mul c).add (jx0.const_mul s)).congr (fun u=>(e u).2.2.2.1.symm)
  · rw [show jx c s (DC.optical ha ht 1 ω) x y=c*((DC.optical ha ht 1 ω)*x)-s*y by unfold jx;ring]
    exact ((jx0.const_mul c).sub (ey.const_mul s)).congr (fun u=>(e u).2.2.2.2.1.symm)
  · rw [show jy c s (DC.optical ha ht 1 ω) x y=c*((DC.optical ha ht 1 ω)*y)+s*x by unfold jy;ring]
    exact ((jy0.const_mul c).add (ex.const_mul s)).congr (fun u=>(e u).2.2.2.2.2.symm)
theorem Kubo_tensor {a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<DC.radius a)(nw:ω≠0)(μ:ℝ){c s:ℂ}
    (cs:c^2+s^2=1)(d:de c s (DC.optical ha ht 1 ω)≠0)(X Y:ℂ):
    ∃x y:ℂ, let P:=grounded ha ht c s μ ω x y
             let S:=DC.optical ha ht 1 ω
             Tendsto (fun u=>Ex (P u)) (𝓝[>] 0) (𝓝 X) ∧ Tendsto (fun u=>Ey (P u)) (𝓝[>] 0) (𝓝 Y) ∧
             Tendsto (fun u=>Jx (P u)) (𝓝[>] 0) (𝓝 (xx c s S*X+xy c s S*Y)) ∧
             Tendsto (fun u=>Jy (P u)) (𝓝[>] 0) (𝓝 (-xy c s S*X+xx c s S*Y)):=by
  obtain ⟨x,y,ex,ey⟩:=sources_surjective d X Y
  refine ⟨x,y,?_⟩
  obtain ⟨jx,jy⟩:=constitutive cs d x y
  simpa only [jx,jy,ex,ey] using rotated_limits ha ht hw nw μ c s x y
end AdS4CFT3.Planar.Dyon
