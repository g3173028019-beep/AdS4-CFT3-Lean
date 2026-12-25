import AdS4CFT3.PlanarDyonicWave
import AdS4CFT3.PlanarDyonicDC
/-! # Dyonic transport: the complete radial-to-boundary statement
The *same* normalized wave satisfies all bulk Maxwell/Bianchi equations and
realizes any boundary electric source. Its boundary current obeys the tensor
law used in the drift and dissipative limits. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon
open Complex Filter Set
open scoped Topology
def sample(u:ℝ)(i:I4):ℝ:=if i=1 then u else 0
def retarded{a:ℝ}(ha:0≤a)(ht:a<3)(c s:ℂ)(μ ω:ℝ)(x y:ℂ):Field:=
  transformed c s (waves (harmonic ω) (data ha ht μ ω) (x/E0 ha ht ω) (y/E0 ha ht ω))
lemma sample_fields {a:ℝ}(ha:0≤a)(ht:a<3)(c s:ℂ)(μ ω:ℝ)(x y:ℂ)(u:ℝ):
    let p:=retarded ha ht c s μ ω x y (sample u)
    let q:=grounded ha ht c s μ ω x y u
    Ex p=Ex q ∧ Ey p=Ey q ∧ Jx p=Jx q ∧ Jy p=Jy q:=by
  simp only [retarded,transformed,tangent_wave,grounded,SU]
  have h0:sample u 0=0:=rfl
  have h1:sample u 1=u:=rfl
  rw [h0,h1];simp only [harmonic,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]
  exact (exact_boundary ..).1
theorem on_shell_Kubo {a μ ω:ℝ}(ha:0≤a)(ht:a<3)(mass:μ^2=4*a)(hw:abs ω<DC.radius a)(nw:ω≠0){c s:ℂ}(cs:c^2+s^2=1)
    (dn:de c s (opt ha ht ω)≠0)(X0 Y0:ℂ):
    ∃x y:ℂ,let P:=retarded ha ht c s μ ω x y
            let S:=opt ha ht ω
            (∀p:X,p 1∈Ioo (0:ℝ) 1→∀i,Max P p i=0 ∧ Bianchi P p i=0) ∧
            Tendsto (fun u=>Ex (P (sample u))) (𝓝[>] 0) (𝓝 X0) ∧
            Tendsto (fun u=>Ey (P (sample u))) (𝓝[>] 0) (𝓝 Y0) ∧
            Tendsto (fun u=>Jx (P (sample u))) (𝓝[>] 0) (𝓝 (xx c s S*X0+xy c s S*Y0)) ∧
            Tendsto (fun u=>Jy (P (sample u))) (𝓝[>] 0) (𝓝 (-xy c s S*X0+xx c s S*Y0)):=by
  obtain ⟨x,y,ex,ey,jx,jy⟩:=Kubo_tensor ha ht hw nw μ cs dn X0 Y0
  let e:=sample_fields ha ht c s μ ω x y
  exact ⟨x,y,fun p hp=>(dyon_field ha ht mass hw nw hp cs (x/E0 ha ht ω) (y/E0 ha ht ω)).1,
    ex.congr (fun u=>(e u).1.symm),ey.congr (fun u=>(e u).2.1.symm),jx.congr (fun u=>(e u).2.2.1.symm),jy.congr (fun u=>(e u).2.2.2.symm)⟩
theorem accessible {a:ℝ}(ha:0<a)(ht:a<3){c s:ℂ}(cs:c^2+s^2=1)(sn:s≠0):
    ∀ᶠ ω:ℝ in 𝓝[≠] 0, abs ω<DC.radius a ∧ ω≠0 ∧ de c s (opt ha.le ht ω)≠0:=by
  have d:=((continuous_abs.continuousAt (x:=(0:ℝ))).tendsto).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  rw [abs_zero] at d
  filter_upwards [d.eventually_lt_const (DC.radius_pos ha.le ht),regular_inputs ha ht cs sn] with w r h
  exact ⟨r,by exact_mod_cast h.1,h.2.2⟩
end AdS4CFT3.Planar.Dyon
