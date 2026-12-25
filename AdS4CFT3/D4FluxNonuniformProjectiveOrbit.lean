import AdS4CFT3.D4FluxNonuniformFlavorSymplectic

/-! # The common phase is exactly the null direction of the split-monopole form

For unequal positive right fluxes and positive level the symplectic
orbit of normalized b∈ℂ² has a two-real-dimensional horizontal plane.
We identify the precise vertical kernel, rather than treating four
oscillator coordinates as unconstrained degrees of freedom. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonuniformProjectiveOrbit
open Complex
open D4FluxNonuniformFlavorSymplectic (Spin area partner herm)
def unit (b:Spin):Prop:=herm b b=1
def tangent (b u:Spin):Prop:=(herm b u).re=0
def vertical (b u:Spin):Prop:=∃t:ℝ,∀i,u i=I*(t:ℂ)*b i
theorem orthogonal (b:Spin):herm b (partner b)=0:=by simp [herm,partner];ring
theorem reversed (b u:Spin):herm u b=star (herm b u):=by simp [herm];ring
theorem partners {b:Spin} (n:unit b):unit (partner b):=by
  unfold unit at *;rw [D4FluxNonuniformFlavorSymplectic.conjugate_spin,n,star_one]
theorem resolution {b:Spin} (n:unit b) (u:Spin) (i:Fin 2):
    b i*herm b u+partner b i*herm (partner b) u=u i := by
  have N:=n;unfold unit herm at N;simp only [Complex.star_def] at N
  fin_cases i
  · change b 0*herm b u+(-star (b 1))*herm (partner b) u=u 0
    simp [herm,partner];linear_combination u 0*N
  · change b 1*herm b u+star (b 0)*herm (partner b) u=u 1
    simp [herm,partner];linear_combination u 1*N
theorem hscale (b u:Spin) (t:ℂ):herm b (fun i=>t*u i)=t*herm b u:=by unfold herm;ring
theorem vscale (b u:Spin) (t:ℂ):herm (fun i=>t*u i) b=star t*herm u b:=by simp [herm];ring
theorem phase_tangent {b:Spin} (n:unit b) {u:Spin} (v:vertical b u):tangent b u:=by
  obtain ⟨t,e⟩:=v;rw [show u=(fun i=>I*(t:ℂ)*b i) from funext e,tangent,hscale,n];simp
theorem horizontal_tests (b:Spin):tangent b (partner b) ∧ tangent b (fun i=>I*partner b i) := by
  simp [tangent,hscale,orthogonal]
theorem null_iff {b u:Spin} (n:unit b) (t:tangent b u) {scale:ℝ} (ne:scale≠0):
    (∀v:Spin,tangent b v→scale*area u v=0) ↔ vertical b u := by
  constructor
  · intro Z
    obtain ⟨A,B⟩:=horizontal_tests b
    have z₁:area u (partner b)=0:=(mul_eq_zero.mp (Z _ A)).resolve_left ne
    have z₂:area u (fun i=>I*partner b i)=0:=(mul_eq_zero.mp (Z _ B)).resolve_left ne
    have eq:herm u (partner b)=0:=by
      unfold area at z₁ z₂;rw [hscale] at z₂
      apply Complex.ext <;>simp [Complex.mul_im] at * <;>linarith
    have opposite:herm (partner b) u=0:=by rw [reversed u (partner b),eq,star_zero]
    refine ⟨(herm b u).im,fun i=>?_⟩
    have im:(herm b u)=I*((herm b u).im:ℂ):=by apply Complex.ext <;>simp [tangent,Complex.mul_re,Complex.mul_im] at * <;>assumption
    have r:=resolution n u i;rw [opposite,mul_zero,add_zero] at r;calc u i=b i*herm b u:=r.symm
         _=(I*((herm b u).im:ℂ))*b i:=(congrArg (b i*·) im).trans (mul_comm ..)
  · rintro ⟨T,E⟩ v hv
    rw [show u=(fun i=>I*(T:ℂ)*b i) from funext E,area,vscale]
    unfold tangent at hv;simp [Complex.star_def,Complex.mul_im,hv]
end AdS4CFT3.D4FluxNonuniformProjectiveOrbit
#print axioms AdS4CFT3.D4FluxNonuniformProjectiveOrbit.null_iff
