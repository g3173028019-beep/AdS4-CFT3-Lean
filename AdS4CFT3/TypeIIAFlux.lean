import AdS4CFT3.D4WZ
/-! Independent ten-dimensional magnetic RR flux check and wrapped
D6 baryon vertex, in string units. Ordered Lorentzian AdS₄ followed
by complex-oriented CP³ gives star(vol₄) negative; choose negative
oriented electric F₄, as in the positive M2 Page convention. WZ
tadpole N is the classical zero-invariant-flux result, without
curvature Page shifts or the energies of attached strings. -/
noncomputable section
namespace AdS4CFT3.TypeIIAFlux
open Gravity TypeIIAScales ToricVolume
open scoped BigOperators
abbrev Axis:=Fin 4⊕Fin 6
def g4 (r:ℝ) (i:Fin 4):ℝ:=if i=1 then -(r/2)^2 else (r/2)^2
def metric (r:ℝ):Matrix Axis Axis ℝ:=Matrix.diagonal (Sum.elim (g4 r) (fun _=>r^2))
theorem ext_det (r:ℝ):(∏i:Fin 4,g4 r i)= -(r/2)^8:=by simp [Fin.prod_univ_four,g4];ring
theorem determinant (r:ℝ):(metric r).det= -((r/2)^8*r^12):=by
  rw [metric,Matrix.det_diagonal,Fintype.prod_sum_type];simp only [Sum.elim_inl,Sum.elim_inr,ext_det,Finset.prod_const,Finset.card_univ,Fintype.card_fin];ring
theorem root_det {r:ℝ} (hr:0<r):Real.sqrt |(metric r).det|=(r/2)^4*r^6:=by
  rw [determinant,abs_neg,abs_of_nonneg (by positivity),show (r/2)^8*r^12=((r/2)^4*r^6)^2 by ring,Real.sqrt_sq (by positivity)]
/-- Coefficient of the complement of the oriented electric volume
basis component: sqrt(|det g|) times the four inverse metric entries. -/
def starCoeff (r f:ℝ):ℝ:=Real.sqrt |(metric r).det| * (∏i:Fin 4,(g4 r i)⁻¹)*f
theorem oriented_star {r:ℝ} (h:0<r) (f:ℝ):starCoeff r f= -16*r^2*f:=by
  rw [starCoeff,root_det h,Finset.prod_inv_distrib,ext_det];field_simp [h.ne'];ring
def radius {k N:ℕ} (v:Data k N):ℝ:=v.R/v.ls
/-- −(6/R) times the fourth power of the AdS radius R/2 in Planck units. -/
def electric {k N:ℕ} (v:Data k N):ℝ:= -(6/v.R)*(v.R/2)^4/v.lp^3
theorem electric_value {k N:ℕ} [NeZero k] (v:Data k N):electric v= -(3/8:ℝ)*k*(radius v)^2:=by
  have r:v.R=v.gs*v.ls*k:=(div_eq_iff (by exact_mod_cast NeZero.ne k)).mp v.kk
  rw [electric,v.planck,r,radius,r];field_simp [v.gs_pos.ne',v.ls_pos.ne',show (k:ℝ)≠0 by exact_mod_cast NeZero.ne k] <;> ring
def magnetic {k N:ℕ} (v:Data k N):ℝ:=starCoeff (radius v) (electric v)
theorem magnetic_value {k N:ℕ} [NeZero k] (v:Data k N):magnetic v=6*k*(radius v)^4:=by
  rw [magnetic,oriented_star (r:=radius v) (div_pos v.R_pos v.ls_pos),electric_value];ring
def fluxPeriod {k N:ℕ} (v:Data k N):ℝ:=magnetic v*cp3/(2*Real.pi)^5
theorem D2_flux {k N:ℕ} [NeZero k] (v:Data k N):fluxPeriod v=N:=by
  rw [fluxPeriod,magnetic_value,volume_three,radius,curvature_units]
  field_simp [Real.pi_ne_zero,show (k:ℝ)≠0 by exact_mod_cast NeZero.ne k] <;> ring
def bareD6 {k N:ℕ} (v:Data k N):ℝ:=(radius v)^7*cp3/(2*(2*Real.pi)^6*v.gs)
theorem baryon_vertex {k N:ℕ} [NeZero k] (v:Data k N):fluxPeriod v=N ∧
    bareD6 v=(N:ℝ)*Real.sqrt (2*(N:ℝ)/k)/6:=by
  refine ⟨D2_flux v,?_⟩
  have hk:(k:ℝ)≠0:=by exact_mod_cast NeZero.ne k
  have r:v.R=v.gs*v.ls*k:=(div_eq_iff hk).mp v.kk
  have g:radius v/v.gs=k:=by rw [radius,r];field_simp [v.ls_pos.ne',v.gs_pos.ne']
  have R2:(radius v)^2=4*Real.pi*Real.sqrt (2*(N:ℝ)/k):=string_radius v
  have R4:(radius v)^4=32*Real.pi^2*N/k:=curvature_units v
  rw [bareD6,volume_three,show (radius v)^7=(radius v)^2*(radius v)^4*radius v by ring,R2,R4]
  field_simp [hk,Real.pi_ne_zero,v.gs_pos.ne'] at g ⊢;linear_combination (128*N*Real.sqrt (2*(N:ℝ)/k))*g
end AdS4CFT3.TypeIIAFlux
#print axioms AdS4CFT3.TypeIIAFlux.oriented_star
#print axioms AdS4CFT3.TypeIIAFlux.D2_flux
#print axioms AdS4CFT3.TypeIIAFlux.baryon_vertex
