import AdS4CFT3.D4VacuumCFTSphereFrequency

/-! # Gauss' law for a rotating diagonal ABJM monopole background

On the unit S² take the usual positive half-BPS orientation,
φᵢ(t)=exp(it/2)xᵢ/√(4π). Its real matter density is computed from the
actual time derivative, not identified with the eigenvalue radius by fiat.
With Fθφ=(s/2)sinθ and levels (k,−k), the two Cartan Gauss equations
are equivalent to |xᵢ|²=k sᵢ and identical left/right integer flux. This
specifies the usual integral GNO branch only; no fractional global-form
sector or arbitrary QFT functional measure is being presumed.
See Berenstein–Park, arXiv:0906.3817, (6.4)–(6.9). -/
noncomputable section
namespace AdS4CFT3.D4FluxRotatingGauss
open Complex Real
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (radius)
open D4VacuumCFTSphereFrequency (scale area sphereFactor)
def clock (t:ℝ):ℂ:=Complex.exp ((t:ℂ)*(I/2))
def field (x:V) (t:ℝ):V:=fun a=>clock t*scale sphereFactor x a
def momentum (y:V):V:=fun a=>(I/2)*y a
def current (y dy:V):ℝ:=∑a,2*(star (y a)*dy a).im
theorem clock_derivative (t:ℝ) : HasDerivAt clock (clock t*(I/2)) t := by
  unfold clock
  simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const (I/2)).cexp
theorem actual_velocity (x:V) (t:ℝ) (a:Fin 4) :
    HasDerivAt (fun u=>field x u a) (momentum (field x t) a) t := by
  have e:=(clock_derivative t).mul_const (scale sphereFactor x a)
  convert e using 1 <;> first | rfl | (unfold momentum field;ring)
theorem norm_clock (t:ℝ):normSq (clock t)=1 := by
  rw [Complex.normSq_eq_norm_sq,clock,Complex.norm_exp]
  simp [Complex.mul_re,div_eq_mul_inv]
theorem matter_current (y:V) : current y (momentum y)=radius y := by
  unfold current radius
  apply Finset.sum_congr rfl;intro a _
  have e:star (y a)*momentum y a=(normSq (y a):ℂ)*(I/2):=by
    rw [D4CollectiveHiggsGram.star_norm];unfold momentum;ring
  rw [e];simp [Complex.mul_im,div_eq_mul_inv];ring
theorem physical_current (x:V) (t:ℝ) : current (field x t) (momentum (field x t))=radius x/area := by
  rw [matter_current]
  change radius (fun a=>clock t*scale sphereFactor x a)=_
  rw [D4CollectiveHiggsGram.homogeneous_radius,norm_clock,one_mul,
    D4VacuumCFTSphereFrequency.radius_scale,D4VacuumCFTSphereFrequency.normalization];ring
def magneticDensity (k:ℝ) (s:ℤ):ℝ:=(k/(2*π))*((s:ℝ)/2)
theorem magnetic (k:ℝ) (s:ℤ) : magneticDensity k s=k*(s:ℝ)/area := by
  unfold magneticDensity area;field_simp [Real.pi_ne_zero];ring
def Gauss (k:ℝ) (x:V) (sL sR:ℤ) (t:ℝ) : Prop:=
  magneticDensity k sL=current (field x t) (momentum (field x t)) ∧
  magneticDensity (-k) sR= -current (field x t) (momentum (field x t))
theorem bridge {k:ℝ} (nz:k≠0) (x:V) (sL sR:ℤ) (t:ℝ) :
    Gauss k x sL sR t ↔ radius x=k*(sL:ℝ) ∧ sL=sR := by
  have az:area≠0:=ne_of_gt D4VacuumCFTSphereFrequency.area_pos
  simp only [Gauss,magnetic,physical_current,neg_mul,neg_div,neg_inj]
  constructor
  · rintro ⟨l,r⟩
    have h:k*(sL:ℝ)=radius x:=(div_left_inj₀ az).mp l
    have f:k*(sR:ℝ)=radius x:=(div_left_inj₀ az).mp r
    refine ⟨h.symm,?_⟩
    exact_mod_cast mul_left_cancel₀ nz (h.trans f.symm)
  · rintro ⟨h,rfl⟩;rw [h];exact ⟨rfl,rfl⟩
theorem nonnegative_flux {k:ℝ} (pos:0<k) {x:V} {sL sR:ℤ} {t:ℝ} (h:Gauss k x sL sR t) : 0≤sL ∧ 0≤sR := by
  obtain ⟨e,rfl⟩:=(bridge pos.ne' ..).mp h
  have g:0≤k*(sL:ℝ):=e ▸ D4CollectiveHiggsGram.radius_nonnegative x
  have m:0≤(sL:ℝ):=nonneg_of_mul_nonneg_right g pos
  have z:0≤sL:=by exact_mod_cast m
  exact ⟨z,z⟩
theorem empty_iff {k:ℝ} (nz:k≠0) {x:V} {sL sR:ℤ} {t:ℝ} (h:Gauss k x sL sR t) : x=0 ↔ sL=0 := by
  obtain ⟨e,_⟩:=(bridge nz ..).mp h
  rw [←D4CollectiveHiggsGram.radius_zero,e,mul_eq_zero]
  simp [nz]

end AdS4CFT3.D4FluxRotatingGauss
#print axioms AdS4CFT3.D4FluxRotatingGauss.bridge
#print axioms AdS4CFT3.D4FluxRotatingGauss.actual_velocity
