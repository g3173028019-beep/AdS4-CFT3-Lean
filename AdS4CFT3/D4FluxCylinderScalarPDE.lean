import AdS4CFT3.D4FluxEdgeHiggsCancellation

/-! # A non-diagonal ABJM scalar as an actual separated cylinder solution

The covariant kinetic operator on the monopole line is the differential
horizontal Laplacian, not its numerical spectrum as an axiom. Time enters
through the genuine second derivative and the Higgs coefficient through
the previously computed microscopic ABJM potential. In temporal gauge the
three transverse flavors decouple. We identify exactly when the separated
field solves the unit-radius cylinder equation in a common-flavor GNO
background. The result is about the classical linearized oscillator. -/
noncomputable section
namespace AdS4CFT3.D4FluxCylinderScalarPDE
open OneLoop.Frame OneLoop.MatrixModes Complex
open MonopoleHorizontal MonopoleHopf
open D4FluxMagneticLaplacian (angular rough smooth_horizontal_poly eigenvalue geometric_poly up down jmag magnetic)
open D4FluxEdgeHiggsCancellation (mSq oneFlavor common_mass)
open D4FluxRotatingGauss (Gauss)
def phase (ω t:ℝ):ℂ:=Complex.exp ((t:ℂ)*(-I*(ω:ℂ)))
def wave (ω:ℝ) (f:H→ℂ) (t:ℝ) (q:H):ℂ:=phase ω t*f q
def equation (μ:ℝ) (v:ℝ→H→ℂ) (t:ℝ) (q:H):ℂ:=
  deriv (deriv (fun τ=>v τ q)) t+rough (v t) q+((1/4+μ:ℝ):ℂ)*v t q
theorem phase_diff (ω t:ℝ) : HasDerivAt (phase ω) (phase ω t*(-I*(ω:ℂ))) t := by
  unfold phase;simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const (-I*(ω:ℂ))).cexp
theorem time_second (ω:ℝ) (f:H→ℂ) (q:H) (t:ℝ) :
    deriv (deriv (fun τ=>wave ω f τ q)) t= -(ω:ℂ)^2*wave ω f t q := by
  have first:deriv (fun τ=>wave ω f τ q)=fun t=>phase ω t*((-I*(ω:ℂ))*f q):=by
    funext u;change deriv (fun v=>phase ω v*f q) u=_
    rw [((phase_diff ω u).mul_const (f q)).deriv];ring
  rw [first,((phase_diff ω t).mul_const ((-I*(ω:ℂ))*f q)).deriv]
  unfold wave;ring_nf;simp [Complex.I_sq]
theorem rough_scale {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) (c:ℂ) (q:H) :
    rough (fun u=>c*poly w r s u) q=c*rough (poly w r s) q := by
  have dx (i:Fin 3):E i (fun u=>c*poly w r s u)=fun z=>c*E i (poly w r s) z:=
    funext fun z=>MonopoleHorizontal.dscale c (poly_differentiable w r s z) i
  obtain ⟨x,y⟩:=smooth_horizontal_poly w r s
  unfold rough;rw [dx,dx,MonopoleHorizontal.dscale c (x q),MonopoleHorizontal.dscale c (y q)];ring
theorem residual {N:ℕ} (w:Fin N→ℂ) (p:ℤ) (n:ℕ) (μ ω t:ℝ) (q:H) :
    equation μ (wave ω (poly w (up p n) (down p n))) t q=
      ((eigenvalue (jmag p n) (magnetic p)+1/4+μ-ω^2:ℝ):ℂ)*
        wave ω (poly w (up p n) (down p n)) t q := by
  rw [equation,time_second]
  have s:rough (wave ω (poly w (up p n) (down p n)) t) q=
      phase ω t*rough (poly w (up p n) (down p n)) q:=rough_scale .. 
  rw [s,geometric_poly,D4FluxMagneticLaplacian.spin_of,(D4FluxMagneticLaplacian.labels p n).1]
  unfold wave;push_cast;ring
theorem microscopic {N:ℕ} (w:Fin N→ℂ) {k:ℝ} (hk:k≠0) {z b:ℂ} {i i' j j':ℤ} {τ:ℝ}
    (g:Gauss k (oneFlavor z) i i' τ) (h:Gauss k (oneFlavor b) j j' τ) (n:ℕ) (ω t:ℝ) (q:H) :
    let p:=i-j
    equation (mSq k (oneFlavor z) (oneFlavor b)) (wave ω (poly w (up p n) (down p n))) t q=
      (((jmag p n+1/2)^2-ω^2:ℝ):ℂ)*wave ω (poly w (up p n) (down p n)) t q := by
  dsimp only;rw [residual,common_mass hk g h];unfold eigenvalue;push_cast;ring

theorem actual_profile (p:ℤ) (n:ℕ) (m:Fin (D4FluxMagneticLaplacian.total p n+1)) :
    ∃q:S3,poly (weight (D4FluxMagneticLaplacian.total p n) m.val) (up p n) (down p n) q.val≠0 := by
  let l:=D4FluxMagneticLaplacian.total p n
  let r:Fin (l+1):=D4FluxMagneticLaplacian.slot p n
  have d:l-r.val=down p n:=by have e:up p n+down p n=l:=(D4FluxMagneticLaplacian.labels p n).2;change l-up p n=_;omega
  by_contra! e
  have nonzero: Y l (r,m)≠0:=(shell_independent l).ne_zero _
  apply nonzero;ext q
  rw [←physicalY_restrict,←poly_spectator,d];exact e q

theorem positive_frequency {k:ℝ} (hk:k≠0) {z b:ℂ} {i i' j j':ℤ} {τ:ℝ}
    (g:Gauss k (oneFlavor z) i i' τ) (h:Gauss k (oneFlavor b) j j' τ)
    (n:ℕ) (m:Fin (D4FluxMagneticLaplacian.total (i-j) n+1)) (ω:ℝ) (ωpos:0≤ω) :
    let p:=i-j
    let f:=poly (weight (D4FluxMagneticLaplacian.total p n) m.val) (up p n) (down p n)
    (∀t:ℝ,∀q:S3,equation (mSq k (oneFlavor z) (oneFlavor b)) (wave ω f) t q.val=0) ↔ ω=jmag p n+1/2 := by
  dsimp only
  constructor
  · intro eq
    obtain ⟨q,nz⟩:=actual_profile (i-j) n m
    have at0:=eq 0 q
    rw [microscopic _ hk g h, wave,phase] at at0
    simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,mul_eq_zero] at at0
    have z0:=Complex.ofReal_eq_zero.mp (at0.resolve_right nz)
    have pos:0≤jmag (i-j) n:=by unfold jmag;positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp z0) with eq|eq
    · exact eq.symm
    · linarith
  · rintro rfl t q;rw [microscopic _ hk g h,sub_self,Complex.ofReal_zero,zero_mul]

end AdS4CFT3.D4FluxCylinderScalarPDE
#print axioms AdS4CFT3.D4FluxCylinderScalarPDE.positive_frequency
