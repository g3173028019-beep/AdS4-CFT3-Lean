import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantCoefficients
/-!
# Independent coefficient reduction of the published EJL coupled equations

Compare the evaluated invariant system against EJL arXiv:1005.4075
appendix A equations (A.3)–(A.9), after changing the paper's
radius r to inverse radius x=1/r. The potentially singular
radial powers are removed exactly using
p=f'_x/x² and g=(f−1)/x³. This is an independent coefficient
check against the published coupled physical invariant equations,
not merely the two eigenmode definitions.
-/
noncomputable section
open Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

-- Polynomial factors of the RN blackening function.
def ejlP (a x:ℝ):ℝ:= -3*(1+a)+4*a*x
def ejlG (a x:ℝ):ℝ:= -(1+a)+a*x

lemma ejl_p_factor (a x:ℝ):fp a x=x^2*ejlP a x:=by
  unfold fp ejlP;ring
lemma ejl_g_factor (a x:ℝ):f a x-1=x^3*ejlG a x:=by
  unfold f ejlG;ring

lemma ejl_h_factor {a K x:ℝ} (x0:x≠0):
    invariantDen a K x=K-fp a x/x:=by
  unfold invariantDen c0 fp
  field_simp [x0];ring

/-- C₂(r)/x² of (A.6), written directly after r=1/x. -/
def ejlC2Normalized (a K x:ℝ):ℝ:=
  (-K*fp a x+10*f a x*fp a x/x^2+24*f a x*(1-f a x)/x^3+K^2*x)/
    invariantDen a K x

/-- C₄(r)/x² of (A.8). -/
def ejlC4Normalized (a K x:ℝ):ℝ:=
  -4*(-10*f a x*fp a x/x^2+(fp a x)^2/x+
    24*f a x*(f a x-1)/x^3-K^2*x)/(invariantDen a K x)^2

theorem ejlC2_exact {a K x:ℝ} (x0:x≠0) (H:invariantDen a K x≠0):
    ejlC2Normalized a K x= -invariantDen a K x*invariantBeta a K x-fp a x:=by
  unfold ejlC2Normalized invariantBeta
  rw [ejl_p_factor a x,show 1-f a x= -(x^3*ejlG a x) by rw [←ejl_g_factor];ring]
  field_simp [x0,H]
  unfold invariantDen c0 ejlP ejlG
  ring

theorem ejlC4_exact {a K x:ℝ} (x0:x≠0) (H:invariantDen a K x≠0):
    ejlC4Normalized a K x= -4*invariantBeta a K x:=by
  unfold ejlC4Normalized invariantBeta
  rw [ejl_p_factor a x,ejl_g_factor a x]
  field_simp [x0,H]
  unfold invariantDen c0 ejlP ejlG
  ring

/-- The V(r) expression of (A.9), converted literally to x=1/r
and writing Q²=a, a q²=K. -/
def ejlVNumeratorRaw (a K x:ℝ):ℝ:=
  -9*(fp a x)^3/x^3+
  (3*(22*f a x-8)/x^4+9*K/x^2+4*a)*(fp a x)^2-
  x*fp a x*(216*f a x*(f a x-1)/x^6+8*K*(2*f a x-3)/x^4+
    K^2/x^2+8*a*K)+288*f a x*(f a x-1)^2/x^6-
    24*K*f a x*(f a x-1)/x^4+K^3+4*a*K^2*x^2

/-- Cancellation of the apparent pole at x=0 within (A.9). -/
def ejlVNumeratorPolynomial (a K x:ℝ):ℝ:=
  let p:=ejlP a x;
  let g:=ejlG a x;
  let F:=f a x;
  -9*x^3*p^3+(3*(22*F-8)+9*K*x^2+4*a*x^4)*p^2-
    216*F*g*p-8*K*(9*x^2*g^2+a*(2*F-3))-K^2*x*p-
    8*a*K*x^3*p+288*F*g^2+K^3+4*a*K^2*x^2

lemma ejl_V_cancellation {a K x:ℝ} (x0:x≠0):
    ejlVNumeratorRaw a K x=ejlVNumeratorPolynomial a K x:=by
  unfold ejlVNumeratorRaw ejlVNumeratorPolynomial
  rw [ejl_p_factor,ejl_g_factor]
  unfold ejlP ejlG f
  field_simp [x0]
  ring

def ejlV (a K x:ℝ):ℝ:=ejlVNumeratorRaw a K x/(invariantDen a K x)^2

set_option maxHeartbeats 500000 in
theorem ejlV_exact {a K x:ℝ} (x0:x≠0) (H:invariantDen a K x≠0):
    ejlV a K x=invariantAlpha a K x+(c0 a-8*a*x)*invariantBeta a K x:=by
  unfold ejlV
  rw [ejl_V_cancellation x0]
  unfold invariantAlpha invariantBeta
  field_simp [H]
  unfold ejlVNumeratorPolynomial invariantDen c0 ejlP ejlG f fp
  dsimp only
  ring

/-- All finite-radius couplings of the reverse-engineered master
system agree with the public independently stated EJL A.3/A.4
coefficients (in the inverse-radius, static-time convention).
C₁/x² = −s²/f−α and C₃/x² = −s²/f−V;
the first-order EF derivative coupling is their exact wave
phase transformation. -/
theorem actual_ejl_couplings {a K x:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (U:x∈Set.Ioo 0 1):
    ppCoeff a K (rootP a K) (rootM a K) x=(ejlV a K x:ℝ) ∧
    pvCoeff a K (rootP a K) (rootM a K) x=(-ejlC4Normalized a K x:ℝ) ∧
    vpCoeff a K (rootP a K) (rootM a K) x=
      (-a*(ejlC2Normalized a K x+fp a x):ℝ) ∧
    vvCoeff a K (rootP a K) (rootM a K) x=(invariantAlpha a K x:ℝ):=by
  have h:invariantDen a K x≠0:=(invariant_den_positive ha hot K0
    ⟨U.1.le,U.2.le⟩).ne'
  obtain ⟨A,B,C,D⟩:=actual_coupled_coefficients ha hot K0 ⟨U.1.le,U.2.le⟩
  rw [A,B,C,D,ejlV_exact U.1.ne' h,ejlC4_exact U.1.ne' h,ejlC2_exact U.1.ne' h]
  push_cast
  exact ⟨rfl,by ring,by ring,rfl⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

