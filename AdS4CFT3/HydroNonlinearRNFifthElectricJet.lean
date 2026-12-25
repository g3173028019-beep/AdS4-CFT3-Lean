import AdS4CFT3.HydroNonlinearRNPhysicalMoments

/-!
# Fifth-order electric coefficient of the *formal* radial boundary jet

For the positive Euclidean ray, write `t=1/s` and `w=current/source`.
The Riccati coefficients below use the values of the RN force and its
first two derivatives at the outer boundary. We verify the master-field
rational division through fifth order, including all cancellations when
the two radial roots are combined in the electric channel. This is a
finite jet identity, not a uniform asymptotic estimate for `w`.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN
namespace ElectricJet

/-- `f(0)=1`, `f'(0)=f''(0)=0`, `W(0)=k`, `W'(0)=-m`, `W''(0)=8a`. -/
def logarithmic (a k m t : ℝ) := -k/2*t+m/4*t^2+(k^2/8-a)*t^3

def modal (a k m t : ℝ) :=
  -k*t-m*t^2+k^2/2*t^3+3*k*m/4*t^4-(3*k^3/8+a*k)*t^5

/-- Normalized rational source and response after division by `s²`.
For either RN sheet `B=k²/(2m)`. The residual starts at degree six. -/
theorem radial_division {B m k : ℝ} (h : B*m=k^2/2) (a : ℝ) :
    ∃ c₆ c₇ c₈ c₉ c₁₀ : ℝ, ∀t:ℝ,
      (-k*t-(k*B+m)*t^2+k*t^2*logarithmic a k m t)-
      (1+B*t+k/2*t^2-B*t^2*logarithmic a k m t)*modal a k m t=
        t^6*(c₆+t*(c₇+t*(c₈+t*(c₉+t*c₁₀)))) := by
  refine ⟨(16*B*a*k-2*B*m^2-3*k^2*m)/8,
    (16*B*a*m-6*B*k^2*m+8*a*k^2+3*k^4)/16,
    B*k*(4*k^3+3*m^2)/16,-B*a*k*m,
    B*k*(8*a-k^2)*(8*a+3*k^2)/64,?_⟩
  intro t; unfold logarithmic modal
  linear_combination (norm:=ring) (t^3-k*t^5/2)*h

/-- The sheet eigenvalues are not equal. Their precise values are
unnecessary: every term linear in the sheet mass is invisible in JJ. -/
theorem sheets_cancel {m n : ℝ} (h : m≠n) (a k t : ℝ) :
    (n*modal a k m t-m*modal a k n t)/(m-n)=
      k*t-k^2/2*t^3+(3*k^3/8+a*k)*t^5 := by
  unfold modal; field_simp [sub_ne_zero.mpr h]; ring

/-- Dimensionful physical JJ jet: the first equilibrium-dependent
coefficient is positive and depends on charge sign only via `n²`. -/
theorem dimensional_jet {r : ℝ} (rp : r≠0) (T Q K t : ℝ) :
    r*T*((K/r)^2*(r*t)-((K/r)^2)^2/2*(r*t)^3+
      (3*((K/r)^2)^3/8+Q^2*(K/r)^2)*(r*t)^5)=
    T*(K^2*t-K^4/2*t^3+(3*K^6/8+(RN.numberDensity Q r)^2*K^2/4)*t^5) := by
  unfold RN.numberDensity; field_simp [rp]; ring

/-- A pair at equal temperature with distinguishable positive charge
densities cannot have the same formal fifth-order electric coefficient. -/
theorem separates_states {n N T K : ℝ} (np : 0≤n) (lt : n<N) (tp : 0<T) (kn : K≠0) :
    T*(3*K^6/8+n^2*K^2/4)<T*(3*K^6/8+N^2*K^2/4) := by
  have h:=sq_lt_sq' (by linarith : -N<n) lt
  exact mul_lt_mul_of_pos_left (add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero kn)) (by norm_num)) _) tp

end ElectricJet
end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
