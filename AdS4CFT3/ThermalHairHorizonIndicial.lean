import AdS4CFT3.ThermalHairHorizonMemory

/-!
# Initial normal derivatives of coherent ingoing waves

The slope of a regular advanced-time mode is not an independent
horizon datum. The two real components solve a complex linear system
with determinant |z+2πT|² on the physical finite-hair branch. Its
nonzero-temperature positivity does not identify the exceptional
negative frequency with a global pole.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R κh Uh s ω t hx hy px py : ℝ} {D F U : ℝ→ℝ} {H K V W : ℝ→ℝ→ℝ}

def qCharJetDenom (κh s ω : ℝ) := (s+κh/2)^2+ω^2

structure QCharCoherentTip (R t s ω : ℝ) (H K V W : ℝ→ℝ→ℝ) (hx hy px py : ℝ) : Prop where
  x : QCharHorizonData R t H V hx px (s*hx-ω*hy) (s*px-ω*py)
  y : QCharHorizonData R t K W hy py (s*hy+ω*hx) (s*py+ω*px)

theorem qChar_complex_tip_constraints (G : QCharNormalGeometry R κh Uh D F U) (X : QCharacteristicWave R D F U H V)
    (Y : QCharacteristicWave R D F U K W) (B : QCharCoherentTip R t s ω H K V W hx hy px py) :
    (s+κh/2)*(px+hx/R)-ω*(py+hy/R)=qCharTipGain R κh Uh*hx ∧
    (s+κh/2)*(py+hy/R)+ω*(px+hx/R)=qCharTipGain R κh Uh*hy := by
  have j:=qChar_horizon_first_jet G X B.x; have k:=qChar_horizon_first_jet G Y B.y
  constructor <;> unfold qCharTipGain <;> field_simp [G.optical.radius.ne']
  · linear_combination j
  · linear_combination k

private lemma qChar_transfer_solve {a b c x y u v : ℝ} (n : a^2+b^2≠0)
    (X : a*x-b*y=c*u) (Y : a*y+b*x=c*v) :
    x=c*(a*u+b*v)/(a^2+b^2) ∧ y=c*(a*v-b*u)/(a^2+b^2) := by
  constructor
  · apply (eq_div_iff n).mpr; linear_combination a*X+b*Y
  · apply (eq_div_iff n).mpr; linear_combination a*Y-b*X

theorem qChar_first_derivative_from_tip (G : QCharNormalGeometry R κh Uh D F U) (X : QCharacteristicWave R D F U H V)
    (Y : QCharacteristicWave R D F U K W) (B : QCharCoherentTip R t s ω H K V W hx hy px py)
    (n : qCharJetDenom κh s ω≠0) :
    px=qCharTipGain R κh Uh*((s+κh/2)*hx+ω*hy)/qCharJetDenom κh s ω-hx/R ∧
    py=qCharTipGain R κh Uh*((s+κh/2)*hy-ω*hx)/qCharJetDenom κh s ω-hy/R := by
  obtain ⟨u,v⟩:=qChar_complex_tip_constraints G X Y B
  obtain ⟨a,b⟩:=qChar_transfer_solve (a:=s+κh/2) (b:=ω) n u v
  exact ⟨eq_sub_of_add_eq a,eq_sub_of_add_eq b⟩

theorem qChar_horizon_magnitude_law (G : QCharNormalGeometry R κh Uh D F U) (X : QCharacteristicWave R D F U H V)
    (Y : QCharacteristicWave R D F U K W) (B : QCharCoherentTip R t s ω H K V W hx hy px py) :
    qCharJetDenom κh s ω*((px+hx/R)^2+(py+hy/R)^2)=(qCharTipGain R κh Uh)^2*(hx^2+hy^2) := by
  obtain ⟨u,v⟩:=qChar_complex_tip_constraints G X Y B
  have e:=congrArg (fun z : ℝ=>z^2) u; have f:=congrArg (fun z : ℝ=>z^2) v
  unfold qCharJetDenom; linear_combination e+f

lemma qChar_indicial_positive (S : 0≤s) (T : 0<κh) : 0<qCharJetDenom κh s ω :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (add_pos_of_nonneg_of_pos S (half_pos T))) (sq_nonneg ω)

theorem qChar_no_independent_tip_slope (G : QCharNormalGeometry R κh Uh D F U) (X : QCharacteristicWave R D F U H V)
    (Y : QCharacteristicWave R D F U K W) (B : QCharCoherentTip R t s ω H K V W hx hy px py)
    (S : 0≤s) (T : 0<κh) (x : hx=0) (y : hy=0) : px=0 ∧ py=0 := by
  simpa [x,y] using qChar_first_derivative_from_tip G X Y B (qChar_indicial_positive S T).ne'

#print axioms qChar_first_derivative_from_tip
#print axioms qChar_horizon_magnitude_law
end
end AdS4CFT3.Scalar.Thermal
