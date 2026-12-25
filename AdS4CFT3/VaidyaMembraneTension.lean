import AdS4CFT3.VaidyaMembraneCriticalDepth
import AdS4CFT3.HorizonRankLoss

/-!
# Entanglement speed, butterfly tangency and convexity of the neutral membrane

The critical solution implicit relation E(v)^6(1−v²)=27/256 gives the
physical CFT₃ membrane tension and its derivatives without differentiating
an arbitrary selected depth optimizer. In particular E(0)=√3/4^(2/3);
the critical surface lies at the horizon at v=√3/2, exactly the independently
computed neutral shock-front ratio κ/μ, and there E(v)=v, E'(v)=1.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.VaidyaMembrane
open AdS4CFT3.VaidyaGeometry

def entanglementSpeed := membraneTension 0
def horizonSpeed := sqrt 3/2
def tensionSlope (v : ℝ) := v*membraneTension v/(3*(1-v^2))
def tensionCurvature (v : ℝ) := (3+4*v^2)*membraneTension v/(9*(1-v^2)^2)

theorem tension_positive {v : ℝ} (V : v^2<1) : 0<membraneTension v := by
  obtain ⟨p,_,Q⟩ := critical_geometry V
  unfold membraneTension localRate; apply div_pos (sqrt_pos.mpr ?_) (sq_pos_of_pos p); linarith only [Q,V]

theorem sixth_power_tension {v : ℝ} (V : v^2<1) : (membraneTension v)^6*(1-v^2)=27/256 := by
  obtain ⟨p,Q,_⟩ := critical_geometry V
  rw [show membraneTension v^6=(membraneTension v^2)^3 by ring,tension_sq V]
  field_simp [p.ne']; nlinarith only [Q]

theorem neutral_vE : entanglementSpeed=sqrt 3/(trappingRadius 4)^2 ∧ (entanglementSpeed)^6=27/256 := by
  have geom := critical_geometry (v:=(0:ℝ)) (by norm_num)
  have g : criticalDepth 0=trappingRadius 4 := by norm_num [criticalDepth]
  refine ⟨?_,by simpa [entanglementSpeed] using sixth_power_tension (v:=0) (by norm_num)⟩
  unfold entanglementSpeed membraneTension localRate
  rw [geom.2.2,g]; norm_num

theorem neutral_shock_speed :
    AdS4CFT3.Planar.Hor.kap 0/AdS4CFT3.Planar.Hor.screening 0=horizonSpeed ∧
    horizonSpeed^2=3/4 ∧ 0<horizonSpeed := by
  have p : 0<sqrt (3:ℝ) := sqrt_pos.mpr (by norm_num)
  have sq : sqrt (3:ℝ)^2=3 := sq_sqrt (by norm_num)
  unfold horizonSpeed AdS4CFT3.Planar.Hor.kap AdS4CFT3.Planar.Hor.screening
  simp only [sub_zero]; rw [div_pow,sq]; refine ⟨?_,by norm_num,by positivity⟩
  field_simp [p.ne']; nlinarith only [sq]

theorem horizon_tangency_value : criticalDepth horizonSpeed=1 ∧ membraneTension horizonSpeed=horizonSpeed := by
  obtain ⟨_,sq,p⟩ := neutral_shock_speed
  have V : horizonSpeed^2<1 := by linarith only [sq]
  obtain ⟨y,Y,_⟩ := critical_geometry V
  have Q : criticalDepth horizonSpeed^3=1 := by linarith only [Y,sq]
  have eq : criticalDepth horizonSpeed=1 := by
    rcases lt_trichotomy (criticalDepth horizonSpeed) 1 with h|h|h
    · have := pow_lt_pow_left₀ h y.le (by norm_num : (3:ℕ)≠0); norm_num at this; linarith
    · exact h
    · have := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤1) (by norm_num : (3:ℕ)≠0); norm_num at this; linarith
  exact ⟨eq,by rw [membraneTension,eq,horizon_rate,abs_of_pos p]⟩

theorem tension_ge_speed {v : ℝ} (V : v^2<1) : |v|≤membraneTension v := by
  rw [←horizon_rate]; exact (exact_local_plateau V).2 ⟨1,interior_admissible v le_rfl,rfl⟩

theorem tension_derivative {v : ℝ} (V : v^2<1) : HasDerivAt membraneTension (tensionSlope v) v := by
  have M : 0<4*(1-v^2) := by linarith only [V]
  have Mass : HasDerivAt (fun x:ℝ=>4*(1-x^2)) (-8*v) v := by
    apply ((((hasDerivAt_id' v).pow 2).const_sub 1).const_mul 4).congr_deriv; ring
  have R : HasDerivAt criticalDepth ((-8*v)/(3*criticalDepth v^2)) v := radius_velocity M Mass
  have vd := (critical_geometry V).1
  have N : HasDerivAt (fun x:ℝ=>3/(4*criticalDepth x)) _ v :=
    (hasDerivAt_const v (3:ℝ)).fun_div (R.const_mul 4) (mul_pos (by norm_num) vd).ne'
  have p : 0<(3:ℝ)/(4*criticalDepth v) := by positivity
  have openV := (continuous_id.pow 2).continuousAt (x:=v) |>.eventually (Iio_mem_nhds V)
  have H : membraneTension=ᶠ[𝓝 v] (fun x=>sqrt (3/(4*criticalDepth x))) := by
    filter_upwards [openV] with x X; change x^2<1 at X; rw [←tension_sq X,sqrt_sq (tension_positive X).le]
  obtain ⟨u,U⟩ : ∃u,HasDerivAt membraneTension u v := ⟨_,(N.sqrt p.ne').congr_of_eventuallyEq H⟩
  have K : (fun x:ℝ=>(27:ℝ)/256)=ᶠ[𝓝 v] (fun x=>membraneTension x^6*(1-x^2)) := by
    filter_upwards [openV] with x X; exact (sixth_power_tension X).symm
  have W := ((((U.pow 6).fun_mul (((hasDerivAt_id' v).pow 2).const_sub 1))).congr_of_eventuallyEq K).unique (hasDerivAt_const v ((27:ℝ)/256))
  have Eq : membraneTension v^5*(6*u*(1-v^2)-2*v*membraneTension v)=0 := by
    dsimp only [Pi.pow_apply] at W; convert W using 1 <;> norm_num <;> ring
  have C := (mul_eq_zero.mp Eq).resolve_left (pow_ne_zero 5 (tension_positive V).ne')
  apply U.congr_deriv; unfold tensionSlope
  apply (eq_div_iff (mul_pos (by norm_num) (sub_pos.mpr V)).ne').mpr; linarith only [C]

theorem slope_at_butterfly : HasDerivAt membraneTension 1 horizonSpeed := by
  obtain ⟨_,S,_⟩ := neutral_shock_speed
  apply (tension_derivative (show horizonSpeed^2<1 by linarith only [S])).congr_deriv
  unfold tensionSlope; rw [horizon_tangency_value.2,←pow_two,S]; norm_num

theorem slope_derivative {v : ℝ} (V : v^2<1) : HasDerivAt tensionSlope (tensionCurvature v) v := by
  have p : 0<3*(1-v^2) := by linarith only [V]
  apply (((hasDerivAt_id' v).fun_mul (tension_derivative V)).fun_div ((((hasDerivAt_id' v).pow 2).const_sub 1).const_mul 3) p.ne').congr_deriv
  dsimp only [Pi.pow_apply]; unfold tensionSlope tensionCurvature; field_simp [(sub_pos.mpr V).ne']; ring

theorem tension_strictly_convex_locally {v : ℝ} (V : v^2<1) : 0<deriv tensionSlope v := by
  rw [(slope_derivative V).deriv]; unfold tensionCurvature
  have a := tension_positive V; have b := sub_pos.mpr V; positivity

#print axioms slope_at_butterfly
#print axioms tension_strictly_convex_locally
end AdS4CFT3.VaidyaMembrane
