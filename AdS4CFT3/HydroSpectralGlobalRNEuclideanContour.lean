import AdS4CFT3.HydroSpectralGlobalRNSubtractedContour

/-!
# Euclidean-axis Cauchy formula for the finite-momentum retarded observable

For x>0, the analytic divided difference of sχ(s) about the *interior*
point x gives a quadratically decaying contour integrand. Its imaginary
boundary has the massive Poisson weight x/(x²+ω²); neither a measured
Euclidean value nor a dispersion postulate is supplied.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Rectangle

theorem analytic_interior {f : ℂ → ℂ} (hol : holomorphicTrace f) {s : ℂ} (p : 0<s.re) :
    AnalyticAt ℂ f s := by
  obtain ⟨G,h,e⟩:=hol s p.le
  have ed : half∈𝓝 s := (Complex.continuous_re.tendsto s).eventually_const_le p
  rw [nhdsWithin_eq_nhds.mpr ed] at e
  exact h.congr e.symm

def scaledResponse (f : ℂ → ℂ) (s : ℂ) := s*f s

def euclideanKernel (f : ℂ → ℂ) (x : ℝ) (s : ℂ) :=
  2*dslope (scaledResponse f) (x:ℂ) s/(s+(x:ℂ))

theorem euclidean_analytic {f : ℂ → ℂ} (hol : holomorphicTrace f) {x : ℝ} (xp : 0<x) :
    DifferentiableOn ℂ (euclideanKernel f x) half := by
  have d : DifferentiableOn ℂ (scaledResponse f) half := differentiableOn_id.mul (trace_differentiable hol)
  have h:AnalyticAt ℂ (scaledResponse f) (x:ℂ) :=
    analyticAt_id.fun_mul (analytic_interior hol xp)
  intro s hs
  have t : DifferentiableWithinAt ℂ (dslope (scaledResponse f) (x:ℂ)) half s := by
    by_cases eq : s=(x:ℂ)
    · subst s; exact (analyticAt_dslope.mpr h).differentiableAt.differentiableWithinAt
    · exact (differentiableWithinAt_dslope_of_ne eq).mpr (d s hs)
  apply (t.const_mul (2:ℂ)).div (differentiableWithinAt_id.add_const (x:ℂ))
  intro z; have r:=congrArg Complex.re z; simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at r
  change 0≤s.re at hs; change s.re+x=0 at r; linarith

theorem kernel_at {f : ℂ → ℂ} {x : ℝ} {s : ℂ} (sn : s≠(x:ℂ)) :
    euclideanKernel f x s=2*(s*f s-(x:ℂ)*f x)/((s-(x:ℂ))*(s+(x:ℂ))) := by
  rw [euclideanKernel,dslope_of_ne _ sn,slope_def_field]; unfold scaledResponse; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem euclidean_decay {f : ℂ → ℂ} {C R x : ℝ} (cn : 0≤C) (xp : 0<x)
    (tail : ∀s∈half, R≤‖s‖ → ‖f s‖≤C/‖s‖) :
    QuadraticTail (euclideanKernel f x) (4*(C+x*‖f x‖)) (max (2*x) R) := by
  intro s hs B
  have large : 2*x≤‖s‖ := (le_max_left _ _).trans B
  have ns : 0<‖s‖ := by linarith
  have xv : ‖(x:ℂ)‖=x := by simp [Real.norm_of_nonneg xp.le]
  have sn : s≠(x:ℂ) := by intro e; rw [e,xv] at large; linarith
  have lo : ‖s‖/2≤‖s-(x:ℂ)‖ := by
    have e:=norm_sub_norm_le s (x:ℂ); rw [xv] at e; linarith
  have up : ‖s‖≤‖s+(x:ℂ)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,add_zero]
    nlinarith only [mul_nonneg hs xp.le,sq_nonneg x]
  have F : ‖s*f s‖≤C := by
    rw [norm_mul,mul_comm]; exact (le_div_iff₀ ns).mp (tail s hs ((le_max_right _ _).trans B))
  have N : ‖s*f s-(x:ℂ)*f x‖≤C+x*‖f x‖ := by
    apply (norm_sub_le ..).trans; rw [norm_mul (x:ℂ),xv]; exact add_le_add F le_rfl
  have l := mul_le_mul lo up ns.le (norm_nonneg _)
  have dpos : 0<‖s-(x:ℂ)‖*‖s+(x:ℂ)‖ := (mul_pos (half_pos ns) ns).trans_le l
  rw [kernel_at sn,norm_div,norm_mul,Complex.norm_two,norm_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left N (by norm_num)) dpos.le).trans
  calc 2*(C+x*‖f x‖)/(‖s-(x:ℂ)‖*‖s+(x:ℂ)‖) ≤ 2*(C+x*‖f x‖)/((‖s‖/2)*‖s‖) :=
         div_le_div_of_nonneg_left (by positivity) (mul_pos (half_pos ns) ns) l
       _=_ := by ring

theorem euclidean_trace (f : ℂ → ℂ) {x : ℝ} (xp : 0<x) (ω : ℝ) :
    (euclideanKernel f x (point 0 ω)).re=
    2*((ω*(f (point 0 ω)).im+x*(f x).re)/(ω^2+x^2)) := by
  have nr : point 0 ω≠(x:ℂ) := by intro e; have v:=congrArg Complex.re e; simp only [point_re,Complex.ofReal_re] at v; linarith
  rw [kernel_at nr]
  have eq : (point 0 ω-(x:ℂ))*(point 0 ω+(x:ℂ))=(-(ω^2+x^2):ℝ) := by
    apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,point_re,point_im] <;> ring
  rw [eq,Complex.div_ofReal_re,div_neg]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
    point_re,point_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,zero_sub,sub_zero]
  ring

theorem poisson_mass {x : ℝ} (xp : 0<x) :
    Integrable (fun y:ℝ=>x/(y^2+x^2)) ∧ ∫y:ℝ,x/(y^2+x^2)=Real.pi := by
  have xn:x⁻¹≠0 := inv_ne_zero xp.ne'
  have eq (y:ℝ) : x⁻¹*(1+(x⁻¹*y)^2)⁻¹=x/(y^2+x^2) := by
    have nz:1+(x⁻¹*y)^2≠0 := (by positivity : 0<1+(x⁻¹*y)^2).ne'
    have ny:y^2+x^2≠0 := (add_pos_of_nonneg_of_pos (sq_nonneg y) (sq_pos_of_pos xp)).ne'
    field_simp [xp.ne',nz,ny]; ring
  have G:=(integrable_inv_one_add_mul_sq xn).const_mul x⁻¹
  refine ⟨G.congr (ae_of_all _ eq),?_⟩
  simp_rw [←eq]; rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr xp)]
  field_simp

theorem euclidean_integral {f : ℂ → ℂ} {χ : ℝ → ℂ} {C R x : ℝ}
    (hol : holomorphicTrace f) (cn : 0≤C) (xp : 0<x)
    (h : ∀s∈half, R≤‖s‖ → ‖f s‖≤C/‖s‖)
    (axis : ∀ω:ℝ,(f (point 0 ω)).im= -(χ ω).im) :
    Integrable (fun ω:ℝ=>ω*(χ ω).im/(ω^2+x^2)) ∧
      (∫ω:ℝ,ω*(χ ω).im/(ω^2+x^2))=Real.pi*(f x).re := by
  obtain ⟨I,J⟩:=Rectangle.vanishing (by positivity : 0≤4*(C+x*‖f x‖))
    (euclidean_decay cn xp h) (euclidean_analytic hol xp)
  let Z:=fun y:ℝ=>euclideanKernel f x (point 0 y)
  have iz:Integrable (fun y:ℝ=>(Z y).re/2) := I.re.div_const 2
  have zero : (∫y:ℝ,(Z y).re/2)=0 := by
    rw [integral_div,show (∫y:ℝ,(Z y).re)=(∫y:ℝ,Z y).re from integral_re I,J,Complex.zero_re,zero_div]
  obtain ⟨M,P⟩:=poisson_mass xp
  have L:=M.const_mul (f x).re
  have e (y:ℝ) : (f x).re*(x/(y^2+x^2))-(Z y).re/2=y*(χ y).im/(y^2+x^2) := by
    unfold Z; rw [euclidean_trace f xp,axis]; ring
  refine ⟨(L.sub iz).congr (ae_of_all _ e),?_⟩
  simp_rw [←e]; rw [integral_sub L iz,integral_const_mul,P,zero,sub_zero,mul_comm]

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
