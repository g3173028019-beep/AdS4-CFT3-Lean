import AdS4CFT3.AnnularEWSectionFiber

/-!
# Smooth finite-flux calibrations supported inside the throat cylinder

Write p=X²+Y² and c=1/a−1. The potential
B_n=A_n(p/c)(X dY−Y dX) is globally regular on the rotation axis.
A_n and its first derivative match at p=c. Its exterior derivative
is 2 b_n(p/c)dX∧dY, with 0≤b_n≤1, supported on the core side.
Outside the core B_n=((n+1)/(n+2))c dφ exactly. Boundary circulation
therefore depends on winding, not on monotonicity of the polar angle.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.AnnularRT.Wedge

def inAmp (n : ℕ) (x : ℝ) := 1-x^(n+1)/((n:ℝ)+2)
def outAmp (n : ℕ) (x : ℝ) := ((n:ℝ)+1)/(((n:ℝ)+2)*x)
def inGrad (n : ℕ) (x : ℝ) := -((n:ℝ)+1)*x^n/((n:ℝ)+2)
def outGrad (n : ℕ) (x : ℝ) := -((n:ℝ)+1)/(((n:ℝ)+2)*x^2)
def gateA (n : ℕ) (x : ℝ) := if x≤1 then inAmp n x else outAmp n x
def gateD (n : ℕ) (x : ℝ) := if x≤1 then inGrad n x else outGrad n x
def gateB (n : ℕ) (x : ℝ) := if x≤1 then 1-x^(n+1) else 0
def fluxFraction (n : ℕ) := ((n:ℝ)+1)/((n:ℝ)+2)

theorem inside_d (n : ℕ) (x : ℝ) : HasDerivAt (inAmp n) (inGrad n x) x := by
  apply ((((hasDerivAt_id' x).fun_pow (n+1)).div_const ((n:ℝ)+2)).const_sub 1).congr_deriv
  simp [inGrad]; ring

theorem outside_d (n : ℕ) {x : ℝ} (xp : 0<x) : HasDerivAt (outAmp n) (outGrad n x) x := by
  have np : 0<(n:ℝ)+2 := by positivity
  apply ((hasDerivAt_const x ((n:ℝ)+1)).fun_div ((hasDerivAt_id' x).const_mul ((n:ℝ)+2)) (mul_pos np xp).ne').congr_deriv
  unfold outGrad
  field_simp [np.ne',xp.ne'] <;> ring

theorem joining_value (n : ℕ) : inAmp n 1=outAmp n 1 := by
  unfold inAmp outAmp; rw [one_pow,mul_one]
  field_simp [show (n:ℝ)+2≠0 by positivity]; ring

theorem joining_slope (n : ℕ) : inGrad n 1=outGrad n 1 := by simp [inGrad,outGrad]

theorem gate_d (n : ℕ) (x : ℝ) : HasDerivAt (gateA n) (gateD n x) x := by
  rcases lt_trichotomy x 1 with lo|rfl|hi
  · rw [gateD,if_pos lo.le]
    apply (inside_d n x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds lo] with y Y; exact if_pos (show y<1 from Y).le
  · let g:=inGrad n 1
    have l : HasDerivWithinAt (gateA n) g (Iic 1) 1 :=
      (inside_d n 1).hasDerivWithinAt.congr_of_mem (fun y Y=>if_pos (show y≤1 from Y)) (by simp : (1:ℝ)∈Iic (1:ℝ))
    have R : HasDerivAt (outAmp n) g 1 := by simpa only [g,joining_slope] using outside_d n zero_lt_one
    have eq : ∀y∈Ici (1:ℝ),gateA n y=outAmp n y := by
      intro y Y
      rcases (show 1≤y from Y).eq_or_lt with rfl|lt
      · simpa [gateA] using joining_value n
      · exact if_neg lt.not_ge
    have r := R.hasDerivWithinAt.congr_of_mem eq (le_refl (1:ℝ))
    have both := l.union r
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at both
    simpa only [gateD,if_pos (le_rfl : (1:ℝ)≤1)] using both
  · rw [gateD,if_neg hi.not_ge]
    apply (outside_d n (zero_lt_one.trans hi)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hi] with y Y; exact if_neg (show 1<y from Y).not_ge

theorem gate_curl (n : ℕ) {x : ℝ} (xp : 0≤x) : gateA n x+x*gateD n x=gateB n x := by
  by_cases L : x≤1
  · simp only [gateA,gateD,gateB,if_pos L,inAmp,inGrad,pow_succ]
    field_simp [show (n:ℝ)+2≠0 by positivity] <;> ring
  · have nz := (zero_lt_one.trans (lt_of_not_ge L)).ne'
    simp only [gateA,gateD,gateB,if_neg L,outAmp,outGrad]
    field_simp [nz,show (n:ℝ)+2≠0 by positivity] <;> ring

theorem gate_range (n : ℕ) {x : ℝ} (xp : 0≤x) : gateB n x∈Icc (0:ℝ) 1 := by
  by_cases L : x≤1
  · rw [gateB,if_pos L]; exact ⟨sub_nonneg.mpr (pow_le_one₀ xp L),sub_le_self _ (pow_nonneg xp _)⟩
  · rw [gateB,if_neg L]; exact ⟨le_rfl,zero_le_one⟩

theorem exterior_circulation (n : ℕ) {p c : ℝ} (cp : 0<c) (outside : c≤p) :
    gateA n (p/c)*p=c*fluxFraction n := by
  rcases outside.eq_or_lt with rfl|strict
  · rw [div_self cp.ne',gateA,if_pos le_rfl,joining_value]
    unfold outAmp fluxFraction; rw [mul_one,mul_comm]
  · rw [gateA,if_neg ((one_lt_div cp).mpr strict).not_ge,outAmp,fluxFraction]
    field_simp [cp.ne',(cp.trans strict).ne',show (n:ℝ)+2≠0 by positivity]

theorem flux_fraction_tends_one : Tendsto fluxFraction atTop (𝓝 1) := by
  have d : Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have J := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (tendsto_inv_atTop_zero.comp d)
  rw [sub_zero] at J
  apply J.congr
  intro n; change 1-((n:ℝ)+2)⁻¹=fluxFraction n
  unfold fluxFraction
  field_simp [show (n:ℝ)+2≠0 by positivity]; ring

#print axioms gate_d
#print axioms gate_curl
#print axioms flux_fraction_tends_one
end AdS4CFT3.AnnularRT.Wedge
