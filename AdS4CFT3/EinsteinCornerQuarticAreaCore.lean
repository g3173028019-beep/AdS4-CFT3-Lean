import AdS4CFT3.EinsteinCornerSmoothArea

/-!
# Exact second subtraction of the smooth Einstein area integrand

Equations (V.1)–(V.5) of Bueno and Witczak-Krempa (arXiv:1511.04077)
predict a non-universal quartic corner coefficient. To compute it one
must keep the second normalized area remainder, rather than reusing
the already-known two-point stress charge. Normalizing by
v=u²/(1+y²) rationalizes that remainder exactly and uniformly.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def baseSq (y : ℝ) := 1+y^2
def scaledMass (u y : ℝ) := u^2/baseSq y
def rootDensity (v : ℝ) := sqrt ((1+v)/(1+2*v))
def reducedArea (v : ℝ) := 1/((1+2*v)*(1+rootDensity v))
def secondArea (v : ℝ) := reducedArea v*(reducedArea v/2-(1+rootDensity v))

theorem base_at_least_one (y : ℝ) : 1≤baseSq y := le_add_of_nonneg_right (sq_nonneg _)
theorem base_strict (y : ℝ) : 0<baseSq y := zero_lt_one.trans_le (base_at_least_one y)
theorem scaled_nonnegative (u y : ℝ) : 0≤scaledMass u y := div_nonneg (sq_nonneg _) (base_strict y).le

theorem reduced_range {v : ℝ} (p : 0≤v) :
    0<rootDensity v ∧ rootDensity v≤1 ∧ 0<reducedArea v ∧ reducedArea v≤1 := by
  have A : 0<1+2*v := by positivity
  have N : 0<rootDensity v := by unfold rootDensity; positivity
  have U : rootDensity v≤1 := (sqrt_le_iff).mpr ⟨zero_le_one,by rw [one_pow,div_le_one A]; linarith only [p]⟩
  have M : 0<1+rootDensity v := by positivity
  refine ⟨N,U,one_div_pos.mpr (mul_pos A M),?_⟩
  change 1/((1+2*v)*(1+rootDensity v))≤1
  rw [div_le_one (mul_pos A M)]; nlinarith only [p,N,mul_nonneg p N.le]

theorem mass_conjugate {v : ℝ} (p : 0≤v) : 1-rootDensity v=v*reducedArea v := by
  have A : 0<1+2*v := by positivity
  have M : 0<1+rootDensity v := by have j:=(reduced_range p).1; positivity
  have h : rootDensity v^2=(1+v)/(1+2*v) := sq_sqrt (by positivity)
  have e:=(eq_div_iff A.ne').mp h
  unfold reducedArea; rw [mul_one_div,eq_div_iff (mul_pos A M).ne']
  linear_combination (norm:=ring_nf) -e

theorem mass_second {v : ℝ} (p : 0≤v) : reducedArea v-1/2=v*secondArea v := by
  have a : 0<1+2*v := by positivity
  have b : 0<1+rootDensity v := by have e:=(reduced_range p).1; positivity
  have h : reducedArea v*((1+2*v)*(1+rootDensity v))=1 := by unfold reducedArea; field_simp [a.ne',b.ne']
  have m:=mass_conjugate p
  unfold secondArea
  linear_combination (norm:=ring_nf) h/2+(reducedArea v)*m/2

theorem second_dominated {v : ℝ} (p : 0≤v) : |secondArea v|≤2 := by
  obtain ⟨r,R,a,A⟩:=reduced_range p
  unfold secondArea; rw [abs_mul,abs_of_pos a]
  have W : |reducedArea v/2-(1+rootDensity v)|≤2 := abs_le.mpr ⟨by linarith only [a,R],by linarith only [A,r]⟩
  exact (mul_le_mul_of_nonneg_left W a.le).trans (by linarith only [A])

theorem reduced_zero : secondArea 0= -7/8 := by norm_num [secondArea,reducedArea,rootDensity]

theorem root_fit (u y : ℝ) : rootDensity (scaledMass u y)=densityU u y := by
  have a:=base_strict y; have m:=scaled_nonnegative u y
  have D : 0<1+2*scaledMass u y := by positivity
  have V : 0<2*u^2+baseSq y := by positivity
  unfold rootDensity densityU; congr 1
  change (1+scaledMass u y)/(1+2*scaledMass u y)=(u^2+baseSq y)/(2*u^2+baseSq y)
  rw [div_eq_div_iff D.ne' V.ne']; unfold scaledMass; field_simp [a.ne'] <;> ring

theorem core_fit (u y : ℝ) : areaCore u y=reducedArea (scaledMass u y)/baseSq y := by
  have a:=base_strict y; have m:=scaled_nonnegative u y; have q:=densityU_pos u y; have k : 0<1+densityU u y:=by positivity
  have D : 0<1+2*scaledMass u y := by positivity
  have V : 0<2*u^2+baseSq y := by positivity
  unfold areaCore reducedArea; rw [root_fit]
  change 1/((2*u^2+baseSq y)*(1+densityU u y))=(1/((1+2*scaledMass u y)*(1+densityU u y)))/baseSq y
  rw [div_div,div_eq_div_iff (mul_pos V k).ne' (mul_pos (mul_pos D k) a).ne']
  unfold scaledMass; field_simp [a.ne'] <;> ring

theorem exact_second_area (u y : ℝ) :
    areaCore u y=(1/2:ℝ)/baseSq y+u^2*(secondArea (scaledMass u y)/baseSq y^2) := by
  have F:=mass_second (scaled_nonnegative u y); rw [core_fit]; unfold scaledMass at F ⊢
  field_simp [(base_strict y).ne'] at F ⊢
  linear_combination (norm:=ring_nf) F

#print axioms exact_second_area
#print axioms second_dominated
end AdS4CFT3.EinsteinCorner
