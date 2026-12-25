import AdS4CFT3.D4VacuumHiggsGaugeMetric

/-! # Leading Yang--Mills gauge action from the auxiliary connection

In a fixed positive pointwise contraction take the real CS
coefficient κ and subtract the scalar kinetic norm. Exact completion
of the square eliminates the quadratic auxiliary B, yielding
κ²/v² times the norm of the actual curvature dual. The complete
parent density still has the cubic B commutator and the boundary
term; these are retained explicitly and the quadratic solution is
not passed off as their exact nonlinear stationary point. Converting
to Lorentzian Hodge conventions changes the usual displayed sign
of FμνFμν. There is no spacetime boundary hypothesis here. -/
noncomputable section
namespace AdS4CFT3.D4VacuumAuxiliaryMaxwell
open Matrix Complex
open D4VacuumCSTransgression (One Jet cs bf boundary alternating)
open D4VacuumHiggsGaugeMetric
def quadratic {n : ℕ} (κ v:ℝ) (F B:One n) := -4*v^2*len B-4*κ*dot3 B F
def stationaryB {n : ℕ} (κ v:ℝ) (F:One n) : One n := (-(κ/(2*v^2))) • F
def maxwell {n : ℕ} (κ v:ℝ) (F:One n) := κ^2/v^2*len F
def cubic {n : ℕ} (B:One n) := (alternating (B 0) (B 1) (B 2)).re
def parent {n : ℕ} (κ v:ℝ) (C B:One n) (DC DB:Jet n) :=
  κ*(cs (C+B) (DC+DB)-cs (C-B) (DC-DB)).re-len (kineticVariation v C B)

theorem exact_parent {n : ℕ} (κ v:ℝ) (C B:One n) (DC DB:Jet n) (s:Skew B) :
    parent κ v C B DC DB=quadratic κ v (dual C DC) B+4*κ*cubic B-2*κ*(boundary C B DC DB).re := by
  simp only [parent,D4VacuumCSTransgression.transgression,Complex.sub_re,Complex.add_re,
    Complex.mul_re,zero_mul,sub_zero,skew_bf s,kinetic_energy,
    quadratic,cubic];norm_num <;> ring

theorem translated_norm {n : ℕ} (A B:One n) :
    len (A-B)=len A-2*dot3 A B+len B := by
  rw [← self3,dot3_sub_l,dot3_sub,dot3_sub,self3,self3,symm3 B A];ring

theorem norm_scale {n : ℕ} (r:ℝ) (A:One n) : len (r • A)=r^2*len A := by
  rw [← self3,dot3_scale_l,dot3_scale,self3];ring

theorem completed {n : ℕ} (κ:ℝ) {v:ℝ} (h:v≠0) (F B:One n) :
    quadratic κ v F B=maxwell κ v F-4*v^2*len (B-stationaryB κ v F) := by
  simp only [quadratic,maxwell,translated_norm,stationaryB,dot3_scale,norm_scale]
  field_simp [h];ring

theorem value {n : ℕ} (κ:ℝ) {v:ℝ} (h:v≠0) (F:One n) :
    quadratic κ v F (stationaryB κ v F)=maxwell κ v F := by
  rw [completed κ h,sub_self,(norm_zero _).mpr rfl];ring

theorem strict {n : ℕ} (κ:ℝ) {v:ℝ} (h:v≠0) (F B:One n) :
    quadratic κ v F B≤maxwell κ v F ∧
      (quadratic κ v F B=maxwell κ v F ↔ B=stationaryB κ v F) := by
  rw [completed κ h]
  have P:0<4*v^2:=by positivity
  have N:=norm_nonneg (B-stationaryB κ v F)
  constructor
  · nlinarith [mul_nonneg P.le N]
  · constructor
    · intro e
      have eq:4*v^2*len (B-stationaryB κ v F)=0:=by linarith
      exact sub_eq_zero.mp ((norm_zero _).mp ((mul_eq_zero.mp eq).resolve_left P.ne'))
    · rintro rfl;simp [(norm_zero (0:One n)).mpr rfl]

theorem energy_along {n : ℕ} (κ v:ℝ) (F B H:One n) (t:ℝ) :
    quadratic κ v F (B+t • H)=quadratic κ v F B+
      t*(-8*v^2*dot3 B H-4*κ*dot3 H F)+t^2*(-4*v^2*len H) := by
  have L:len (B+t • H)=len B+2*t*dot3 B H+t^2*len H:=by
    rw [← self3,dot3_add_l,dot3_add,dot3_add,dot3_scale_l,dot3_scale_l,dot3_scale,dot3_scale,self3,self3,
      symm3 H B];ring
  rw [quadratic,L,dot3_add_l,dot3_scale_l,quadratic];ring

theorem derivative {n : ℕ} (κ v:ℝ) (F B H:One n) :
    deriv (fun t:ℝ=>quadratic κ v F (B+t • H)) 0= -8*v^2*dot3 B H-4*κ*dot3 H F := by
  have E:=funext (energy_along κ v F B H)
  rw [E]
  have d:=((hasDerivAt_id' (0:ℝ)).mul_const (-8*v^2*dot3 B H-4*κ*dot3 H F)).const_add (quadratic κ v F B)
  have q:=(hasDerivAt_pow 2 (0:ℝ)).mul_const (-4*v^2*len H)
  simpa [Pi.add_def] using (d.add q).deriv

theorem unique_stationary {n : ℕ} (κ:ℝ) {v:ℝ} (h:v≠0) (F B:One n) :
    (∀ H,deriv (fun t:ℝ=>quadratic κ v F (B+t • H)) 0=0) ↔ B=stationaryB κ v F := by
  simp only [derivative]
  have res (H:One n) : -8*v^2*dot3 B H-4*κ*dot3 H F= -8*v^2*dot3 (B-stationaryB κ v F) H:=by
    rw [dot3_sub_l,stationaryB,dot3_scale_l,symm3 H F];field_simp [h];ring
  constructor
  · intro all
    have e:=all (B-stationaryB κ v F)
    rw [res,self3] at e
    exact sub_eq_zero.mp ((norm_zero _).mp ((mul_eq_zero.mp e).resolve_left (by positivity)))
  · intro e H;rw [res,e,sub_self]
    simp [dot3,hs]

theorem zero_curvature {n : ℕ} {κ v:ℝ} (hk:κ≠0) (hv:v≠0) (F:One n) :
    maxwell κ v F=0 ↔ F=0 := by
  rw [maxwell,mul_eq_zero];simp [div_ne_zero (pow_ne_zero 2 hk) (pow_ne_zero 2 hv),norm_zero]

end AdS4CFT3.D4VacuumAuxiliaryMaxwell
#print axioms AdS4CFT3.D4VacuumAuxiliaryMaxwell.exact_parent
#print axioms AdS4CFT3.D4VacuumAuxiliaryMaxwell.unique_stationary
