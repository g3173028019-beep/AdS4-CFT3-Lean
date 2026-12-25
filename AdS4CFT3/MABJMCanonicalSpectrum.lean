import AdS4CFT3.MABJMFullScalarMass
/-! Canonically normalized full physical scalar spectrum of the
U(1)^2 truncation at Warner. The seven propagating real scalars
split into four flavor Cartan scalars, one axionic singlet,
and a mixed radial/real singlet pair. Canonical variables are
orthonormal with respect to the actual sigma metric. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Matrix
open scoped Matrix

def singCoord (a b c:ℝ):ℝ:=sqrt 6/3*(a+b+c)/(1-warner^2)
def cartan1 (a b:ℝ):ℝ:=(a-b)/(1-warner^2)
def cartan2 (a b c:ℝ):ℝ:=(a+b-2*c)/(sqrt 3*(1-warner^2))
def hyperCoord (d:ℝ):ℝ:=3*sqrt 6/4*d

theorem canonical_vector_metric (a b c:ℝ):
    singCoord a b c^2+cartan1 a b^2+cartan2 a b c^2=
      2*chargeNorm a b c/(1-warner^2)^2:=by
  unfold singCoord cartan1 cartan2 chargeNorm
  have h:0<1-warner^2:=disk_pos warner_abs
  simp only [div_pow,mul_pow]
  rw [sq_sqrt (by norm_num:(0:ℝ)≤6),sq_sqrt (by norm_num:(0:ℝ)≤3)]
  field_simp [h.ne']
  ring

theorem canonical_axion_mass (a b c:ℝ):
    2/(1-warner^2)^2*axMassForm a b c=
      2*singCoord a b c^2-2*cartan1 a b^2-2*cartan2 a b c^2:=by
  unfold singCoord cartan1 cartan2 axMassForm chargeNorm pairSum
  have h:0<1-warner^2:=disk_pos warner_abs
  simp only [div_pow,mul_pow]
  rw [sq_sqrt (by norm_num:(0:ℝ)≤6),sq_sqrt (by norm_num:(0:ℝ)≤3)]
  field_simp [h.ne']
  ring

theorem hyper_metric_exact (d:ℝ):hyperCoord d^2=gx (1/3)*d^2:=by
  unfold hyperCoord gx
  simp only [mul_pow,div_pow]
  rw [sq_sqrt (by norm_num:(0:ℝ)≤6)]
  norm_num

theorem canonical_cross (a b c d:ℝ):
    (6+4*sqrt 3)*(a+b+c)*d=8*singCoord a b c*hyperCoord d:=by
  have h:0<1-warner^2:=disk_pos warner_abs
  unfold singCoord hyperCoord
  field_simp [h.ne']
  have p:(6+4*sqrt 3)*(1-warner^2)=12:=by
    unfold warner
    nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤3),
      congrArg (fun z:ℝ=>sqrt 3*z) (sq_sqrt (by norm_num:(0:ℝ)≤3))]
  nlinarith [congrArg (fun z:ℝ=>z*(a+b+c)*d) p,
    congrArg (fun z:ℝ=>z*(a+b+c)*d) (sq_sqrt (by norm_num:(0:ℝ)≤6))]

def canonicalMassForm (A B C a b c d:ℝ):ℝ:=
  -2*(cartan1 A B^2+cartan2 A B C^2+cartan1 a b^2+cartan2 a b c^2)+
    2*singCoord a b c^2+2*singCoord A B C^2-
    8*singCoord A B C*hyperCoord d+4*hyperCoord d^2

theorem complete_canonical_mass (A B C a b c d:ℝ):
    fullMassForm A B C a b c d=canonicalMassForm A B C a b c d:=by
  unfold fullMassForm canonicalMassForm
  rw [show 2/(1-warner^2)^2*(axMassForm A B C+axMassForm a b c)=
      2/(1-warner^2)^2*axMassForm A B C+2/(1-warner^2)^2*axMassForm a b c by ring,
    canonical_axion_mass,canonical_axion_mass,canonical_cross,hyper_metric_exact]
  unfold gx
  ring

def radialMass : Matrix (Fin 2) (Fin 2) ℝ:=!![2,-4;-4,4]

theorem radial_characteristic (lam:ℝ):
    (lam • (1:Matrix (Fin 2) (Fin 2) ℝ)-radialMass).det=lam^2-6*lam-8:=by
  rw [Matrix.det_fin_two]
  simp [radialMass,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  ring

theorem radial_roots (lam:ℝ):
    (lam • (1:Matrix (Fin 2) (Fin 2) ℝ)-radialMass).det=0 ↔ lam=3+sqrt 17 ∨ lam=3-sqrt 17:=by
  rw [radial_characteristic]
  have e:lam^2-6*lam-8=(lam-(3+sqrt 17))*(lam-(3-sqrt 17)):=by nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤17)]
  rw [e,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem axion_singlet_dimension:((3+sqrt 17)/2)*((3+sqrt 17)/2-3)=2:=by
  nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤17)]

#print axioms complete_canonical_mass
#print axioms radial_roots
end AdS4CFT3.MABJM
