import AdS4CFT3.MABJMMagneticComplexGauge
/-! Restrict the actual complex period matrix back to the real
magnetic scalar chart and recover the previously used diagonal
Maxwell kinetic entries. The common rescaling of homogeneous
sections cancels, as required for special geometry. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Complex Matrix
open scoped BigOperators

def realPhysicalSections (x y z:ℝ)(i:Fin 4):ℝ:=
  (![ (1-x)*(1-y)*(1-z), (1-x)*(1+y)*(1+z),
    (1+x)*(1-y)*(1+z), (1+x)*(1+y)*(1-z) ] : Fin 4→ℝ) i/(2*Real.sqrt 2)
def realPhysicalRoot (x y z:ℝ):ℝ:=(1-x^2)*(1-y^2)*(1-z^2)/8

theorem sections_real (x y z:ℝ)(i:Fin 4):
    complexSections x y z i=(realPhysicalSections x y z i:ℂ):=by
  fin_cases i <;> simp [complexSections,realPhysicalSections] <;> push_cast <;> rfl

theorem root_real (x y z:ℝ):complexRoot x y z=(realPhysicalRoot x y z:ℂ):=by simp [complexRoot,realPhysicalRoot]

theorem hess_real (x y z:ℝ)(i j:Fin 4):
    complexHess x y z i j=Complex.I*(imagHess (realPhysicalRoot x y z) (realPhysicalSections x y z) i j:ℂ):=by
  unfold complexHess imagHess
  simp only [sections_real,root_real]
  split_ifs <;> push_cast <;>ring

theorem contraction_real (x y z:ℝ)(i:Fin 4):
    complexContraction x y z i=(contractedHess (realPhysicalRoot x y z) (realPhysicalSections x y z) i:ℂ):=by
  unfold complexContraction contractedHess
  simp only [hess_real,sections_real,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add]
  push_cast
  rfl

theorem period_real (x y z:ℝ)(i j:Fin 4):
    complexPeriod x y z i j=Complex.I*(periodImag (realPhysicalRoot x y z) (realPhysicalSections x y z) i j:ℂ):=by
  unfold complexPeriod periodImag
  simp only [hess_real,contraction_real,sections_real]
  simp [Complex.conj_I]
  push_cast
  ring

def sectionScale (x y z:ℝ):ℝ:=
    (1+diskFromXi x)*(1+diskFromXi y)*(1+diskFromXi z)/(2*Real.sqrt 2)

theorem section_scale_pos {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z):0<sectionScale x y z:=by
  have a:1+diskFromXi x=2/(1+x):=by unfold diskFromXi;field_simp [show 1+x≠0 by positivity];ring
  have b:1+diskFromXi y=2/(1+y):=by unfold diskFromXi;field_simp [show 1+y≠0 by positivity];ring
  have c:1+diskFromXi z=2/(1+z):=by unfold diskFromXi;field_simp [show 1+z≠0 by positivity];ring
  unfold sectionScale;rw [a,b,c];positivity

theorem sections_scaled {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(i:Fin 4):
    realPhysicalSections (diskFromXi x) (diskFromXi y) (diskFromXi z) i=sectionScale x y z*magSections x y z i:=by
  fin_cases i <;> simp [realPhysicalSections,sectionScale,magSections,diskFromXi] <;>
    field_simp [show 1+x≠0 by positivity,show 1+y≠0 by positivity,show 1+z≠0 by positivity,show Real.sqrt (2:ℝ)≠0 by positivity] <;>ring

theorem root_scaled {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z):
    realPhysicalRoot (diskFromXi x) (diskFromXi y) (diskFromXi z)=sectionScale x y z^2*(x*y*z):=by
  unfold realPhysicalRoot sectionScale
  rw [one_disk_sq hx,one_disk_sq hy,one_disk_sq hz]
  unfold diskFromXi
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]
  field_simp [show 1+x≠0 by positivity,show 1+y≠0 by positivity,show 1+z≠0 by positivity]
  ring

theorem period_scaled {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(i j:Fin 4):
    (complexPeriod (diskFromXi x) (diskFromXi y) (diskFromXi z) i j).im=
      periodImag (x*y*z) (magSections x y z) i j:=by
  have sc:=section_scale_pos hx hy hz
  have hS:0<x*y*z:=by positivity
  have hxj:∀i,magSections x y z i≠0:=by intro i;fin_cases i <;>simp [magSections,hx.ne',hy.ne',hz.ne']
  have realj:∀i,realPhysicalSections (diskFromXi x) (diskFromXi y) (diskFromXi z) i≠0:=by
    intro i;rw [sections_scaled hx hy hz];exact mul_ne_zero sc.ne' (hxj i)
  have rootNZ:realPhysicalRoot (diskFromXi x) (diskFromXi y) (diskFromXi z)≠0:=by rw [root_scaled hx hy hz];positivity
  rw [period_real]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add]
  rw [period_diagonal _ _ realj rootNZ,period_diagonal _ _ hxj hS.ne']
  by_cases e:i=j
  · subst j
    simp only [if_true]
    rw [root_scaled hx hy hz,sections_scaled hx hy hz]
    field_simp [sc.ne',hxj i]
  · simp [e]

#print axioms period_real
#print axioms period_scaled
end AdS4CFT3.MABJM.Magnetic
