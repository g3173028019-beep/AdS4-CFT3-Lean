import AdS4CFT3.MABJMMagneticEntropy
/-! Independent Einstein check of the magnetic AdS2×Σ throat.
The actual STU period matrix is used in the real xi frame:
four sections proportional to (xyz,x,y,z), so K0=1/(xyz),
K1=yz/x and cyclic. The constant-scalar potential and magnetic
stress are evaluated separately and match both curvature blocks. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set Matrix
open scoped BigOperators

def magSections (x y z:ℝ):Fin 4→ℝ:=![x*y*z,x,y,z]

theorem mag_section_root {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z):
    rootProduct (magSections x y z)=x*y*z:=by
  unfold rootProduct
  have e:∏ i:Fin 4,magSections x y z i=(x*y*z)^2:=by simp [magSections,Fin.prod_univ_four];ring
  rw [e,sqrt_sq (by positivity)]

theorem mag_K0 {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z):
    -periodImag (rootProduct (magSections x y z)) (magSections x y z) 0 0=1/(x*y*z):=by
  rw [mag_section_root hx hy hz]
  rw [period_diagonal _ _ (fun i=>by fin_cases i <;> simp [magSections,hx.ne',hy.ne',hz.ne']) (by positivity)]
  simp [magSections]
  field_simp [hx.ne',hy.ne',hz.ne']

theorem mag_K1 {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z):
    -periodImag (rootProduct (magSections x y z)) (magSections x y z) 1 1=y*z/x:=by
  rw [mag_section_root hx hy hz]
  rw [period_diagonal _ _ (fun i=>by fin_cases i <;> simp [magSections,hx.ne',hy.ne',hz.ne']) (by positivity)]
  simp [magSections]
  field_simp [hx.ne']

def magneticNorm (g a b c:ℝ):ℝ:=
    rootProd a b c*(m0 g)^2+
    rootProd a b c/a^2*(m1 g a b c)^2+
    rootProd a b c/b^2*(m1 g b c a)^2+
    rootProd a b c/c^2*(m1 g c a b)^2

theorem mag_K1_attractor {a b c:ℝ}(h:simplex a b c):
    xi b c a*xi c a b/xi a b c=rootProd a b c/a^2:=by
  rw [xi_yz h]
  unfold xi
  simp [div_eq_mul_inv,_root_.mul_inv_rev];ring

def horizonPotential (a b c:ℝ):ℝ:=
    ((bpsWLam a b c)^2+(bpsWLam b c a)^2+(bpsWLam c a b)^2-3*(bpsW a b c)^2)/2

theorem horizon_potential_exact {a b c:ℝ}(h:simplex a b c):
    horizonPotential a b c= -1/(rootProd a b c*(1-ps a b c)):=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  have r:=root_pos h
  have p:=pair_pos h
  have q:0<1-ps a b c:=by linarith [pair_le h]
  unfold horizonPotential
  rw [WLam_attractor h,WLam_attractor h2,WLam_attractor h3,W_attractor h,e2,e3,root_cycle b c a,root_cycle a b c]
  simp only [div_pow,mul_pow,neg_sq,reciprocal_root h]
  field_simp [r.ne',q.ne']
  unfold ps
  nlinarith [congrArg (fun t:ℝ=>t^2) h.2.2.2,
    congrArg (fun t:ℝ=>t*(a*b+a*c+b*c)) h.2.2.2]

theorem magnetic_norm_exact {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    magneticNorm g a b c=rootProd a b c*(1-ps a b c)*(1-2*ps a b c)/(2*g^2*(ps a b c)^2):=by
  have p:=pair_pos h
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  unfold magneticNorm m1 m0 nu
  rw [e2,e3]
  field_simp [hg.ne',h.1.ne',h.2.1.ne',h.2.2.1.ne',p.ne']
  -- cancel the square factors using the simplex identity
  have he:a^2+b^2+c^2=1-2*ps a b c:=by unfold ps;nlinarith [congrArg (fun x:ℝ=>x^2) h.2.2.2]
  have e:(1-ps a b c-a)^2+(1-ps a b c-b)^2+(1-ps a b c-c)^2=
    2-6*ps a b c+3*(ps a b c)^2:=by
      nlinarith [he,congrArg (fun t:ℝ=>t*(1-ps a b c)) h.2.2.2,h.2.2.2]
  nlinarith [congrArg (fun t:ℝ=>t*rootProd a b c) e]

def magneticStress (g a b c:ℝ):ℝ:=magneticNorm g a b c/(horizonH2 g a b c)^2

theorem stress_exact {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    magneticStress g a b c=2*g^2*(1-2*ps a b c)/(rootProd a b c*(1-ps a b c)):=by
  have r:=root_pos h
  have p:=pair_pos h
  have q:0<1-ps a b c:=by linarith [pair_le h]
  unfold magneticStress horizonH2
  rw [magnetic_norm_exact hg h]
  field_simp [hg.ne',r.ne',p.ne',q.ne']

theorem einstein_blocks {g a b c:ℝ}(hg:0<g)(h:simplex a b c):
    -1/horizonF2 g a b c=g^2*horizonPotential a b c-magneticStress g a b c/2 ∧
    -1/horizonH2 g a b c=g^2*horizonPotential a b c+magneticStress g a b c/2:=by
  have r:=root_pos h
  have p:=pair_pos h
  have q:0<1-ps a b c:=by linarith [pair_le h]
  rw [horizon_potential_exact h,stress_exact hg h]
  unfold horizonF2 horizonH2
  constructor <;>field_simp [hg.ne',r.ne',p.ne',q.ne'] <;>ring

#print axioms mag_K0
#print axioms mag_K1
#print axioms einstein_blocks
end AdS4CFT3.MABJM.Magnetic
