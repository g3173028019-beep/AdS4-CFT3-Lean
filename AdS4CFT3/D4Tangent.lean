import AdS4CFT3.ProjectiveHyperplane
/-! Tangent determinant gluing on the actual CP² D4 worldvolume.
On CP¹⊂CP², in coordinates (u,v)↦(1/u,v/u), the full complex
Jacobian has determinant −u^{-3}; one must include the transverse
complex direction even at v=0. -/
noncomputable section
namespace AdS4CFT3.D4Tangent
open ToricLift ToricProjective ProjectiveHyperplane HopfMetric Complex Matrix
open scoped LinearAlgebra.Projectivization
abbrev Coord:=ℂ × ℂ
def raw0 (p:Coord):E 2:=WithLp.toLp 2 ![1,p.1,p.2]
def raw1 (p:Coord):E 2:=WithLp.toLp 2 ![p.1,1,p.2]
theorem nz0 (p:Coord):raw0 p≠0:=by intro h;have H:=congrArg (fun x:E 2=>x 0) h;exact one_ne_zero H
theorem nz1 (p:Coord):raw1 p≠0:=by intro h;have H:=congrArg (fun x:E 2=>x 1) h;exact one_ne_zero H
def chart0 (p:Coord):P 2:=Projectivization.mk ℂ (raw0 p) (nz0 p)
def chart1 (p:Coord):P 2:=Projectivization.mk ℂ (raw1 p) (nz1 p)
theorem c0_injective:Function.Injective chart0:=by
  intro p q e;obtain ⟨a,h⟩:=(Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 e
  have A:=congrArg (fun x:E 2=>x 0) h;change a*1=1 at A;rw [mul_one] at A;rw [A,one_smul] at h
  exact Prod.ext (congrArg (fun x:E 2=>x 1) h).symm (congrArg (fun x:E 2=>x 2) h).symm
theorem c1_injective:Function.Injective chart1:=by
  intro p q e;obtain ⟨a,h⟩:=(Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 e
  have A:=congrArg (fun x:E 2=>x 1) h;change a*1=1 at A;rw [mul_one] at A;rw [A,one_smul] at h
  exact Prod.ext (congrArg (fun x:E 2=>x 0) h).symm (congrArg (fun x:E 2=>x 2) h).symm
def changeChart (p:Coord):Coord:=(p.1⁻¹,p.2/p.1)
theorem glues (p:Coord) (hp:p.1≠0):chart0 p=chart1 (changeChart p):=by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨p.1,?_⟩;apply PiLp.ext;intro i;fin_cases i
  · change p.1*p.1⁻¹=1;exact mul_inv_cancel₀ hp
  · change p.1*1=p.1;ring
  · change p.1*(p.2/p.1)=p.2;field_simp [hp]
theorem involution (p:Coord) (hp:p.1≠0):changeChart (changeChart p)=p:=by apply Prod.ext <;> simp [changeChart,hp]
theorem chart_range (x:P 2):x∈Set.range chart0 ↔ x.rep 0≠0:=by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨a,h⟩:=(Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 (Projectivization.mk_rep (chart0 p))
    have e:=congrArg (fun v:E 2=>v 0) h
    change (a:ℂ)*1=(chart0 p).rep 0 at e;rw [mul_one] at e;exact e ▸ a.ne_zero
  · intro h;refine ⟨(x.rep 1/x.rep 0,x.rep 2/x.rep 0),?_⟩
    conv_rhs=>rw [←x.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
    refine ⟨(x.rep 0)⁻¹,?_⟩;apply PiLp.ext;intro i;fin_cases i
    · exact inv_mul_cancel₀ h
    · change _⁻¹*x.rep 1=x.rep 1/_;ring
    · change _⁻¹*x.rep 2=x.rep 2/_;ring
def jac (p:Coord):Matrix (Fin 2) (Fin 2) ℂ:=!![-1/p.1^2,0;-p.2/p.1^2,1/p.1]
theorem complex_differential (p v:Coord) (hp:p.1≠0):
    HasDerivAt (fun h:ℂ=>changeChart (p.1+h*v.1,p.2+h*v.2))
      (((jac p).mulVec ![v.1,v.2]) 0,((jac p).mulVec ![v.1,v.2]) 1) 0:=by
  have X:HasDerivAt (fun h:ℂ=>p.1+h*v.1) v.1 0:=by simpa using ((hasDerivAt_id (0:ℂ)).mul_const v.1).const_add p.1
  have Y:HasDerivAt (fun h:ℂ=>p.2+h*v.2) v.2 0:=by simpa using ((hasDerivAt_id (0:ℂ)).mul_const v.2).const_add p.2
  have A:=X.inv (by simpa using hp)
  have B:=Y.div X (by simpa using hp)
  convert A.prodMk B using 1
  · rfl
  · apply Prod.ext <;> simp [jac,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>field_simp [hp] <;> ring
theorem det_transition (p:Coord): (jac p).det= -(p.1^(-3:ℤ)):=by
  rw [Matrix.det_fin_two];simp [jac];ring
theorem equator (z:Circle):(jac ((z:ℂ),0)).det=((-1:Circle)*z^(-3:ℤ):Circle):=by
  rw [det_transition];simp
end AdS4CFT3.D4Tangent
#print axioms AdS4CFT3.D4Tangent.complex_differential
#print axioms AdS4CFT3.D4Tangent.equator
