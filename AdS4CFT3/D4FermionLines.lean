import AdS4CFT3.D4Tangent
/-! Why the fermions are not untwisted spinors on CP². Use the cyclically
ordered homogeneous-coordinate charts of the D4 hyperplane CP²⊂CP³.
The oriented complex tangent Jacobian and the actual normal-coordinate
derivative glue as u⁻³ and u⁻¹. Their spin vacuum contributions have
well-defined *combined* square roots, with integral line twists −2 and −1;
neither an independent tangent spin structure nor a global square root of O(1)
is assumed. The two complex tangent creation operators give exterior degrees
0,1,2, and the additional normal creation operator interchanges the twists. -/
noncomputable section
namespace AdS4CFT3.D4FermionLines
open Matrix
abbrev Local := ℂ × ℂ × ℂ
/-- The last component is transverse to the hyperplane. -/
def chart (p:Local) : Local := (p.2.1/p.1,p.1⁻¹,p.2.2/p.1)
def J (u v:ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![-v/u^2,1/u;-1/u^2,0]
theorem tangent_and_normal (u v du dv dn:ℂ) (hu:u≠0) :
 HasDerivAt (fun h:ℂ=>chart (u+h*du,v+h*dv,h*dn))
 (((J u v).mulVec ![du,dv]) 0,((J u v).mulVec ![du,dv]) 1,dn/u) 0 := by
 have A:HasDerivAt (fun h:ℂ=>u+h*du) du 0:=by simpa using ((hasDerivAt_id (0:ℂ)).mul_const du).const_add u
 have B:HasDerivAt (fun h:ℂ=>v+h*dv) dv 0:=by simpa using ((hasDerivAt_id (0:ℂ)).mul_const dv).const_add v
 have C:HasDerivAt (fun h:ℂ=>h*dn) dn 0:=by simpa using (hasDerivAt_id (0:ℂ)).mul_const dn
 have U:(fun h:ℂ=>u+h*du) 0≠0:=by simpa using hu
 convert (B.div A U).prodMk ((A.inv U).prodMk (C.div A U)) using 1
 · rfl
 · simp [J,mulVec,dotProduct,Fin.sum_univ_two];constructor
   · field_simp [hu];ring
   · constructor <;> field_simp [hu] <;> ring
theorem tangent_det (u v:ℂ) : (J u v).det=(u^3)⁻¹ := by
 rw [Matrix.det_fin_two];simp [J];ring
def ratio (z:Fin 3→ℂ) (i j:Fin 3) : ℂ := z j / z i
def lineTransition (n:ℤ) (u:ℂ) : ℂ := u^(-n)
def vacuum (normalOccupied:Bool) (u:ℂ) : ℂ :=
 if normalOccupied then lineTransition (-1) u else lineTransition (-2) u
/-- The vacuum transforms by inverse square roots of unitary frame
determinants; the occupied normal state contributes the opposite weight. -/
theorem vacuum_square (u v:ℂ) (hu:u≠0) (normalOccupied:Bool) :
    (vacuum normalOccupied u)^2= (J u v).det⁻¹*
      (if normalOccupied then u⁻¹ else (u⁻¹)⁻¹) := by
 cases normalOccupied <;> simp [vacuum,lineTransition,tangent_det]
 <;> field_simp [hu] <;> ring
theorem line_cocycle (z:Fin 3→ℂ) (i j k:Fin 3) (hi:z i≠0) (hj:z j≠0) (n:ℤ) :
  lineTransition n (ratio z i j)*lineTransition n (ratio z j k)=lineTransition n (ratio z i k) := by
 unfold lineTransition;rw [←mul_zpow]
 congr 1;unfold ratio;field_simp [hi,hj]
theorem vacuum_cocycle (z:Fin 3→ℂ) (i j k:Fin 3) (hi:z i≠0) (hj:z j≠0) (o:Bool) :
  vacuum o (ratio z i j)*vacuum o (ratio z j k)=vacuum o (ratio z i k) := by
 cases o <;> exact line_cocycle z i j k hi hj _
theorem three_changes (u v w:ℂ) (hu:u≠0) (hv:v≠0) :
   chart (chart (chart (u,v,w)))=(u,v,w) := by
 simp [chart,hu,hv,div_ne_zero hv hu];field_simp [hu,hv] <;> simp
end AdS4CFT3.D4FermionLines
#print axioms AdS4CFT3.D4FermionLines.tangent_and_normal
#print axioms AdS4CFT3.D4FermionLines.vacuum_cocycle
