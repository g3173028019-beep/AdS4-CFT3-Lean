import AdS4CFT3.ThermalHairRealAxisRigidity

/-!
# Lorentzian Einstein tensor in areal time-dependent hyperbolic symmetry

Four coordinates are (r,t,v,u), with transverse metric
r²(du²+exp(2u)dv²); both g_rr=B and g_tt=A can depend on t and r.
Unlike the static curvature grid the time derivatives here are live
entries. The mixed momentum equation and the combination of diagonal
equations follow from the full ∂Γ−∂Γ+ΓΓ−ΓΓ contraction. No Euclidean
continuation or frozen-time ansatz is used. A is negative in the
physical Lorentzian signature; the algebra only requires A,B nonzero.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real
noncomputable section
namespace LorentzJet

abbrev Axis := Fin 4
structure Jet where
  val : ℝ
  d : Axis→ℝ
  dd : Axis→Axis→ℝ

def base (a ar at₁ arr art att : ℝ) : Jet :=
  ⟨a,(fun i=>if i=0 then ar else if i=1 then at₁ else 0),
    (fun i j=>if i=0 then (if j=0 then arr else if j=1 then art else 0)
      else if i=1 then (if j=0 then art else if j=1 then att else 0) else 0)⟩

def angularV (r h : ℝ) : Jet := ⟨r^2*h,
  (fun i=>if i=0 then 2*r*h else if i=3 then 2*r^2*h else 0),
  (fun i j=>if i=0 then (if j=0 then 2*h else if j=3 then 4*r*h else 0)
    else if i=3 then (if j=0 then 4*r*h else if j=3 then 4*r^2*h else 0) else 0)⟩

def angularU (r : ℝ) : Jet := base (r^2) (2*r) 0 2 0 0

def metric (r h : ℝ) (B A : Jet) (i : Axis) : Jet :=
  if i=0 then B else if i=1 then A else if i=2 then angularV r h else angularU r

def num (g : Axis→Jet) (i j k : Axis) : ℝ :=
  (if i=k then (g i).d j else 0)+(if i=j then (g i).d k else 0)-(if j=k then (g j).d i else 0)
def dnum (g : Axis→Jet) (l i j k : Axis) : ℝ :=
  (if i=k then (g i).dd l j else 0)+(if i=j then (g i).dd l k else 0)-(if j=k then (g j).dd l i else 0)
def christ (g : Axis→Jet) (i j k : Axis) := num g i j k/(2*(g i).val)
def dchrist (g : Axis→Jet) (l i j k : Axis) :=
  (dnum g l i j k*(2*(g i).val)-num g i j k*(2*(g i).d l))/(2*(g i).val)^2
def ricci (g : Axis→Jet) (j k : Axis) :=
  (∑ i,(dchrist g i i j k-dchrist g k i j i))+
    ∑ i,∑ m,(christ g i i m*christ g m j k-christ g i k m*christ g m j i)

set_option maxHeartbeats 1600000 in
/-- The momentum Einstein equation has no time-lapse derivative. The
angular curvature and all arbitrary mixed second jets cancel. -/
theorem mixed_curvature (r h b br bt brr brt btt a ar at₁ arr art att : ℝ)
    (R : r≠0) (H : h≠0) (B : b≠0) (A : a≠0) :
    ricci (metric r h (base b br bt brr brt btt) (base a ar at₁ arr art att)) 0 1=bt/(r*b) := by
  norm_num [ricci,Fin.sum_univ_four,dchrist,christ,dnum,num,metric,base,angularV,angularU]
  field_simp [R,H,B,A]; ring

set_option maxHeartbeats 2200000 in
/-- Although each Ricci component depends on the time and mixed jets,
the independent diagonal combination and angular component do not. -/
theorem diagonal_curvature (r h b br bt brr brt btt a ar at₁ arr art att : ℝ)
    (R : r≠0) (H : h≠0) (B : b≠0) (A : a≠0) :
    let g:=metric r h (base b br bt brr brt btt) (base a ar at₁ arr art att)
    ricci g 0 0/b-ricci g 1 1/a=(br/b+ar/a)/(r*b) ∧
    ricci g 2 2/(r^2*h)= -1/r^2-1/(r^2*b)-(ar/a-br/b)/(2*r*b) := by
  dsimp only
  constructor <;> norm_num [ricci,Fin.sum_univ_four,dchrist,christ,dnum,num,metric,base,angularV,angularU] <;>
    field_simp [R,H,B,A] <;> ring

end LorentzJet
#print axioms LorentzJet.mixed_curvature
#print axioms LorentzJet.diagonal_curvature
end
end AdS4CFT3.Scalar.Thermal
