import AdS4CFT3.MABJMGoldstone
/-! The UV point has all eight real scalars before Higgsing. The
same actual complex potential and jet algebra yield m²L_UV²=−2
for every vector and hypermultiplet direction simultaneously.
Use X=|z|²=(d²+e²)r² for the two hyper components, not an
independent linear fluctuation of the nonregular X-coordinate. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter QJet
open scoped Topology

def UVx (d e:ℝ):QJet:=QJet.add (QJet.sq (QJet.affine 0 d)) (QJet.sq (QJet.affine 0 e))
def UVN (A B C a b c d e:ℝ):QJet:=
  qNum (QJet.affine 0 A) (QJet.affine 0 B) (QJet.affine 0 C)
    (QJet.affine 0 a) (QJet.affine 0 b) (QJet.affine 0 c) (UVx d e)
def UVD (A B C a b c d e:ℝ):QJet:=
  qDen (QJet.affine 0 A) (QJet.affine 0 B) (QJet.affine 0 C)
    (QJet.affine 0 a) (QJet.affine 0 b) (QJet.affine 0 c) (UVx d e)

theorem UVN_eval (A B C a b c d e r:ℝ):
    (UVN A B C a b c d e).eval r=complexNum (A*r) (B*r) (C*r) (a*r) (b*r) (c*r) ((d*r)^2+(e*r)^2):=by
  simp [UVN,UVx,qNum,qNorm,complexNum,norm2]

theorem UVD_eval (A B C a b c d e r:ℝ):
    (UVD A B C a b c d e).eval r=complexDen (A*r) (B*r) (C*r) (a*r) (b*r) (c*r) ((d*r)^2+(e*r)^2):=by
  simp [UVD,UVx,qDen,qNorm,complexDen,norm2]

theorem UVN_coeffs (A B C a b c d e:ℝ):
    (UVN A B C a b c d e).v0= -6 ∧
    (UVN A B C a b c d e).v1=0 ∧
    (UVN A B C a b c d e).v2=2*allQ A B C a b c+8*(d^2+e^2):=by
  norm_num [UVN,UVx,qNum,qNorm,QJet.sq,QJet.mul,QJet.add,QJet.sub,QJet.neg,QJet.constant,QJet.affine,allQ,chargeNorm]
  ring

theorem UVD_coeffs (A B C a b c d e:ℝ):
    (UVD A B C a b c d e).v0=1 ∧
    (UVD A B C a b c d e).v1=0 ∧
    (UVD A B C a b c d e).v2= -allQ A B C a b c-2*(d^2+e^2):=by
  norm_num [UVD,UVx,qDen,qNorm,QJet.sq,QJet.mul,QJet.add,QJet.sub,QJet.neg,QJet.constant,QJet.affine,allQ,chargeNorm]
  ring

theorem UV_complete_hessian (A B C a b c d e:ℝ):
    Tendsto (fun r=>(complexPotential (A*r) (B*r) (C*r) (a*r) (b*r) (c*r) ((d*r)^2+(e*r)^2)+6)/r^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-4*(allQ A B C a b c+d^2+e^2))):=by
  obtain ⟨n0,n1,n2⟩:=UVN_coeffs A B C a b c d e
  obtain ⟨d0,d1,d2⟩:=UVD_coeffs A B C a b c d e
  have h:(UVD A B C a b c d e).v0≠0:=by rw [d0];norm_num
  have h1:(UVN A B C a b c d e).v1*(UVD A B C a b c d e).v0-
     (UVN A B C a b c d e).v0*(UVD A B C a b c d e).v1=0:=by rw [n1,d1];ring
  have L:=QJet.ratio_stationary (UVN A B C a b c d e) (UVD A B C a b c d e) h h1
  simp only [UVN_eval,UVD_eval,n0,n2,d0,d2] at L
  convert L using 2 <;> simp [complexPotential] <;> ring

theorem UV_mass_all {A B C a b c d e:ℝ}(h:allQ A B C a b c+d^2+e^2≠0):
    Tendsto (fun r=>(complexPotential (A*r) (B*r) (C*r) (a*r) (b*r) (c*r) ((d*r)^2+(e*r)^2)+6)/
      (r^2*(2*(allQ A B C a b c+d^2+e^2)))) (𝓝[≠] (0:ℝ)) (𝓝 (-2)):=by
  convert (UV_complete_hessian A B C a b c d e).div_const (2*(allQ A B C a b c+d^2+e^2)) using 1
  · funext r;rw [div_div]
  · field_simp [h];norm_num

#print axioms UV_complete_hessian
#print axioms UV_mass_all
end AdS4CFT3.MABJM
