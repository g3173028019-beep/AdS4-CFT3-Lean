import AdS4CFT3.D4FluxActualHaarSixthMoments

/-! # Concrete neutral scalar quadrupole cubic in the true round measure

Use the four actual complex coordinate radii R_j=x_{2j}²+x_{2j+1}².
The six-order real Cartesian moment formula fixes their cubic
moments. For the neutral Hermitian diagonal polarizations
A=diag(1,−1,0,0) and C=diag(1,1,−1,−1), the bare internal cubic
overlap of h_A,h_A,h_C is Area/30, derived here in the genuine
Cartesian Haar measure. This is an angular overlap only. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualNeutralQuadrupoleCubicFixture
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHaarFourthEvenMoments (integralPoly)
open D4FluxActualHaarSixthMoments (even_6 even_42 even_222)
open MvPolynomial
def e (i:Fin 4):Axis:=⟨2*i.val,by omega⟩
def o (i:Fin 4):Axis:=⟨2*i.val+1,by omega⟩
theorem e_ne_o (i j:Fin 4):e i≠o j:=by
  intro H;have E:=congrArg Fin.val H;change 2*i.val=2*j.val+1 at E;omega
theorem e_inj:Function.Injective e:=by
  intro i j H;have E:=congrArg Fin.val H;change 2*i.val=2*j.val at E
  exact Fin.ext (by omega)
theorem o_inj:Function.Injective o:=by
  intro i j H;have E:=congrArg Fin.val H;change 2*i.val+1=2*j.val+1 at E
  exact Fin.ext (by omega)
def R (i:Fin 4):P:=(X (e i))^2+(X (o i))^2
theorem R_cube (i:Fin 4):integralPoly (R i^3)=area/20:=by
  have E:R i^3=(X (e i):P)^6+(3:ℂ) • ((X (e i):P)^4*(X (o i))^2)+
      (3:ℂ) • ((X (o i):P)^4*(X (e i))^2)+(X (o i):P)^6:=by
    unfold R;simp only [smul_eq_C_mul,map_ofNat];ring
  rw [E,map_add,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    even_6,even_6,even_42 (e_ne_o i i),even_42 (Ne.symm (e_ne_o i i))]
  ring
theorem R_square_other {i j:Fin 4} (h:i≠j):integralPoly (R i^2*R j)=area/60:=by
  have E:R i^2*R j=(X (e i):P)^4*(X (e j))^2+(X (e i):P)^4*(X (o j))^2+
      (X (o i):P)^4*(X (e j))^2+(X (o i):P)^4*(X (o j))^2+
      (2:ℂ) • ((X (e i):P)^2*(X (o i))^2*(X (e j))^2)+
      (2:ℂ) • ((X (e i):P)^2*(X (o i))^2*(X (o j))^2):=by
    unfold R;simp only [smul_eq_C_mul,map_ofNat];ring
  rw [E]
  simp only [map_add,map_smul,smul_eq_mul,
    even_42 (e_inj.ne h),even_42 (e_ne_o i j),even_42 (Ne.symm (e_ne_o j i)),even_42 (o_inj.ne h),
    even_222 (e_ne_o i i) (e_inj.ne h) (Ne.symm (e_ne_o j i)),
    even_222 (e_ne_o i i) (e_ne_o i j) (o_inj.ne h)]
  ring
theorem R_three_distinct {i j k:Fin 4} (h:i≠j) (h':i≠k) (h'':j≠k):
    integralPoly (R i*R j*R k)=area/120:=by
  have E:R i*R j*R k=
      (X (e i):P)^2*(X (e j))^2*(X (e k))^2+
      (X (e i):P)^2*(X (e j))^2*(X (o k))^2+
      (X (e i):P)^2*(X (o j))^2*(X (e k))^2+
      (X (e i):P)^2*(X (o j))^2*(X (o k))^2+
      (X (o i):P)^2*(X (e j))^2*(X (e k))^2+
      (X (o i):P)^2*(X (e j))^2*(X (o k))^2+
      (X (o i):P)^2*(X (o j))^2*(X (e k))^2+
      (X (o i):P)^2*(X (o j))^2*(X (o k))^2:=by unfold R;ring
  rw [E]
  simp only [map_add,
    even_222 (e_inj.ne h) (e_inj.ne h') (e_inj.ne h''),
    even_222 (e_inj.ne h) (e_ne_o i k) (e_ne_o j k),
    even_222 (e_ne_o i j) (e_inj.ne h') (Ne.symm (e_ne_o k j)),
    even_222 (e_ne_o i j) (e_ne_o i k) (o_inj.ne h''),
    even_222 (Ne.symm (e_ne_o j i)) (Ne.symm (e_ne_o k i)) (e_inj.ne h''),
    even_222 (Ne.symm (e_ne_o j i)) (o_inj.ne h') (e_ne_o j k),
    even_222 (o_inj.ne h) (Ne.symm (e_ne_o k i)) (Ne.symm (e_ne_o k j)),
    even_222 (o_inj.ne h) (o_inj.ne h') (o_inj.ne h'')]
  ring
def hA:P:=R 0-R 1
def hC:P:=R 0+R 1-R 2-R 3
theorem actual_hA_squared_hC:integralPoly (hA^2*hC)=area/30:=by
  have H:hA^2*hC=
      R 0^3+R 1^3-R 0^2*R 1-R 1^2*R 0-R 0^2*R 2-R 1^2*R 2+
      (2:ℂ) • (R 0*R 1*R 2)-R 0^2*R 3-R 1^2*R 3+
      (2:ℂ) • (R 0*R 1*R 3):=by unfold hA hC;simp only [smul_eq_C_mul,map_ofNat];ring
  rw [H]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,
    R_cube,R_square_other (by decide: (0:Fin 4)≠1),
    R_square_other (by decide: (1:Fin 4)≠0),
    R_square_other (by decide: (0:Fin 4)≠2),
    R_square_other (by decide: (1:Fin 4)≠2),
    R_square_other (by decide: (0:Fin 4)≠3),
    R_square_other (by decide: (1:Fin 4)≠3),
    R_three_distinct (by decide: (0:Fin 4)≠1) (by decide: (0:Fin 4)≠2) (by decide: (1:Fin 4)≠2),
    R_three_distinct (by decide: (0:Fin 4)≠1) (by decide: (0:Fin 4)≠3) (by decide: (1:Fin 4)≠3)]
  ring
end AdS4CFT3.D4FluxActualNeutralQuadrupoleCubicFixture
#print axioms AdS4CFT3.D4FluxActualNeutralQuadrupoleCubicFixture.actual_hA_squared_hC
