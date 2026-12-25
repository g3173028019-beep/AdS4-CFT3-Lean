import AdS4CFT3.TwistedFlavorDoubleCoverTwoColor
/-! # A degree-four numerator computes the true rank-two fixed handle
Clearing both determinant kernels together cancels the square-root sheet
exactly. The surviving Wronskian is quadratic; its odd coefficient
vanishes under the physical four-flavor balancing condition. No
numerator is substituted on a singular reduced matter pole. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Polynomial Abelian Physical

def wrZero (Y:Four):ℂ:=Y 0+Y 1-(Y 2+Y 3)*(Y 0*Y 1)
def wrOne (Y:Four):ℂ:=2*(Y 0*Y 1*Y 2*Y 3-1)
def wrTwo (Y:Four):ℂ:=Y 2+Y 3-Y 2*Y 3*(Y 0+Y 1)
def wronskian (Y:Four)(s:ℂ):ℂ:=wrZero Y+wrOne Y*s+wrTwo Y*s^2
def wronskianPair (Y:Four)(r:ℂ):ℂ:=(wrZero Y+wrTwo Y*r)^2-wrOne Y^2*r

private theorem clear_four (n m d e u v:ℂ)(hn:n≠0)(hm:m≠0)(hd:d≠0)(he:e≠0):
    (d*e*(n*m))*(-u/n-v/m+1/d+1/e)= -u*d*e*m-v*d*e*n+n*m*e+n*m*d:=by
  field_simp [hn,hm,hd,he] <;>ring

theorem score_cleared {Y:Four}{s:ℂ}(R:reg Y s):
    (flavourPoly Y).eval s*score Y s=s*wronskian Y s:=by
  obtain ⟨N,D⟩:=R
  have a:=left_ne_zero_of_mul N;have b:=right_ne_zero_of_mul N
  have c:=left_ne_zero_of_mul D;have d:=right_ne_zero_of_mul D
  change 1-Y 2*s≠0 at a;change 1-Y 3*s≠0 at b
  change Y 0-s≠0 at c;change Y 1-s≠0 at d
  rw [eval_poly];unfold score logPrime numer denom
  rw [show ∀x y:ℂ,x*(s*y)=s*(x*y) by intro x y;ring,clear_four _ _ _ _ _ _ a b c d]
  unfold wronskian wrZero wrOne wrTwo;ring

theorem sheet_matter_square (Y:Four)(s:ℂ):
    (flavourPoly Y).eval s*(flavourPoly Y).eval (-s)=(flavourPoly (squareY Y)).eval (s^2):=by
  simp only [eval_poly,denom,numer,squareY];ring

theorem score_pair_cleared {Y:Four}{s:ℂ}(R:reg (squareY Y) (s^2)):
    (flavourPoly (squareY Y)).eval (s^2)*(score Y s*score Y (-s))= -(s^2)*wronskianPair Y (s^2):=by
  obtain ⟨p,n⟩:=(regular_both_sheets Y s).mp R
  calc
    _=((flavourPoly Y).eval s*score Y s)*((flavourPoly Y).eval (-s)*score Y (-s)):=by rw [←sheet_matter_square];ring
    _=_:=by rw [score_cleared p,score_cleared n];unfold wronskian wronskianPair;ring

theorem balanced_wronskian {Y:Four}(bal:Y 0*Y 1*Y 2*Y 3=1)(r:ℂ):
    wronskianPair Y r=(wrZero Y+wrTwo Y*r)^2:=by simp [wronskianPair,wrOne,bal]

def fixedNumerator (k:ℕ)(Y:Four):Polynomial ℂ:=
  C ((k:ℂ)^4)*flavourPoly (squareY Y)+
  C ((k:ℂ)^2)*X*((C (wrZero Y)+C (wrTwo Y)*X)^2-C (wrOne Y^2)*X)

theorem numerator_eval (k:ℕ)(Y:Four)(r:ℂ):
    (fixedNumerator k Y).eval r=(k:ℂ)^4*(flavourPoly (squareY Y)).eval r+
    (k:ℂ)^2*r*wronskianPair Y r:=by simp [fixedNumerator,wronskianPair]
theorem numerator_degree (k:ℕ)(Y:Four):(fixedNumerator k Y).natDegree≤4:=by
  unfold fixedNumerator flavourPoly;compute_degree

theorem amplitude_clearing {k:ℕ}{Y:Four}{s:ℂ}(hk:0<k)(sn:s≠0)(R:reg (squareY Y) (s^2)):
    (-(k:ℂ)^4*((flavourPoly (squareY Y)).eval (s^2)/(s^2)^2))*
      (1-score Y s*score Y (-s)/(k:ℂ)^2)= -(fixedNumerator k Y).eval (s^2)/(s^2)^2:=by
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  let p:ℂ:=(flavourPoly (squareY Y)).eval (s^2)
  let a:=score Y s*score Y (-s)
  let w:=wronskianPair Y (s^2)
  have e:p*a= -(s^2)*w:=score_pair_cleared R
  rw [numerator_eval]
  change (-(k:ℂ)^4*(p/(s^2)^2))*(1-a/(k:ℂ)^2)= -((k:ℂ)^4*p+(k:ℂ)^2*s^2*w)/(s^2)^2
  field_simp [kn,sn]
  linear_combination (norm:=ring_nf) e

theorem rank_two_handle_polynomial {k:ℕ}{Y:Four}{z:Point 1}(hk:0<k)(nz:∀u,z u≠0)
    (R:regularFour (squareY Y) (squarePoint z))(sol:∀u,fourRows k 1 (squareY Y) (squarePoint z) u=1):
    let r:=squarePoint z (high 0)/squarePoint z (low 0)
    fourHandle (2*k) 1 Y (liftPoint z)=(fixedNumerator k Y).eval r^2/r^4:=by
  intro r
  let x:=z (low 0)
  let y:=z (high 0)
  let s:=y/x
  have xn:x≠0:=nz _
  have yn:y≠0:=nz _
  have sn:s≠0:=div_ne_zero yn xn
  have rE:r=s^2:=(div_pow _ _ _).symm
  have rr:reg (squareY Y) (s^2):=rE ▸ R 0 0
  have yE:y^2=x^2*s^2:=by dsimp only [s];field_simp [xn]
  have hbase:fourHandle k 1 (squareY Y) (squarePoint z)= -(k:ℂ)^4*((flavourPoly (squareY Y)).eval (s^2)/(s^2)^2):=by
    rw [One.physical_residue sol];change residue k _ (x^2) (y^2)=_
    rw [yE,residue_ratio (pow_ne_zero 2 xn) (pow_ne_zero 2 sn)]
  rw [rE,two_color_exact k hk nz R sol,hbase,←mul_pow]
  change ((-(k:ℂ)^4*((flavourPoly (squareY Y)).eval (s^2)/(s^2)^2))*(1-score Y s*score Y (-s)/(k:ℂ)^2))^2=_
  rw [amplitude_clearing hk sn rr,div_pow];ring

#print axioms score_pair_cleared
#print axioms rank_two_handle_polynomial
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
