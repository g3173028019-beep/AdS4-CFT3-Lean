import AdS4CFT3.TwistedFlavorFourCurvature
/-! # Uniform coercivity of the full four-channel Hessian at a simple wall
The pure angular curvature does not disappear if its singular summand is
approached tangentially. An explicit rational estimate handles both signs
of each individual cosine. It is uniform up to either open-chamber boundary
and at arbitrarily large radial separation. -/
noncomputable section
namespace AdS4CFT3.TwistedFlavorDissipation
open Real
theorem den_form (c C u:ℝ):den c C u=(c-u)^2+(C-1)*(C+1-2*u*c):=by unfold den;ring
private theorem unit_product {x y:ℝ}(hx:|x|≤1)(hy:|y|≤1):|x*y|≤1:=by rw [abs_mul];simpa using mul_le_mul hx hy (abs_nonneg y) zero_le_one
private theorem bounded_sq {x:ℝ}(hx:|x|≤1):x^2≤1:=by have h:=abs_le.mp hx;nlinarith only [mul_nonneg (show 0≤1-x by linarith [h.2]) (show 0≤1+x by linarith [h.1])]
theorem rational_floor {a b u C m:ℝ}(a0:|a|≤1)(b0:|b|≤1)(u0:|u|≤1)(lo: -a≤u)(hi:u≤b)(c0:1≤C)
    (m0:0≤m)(m1:m≤1)(mm:m≤1+a*b):
    m*(den (-a) C u*den b C u)≤70*C*cubic a b C u:=by
  let x:=a+u;let y:=b-u;let t:=C-1
  have xp:0≤x:=by dsimp [x];linarith
  have yp:0≤y:=sub_nonneg.mpr hi
  have xu:x≤2:=by dsimp [x];linarith [(abs_le.mp a0).2,(abs_le.mp u0).2]
  have yu:y≤2:=by dsimp [y];linarith [(abs_le.mp b0).2,(abs_le.mp u0).1]
  have ux:=abs_le.mp (unit_product u0 a0);have uy:=abs_le.mp (unit_product u0 b0)
  have tp:0≤t:=sub_nonneg.mpr c0
  have da:den (-a) C u=x^2+t*(C+1+2*u*a):=by unfold x t;rw [den_form];ring
  have db:den b C u=y^2+t*(C+1-2*u*b):=by unfold y t;rw [den_form]
  have ab:=abs_le.mp (unit_product a0 b0)
  have cub:=cubic_remainder a b C u
  change cubic a b C u=x*y+t*(C^2+C-u^2+a*b) at cub
  have cu:0≤cubic a b C u:=by rw [cub];exact add_nonneg (mul_nonneg xp yp) (mul_nonneg tp (by nlinarith [bounded_sq u0,sq_nonneg (C-1)]))
  have d0:0≤den (-a) C u:=by rw [da];exact add_nonneg (sq_nonneg _) (mul_nonneg tp (by linarith [ux.1]))
  have e0:0≤den b C u:=by rw [db];exact add_nonneg (sq_nonneg _) (mul_nonneg tp (by linarith [uy.2]))
  rcases le_or_gt C 2 with h|h
  · have t1:t≤1:=by unfold t;linarith
    have A:den (-a) C u≤x^2+5*t:=by rw [da];nlinarith only [mul_nonneg tp (show 0≤5-(C+1+2*u*a) by linarith [ux.2])]
    have B:den b C u≤y^2+5*t:=by rw [db];nlinarith only [mul_nonneg tp (show 0≤5-(C+1-2*u*b) by linarith [uy.1])]
    have pr:=mul_le_mul A B e0 (by positivity)
    have xx:x^2≤4:=by nlinarith [mul_nonneg (show 0≤2-x by linarith) (show 0≤2+x by linarith)]
    have yy:y^2≤4:=by nlinarith [mul_nonneg (show 0≤2-y by linarith) (show 0≤2+y by linarith)]
    have xy:x*y≤4:=by nlinarith [mul_le_mul xu yu yp (by norm_num:0≤(2:ℝ))]
    have bound:den (-a) C u*den b C u≤4*(x*y)+65*t:=by
      nlinarith only [pr,mul_nonneg (mul_nonneg xp yp) (sub_nonneg.mpr xy),mul_nonneg tp (sub_nonneg.mpr xx),mul_nonneg tp (sub_nonneg.mpr yy),mul_nonneg tp (sub_nonneg.mpr t1)]
    have l:x*y+t*m≤cubic a b C u:=by
      rw [cub];gcongr;nlinarith only [mm,bounded_sq u0,c0,sq_nonneg (C-1)]
    have mb:=mul_le_mul_of_nonneg_left bound m0
    nlinarith only [mb,l,mul_nonneg (mul_nonneg xp yp) (sub_nonneg.mpr m1),mul_nonneg (sub_nonneg.mpr c0) cu,mul_nonneg tp m0,mul_nonneg xp yp]
  · have bound(c:ℝ)(hc:|c|≤1):den c C u≤3*C^2:=by
      have p:=abs_le.mp (unit_product u0 hc);unfold den
      nlinarith only [mul_nonneg (show 0≤C by linarith) (show 0≤1+u*c by linarith [p.1]),bounded_sq u0,bounded_sq hc,sq_nonneg (C-1),h.le]
    have bnd:=mul_le_mul (bound (-a) (by simpa using a0)) (bound b b0) e0 (by positivity)
    have hc:C^3/2≤cubic a b C u:=by
      have tl:C/2≤t:=by unfold t;linarith
      have h':C^2≤C^2+C-u^2+a*b:=by nlinarith only [h.le,bounded_sq u0,ab.1]
      have prod:=mul_le_mul tl h' (sq_nonneg C) tp
      nlinarith only [prod,cub,mul_nonneg xp yp]
    have posC:0≤C:=by linarith
    have mul:=mul_le_mul_of_nonneg_left hc posC
    have mprod:=mul_le_mul_of_nonneg_right m1 (mul_nonneg d0 e0)
    nlinarith only [mprod,bnd,mul,sq_nonneg (C^2)]
#print axioms rational_floor
end AdS4CFT3.TwistedFlavorDissipation
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Chamber Chamber.Homotopy Independent AdS4CFT3.TwistedFlavorDissipation
theorem den_eq (c s q:ℝ):Complex.normSq (pole c (sa s q))=den c (Real.cosh s) (Real.sin q):=by
  rw [Complex.normSq_apply,pole_re,pole_im];unfold den
  linear_combination (Real.sinh s)^2*(Real.sin_sq_add_cos_sq q)+((Real.sin q)^2-1)*(Real.cosh_sq_sub_sinh_sq s)
theorem curv_rational {p:Region}{q:ℝ}(h:Independent.allowed p q)(s:ℝ):
    Vcurv p q s=Real.cos q*(a p+b p)*cubic (a p) (b p) (Real.cosh s) (Real.sin q)/
      (den (-a p) (Real.cosh s) (Real.sin q)*den (b p) (Real.cosh s) (Real.sin q)):=by
  rw [Vcurv,coeff,Complex.sub_im,part_im,part_im,den_eq,den_eq]
  obtain ⟨u,d⟩:=pole_regular h s
  have P:=Complex.normSq_pos.mpr u;have D:=Complex.normSq_pos.mpr d;rw [den_eq] at P D
  field_simp [P.ne',D.ne'];linear_combination (cos q)*combined_identity (a p) (b p) (cosh s) (sin q)
theorem genuine_curv_floor {p:Region}{q s m:ℝ}(h:Independent.allowed p q)(m0:0≤m)(m1:m≤1)(mm:m≤1+a p*b p)(hs:0≤s):
    (cos q*(a p+b p)*m/70)*exp (-s)≤Vcurv p q s:=by
  let C:=cosh s;let u:=sin q;let A:=a p;let B:=b p;let γ:=cos q*(A+B)
  have pos:0<γ:=mul_pos (Real.cos_pos_of_mem_Ioo (angles h)) (sumpos p)
  have C0:1≤C:=Real.one_le_cosh s
  have cp:0<C:=by linarith
  obtain ⟨uu,dd⟩:=pole_regular h s
  let d:=den (-A) C u*den B C u
  have d0:0<d:=mul_pos ((den_eq _ s q) ▸ Complex.normSq_pos.mpr dd) ((den_eq _ s q) ▸ Complex.normSq_pos.mpr uu)
  let P:=cubic A B C u
  have z:m*d≤70*C*P:=rational_floor (abs_a_le p) (abs_b_le p) (abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩) (sin_range h).1.le (sin_range h).2.le C0 m0 m1 mm
  have cz:C≤exp s:=by change cosh s≤_;rw [Real.cosh_eq];linarith [Real.exp_le_exp.mpr (show -s≤s by linarith)]
  have ce:exp (-s)≤C⁻¹:=by rw [Real.exp_neg];exact inv_anti₀ cp cz
  rw [curv_rational h s];change γ*m/70*exp (-s)≤γ*P/d
  apply (mul_le_mul_of_nonneg_left ce (show 0≤γ*m/70 by positivity)).trans
  rw [←div_eq_mul_inv,div_le_div_iff₀ cp d0]
  have zz:=mul_le_mul_of_nonneg_left z pos.le;nlinarith only [zz]
#print axioms genuine_curv_floor
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
