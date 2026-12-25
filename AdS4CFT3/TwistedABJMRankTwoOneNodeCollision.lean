import AdS4CFT3.TwistedABJMPureWeylCollisionExclusion
/-! # Actual rank-two single-node Weyl-collision equations
At a matter-regular quotient zero with one repeated node,
the other node must have distinct roots. Divide out the
common Chern-Simons holonomy power in the original rows.
Writing r and s for the actual two ratios, a lower collision
requires τ r^k M(r)=M(s), τ s^k M(s)=M(r),
and t(r)+t(s)=k, where M is the actual matter ratio and t
its logarithmic tangent. For an upper collision the two
matter ratios are exchanged and the tangent sum is −k.
In both cases (rs)^k=τ⁻²; no spurious reduced solutions
are declared genuine without the original quotient equations. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex

theorem lower_collision_divide_rows {X a b r τ:ℂ}{k:ℕ}
    (nX:X≠0)(na:a≠0)(L:X^k*(a*b)=1)(U:τ*((X*r)^k*(a*a))=1):
    τ*r^k*a=b:=by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ nX) na)
  calc
    X^k*a*(τ*r^k*a)=τ*((X*r)^k*(a*a)):=by rw [mul_pow];ring
    _=1:=U
    _=X^k*a*b:=by rw [mul_assoc,L]

theorem upper_collision_divide_rows {X a b r τ:ℂ}{k:ℕ}
    (nX:X≠0)(na:a≠0)(L:X^k*(a*a)=1)(U:τ*((X*r)^k*(a*b))=1):
    τ*r^k*b=a:=by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ nX) na)
  calc
    X^k*a*(τ*r^k*b)=τ*((X*r)^k*(a*b)):=by rw [mul_pow];ring
    _=1:=U
    _=X^k*a*a:=by rw [mul_assoc,L]

theorem two_ratio_product {r s τ a b:ℂ}{k:ℕ}(na:a≠0)(nb:b≠0)
    (E:τ*r^k*a=b)(F:τ*s^k*b=a):
    τ^2*(r*s)^k=1:=by
  apply mul_left_cancel₀ (mul_ne_zero na nb)
  calc
    a*b*(τ^2*(r*s)^k)=(τ*r^k*a)*(τ*s^k*b):=by rw [mul_pow];ring
    _=a*b*1:=by rw [E,F];ring

theorem rank_two_lower_repeated_ratio_equations {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 2)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    (C:lowerTuple z 0=lowerTuple z 1):
    let r:=upperTuple z 0/lowerTuple z 0
    let s:=upperTuple z 1/lowerTuple z 0
    r≠s∧τ*r^k*matter Y r=matter Y s∧τ*s^k*matter Y s=matter Y r∧
      tangentEdge Y r+tangentEdge Y s=(k:ℂ)∧τ^2*(r*s)^k=1:=by
  let x:=lowerTuple z 0
  let r:=upperTuple z 0/x
  let s:=upperTuple z 1/x
  let a:=matter Y r
  let b:=matter Y s
  have nx:x≠0:=R.1 0
  have na:a≠0:=torus_matter_nz Y r (R.2.2 0 0) ny
  have nb:b≠0:=torus_matter_nz Y s (R.2.2 0 1) ny
  have S:=zero_quotient_recovers_original ny B z R Q
  have D:Function.Injective (upperTuple z):=
    (rank_two_quotient_at_least_one_node_distinct hk ny B z R Q).resolve_left
      (fun H=>(by decide:(0:Fin 2)≠1) (H C))
  have eqr:x*r=upperTuple z 0:=by unfold r;field_simp [nx]
  have eqs:x*s=upperTuple z 1:=by unfold s;field_simp [nx]
  have L:x^k*(a*b)=1:=by simpa only [lowRow,Fin.prod_univ_two,x,r,s,a,b] using S.1 0
  have U:τ*((x*r)^k*(a*a))=1:=by
    rw [eqr]
    simpa only [highRow,Fin.prod_univ_two,←C,x,r,a] using S.2 0
  have V:τ*((x*s)^k*(b*b))=1:=by
    rw [eqs]
    simpa only [highRow,Fin.prod_univ_two,←C,x,s,b] using S.2 1
  have U0:=lower_collision_divide_rows nx na L U
  have L':x^k*(b*a)=1:=by rw [mul_comm b a,L]
  have V0:=lower_collision_divide_rows nx nb L' V
  have T:=lower_repeated_root_true_log_condition ny B z R Q (by decide:(0:Fin 2)≠1) C
  rw [Fin.sum_univ_two] at T
  exact ⟨fun e=>(by decide:(0:Fin 2)≠1) (D (by
      have E:r=s:=e
      rw [←eqr,←eqs,E])),
    U0,V0,T.symm,two_ratio_product na nb U0 V0⟩

theorem rank_two_upper_repeated_ratio_equations {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 2)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    (C:upperTuple z 0=upperTuple z 1):
    let r:=upperTuple z 0/lowerTuple z 0
    let s:=upperTuple z 0/lowerTuple z 1
    r≠s∧τ*r^k*matter Y s=matter Y r∧τ*s^k*matter Y r=matter Y s∧
      tangentEdge Y r+tangentEdge Y s=-(k:ℂ)∧τ^2*(r*s)^k=1:=by
  let x:=lowerTuple z 0
  let y:=lowerTuple z 1
  let u:=upperTuple z 0
  let r:=u/x
  let s:=u/y
  let a:=matter Y r
  let b:=matter Y s
  have nx:x≠0:=R.1 0
  have ny':y≠0:=R.1 1
  have nu:u≠0:=R.2.1 0
  have na:a≠0:=torus_matter_nz Y r (R.2.2 0 0) ny
  have nb:b≠0:=torus_matter_nz Y s (R.2.2 1 0) ny
  have S:=zero_quotient_recovers_original ny B z R Q
  have D:Function.Injective (lowerTuple z):=
    (rank_two_quotient_at_least_one_node_distinct hk ny B z R Q).resolve_right
      (fun H=>(by decide:(0:Fin 2)≠1) (H C))
  have eqr:x*r=u:=by unfold r;field_simp [nx]
  have eqs:y*s=u:=by unfold s;field_simp [ny']
  have L:x^k*(a*a)=1:=by simpa only [lowRow,Fin.prod_univ_two,←C,x,r,a,u] using S.1 0
  have L':y^k*(b*b)=1:=by simpa only [lowRow,Fin.prod_univ_two,←C,y,s,b,u] using S.1 1
  have U:τ*(u^k*(a*b))=1:=by simpa only [highRow,Fin.prod_univ_two,x,y,u,r,s,a,b] using S.2 0
  have U'':τ*((x*r)^k*(a*b))=1:=by rw [eqr];exact U
  have U0:=upper_collision_divide_rows nx na L U''
  have U':τ*((y*s)^k*(b*a))=1:=by rw [eqs,mul_comm b a];exact U
  have V0:=upper_collision_divide_rows ny' nb L' U'
  have T:=upper_repeated_root_true_log_condition ny B z R Q (by decide:(0:Fin 2)≠1) C
  rw [Fin.sum_univ_two] at T
  have J:tangentEdge Y r+tangentEdge Y s=-(k:ℂ):=by linear_combination T
  exact ⟨fun e=>(by decide:(0:Fin 2)≠1) (D (by
      have es:r=s:=e
      have E:x*r=y*r:=calc
        x*r=u:=eqr
        _=y*s:=eqs.symm
        _=y*r:=by rw [es]
      exact (mul_right_cancel₀ (div_ne_zero nu nx) E))),
    U0,V0,J,two_ratio_product nb na U0 V0⟩

#print axioms rank_two_lower_repeated_ratio_equations
#print axioms rank_two_upper_repeated_ratio_equations
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
