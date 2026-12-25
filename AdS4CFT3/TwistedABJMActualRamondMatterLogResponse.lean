import AdS4CFT3.TwistedABJMActualLocalPhysicalLiftResponse
import AdS4CFT3.TwistedABJMActualChemicalHolonomyLinearResponse
import AdS4CFT3.TwistedABJMFullAllGenusQuotientSum
/-! # True N² Ramond matter response on local physical lifts

For a regular actual holonomy pair with log velocities
w_x,w_y, and chemical log velocity h_a, the local
Ramond half-letter s_a has log velocity
 (h_a + w_x−w_y)/2 for a=0,1 and
 (h_a + w_y−w_x)/2 for a=2,3.
For the true Ramond letter R=s/(1−s²),
 d log R = [(1+s²)/(1−s²)] d log s.
Summing this response across EVERY original holonomy pair
gives the exact logarithmic derivative of each complete
matter product M_a. This is not a derivative of the
unweighted complete Bethe sum through a singularity. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N:ℕ}{Y H:Flavors}

def physicalHalfLetterLogRate(h:Flavors)(wx wy:ℂ)(a:Fin 4):ℂ:=
  if a.val<2 then (h a+wx-wy)/2 else (h a+wy-wx)/2

def physicalRamondLogScore(s:ℂ):ℂ:=(1+s^2)/(1-s^2)

theorem actual_half_letter_path_log_derivative
    {Ht:ℂ→Flavors}{pt qt:ℂ→ℂ}{p q wx wy:ℂ}{h:Flavors}
    (H0:Ht 0=H)(p0:pt 0=p)(q0:qt 0=q)(np:p≠0)(nq:q≠0)
    (HD:∀a:Fin 4,HasDerivAt (fun t=>Ht t a) (H a*(h a/2)) 0)
    (PD:HasDerivAt pt (p*(wx/2)) 0)(QD:HasDerivAt qt (q*(wy/2)) 0)(a:Fin 4):
    HasDerivAt (fun t=>physicalHalfRatio (Ht t) (pt t) (qt t) a)
      (physicalHalfRatio H p q a*physicalHalfLetterLogRate h wx wy a) 0:=by
  by_cases E:a.val<2
  · simp only [physicalHalfRatio,physicalHalfLetterLogRate,if_pos E]
    have F:HasDerivAt (fun t=>pt t/qt t) ((p/q)*((wx-wy)/2)) 0:=by
      have V:=PD.div QD (by rw [q0];exact nq)
      rw [p0,q0] at V
      apply V.congr_deriv
      field_simp [nq] <;>ring
    have V:=(HD a).mul F
    apply V.congr_deriv
    rw [H0,p0,q0]
    ring
  · simp only [physicalHalfRatio,physicalHalfLetterLogRate,if_neg E]
    have F:HasDerivAt (fun t=>qt t/pt t) ((q/p)*((wy-wx)/2)) 0:=by
      have V:=QD.div PD (by rw [p0];exact np)
      rw [p0,q0] at V
      apply V.congr_deriv
      field_simp [np] <;>ring
    have V:=(HD a).mul F
    apply V.congr_deriv
    rw [H0,p0,q0]
    ring

theorem actual_ramond_letter_scalar_log_derivative {st:ℂ→ℂ}{s v:ℂ}
    (S0:st 0=s)(R:1-s^2≠0)(D:HasDerivAt st (s*v) 0):
    HasDerivAt (fun t=>st t/(1-(st t)^2))
      ((s/(1-s^2))*(physicalRamondLogScore s*v)) 0:=by
  have V:=D.div ((D.pow 2).const_sub (1:ℂ)) (by change 1-(st 0)^2≠0;rw [S0];exact R)
  rw [S0] at V
  apply V.congr_deriv
  unfold physicalRamondLogScore
  simp only [Pi.pow_apply,S0,Nat.cast_ofNat,pow_one]
  field_simp [R] <;>ring

theorem actual_physical_ramond_pair_log_derivative
    {Ht:ℂ→Flavors}{pt qt:ℂ→ℂ}{p q x y wx wy:ℂ}{h:Flavors}
    (H0:Ht 0=H)(p0:pt 0=p)(q0:qt 0=q)(L:PhysicalHalfLift Y H)
    (P:p^2=x)(Q:q^2=y)(nx:x≠0)(ny:y≠0)(R:regularEdge Y x y)
    (HD:∀a:Fin 4,HasDerivAt (fun t=>Ht t a) (H a*(h a/2)) 0)
    (PD:HasDerivAt pt (p*(wx/2)) 0)(QD:HasDerivAt qt (q*(wy/2)) 0)(a:Fin 4):
    HasDerivAt (fun t=>liftedRamond (Ht t) (pt t) (qt t) a)
      (liftedRamond H p q a*(physicalRamondLogScore (physicalHalfRatio H p q a)*
        physicalHalfLetterLogRate h wx wy a)) 0:=by
  have np:p≠0:=by intro E;apply nx;rw [←P,E,zero_pow (by decide)]
  have nq:q≠0:=by intro E;apply ny;rw [←Q,E,zero_pow (by decide)]
  have nz:liftedRamond H p q a≠0:=lifted_pair_nonzero L P Q nx ny R a
  have R':1-(physicalHalfRatio H p q a)^2≠0:=by
    intro E;apply nz
    change physicalHalfRatio H p q a/(1-(physicalHalfRatio H p q a)^2)=0
    rw [E,div_zero]
  exact actual_ramond_letter_scalar_log_derivative (by rw [H0,p0,q0]) R'
    (actual_half_letter_path_log_derivative H0 p0 q0 np nq HD PD QD a)

def actualRamondMatterLogRate (H:Flavors)(p q:Fin N→ℂ)(h:Flavors)(wx wy:Fin N→ℂ)(a:Fin 4):ℂ:=
  ∑i:Fin N,∑j:Fin N,physicalRamondLogScore (physicalHalfRatio H (p i) (q j) a)*
    physicalHalfLetterLogRate h (wx i) (wy j) a

theorem actual_complete_ramond_matter_log_derivative
    {Ht:ℂ→Flavors}{pt qt:ℂ→Fin N→ℂ}{p q x y wx wy:Fin N→ℂ}{h:Flavors}
    (H0:Ht 0=H)(p0:pt 0=p)(q0:qt 0=q)(L:PhysicalHalfLift Y H)
    (P:∀i,p i^2=x i)(Q:∀j,q j^2=y j)(nx:∀i,x i≠0)(ny:∀j,y j≠0)
    (R:∀i j,regularEdge Y (x i) (y j))
    (HD:∀a:Fin 4,HasDerivAt (fun t=>Ht t a) (H a*(h a/2)) 0)
    (PD:∀i,HasDerivAt (fun t=>pt t i) (p i*(wx i/2)) 0)
    (QD:∀j,HasDerivAt (fun t=>qt t j) (q j*(wy j/2)) 0)(a:Fin 4):
    HasDerivAt (fun t=>liftedMatterProducts (Ht t) (pt t) (qt t) a)
      (liftedMatterProducts H p q a*actualRamondMatterLogRate H p q h wx wy a) 0:=by
  let f(i j:Fin N)(t:ℂ):ℂ:=liftedRamond (Ht t) (pt t i) (qt t j) a
  let d(i j:Fin N):ℂ:=physicalRamondLogScore (physicalHalfRatio H (p i) (q j) a)*
    physicalHalfLetterLogRate h (wx i) (wy j) a
  have F(i j:Fin N):HasDerivAt (f i j) (f i j 0*d i j) 0:=by
    simpa only [f,d,H0,p0,q0] using actual_physical_ramond_pair_log_derivative
      H0 (congrFun p0 i) (congrFun q0 j) L (P i) (Q j) (nx i) (ny j) (R i j) HD (PD i) (QD j) a
  have D(i:Fin N):HasDerivAt (fun t=>∏j:Fin N,f i j t) ((∏j:Fin N,f i j 0)*(∑j:Fin N,d i j)) 0:=
    finite_product_log_derivative (f i) (d i) (F i)
  have E:=finite_product_log_derivative (fun i t=>∏j:Fin N,f i j t) (fun i=>∑j:Fin N,d i j) D
  simpa only [f,d,H0,p0,q0,liftedMatterProducts,actualRamondMatterLogRate] using E

theorem actual_local_lifted_matter_response
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{z w:CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (HD:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (VD:∀u:CoeffIndex N,HasDerivAt (fun t=>zt t u) (z u*w u) 0)(a:Fin 4):
    let p:=chosenLowerGaugeLift z
    let q:=chosenUpperGaugeLift z
    let pt(t:ℂ)(i:Fin N):ℂ:=localGaugeLift (p i) (lowerTuple z i) (zt t (.inl i))
    let qt(t:ℂ)(j:Fin N):ℂ:=localGaugeLift (q j) (upperTuple z j) (zt t (.inr j))
    let Ht:=localPhysicalChemicalHalfLift H Y Yt
    HasDerivAt (fun t=>liftedMatterProducts (Ht t) (pt t) (qt t) a)
      (liftedMatterProducts H p q a*actualRamondMatterLogRate H p q h (lowerTuple w) (upperTuple w) a) 0:=by
  dsimp only
  let p:=chosenLowerGaugeLift z
  let q:=chosenUpperGaugeLift z
  let pt(t:ℂ)(i:Fin N):ℂ:=localGaugeLift (p i) (lowerTuple z i) (zt t (.inl i))
  let qt(t:ℂ)(j:Fin N):ℂ:=localGaugeLift (q j) (upperTuple z j) (zt t (.inr j))
  have p0:pt 0=p:=by
    funext i;unfold pt;rw [z0];exact localGaugeLift_at_base (R.1 i)
  have q0:qt 0=q:=by
    funext j;unfold qt;rw [z0];exact localGaugeLift_at_base (R.2.1 j)
  have P(i:Fin N):p i^2=lowerTuple z i:=chosenLowerGaugeLift_square z i
  have Q(j:Fin N):q j^2=upperTuple z j:=chosenUpperGaugeLift_square z j
  have PD(i:Fin N):HasDerivAt (fun t=>pt t i) (p i*(lowerTuple w i/2)) 0:=
    local_gauge_lift_path_log_derivative (congrFun z0 (.inl i)) (R.1 i) (VD (.inl i))
  have QD(j:Fin N):HasDerivAt (fun t=>qt t j) (q j*(upperTuple w j/2)) 0:=
    local_gauge_lift_path_log_derivative (congrFun z0 (.inr j)) (R.2.1 j) (VD (.inr j))
  exact actual_complete_ramond_matter_log_derivative (local_physical_chemical_lift_at_base Y0 ny) p0 q0 L P Q R.1 R.2.1
    (fun i j=>regular_homogeneous_edge (R.1 i) (R.2.2 i j))
    (fun b=>local_physical_chemical_lift_response Y0 ny HD b) PD QD a

#print axioms actual_physical_ramond_pair_log_derivative
#print axioms actual_complete_ramond_matter_log_derivative
#print axioms actual_local_lifted_matter_response
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
