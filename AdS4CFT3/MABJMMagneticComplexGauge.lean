import AdS4CFT3.MABJMMagneticFullEOM
/-! Complex STU Maxwell period matrix near the physical real slice.
The square-root branch has the exact polynomial form (B.22) in
1801.03135. Under simultaneous conjugation of the scalars the
prepotential Hessian and period matrix transform by −conjugation.
The imaginary Maxwell kinetic matrix is consequently even. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Complex Matrix
open scoped BigOperators

def complexSections (x y z:ℂ)(i:Fin 4):ℂ:=
  (![ (1-x)*(1-y)*(1-z), (1-x)*(1+y)*(1+z),
    (1+x)*(1-y)*(1+z), (1+x)*(1+y)*(1-z) ] : Fin 4→ℂ) i/(2*(Real.sqrt 2:ℂ))

def complexRoot (x y z:ℂ):ℂ:=(1-x^2)*(1-y^2)*(1-z^2)/8

def complexHess (x y z:ℂ)(i j:Fin 4):ℂ:=
  if i=j then I*complexRoot x y z/(2*(complexSections x y z i)^2)
  else -I*complexRoot x y z/(2*complexSections x y z i*complexSections x y z j)

def complexContraction (x y z:ℂ)(i:Fin 4):ℂ:=
  ∑ j,((complexHess x y z i j).im:ℂ)*complexSections x y z j

def complexPeriod (x y z:ℂ)(i j:Fin 4):ℂ:=
  star (complexHess x y z i j)+2*I*complexContraction x y z i*complexContraction x y z j/
    (∑ k,complexContraction x y z k*complexSections x y z k)

theorem section_conj (x y z:ℂ)(i:Fin 4):
    complexSections (star x) (star y) (star z) i=star (complexSections x y z i):=by
  fin_cases i <;> simp [complexSections,map_div₀,map_mul,map_sub,map_add]

theorem root_conj (x y z:ℂ):complexRoot (star x) (star y) (star z)=star (complexRoot x y z):=by
  simp [complexRoot,map_div₀,map_mul,map_sub,map_pow]

theorem hess_conj (x y z:ℂ)(i j:Fin 4):
    complexHess (star x) (star y) (star z) i j= -star (complexHess x y z i j):=by
  unfold complexHess
  split_ifs <;>simp only [root_conj,section_conj] <;>simp <;>ring

theorem hess_im_even (x y z:ℂ)(i j:Fin 4):
    (complexHess (star x) (star y) (star z) i j).im=(complexHess x y z i j).im:=by
  rw [hess_conj];simp

theorem contraction_conj (x y z:ℂ)(i:Fin 4):
    complexContraction (star x) (star y) (star z) i=star (complexContraction x y z i):=by
  unfold complexContraction
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hess_im_even,section_conj]
  simp

theorem period_conj (x y z:ℂ)(i j:Fin 4):
    complexPeriod (star x) (star y) (star z) i j= -star (complexPeriod x y z i j):=by
  unfold complexPeriod
  simp only [hess_conj,contraction_conj,section_conj]
  simp [star_sum]
  ring

theorem period_im_even (x y z:ℂ)(i j:Fin 4):
    (complexPeriod (star x) (star y) (star z) i j).im=(complexPeriod x y z i j).im:=by
  rw [period_conj]
  simp

theorem period_re_odd (x y z:ℂ)(i j:Fin 4):
    (complexPeriod (star x) (star y) (star z) i j).re=-(complexPeriod x y z i j).re:=by
  rw [period_conj]
  simp

#print axioms period_im_even
#print axioms period_re_odd
end AdS4CFT3.MABJM.Magnetic
