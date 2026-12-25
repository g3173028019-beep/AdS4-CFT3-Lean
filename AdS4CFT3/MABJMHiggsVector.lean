import AdS4CFT3.MABJMFlavorDistribution
/-! The hyperscalar's actual covariant derivative in arXiv:1801.03135
eqs. (3.3)-(3.4) is D z = d z - ig (A0-A1-A2-A3)z.
Consequently its quadratic vector mass has rank one. Here the
Maxwell metric is the derived period matrix, and the AdS radius
uses Einstein normalization (R/2 - g²P), not g-scaled units. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Matrix
open scoped BigOperators

theorem zeroth_coupling {t:ℝ}(h:|t|<1):
    -periodImag (sectionRoot t) (sections t) 0 0=((1+t)/(1-t))^3:=by
  have a:0<1-t:=by linarith [(abs_lt.mp h).2]
  have b:0<1+t:=by linarith [(abs_lt.mp h).1]
  have p:0<1-t^2:=by nlinarith [mul_pos a b]
  rw [period_diagonal _ _ (fun i=>(sections_pos h i).ne') (by unfold sectionRoot;positivity)]
  simp [sections,sectionRoot]
  field_simp [a.ne',show sqrt (2:ℝ)≠0 by positivity]
  ring_nf
  nlinarith [congrArg (fun z:ℝ=>z*(1-t^2)^3) (sq_sqrt (by norm_num:(0:ℝ)≤2))]

def massiveCharge (i:Fin 4):ℝ:=if i=0 then 1 else -1
def vectorK (t:ℝ)(i:Fin 4):ℝ:= -periodImag (sectionRoot t) (sections t) i i
def vectorMass (t X g:ℝ)(i j:Fin 4):ℝ:= (2*g^2*X/(1-X)^2)*massiveCharge i*massiveCharge j/vectorK t i

theorem IR_kinetic_entries (i:Fin 4):
    vectorK warner i=if i=0 then 1/(sqrt 3)^3 else sqrt 3:=by
  have h:|warner|<1:=abs_lt.mpr ⟨warner_range.1,warner_range.2.trans (by norm_num)⟩
  unfold vectorK
  by_cases e:i=0
  · subst i
    rw [zeroth_coupling h]
    have hh:(1+warner)/(1-warner)=1/sqrt 3:=by
      have a:0<1-warner:=by linarith [warner_range.2]
      have b:0<1+warner:=by linarith [warner_range.1]
      have s:0<sqrt (3:ℝ):=by positivity
      have q:1-warner=sqrt 3*(1+warner):=(div_eq_iff b.ne').mp warner_flavor_factor
      field_simp [a.ne',s.ne'];linarith
    rw [hh,div_pow];simp
  · rw [flavor_coupling h e,warner_flavor_factor,if_neg e]

theorem IR_massive_charge_norm:
    (∑ i:Fin 4,(massiveCharge i)^2/vectorK warner i)=4*sqrt 3:=by
  simp_rw [IR_kinetic_entries,massiveCharge]
  simp [Fin.sum_univ_four]
  have s:0<sqrt (3:ℝ):=by positivity
  field_simp [s.ne']
  nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤3)]

theorem IR_proca_mass (g:ℝ)(hg:g≠0):
    (2*g^2*(1/3)/(1-1/3)^2)*(∑ i:Fin 4,(massiveCharge i)^2/vectorK warner i)*
      (-3/(g^2*potential warner (1/3)))=4:=by
  rw [IR_massive_charge_norm,IR_potential]
  field_simp [hg,(sqrt_pos.mpr (by norm_num:(0:ℝ)<3)).ne']
  ring

def massiveVector (t:ℝ)(i:Fin 4):ℝ:=massiveCharge i/vectorK t i

theorem massive_eigenvector (t X g:ℝ)(i:Fin 4):
    (∑ j,vectorMass t X g i j*massiveVector t j)=
      (2*g^2*X/(1-X)^2)*(∑ j:Fin 4,(massiveCharge j)^2/vectorK t j)*massiveVector t i:=by
  unfold vectorMass massiveVector
  simp only [Fin.sum_univ_four]
  ring

theorem neutral_kernel (t X g:ℝ)(v:Fin 4→ℝ)(h:∑ j,massiveCharge j*v j=0)(i:Fin 4):
    ∑ j,vectorMass t X g i j*v j=0:=by
  have e:∀j,vectorMass t X g i j*v j=
      (2*g^2*X/(1-X)^2*massiveCharge i/vectorK t i)*(massiveCharge j*v j):=by
    intro j;unfold vectorMass;ring
  simp_rw [e,←Finset.mul_sum,h,mul_zero]

theorem IR_vector_dimension:
    let Δ:ℝ:=(3+sqrt 17)/2
    (Δ-1)*(Δ-2)=4 ∧ 2<Δ:=by
  dsimp
  have e:=sq_sqrt (by norm_num:(0:ℝ)≤17)
  constructor <;> nlinarith [sqrt_nonneg (17:ℝ)]

#print axioms massive_eigenvector
#print axioms neutral_kernel
#print axioms IR_vector_dimension
#print axioms IR_proca_mass
end AdS4CFT3.MABJM
