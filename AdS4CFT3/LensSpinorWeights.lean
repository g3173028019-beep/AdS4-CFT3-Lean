import AdS4CFT3.LensSpinorSections
/-! Explicit nonzero charged spinor KK modes, not merely a conditional
jet equation. A polarized holomorphic monomial multiplies an occupied
Fock spinor; the ambient Dirac derivative annihilates it. Orbifold
levels and the allowed Weyl chirality are tracked independently. -/
noncomputable section
namespace AdS4CFT3.LensSpinorWeights
open ABJM HopfClifford HopfSpinCover SphereSpinConnection SphereKillingCurrent RoundSevenDirac SevenSpinorLadder
open SevenSpinPolynomials SevenDiracOrbifold SpinorFischerSplit LensSpinorSections MvPolynomial Gravity
def ket (s:State):Spinor:=Pi.single s 1
def z (j:Slot):P:=X (j,false)+C Complex.I*X (j,true)
def coord (j:Slot) (n:Vec):ℂ:=⟨n (j,false),n (j,true)⟩
def wave (d:ℕ) (j:Slot) (s:State):SevenSpinPolynomials.Field:=scalarSpinor (z j^d) (ket s)

theorem eval_z (j:Slot) (n:Vec):scalar n (z j)=coord j n:=by
  apply Complex.ext <;> simp [scalar,z,coord]
theorem eval_wave (d:ℕ) (j:Slot) (s:State) (n:Vec):value n (wave d j s)=coord j n^d • ket s:=by
  funext a;change eval _ (C _*z j ^ d)=_;rw [map_mul,eval_C,map_pow];change _*(scalar n (z j))^d=_
  rw [eval_z];exact mul_comm _ _
theorem hom_wave (d:ℕ) (j:Slot) (s:State):Hom d (wave d j s):=by
  apply scalar_hom
  have h:(z j).IsHomogeneous 1:=(isHomogeneous_X ℂ (j,false)).add ((isHomogeneous_X ℂ (j,true)).C_mul _)
  simpa using h.pow d
theorem ch_wave (d:ℕ) (j:Slot) (s:State):Chiral (bit s) (wave d j s):=by
  intro a ha;have ne:a≠s:=fun e=>ha (congrArg bit e);simp [wave,scalarSpinor,ket,Pi.single_apply,ne,Ne.symm ne]

theorem annihilates (j:Slot) (s:State) (h:j∈s):gamma (j,false) (ket s)+Complex.I • gamma (j,true) (ket s)=0:=by
  have tab:∀(j:Slot) (s w:State),j∈s→toggle j w=s→ occupancy j w=1:=by decide
  funext w;by_cases e:toggle j w=s
  · simp [gamma,ket,Pi.single_apply,e,Ne.symm,phase,oscSign,tab j s w h e,smul_eq_mul,←mul_assoc,Complex.I_sq]
  · simp [gamma,ket,Pi.single_apply,e,Ne.symm e]

theorem dz (j:Slot) (i:Axis):pderiv i (z j)=(if i=(j,false) then 1 else 0)+(if i=(j,true) then C Complex.I else 0):=by
  rcases i with ⟨l,b⟩;cases b <;> by_cases e:l=j <;> simp [z,pderiv_C_mul,pderiv_X,Pi.single_apply,e,eq_comm]
theorem flat (d:ℕ) (j:Slot) (s:State) (h:j∈s):dirac (wave d j s)=0:=by
  apply SevenSpinPolynomials.ext;intro n;rw [value_dirac,value_zero]
  let c:ℂ:=(d:ℂ)*coord j n^(d-1)
  have ej (a:Axis):jet (wave d j s) n a=
      (if a=(j,false) then c • ket s else 0)+(if a=(j,true) then (c*Complex.I) • ket s else 0):=by
    funext w;change eval _ (pderiv a (C _*z j^d))=_
    rw [pderiv_C_mul,pderiv_pow,dz];simp only [map_mul,eval_C,map_natCast,map_pow,map_add]
    change _*(d*scalar n (z j)^(d-1)*(eval _ _ + eval _ _))=_
    rw [eval_z];by_cases e:a=(j,false) <;> by_cases f:a=(j,true) <;>
      simp [e,f,c,smul_eq_mul] <;> ring
  unfold ambient;simp_rw [ej,map_add];rw [Finset.sum_add_distrib]
  simp_rw [apply_ite (gamma _),map_smul,map_zero];rw [Finset.sum_ite_eq',Finset.sum_ite_eq'];simp only [Finset.mem_univ,if_true]
  rw [←smul_smul c Complex.I,←smul_add,annihilates _ _ h,smul_zero]

theorem coord_rotate (g:Circle) (j:Slot) (n:Vec):coord j (rotate g n)=(g:ℂ)*coord j n:=by
  apply Complex.ext <;> simp [coord,rotate,Complex.mul_re,Complex.mul_im] <;> ring
theorem twist_ket (t:ℤ) (g:Circle) (s:State):twisted t g (ket s)=(g:ℂ)^(t+weight s) • ket s:=by
  funext a;by_cases e:a=s
  · subst a;simp [twisted,spinLift,ket,zpow_add₀ (Circle.coe_ne_zero g)]
  · simp [twisted,spinLift,ket,Pi.single_apply,e,Ne.symm e]

theorem deck_iff (k d:ℕ) [NeZero k] (t:ℤ) (j:Slot) (s:State):
    Deck k t (wave d j s) ↔ (k:ℤ)∣((d:ℤ)-(t+weight s)):=by
  have norm:coord j (axis (j,false))=1:=by apply Complex.ext <;> simp [coord,axis]
  rw [←residual_int_character_iff]
  constructor
  · intro h g;have e:=h g (axis (j,false))
    rw [eval_wave,eval_wave,coord_rotate,norm,mul_one,one_pow,one_smul,twist_ket] at e
    have m:=congrFun e s;simp [ket] at m
    rw [zpow_sub₀ (Circle.coe_ne_zero _),zpow_natCast,m,div_self (zpow_ne_zero _ (Circle.coe_ne_zero _))]
  · intro h g n;rw [eval_wave,eval_wave,coord_rotate,mul_pow,map_smul,twist_ket,smul_smul]
    have e:=h g;rw [zpow_sub₀ (Circle.coe_ne_zero _),zpow_natCast,div_eq_one_iff_eq (zpow_ne_zero _ (Circle.coe_ne_zero _))] at e
    rw [e,mul_comm]

def axisPoint (j:Slot):SevenSphere:=⟨EuclideanSpace.single j 1,by simp [mem_sphere_zero_iff_norm]⟩
theorem normal_axis (j:Slot):LensKillingSpinors.normal (axisPoint j)=axis (j,false):=by
  funext ⟨l,b⟩;rcases eq_or_ne l j with rfl|e
  · cases b <;> simp [axisPoint,LensKillingSpinors.normal,SphereAtlas.coords,axis,EuclideanSpace.single,PiLp.single_apply]
  · cases b <;> simp [axisPoint,LensKillingSpinors.normal,SphereAtlas.coords,axis,EuclideanSpace.single,PiLp.single_apply,e,Ne.symm e]
theorem evaluated_nonzero (d:ℕ) (j:Slot) (s:State):value (LensKillingSpinors.normal (axisPoint j)) (wave d j s)≠0:=by
  rw [normal_axis,eval_wave,show coord j (axis (j,false))=1 by apply Complex.ext <;> simp [coord,axis],one_pow,one_smul]
  intro h;have e:=congrFun h s;simpa [ket] using e

end AdS4CFT3.LensSpinorWeights
#print axioms AdS4CFT3.LensSpinorWeights.flat
#print axioms AdS4CFT3.LensSpinorWeights.deck_iff

