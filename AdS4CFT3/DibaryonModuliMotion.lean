import AdS4CFT3.DibaryonAngularAverage
import AdS4CFT3.DibaryonHyperplanes
import AdS4CFT3.ProjectiveMovingChart
/-! Genuine local collective coordinates of a wrapped CP² at every
linear projective hyperplane in CP³. A transverse complex covector
gives a varying hyperplane, not a prescribed normal speed profile. -/
noncomputable section
set_option maxHeartbeats 1350000
namespace AdS4CFT3.DibaryonModuliMotion
open DibaryonHyperplanes DibaryonAngularAverage ToricLift HopfMetric Module
open scoped BigOperators ComplexConjugate LinearAlgebra.Projectivization
structure Frame (x:Mods) where
  coord:E 2≃ₗᵢ[ℂ]ker x
  n:E 3
  unit:‖n‖=1
  perp:∀w:ker x,inner ℂ w.val n=0
def atModulus (x:Mods):Frame x:=by
  have all:finrank ℂ (E 3)=4:=by simp [E]
  have dr:finrank ℂ (ker x)=3:=by have A:=(ker x).finrank_quotient_add_finrank;rw [ker_codim,all] at A;omega
  have dn:finrank ℂ (ker x)ᗮ=1:=by have A:=(ker x).finrank_add_finrank_orthogonal;omega
  have un:= (finrank_pos_iff_exists_ne_zero (R:=ℂ) (M:=(ker x)ᗮ)).mp (by omega)
  let n:=Classical.choose un
  have hn:n≠0:=Classical.choose_spec un
  let u:(ker x)ᗮ:=NormedSpace.normalize n
  let F:OrthonormalBasis (Fin 3) ℂ (ker x):=(stdOrthonormalBasis ℂ _).reindex (finCongr dr)
  exact ⟨F.repr.symm,u.val,(show ‖u‖=1 from NormedSpace.norm_normalize (x:=n) hn),fun w=>u.property _ w.property⟩
def testL (c:Fin 3→ℂ):E 2→ₗ[ℂ]ℂ where
  toFun:=test c
  map_add' w v:=by simp [test,PiLp.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' s w:=by simp [test,PiLp.smul_apply,Finset.mul_sum,mul_left_comm]
def shell {x:Mods} (F:Frame x):E 2→ₗ[ℂ]E 3:=(ker x).subtype.comp F.coord.toLinearMap
def tilt {x:Mods} (F:Frame x) (c:Fin 3→ℂ):E 2→ₗ[ℂ]E 3:=
  shell F-(LinearMap.toSpanSingleton ℂ (E 3) F.n).comp (testL c)
theorem tilt_eq {x:Mods} (F:Frame x) (c:Fin 3→ℂ) (w:E 2):tilt F c w=(F.coord w).val-test c w • F.n:=rfl
theorem tilt_inj {x:Mods} (F:Frame x) (c:Fin 3→ℂ):Function.Injective (tilt F c):=by
  apply LinearMap.ker_eq_bot.mp;apply eq_bot_iff.mpr
  intro w hw;change w=0
  have e:(F.coord w).val=test c w • F.n:=sub_eq_zero.mp hw
  have i:inner ℂ (F.coord w).val (F.coord w).val=0:=calc
    _=inner ℂ (F.coord w).val (test c w • F.n):=congrArg (inner ℂ (F.coord w).val) e
    _=0:=by rw [inner_smul_right,F.perp,mul_zero]
  exact F.coord.injective ((Subtype.ext (inner_self_eq_zero.mp i)).trans (map_zero F.coord).symm)
theorem brane {x:Mods} (F:Frame x) (c:Fin 3→ℂ):∃! y:Mods,ker y=LinearMap.range (tilt F c):=by
  apply all_hyperplanes
  have dr:=LinearMap.finrank_range_of_inj (tilt_inj F c)
  have A:=(LinearMap.range (tilt F c)).finrank_quotient_add_finrank
  rw [dr] at A;simp [E] at A;omega
theorem original {x:Mods} (F:Frame x):LinearMap.range (tilt F 0)=ker x:=by
  have e:∀w:E 2,tilt F 0 w=(F.coord w).val:=by intro w;rw [tilt_eq];simp [test]
  ext w;constructor
  · rintro ⟨v,rfl⟩;rw [e];exact (F.coord v).property
  · intro hw;obtain ⟨v,h⟩:=F.coord.surjective ⟨w,hw⟩;exact ⟨v,(e v).trans (congrArg Subtype.val h)⟩
def normal {x:Mods} (F:Frame x) (c:Fin 3→ℂ) (w:E 2):E 3:=(-test c w) • F.n
theorem speed {x:Mods} (F:Frame x) (c:Fin 3→ℂ) (w:E 2):
    HasDerivAt (fun r:ℝ=>tilt F ((r:ℂ) • c) w) (normal F c w) 0:=by
  have e (r:ℝ):tilt F ((r:ℂ) • c) w=(F.coord w).val+r • normal F c w:=by
    rw [tilt_eq,normal,←Complex.coe_smul (r:ℝ),smul_smul]
    have t:test ((r:ℂ) • c) w=(r:ℂ)*test c w:=by simp [test,Pi.smul_apply,Finset.mul_sum,mul_assoc]
    rw [t,mul_neg,neg_smul,sub_eq_add_neg]
  simp_rw [e];simpa using ((hasDerivAt_id (0:ℝ)).smul_const (normal F c w)).const_add (F.coord w).val
theorem horizontal {x:Mods} (F:Frame x) (c:Fin 3→ℂ) (w z:E 2):
    inner ℂ (F.coord w).val (normal F c z)=0:=by rw [normal,inner_smul_right,F.perp,mul_zero]
theorem normal_gram {x:Mods} (F:Frame x) (c d:Fin 3→ℂ) (w:E 2):
    inner ℂ (normal F c w) (normal F d w)=conj (test c w)*test d w:=by
  rw [normal,normal,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,F.unit];simp
theorem fs_speed {x:Mods} (F:Frame x) (c:Fin 3→ℂ) (w:E 2) (hw:‖w‖=1):
    fs (F.coord w).val (normal F c w)=‖test c w‖^2:=by
  have h:‖(F.coord w).val‖=1:=(F.coord.norm_map w).trans hw
  rw [fs,h,horizontal,normal,norm_smul,norm_neg,F.unit];simp
end AdS4CFT3.DibaryonModuliMotion
#print axioms AdS4CFT3.DibaryonModuliMotion.brane
#print axioms AdS4CFT3.DibaryonModuliMotion.speed
#print axioms AdS4CFT3.DibaryonModuliMotion.normal_gram
