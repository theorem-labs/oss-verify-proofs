(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefQueryScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA SA_A11_walk_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryWalkA DeflatePrimeBodyA DefQueryScopeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge AddrEval.
Import ListNotations.
Open Scope Z_scope.
Module W:=QueryWalkA.
Module Q:=DeflatePrimeBodyA.
Section Open.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(sv:list word)(hw:word).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32)(pv uw:Z).
Variable P:machine_state->Prop.
#[local] Abbreviation run:=(evtF psegsAUS R P).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation saved m1:=(DriverAstrDefQueryScopeAU.frame F FB R d s m1 c sv hw (wz 0) (wz 0) /\ presFA AI G (winArmSAU F FB) m m1).
#[local] Abbreviation state mem_ u := (W.state F FB mem_ t0 t1 t2 a3 a4 a5 a6 a7 (wz (FB+512)) (wz pv) u s9 s10 t3 t4 t5 t6 fr fc).
Theorem open_locals : Q.ctx09 resv F FB sv -> Q.st09c DriverAstrRepAU.rep HP AI F FB R d s m c sv hw -> 0<=pv<2^64 -> 0<=uw<2^32 ->
 (forall m1, saved m1 -> pv=0 -> run (state m1 s8 (wz 2) ra (wz uw) (wz 4) a2 (wz SA11_TAIL))) ->
 (forall m1, saved m1 -> pv<>0 -> run (state m1 (wz (uw mod 2^20)) (wz (FB+496)) (wz SA11_RET_PEND)
    (wz pv) (wz (FB+496)) (wz (FB+512)) (wz AddrAUS.f_deflatePending))) ->
 run (state m s8 (wz (FB+496)) ra (wz uw) a1 a2 (wz SA11_RET_U32)).
Proof.
 intros ctx old pvr ur skip hit.
 destruct (DriverAstrDefQueryScopeAU.open_scope resv F FB R d s m c sv hw ctx old) as (b1 & b2 & p & q & fb0 & fb1 & sh0 & sh1 & apart & mi & cs1 & cp & cs2 & cq & rs1 & rp & rs2 & rq & edit).
 pose proof ctx as (ok & top & fake & _). pose proof (ArmLocalKitSA.arm_slot_numA FB fake) as (fl & fh & sl & sh).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake) as (_ & fa & _).
 pose proof (munch_refl [(shadow_of FB+62,shadow_of FB+63);(FB+496,FB+500);(shadow_of FB+64,shadow_of FB+65);(FB+512,FB+516)] m) as mu.
 pose proof (wmono_refl psegsAUS m) as wm.
 unfold W.state,arm_regsSAU,SA11_RET_U32,SA11_TAIL,SA11_RET_PEND in *. do 5 zstep.
 repeat rewrite Z.add_0_r in *.
 lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
   assert (next:saved mx) by (eapply edit;eassumption) end.
 zstep. destruct (Z.eq_dec pv 0) as [e|ne].
 - subst pv. brF_f B0. zstep. zstep. apply skip;[exact next|reflexivity].
 - brF_t B0. do 6 zstep. repeat rewrite ?sa11_sl44,?sa11_sl44b. change 1048575 with (Z.ones 20); rewrite Z.land_ones by lia. apply hit;assumption.
Qed.
End Open.
