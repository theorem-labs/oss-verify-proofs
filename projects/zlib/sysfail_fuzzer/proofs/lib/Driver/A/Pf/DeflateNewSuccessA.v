(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewWalkA DeflateNewStateA DeflateNewFileA DeflateNewMessageA DeflateNewNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ArmFrameKitSA ArmSpillKitSA A_hsiteS A_hinsPfA A_zallocA PendingStreamA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval ZBridge.
Import ListNotations. Local Open Scope Z_scope.
Module H := DeflateNewStateA.
Section Branch.
Context {rc:runConstT}.
Variables (resv:list(Z*Z)) (F:actxA) (FB:Z) (R0 R:footprint) (d0 d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).
Variables (q lv wb ml st pl:Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation hist := (H.history F FB R0 d0 m0).
#[local] Abbreviation post := (H.post F FB R0 d0 m0 sv).
#[local] Abbreviation sp := (ac_s1 F).
Variables (z:ZIface.zstrm) (ds:DeflateState.deflate_state) (nb:list(N*(aptrA*Z))).
#[local] Abbreviation rep := (PendingStreamA.librepPendA (ZO_def z ds) q (wb+64) nb).
Theorem run (close:DriverCloseSiteA.close_spec resv) :
 actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> hist 6 R d m -> arm_roomA d0 -> 0<q<2^64 -> 0<=wb+64<2^64 ->
 MemInvAc rep HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> DriverRuntimeKitA.kit m ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> frm0 fc ->
 implMDA R (DeflateNewModel.file resv z ds wb d) s post
 (MS (arm_regsSA F FB (wz 0) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         (wz lv) (wz ml) (wz st) (wz q) (wz wb) (wz pl) t3 t4 t5 t6)
    fr (wz (addr! (AddrAS.f_dsl_step+0x3cec))) fc None m (seg_rom psegsAS)).
Proof.
 intros ctx top fake len fp h room ptr scalar closed df fk di kit reserved f0.
 destruct (H.room F FB R0 d0 m0 6 R d m h room ltac:(lia)) as (prog & ticks & bytes).
 destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) closed) as (la & lbl & er & inv).
 unfold arm_regsSA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
 eapply (DeflateNewWalkA.file_stream _ R m fr fc wb). apply ExecF.evtF_done.
 unfold DeflateNewModel.file,DslMonad.bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind.
 - eapply (DeflateNewFileA.call resv F FB R s d m c la lbl er lo mid sv q (wb+64) z ds nb);
     first [exact close|exact ctx|exact top|exact fake|exact fp|exact inv|exact di|exact prog|exact df|exact len|exact ptr|exact scalar|exact kit|exact reserved|exact f0|change (d_alloc_n d+15<2^31);lia|vm_compute;reflexivity].
 - intros [slot after] s' R' ms' (grown & ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & fr' & fc' & mx & dk & cx &
       -> & f0' & inv' & df' & pres & chosen & killed & dk_ok & filed & di' & _).
   assert (fakex:dfkA FB mx).
   { eapply (ArmSpillKitSA.dfkA_presSA AI F FB);[eapply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_fb_apartSA rep HP AI F FB R d s m c la lbl er ctx inv))| |exact fk|exact pres].
     exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ fake))). }
   assert (budget:mfSA 15 d after).
   { rewrite filed. eapply FilingModel.filed;[pose proof (vw_cur _ (di_wf _ di));lia|].
     replace (FilingModel.cursor d) with (snd (A_hsiteS.u8DA d)) by (unfold FilingModel.cursor,A_hsiteS.u8DA;destruct (d_fe d<=?d_pc d);reflexivity).
     exact killed. }
   assert (keep:presFA AI G (winArmSA F FB) m mx).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres];intros a h';right;exact h'. }
   pose proof (H.grow F FB R0 d0 m0 6 15 R d m R' after mx h grown keep budget ltac:(lia) ltac:(lia)) as hist'.
   apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret.
   rewrite MState.ret_pc_even by (vm_compute;intuition congruence). eapply DeflateNewWalkA.filed. apply ExecF.evtF_done.
   eapply (H.finish F FB R0 d0 m0 (6+15) R' after mx s' cx sv lo mid 0);
    first [exact hist'|exact inv'|exact df'|exact fakex|exact f0'|lia].
Qed.
End Branch.
