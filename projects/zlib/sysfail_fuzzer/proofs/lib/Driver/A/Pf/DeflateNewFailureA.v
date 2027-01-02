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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
Module H := DeflateNewStateA.
Section Branch.
Context {rc:runConstT}.
Variables (resv:list(Z*Z)) (F:actxA) (FB:Z) (R0 R:footprint) (d0 d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).
Variables (q lv wb ml st pl:Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation hist := (H.history F FB R0 d0 m0).
#[local] Abbreviation post := (H.post F FB R0 d0 m0 sv).
#[local] Abbreviation sp := (ac_s1 F).
Variables (oldR:footprint) (oldD:DS) (oldS:PStateA) (oldM:mem) (oldC:vmc) (p:aptrA) (A:Z) (LA LBL:list(aptrA*Z*Z)) (er:word) (HA:Z->option Z).
Variables (z:ZIface.zstrm) (ma ret:Z).
#[local] Abbreviation fixed := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullAH HA).
Theorem run :
 actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> hist 6 R d m -> arm_roomA d0 ->
 MemInvAo fixed HP AI G oldR oldD oldS oldM oldC ((p,A,128)::LA) LBL er ->
 MemInvAc fixed HP AI G R d s m c -> d_arena d=d_arena oldD -> mv_arena c=mv_arena oldC ->
 munch (A_nsiteS.noteWA G sp) oldM m -> rw_cells psegsAS oldM ((A+16)+48) [C8(wz ma)] ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.zmsg_defA (zs_msg z) ma ->
 dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> DriverRuntimeKitA.kit m -> -2^31<=ret<2^31 -> ret<>0 -> frm0 fc ->
 implMDA R (DeflateNewModel.failed z d) s post
 (MS (arm_regsSA F FB (wz ret) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         (wz lv) (wz ml) (wz st) (wz (A+16)) (wz wb) (wz pl) t3 t4 t5 t6)
    fr (wz (addr! (AddrAS.f_dsl_step+0x3cec))) fc None m (seg_rom psegsAS)).
Proof.
 intros ctx top fake len fp h room initial fixed_now da ca mu cell msg df fk di kit signed bad f0.
 destruct (H.room F FB R0 d0 m0 6 R d m h room ltac:(lia)) as (prog & ticks & bytes).
 pose proof (DeflateNewMessageA.ordinary F FB R d s m c HA fixed_now) as inv.
 unfold arm_regsSA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
 eapply (DeflateNewWalkA.describe_error _ R m fr fc ret);[exact signed|exact bad|]. apply ExecF.evtF_done.
 unfold DeflateNewModel.failed,DslMonad.bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind.
 - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
   + eapply (DeflateNewMessageA.call F FB oldR R oldD d oldS s oldM m oldC c p A LA LBL er HA z ma);
       first [exact ctx|exact top|exact fake|exact fp|exact initial|exact fixed_now|exact da|exact ca|exact mu|exact cell|exact msg|exact f0|lia].
   + intros r' s' R' ms' result.
     eapply (DeflateNewNoteA.collect LR F FB R d s m c (note_msg_siteSA.nm_lineSA z))
       with (lo:=lo) (mid:=mid) (sv:=sv);
       first [exact ctx|exact top|exact fake|exact len|exact fp|exact inv|exact di|exact df|exact fk|exact kit|exact result|apply DeflateNewMessageA.length_bound|lia].
 - intros [[] after] s' R' ms' (y5 & y6 & y7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & fr' & fc' & mx &
      -> & f0' & grown & fp' & inv' & df' & fk' & keep & di' & budget & kit' & mu' & above & arena).
   pose proof (H.grow F FB R0 d0 m0 6 1 R d m R' after mx h grown keep budget ltac:(lia) ltac:(lia)) as hist'.
   apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret.
   rewrite MState.ret_pc_even by (vm_compute;intuition congruence). eapply DeflateNewWalkA.error_return. apply ExecF.evtF_done.
   eapply (H.finish F FB R0 d0 m0 (6+1) R' after mx s' _ sv lo mid 1);
    first [exact hist'|exact inv'|exact df'|exact fk'|exact f0'|lia].
Qed.
End Branch.
