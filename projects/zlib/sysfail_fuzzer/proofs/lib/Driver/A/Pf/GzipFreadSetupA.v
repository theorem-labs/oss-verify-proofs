(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame ArmStmtSA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadSpillA GzipFreadCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadReadyA GzipFreadOperationA GzipFreadSizeByteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
Module Op := GzipFreadOperationA.
Module Ready := GzipFreadReadyA.
Module Slot := GzipFreadSpillA.
Module Call := GzipFreadCallA.
Section Setup.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) (c:vmc) (sv:list word) (Q:machine_state->Prop).
Variables (m:word->option byte) (p byte count:Z) (overflow:bool).
Variables (ra t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 s6 s7 s10 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Local Notation siz := (byte mod 17).
Local Notation n := (count mod 4097).
Local Notation width := (Op.width overflow (Z.to_N siz)).
Local Notation items := (Op.item_count overflow (Z.to_N siz) (Z.to_N n)).
Local Notation shown x := (if overflow then 0 else x).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
Local Notation state := (fun mx=>Slot.state F FB R d s mx c sv).
Theorem prepare :
  0<=byte<256 -> 0<=count<65536 -> Slot.ctx F FB sv -> state m ->
  (forall mx, state mx -> pres m mx -> Call.spills F overflow width items mx ->
    Q (MS (arm_regsSA F FB (wz (FB+256)) (pc 0x4afc) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz AddrAS.d_sc_io) (wz width) (wz items) (wz p) b4 b5 b6 b7 (wz p) (wz (Z.b2z overflow)) (wz (shown width)) (wz count) s10 (wz items) t3 t4 t5 t6) fr (wz AddrAS.f_gzfread) fc None mx (seg_rom image))) ->
  evtF image R Q (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (Z.b2z overflow)) b1 b2 b3 b4 b5 b6 b7
    (wz p) s7 (wz (byte mod 17)) (wz count) s10 (wz ShadowA.SHB) t3 t4 t5 t6) fr (pc 0x3134) fc None m (seg_rom image)).
Proof.
  intros br cr ctx original done. pose proof (Z.mod_pos_bound byte 17 ltac:(lia)) as sr.
  pose proof (Z.mod_pos_bound count 4097 ltac:(lia)) as nr. unfold arm_regsSA.
  do 3 zstep. destruct overflow.
  - if_false. Ready.save_slot F FB R d s m c sv 80 (wz 0) ctx original st kept saved mu wm.
    zstep. do 5 zstep. eapply (Ready.finish F FB R d s c sv) with (overflow:=true);[exact ctx|exact st|exact saved|].
    intros mx final after spills. apply done;[exact final|eapply ASpPresSA.presFA_trans;eassumption|exact spills].
  - if_true. do 11 zstep. rewrite (S_A40_walk.q4097 count cr).
    rewrite S_A40_walk.lor4097 by (Z.div_mod_to_equations;lia). rewrite (S_A40_walk.low4097 count cr).
    unfold Op.item_count,Op.width in done. rewrite !Z2N.id in done by lia.
    zstep. destruct (Z.eq_dec siz 0) as [zero|nonzero].
    + rewrite zero in *. if_false. do 2 zstep.
      Ready.save_slot F FB R d s m c sv 80 (wz n) ctx original st kept saved mu wm.
      zstep. eapply (Ready.finish F FB R d s c sv) with (overflow:=false);[exact ctx|exact st|exact saved|].
      intros mx final after spills. apply done;[exact final|eapply ASpPresSA.presFA_trans;eassumption|exact spills].
    + brF_t size_positive. do 3 zstep. rewrite (proj2 (Z.eqb_neq _ _) nonzero) in done. cbn [negb andb] in done.
      assert (prod:0<=n*siz<4097*17) by nia.
      replace (siz*n) with (n*siz) in done by ring.
      destruct (Z.ltb_spec 32768 (n*siz)) as [clip|take].
      * zstep. brF_f clip_count. zstep. rewrite S_A40_walk.divuw32768 by lia.
        Ready.save_slot F FB R d s m c sv 80 (wz (32768/siz)) ctx original st kept saved mu wm.
        zstep. do 2 zstep. eapply (Ready.finish F FB R d s c sv) with (overflow:=false);[exact ctx|exact st|exact saved|].
        intros mx final after spills. apply done;[exact final|eapply ASpPresSA.presFA_trans;eassumption|exact spills].
      * zstep. brF_t keep_count.
        Ready.save_slot F FB R d s m c sv 80 (wz n) ctx original st kept saved mu wm.
        zstep. do 2 zstep. eapply (Ready.finish F FB R d s c sv) with (overflow:=false);[exact ctx|exact st|exact saved|].
        intros mx final after spills. apply done;[exact final|eapply ASpPresSA.presFA_trans;eassumption|exact spills].
Qed.
End Setup.
