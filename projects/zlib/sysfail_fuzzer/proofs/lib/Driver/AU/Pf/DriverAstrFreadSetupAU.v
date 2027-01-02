(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU DriverAstrFreadCallAU DriverAstrFreadOperationAU DriverAstrFreadReadyAU DriverAstrRepAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU DriverAstrFreadCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadReadyAU DriverAstrFreadOperationAU ItemWalkReadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
Section Setup.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) (c:vmc) (sv:list word) (Q:machine_state->Prop).
Variables (m:word->option byte) (p byte count:Z) (overflow:bool).
Variables (ra t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 s6 s7 s10 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Local Notation siz := (byte mod 17).
Local Notation n := (count mod 4097).
Local Notation width := (DriverAstrFreadOperationAU.width overflow (Z.to_N siz)).
Local Notation items := (DriverAstrFreadOperationAU.item_count overflow (Z.to_N siz) (Z.to_N n)).
Local Notation shown x := (if overflow then 0 else x).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Local Notation state := (fun mx=>DriverAstrDeflateNewSpillAU.state F FB R d s mx c sv).
Theorem prepare :
  0<=byte<256 -> 0<=count<65536 -> DriverAstrDeflateNewSpillAU.ctx F FB sv -> state m ->
  (forall mx, state mx -> pres m mx -> DriverAstrFreadCallAU.spills F overflow width items mx ->
    Q (MS (arm_regsSAU F FB (wz (FB+256)) (pc 0x3a6c) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz AddrAUS.d_sc_io) (wz width) (wz items) (wz p) b4 b5 b6 b7 (wz (Z.b2z overflow)) (wz p) (wz (shown items)) (wz (shown width)) (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_gzfread) fc None mx (seg_rom image))) ->
  evtF image R Q (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (Z.b2z overflow)) b1 b2 b3 b4 b5 b6 b7
    s6 (wz p) (wz (count mod 4097)) (wz byte) (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (pc 0x1160) fc None m (seg_rom image)).
Proof.
  intros br cr ctx original done. pose proof (Z.mod_pos_bound byte 17 ltac:(lia)) as sr.
  pose proof (Z.mod_pos_bound count 4097 ltac:(lia)) as nr. unfold arm_regsSAU.
  zstep. DriverAstrFreadReadyAU.save_slot F FB R d s m c sv 88 (wz (V_A F)) ctx original st kept saved mu wm.
  zstep. set (mx:=write_to_mem m (wa (ac_s1 F+88)) (le8 (wz (V_A F)))) in *. do 2 zstep.
  destruct overflow.
  - if_true. do 6 zstep. eapply (DriverAstrFreadReadyAU.finish F FB R d s c sv) with (overflow:=true);[exact ctx|exact st|exact saved|].
    intros my final after spills. apply done;[exact final|eapply ASpPresSAU.presFA_trans;eassumption|exact spills].
  - if_false. zstep. destruct st as (fp & mem & real & fake).
    assert (st:state mx) by exact (conj fp (conj mem (conj real fake))).
    pose proof mem as (la & lb & er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
    pose proof fp as (_ & _ & ri & _). pose proof (ItemWalkReadAU.k17_cell45A mx mi) as ro.
    unfold ItemWalkReadAU.SA45_K17,ItemWalkReadAU.SA45_K17V,mx,wa in ro. do 7 zstep.
    lazymatch goal with |- context [Z.land byte 255 + - ?expr] =>
      replace (Z.land byte 255 + -expr) with siz by (clear - br;byte_eq20 byte br) end.
    unfold DriverAstrFreadOperationAU.item_count,DriverAstrFreadOperationAU.width in done. rewrite !Z2N.id in done by lia.
    zstep. destruct (Z.eq_dec siz 0) as [zero|nonzero].
    + rewrite zero in *. if_true. do 2 zstep. eapply (DriverAstrFreadReadyAU.finish F FB R d s c sv) with (overflow:=false);[exact ctx|exact st|exact saved|].
      intros my final after spills. apply done;[exact final|eapply ASpPresSAU.presFA_trans;eassumption|exact spills].
    + brF_f branch_nonzero. do 3 zstep. rewrite (proj2 (Z.eqb_neq _ _) nonzero) in done. cbn [negb andb] in done.
      assert (prod:0<=n*siz<4097*17) by nia.
      replace (siz*n) with (n*siz) in done by ring.
      destruct (Z.ltb_spec 32768 (n*siz)) as [clip|take].
      * zstep. brF_f clip_count. do 2 zstep.
        replace (Z.land siz 255) with siz by (change 255 with (Z.ones 8);rewrite Z.land_ones by lia;rewrite (Z.mod_small siz (2^8)) by lia;reflexivity).
        rewrite S_A40_walk.divuw32768 by lia.
        do 3 zstep. eapply (DriverAstrFreadReadyAU.finish F FB R d s c sv) with (overflow:=false);[exact ctx|exact st|exact saved|].
        intros my final after spills. apply done;[exact final|eapply ASpPresSAU.presFA_trans;eassumption|exact spills].
      * zstep. brF_t keep_count. do 3 zstep. eapply (DriverAstrFreadReadyAU.finish F FB R d s c sv) with (overflow:=false);[exact ctx|exact st|exact saved|].
        intros my final after spills. apply done;[exact final|eapply ASpPresSAU.presFA_trans;eassumption|exact spills].
Qed.
End Setup.
