(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzSkArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzSk64WalkLibA.

#[local] Abbreviation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require FsKit.

Section Stores.
  Context {rc : runConstT}.

  Local Lemma pad_overlayA : forall (m m' : word -> option byte) p pad2 x,
    AddrAS.img_hi <= p -> p + 248 <= 2 ^ 64 -> p + 124 <= bv_unsigned x < p + 128 ->
    rw_cells psegsAS m (p + 124) [CB 4 pad2] -> rw_cells psegsAS m' (p + 124) [CB 4 pad2] -> m' x = m x.
  Proof.
    intros m m' p pad2 x Himg Hp Hx HC HC'.
    destruct HC as (((Hlen & _) & (_ & _ & RD)) & _).
    destruct HC' as ((_ & (_ & _ & RD')) & _).
    change (length pad2 = 4%nat) in Hlen.
    cbn [cells_bytes cbytes] in RD, RD'. rewrite app_nil_r in RD, RD'.
    set (i := Z.to_nat (bv_unsigned x - (p + 124))).
    assert (I : (i < length pad2)%nat) by (unfold i; lia).
    specialize (RD i I). specialize (RD' i I).
    assert (E : p + 124 + Z.of_nat i = bv_unsigned x) by (unfold i; lia).
    rewrite E in RD, RD'.
    change (mrd psegsAS m (wa (bv_unsigned x)) = nth_error pad2 i) in RD.
    change (mrd psegsAS m' (wa (bv_unsigned x)) = nth_error pad2 i) in RD'.
    rewrite FsKit.mrd_high in RD, RD' by lia.
    unfold wa in RD, RD'. rewrite Z_to_bv_bv_unsigned in RD, RD'. congruence.
  Qed.

  Lemma gzsk_err_munchA : forall (m m' : word -> option byte) p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    AddrAS.img_hi <= p -> p + 248 <= 2 ^ 64 ->
    rw_cells psegsAS m p (sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells psegsAS m' p (sk64_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    munch [(p + 120,p + 136)] m m' -> munch [(p + 120,p + 124); (p + 128,p + 136)] m m'.
  Proof.
    intros until zr2. intros Himg Hp H1 H2 MU x (O1 & O2 & _).
    destruct (Z_lt_dec (bv_unsigned x) (p + 124)); [apply MU; cbn [outside]; split; [lia|exact I]|].
    destruct (Z_lt_dec (bv_unsigned x) (p + 128)); [|apply MU; cbn [outside]; split; [lia|exact I]].
    eapply (pad_overlayA m m' p pad2 x Himg Hp ltac:(lia)).
    - unfold sk64_c1_cells in H1. sk64_split_groups H1 [24;1;7]%nat. sk64_join_one.
    - unfold sk64_c2_cells in H2. sk64_split_groups H2 [24;1;7]%nat. sk64_join_one.
  Qed.

  Lemma gzsk_err_zero_cellsA : forall (m : word -> option byte) p g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    rw_cells psegsAS m p (sk64_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells psegsAS m (p+120) [GzStateP.c4 0] /\ rw_cells psegsAS m (p+128) [GzStateP.c8 0].
  Proof.
    intros until zr2. intros C. unfold sk64_c2_cells in C.
    sk64_split_groups C [23;1;1;1;6]%nat. split; sk64_join_one.
  Qed.
End Stores.
