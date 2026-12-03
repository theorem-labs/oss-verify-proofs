(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require AdlerModel TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill FillWinMem SymEx2Tac SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DKBase6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_ckitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require ZdEnvA.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation SL := AddrAS.d_static_l_desc.
#[local] Abbreviation SD := AddrAS.d_static_d_desc.
#[local] Abbreviation SB := AddrAS.d_static_bl_desc.




Definition ROMA (m : mem) : Prop := Mem.mem_inv Segs6a.s6a_segs m.

Lemma rom_localA : DKBase6a.rom_local6a ROMA.
Proof.
  split; [| intros m H; exact H].
  intros m m' MI E a b H. unfold ROMA, Mem.mem_inv in *.
  destruct (Z_lt_le_dec (bv_unsigned a) DKBase6a.IMG6A_LO) as [Lo|Lo];
    [| destruct (Z_lt_le_dec (bv_unsigned a) DKBase6a.IMG6A_HI) as [Hi|Hi]].
  - unfold Mem.ro_addr. change Segs6a.s6a_segs with psegsAS.
    rewrite ref_find_segment_none by (unfold DKBase6a.IMG6A_LO in Lo; lia). reflexivity.
  - rewrite (E a ltac:(lia)) in H. exact (MI a b H).
  - unfold Mem.ro_addr. change Segs6a.s6a_segs with psegsAS.
    rewrite ref_find_segment_none by (unfold DKBase6a.IMG6A_HI in Hi; lia). reflexivity.
Qed.

Lemma slice_subA : forall RNG (m : mem) A k A' k', ZdStmtA.slice_okA RNG m A k -> A <= A' -> A' + k' <= A + k ->
  ZdStmtA.slice_okA RNG m A' k'.
Proof. intros RNG m A k A' k' H H1 H2 P n HP Hn Hn0. apply H; lia. Qed.

Lemma slice_atA : forall RNG (m : mem) P n, ZdStmtA.slice_okA RNG m P n -> 0 < n ->
  shz psegsAS m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.
Proof. intros RNG m P n H Hn. apply H; lia. Qed.

Lemma grant_sliceA : forall RNG (m : mem) hdr L ids b ptr n, 0 <= hdr -> ZRepA.grant_atA hdr L b ptr n -> In b ids ->
  (forall b blk, In b ids -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  ZdStmtA.slice_okA RNG m ptr n.
Proof.
  intros RNG m hdr L ids b ptr n Hh (blk & Eb & Ep & En) Hb H.
  apply (slice_subA RNG m (snd (fst blk)) (snd blk)); [exact (H b blk Hb Eb) | lia | lia].
Qed.

Lemma grant_stkA : forall hdr L pv ds lo sp b ptr n, 0 <= hdr ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv ds) ->
  In b (LibRepA.def_blksA ds) -> ZRepA.grant_atA hdr L b ptr n -> ptr >= sp \/ ptr + n <= lo.
Proof.
  intros hdr L pv ds lo sp b ptr n Hh SAP Hb G.
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ b ptr n Hh Hb G) as (lo' & hi' & HI & L1 & L2 & _).
  unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [_ SAP].
  rewrite Forall_forall in SAP. specialize (SAP _ HI). cbn [fst snd] in SAP. lia.
Qed.

Lemma grant_fpA : forall hdr L ids b ptr n a, 0 <= hdr -> In b ids -> ZRepA.grant_atA hdr L b ptr n ->
  ptr <= a < ptr + n -> LibRepA.fp_blksA L ids a.
Proof.
  intros hdr L ids b ptr n a Hh Hb (blk & Eb & Ep & En) Ha. exists b, blk. split; [exact Hb|]. split; [exact Eb|].
  unfold ArmStmtSA.ab3_addr, ArmStmtSA.ab3_size. lia.
Qed.
