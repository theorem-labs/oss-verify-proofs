(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame MState Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel GzipLookResetBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookResetStatementAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Definition writes table p ist lo top:=A_irwStmt.strm_ivlsIA table (p+136) ist++[(lo,top)].

Theorem project {rc:runConstT} ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  L R d st lb lib fk HA lo p ist z m twin S ist' z' code last :
  GzipLookResetModel.value ist z=(ist',z',code) ->
  GzipLookResetStatementAU.irw_post_curA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d st lb lib fk HA lo (p+136) ist z m twin S (GzipLookResetModel.value ist z,d) st R last ->
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx,
    last=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (ret_pc ra) fc None mx (seg_rom image) /\ frm0 fc /\
    AMalloc_iface.AHEAP AI L R (ModelA.psa_m st) (GzCallAU.gz_blocksA lb lib fk) mx /\
    mem_inv image mx /\ stk image mx lo (bv_unsigned sp) /\
    GzRepsCAU.gz_infrepCA mx (table d lib) (p+136) z' ist' /\
    (forall x,p+136<=x<p+148 \/ p+160<=x<p+172 -> mx (wa x)=m (wa x)) /\
    munch (writes (table d lib) p ist lo (bv_unsigned sp)) m mx /\ wmono image m mx.
Proof.
  intros result effect. pose proof (GzipLookResetBlocks.identities ist z) as [_ window];rewrite result in window;cbn [fst] in window.
  assert (none:A_irwStmt.ir2_frA ist ist'=[]).
  { unfold A_irwStmt.ir2_frA;rewrite window;destruct (InflateState.is_window_blk ist);reflexivity. }
  rewrite result in effect;cbn [GzipLookResetStatementAU.irw_post_curA] in effect.
  destruct effect as (_ & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & mx & machine &
    fmt & _ & hp & _ & _ & mi & _ & stack & _ & _ & _ & _ & (twin' & W & hdr & seq & zc & _) & _ & _ & _ & _ & cursor & changed & writable).
  rewrite none in zc,hp. do 17 eexists;split;[exact machine|]. split;[exact fmt|]. split;[exact hp|].
  split;[exact mi|]. split;[exact stack|]. split;[exists HA,twin';split;[exact seq|exists S,W,hdr;exact zc]|].
  split;[intros x range;apply cursor;lia|exact (conj changed writable)].
Qed.
