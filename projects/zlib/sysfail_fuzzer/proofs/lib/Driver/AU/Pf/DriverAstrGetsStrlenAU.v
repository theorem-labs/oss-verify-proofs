(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AKit ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSlotAU GzErrorCallAU DriverAstrEofCallAU DriverAstrErrorMessageAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU GzipGetsOneQueryWalkAU BufferSourceAU MessageStringAU GzipGetsLineAU DriverAstrSlotStringAU DriverAstrGetsQueriesAU GzipGetsOneInputsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_io_proof.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation sh := shadow_of.
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation io := AddrAUS.d_sc_io.
Section Strlen.
Context {rc:runConstT}.
Lemma first_cell_eq m a b b' : rw_cells image m a [C1 b] -> rw_cells image m a [C1 b'] -> b=b'.
Proof.
  intros ((_ & (_ & _ & read)) & _) ((_ & (_ & _ & other)) & _).
  specialize (read O ltac:(cbn;lia));specialize (other O ltac:(cbn;lia));cbn in read,other;congruence.
Qed.
Lemma string F FB R d s m c raw :
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> GzipGetsLineAU.line m (Some raw) ->
  MessageStringAU.string_data R m io (GzipGetsLineAU.prefix raw).
Proof.
  intros fp (la & lb & er & opened) represented.
  destruct (GzipGetsLineAU.before_nul m raw represented) as (chars & width & bytes).
  assert (buf:sbufs_cellsA m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  assert (glob:glob_shzSAU m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  destruct buf as ((old & (((size & _) & full) & _)) & _).
  change (length old=32769%nat) in size. change (bytes_at image m io (old++[])) in full. rewrite app_nil_r in full.
  set (str:=GzipGetsLineAU.prefix raw) in *. set (n:=zlength str+1) in *.
  set (pad:=(-(io+n)) mod 8). assert (al:io mod 8=0) by reflexivity.
  assert (padding:0<=pad<8) by (unfold pad;apply Z.mod_pos_bound;lia).
  assert (fits:n+pad<=32768) by (unfold pad;Z.div_mod_to_equations;lia).
  set (slack:=firstn (Z.to_nat pad) (skipn (Z.to_nat n) old)).
  assert (slice:(Z.to_nat n+Z.to_nat pad<=length old)%nat).
  { apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,!Z2Nat.id by lia. rewrite size;change (n+pad<=32769);lia. }
  pose proof (InitMem.bytes_at_slice image m io old (Z.to_nat n) (Z.to_nat pad) full slice) as tail.
  rewrite Z2Nat.id in tail by lia. fold slack in tail.
  assert (sz:zlength slack=pad) by (unfold zlength,slack;rewrite length_firstn,length_skipn,Nat.min_l by lia;apply Z2Nat.id;lia).
  destruct (BufferSourceAU.geometry false F R m n ltac:(change (0<n<=32769);lia) fp glob) as (shadow & window & _ & shrange).
  destruct (BufferSourceAU.geometry false F R m (n+pad) ltac:(change (0<n+pad<=32769);lia) fp glob) as (_ & _ & range & _).
  unfold MessageStringAU.string_data. fold n. split;[apply Z.ltb_lt;reflexivity|]. split;[exact chars|].
  exists slack;rewrite sz. split.
  - change (bytes_at image m io (to_bytes str++([Z_to_bv 8 0]++slack))). rewrite app_assoc.
    apply bytes_at_app;split;[exact bytes|]. unfold to_bytes. rewrite length_app,length_map,Nat2Z.inj_add.
    replace (Z.of_nat (length str)+Z.of_nat (length [Z_to_bv 8 0])) with n by (unfold n,zlength;cbn;lia). exact tail.
  - split;[lia|]. split;[pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia|]. exact (conj shadow (conj window (conj range shrange))).
Qed.

Lemma empty F FB R d s m c :
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> rw_cells image m io [C1 (Z_to_bv 8 0)] ->
  MessageStringAU.string_data R m io [].
Proof. intros fp mc zero;exact (string F FB R d s m c [0] fp mc (GzipGetsLineAU.one m zero)). Qed.

Theorem run_line resv F FB R d s m c sv raw Q t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  DriverAstrGetsContextAU.ctx resv F FB sv -> DriverAstrGetsContextAU.state F FB R d s m c sv -> GzipGetsLineAU.line m (Some raw) ->
  (forall mx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6, DriverAstrGetsContextAU.state F FB R d s mx c sv ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> GzipGetsLineAU.line mx (Some raw) ->
    ExecF.evtF image R Q (MS (arm_regsSAU F FB (wz io) (wz DriverAstrGetsContextAU.SA43_RET_SL) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2
      (wz (Z.of_nat (DeflateApi2.zstrlen raw))) b1 b2 b3 b4 b5 b6 b7 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) fr (wz DriverAstrGetsContextAU.SA43_RET_SL) fc None mx (seg_rom image))) ->
  ExecF.evtF image R Q (MS (arm_regsSAU F FB (wz io) (wz DriverAstrGetsContextAU.SA43_RET_SL) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
    (wz io) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f___interceptor_trampoline_strlen) fc None m (seg_rom image)).
Proof.
  intros (ok & top & fb & len & _) (fp & mc & frame & fake) represented next.
  rewrite <- (GzipGetsLineAU.length_prefix raw (proj1 represented)) in next.
  pose proof DriverAstrGetsQueriesAU.slot_ok as slot_ok.
  destruct (DriverAstrSlotAU.open_slot F FB R d s c sv 208 slot_ok m fp mc frame fake) as (sb & w & slot).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.dfkA_shbyteA FB m 26 fake ltac:(lia)) as pattern.
  destruct (DriverAstrSlotAU.cells F FB R d s c sv 208 slot_ok m sb w slot) as (_ & actual & _).
  assert (pinned:sb=Z_to_bv 8 (-8)) by (eapply (first_cell_eq m (sh FB+26));[exact actual|exact pattern]).
  subst sb. eapply (DriverAstrSlotStringAU.call F FB R d s m c sv 208 _ w io (GzipGetsLineAU.prefix raw) DriverAstrGetsContextAU.SA43_RET_SL);try solve
    [exact slot|exact slot_ok|exact (string F FB R d s m c raw fp mc represented)|eassumption|apply bv_eq;vm_compute;reflexivity|reflexivity].
  intros mx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ready kept mu wm.
  pose proof (DriverAstrSlotAU.close_slot F FB R d s c sv 208 slot_ok mx w eq_refl ready) as returned.
  apply next;[exact returned|exact kept|]. eapply GzipGetsLineAU.keep;[exact represented|exact mu|].
  intros a inside. pose proof ok as (_ & low & space & _). pose proof (@ATOP_lo rc).
  assert (before:io+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  assert (below:io+32768<=SHB) by (apply Z.leb_le;reflexivity). cbn [outside fst snd];unfold shadow_of;rewrite Z.shiftr_div_pow2 by lia.
  unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;Z.div_mod_to_equations;intuition lia.
Qed.

Theorem run resv F FB R d s m c sv Q t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  DriverAstrGetsContextAU.ctx resv F FB sv -> DriverAstrGetsContextAU.state F FB R d s m c sv -> DriverAstrGetsContextAU.line m (Some [0]) ->
  (forall mx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6, DriverAstrGetsContextAU.state F FB R d s mx c sv ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> DriverAstrGetsContextAU.line mx (Some [0]) ->
    ExecF.evtF image R Q (MS (arm_regsSAU F FB (wz io) (wz DriverAstrGetsContextAU.SA43_RET_SL) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2
      (wz 0) b1 b2 b3 b4 b5 b6 b7 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) fr (wz DriverAstrGetsContextAU.SA43_RET_SL) fc None mx (seg_rom image))) ->
  ExecF.evtF image R Q (MS (arm_regsSAU F FB (wz io) (wz DriverAstrGetsContextAU.SA43_RET_SL) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
    (wz io) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f___interceptor_trampoline_strlen) fc None m (seg_rom image)).
Proof.
  intros ctx state (_ & zero) next. eapply (run_line resv F FB R d s m c sv [0]);first [exact ctx|exact state|exact (GzipGetsLineAU.one m zero)|idtac].
  intros mx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ready kept (_ & _ & _ & data).
  apply next;[exact ready|exact kept|]. split;[reflexivity|].
  destruct ready as (_ & (la & lb & er & opened) & _). assert (buf:sbufs_cellsA mx) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  destruct buf as ((old & full) & _). destruct (GzipGetsOneInputsAU.first_byte _ _ full) as (b & _ & wr).
  split;[split;[cbn;tauto|exact data]|exact wr].
Qed.
End Strlen.
