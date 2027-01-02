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
Module Slot := GzipFreadSpillA.
Module Call := GzipFreadCallA.
Ltac save_slot F FB R d s m c sv off v ctx st nxt kept cell mu wm :=
  let limit:=fresh in let aligned:=fresh in let mi:=fresh in let wr:=fresh in let rg:=fresh in let old:=fresh in let stored:=fresh in
  let allowed:=fresh in
  destruct (Slot.cell F FB R d s m c sv off ctx st ltac:(lia)) as (limit & aligned & mi & wr & rg & old & stored);
  pose proof (wr_at_store_ok image m (ac_s1 F+off) 8 0 8 wr ltac:(lia) ltac:(lia)) as allowed;rewrite Z.add_0_r in allowed;
  destruct (Slot.store F FB R d s m c sv off v ctx st ltac:(lia)) as (nxt & kept & cell & mu & wm);clear old stored.
Lemma keep_word m mx a b v :
  rw_cells image m a [C8 v] -> munch [(b,b+8)] m mx -> wmono image m mx -> a+8<=b \/ b+8<=a -> rw_cells image mx a [C8 v].
Proof. intros original changed writable outside. eapply rw_cells_transport;[exact original|exact changed|exact writable|]. cbn [disjoint_from cells_size csize];intuition lia. Qed.
Section Ready.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) (c:vmc) (sv:list word) (Q:machine_state->Prop).
Variables (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 rresult rerr t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Variables (p size items:Z) (overflow:bool).
Local Notation shown n := (if overflow then 0 else n).
Local Notation regs ret b0 b1 b2 b3 :=
  (arm_regsSA F FB (wz (FB+256)) ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 b0 b1 b2 b3 a4 a5 a6 a7 (wz p) (wz (Z.b2z overflow)) (wz (shown size)) rresult rerr (wz items) t3 t4 t5 t6).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
Theorem finish (m:word->option byte) :
  Slot.ctx F FB sv -> Slot.state F FB R d s m c sv ->
  rw_cells image m (ac_s1 F+80) [C8 (wz (shown items))] ->
  (forall mx, Slot.state F FB R d s mx c sv -> pres m mx -> Call.spills F overflow size items mx ->
    Q (MS (regs (pc 0x4afc) (wz AddrAS.d_sc_io) (wz size) (wz items) (wz p)) fr (wz AddrAS.f_gzfread) fc None mx (seg_rom image))) ->
  evtF image R Q (MS (regs ra a0 (wz size) a2 a3) fr (pc 0x4ae4) fc None m (seg_rom image)).
Proof.
  intros ctx state saved next.
  save_slot F FB R d s m c sv 72 (wz size) ctx state stwidth kw width_cell mw ww.
  set (mw':=write_to_mem m (wa (ac_s1 F+72)) (le8 (wz size))) in *.
  assert (note':rw_cells image mw' (ac_s1 F+80) [C8 (wz (shown items))])
    by (eapply keep_word;[exact saved|exact mw|exact ww|lia]).
  unfold arm_regsSA. do 2 zstep. zstep.
  do 3 zstep. apply ExecF.evtF_done. eapply next;[exact stwidth|exact kw|].
  split;[intros normal;rewrite normal in note';exact note'|]. split;[intros _;exact width_cell|exact note'].
Qed.
End Ready.
