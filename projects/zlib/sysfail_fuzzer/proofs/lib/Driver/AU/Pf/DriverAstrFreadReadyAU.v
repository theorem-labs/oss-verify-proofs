(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU DriverAstrFreadCallAU DriverAstrRepAU.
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
Ltac save_slot F FB R d s m c sv off v ctx st nxt kept cell mu wm :=
  let limit:=fresh in let aligned:=fresh in let mi:=fresh in let wr:=fresh in let rg:=fresh in let old:=fresh in let stored:=fresh in
  let allowed:=fresh in
  destruct (DriverAstrDeflateNewSpillAU.cell F FB R d s m c sv off ctx st ltac:(lia)) as (limit & aligned & mi & wr & rg & old & stored);
  pose proof (wr_at_store_ok image m (ac_s1 F+off) 8 0 8 wr ltac:(lia) ltac:(lia)) as allowed;rewrite Z.add_0_r in allowed;
  destruct (DriverAstrDeflateNewSpillAU.store F FB R d s m c sv off v ctx st ltac:(lia)) as (nxt & kept & cell & mu & wm);clear old stored.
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
  (arm_regsSAU F FB (wz (FB+256)) ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 b0 b1 b2 b3 a4 a5 a6 a7 (wz (Z.b2z overflow)) (wz p) (wz (shown items)) (wz (shown size)) rerr rresult t3 t4 t5 t6).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Theorem finish (m:word->option byte) :
  DriverAstrDeflateNewSpillAU.ctx F FB sv -> DriverAstrDeflateNewSpillAU.state F FB R d s m c sv ->
  rw_cells image m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  (forall mx, DriverAstrDeflateNewSpillAU.state F FB R d s mx c sv -> pres m mx -> DriverAstrFreadCallAU.spills F overflow size items mx ->
    Q (MS (regs (pc 0x3a6c) (wz AddrAUS.d_sc_io) (wz size) (wz items) (wz p)) fr (wz AddrAUS.f_gzfread) fc None mx (seg_rom image))) ->
  evtF image R Q (MS (regs ra a0 (wz size) (wz items) a3) fr (pc 0x3a54) fc None m (seg_rom image)).
Proof.
  intros ctx state saved next.
  save_slot F FB R d s m c sv 80 (wz size) ctx state stwidth kw width_cell mw ww.
  set (mw':=write_to_mem m (wa (ac_s1 F+80)) (le8 (wz size))) in *.
  assert (note':rw_cells image mw' (ac_s1 F+88) [C8 (wz (V_A F))])
    by (eapply keep_word;[exact saved|exact mw|exact ww|lia]).
  unfold arm_regsSAU. do 2 zstep. zstep.
  fold mw'. save_slot F FB R d s mw' c sv 72 (wz items) ctx stwidth stitems ki items_cell mi wi.
  match goal with h:store_ok _ mw' _ _=true |- _=>unfold mw',wa in h end.
  zstep. do 2 zstep. apply ExecF.evtF_done. eapply next;[exact stitems| |].
  - eapply ASpPresSAU.presFA_trans;eassumption.
  - split;[intros _;exact items_cell|]. split;[intros _;eapply keep_word;[exact width_cell|exact mi|exact wi|lia]|].
    eapply keep_word;[exact note'|exact mi|exact wi|lia].
Qed.
End Ready.
