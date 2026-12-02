(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells Walk Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadFrameAU GzipBulkReadHeadAU GzipReadBufferedTransferAU
  GzipReadLoopHeadAU GzipReadFrameAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipBulkReadFrameAU. Module Body:=GzipReadFrameAU. Module Entry:=GzipBulkReadHeadAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation pc n:=(wz (AddrAUS.f_gz_read+n)).
Definition saved p pad amount registers:=F.fixed p++CB 4 pad::C4 amount::registers.

Lemma amount m q p pad value registers : rw_cells img m q (saved p pad value registers) -> rw_cells img m (q+132) [C4 value].
Proof. intros slots. exact (GzqRepCellsP.rw_cells_slice img m q _ 17 1 slots). Qed.

Lemma store m mf q p pad before after registers :
  rw_cells img m q (saved p pad before registers) -> munch [(q+132,q+136)] m mf -> wmono img m mf ->
  rw_cells img mf (q+132) [C4 after] -> rw_cells img mf q (saved p pad after registers).
Proof.
  intros original changed mono written. set (prefix:=F.fixed p++[CB 4 pad]).
  assert (first:forall x,saved p pad x registers=prefix++[C4 x]++registers) by (intros;reflexivity).
  rewrite first,Stdio_pure.rw_cells_app,Stdio_pure.rw_cells_app in original |- *.
  change (Z.of_nat (cells_size prefix)) with 132 in *. change (Z.of_nat (cells_size [C4 before])) with 4 in original.
  change (Z.of_nat (cells_size [C4 after])) with 4. destruct original as [pref [_ regs]]. split.
  - eapply rw_cells_transport;[exact pref|exact changed|exact mono|]. cbn [disjoint_from];split;[left;change (q+132<=q+132);lia|exact I].
  - split;[exact written|]. eapply rw_cells_transport;[exact regs|exact changed|exact mono|]. cbn [disjoint_from];split;[right;lia|exact I].
Qed.

Theorem select R m lo p dest got n have ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms :
  let top:=bv_unsigned sp in let q:=top-240 in let k:=Z.min n have in
  let regs:=Body.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  0<n<=32768 -> 0<have<2^31 -> rw_cells img m p [C4 (wz have)] ->
  Entry.at_head R m lo p dest got n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms ->
  evtF img R (fun last=>exists pad link t0 t1 t2 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr mf,
    last=MS (F.registers link (wz q) gp tp t0 t1 t2 p got n (wz n) (wz have) a2 a3 a4 a5 a6 a7 temp (wz dest) t3 t4 t5 t6)
      fr (pc 420) fc None mf (seg_rom img) /\ Body.grd_midA mf R top lo (saved p pad (wz k) regs) /\
    munch [(q+132,q+136)] m mf /\ wmono img m mf /\ p+248<=lo) ms.
Proof.
  intros top q k regs limit hv field (pad & old & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & temp & t3 & t4 & t5 & t6 & fr & -> &
    (slots & stack & valid & geo & cover) & block & footprint & floor).
  fold top q in slots,stack,geo,cover. fold regs in slots. change (rw_cells img m q (saved p pad old regs)) in slots.
  eapply evtF_cut.
  - exact (GzipReadLoopHeadAU.pending p got n have top lo old R m link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp (wz dest) t3 t4 t5 t6 fr fc limit
       ltac:(lia) floor block footprint geo cover (amount _ _ _ _ _ _ slots) field valid stack).
  - intros mid (m1 & -> & spill & upd1 & wm1 & valid1 & stack1). rewrite (proj2 (Z.eqb_neq have 0) ltac:(lia)).
    eapply evtF_mono.
    + exact (GzipReadBufferedTransferAU.select p dest got n have top lo R m1 link gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc
        limit hv geo cover spill valid1 stack1).
    + intros last (mf & -> & wrote & upd2 & wm2 & vf & sf). pose proof (munch_trans _ _ _ _ upd1 upd2) as changed.
      pose proof (wmono_trans _ _ _ _ wm1 wm2) as mono.
      exists pad,link,t0,t1,t2,a2,a3,a4,a5,a6,a7,temp,t3,t4,t5,t6,fr,mf. split;[reflexivity|]. split;[|exact (conj changed (conj mono floor))].
      split;[exact (store _ _ _ _ _ _ _ _ slots changed mono wrote)|exact (conj sf (conj vf (conj geo cover)))].
Qed.
