(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := ExecF.footprint.
Section Scratch.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (s:PStateA) (m m':mem) (d d':DS) (LA LBL:list (aptrA*Z*Z)).
Hypothesis heap:I.AHEAP AI (ac_L F) R (psa_m s) (LBa F LA LBL) m'.
Lemma payload p a size (n:nat) : In (p,a,size) LA -> Z.of_nat n+16<=size ->
  exists bytes,rw_cells psegsAUS m' (a+16) [CB n bytes].
Proof.
  intros member room.
  assert (live:In (to_ablock (p,a,size)) (LBa F LA LBL)) by (apply In_LBa_l,in_or_app;right;apply in_or_app;now left).
  destruct (I.AI_block AI _ _ _ _ _ p a size heap live) as (_ & _ & _ & _ & _ & writable & _).
  pose proof (proj1 (I.AI_block_bounds AI _ _ _ _ _ _ heap live)) as lower.
  change (AddrAUS.img_hi<=a) in lower.
  pose proof (Shadow.wr_at_sub psegsAUS m' a size (a+16) (Z.of_nat n) writable ltac:(lia) ltac:(lia)) as wr.
  destruct (Shadow.rw_cells_of_wr_at psegsAUS m' (a+16) (Z.of_nat n) wr
    (RtCells.no_image_asan (a+16) (a+16+Z.of_nat n) ltac:(lia)) ltac:(lia)) as (bytes & _ & cell).
  rewrite Nat2Z.id in cell;now exists bytes.
Qed.
Lemma scratch_with_flags : scratch_okA m d LA ->
  zt_in_ok (d_t d')=true /\ zt_out_ok (d_t d')=true /\ zt_dict_ok (d_t d')=true /\ zt_win_ok (d_t d')=true ->
  (forall a w,In a [AddrAUS.d_sc_in;AddrAUS.d_sc_out;AddrAUS.d_sc_dict;AddrAUS.d_sc_win] ->
     rw_cells psegsAUS m a [C8 w] -> rw_cells psegsAUS m' a [C8 w]) -> scratch_okA m' d' LA.
Proof.
  intros (_ & _ & _ & _ & prefix & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3 & layout & c1 & c2 & c3 & c4 & _) (t1 & t2 & t3 & t4) keep.
  destruct (payload p1 a1 8208 8192) as (b1 & w1);[rewrite layout;apply in_or_app;right;cbn;tauto|vm_compute;easy|].
  destruct (payload p2 a2 16400 16384) as (b2 & w2);[rewrite layout;apply in_or_app;right;cbn;tauto|vm_compute;easy|].
  destruct (payload p3 a3 32784 32768) as (b3 & w3);[rewrite layout;apply in_or_app;right;cbn;tauto|vm_compute;easy|].
  unfold scratch_okA. split;[exact t1|]. split;[exact t2|]. split;[exact t3|]. split;[exact t4|].
  exists prefix,p1,p2,p3,p4,a1,a2,a3,a4,b1,b2,b3. split;[exact layout|].
  split;[apply keep;[cbn;tauto|exact c1]|]. split;[apply keep;[cbn;tauto|exact c2]|].
  split;[apply keep;[cbn;tauto|exact c3]|]. split;[apply keep;[cbn;tauto|exact c4]|].
  exact (conj w1 (conj w2 w3)).
Qed.
Lemma scratch : scratch_okA m d LA -> d_t d'=d_t d ->
  (forall a cs,a+Z.of_nat (cells_size cs)<=AddrAUS.img_hi ->
     rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs) -> scratch_okA m' d' LA.
Proof.
  intros before same keep. apply scratch_with_flags;[exact before|rewrite same;unfold scratch_okA in before;tauto|].
  intros a w member cell. apply keep;[|exact cell].
  destruct member as [<-|[<-|[<-|[<-|[]]]]];vm_compute;easy.
Qed.
End Scratch.
