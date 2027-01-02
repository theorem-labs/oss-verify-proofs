(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzLeafStateAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailDiagnoseAU GzipAvailRestoredAU GzipAvailFailedBranchAU GzipAvailErrorFrameAU GzAvailLoadWalkPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module K:=GzipAvailDiagnoseAU. Module F:=GzipAvailFrameAU. Module Y:=GzipAvailRestoredAU. Module Branch:=GzipAvailFailedBranchAU.
Module W:=GzAvailLoadWalkPfAU. Module C:=GzCallInstSAU.
Local Notation wz:=(Z_to_bv 64). Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA. Local Notation ticks:=GzOpenS.GZERROR_TICKS.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Section Exit.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem call D L R m st d lb lib fk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc lo B p g ai base cap got er j h dx sx Rx ms :
  let top:=bv_unsigned sp in let table:=bmapA (DState.d_blocks d) lib in
  208+depth<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> rep m table p g -> gz_in_heapA table g lib ->
  Branch.saved_frame top p j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 got m ->
  K.result p ai base cap got top gp tp f fc m d lb lib fk g L R lo B er (h,dx) sx Rx ms ->
  evtF psegsAUS Rx (Y.outcome D L R m d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx) ms.
Proof.
  intros top table deep parent repr owned frame
    (fx & fcx & floats & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & mf & libx & -> & report & stable).
  pose proof parent as [(_ & _ & _ & _ & upper & sys & _ & _ & low & _) (_ & aligned & _ & _ & capsp & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  fold top in aligned,upper,room,report. change (ATOP+4096<=lo) in low;change depth with 32768 in deep.
  set (q:=top-208). assert (wordq:bv_unsigned (wz q)=q) by (apply wa_unsigned;unfold q;pose proof (@ATOP_lo rc);lia).
  replace (wz (top-80-128)) with (wz q) in report by (unfold q;f_equal;ring).
  destruct (GzipAvailErrorFrameAU.restore resv 208 D ticks L R m st d lb lib fk ra sp tp fc lo B p g sx dx mf libx fcx Rx
      ltac:(lia) eq_refl deep parent repr owned report) as (saved & places & full_stack & finish).
  pose proof (proj1 (proj2 (proj1 report))) as valid.
  replace (ret_pc K.return_address) with K.return_address by (apply bv_eq;vm_compute;reflexivity).
  set (inner:=top-80). destruct frame as [outer_frame inner_frame].
  assert (oca:rw_cells psegsAUS mf inner (CB 12 j::C4 (wz got)::W.gav_savedAU s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply saved;[unfold inner;lia|change (inner+80<=top);unfold inner;lia|exact outer_frame]. }
  pose proof (rw_cells_merge psegsAUS mf inner [] [CB 12 j;C4 (wz got)] _ oca) as outer.
  replace (top-80-128) with q in inner_frame by (unfold q;ring).
  match type of inner_frame with rw_cells _ _ _ (?spill++?sv) =>
    assert (inside:rw_cells psegsAUS mf q (spill++sv)) by (eapply saved;[unfold q;lia|change (q+128<=top);unfold q;lia|exact inner_frame]);
    pose proof (rw_cells_merge psegsAUS mf q [] spill sv inside) as installed end.
  destruct (places 128 inner ltac:(lia) ltac:(unfold q,inner;lia) ltac:(unfold inner;lia)
      ltac:(unfold inner;rewrite Zminus_mod,aligned;reflexivity)) as (geo & fp).
  destruct (places 80 top ltac:(lia) ltac:(unfold q;lia) ltac:(lia) aligned) as (geo2 & fp2).
  replace q with (inner+ -128) in installed by (unfold q,inner;ring).
  eapply evtF_cut;[eapply GzLoadWalkPfAU.gz_load_gzerr_ret_walkAU|].
  { unfold GzLoadWalkPfAU.gld_midAU;split;[exact installed|]. split;[eapply (proj1 (stk_split _ _ lo (inner+ -128) top full_stack ltac:(unfold inner;lia)))|].
    exact (conj valid (conj geo fp)). }
  intros intermediate (-> & _). replace (ret_pc _) with (wz (AddrAUS.f_gz_avail+436)) by (apply bv_eq;vm_compute;reflexivity).
  eapply evtF_mono;[eapply W.gz_avail_load_fail_walkAU|].
  { unfold W.gav_midAU;split;[exact outer|]. split;[eapply (proj1 (stk_split _ _ lo inner top full_stack ltac:(unfold q,inner;lia)))|].
    exact (conj valid (conj geo2 fp2)). }
  intros state (-> & _). unfold Y.outcome;cbv zeta. exists fx,fcx,libx;split;[|exact (conj finish stable)].
  unfold Y.returned;do 14 eexists. unfold top;rewrite Z_to_bv_bv_unsigned;reflexivity.
Qed.
End Exit.
