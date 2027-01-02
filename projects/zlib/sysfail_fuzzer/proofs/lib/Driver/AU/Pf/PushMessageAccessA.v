(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCountersA InflatePushGuardA InflatePushReportEntryA
  InflatePushReportOutputA InflateCopyBodyA QueryAccessA StreamMessageAU StreamMessageDataA StreamMessageCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_nsiteS LibRepA LibRepAP ArmFrameKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Module Msg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.note_msg_siteSA.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Copy := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Module Counters := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.

Lemma pointer {rc:runConstT} F R d s m c slot z ist pv :
  MemInvAc LR HP AI F R d s m c -> (slot<16)%N ->
  h_p (nthN slot (d_h d) h_empty)=Some (ZO_def z ist) -> nthN slot (pws c) 0=pv ->
  0<pv /\ pv mod 8=0 /\ pv+112<=ATOP /\ rng R (pv+48) 8 /\ rng R (shadow_of(pv+48)) 1 /\
  u8ro psegsAUS m (shadow_of(pv+48)) [Z_to_bv 8 0] /\
  exists ma, rw_cells psegsAUS m (pv+48) [C8 (wz ma)] /\ (zs_msg z=MSG_NULL -> ma=0) /\
    (zs_msg z<>MSG_NULL -> 0<ma /\ Msg.msg_strSA m ma (ZApiMisc.zmsg (zs_msg z))).
Proof.
  intros (la & lbl & err & before) small selected at_slot.
  pose proof before as (_ & _ & _ & _ & _ & heap & (ha & _ & [_ reps] & _) & _).
  assert (mi:mem_inv psegsAUS m) by (unfold Heap.MemInvAo in before;tauto).
  assert (global:glob_shzSAU m) by (unfold Heap.MemInvAo in before;tauto).
  specialize (reps (N.to_nat slot) ltac:(lia)). unfold Lib.slot_repA in reps. rewrite <-!nthN_nth,selected,at_slot in reps.
  destruct reps as (_ & pos & (blk & owned & bot & top) & ds & _ & (S & pp & gh & zs & _) & _).
  change (0<pv<2^64) in pos.
  destruct zs as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & msg & cell) & _ & _ & _ & _ & _ & _ & aligned & _).
  assert (listed:In blk (ac_lb F++la++lbl)) by
    (apply in_or_app;right;apply in_or_app;left;apply Heap.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact owned).
  pose proof (Heap.blkA_range AI _ _ _ _ _ _ _ _ heap listed) as (_ & _ & upper).
  pose proof (QueryAccessA.slice F R (psa_m s) m la lbl heap blk (Heap.In_LBa_l _ _ _ _ listed)) as slices.
  pose proof (slices (pv+48) 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & access & _).
  pose proof (@ATOP_hi rc). unfold ATOP_MAX in *.
  assert (one:rng R (shadow_of(pv+48)) 1 /\ rw_cells psegsAUS m (shadow_of(pv+48)) [C1 (Z_to_bv 8 0)]).
  { apply InflatePushReportEntryA.shadow_read;[lia|lia|Z.div_mod_to_equations;lia|]. intros p n lo hi len;apply slices;lia. }
  destruct one as (shade & shadow). split;[lia|]. split;[exact aligned|]. split;[lia|]. split;[exact access|]. split;[exact shade|].
  split.
  - pose proof (SysStep.rw_cells_bytes_at _ _ _ _ shadow) as read. exact read.
  - exists (ma mod 2^64). split;[now rewrite Z_to_bv_mod64|].
    exact (StreamMessageDataA.deflate m _ ma mi (proj1 global) msg).
Qed.
