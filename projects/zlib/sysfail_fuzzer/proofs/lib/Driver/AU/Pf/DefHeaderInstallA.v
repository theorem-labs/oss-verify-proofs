(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderLayoutA DefHeaderPayloadA
  DefHeaderRecordA HeaderRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import -(notations) DslZlibS.
Import ListNotations. Local Open Scope Z_scope.

Section Install.
Context {rc : runConstT}.
Lemma prepare F FB d0 m0 sv r pv key hb before pre la lb er R (d : DS) s m c
  text time os xf crc ex nm cm ep np cp :
  let gh := DefHeaderRecordA.Model.hdr_rec8 text time os xf crc ex nm cm in
  let id := zt_next_hid (d_t d) in
  let final := sd_t d (snd (zt_new_head (d_t d) gh)) in
  let node := (key,hb-16,96) in
  actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  DefHeaderPayloadA.owned F FB d0 m0 sv r pv key hb before pre la lb er R d s m c ->
  HeaderRangesA.a8A_bufsA (pre++[node]) node m ex nm cm ep np cp ->
  rw_cells psegsAUS m hb (DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os)
    ep (match ex with Some bytes=>zlength bytes|None=>0 end) np cp (Z.b2z crc)) ->
  0<=time<2^32 -> (os<256)%N -> (xf<256)%N ->
  exists HA, HA id=Some hb /\ 0<id /\
    MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH HA) HP AI
      (arm_ctxA F FB) R final s m c (pre++node::la) lb er /\
    dinv final /\ In id (map fst (zt_heads (d_t final))) /\
    hd_lookup (zt_heads (d_t final)) id=gh /\ ~In id (map fst (zt_ibufs (d_t final))).
Proof.
  intros gh id final node ctx fake owned buffers cells clock os_range xf_range.
  destruct owned as (opened & [old oldrep] & mapped & handles & table & blocks & arena & src & fp &
    frame & fake_state & keep & _ & _ & mf & inv).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  assert (original : LR m d (pws c) la lb).
  { exists old. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.lrx_vmA _ _ _ _ _ _ _ m before d);eassumption. }
  destruct opened as (vat & rel & wf & chain & scratch & heap & _ & ef & rest).
  assert (entries: (pre++[node])++la = pre++node::la) by (rewrite <-app_assoc;reflexivity).
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L (arm_ctxA F FB))
    R (psa_m s) (LBa (arm_ctxA F FB) (pre++node::la) lb) m) in heap.
  pose proof heap as joined. rewrite <-entries in joined.
  rewrite (DefHeaderLayoutA.finish text time xf os ep np cp crc ex nm cm) in cells.
  assert (addr:hb-16+16=hb) by lia.
  rewrite <-addr in cells at 1.
  destruct (DefHeaderRecordA.register (arm_ctxA F FB) R la lb (pws c) d s m (pre++[node]) key (hb-16)
    text time os xf crc ex nm cm ep np cp joined original site buffers cells clock os_range xf_range)
    as (HA & pin & positive & rep & member & found & unused).
  rewrite addr in pin. rewrite entries in rep.
  exists HA. split;[exact pin|]. split;[exact positive|]. split.
  - unfold MemInvAo. split;[exact vat|]. split;[apply SA_A28_proof.vm_rel_sd_t28A;exact rel|].
    split;[apply SA_A28_proof.vm_wf_sd_t28A;exact wf|]. split;[exact chain|].
    split;[exact scratch|]. split;[exact heap|]. split;[exact rep|exact (conj ef rest)].
  - split;[|exact (conj member (conj found unused))].
    destruct inv as [w l a h0 h ids]. destruct w. constructor;[constructor| | | | |];cbn;assumption.
Qed.
End Install.
