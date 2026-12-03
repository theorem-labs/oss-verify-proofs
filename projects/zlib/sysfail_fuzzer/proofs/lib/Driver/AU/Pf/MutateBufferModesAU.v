(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateModesAU MutateCopiedAU MutateGrantedAU MutateAllocationAU
  MutateCopyWalkAU MutateFlipWalkAU MutateJoinedAU MutatePayloadAU MutateFillBytesAU MutateFillRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_mut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel MutateResultModel MutateAllocationModel.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Mode.
Context {rc:runConstT} (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
Theorem complete : MutateCopiedAU.remaining resv.
Proof.
  apply MutateModesAU.through.
  intros F FB sv R d0 dy s m0 mz m c bit mode bs n off len mask raw Rz tab p A la lb er
     x5 x6 x7 x12 x14 x15 x16 x17 x28 x29 x30 x31 fr fc k bytes dz granted restored locals slot copied round.
  pose proof granted as (base & facts & raw_bound & mask_value & amount & size & fp & growth & valid & budget & _).
  pose proof base as (ctx & _). pose proof ctx as (ok & top & block & _).
  pose proof ok as (_ & low & depth & _ & _ & _ & _ & arena & _).
  pose proof facts as (_ & _ & _ & _ & byte_values & nr & ofr & lnr & modes & masks).
  pose proof restored as (_ & inv & _).
  pose proof inv as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
  pose proof locals as (_ & kind & _ & _ & vm & _).
  change (1<=k<=65536) in amount. change (zlength bytes=k) in size.
  assert (mb:raw mod 255+1=1+Z.of_N mask).
  { rewrite mask_value,N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 255) with 255. lia. }
  rewrite mb. set (pos:=off mod n) in *. set (r:=len mod n) in *.
  assert (pr:0<=pos<n) by (apply Z.mod_pos_bound;lia).
  assert (rr:0<=r<65536).
  { unfold r. split;[apply Z.mod_pos_bound;lia|]. pose proof (Z.mod_le len n ltac:(lia) ltac:(lia));lia. }
  assert (typed:Forall (fun b=>0<=b<256) bytes) by (apply DriverDFacts.bytes_ok_firstn;exact byte_values).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) Rz s m p A la lb k ltac:(lia) heap)
    as (_ & _ & _ & ar & _ & below & data_fp & shadow_fp & unpoisoned).
  pose proof (MutateAllocationAU.C.hn_num23 resv F FB sv ctx) as (_ & endsp & _).
  unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  assert (high:HIGHMEM_LO<=ac_s1 F) by (pose proof (@ATOP_lo rc);clear -H low depth top;unfold HIGHMEM_LO;lia).
  assert (range:ExecF.rng Rz (ac_s1 F+64) 32) by (eapply ExecF.rng_sub;[exact (proj1 fp)|clear -depth top;lia|clear -arena top;lia]).
  assert (finish:forall after out reported (a0 a1 a2:word),
    (forall ss,MutateGrantedAU.tree resv bit mode bs n off len mask dz ss=MutateResultModel.finish resv bit mode n off mask (out,reported) dz ss) ->
    mode<>2%N -> zlength out=k -> Forall (fun b=>0<=b<256) out ->
    munch [(A+16,A+16+k)] m after -> wmono psegsAUS m after -> mem_inv psegsAUS after ->
    bytes_at psegsAUS after (A+16) (to_bytes out) ->
    ExecF.evtF psegsAUS Rz (fun ms=>implMDA Rz (MutateGrantedAU.tree resv bit mode bs n off len mask dz) s (MutateAllocationAU.final F FB R d0 m0 sv) ms)
     (MS (arm_regsSAU F FB (wz (1+Z.of_N mask)) (wz MutateCopyWalkAU.copy_return) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7
       a0 a1 a2 (wz r) x14 x15 x16 x17 (wz (MutateModel.kind bit)) (wz (V_A F)) (wz k) (wz (r+1)) (wz SHB) (wz pos) x28 x29 x30 x31)
       fr (wz MutateJoinedAU.Walk.note_with_kind_entry) fc None after (seg_rom psegsAUS))).
  { intros after out reported a0 a1 a2 model nonfill olen octets writes mono memory output.
    destruct (MutatePayloadAU.file F FB sv Rz dy s m0 m after c p A k la lb er tab bit mode n out
       ok top block ltac:(clear -amount;lia) restored locals slot writes mono memory olen output) as (view & locals' & slot' & fake' & kept').
    apply ExecF.evtF_done. unfold implMDA. rewrite model.
    pose proof (MutateJoinedAU.run resv close F FB R Rz d0 dz s m0 after c sv ((p,A,16+k)::la) lb er bit (A+16) out mode n off mask reported (r+1)
      (wz MutateCopyWalkAU.copy_return) x5 x6 x7 a0 a1 a2 (wz r) x14 x15 x16 x17 (wz SHB) x28 x29 x30 x31 fr fc
      base fp growth view valid fake' kept' budget locals' slot' ltac:(rewrite olen;lia) octets olen modes nr masks ltac:(clear -rr;lia) ltac:(congruence) round) as next.
    rewrite olen in next. exact next. }
  assert (cases:mode=0%N \/ mode=1%N \/ mode=2%N) by lia.
  destruct cases as [zero|[one|two]];subst mode.
  - apply MutateAllocationAU.C.implMDA_prefix23.
    set (out:=set_nthN (Z.to_N pos) bytes (Z.lxor (nthN (Z.to_N pos) bytes 0) (1+Z.of_N mask))).
    assert (olen:zlength out=k) by (unfold out;rewrite PA_mut.zlength_set_nthN;exact size).
    assert (out_ok:Forall (fun b=>0<=b<256) out) by (apply SU_A27_H.flip_ok27U;[exact typed|lia]).
    eapply MutateFlipWalkAU.flip with (size:=k)(bs:=to_bytes bytes)(vm:=wz (V_A F))(kind:=wz (MutateModel.kind bit));
      [exact pr|clear -masks;lia|unfold to_bytes;rewrite length_map;unfold zlength in size;rewrite <-size,Nat2Z.id;reflexivity|
       exact mi|exact copied|exact unpoisoned|exact ar|exact kind|exact vm|right;clear -below low depth top;lia|
       exact high|clear -endsp;lia|exact range|exact data_fp|exact shadow_fp|].
    intros after updated writes mono memory y10 y11 y12. eapply (finish after out 0 y10 y11 y12);
      [|discriminate|exact olen|exact out_ok|exact writes|exact mono|exact memory|].
    + intro ss. unfold MutateGrantedAU.tree. rewrite MutateResultModel.run. reflexivity.
    + unfold out. rewrite SU_A27_H.flip_bytes27U;[eapply MutateFillBytesAU.octets;exact updated|exact typed|rewrite size;exact pr].
  - apply MutateAllocationAU.C.implMDA_prefix23.
    eapply MutateCopyWalkAU.after_prefix with (vm:=wz (V_A F));
      [exact mi|exact vm|exact high|clear -endsp;lia|eapply ExecF.rng_sub;[exact range|lia|lia]|].
    eapply MutateJoinedAU.load_kind;[exact mi|exact kind|exact high|clear -endsp;lia|eapply ExecF.rng_sub;[exact range|lia|lia]|].
    eapply (finish m bytes (1+r));[|discriminate|exact size|exact typed|apply munch_refl|apply wmono_refl|exact mi|eapply MutateFillBytesAU.octets;exact copied].
    intro ss. unfold MutateGrantedAU.tree. rewrite MutateResultModel.run. reflexivity.
  - eapply (MutateFillRunAU.run resv close F FB sv R d0 dy s m0 mz m c bit bs n off len mask raw Rz tab p A la lb er);
      first [exact granted|exact restored|exact locals|exact slot|exact copied|exact round].
Qed.
End Mode.
