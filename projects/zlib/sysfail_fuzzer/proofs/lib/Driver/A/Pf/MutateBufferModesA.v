(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateAllocationA MutateGrantedA MutateCopiedA MutateReturnFrameA MutateJoinedA
  MutateFillRunA MutatePayloadA SA_A27_s5_stmt SA_A27_s6 SA_A27_s6x SA_A27_s6x_stmt SA_A27_s7.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_mut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamAreaA DriverCloseSiteA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateResultModel MutateAllocationModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Mode.
Context {rc:runConstT} (resv:list (Z*Z)) (close:DriverCloseSiteA.close_spec resv).
Theorem complete : MutateCopiedA.remaining resv.
Proof.
  intros F FB sv R d0 dy s m0 mz mx c bit mode bs n off len mask pv raw Rz tab p A la lb er fr fc ms dz
    _ granted saved round moved opened restored returned.
  set (k:=MutateAllocationModel.requested mode off n) in *.
  set (bytes:=firstn (Z.to_nat k) bs) in *.
  destruct returned as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & my & -> & mu & wm & mi & copied & shadow & stack).
  pose proof restored as (old & inv & fake & kept).
  cbn [ms_mem MS] in old,inv,fake,kept.
  pose proof granted as (base & facts & raw_bound & mask_value & amount & eqlen & fp & growth & valid & budget & _ & _ & frm & _).
  pose proof base as (ctx & _). pose proof ctx as (ok & top & block & count & _).
  pose proof ok as (_ & low & depth & ceiling & limit & _ & _ & arena_top & _).
  pose proof facts as (_ & _ & _ & size & bbytes & nr & off_bound & len_bound & mode_bound & mask_bound).
  change (zlength bytes=k) in eqlen. change (FilingModel.grant dy p (16+k)) with dz in inv,valid,budget.
  pose proof inv as (vat & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & all_stack & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) Rz s my p A la lb k ltac:(clear -amount;lia) heap) as (_ & _ & _ & mem_range & _ & below & data_fp & shadow_fp & unpoisoned).
  change (munch [(A+16,A+16+zlength bytes);(ac_s1 F-4096,ac_s1 F)] mx my) in mu. rewrite eqlen in mu.
  change (stk psegsAS my (ac_lo F) (ac_sp F)) in all_stack.
  pose proof (MutateReturnFrameA.after_copy F FB sv mz mx my bit mode pv n len mask (A+16) k ok top below frm saved moved mu wm all_stack)
    as locals. pose proof locals as (_ & pair & mc & bc & _).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
  assert (octets:bytes_at psegsAS my (A+16) (to_bytes bytes)).
  { pose proof (proj2 (proj1 copied)) as b. cbn [cells_bytes cbytes] in b. now rewrite app_nil_r in b. }
  assert (validbytes:Forall (fun b=>0<=b<256) bytes) by (apply DriverDFacts.bytes_ok_firstn;exact bbytes).
  unfold SA_DS_FRAME in top. unfold ARM_STACK_A in depth.
  set (pos:=off mod n) in *. set (maskz:=1+Z.of_N mask) in *.
  assert (positions:0<=pos<n) by (unfold pos;apply Z.mod_pos_bound;lia).
  assert (mr:1<=maskz<=255) by (unfold maskz;lia).
  assert (finish:forall after out reported (y10 y11 y12:word),
    (forall ss,MutateGrantedA.tree resv bit mode bs n off len mask dz ss=MutateResultModel.finish resv bit mode n off mask (out,reported) dz ss) ->
    mode<>2%N -> zlength out=k -> Forall (fun b=>0<=b<256) out ->
    munch [(A+16,A+16+k)] my after -> wmono psegsAS my after -> mem_inv psegsAS after -> bytes_at psegsAS after (A+16) (to_bytes out) ->
    ExecF.evtF psegsAS Rz (fun ms=>implMDA Rz (MutateGrantedA.tree resv bit mode bs n off len mask dz) s (MutateAllocationA.final F FB R d0 m0 sv) ms)
      (MS (mkR (wz SA_A27_s5_stmt.SA27_RET_CPY) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 (wz (Z.b2z bit)) (wz (ac_sp F)) (wz (ac_s1 F))
        y10 y11 y12 x13 x14 x15 x16 (wz maskz) (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (len mod n+1)) (wz (len mod n)) (wz len)
        (wz pos) (wz k) (wz (Z.of_N mode)) (wz SHB) x28 x29 x30 x31) fr (wz SA_A27_s6x_stmt.SA27_JOIN) fc None after (seg_rom psegsAS))).
  { intros after out reported y10 y11 y12 model nonfill olen typed writes monotone memory output.
    destruct (MutatePayloadA.file F FB sv Rz dy s m0 my after c p A k la lb er tab bit n mask out ok top block ltac:(clear -amount;lia) restored locals writes monotone memory olen output)
      as (view & ((lo & mid & df) & pair' & _ & bc' & kc' & sn') & fake' & kept').
    apply ExecF.evtF_done. unfold implMDA. rewrite model.
    eapply (MutateJoinedA.resume resv close F FB R d0 m0 sv Rz dz s after c la lb er p A (16+k) lo mid tab bit mode n off mask reported (len mod n+1) out);
      first [exact base|exact fp|exact growth|exact view|exact valid|exact budget|exact df|exact fake'|exact kept'|now rewrite olen|exact bc'|exact kc'|exact sn'|
        exact nr|exact mode_bound|exact mask_bound|exact round|exact olen|exact typed|congruence|lia]. }
  assert (sp_range:HIGHMEM_LO<=ac_s1 F).
  { pose proof (@ATOP_lo rc) as floor. clear -low depth top floor. unfold HIGHMEM_LO;lia. }
  pose proof (MutateAllocationA.C.hn_num23 resv F FB sv ctx) as (_ & endsp & _).
  assert (range:ExecF.rng Rz (ac_s1 F+40) 80).
  { eapply ExecF.rng_sub;[exact (proj1 fp)|clear -depth top;lia|clear -arena_top top;lia]. }
  assert (physical:ret_pc (wz SA_A27_s5_stmt.SA27_RET_CPY)=wz SA_A27_s5_stmt.SA27_RET_CPY) by (apply bv_eq;vm_compute;reflexivity).
  rewrite physical. apply MutateAllocationA.C.implMDA_prefix23.
  eapply (SA_A27_s6.sa27_s6 _ Rz (ac_s1 F) (ac_s1 F) (Z.of_N mode) maskz);
    [clear -mode_bound;lia|clear -mr;lia|exact mi|exact mc|exact sp_range|clear -endsp;lia|exact range| | |].
  - intro fill. assert (mode=2%N) by (apply N2Z.inj;exact fill). subst mode.
    eapply (MutateFillRunA.run resv close F FB sv R d0 dy s m0 mz my c bit bs n off len mask raw Rz tab p A la lb er);
      first [exact granted|exact restored|exact locals|exact round|idtac].
    assert (nbytes:length bytes=Z.to_nat n).
    { change (Z.of_nat (length bytes)=n) in eqlen. rewrite <-eqlen,Nat2Z.id. reflexivity. }
    rewrite nbytes in copied. exact copied.
  - intro one. assert (mode=1%N) by (apply N2Z.inj;exact one). subst mode.
    eapply (SA_A27_s7.sa27_s7n _ Rz (ac_s1 F) (ac_s1 F) (Z.b2z bit));
      [destruct bit;cbn [Z.b2z];lia|exact mi|exact bc|exact sp_range|clear -endsp;lia|exact range|].
    eapply (finish my bytes (1+len mod n));[|discriminate|exact eqlen|exact validbytes|apply munch_refl|apply wmono_refl|exact mi|exact octets].
    intro ss. unfold MutateGrantedA.tree. rewrite MutateResultModel.run. reflexivity.
  - intro zero. assert (mode=0%N) by (apply N2Z.inj;exact zero). subst mode.
    change (MutateAllocationModel.requested 0 off n) with n in k.
    set (out:=set_nthN (Z.to_N pos) bytes (Z.lxor (nthN (Z.to_N pos) bytes 0) maskz)).
    assert (olen:zlength out=k) by (unfold out;rewrite PA_mut.zlength_set_nthN;exact eqlen).
    assert (typed:Forall (fun b=>0<=b<256) out) by (apply SU_A27_H.flip_ok27U;[exact validbytes|lia]).
    assert (nbytes:length bytes=Z.to_nat k) by (unfold zlength in eqlen;rewrite <-eqlen,Nat2Z.id;reflexivity).
    rewrite nbytes in copied.
    destruct (proj1 (rw_cells_app psegsAS my (ac_s1 F+40) [C8 (wz (A+16))] [C8 (wz k)]) pair) as [dst _].
    eapply (SA_A27_s6x.sa27_s6x _ Rz (ac_s1 F) (ac_s1 F) (A+16) pos k maskz (Z.b2z bit) (to_bytes bytes));
      [exact (proj1 nr)|exact positions|exact mr|destruct bit;cbn [Z.b2z];lia|unfold to_bytes;now rewrite length_map|exact mi|exact copied|exact unpoisoned|
        exact mem_range|exact dst|exact bc|right;clear -below low depth top;lia|exact sp_range|clear -endsp;lia|exact range|exact data_fp|exact shadow_fp|].
    intros after updated writes monotone memory y10 y11 y12. apply (finish after out 0 y10 y11 y12);
      first [discriminate|exact olen|exact typed|exact writes|exact monotone|exact memory|idtac].
    + intro ss. unfold MutateGrantedA.tree. rewrite MutateResultModel.run. reflexivity.
    + pose proof (proj2 (proj1 updated)) as data. cbn [cells_bytes cbytes] in data. rewrite app_nil_r in data.
      unfold out. rewrite SU_A27_H.flip_bytes27U;[exact data|exact validbytes|rewrite eqlen;exact positions].
Qed.
End Mode.
