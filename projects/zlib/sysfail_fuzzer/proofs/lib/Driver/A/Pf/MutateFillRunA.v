(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateAllocationA MutateGrantedA MutateCopiedA MutateReturnFrameA MutateJoinedA MutateFilledA
  SA_A27_s6_stmt SA_A27_s6f SA_A27_s6f_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA StreamAreaA ArmReadKitSA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateResultModel MutateAllocationModel MutateModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Run.
Context {rc:runConstT} (resv:list (Z*Z)) (close:DriverCloseSiteA.close_spec resv).
Theorem run F FB sv R d0 dy s m0 mz m c bit bs n off len mask raw Rz tab p A la lb er
    ra x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 fr fc :
  let dz:=FilingModel.grant dy p (16+n) in let bytes:=firstn (Z.to_nat n) bs in
  MutateGrantedA.state resv F FB sv R d0 dy s m0 mz c bit 2 bs n off len mask raw Rz tab p A la lb er ->
  MutateCopiedA.restored F FB Rz dy s m0 m c p A n la lb er tab -> MutateReturnFrameA.locals F FB sv m (A+16) n bit n mask ->
  rw_cells psegsAS m (A+16) [CB (Z.to_nat n) (to_bytes bytes)] -> frm0 fc ->
  ExecF.evtF psegsAS Rz (fun ms=>implMDA Rz (MutateGrantedA.tree resv bit 2 bs n off len mask dz) s (MutateAllocationA.final F FB R d0 m0 sv) ms)
    (MS (mkR ra (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz (ac_sp F)) (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (len mod n+1)) (wz (len mod n)) (wz len) (wz (off mod n)) (wz n) (wz 2) (wz SHB)
      x28 x29 x30 x31) fr (wz SA_A27_s6_stmt.SA27_FILL) fc None m (seg_rom psegsAS)).
Proof.
  intros dz bytes granted restored locals copied round.
  pose proof granted as (base & facts & _ & _ & amount & size & fp & growth & valid & budget & _).
  change (zlength bytes=n) in size. change (dinv dz) in valid. change (ArmKitPA.mfSA 0 d0 dz) in budget.
  pose proof base as (ctx & _ & room & _). pose proof ctx as (ok & top & block & _).
  pose proof ok as (_ & low & depth & ceiling & limit & _ & _ & arena_top & _).
  pose proof facts as (_ & _ & _ & _ & bst & nr & _ & _ & _ & mr).
  pose proof restored as (_ & inv & _). pose proof inv as (_ & relation & _ & _ & _ & heap & _).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ProgramInputA.available (LibRepFullA.librepFullAH tab) HP AI F FB Rz dz s m c ok top block fp
    (ex_intro _ ((p,A,16+n)::la) (ex_intro _ lb (ex_intro _ er inv))) ltac:(rewrite (ArmKitPA.mf_progA _ _ _ budget);exact (proj2 room))) as
    (vat & _ & mi & (wfc & aligned & _) & _ & _ & _ & _ & _ & _ & _ & szv & _ & arv & _ & _ & _ & _ & vr & vsr & _).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) Rz s m p A la lb n (proj1 nr) heap)
    as (_ & _ & _ & ar & _ & below & br & bsr & sz).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.V_apart_blk AI (arm_ctxA F FB) 0 Rz s ((p,A,16+n)::la) lb m heap site (p,A,16+n)
    ltac:(apply in_or_app;right;now left)) as apart.
  change (A+(16+n)<=V_A F \/ V_A F+SA_V_SIZE<=A) in apart.
  pose proof (ArmReadKitSA.v_belowA F (actx_okA_site F ok)) as vbelow.
  pose proof (MutateAllocationA.C.hn_num23 resv F FB sv ctx) as (_ & endsp & _).
  pose proof locals as (_ & pair & maskcell & flag & _).
  assert (three:rw_cells psegsAS m (ac_s1 F+56) [C8 (wz (1+Z.of_N mask));C8 (wz (Z.b2z bit))]).
  { apply (proj2 (rw_cells_app _ _ _ [C8 _] [C8 _])). split;[exact maskcell|].
    replace (ac_s1 F+56+Z.of_nat (cells_size [C8 (wz (1+Z.of_N mask))])) with (ac_s1 F+64) by (cbn;lia);exact flag. }
  assert (four:rw_cells psegsAS m (ac_s1 F+40) [C8 (wz (A+16));C8 (wz n);C8 (wz (1+Z.of_N mask));C8 (wz (Z.b2z bit))]).
  { apply (proj2 (rw_cells_app _ _ _ [C8 _;C8 _] [C8 _;C8 _])). split;[exact pair|].
    replace (ac_s1 F+40+Z.of_nat (cells_size [C8 (wz (A+16));C8 (wz n)])) with (ac_s1 F+56) by (cbn;lia);exact three. }
  unfold SA_DS_FRAME in top. unfold ARM_STACK_A in depth.
  assert (sp_range:HIGHMEM_LO<=ac_s1 F) by (pose proof (@ATOP_lo rc);clear -H low depth top;unfold HIGHMEM_LO;lia).
  assert (stack_range:ExecF.rng Rz (ac_s1 F+40) 80) by (eapply ExecF.rng_sub;[exact (proj1 fp)|clear -depth top;lia|clear -arena_top top;lia]).
  assert (blen:length (to_bytes bytes)=Z.to_nat n) by (unfold to_bytes;rewrite length_map;unfold zlength in size;rewrite <-size,Nat2Z.id;reflexivity).
  set (pos:=off mod n). set (r:=len mod n).
  assert (pr:0<=pos<n) by (apply Z.mod_pos_bound;lia). assert (lr:0<=r<n) by (apply Z.mod_pos_bound;lia).
  eapply (SA_A27_s6f.sa27_s6f _ Rz (ac_s1 F) (ac_s1 F) (V_A F) (A+16) pos n r (1+Z.of_N mask) (Z.b2z bit) c (to_bytes bytes));
    [exact (proj1 nr)|exact pr|exact lr|clear -mr;lia|destruct bit;cbn [Z.b2z];lia|exact blen|exact wfc|exact aligned|exact vat|exact szv|exact arv|exact mi|
     exact copied|exact sz|exact ar|exact four|clear -apart;unfold SA_V_SIZE,VSIZE in *;lia|clear -below low depth top;lia|
     clear -vbelow low depth top;unfold SA_V_SIZE,VSIZE in *;lia|exact sp_range|clear -endsp;lia|exact stack_range|exact vr|exact vsr|exact br|exact bsr|].
  intros after vm updated updates mono mi' y5 y6 y10 y11 y12 y13 y14 y16 y28 y29.
  set (w:=MutateResultModel.span n pos (1+r)).
  assert (same:SA_A27_s6f_stmt.sa27_lenf r pos n=w).
  { unfold w,MutateResultModel.span,SA_A27_s6f_stmt.sa27_lenf. destruct (Z.ltb_spec r (n-pos)),(Z.ltb_spec (n-pos) (1+r));lia. }
  assert (rng:mv_rng c=d_rng dz) by (unfold vm_rel in relation;tauto).
  rewrite same,rng in vm,updated. rewrite same.
  assert (typed:Forall (fun b=>0<=b<256) bytes) by (apply DriverDFacts.bytes_ok_firstn;exact bst).
  pose proof (MutateResultModel.fill_result bytes n off len mask dz (proj1 nr) size typed valid) as result. cbv beta zeta in result. fold pos r w in result.
  destruct (fill_bytes (Z.to_nat w) (d_rng dz) []) as [fresh seed] eqn:draw.
  cbn [fst snd] in vm,updated. set (out:=firstn (Z.to_nat pos) bytes++fresh++skipn (Z.to_nat (pos+w)) bytes) in *.
  destruct result as (model & out_len & out_ok & rng_ok & valid' & frame').
  assert (width:0<=w<=n-pos) by (unfold w,MutateResultModel.span;destruct (Z.ltb_spec (n-pos) (1+r));lia).
  assert (written:bytes_at psegsAS after (A+16) (to_bytes out)).
  { pose proof (proj2 (proj1 updated)) as data. cbn [cells_bytes cbytes] in data;rewrite app_nil_r in data.
    unfold out. rewrite SU_A27_H.fill_bytes27U;[exact data|exact (proj1 pr)|exact (proj1 width)|rewrite size;clear -width;lia]. }
  destruct (MutateFilledA.file F FB sv Rz dy s m0 m after c p A n la lb er tab bit n mask out seed ok top block (proj1 nr) rng_ok
    restored locals updates mono mi' vm out_len written) as (view & ((lo & mid & df) & pair' & _ & flag' & kind' & sn') & fake' & kept').
  apply ExecF.evtF_done. unfold implMDA,MutateGrantedA.tree. rewrite MutateResultModel.run. fold bytes dz. rewrite model.
  assert (total:ArmKitPA.mfSA 0 d0 (sd_rng dz seed)) by (eapply (ArmKitPA.mf_transA 0 0 _ dz);[exact budget|exact frame'|lia|lia]).
  eapply (MutateJoinedA.resume resv close F FB R d0 m0 sv Rz (sd_rng dz seed) s after (set_rng c seed) la lb er p A (16+n) lo mid tab bit 2 n off mask w w out);
    first [exact base|exact fp|exact growth|exact view|exact valid'|exact total|
      exact df|exact fake'|exact kept'|now rewrite out_len|exact flag'|exact kind'|exact sn'|exact nr|exact mr|exact round|exact out_ok|exact out_len|reflexivity|lia].
Qed.
End Run.
