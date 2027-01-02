(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU MutateGrantedAU MutateCopiedAU MutateReturnFrameAU
  MutateFilledAU MutateFillBytesAU MutateJoinedAU MutateCopyWalkAU FileArrayCellsAU InflateBackAccessA MutateHandleCopyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameKitSA ProgramInputA A_fillFW A_fillF DriverCloseSiteA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateResultModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_mut_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Fill := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillFW.
Module Region := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackAccessA.
Module W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateCopyWalkAU.
Section Run.
Context {rc:runConstT} (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
Theorem run F FB sv R d0 dy s m0 mz m c bit bs n off len mask raw Rz tab p A la lb er
      (link x5 x6 x7 x10 x11 x12 x14 x15 x16 x17 x28 x29 x30 x31:word) fr fc :
  let dz:=FilingModel.grant dy p (16+n) in let bytes:=firstn (Z.to_nat n) bs in let pos:=off mod n in let r:=len mod n in
  MutateGrantedAU.state resv F FB sv R d0 dy s m0 mz c bit 2 bs n off len mask raw Rz tab p A la lb er ->
  MutateCopiedAU.restored F FB Rz dy s m0 m c p A n la lb er tab ->
  MutateReturnFrameAU.locals F FB sv m bit 2 n -> rw_cells psegsAUS m (ac_s1 F+40) [C8 (wz (A+16))] ->
  rw_cells psegsAUS m (A+16) [CB (Z.to_nat n) (to_bytes bytes)] -> frm0 fc ->
  implMDA Rz (MutateGrantedAU.tree resv bit 2 bs n off len mask dz) s (MutateAllocationAU.final F FB R d0 m0 sv)
    (MS (arm_regsSAU F FB (wz (1+Z.of_N mask)) link (wz (ac_gp F)) (wz RATP_A) x5 x6 x7
      x10 x11 x12 (wz r) x14 x15 x16 x17 (wz (A+16)) (wz pos) (wz n) (wz (r+1)) (wz SHB) (wz pos) x28 x29 x30 x31)
     fr (wz W.fill_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros dz copy pos r granted restored locals slot copied round.
  pose proof granted as (base & facts & _ & _ & amount & size & fp & growth & valid & budget & _).
  change (zlength copy=n) in size. change (1<=n<=65536) in amount.
  pose proof base as (ctx & _ & room & _). pose proof ctx as (ok & top & block & count & _).
  pose proof facts as (_ & _ & _ & _ & bst & nr & ofr & lnr & _ & mr).
  pose proof restored as (_ & inv & _). pose proof inv as (_ & rel & _ & _ & _ & heap & _).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available (MutateHandleCopyAU.fixed tab) HP AI F FB Rz dz s m c ok top block fp
     (ex_intro _ ((p,A,16+n)::la) (ex_intro _ lb (ex_intro _ er inv))) ltac:(rewrite (ArmKitPA.mf_progA _ _ _ budget);exact (proj2 room))) as
    (vat & _ & mi & (wf & aligned & _) & stk0 & sroom & alow & sepv & _ & _ & shbase & szv & _ & arv & _ & vim & sfr & ifr & vr & vsr & _).
  pose proof (Inv.V_apart_blk AI (arm_ctxA F FB) 0 Rz s ((p,A,16+n)::la) lb m heap site (p,A,16+n)
    ltac:(apply in_or_app;right;now left)) as apart.
  change (A+(16+n)<=V_A F \/ V_A F+SAU_V_SIZE<=A) in apart.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) Rz s m p A la lb n (proj1 nr) heap)
    as (_ & qpos & _ & _ & _ & below & _).
  pose proof ok as (_ & floor & depth & ceiling & _ & _ & _ & arena & _).
  pose proof (MutateAllocationAU.C.hn_num23 resv F FB sv ctx) as (_ & endsp & _).
  unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
  assert (high:HIGHMEM_LO<=ac_s1 F) by (pose proof (@ATOP_lo rc);clear -H floor depth top;unfold HIGHMEM_LO;lia).
  assert (srng:ExecF.rng Rz (ac_s1 F+64) 32) by (eapply ExecF.rng_sub;[exact (proj1 fp)|clear -depth top;lia|clear -arena top;lia]).
  pose proof locals as (_ & _ & _ & _ & vm & _).
  assert (pr:0<=pos<n) by (unfold pos;apply Z.mod_pos_bound;lia).
  assert (rr:0<=r<n) by (unfold r;apply Z.mod_pos_bound;lia).
  assert (short:0<=r<65536).
  { unfold r. split;[apply Z.mod_pos_bound;lia|]. pose proof (Z.mod_le len n ltac:(lia) ltac:(lia));lia. }
  set (w:=Z.min (r+1) (n-pos)).
  assert (width:0<w<=n-pos) by (unfold w;lia).
  assert (span:MutateResultModel.span n pos (1+r)=w).
  { unfold MutateResultModel.span,w;destruct (Z.ltb_spec (n-pos) (1+r));lia. }
  pose proof (Inv.In_LBa_l (arm_ctxA F FB) ((p,A,16+n)::la) lb (p,A,16+n) ltac:(apply in_or_app;right;now left)) as member.
  destruct (Region.access _ Rz (psa_m s) _ m p A (16+n) (A+16+pos) w heap member ltac:(lia) ltac:(lia) (proj1 width))
    as ((shadow & _ & ar & img & _ & br & bsr & _) & _).
  destruct (FileArrayCellsAU.rw_cells_CB_split3_29 m (A+16) (Z.to_nat n) (Z.to_nat pos) (Z.to_nat w) (to_bytes copy) ltac:(lia) copied) as (_ & writable & _).
  rewrite Z2Nat.id in writable by lia.
  apply MutateAllocationAU.C.implMDA_prefix23. unfold arm_regsSAU. eapply W.fill_call with (size:=n)(len:=r)(vm:=wz (V_A F));
    [clear -qpos;lia|clear -below;pose proof (@ATOP_hi rc);lia|exact pr|exact (proj2 amount)|exact short|exact mi|exact vm|exact high|clear -endsp;lia| |].
  { eapply ExecF.rng_sub;[exact srng|lia|lia]. }
  fold w. eapply ExecF.evtF_mono.
  { eapply (Fill.dsl_fill_above_shadow_cells Rz (ac_s1 F) (V_A F) c (A+16+pos) w _ (ac_lo F) m fr fc);
    first [exact vat|exact wf|exact aligned|exact arv|exact vim|exact szv|exact writable|exact mi|exact stk0|exact sroom|exact alow|exact sepv|
      exact shbase|exact sfr|exact ifr|exact vr|exact vsr|solve [intros _;exact (conj br bsr)]|idtac].
    - exact (Z.lt_le_incl _ _ (proj1 width)).
    - clear -apart pr width;unfold SAU_V_SIZE,VSIZE in *;lia.
    - intros _. split;[lia|]. split;[exact ar|]. split;[|exact shadow].
      assert (bound:AddrAUS.d___asan_shadow_memory_dynamic_address+8<=Region.D.img_hi) by (apply Z.leb_le;reflexivity). lia.
    - right;clear -width below floor depth top;lia. }
  intros ms (ra & v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & after & -> & writes & wm & mi' & vat' & data & _).
  set (fresh:=H_fill.fb_list (Z.to_nat w) (d_rng dz)). set (seed:=H_fill.fb_last (Z.to_nat w) (d_rng dz)).
  assert (rng:mv_rng c=d_rng dz) by (unfold vm_rel in rel;tauto).
  rewrite rng in data,vat'. fold fresh in data. fold seed in vat'.
  set (out:=firstn (Z.to_nat pos) copy++fresh++skipn (Z.to_nat (pos+w)) copy).
  assert (draw:fill_bytes (Z.to_nat w) (d_rng dz) []=(fresh,seed)) by (rewrite SU_A29_proof.fill_bytes_fb29U;reflexivity).
  assert (typed:Forall (fun b=>0<=b<256) copy) by (apply DriverDFacts.bytes_ok_firstn;exact bst).
  pose proof (MutateResultModel.fill_result copy n off len mask dz (proj1 nr) size typed valid) as result. cbv beta zeta in result.
  fold pos r in result. rewrite span,draw in result. fold out in result. destruct result as (model & out_size & out_ok & seed_ok & valid' & frame').
  assert (length_fresh:zlength fresh=w).
  { pose proof (P_mut_model.fill_bytes_length (Z.to_nat w) (d_rng dz)) as bytes. rewrite draw in bytes. change (length fresh=Z.to_nat w) in bytes. change (Z.of_nat (length fresh)=w). rewrite bytes. apply Z2Nat.id;lia. }
  assert (complete:bytes_at psegsAUS after (A+16) (to_bytes out)).
  { eapply (MutateFillBytesAU.result m after (ac_s1 F) (V_A F) (A+16) n pos w copy fresh);
      first [exact copied|exact writes|exact wm|exact data|exact size|exact length_fresh|clear -pr;lia|clear -width;lia|
        clear -apart;unfold SAU_V_SIZE,VSIZE in *;lia|clear -below floor depth top;lia]. }
  assert (wide:munch [(V_A F+168,V_A F+176);(A+16,A+16+n);(ac_s1 F-16,ac_s1 F)] m after).
  { intros a away;apply writes. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.fillWA outside fst snd] in *;intuition lia. }
  destruct (MutateFilledAU.file resv close F FB sv Rz dy s m0 m after c p A n la lb er tab bit 2 n out seed
    ok top block (proj1 nr) seed_ok restored locals slot wide wm mi' vat' out_size complete) as (pending & local' & slot' & fake' & kept').
  assert (ret:ret_pc (wz W.fill_return)=wz W.fill_return) by (apply bv_eq;vm_compute;reflexivity).
  rewrite ret. apply MutateAllocationAU.C.implMDA_prefix23. eapply W.after_fill. eapply MutateJoinedAU.load_kind;
    [exact mi'|exact (proj1 (proj2 local'))|exact high|clear -endsp;lia|eapply ExecF.rng_sub;[exact srng|lia|lia]|].
  apply ExecF.evtF_done. unfold implMDA,MutateGrantedAU.tree. rewrite MutateResultModel.run. fold copy dz. rewrite model.
  assert (total:ArmKitPA.mfSA 0 d0 (sd_rng dz seed)) by (eapply (ArmKitPA.mf_transA 0 0 _ dz);[exact budget|exact frame'|lia|lia]).
  pose proof (MutateJoinedAU.run resv close F FB R Rz d0 (sd_rng dz seed) s m0 after (set_rng c seed) sv ((p,A,16+n)::la) lb er bit (A+16) out 2 n off mask w w
    ra v0 v1 v2 b0 b1 b2 b3 b4 b5 b6 b7 (wz SHB) v3 x29 x30 x31 fr fc base fp growth pending valid' fake' kept' total local' slot'
    ltac:(rewrite out_size;clear -amount;lia) out_ok out_size ltac:(reflexivity) nr mr ltac:(clear -width pr nr;lia) ltac:(reflexivity) round) as next.
  rewrite out_size in next. exact next.
Qed.
End Run.
