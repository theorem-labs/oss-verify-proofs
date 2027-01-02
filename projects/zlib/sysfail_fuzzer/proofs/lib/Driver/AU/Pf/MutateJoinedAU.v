(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU MutateReportedAU MutateReportFrameAU MutatePrintSitesAU
    MutateOutputWalkAU MutateReturnFrameAU DriverAstrRetainedPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameKitSA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel MutateAllocationModel MutateResultModel.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateOutputWalkAU.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateReportFrameAU.
Module Sites := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutatePrintSitesAU.
Section Joined.
Context {rc:runConstT} (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
Local Notation line bit mode n off reported mask := (SU_A27_H.mut_line27U bit mode n (off mod n) reported (1+Z.of_N mask)).
Lemma output_model bit mode n off mask bs reported (d:DS) :
  zlength bs=MutateAllocationModel.requested mode off n ->
  MutateResultModel.finish resv bit mode n off mask (bs,reported) d =
    bindD (znote psa_so set_so_psa (line bit mode n off reported mask)) (fun _=>MutateReportedAU.tree resv bit bs) d.
Proof. intro size. unfold MutateReportedAU.tree,MutateFileEndAU.tree. rewrite size;reflexivity. Qed.
Theorem run F FB R0 R (d0 d:DS) s m0 m c sv la lb er bit q bs mode n off mask reported count
    (link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6:word) fr fc :
  MutateAllocationAU.base resv F FB sv R0 d0 m0 -> fpA F R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  Inv.MemInvAo (DriverAstrRetainedPendingAU.view bs q) HP AI (arm_ctxA F FB) R d s m c la lb er ->
  dinv d -> dfkA FB m -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> ArmKitPA.mfSA 0 d0 d ->
  MutateReturnFrameAU.locals F FB sv m bit mode n -> rw_cells psegsAUS m (ac_s1 F+40) [C8 (wz q)] ->
  0<zlength bs<=65536 -> Forall (fun b=>0<=b<256) bs -> zlength bs=MutateAllocationModel.requested mode off n ->
  (mode<3)%N -> 0<n<2^64 -> (mask<255)%N -> 0<=count<2^64 -> ((mode=2)%N -> reported=count) -> frm0 fc ->
  implMDA R (MutateResultModel.finish resv bit mode n off mask (bs,reported) d) s (MutateAllocationAU.final F FB R0 d0 m0 sv)
     (MS (arm_regsSAU F FB (wz (1+Z.of_N mask)) link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
        (wz (MutateModel.kind bit)) (wz (V_A F)) (wz (zlength bs)) (wz count) s10 (wz (off mod n)) t3 t4 t5 t6)
       fr (wz Walk.note_with_kind_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros base fp prior inv di fake kept budget ((lo & mid & df) & kind & flag & md & vm & sn) slot len bytes size mr nr mask_bound count_bound effect round.
  pose proof base as (ctx & _ & ((_ & _ & out) & _) & _). pose proof ctx as (ok & top & block & lsv & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block) as (site & free0 & free3 & _).
  pose proof (Frame.payload (arm_ctxA F FB) R d s m c la lb er bs q inv (proj1 len)) as (_ & ptr & below & _).
  pose proof inv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
  pose proof ok as (align & low & depth & ceiling & _ & _ & _ & arena & _).
  pose proof (MutateAllocationAU.C.hn_num23 resv F FB sv ctx) as (_ & endsp & _).
  pose proof (@ATOP_lo rc) as floor. pose proof (@ATOP_hi rc) as limit.
  assert (sp_range:HIGHMEM_LO<=ac_s1 F) by (clear -top low depth floor;unfold HIGHMEM_LO,ARM_STACK_A,SAU_DS_FRAME in *;lia).
  assert (div:ac_s1 F mod 16=0) by (clear -align top;unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia).
  assert (rng:ExecF.rng R (ac_s1 F+64) 56).
  { eapply ExecF.rng_sub;[exact (proj1 fp)|unfold ARM_STACK_A,SAU_DS_FRAME in top,depth;lia|unfold SAU_DS_FRAME in top;lia]. }
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ budget) as ob.
  assert (space:d_out_bytes d+239<2^63) by (clear -out ob;unfold ARM_OUT_MAX,ARM_NOTES_MAX in out;lia).
  set (pos:=off mod n) in *. set (maskz:=1+Z.of_N mask) in *.
  pose proof (Z.mod_pos_bound off n (proj1 nr)) as pos_bound. fold pos in pos_bound.
  assert (mask_range:1<=maskz<=255) by (unfold maskz;lia).
  pose proof (Sites.arguments (arm_ctxA F FB) R d s m c la lb er _ bit (Z.of_N mode) n pos count maskz
     inv fp ltac:(clear -mr;lia) nr pos_bound count_bound mask_range) as (fmt & args).
  set (l:=SU_A27_H.mut_line27U bit mode n pos reported maskz).
  pose proof (SU_A27_H.mut_line_len27U bit mode n pos reported maskz) as ll. fold l in ll.
  rewrite output_model by exact size. apply MutateAllocationAU.C.implMDA_prefix23.
  unfold arm_regsSAU. eapply Walk.note_with_kind with (mode:=Z.of_N mode)(count:=count)(compressed:=bit)(size:=wz n);
    [clear -mr;lia|exact count_bound|exact mi|exact flag|exact md|exact sn|exact sp_range|clear -endsp;lia|exact rng|]. apply ExecF.evtF_done.
  eapply MutateAllocationAU.C.implMDA_bindD23.
  - eapply (Sites.note resv close bs q ltac:(clear -ptr below limit len;lia) (arm_ctxA F FB) R d s m c Sites.fmt l
      (SU_A27_H.mut_args27U bit (Z.of_N mode) n pos count maskz) AddrAUS.d___str__78 (ac_s1 F) []);
    first [exact site|exact fp|solve [exists la,lb,er;exact inv]|exact free0|exact free3|exact div|exact fmt|exact args|exact ll|exact space|exact round|idtac].
    + change (ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A<=ac_s1 F).
      unfold SAU_DS_FRAME in top. unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A;lia.
    + change (ac_s1 F+0<=ac_sp F-32);unfold SAU_DS_FRAME in top;lia.
    + apply bytes_at_nil;clear -endsp sp_range;unfold HIGHMEM_LO in sp_range;lia.
    + pose proof (SU_A27_H.mut_line_lenr27U bit (Z.of_N mode) n pos reported count maskz ltac:(lia)
         ltac:(intro eq;apply effect,N2Z.inj;exact eq)) as value.
      pose proof (SU_A27_H.mut_renders27U bit (Z.of_N mode) n pos count maskz ltac:(clear -mr;lia) nr pos_bound count_bound mask_range) as rendered.
      rewrite N2Z.id in value,rendered. unfold l,Sites.fmt;now rewrite value.
    + apply SU_A27_H.mut_fp_calls27U.
    + apply SU_A27_H.mut_line_bytes27U.
  - intros u dx sx rx ms (growth & raw).
    destruct (Frame.resume resv F FB sv R d m c lo mid bs q Walk.note_return (wz maskz) (wz (MutateModel.kind bit))
        (wz (V_A F)) (wz (zlength bs)) (wz count) s10 (wz pos) l u dx sx rx ms ctx fp df fake slot di space ltac:(clear -ll;lia)
        ltac:(apply bv_eq;vm_compute;reflexivity) growth raw)
      as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & cx & -> & round' & fpx & (la' & lb' & er' & inv') & df' & fake' & pres & slot' & frame & valid).
    cbn [snd] in inv',frame,valid.
    eapply (MutateReportedAU.run resv close F FB R0 rx d0 dx sx m0 mx cx sv lo mid la' lb' er' bit q bs);
      first [exact base|exact fpx|exact inv'|exact valid|exact df'|exact fake'|exact slot'|exact len|exact bytes|exact round'|idtac].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact prior|exact growth].
    + eapply MutateAllocationAU.C.presFA_trans23;[exact kept|exact pres].
    + eapply (ArmKitPA.mf_transA 0 1);[exact budget|exact frame|lia|lia].
Qed.
End Joined.

 
Lemma load_kind {rc:runConstT} (Q:machine_state->Prop) R m F FB mask link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 old kind s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  mem_inv psegsAUS m -> rw_cells psegsAUS m (ac_s1 F+64) [C8 kind] ->
  HIGHMEM_LO<=ac_s1 F -> ac_s1 F+72<=2^64 -> ExecF.rng R (ac_s1 F+64) 8 ->
  ExecF.evtF psegsAUS R Q
     (MS (arm_regsSAU F FB mask link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
       kind (wz (V_A F)) s8 s9 s10 s11 t3 t4 t5 t6) fr (wz Walk.note_with_kind_entry) fc None m (seg_rom psegsAUS)) ->
  ExecF.evtF psegsAUS R Q
     (MS (arm_regsSAU F FB mask link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
       old (wz (V_A F)) s8 s9 s10 s11 t3 t4 t5 t6) fr (wz Walk.note_join) fc None m (seg_rom psegsAUS)).
Proof.
  intros mi cell high room range next. unfold arm_regsSAU,Walk.note_join. zstep. exact next.
Qed.
