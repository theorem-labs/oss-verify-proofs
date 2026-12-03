(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushStagedAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushStagedAU SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_hinsPfA ArmFrameEntSA ArmFrameKitSA ASpPresSAU DriverDispatchA DriverRuntimeKitA DriverOperationsA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Import ListNotations.
Open Scope Z_scope.
Module S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushStagedAU.
Module C := S.C.
Module E := S.E.
Module Guard := S.Guard.
Module Site := S.Site.
Module Zone := S.Zone.
Section Input.
Context {rc : runConstT}.
Variable resv : list (Z*Z).

Definition buffers F m input output bytes :=
  0<input<2^64 /\ 0<output<2^64 /\ AddrAUS.img_hi<=input /\ input+8192<=ac_lo F /\
  (input+8192<=V_A F \/ V_A F+SAU_V_SIZE<=input) /\
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz input)] /\
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz output)] /\
  zlength bytes<=8192 /\ Forall (fun b=>0<=b<256) bytes /\ bytes_at psegsAUS m input (to_bytes bytes).

Lemma input_geometry F fb R d s m c sv la lbl err p :
  C.ctx23 resv F fb sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
  0<p<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz p)] ->
  AddrAUS.img_hi<=p /\ p+8192<=ac_lo F /\ (p+8192<=V_A F \/ V_A F+SAU_V_SIZE<=p).
Proof.
  intros (ctx & _ & fake & _) opened range cell.
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  destruct scratch as (_ & _ & _ & _ & tail & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3 & layout & cin & _).
  assert (member: In (p1,a1,8208) (ac_lb (arm_ctxA F fb)++la++lbl)).
  { apply in_or_app;right;apply in_or_app;left;rewrite layout;apply in_or_app;right;cbn;tauto. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ heap member) as (block & _).
  change (S.Block.ablk a1 (a1+8208)) in block. pose proof (S.Block.ablk_lin _ _ block) as (img & pos & upper & high).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.V_apart_blk AI (arm_ctxA F fb) 0 R s la lbl m heap (actx_site_pushA F fb ctx fake) _ member) as apart.
  change (a1+8208<=V_A F \/ V_A F+SAU_V_SIZE<=a1) in apart.
  pose proof (f_equal bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ cell cin)) as eq. rewrite !MState.unsigned_lit in eq by lia.
  unfold S.Block.AIMG_HI in img. pose proof ctx as (_ & floor & _). lia.
Qed.

Definition operands : Prop :=
  forall F FB R d m sv Ry dy sy my cy hw pv slot hn z ist input output bytes
         s8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
    C.ctx23 resv F FB sv -> Zone.fpk (ac_L F) R Ry ->
    C.st23c LR HP AI F FB Ry dy sy my cy sv hw ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m my ->
    C.room23 d 21 dy -> frm0 fc -> DriverRuntimeKitA.kit my -> C.src23 dy cy slot hn z ist pv hw ->
    buffers F my input output bytes ->
    implMDA Ry (S.after_stage resv slot hn z ist (d_t dy) bytes dy) sy (E.final F FB R d m sv)
      (MS (arm_regsSAU F FB (wz 2) (wz Guard.stage_return) (wz (ac_gp F)) (wz RATP_A)
           t0 t1 t2 (wz (zlength bytes)) a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz Guard.input_base)
           s8 (wz Guard.output_base) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz Guard.stage_return) fc None my (seg_rom psegsAUS)).

Lemma stage_return : operands -> S.remaining resv.
Proof.
  intros next F FB R d m sv Rx dx sx mx cx hw pv slot hn z ist input output s8 fr fc bytes dy sy Ry msy
    context grow state keep budget round kit source ip op cin cout
    (la & lbl & err & u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & my & cy &
     -> & -> & le & opened & handles & arena & model & pc & valid & cap & bounded & contents & writes & mono & pres).
  rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
  pose proof state as (fp & inv & ((lo & mid & frame) & hncell) & fk).
  pose proof inv as (la0 & lbl0 & err0 & opened0). pose proof opened0 as (_ & _ & _ & _ & _ & heap & _).
  pose proof context as (ctx & top & fake & saves & reserve).
  destruct (input_geometry F FB Rx dx sx mx cx sv la0 lbl0 err0 input context opened0 ip cin)
    as (ilow & ihigh & apart).
  pose proof ctx as (_ & floor & depth & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vimg & _).
  pose proof (SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm_top.
  unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. unfold SAU_V_SIZE in vm_top.
  unfold Site.stageWA,Site.STAGE_DEPTH_A in writes. change (V_A (arm_ctxA F FB)) with (V_A F) in writes.
  assert (inv' : MemInvAc LR HP AI (arm_ctxA F FB) Ry dy sx my cy) by (exists la,lbl,err;exact opened).
  assert (frame' : dframeA F FB lo mid sv my).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;
      [exact saves|exact frame|exact writes|exact mono|].
    cbn [disjoint_from]. repeat split;first [exact I|left;lia|right;lia]. }
  assert (hncell' : rw_cells psegsAUS my (ac_s1 F+112) [C8 hw]).
  { eapply rw_cells_transport;[exact hncell|exact writes|exact mono|].
    cbn [disjoint_from cells_size csize]. repeat split;first [exact I|left;lia|right;lia]. }
  assert (fk' : dfkA FB my) by (eapply SAU_A16_sites.dfk_pres16;[exact ctx|exact heap|exact pres|exact fk]).
  assert (kept : presFA AI (arm_ctxA F FB) (winArmSAU F FB) mx my).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken;[exact pres|intros a h;right;exact h]. }
  assert (field : forall a v, a+8<=AddrAUS.img_hi -> rw_cells psegsAUS mx a [C8 v] -> rw_cells psegsAUS my a [C8 v]).
  { intros a v hi cell. eapply rw_cells_transport;[exact cell|exact writes|exact mono|].
    pose proof (@ATOP_lo rc). unfold ATOP_MIN in *. cbn [disjoint_from cells_size csize].
    repeat split;first [exact I|left;lia|right;lia]. }
  assert (table : d_t dy=d_t dx) by (rewrite model;reflexivity).
  rewrite <- table. eapply (next F FB R d m sv Ry dy sx my cy hw pv slot hn z ist input output bytes).
  - exact context.
  - eapply Zone.fpk_trans;[exact grow|apply Zone.fpk_of_le;exact le].
  - split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.fpA_mono F Rx Ry le fp)|]. split;[exact inv'|].
    split;[split;[now exists lo,mid|exact hncell']|exact fk'].
  - eapply C.presFA_trans23;[exact keep|exact kept].
  - destruct budget as (room & gz & advance & _). split;[exact room|]. split;[exact gz|]. split;[|exact valid].
    rewrite model. eapply SAU_A16_sites.mf_stage16;[exact advance|exact pc].
  - exact round.
  - eapply DriverDispatchA.exit_kit_keep;[exact kit|exact kept|eapply C.minvc_glob23;exact inv'].
  - unfold C.src23,pws in *. rewrite handles, model. exact source.
  - unfold buffers. exact (conj ip (conj op (conj ilow (conj ihigh (conj apart
      (conj (field AddrAUS.d_sc_in _ ltac:(lia) cin) (conj (field AddrAUS.d_sc_out _ ltac:(lia) cout) (conj cap (conj bounded contents))))))))).
Qed.
Lemma operation : DriverCloseSiteA.close_spec resv -> operands -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrOperationsAU.operation resv 20%N.
Proof. intros close reads. apply S.staged;[exact close|exact (stage_return reads)]. Qed.
End Input.
