(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushEntryAU DriverAstrInflatePushStageAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushEntryAU InflatePushGuardA DriverAstrInflatePushStageAU InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA A_minvA DriverOperationsA DriverCloseSiteA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
Import ListNotations.
Open Scope Z_scope.
Module E := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushEntryAU.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module Stage := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushStageAU.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.

Section Staged.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Definition after_stage slot hn z ist (_ : DslZlibS.zt) (bytes : list Z) : DS -> Monad.M PStateA (Z*DS) :=
  InflatePushModel.after_input resv slot hn z ist bytes.

Lemma after_stage_equation slot hn z ist t bytes d s :
  let '(cap,fl,dc) := InflatePushModel.operands d in
  let hd := DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) (InflateState.is_head ist) in
  dc = DState.sd_pc d (d_pc dc) /\ 0 <= Z.of_N cap <= 16384 /\
  ZIface.Z_NO_FLUSH <= ZArmsGen.inf_flushes fl <= ZIface.Z_TREES /\
  after_stage slot hn z ist t bytes d s =
    DslMonad.bindD (InflatePushModel.public_call resv z ist bytes cap fl hd)
      (InflatePushModel.filed_report resv slot hn ist bytes cap fl) dc s.
Proof. apply InflatePushModel.after_input_equation. Qed.

Definition remaining : Prop :=
  forall F FB R d m sv Rx dx sx mx cx hw pv slot hn z ist input output
         s8 fr fc bytes dy sy Ry msy,
    C.ctx23 resv F FB sv -> Zone.fpk (ac_L F) R Rx ->
    C.st23c LR HP AI F FB Rx dx sx mx cx sv hw ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    C.room23 d 21 dx -> frm0 fc -> DriverRuntimeKitA.kit mx -> C.src23 dx cx slot hn z ist pv hw ->
    0 < input < 2^64 -> 0 < output < 2^64 ->
    rw_cells psegsAUS mx AddrAUS.d_sc_in [C8 (wz input)] ->
    rw_cells psegsAUS mx AddrAUS.d_sc_out [C8 (wz output)] ->
    (exists la lbl err,
      Site.stageA_post LR HP AI (arm_ctxA F FB) dx cx mx (ac_s1 F) input 8192 la lbl err
        (wz Guard.stage_return) (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F))
        (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz pv) (wz Guard.input_base)
        s8 (wz Guard.output_base) (wz SHB) (wz (V_A F)) fr fc sx Rx (bytes,dy) sy Ry msy) ->
    implMDA Ry (after_stage slot hn z ist (d_t dx) bytes dy) sy (E.final F FB R d m sv) msy.

Lemma staged : DriverCloseSiteA.close_spec resv -> remaining -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrOperationsAU.operation resv 20%N.
Proof.
  intros close tail. apply (E.start resv close).
  intros F FB R d m sv Rx dx sx mx cx hw pv slot hn z ist link y5 y6 y7 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9
    t3 t4 t5 t6 fr fc ctx grow state keep budget f0 kit src.
  pose proof state as (fp & inv & _). pose proof inv as (la & lbl & err & opened).
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  destruct scratch as (input_ok & output_ok & _ & _ & la0 & p1 & p2 & p3 & p4 & i & o & dict & win &
                       junk_in & junk_out & junk_dict & layout & cin & cout & _).
  assert (range : forall p a n, In (p,a,n) la -> 0<a+16<2^64).
  { intros p a n member. assert (has : In (p,a,n) (ac_lb (arm_ctxA F FB) ++ la ++ lbl))
      by (apply in_or_app; right; apply in_or_app; left; exact member).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI (ac_L (arm_ctxA F FB)) Rx
      (psa_m sx) (arm_ctxA F FB) la lbl mx _ heap has) as (block & positive & _).
    cbn [ab3_addr ab3_size fst snd] in block, positive.
    pose proof (Block.ablk_lin _ _ block) as (_ & low & _ & high). lia. }
  assert (bounds : 0<i+16<2^64 /\ 0<o+16<2^64).
  { split; [eapply (range p1 _ 8208)|eapply (range p2 _ 16400)]; rewrite layout; apply in_or_app;right;cbn;tauto. }
  pose proof fp as (_ & _ & image & _). pose proof src as (stream_range & _).
  unfold E.after_lookup. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind Rx _
                 (fun d' : DS => (d_t d',d'))); [intros;reflexivity|].
  cbn [fst snd]. rewrite input_ok, output_ok. cbn [andb negb].
  apply C.implMDA_prefix23. unfold arm_regsSAU.
  eapply (Guard.stage_or_skip _ Rx pv (i+16) (o+16) mx fr fc);
    [exact stream_range | lia | lia | exact cin | exact cout
    | eapply ExecF.rng_sub;[exact image|lia|lia] | eapply ExecF.rng_sub;[exact image|lia|lia] | intros;lia | intros;lia |].
  intros nonzero_in nonzero_out. apply ExecF.evtF_done.
  eapply C.implMDA_bindD23.
  - eapply Stage.run_stage;[exact ctx|exact state|exact budget|exact cin|lia].
  - intros bytes dy sy Ry msy post.
    eapply (tail F FB R d m sv Rx dx sx mx cx hw pv slot hn z ist (i+16) (o+16)); [exact ctx|exact grow|exact state|exact keep|exact budget|exact f0|exact kit|exact src|lia|lia|exact cin|exact cout|exact post].
Qed.
End Staged.
