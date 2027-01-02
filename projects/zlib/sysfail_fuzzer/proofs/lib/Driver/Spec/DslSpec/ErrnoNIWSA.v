(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface Api14 Deflate Inflate DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzErrorRun StrError GzWrite_m GzPut_m GzFlushM
  GzCloseM GzPrintf_m ZHookAgreeS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS GzPutArmsS GzPrintfArmS ArmsGz4951S GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim ZArmsD ZArmsGen ZArmsGenS
  ZArmsGenS48 ZArmsModelS.
Import ListNotations.
Open Scope Z_scope.

Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ErrnoNIKit.
Module PR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ErrnoNIPrim.
Module AG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHookAgreeS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.

Import -(notations) DslBytes DslState DslRun.
Import -(notations) DslZlibS.
Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIW ZArmsModelSA ErrnoNISA ErrnoNIKitSA ErrnoNIPrimSA ErrnoNIKitLiftSA ErrnoNIKillSA ErrnoNIPrimLiftSA.
#[local] Abbreviation PStA := ModelA.PStateA.
#[local] Abbreviation BPA := AsanCtrl.aptr.

Lemma slotp_nst_hlinkA : forall w, ErrnoNIKitSA.slotpA (fun d => ErrnoNISA.nstA d /\ ErrnoNIPrimLiftSA.hlinkA w d).
Proof.
  intros w d1 d2 E [N H]. split; [exact (ErrnoNIKitSA.nst_slotpA d1 d2 E N) |].
  intros slot e Hw. rewrite <- E. exact (H slot e Hw).
Qed.

Lemma ew_stage_blindA : forall cap kind, ErrnoNIPrimSA.md_blindA (@ZArmsD.stageD PStA BPA cap kind).
Proof.
  intros cap kind. unfold ZArmsD.stageD.
  apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_choiceA | intros pick].
  apply ErrnoNIPrimSA.md_blind_bindA.
  - match goal with |- ErrnoNIPrimSA.md_blindA (if ?c then _ else _) => destruct c end; [| apply ErrnoNIPrimSA.md_blind_retA].
    apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_hget_rawA | intros g].
    destruct g as [[s e] |]; [destruct (h_p e) as [o |]; cbv zeta |]; apply ErrnoNIPrimSA.md_blind_retA.
  - intros r. destruct r as [bs |]; [apply ErrnoNIPrimSA.md_blind_retA |].
    match goal with |- ErrnoNIPrimSA.md_blindA (if ?c then _ else _) => destruct c end; [apply ErrnoNIPrimSA.md_blind_takeA |].
    apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_boundedA | intros n].
    match goal with |- ErrnoNIPrimSA.md_blindA (if ?c then _ else _) => destruct c end; [apply ErrnoNIPrimSA.md_blind_retA | apply ErrnoNIPrimSA.md_blind_fillA].
Qed.

Ltac nb_blindA := first
  [ apply ErrnoNIPrimSA.md_blind_choiceA | apply ErrnoNIPrimSA.md_blind_u8A | apply ErrnoNIPrimSA.md_blind_u16A | apply ErrnoNIPrimSA.md_blind_u32A
  | apply ErrnoNIPrimSA.md_blind_flagA | apply ErrnoNIPrimSA.md_blind_cstrA | apply ErrnoNIPrimSA.md_blind_znoteA | apply ew_stage_blindA ].
Ltac nb_stepA := eapply ErrnoNIKitSA.md_rel2_bindA;
  [ apply ErrnoNIPrimSA.md_blind_rel2A; [ nb_blindA | first [ apply slotp_nst_hlinkA | exact ErrnoNIKitSA.nst_slotpA ] ] | intros ? ? <- ].
Ltac nb_retA := apply ErrnoNIKitSA.md_rel2_retA; [reflexivity |];
  intros ? ?; first [ assumption | (match goal with H : _ /\ _ |- _ => exact (proj1 H) end) ].
Ltac nb_liftA L :=
  eapply ErrnoNIKitSA.md_rel2_bindA;
  [ eapply ErrnoNIKitLiftSA.zliftS_relA;
      [ apply L | apply slotp_nst_hlinkA
      | intros ? [?N ?H]; eapply ErrnoNIPrimLiftSA.nst_hlinkA; [exact N | exact (H _ _ eq_refl) | eassumption] ]
  | intros [? ?] ? <-; cbn [fst snd] ].
Ltac nb_storeA :=
  eapply ErrnoNIKitSA.md_rel2_bindA;
  [ eapply ErrnoNIKitSA.md_rel2_monoA;
      [ first [ apply ErrnoNIPrimSA.md_rel2_sethA | apply ErrnoNIPrimLiftSA.md_rel2_hstoreA ]
      | intros ? [[?N _] ?G]; split; [exact N | intros ? E; injection E as E; subst; exact G]
      | intros ? ? E; exact E
      | intros ? ? H; exact H ]
  | intros ? ? <- ].
Ltac nb_tailA := nb_storeA; nb_stepA; apply ErrnoNIKitSA.md_rel2_retA; [reflexivity | intros ? H; exact H].

Ltac nb_openA :=
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply ErrnoNIPrimLiftSA.md_rel2_hgetA; exact ErrnoNIKitSA.nst_slotpA | intros ?w ? <-].

Section ArmsA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

Theorem ZSTEPS_errno_ok_44A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 44%N).
Proof.
  intros sc. unfold ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all. destruct (44 <=? 26)%N eqn:Hop; [discriminate Hop| clear Hop]. cbv beta iota.
  unfold ErrnoNISA.md_errno_okA, GzWriteArmS.op_gz_write.
  nb_openA. nb_stepA. nb_stepA. cbv zeta. unfold GzWriteArmS.gzw_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota; try nb_retA.
  nb_liftA ErrnoNIW.gzwrite_errno_sm. unfold GzWriteArmS.gzw_hstore. nb_tailA.
Qed.

Theorem ZSTEPS_errno_ok_45A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 45%N).
Proof.
  intros sc. unfold ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all. destruct (45 <=? 26)%N eqn:Hop; [discriminate Hop| clear Hop]. cbv beta iota.
  unfold ErrnoNISA.md_errno_okA, GzPutArmsS.op_gz_fwrite.
  nb_openA. nb_stepA. nb_stepA. nb_stepA. cbv zeta. unfold GzPutArmsS.gz_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota; try nb_retA.
  nb_liftA ErrnoNIW.gzfwrite_errno_sm. unfold GzPutArmsS.gz_hstore. nb_tailA.
Qed.

Theorem ZSTEPS_errno_ok_46A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 46%N).
Proof.
  intros sc. unfold ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all. destruct (46 <=? 26)%N eqn:Hop; [discriminate Hop| clear Hop]. cbv beta iota.
  unfold ErrnoNISA.md_errno_okA, GzPutArmsS.op_gz_putc.
  nb_openA. nb_stepA. unfold GzPutArmsS.gz_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota; try nb_retA.
  nb_liftA ErrnoNIW.gzputc_errno_sm. unfold GzPutArmsS.gz_hstore. nb_tailA.
Qed.

Theorem ZSTEPS_errno_ok_47A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 47%N).
Proof.
  intros sc. unfold ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all. destruct (47 <=? 26)%N eqn:Hop; [discriminate Hop| clear Hop]. cbv beta iota.
  unfold ErrnoNISA.md_errno_okA, GzPutArmsS.op_gz_puts.
  nb_openA. nb_stepA. unfold GzPutArmsS.gz_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota;
    try (match goal with |- context [match ?so with Some _ => _ | None => _ end] => destruct so end);
    cbv beta iota zeta; try nb_retA.
  nb_liftA ErrnoNIW.gzputs_errno_sm. unfold GzPutArmsS.gz_hstore. nb_tailA.
Qed.

Theorem ZSTEPS_errno_ok_48A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 48%N).
Proof.
  intros sc. unfold ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all. destruct (48 <=? 26)%N eqn:Hop; [discriminate Hop| clear Hop]. cbv beta iota.
  unfold ErrnoNISA.md_errno_okA, GzPrintfArmS.op_gz_printf.
  nb_openA. nb_stepA. nb_stepA. nb_stepA. nb_stepA. unfold GzPrintfArmS.gz_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota;
    try (match goal with |- context [match ?so with Some _ => _ | None => _ end] => destruct so end);
    cbv beta iota zeta; try nb_retA.
  nb_liftA ErrnoNIW.gzprintf_errno_sm. unfold GzPrintfArmS.gz_hstore. nb_tailA.
Qed.

Theorem ZSTEPS_errno_ok_49A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 49%N).
Proof.
  intros sc. unfold ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all. destruct (49 <=? 26)%N eqn:Hop; [discriminate Hop| clear Hop]. cbv beta iota.
  unfold ErrnoNISA.md_errno_okA, ArmsGz4951S.op_gz_flush.
  nb_openA. nb_stepA. cbv zeta.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota; try nb_retA.
  nb_liftA ErrnoNIW.gzflush_errno_sm. nb_tailA.
Qed.

Theorem ZSTEPS_errno_ok_58A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 58%N).
Proof.
  intros sc. unfold ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all. destruct (58 <=? 26)%N eqn:Hop; [discriminate Hop| clear Hop]. cbv beta iota.
  unfold GzCloseArmS.op_gz_close.
  apply ErrnoNIKitSA.md_errno_ok_bindA; [apply ErrnoNIPrimSA.md_blind_errno_okA; apply ErrnoNIPrimSA.md_blind_hget_rawA | intros w].
  apply ErrnoNIKitSA.md_errno_ok_bindA; [apply ErrnoNIPrimSA.md_blind_errno_okA; apply ErrnoNIPrimSA.md_blind_choiceA | intros v].
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |]; [destruct o |] |]; cbv beta iota zeta;
    try (apply ErrnoNIPrimSA.md_blind_errno_okA; apply ErrnoNIPrimSA.md_blind_retA).
  apply ErrnoNIKitSA.md_errno_ok_bindA.
  { unfold GzCloseArmS.gzc_call.
    destruct (v =? 0)%N; cbv iota; [eapply ErrnoNIKillSA.ew_lift_okA; [exact I | apply ErrnoNIW.gzclose_errno_sm] |].
    destruct (v =? 1)%N; cbv iota.
    - match goal with |- ErrnoNISA.md_errno_okA (if ?c then _ else _) => destruct c end;
        [eapply ErrnoNIKillSA.ew_lift_okA; [exact I | apply ErrnoNIW.gzclose_r_errno_sm] | apply ErrnoNIPrimSA.md_blind_errno_okA; apply ErrnoNIPrimSA.md_blind_retA].
    - match goal with |- ErrnoNISA.md_errno_okA (if ?c then _ else _) => destruct c eqn:MW end;
        [| apply ErrnoNIPrimSA.md_blind_errno_okA; apply ErrnoNIPrimSA.md_blind_retA].
      eapply ErrnoNIKillSA.ew_lift_okA; [| apply ErrnoNIW.gzclose_w_errno_sm].
      intros HR. apply Z.eqb_eq in MW. rewrite MW in HR. unfold GZ_READ, GZ_WRITE in HR. discriminate HR. }
  intros r. apply ErrnoNIKitSA.md_errno_ok_bindA.
  { match goal with |- ErrnoNISA.md_errno_okA (if ?c then _ else _) => destruct c end;
      [apply ErrnoNIPrimLiftSA.md_errno_ok_forgetA | apply ErrnoNIPrimSA.md_blind_errno_okA; apply ErrnoNIPrimSA.md_blind_retA]. }
  intros _. apply ErrnoNIPrimSA.md_blind_errno_okA. apply ErrnoNIPrimSA.md_blind_tgetA; [intros t e0; reflexivity |].
  intros t. apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_znoteA | intros _; apply ErrnoNIPrimSA.md_blind_retA].
Qed.

End ArmsA.
