(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS SysState GzWriteRun GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation DS := (dstate bptr zt zobj).

Lemma wok_of_ok44 : forall g, GzCloseRunS.gzclose_ok g -> GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g.
Proof.
  intros g (_ & [[MR _]|[_ W]] & _) MW; [| exact W].
  rewrite MW in MR. unfold GzStateS.GZ_WRITE, GzStateS.GZ_READ in MR. discriminate MR.
Qed.

Lemma stage_len_J44 : forall cap kind, JAt 0 (@stageD PState bptr cap kind)
  (fun bs => Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
Proof.
  intros cap kind. unfold stageD, DslPrimD.ret. eapply JAt_bind0; [exact (choice_J 3)|]. intros pick _.
  eapply JAt_bind0 with (V := fun r => forall bs, r = Some bs -> Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
  - destruct (_ && _)%bool.
    + eapply JAt_bind0; [exact (hget_J kind)|]. intros g Hg. destruct g as [[s e]|]; [| apply JAt_ret; discriminate].
      destruct (h_p e) as [o|] eqn:Ep; [| apply JAt_ret; discriminate]. cbv zeta. apply JAt_ret.
      intros bs E. injection E as <-. unfold zfirstn. split; [apply bytes_ok_firstn; exact (proj2 (Hg s e eq_refl) o Ep)|].
      rewrite length_firstn. destruct (Z.ltb_spec (Z.of_N cap) (h_n e)); cbv beta iota; lia.
    + apply JAt_ret. discriminate.
  - intros r Hr. destruct r as [bs|]; [apply JAt_ret; exact (Hr bs eq_refl)|].
    destruct (pick =? 1)%N; [exact (take_J cap)|].
    eapply JAt_bind0; [exact (bounded_J cap)|]. intros n Hn. cbv beta in Hn. destruct (n =? 0)%N; [apply JAt_ret; split; [constructor| cbn; lia]|].
    eapply JAt_conseq; [exact (fill_J n)| lia| intros a [Ha Hl]; split; [exact Ha| lia]].
Qed.

Lemma ad_step_44 : GzWriteRun.gzwrite_run_stmt -> forall sc_io_addr : Z,
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr).
Proof.
  intros HRUN sc_io_addr d0 s (D0 & R0 & HPRE).
  pose proof (DPRE_okg d0 HPRE) as O0. pose proof (DPRE_sys d0 HPRE) as SW0.
  enough (H : dT (fun d => d = d0)
                (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr)
                (fun _ d => dinv d))
    by exact (H d0 s eq_refl).
  pose proof (WK_start d0 D0 O0 R0) as WK0.
  unfold GzWriteArmS.op_gz_write, DslPrimD.ret, znote, GzWriteArmS.gzw_of.
  eapply (stepWK _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (hgetok_J K_GZ) (KB_hget K_GZ)). intros w d1 Hw WK1.
  eapply (stepWK _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (stage_len_J44 SC_IO K_RAW) (KB_stage SC_IO K_RAW)).
  intros bs d2 [Hbs Hlen] WK2.
  eapply (stepWK _ _ 0 (0 + 0 + 0) d0 d2 _ _ WK2 ltac:(lia) flag_J KB_flag). intros sent d3 _ WK3.
  cbv zeta.
  destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK3)))].
  destruct (Hw slot e eq_refl) as (HN & _ & HOK).
  destruct (h_p e) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:HP; cbv beta iota;
    try (apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK3)))).
  pose proof (wok_of_ok44 g (HOK g eq_refl)) as WOK.
  assert (HL : 0 <= Z.of_nat (length bs) <= 32768) by (unfold SC_IO in Hlen; lia).
  assert (LOG : gzlogD 8 ZHooksD.G0 (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g
                  sc_io_addr bs (if sent then GzWriteArmS.GZW_SENT_LEN else Z.of_nat (length bs)))).
  { apply (gzlogD_of_events 8 ZHooksD.G0 _ (GzStateS.gz_blks g) [] ltac:(lia)). eapply gzrunE_of_runS.
    apply HRUN; [exact WOK | destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; lia |].
    destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; [lia|]. intros _.
    split; [unfold GzWrite_m.zlen; lia | exact Hbs]. }
  eapply (zliftSW 8 ZHooksD.G0); [exact (proj1 WK3)| exact (WK_sys _ _ _ WK3 SW0)| lia| unfold ARM_TICKS_MAX; lia| exact LOG|].
  intros [r g'] d4 W4. cbv beta iota. apply TJ_of_W in W4.
  change (@GzWriteArmS.gzw_hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)) with (@hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)).
  eapply hstoreT; [exact W4| unfold K_GZ; lia| exact HN| unfold hbytes_ok; cbn [h_p]; intros bs0 [E0|E0]; discriminate E0|].
  intros d5 T5. cbv beta.
  eapply noteT; [exact T5| unfold ARM_TICKS_MAX; lia|]. intros d6 T6. cbv beta.
  exact (retT _ _ _ _ T6).
Qed.
