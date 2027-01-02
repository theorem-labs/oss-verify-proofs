(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ADslRanges.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ExitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require UnregAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_mainStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_mnBrE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ExitKitSA.
Import ListNotations.
Open Scope Z_scope.



Local Ltac in_drv :=
  unfold ABase.in_ranges, ADslRanges.drv_img_ranges;
  lazymatch goal with |- exists iv, In iv ?l /\ _ =>
    let rec go l := lazymatch l with
      | ?x :: ?r => first [ exists x; split; [cbn [List.In]; repeat (first [left; reflexivity | right])
                                             | cbn [fst snd]; lia]
                          | go r ]
      end in go l end.



Local Ltac in_drv_h H :=
  unfold ABase.in_ranges, ADslRanges.drv_img_ranges;
  lazymatch type of H with ?lo <= _ < ?hi =>
  lazymatch goal with |- exists iv, In iv ?l /\ _ =>
    let rec go l := lazymatch l with
      | ?x :: ?r =>
          let b := eval vm_compute in (andb (Z.leb (fst x) lo) (Z.leb hi (snd x))) in
          lazymatch b with
          | true => exists x; split; [cbn [List.In]; repeat (first [left; reflexivity | right]) | cbn [fst snd]; lia]
          | _ => go r
          end
      end in go l end end.

Section MainI.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).

   
  Lemma mn_iw_lit : forall a, A_mnBrE.mn_iw a ->
    (A_mainStmt.A_READ_STAGE <= a < A_mainStmt.A_READ_STAGE + A_mainStmt.A_READ_STAGE_LEN) \/ (RERRNO_A <= a < RERRNO_A + 4) \/ (RSTDERR <= a < RSTDERR + 232)
    \/ (AddrAS.d_dsl_alloc_armed <= a < AddrAS.d_dsl_alloc_armed + 1) \/ (PAEF_BLOCK <= a < PAEF_BLOCK + 12).
Proof using.
  intros a H. unfold A_mnBrE.mn_iw in H. exact H.
Qed.














  

   
  Local Ltac in_drvL :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges, AciLocaleSA.drv_img_rangesL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ADslRanges.drv_img_ranges, AciLocaleSA.locale_rows; cbn [app];
    lazymatch goal with |- exists iv, In iv ?l /\ _ =>
      let rec go l := lazymatch l with
        | ?x :: ?r => first [ exists x; split; [cbn [List.In]; repeat (first [left; reflexivity | right])
                                               | cbn [fst snd]; lia]
                            | go r ]
        end in go l end.
  Local Ltac in_drvL_h H :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges, AciLocaleSA.drv_img_rangesL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ADslRanges.drv_img_ranges, AciLocaleSA.locale_rows; cbn [app];
    lazymatch type of H with ?lo <= _ < ?hi =>
    lazymatch goal with |- exists iv, In iv ?l /\ _ =>
      let rec go l := lazymatch l with
        | ?x :: ?r =>
            let b := eval vm_compute in (andb (Z.leb (fst x) lo) (Z.leb hi (snd x))) in
            lazymatch b with
            | true => exists x; split; [cbn [List.In]; repeat (first [left; reflexivity | right]) | cbn [fst snd]; lia]
            | _ => go r
            end
        end in go l end end.

  Lemma uaddr_ekeep : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.UnregAS.UADDR_SA a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnBrE.mn_ekeep AI a.
  Proof using.
    intros a H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnBrE.mn_ekeep. rewrite AInstanceFSA.AI_SA_aci.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.UnregAS.UADDR_SA in H.
    repeat match type of H with context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of ?e] =>
      let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of e) in change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of e) with v in H end.
    destruct H as [H|[H|[H|[H|H]]]];
      [ left; split;
        [ in_drvL
        | intros X; apply mn_iw_lit in X;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mainStmt.A_READ_STAGE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mainStmt.A_READ_STAGE_LEN, PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RERRNO_A in X; lia ] .. | ].
    right. exists (8 * (a - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB)). split.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB. destruct H as [H|[H|H]]; in_drvL.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z.mul_comm, Z.div_mul by lia. lia.
  Qed.

   
  Lemma exit_ekeep : forall a, ExitKitSA.exit_cell_addrSA a -> ~ (RSTDERR <= a < RSTDERR + 232) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnBrE.mn_ekeep AI a.
  Proof using.
    intros a H NE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnBrE.mn_ekeep. rewrite AInstanceFSA.AI_SA_aci. left.
    unfold ExitKitSA.exit_cell_addrSA, ssp_guard in H. split.
    - repeat (destruct H as [H|H]; [first [in_drvL_h H | in_drvL]|]). first [in_drvL_h H | in_drvL].
    - intros X. apply mn_iw_lit in X.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mainStmt.A_READ_STAGE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mainStmt.A_READ_STAGE_LEN, PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RERRNO_A in X. lia.
  Qed.

   
   
  Lemma locale_ekeep : forall a, ExitKitSA.locale_tlsSA a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnBrE.mn_ekeep AI a.
  Proof using.
    intros a H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnBrE.mn_ekeep. rewrite AInstanceFSA.AI_SA_aci. left.
    unfold ExitKitSA.locale_tlsSA in H. split.
    - in_drvL_h H.
    - intros X. apply mn_iw_lit in X.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mainStmt.A_READ_STAGE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mainStmt.A_READ_STAGE_LEN, PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RERRNO_A in X.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A in H. lia.
  Qed.

  Lemma EK_I : forall m m', ExitKitSA.exit_kitSA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.UnregAS.UPRE_SA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.stderr_file m' ->
    DrvAgree.magree DASImg.psegsAS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnBrE.mn_ekeep AI) m m' -> ExitKitSA.exit_kitSA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.UnregAS.UPRE_SA m'.
  Proof using.
  Local Ltac trE AG H :=
        eapply (DrvAgree.rw_cells_magree psegsAS _ _ _ _ _ AG H); intros a Ha;
        cbn [cells_size csize Nat.add ExitKitSA.stdin_cellsSA] in Ha;
        apply exit_ekeep; [unfold ExitKitSA.exit_cell_addrSA, ssp_guard in *; lia | unfold ssp_guard in *; lia].
  intros m m' (HC & HU & HL) SEF AG. split; [|split].
  - destruct HC as (T & L & NL & ATX & COV & FIN & DSO & GREG & OFL & SIU & SIN & SOU & SEU & SEF0 & GU).
    destruct T as (t & Ht & HT). destruct DSO as (dso & HD). destruct GU as (g & HG).
    destruct ATX as (A1 & A2 & A3 & A4 & A5).
    unfold ExitKitSA.exit_cellsSA, ExitKitSA.atx_cellsSA.
    split; [exists t; split; [exact Ht| trE AG HT]|].
    split; [trE AG L|]. split; [trE AG NL|].
    split; [split; [trE AG A1|]; split; [trE AG A2|]; split; [trE AG A3|]; split; [trE AG A4| trE AG A5]|].
    split; [trE AG COV|]. split; [trE AG FIN|]. split; [exists dso; trE AG HD|]. split; [trE AG GREG|].
    split; [trE AG OFL|]. split; [trE AG SIU|]. split; [trE AG SIN|]. split; [trE AG SOU|]. split; [trE AG SEU|].
    split; [exact SEF| exists g; trE AG HG].
  - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.UnregAS.UPRE_SA_frame m m' HU). intros a Ha HQ. exact (AG a Ha (uaddr_ekeep a HQ)).
  - eapply (ExitKitSA.LOCALE_OK_magreeSA _ m m' AG); [| exact HL]. intros a Ha. exact (locale_ekeep a Ha).
  Qed.
End MainI.
