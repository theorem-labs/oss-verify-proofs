(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ADslRanges.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ExitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require UnregAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SysfailMainStmtAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnBrE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ExitKitSAU.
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
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).

   
  Lemma mn_iw_lit : forall a, A_mnBrE.mn_iw a ->
    (SysfailMainStmtAU.A_READ_STAGE <= a < SysfailMainStmtAU.A_READ_STAGE + SysfailMainStmtAU.A_READ_STAGE_LEN) \/ (RERRNO_A <= a < RERRNO_A + 4) \/ (RSTDERR <= a < RSTDERR + 232)
    \/ (AddrAUS.d_dsl_alloc_armed <= a < AddrAUS.d_dsl_alloc_armed + 1) \/ (PAEF_BLOCK <= a < PAEF_BLOCK + 12).
Proof using.
  intros a H. unfold A_mnBrE.mn_iw in H. exact H.
Qed.














  

   
  Local Ltac in_drvL :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges, AciLocaleSAU.drv_img_rangesL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ADslRanges.drv_img_ranges, AciLocaleSAU.locale_rows; cbn [app];
    lazymatch goal with |- exists iv, In iv ?l /\ _ =>
      let rec go l := lazymatch l with
        | ?x :: ?r => first [ exists x; split; [cbn [List.In]; repeat (first [left; reflexivity | right])
                                               | cbn [fst snd]; lia]
                            | go r ]
        end in go l end.
  Local Ltac in_drvL_h H :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges, AciLocaleSAU.drv_img_rangesL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ADslRanges.drv_img_ranges, AciLocaleSAU.locale_rows; cbn [app];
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

  Lemma uaddr_ekeep : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UADDR_SAU a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrE.mn_ekeep AI a.
  Proof using.
    intros a H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrE.mn_ekeep. rewrite AInstanceFSAU.AI_SA_aci.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UADDR_SAU in H.
    repeat match type of H with context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of ?e] =>
      let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of e) in change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of e) with v in H end.
    destruct H as [H|[H|[H|[H|H]]]];
      [ left; split;
        [ in_drvL
        | intros X; apply mn_iw_lit in X;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.A_READ_STAGE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.A_READ_STAGE_LEN, PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A in X; lia ] .. | ].
    right. exists (8 * (a - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)). split.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB. destruct H as [H|[H|H]]; in_drvL.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z.mul_comm, Z.div_mul by lia. lia.
  Qed.

   
  Lemma exit_ekeep : forall a, ExitKitSAU.exit_cell_addrSAU a -> ~ (RSTDERR <= a < RSTDERR + 232) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrE.mn_ekeep AI a.
  Proof using.
    intros a H NE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrE.mn_ekeep. rewrite AInstanceFSAU.AI_SA_aci. left.
    unfold ExitKitSAU.exit_cell_addrSAU, ssp_guard in H. split.
    - repeat (destruct H as [H|H]; [first [in_drvL_h H | in_drvL]|]). first [in_drvL_h H | in_drvL].
    - intros X. apply mn_iw_lit in X.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.A_READ_STAGE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.A_READ_STAGE_LEN, PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A in X. lia.
  Qed.

   
   
  Lemma locale_ekeep : forall a, ExitKitSAU.locale_tlsSAU a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrE.mn_ekeep AI a.
  Proof using.
    intros a H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrE.mn_ekeep. rewrite AInstanceFSAU.AI_SA_aci. left.
    unfold ExitKitSAU.locale_tlsSAU in H. split.
    - in_drvL_h H.
    - intros X. apply mn_iw_lit in X.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.A_READ_STAGE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.A_READ_STAGE_LEN, PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A in X.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A in H. lia.
  Qed.

  Lemma EK_I : forall m m', ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.stderr_file m' ->
    DrvAgree.magree DAUSImg.psegsAUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrE.mn_ekeep AI) m m' -> ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m'.
  Proof using.
  Local Ltac trE AG H :=
        eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AG H); intros a Ha;
        cbn [cells_size csize Nat.add ExitKitSAU.stdin_cellsSAU] in Ha;
        apply exit_ekeep; [unfold ExitKitSAU.exit_cell_addrSAU, ssp_guard in *; lia | unfold ssp_guard in *; lia].
  intros m m' (HC & HU & HL) SEF AG. split; [|split].
  - destruct HC as (T & L & NL & ATX & COV & FIN & DSO & GREG & OFL & SIU & SIN & SOU & SEU & SEF0 & GU).
    destruct T as (t & Ht & HT). destruct DSO as (dso & HD). destruct GU as (g & HG).
    destruct ATX as (A1 & A2 & A3 & A4 & A5).
    unfold ExitKitSAU.exit_cellsSAU, ExitKitSAU.atx_cellsSAU.
    split; [exists t; split; [exact Ht| trE AG HT]|].
    split; [trE AG L|]. split; [trE AG NL|].
    split; [split; [trE AG A1|]; split; [trE AG A2|]; split; [trE AG A3|]; split; [trE AG A4| trE AG A5]|].
    split; [trE AG COV|]. split; [trE AG FIN|]. split; [exists dso; trE AG HD|]. split; [trE AG GREG|].
    split; [trE AG OFL|]. split; [trE AG SIU|]. split; [trE AG SIN|]. split; [trE AG SOU|]. split; [trE AG SEU|].
    split; [exact SEF| exists g; trE AG HG].
  - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU_frame m m' HU). intros a Ha HQ. exact (AG a Ha (uaddr_ekeep a HQ)).
  - eapply (ExitKitSAU.LOCALE_OK_magreeSAU _ m m' AG); [| exact HL]. intros a Ha. exact (locale_ekeep a Ha).
  Qed.
End MainI.
