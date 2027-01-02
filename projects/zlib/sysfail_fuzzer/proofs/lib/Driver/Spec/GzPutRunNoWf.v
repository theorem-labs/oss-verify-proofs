(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState SysStateBody GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState DeflateLz Api14 DeflateHdrpDef GzHeader DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts GzPathS GzWriteRun GzErrorRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvInit DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState DeflateGz GzHeader Api14 DeflateHdrpDef RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts GzPathS GzErrorRun StrError GzDinvFacts GzWriteRunPf GzWriteRun GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflDrain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState RefDeflateRel Deflate DeflateGz GzHeader DeflateHdrpDef Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzDinvFacts GzRunFacts GzErrorRun GzErrorS StrError GzWriteRunPf GzCompRunPf GzPathS SysState ZHooksS GzRunS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzWriteRun GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzErrorRun GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzPut_m GzPutRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWokC GzWritePf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzErrorRun SysState GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzWriteRun GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzRunS GzWriteRun GzWrite_m GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_sn2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzErrorS StrError GzRunS GzRunFacts GzErrorRun SysState GzWriteRun GzCompRunPf GzPrintf_m GzPrintfRun GzGrowS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzVprintfRunW6 GzCompRunCPf GzCompFrame GzGrowW_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzErrorRun GzWriteRun GzWriteRunPf GzCompRunPf GzWritePf GzPutRun GzPutRunPf GzCompRunCPf GzVprintfRunW6 GzPrintfRun GzPrintfRunPf GzCompRunNoWf GzRunNoWf GzWriteRunNoWf.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import GzStateS.
Module GCR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.
Module GD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.
Module GPM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.
Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module P2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.
Module PAS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.
Module PM2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model2.
Module Q1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWrun_q1.
Module VW6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzVprintfRunW6.
Module VWE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzErrorRun.
Module VWF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module VWW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module W3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWbuf_p3.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module GzWdir_q3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q3.
Module GzWbuf_p2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWbuf_p2.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
Ltac s32_const := unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity.
Ltac vw_s32_const := unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity.

 
Lemma gz_runL_of_runS_lfr_nowf : forall {A} n j garb (m : GH -> SMG A) own R,
  GzRunNoWf.gz_runS_nowf n j garb m own R -> GzRunFacts.gz_lfr garb m -> GzRunNoWf.gz_runL_nowf n j garb m own R.
Proof.
  intros A n j garb m own R H LF gh.
  assert (EQ : GzRunFacts.gs_app (ZHooksS.gs_with gh (ZHooksS.gs_tick gh) (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) [])
                 (ZHooksS.gs_log gh) = gh) by (destruct gh; reflexivity).
  destruct (H (ZHooksS.gs_with gh (ZHooksS.gs_tick gh) (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) []) eq_refl)
    as (a & gh0' & E & S & C & EV & T & N & Q & P & HR).
  pose proof (LF _ _ _ E (ZHooksS.gs_log gh)) as E'. rewrite EQ in E'.
  exists a, (GzRunFacts.gs_app gh0' (ZHooksS.gs_log gh)), (rev (ZHooksS.gs_log gh0')).
  split; [exact E'|].
  split; [unfold GzRunFacts.gs_app, ZHooksS.gs_with; cbn [ZHooksS.gs_log]; rewrite rev_involutive; reflexivity|].
  split; [unfold GzRunFacts.gs_app, ZHooksS.gs_with; cbn [ZHooksS.gs_sched32]; exact S|].
  split; [unfold GzRunFacts.gs_app, ZHooksS.gs_with; cbn [ZHooksS.gs_cfg]; exact C|].
  split; [exact EV|].
  split; [unfold GzRunFacts.gs_app, ZHooksS.gs_with; cbn [ZHooksS.gs_tick]; rewrite T; unfold GzRunFacts.gz_tick_end;
          rewrite GzRunFacts.gz_ntick_rev; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_rev; exact N|].
  split; [apply Forall_rev; exact Q|].
  split; [exact P|]. exact HR.
Qed.

 
Definition gz_write_run_pb_stmt_nowf : Prop :=
  forall g a src len, GzWriteRun.gz_wokw g -> 0 < len < 2^31 -> len <= zlen src -> byte_list src ->
    GzRunNoWf.gz_runS_nowf 8 8 ZHooksD.G0
      (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (gz_blks g)
      (fun r kept => GzWriteRun.wrel g r kept /\ 0 <= fst r <= len
         /\ (gz_posbound g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX ->
               gz_posbound (snd r))
         /\ (gz_posbound g -> gz_u32 (gz_have g) -> GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g + len)).

 
Definition gz_zero_run_fine_pb_stmt_nowf : Prop :=
  forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
    GzRunNoWf.gz_runLd_nowf (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
      (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g)
      (fun r kept => GzWriteRun.wrel g r kept
         /\ (gz_posbound g -> gz_u32 (gz_have g) -> gz_posbound (snd r))
         /\ (gz_posbound g -> gz_u32 (gz_have g) -> GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g)
         /\ gz_have (snd r) = gz_have g).

 
Lemma zero_loop_runLd_pb_nowf : forall fuel first g own, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf GzCompRunPf.ntz 1 ZHooksD.G0
    (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel first g) own (GzCompRunPf.zrel_pb g own).
Proof.
  intros fuel. induction fuel as [|f IH]; intros first g own WW NZ P.
  { cbn [zero_loop]. apply GzCompRunNoWf.runLd_ret_nowf; [apply GzCompRunPf.ntz_nn | lia |].
    split; [| split; [intros B U; split; [exact B|]; split; [exact U | reflexivity] | reflexivity]].
    split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (fun H => H)|]. split; [intros B U; split; [exact B|]; split; [exact U | reflexivity]|].
    left; split; reflexivity. }
  cbn [zero_loop]. cbv zeta.
  pose proof WW as (W & X). pose proof W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & INC & D1 & D0).
  set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g).
  assert (N0 : 0 <= n <= gz_skip g /\ n <= gz_size g)
    by (unfold n; destruct (gz_skip g <? gz_size g) eqn:L; [apply Z.ltb_lt in L | apply Z.ltb_ge in L]; lia).
  set (g1 := if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0 (repeat 0 (Z.to_nat n)))) g else g).
  set (gin := gz_set_next_in (GpBuf 0) (gz_set_avail_in n g1)).
  assert (GI : GzWriteRun.gz_wokw gin /\ gz_blks gin = gz_blks g /\ gz_self gin = gz_self g /\ gz_size gin = gz_size g
               /\ gz_skip gin = gz_skip g /\ gz_avail_in gin = n /\ gz_err gin = gz_err g
               /\ gz_pos gin = gz_pos g /\ gz_have gin = gz_have g).
  { assert (INn : GzCompRunPf.in_okv (GpBuf 0) n (gz_want g) (gz_size g)).
    { destruct (Z.eq_dec n 0) as [E|E].
      - left. split; [exact E|]. right. exists 0. split; [reflexivity | lia].
      - right. exists 0. split; [reflexivity|]. lia. }
    unfold gin, g1. destruct first.
    - rewrite EI. cbn [buf_set buf_bytes].
      split; [split|].
      + apply GzCompRunPf.wok_setin_av; [exact W | exact NZ | exists bs; exact EI | | | exact INn].
        * rewrite GzCompRunPf.zlen_splice; [exact LI | lia |]. unfold zlen at 1. rewrite repeat_length. lia.
        * apply GzCompRunPf.byte_list_splice; [exact BI | apply GzCompRunPf.byte_list_repeat0].
      + apply (GzCompRunPf.wokx_frame g); try reflexivity. exact X.
      + split; [unfold gz_blks; rewrite EI; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
    - split; [split|].
      + apply GzCompRunPf.wok_av; [exact W | exact NZ | exact INn].
      + apply (GzCompRunPf.wokx_frame g); try reflexivity. exact X.
      + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. }
  destruct GI as (WI & BI' & SI & ZI & KI & AI & RI & PI & HI).
  eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntz 1 (fun a b => GzCompRunPf.ntz b - GzCompRunPf.ntz a) (fun a => if fst a =? -1 then 0 else 1)
            (fun a => if fst a =? -1 then 1 else 0) GzCompRunPf.ntz 1);
    [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia
    | apply GzCompRunNoWf.comp_m_nz_nowf; [exact WI | unfold ZW_NO_FLUSH; lia | rewrite ZI; exact NZ | rewrite BI'; exact P] |].
  intros [r g2] kept (W2' & P2 & C2 & D2). cbn [fst snd] in W2', P2, C2, D2.
  destruct C2 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
  rewrite SI in Es. rewrite ZI in Ez. rewrite KI in Ek. rewrite AI in Av. rewrite RI in Er. rewrite PI in Ep. rewrite HI in Eh.
  pose proof (proj1 W2') as (_ & Wa & _).
  destruct D2 as [(R0 & ->)|(R0 & L2)]; subst r.
  - split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
    cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
    set (g3 := gz_set_skip (gz_skip g2 - (n - gz_avail_in g2)) (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)).
    assert (W3 : GzWriteRun.gz_wokw g3).
    { split; [apply GzCompRunPf.wok_skip_pos; [exact (proj1 W2') | lia] | apply (GzCompRunPf.wokx_frame g2); try reflexivity; exact (proj2 W2')]. }
    assert (BN : GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
                 GzBoundS.gz_bndU g3 /\ gz_u32 (gz_have g3) /\ GzBoundS.gz_sum g3 = GzBoundS.gz_sum g).
    { intros B U. exact (GzCompRunPf.zstep_bnd g g2 (n - gz_avail_in g2) B U Ep Ek Eh ltac:(lia)). }
    assert (BP : gz_posbound g -> gz_u32 (gz_have g) ->
                 gz_posbound g3 /\ gz_u32 (gz_have g3) /\ GzBoundS.gz_sum g3 = GzBoundS.gz_sum g).
    { intros B U. exact (GzCompRunPf.zstep_pos g g2 (n - gz_avail_in g2) B U Ep Ek Eh ltac:(lia)). }
    assert (HV3 : gz_have g3 = gz_have g) by exact Eh.
    destruct (gz_skip g3 =? 0).
    + apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunPf.ntz; cbn [fst]; lia | lia |].
      split; [| split; [exact BP | exact HV3]].
      split; [exact W3|]. split; [exact P2|]. split; [exact Es|]. split; [exact Ez|].
      split; [exact Er|]. split; [exact BN|]. left; split; reflexivity.
    + eapply GzCompRunNoWf.runLd_weaken_rel_nowf; [apply Z.le_refl | | apply IH; [exact W3 | change (gz_size g2 <> 0); rewrite Ez; exact NZ | exact P2]].
      intros r k' ((Wr & Pr & Sr & Zr & ERr & BNr & Dr) & BPr & HVr).
      split; [assert (N1 : GzCompRunPf.ntz (0, g2) = 0) by reflexivity; rewrite N1; lia|].
      split; [| split].
      * split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Sr; exact Es|]. split; [rewrite Zr; exact Ez|].
        split; [intros H; exact (ERr (Er H))|].
        split; [| exact Dr].
        intros B U. destruct (BN B U) as (B3 & U3 & S3). destruct (BNr B3 U3) as (Br & Ur & Sr').
        split; [exact Br|]. split; [exact Ur | rewrite Sr'; exact S3].
      * intros B U. destruct (BP B U) as (B3 & U3 & S3). destruct (BPr B3 U3) as (Br & Ur & Sr').
        split; [exact Br|]. split; [exact Ur | rewrite Sr'; exact S3].
      * rewrite HVr. exact HV3.
  - split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
    cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
    set (g3 := gz_set_skip (gz_skip g2 - (n - gz_avail_in g2)) (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)).
    assert (W3 : GzWriteRun.gz_wokw g3).
    { split; [apply GzCompRunPf.wok_skip_pos; [exact (proj1 W2') | lia] | apply (GzCompRunPf.wokx_frame g2); try reflexivity; exact (proj2 W2')]. }
    assert (BN : GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
                 GzBoundS.gz_bndU g3 /\ gz_u32 (gz_have g3) /\ GzBoundS.gz_sum g3 = GzBoundS.gz_sum g).
    { intros B U. exact (GzCompRunPf.zstep_bnd g g2 (n - gz_avail_in g2) B U Ep Ek Eh ltac:(lia)). }
    assert (BP : gz_posbound g -> gz_u32 (gz_have g) ->
                 gz_posbound g3 /\ gz_u32 (gz_have g3) /\ GzBoundS.gz_sum g3 = GzBoundS.gz_sum g).
    { intros B U. exact (GzCompRunPf.zstep_pos g g2 (n - gz_avail_in g2) B U Ep Ek Eh ltac:(lia)). }
    assert (HV3 : gz_have g3 = gz_have g) by exact Eh.
    apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunPf.ntz; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
    split; [| split; [exact BP | exact HV3]].
    split.
    + split; [apply GzCompRunPf.wok_av; [exact (proj1 W3) | change (gz_size g2 <> 0); rewrite Ez; exact NZ | ]
             | apply (GzCompRunPf.wokx_frame g3); try reflexivity; exact (proj2 W3)].
      left. split; [reflexivity|]. right. exists 0. split; [reflexivity|]. change (0 <= 0 <= 2 * gz_want g2). lia.
    + split; [exact P2|]. split; [exact Es|]. split; [exact Ez|]. split; [exact Er|]. split; [exact BN|].
      right; split; [reflexivity | exact L2].
Qed.

 
Lemma zero_rest_pb_nowf : forall g own, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf GzCompRunPf.ntz 1 ZHooksD.G0
    (fun hk => ZIface.sbind (if gz_avail_in g =? 0 then ZIface.sret (0, g)
                             else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZW_NO_FLUSH)
                 (fun rg => let '(r1, g1) := rg in
                            if r1 =? -1 then ZIface.sret (-1, g1)
                            else zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g1))) true g1))
    own (GzCompRunPf.zrel_pb g own).
Proof.
  intros g own WW NZ P.
  eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntz 1 (fun a b => GzCompRunPf.ntz b - GzCompRunPf.ntz a) (fun a => if fst a =? -1 then 0 else 1)
            (fun a => if fst a =? -1 then 1 else 0) GzCompRunPf.ntz 1) with (R1 := GzCompRunPf.cm_rel g own);
    [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia | |].
  - destruct (gz_avail_in g =? 0).
    + apply GzCompRunNoWf.runLd_ret_nowf; [apply GzCompRunPf.ntz_nn | lia |].
      split; [exact WW|]. split; [exact P|]. split; [exact (proj2 (proj2 (GzCompRunPf.dl_refl g WW)))|]. left; split; reflexivity.
    + apply GzCompRunNoWf.comp_m_nz_nowf; [exact WW | unfold ZW_NO_FLUSH; lia | exact NZ | exact P].
  - intros [r1 g1] kept (W1 & P1 & C1 & D1). cbn [fst snd] in W1, P1, C1, D1.
    destruct (GzCompRunPf.cr_bf _ _ C1) as (Ep & Ek & Eh).
    destruct D1 as [(R0 & ->)|(R0 & L1)]; subst r1.
    + split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbv beta iota. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply GzCompRunNoWf.runLd_weaken_rel_nowf;
        [apply Z.le_refl | | apply zero_loop_runLd_pb_nowf; [exact W1 | rewrite (proj1 (proj2 C1)); exact NZ | exact P1]].
      intros r k' ((W & P' & S & Z & ER & BN & D) & BP & HV).
      split; [assert (N0 : GzCompRunPf.ntz (0, g1) = 0) by reflexivity; rewrite N0; lia|].
      split; [| split].
      * split; [exact W|]. split; [exact P'|]. split; [rewrite S; exact (proj1 C1)|].
        split; [rewrite Z; exact (proj1 (proj2 C1))|]. split; [intros H; exact (ER (GzCompRunPf.cr_s32 _ _ C1 H))|].
        split; [| exact D].
        intros B U.
        assert (B1 : GzBoundS.gz_bndU g1)
          by (unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *; rewrite Ep, Ek, Eh; exact B).
        assert (U1 : gz_u32 (gz_have g1)) by (rewrite Eh; exact U).
        destruct (BN B1 U1) as (Br & Ur & Sr). split; [exact Br|]. split; [exact Ur|].
        rewrite Sr. unfold GzBoundS.gz_sum. rewrite Ep, Ek, Eh. reflexivity.
      * intros B U.
        assert (B1 : gz_posbound g1) by (unfold gz_posbound in *; rewrite Ep, Ek, Eh; exact B).
        assert (U1 : gz_u32 (gz_have g1)) by (rewrite Eh; exact U).
        destruct (BP B1 U1) as (Br & Ur & Sr). split; [exact Br|]. split; [exact Ur|].
        rewrite Sr. unfold GzBoundS.gz_sum. rewrite Ep, Ek, Eh. reflexivity.
      * rewrite HV. exact Eh.
    + split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbv beta iota. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunPf.ntz; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
      split; [| split].
      * split; [exact W1|]. split; [exact P1|]. split; [exact (proj1 C1)|]. split; [exact (proj1 (proj2 C1))|].
        split; [exact (GzCompRunPf.cr_s32 _ _ C1)|].
        split; [| right; split; [reflexivity | exact L1]].
        intros B U.
        unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *. cbn [snd]. rewrite Ep, Ek, Eh.
        split; [exact B|]. split; [exact U | reflexivity].
      * intros B U.
        unfold gz_posbound, GzBoundS.gz_sum in *. cbn [snd]. rewrite Ep, Ek, Eh.
        split; [exact B|]. split; [exact U | reflexivity].
      * cbn [snd]. exact Eh.
Qed.

 
Lemma zero_fine_gen_pb_nowf : forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
  GzRunNoWf.gz_runLd_nowf (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
    (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g)
    (fun r kept => GzWriteRun.wrel g r kept
       /\ (gz_posbound g -> gz_u32 (gz_have g) ->
             gz_posbound (snd r) /\ gz_u32 (gz_have (snd r)) /\ GzBoundS.gz_sum (snd r) = GzBoundS.gz_sum g)
       /\ gz_have (snd r) = gz_have g).
Proof.
  intros g WW SKP. unfold gz_zero_m.
  destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  - assert (E : (gz_size g =? 0) = true) by (apply Z.eqb_eq; exact SZ). rewrite E. cbv beta iota.
    eapply (GzCompRunNoWf.runLd_bind_add_nowf (fun _ => 7) 7 (fun a b => (if gz_size (snd b) =? 0 then 7 else 8) - 7) 1);
      [lia | intros; cbv beta; lia | apply GzCompRunNoWf.gz_runLd_of_runL_nowf; apply GzCompRunNoWf.init_runL6_nowf; [exact WW | exact SZ] |].
    intros [r0 g1] kept (WR & RS & SK1 & PS1 & HV1). unfold GzWriteRun.wrel in WR. cbn [fst snd] in WR, RS, SK1, PS1, HV1.
    destruct WR as (W1 & P1 & S1 & ES1).
    assert (BP1 : gz_posbound g -> gz_u32 (gz_have g) ->
                  gz_posbound g1 /\ gz_u32 (gz_have g1) /\ GzBoundS.gz_sum g1 = GzBoundS.gz_sum g).
    { intros B U. unfold gz_posbound, GzBoundS.gz_sum in *. rewrite PS1, SK1, HV1.
      split; [exact B|]. split; [exact U | reflexivity]. }
    destruct RS as [(R0 & SZ1)|(R0 & NZ1)]; subst r0.
    + cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota.
      apply GzCompRunNoWf.runLd_ret_nowf; [cbn [snd]; rewrite SZ1, Z.eqb_refl; lia | lia |].
      split; [| split; [exact BP1 | exact HV1]].
      unfold GzWriteRun.wrel. cbn [snd]. split; [exact W1|]. split; [exact P1 | split; [exact S1 | exact ES1]].
    + cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (j := 1); [lia | | apply zero_rest_pb_nowf; [exact W1 | exact NZ1 | exact P1]].
      intros r k' ((W & P' & S & Z & ER & _ & _) & BP & HV). cbv beta. split.
      * rewrite Z. destruct (gz_size g1 =? 0) eqn:E1; [apply Z.eqb_eq in E1; contradiction|]. pose proof (GzCompRunPf.ntz_le1 r); lia.
      * split; [| split].
        -- unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P'|].
           split; [rewrite S; exact S1 | intros H; exact (ER (ES1 H))].
        -- intros B U. destruct (BP1 B U) as (B1 & U1 & S1'). destruct (BP B1 U1) as (Br & Ur & Sr).
           split; [exact Br|]. split; [exact Ur | rewrite Sr; exact S1'].
        -- rewrite HV. exact HV1.
  - assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ). rewrite E. cbv beta iota.
    eapply (GzCompRunNoWf.runLd_bind_add_nowf (fun _ => 0) 0 (fun a b => if gz_size (snd b) =? 0 then 7 else 8) 8);
      [lia | intros; cbv beta; lia
      | apply GzCompRunNoWf.runLd_ret_nowf with (R := fun a kept => a = (0, g) /\ kept = gz_blks g); [lia | lia | split; reflexivity] |].
    intros a kept (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (j := 1); [lia | | apply zero_rest_pb_nowf; [exact WW | exact NZ | apply Permutation_refl]].
    intros r k' ((W & P' & S & Z & ER & _ & _) & BP & HV). cbv beta. split.
    + pose proof (GzCompRunPf.ntz_le1 r). destruct (gz_size (snd r) =? 0); lia.
    + split; [| split; [exact BP | exact HV]].
      unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P' | split; [exact S | exact ER]].
Qed.

 
Theorem gz_zero_run_fine_pb_nowf : gz_zero_run_fine_pb_stmt_nowf.
Proof.
  intros g WW SKP. eapply GzCompRunNoWf.runLd_weaken_rel_nowf; [apply Z.le_refl | | exact (zero_fine_gen_pb_nowf g WW SKP)].
  intros r kept (W & BP & HV). split; [lia|]. split; [exact W|].
  split; [intros P U; exact (proj1 (BP P U))|].
  split; [intros P U; rewrite (proj2 (proj2 (BP P U))); lia | exact HV].
Qed.

 
Lemma wbuf_runLd3_nowf : forall fuel g src len put own,
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  0 < len <= put -> len <= zlen src -> byte_list src ->
  GzRunNoWf.gz_runLd_nowf (GzWbuf_p2.wbt put) 1 ZHooksD.G0
    (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) own (GzWritePf.GzWbuf_p3.wb_rel3 g own put len).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g src len put own WW NZ P L SL BS.
  { cbn [wbuf_loop]. apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzWbuf_p2.wbt; cbn [fst]; rewrite Z.ltb_irrefl; lia | lia |].
    split; [|split].
    - split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (fun H => H)|]. split; [cbn [fst]; clear - L; lia|]. left. split; reflexivity.
    - intros (S0 & H0 & U & B). cbn [snd]. unfold GzWritePf.GzWbuf_p3.pout, GzWritePf.GzWbuf_p3.pbq, GzBoundS.gz_sum. pose proof (GzWritePf.GzWbuf_p3.u32_bounds _ U).
      split; [split; [split; lia | lia]|]. split; [exact U | lia].
    - intros PL. cbn [snd]. unfold GzWritePf.GzWbuf_p3.pmono, GzWritePf.GzWbuf_p3.plo in *. split; [lia|]. split; reflexivity. }
  cbn [wbuf_loop]. cbv zeta.
  set (g1 := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g).
  set (have := ptr_off (gz_next_in g1) + gz_avail_in g1).
  set (copy := Z.min ((gz_size g1 - have) mod (UINT_MAX + 1)) len).
  set (g2 := gz_set_in (buf_set (gz_in g1) (splice (buf_bytes (gz_in g1)) have (zfirst copy src))) g1).
  set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 + copy)) (gz_set_avail_in (gz_avail_in g2 + copy) g2)).
  destruct (GzWbuf_p2.wbuf_step g src len g1 have copy g2 g3 WW NZ (proj1 L) SL BS eq_refl eq_refl eq_refl eq_refl eq_refl)
    as (W3 & B3 & S3 & Z3 & C0 & R3).
  destruct (GzWritePf.GzWbuf_p3.wbuf_step3 g src len g1 have copy g2 g3 WW NZ (proj1 L) SL BS eq_refl eq_refl eq_refl eq_refl eq_refl)
    as (K3 & H3 & P3).
  clearbody g3. clearbody g2. clearbody copy. clearbody have. clearbody g1.

  assert (PIN3 : GzWritePf.GzWbuf_p3.pin g len -> gz_pos g3 = gz_pos g + copy /\ GzWritePf.GzWbuf_p3.pin g3 (len - copy)).
  { intros (S0 & H0 & U & B). pose proof (GzWritePf.GzWbuf_p3.u32_bounds _ U) as UB.
    assert (PE : gz_pos g3 = gz_pos g + copy) by (rewrite P3; apply GzCompRunPf.s64_id; lia).
    split; [exact PE|]. unfold GzWritePf.GzWbuf_p3.pin. rewrite K3, H3, PE. split; [exact S0|]. split; [lia|]. split; [exact U | lia]. }
  assert (PLO3 : GzWritePf.GzWbuf_p3.plo g -> - 2 ^ 63 <= gz_pos g3 <= gz_pos g + copy).
  { intros PL. unfold GzWritePf.GzWbuf_p3.plo in PL. rewrite P3. apply GzWritePf.GzWbuf_p3.pmono_s64; [exact PL | lia]. }
  destruct (len - copy =? 0) eqn:L0.
  - cbv iota. apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzWbuf_p2.wbt; cbn [fst]; rewrite Z.ltb_irrefl; lia | lia |].
    split; [|split].
    + split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact S3|]. split; [exact Z3|].
      split; [cbn [snd]; rewrite R3; exact (fun H => H)|].
      split; [cbn [fst]; clear - L; lia|]. left. split; reflexivity.
    + intros PI. destruct (PIN3 PI) as (PE & (S3' & H3' & U3 & B3')). cbn [snd].
      unfold GzWritePf.GzWbuf_p3.pout, GzWritePf.GzWbuf_p3.pbq, GzBoundS.gz_sum. rewrite K3, H3, PE in *. pose proof (GzWritePf.GzWbuf_p3.u32_bounds _ U3).
      split; [split; [split; lia | lia]|]. split; [exact U3 | lia].
    + intros PL. destruct (PLO3 PL). cbn [snd]. unfold GzWritePf.GzWbuf_p3.pmono. split; [lia|]. split; [exact K3 | exact H3].
  - apply Z.eqb_neq in L0. cbv iota.
    eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntz 1 (fun a b => GzWbuf_p2.wbt put b - GzCompRunPf.ntz a)
              (fun a => if fst a =? -1 then 0 else 1) (fun a => if fst a =? -1 then 1 else 0) (GzWbuf_p2.wbt put) 1);
      [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia
      | apply GzCompRunNoWf.comp_m_nz_nowf; [exact W3 | unfold ZW_NO_FLUSH; lia | rewrite Z3; exact NZ | rewrite B3; exact P] |].
    intros [r g4] kept (W4 & P4 & C4 & D4). cbn [fst snd] in W4, P4, C4, D4.
    destruct C4 as (Es & Ez & _ & _ & Ek & _ & _ & _ & Er & Ep & Eh).

    assert (PIN4 : GzWritePf.GzWbuf_p3.pin g len -> GzWritePf.GzWbuf_p3.pin g4 (len - copy) /\ GzBoundS.gz_sum g4 = GzBoundS.gz_sum g + copy).
    { intros PI. destruct (PIN3 PI) as (PE & PI3). unfold GzWritePf.GzWbuf_p3.pin in *. rewrite Ek, Ep, Eh.
      split; [exact PI3|]. unfold GzBoundS.gz_sum. rewrite Ek, Ep, Eh, PE, K3, H3. lia. }
    assert (PLO4 : GzWritePf.GzWbuf_p3.plo g -> GzWritePf.GzWbuf_p3.plo g4 /\ gz_pos g4 <= gz_pos g + copy /\ gz_skip g4 = gz_skip g /\ gz_have g4 = gz_have g).
    { intros PL. destruct (PLO3 PL). unfold GzWritePf.GzWbuf_p3.plo. rewrite Ep, Ek, Eh, K3, H3.
      split; [lia|]. split; [lia|]. split; reflexivity. }
    destruct D4 as [(R0 & ->)|(R0 & L4)]; subst r.
    + split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbv beta iota. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply GzCompRunNoWf.runLd_weaken_rel_nowf; [apply Z.le_refl | |
        apply IH; [exact W4 | rewrite Ez, Z3; exact NZ | exact P4 | clear - L C0 L0; lia
                  | rewrite GzWbuf_p2.zlen_zskip; [clear - C0 SL; lia | clear - C0; lia | clear - C0 SL; lia]
                  | unfold byte_list, zskip in *; apply GzWbuf_p2.Forall_skipn_w; exact BS]].
      intros r k' ((Wr & Pr & Sr & Zr & Ror & Fr & Dr) & POr & PMr).
      split; [unfold GzCompRunPf.ntz; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      split; [|split].
      * split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Sr, Es, S3; reflexivity|].
        split; [rewrite Zr, Ez, Z3; reflexivity|].
        split; [intros H; apply Ror, Er; rewrite R3; exact H|]. split; [exact Fr | exact Dr].
      * intros PI. destruct (PIN4 PI) as (PI4 & SU4). destruct (POr PI4) as (Pb & U & Su).
        split; [exact Pb|]. split; [exact U|]. lia.
      * intros PL. destruct (PLO4 PL) as (PL4 & PP4 & SK4 & HV4). destruct (PMr PL4) as ((Lo & Hi) & SKr & HVr).
        unfold GzWritePf.GzWbuf_p3.pmono. split; [lia|]. split; [rewrite SKr; exact SK4 | rewrite HVr; exact HV4].
    + split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbv beta iota. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      assert (FR : 0 <= (if gz_again g4 =? 0 then 0 else put - (len - copy)) < put)
        by (destruct (gz_again g4 =? 0); clear - L C0 L0; lia).
      apply GzCompRunNoWf.runLd_ret_nowf; [| lia |].
      * unfold GzWbuf_p2.wbt, GzCompRunPf.ntz. cbn [fst]. rewrite Z.eqb_refl.
        replace ((if gz_again g4 =? 0 then 0 else put - (len - copy)) <? put) with true
          by (symmetry; apply Z.ltb_lt; exact (proj2 FR)). lia.
      * split; [|split].
        -- split; [exact W4|]. split; [exact P4|]. split; [rewrite Es, S3; reflexivity|].
           split; [rewrite Ez, Z3; reflexivity|]. split; [cbn [snd]; intros H; apply Er; rewrite R3; exact H|].
           cbn [fst]. split; [clear - FR; lia|]. right. split; [exact (proj2 FR) | exact L4].
        -- intros PI. destruct (PIN4 PI) as ((S4 & H4 & U4 & B4) & SU4). cbn [snd].
           pose proof (GzWritePf.GzWbuf_p3.u32_bounds _ U4). unfold GzWritePf.GzWbuf_p3.pout, GzWritePf.GzWbuf_p3.pbq.
           split; [split; [split; lia | lia]|]. split; [exact U4|]. lia.
        -- intros PL. destruct (PLO4 PL) as (PL4 & PP4 & SK4 & HV4). cbn [snd]. unfold GzWritePf.GzWbuf_p3.pmono, GzWritePf.GzWbuf_p3.plo in *.
           split; [lia|]. split; [exact SK4 | exact HV4].
Qed.

 
Lemma wdir_runLd4_nowf : forall fuel g src len put own,
  P2.wokr g -> GW.gz_wokx g -> (exists a, gz_next_in g = GpAt a) -> 0 < len < 2 ^ 31 -> len <= put ->
  len <= zlen src -> byte_list src -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf (fun _ => 1) 1 ZHooksD.G0
    (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) own (GzWritePf.GzWdir_p4.wd_rel4 g put len).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g src len put own WR WX IN LN LP LS BX NZ P.
  - cbn [wdir_loop]. apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
    split; [|split].
    + split; [split; [apply P2.reset_of_wokr; exact WR |]|].
      * exact WX.
      * split; [exact P|]. split; [reflexivity|]. split; [exact (fun H => H) | cbn [fst]; lia].
    + intros PI. cbn [snd]. apply GzWritePf.GzWdir_p4.pout_same; [lia | exact PI | reflexivity | reflexivity | reflexivity].
    + intros PL. cbn [snd]. unfold W3.plo in PL. apply GzWritePf.GzWdir_p4.pmono_of; [change (- 2 ^ 63 <= gz_pos g <= gz_pos g + len); lia
                                                                | reflexivity | reflexivity].
  - cbn [wdir_loop].
    assert (NL : Z.min UINT_MAX len = len) by (unfold UINT_MAX; lia).
    rewrite NL.
    set (g1 := gz_set_avail_in len g).
    assert (D1 : P2.dwok g1 src).
    { split; [apply GzWdir_q3.wokr_avail; exact WR|].
      split; [exact WX|]. split; [exact IN|]. split; [change (0 <= len < 2 ^ 31); lia|].
      split; [change (len <= zlen src); exact LS | exact BX]. }
    eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntk 1 (fun a _ => if fst (fst a) =? -1 then 0 else 1)
              (fun a => if fst (fst a) =? -1 then 0 else 1) (fun a => if fst (fst a) =? -1 then 1 else 0) (fun _ => 1) 1);
      [intros a b; unfold GzCompRunPf.ntk; destruct (fst (fst a) =? -1); lia | lia
      | intros a; destruct (fst (fst a) =? -1); lia
      | apply GzWriteRunNoWf.comp_x_d_nowf; [exact D1 | unfold ZW_NO_FLUSH; lia | exact NZ | exact P] |].
    intros [[r g2] src2] kept (W2 & P2' & C2 & E2 & RR). cbn [fst snd] in W2, P2', C2, E2, RR.
    pose proof C2 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
    change (0 <= gz_avail_in g2 <= len) in Av.
    assert (Eg1 : gz_avail_in g1 = len) by reflexivity. rewrite Eg1 in E2.
    change (gz_pos g2 = gz_pos g) in Ep. change (gz_skip g2 = gz_skip g) in Ek. change (gz_have g2 = gz_have g) in Eh.
    pose proof W2 as (WR2 & WX2 & IN2 & _ & AX2 & BX2).
    cbv zeta.
    set (k := len - gz_avail_in g2).
    assert (LK : 0 <= k <= len) by (unfold k; lia).
    set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 + k)) g2).

    assert (PIN3 : W3.pin g len -> gz_pos g3 = gz_pos g + k /\ W3.pin g3 (len - k) /\
                   GzBoundS.gz_sum g3 = GzBoundS.gz_sum g + k).
    { intros (S0 & H0 & U & B). pose proof (W3.u32_bounds _ U) as UB.
      assert (PE : gz_pos g3 = gz_pos g + k)
        by (change (SysState.s64 (gz_pos g2 + k) = gz_pos g + k); rewrite Ep; apply GzCompRunPf.s64_id; lia).
      split; [exact PE|]. unfold W3.pin, GzBoundS.gz_sum.
      change (gz_skip g3) with (gz_skip g2). change (gz_have g3) with (gz_have g2). rewrite PE, Ek, Eh.
      split; [split; [exact S0|]; split; [lia|]; split; [exact U | lia] | lia]. }
    assert (PLO3 : W3.plo g -> - 2 ^ 63 <= gz_pos g3 <= gz_pos g + k).
    { intros PL. unfold W3.plo in PL. change (- 2 ^ 63 <= SysState.s64 (gz_pos g2 + k) <= gz_pos g + k).
      rewrite Ep. apply W3.pmono_s64; [exact PL | lia]. }
    destruct RR as [(R0 & ->)|(R0 & L1)]; subst r.
    + split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      destruct (len - k =? 0) eqn:LZ.
      * apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
        apply Z.eqb_eq in LZ. assert (A0 : gz_avail_in g2 = 0) by (unfold k in LZ; lia).
        split; [|split].
        -- split; [split|].
           ++ apply P2.wok_of_wokr0; [apply GzWdir_q3.wokr_pos; exact WR2 | exact A0 | reflexivity].
           ++ exact WX2.
           ++ split; [exact P2'|]. split; [change (gz_self g2 = gz_self g); exact Es|].
              split; [exact Er | cbn [fst]; lia].
        -- intros PI. destruct (PIN3 PI) as (PE & (S3 & H3 & U3 & B3) & SU). cbn [snd].
           pose proof (W3.u32_bounds _ U3). unfold W3.pout, W3.pbq.
           change (gz_skip (gz_set_next_in (GpBuf 0) g3)) with (gz_skip g3).
           change (gz_have (gz_set_next_in (GpBuf 0) g3)) with (gz_have g3).
           change (gz_pos (gz_set_next_in (GpBuf 0) g3)) with (gz_pos g3).
           change (GzBoundS.gz_sum (gz_set_next_in (GpBuf 0) g3)) with (GzBoundS.gz_sum g3).
           split; [split; [split; lia | lia]|]. split; [exact U3 | lia].
        -- intros PL. destruct (PLO3 PL). cbn [snd]. apply GzWritePf.GzWdir_p4.pmono_of; [change (- 2 ^ 63 <= gz_pos g3 <= gz_pos g + len); lia
                                                                    | exact Ek | exact Eh].
      * apply Z.eqb_neq in LZ.
        eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | |].
        2: { apply (IH g3 src2 (len - k) put own).
             - apply GzWdir_q3.wokr_pos. exact WR2.
             - exact WX2.
             - exact IN2.
             - unfold k; lia.
             - lia.
             - rewrite E2, P2.zlen_zskip_d by lia. unfold k. lia.
             - exact BX2.
             - change (gz_size g2 <> 0). rewrite Ez. exact NZ.
             - exact P2'. }
        intros r k' ((W4 & P4 & S4 & R4 & F4) & PO4 & PM4). split; [lia|].
        split; [|split].
        -- split; [exact W4|]. split; [exact P4|]. split; [rewrite S4; exact Es|].
           split; [intros H; exact (R4 (Er H)) | exact F4].
        -- intros PI. destruct (PIN3 PI) as (PE & PI3 & SU). destruct (PO4 PI3) as (Pb & U & Su).
           split; [exact Pb|]. split; [exact U|]. lia.
        -- intros PL. destruct (PLO3 PL) as (Lo3 & Hi3).
           assert (PL3 : W3.plo g3) by (unfold W3.plo; exact Lo3).
           destruct (PM4 PL3) as ((Lo & Hi) & SKr & HVr).
           apply GzWritePf.GzWdir_p4.pmono_of; [lia | rewrite SKr; exact Ek | rewrite HVr; exact Eh].
    + split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
      split; [|split].
      * split; [split|].
        -- apply P2.reset_of_wokr. apply GzWdir_q3.wokr_pos. exact WR2.
        -- exact WX2.
        -- split; [exact P2'|]. split; [change (gz_self g2 = gz_self g); exact Es|].
           split; [exact Er|]. cbn [fst]. destruct (gz_again _ =? 0); lia.
      * intros PI. destruct (PIN3 PI) as (PE & (S3 & H3 & U3 & B3) & SU). cbn [snd].
        pose proof (W3.u32_bounds _ U3). unfold W3.pout, W3.pbq.
        change (gz_skip (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) with (gz_skip g3).
        change (gz_have (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) with (gz_have g3).
        change (gz_pos (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) with (gz_pos g3).
        change (GzBoundS.gz_sum (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) with (GzBoundS.gz_sum g3).
        split; [split; [split; lia | lia]|]. split; [exact U3 | lia].
      * intros PL. destruct (PLO3 PL). cbn [snd]. apply GzWritePf.GzWdir_p4.pmono_of; [change (- 2 ^ 63 <= gz_pos g3 <= gz_pos g + len); lia
                                                                  | exact Ek | exact Eh].
Qed.

Section ZeroPbNoWf.
 
  Hypothesis H_zero_pb : forall g own, GW.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
    GzRunNoWf.gz_runLd_nowf GzCompRunPf.ntz 1 ZHooksD.G0
      (fun hk => ZIface.sbind (if gz_avail_in g =? 0 then ZIface.sret (0, g)
                               else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZW_NO_FLUSH)
                   (fun rg => let '(r1, g1) := rg in
                              if r1 =? -1 then ZIface.sret (-1, g1)
                              else zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g1))) true g1))
      own (fun r kept => GzCompRunPf.zrel g own r kept
             /\ (W3.pbq g -> gz_u32 (gz_have g) ->
                   W3.pbq (snd r) /\ gz_u32 (gz_have (snd r)) /\ GzBoundS.gz_sum (snd r) = GzBoundS.gz_sum g)).

 
  Lemma write_k_runL2_nowf : forall g a src len own, GW.gz_wokw g -> gz_size g <> 0 -> 0 < len < 2 ^ 31 -> len <= zlen src ->
    byte_list src -> Permutation (gz_blks g) own ->
    GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => Q1.write_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m a src len (0, g))
      own (fun r kept => (GW.wrel g r kept /\ 0 <= fst r <= len) /\ GzWritePf.GzWrun_p2.wpb g len r).
  Proof using H_zero_pb.
    intros g a src len own WW NZ LN LS BS P.
    apply (GzCompRunNoWf.gz_runL_of_runLd_nowf (fun _ => 1) 1); [intros; lia|].
    unfold Q1.write_k. cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntz 1 (fun x _ => if fst x =? -1 then 0 else 1)
              (fun x => if fst x =? -1 then 0 else 1) (fun x => if fst x =? -1 then 1 else 0) (fun _ => 1) 1)
      with (R1 := fun r kept => GzCompRunPf.zrel g own r kept
             /\ (W3.pbq g -> gz_u32 (gz_have g) ->
                   W3.pbq (snd r) /\ gz_u32 (gz_have (snd r)) /\ GzBoundS.gz_sum (snd r) = GzBoundS.gz_sum g));
      [intros x y; unfold GzCompRunPf.ntz; destruct (fst x =? -1); lia | lia | intros x; destruct (fst x =? -1); lia | |].
    { destruct (gz_skip g =? 0).
      - apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunPf.ntz; cbn; lia | lia |].
        split.
        + split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (fun H => H)|].
          split; [intros B U; split; [exact B|]; split; [exact U | reflexivity]|]. left; split; reflexivity.
        + intros B U. split; [exact B|]. split; [exact U | reflexivity].
      - assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
        unfold gz_zero_m. rewrite E. exact (H_zero_pb g own WW NZ P). }
    intros [r1 g1] kept ((W1 & P1 & S1 & Z1 & R1 & _ & D1) & T1). cbn [fst snd] in W1, P1, S1, Z1, R1, D1, T1.

    assert (PIN1 : W3.pbq g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + len <= 2 ^ 63 - 1 -> W3.pin g1 len).
    { intros B U I. destruct (T1 B U) as (((Sk & Ph) & Bs) & U1 & Su). unfold W3.pin. unfold GzBoundS.gz_sum in Su.
      split; [exact Sk|]. split; [exact Ph|]. split; [exact U1 | lia]. }
    assert (PLO1 : W3.pbq g -> gz_u32 (gz_have g) -> W3.plo g1 /\ GzBoundS.gz_sum g1 = GzBoundS.gz_sum g).
    { intros B U. destruct (T1 B U) as (B1 & U1 & Su). split; [exact (GzWritePf.GzWrun_p2.plo_of_pbq g1 B1 U1) | exact Su]. }
    destruct D1 as [(E1 & ->) | (E1 & L1)]; subst r1.
    - split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv beta iota.
      destruct (len <? gz_size g1) eqn:LT.
      +
        eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := GzWbuf_p2.wbt len) (j := 1); [lia | |
          apply (wbuf_runLd3_nowf _ g1 src len len own W1 ltac:(rewrite Z1; exact NZ) P1 ltac:(lia) LS BS)].
        intros r k' ((Wr & Pr & Sr & Zr & Rr & Fr & _) & POr & PMr).
        split; [unfold GzWbuf_p2.wbt; destruct (fst r <? len); lia|].
        split; [split; [|exact Fr]; split; [exact Wr|]; split; [exact Pr|]; split; [rewrite Sr; exact S1 | intros H; exact (Rr (R1 H))]|].
        split.
        * intros B U I. exact (proj1 (POr (PIN1 B U I))).
        * intros B U. destruct (PLO1 B U) as (PL & Su). destruct (PMr PL) as ((Lo & Hi) & SKr & HVr).
          unfold GzBoundS.gz_sum in *. rewrite SKr, HVr. lia.
      +
        eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntz 1 (fun x _ => if fst x =? -1 then 0 else 1)
                  (fun x => if fst x =? -1 then 0 else 1) (fun x => if fst x =? -1 then 1 else 0) (fun _ => 1) 1)
          with (R1 := GzCompRunPf.cm_rel g1 own);
          [intros x y; unfold GzCompRunPf.ntz; destruct (fst x =? -1); lia | lia | intros x; destruct (fst x =? -1); lia | |].
        { destruct (gz_avail_in g1 =? 0).
          - apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunPf.ntz; cbn; lia | lia |].
            split; [exact W1|]. split; [exact P1|].
            split; [apply GzCompRunPf.cr_of_eq; [exact (proj1 W1) | reflexivity ..] | left; split; reflexivity].
          - apply GzCompRunNoWf.comp_m_nz_nowf; [exact W1 | unfold ZW_NO_FLUSH; lia | rewrite Z1; exact NZ | exact P1]. }
        intros [r2 g2] kept2 (W2 & P2' & C2 & D2). cbn [fst snd] in W2, P2', C2, D2.
        pose proof C2 as (Es2 & Ez2 & _ & _ & Ek2 & _ & _ & _ & Er2 & Ep2 & Eh2).

        assert (PIN2 : W3.pbq g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + len <= 2 ^ 63 - 1 ->
                       W3.pin (gz_set_next_in (GpAt a) g2) len).
        { intros B U I. pose proof (PIN1 B U I) as PI. unfold W3.pin in *.
          change (gz_skip (gz_set_next_in (GpAt a) g2)) with (gz_skip g2).
          change (gz_have (gz_set_next_in (GpAt a) g2)) with (gz_have g2).
          change (gz_pos (gz_set_next_in (GpAt a) g2)) with (gz_pos g2).
          rewrite Ek2, Ep2, Eh2. exact PI. }
        destruct D2 as [(E2 & ->) | (E2 & L2)]; subst r2.
        * split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
          cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv beta iota.
          pose proof (P2.wokr_of_wok g2 (proj1 W2)) as WR2.
          pose proof WR2 as (_ & _ & _ & _ & _ & A2 & Rs2 & F2 & _).
          eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | |
            apply (wdir_runLd4_nowf _ (gz_set_next_in (GpAt a) g2) src len len own)].
          -- intros r k' ((Wr & Pr & Sr & Rr & Fr) & POr & PMr). split; [lia|].
             split.
             ++ split; [|exact Fr]. split; [exact Wr|]. split; [exact Pr|].
                split; [rewrite Sr; change (gz_self g2 = gz_self g); rewrite Es2; exact S1|].
                intros H. apply Rr. change (gz_s32 (gz_err g2)). apply Er2. apply R1. exact H.
             ++ split.
                ** intros B U I. exact (proj1 (POr (PIN2 B U I))).
                ** intros B U. destruct (PLO1 B U) as (PL & Su).
                   assert (PL2 : W3.plo (gz_set_next_in (GpAt a) g2))
                     by (unfold W3.plo in *; change (- 2 ^ 63 <= gz_pos g2); rewrite Ep2; exact PL).
                   destruct (PMr PL2) as ((Lo & Hi) & SKr & HVr).
                   change (gz_pos (gz_set_next_in (GpAt a) g2)) with (gz_pos g2) in Hi.
                   change (gz_skip (gz_set_next_in (GpAt a) g2)) with (gz_skip g2) in SKr.
                   change (gz_have (gz_set_next_in (GpAt a) g2)) with (gz_have g2) in HVr.
                   unfold GzBoundS.gz_sum in *. rewrite SKr, HVr, Ek2, Eh2. rewrite Ep2 in Hi. lia.
          -- apply (P2.wokr_frame g2); try reflexivity; [intros q _ H; exact H | exact A2 | exact Rs2 | exact F2 | exact WR2].
          -- exact (proj2 W2).
          -- exists a. reflexivity.
          -- lia.
          -- lia.
          -- exact LS.
          -- exact BS.
          -- change (gz_size g2 <> 0). rewrite Ez2, Z1. exact NZ.
          -- exact P2'.
        * split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
          cbn [fst]. rewrite Z.eqb_refl. cbv iota.
          apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
          split.
          -- split; [|cbn [fst]; lia]. split; [exact W2|]. split; [exact P2'|].
             split; [rewrite Es2; exact S1 | intros H; exact (Er2 (R1 H))].
          -- apply GzWritePf.GzWrun_p2.wpb_triple; [lia|]. intros B U. destruct (T1 B U) as (B1 & U1 & Su). cbn [snd].
             unfold W3.pbq, GzBoundS.gz_sum in *. rewrite Ek2, Ep2, Eh2. split; [exact B1|]. split; [exact U1 | exact Su].
    - split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia |].
      split.
      + split; [|cbn [fst]; lia]. split; [exact W1|]. split; [exact P1|]. split; [exact S1 | exact R1].
      + apply GzWritePf.GzWrun_p2.wpb_triple; [lia|]. exact T1.
  Qed.

 
  Theorem gz_write_runL2_nowf : forall g a src len, GW.gz_wokw g -> 0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src ->
    GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0 (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len)
      (gz_blks g) (fun r kept => (GW.wrel g r kept /\ 0 <= fst r <= len) /\ GzWritePf.GzWrun_p2.wpb g len r).
  Proof using H_zero_pb.
    intros g a src len WW LN LS BS.
    apply (GzWriteRunNoWf.runL_ext_nowf _ _ _ _ (fun hk => ZIface.sbind (if gz_size g =? 0 then gz_init_m hk (GzErrorS.gz_error_h hk) g
                                                        else ZIface.sret (0, g))
                                            (Q1.write_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m a src len))).
    { intros hk. apply Q1.write_k_eq. lia. }
    destruct (gz_size g =? 0) eqn:SZ.
    - apply Z.eqb_eq in SZ.
      eapply (GzRunNoWf.gz_runL_weaken_nowf (7 + 1) (7 + 1)); [lia | lia | intros x k H; exact H |].
      apply (GzRunNoWf.gz_runL_bind_nowf 7 7 1 1) with (R1 := GzCompRunPf.irel g); [lia | apply GzCompRunNoWf.init_runL6_nowf; assumption |].
      intros [r0 g1] kept (WR1 & RS & Ek & Ep & Eh). cbn [fst snd] in RS, Ek, Ep, Eh.
      destruct RS as [(R0 & S0) | (R0 & S0)]; subst r0.
      + unfold Q1.write_k. cbv beta iota. rewrite Z.eqb_refl. cbv iota.
        apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [split; [exact WR1 | cbn [fst]; lia]|].
        apply GzWritePf.GzWrun_p2.wpb_same; [lia | exact Ep | exact Ek | exact Eh].
      + pose proof WR1 as (WW1 & P1 & _).
        eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply (write_k_runL2_nowf g1 a src len kept WW1 S0 LN LS BS P1)].
        intros r k' ((W2 & F2) & PB2). split; [split; [exact (GzWriteRunPf.wrel_chain g (0, g1) kept r k' WR1 W2) | exact F2]|].
        unfold GzWritePf.GzWrun_p2.wpb, W3.pbq, GzBoundS.gz_sum in *. rewrite Ek, Ep, Eh in PB2. exact PB2.
    - apply Z.eqb_neq in SZ.
      eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 1) (0 + 1)); [lia | lia | intros x k H; exact H |].
      apply (GzRunNoWf.gz_runL_bind_nowf 0 0 1 1) with (R1 := fun x kept => x = (0, g) /\ kept = gz_blks g);
        [lia | apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity] |].
      intros x kept (-> & ->).
      exact (write_k_runL2_nowf g a src len (gz_blks g) WW SZ LN LS BS (Permutation_refl _)).
  Qed.

End ZeroPbNoWf.

 
Lemma zero_pb_nowf : ltac:(let T := type of gz_write_runL2_nowf in lazymatch T with forall _ : ?A, _ => exact A end).
Proof.
  intros g own WW NZ P.
  eapply (GzCompRunNoWf.runLd_weaken_rel_nowf GzCompRunPf.ntz GzCompRunPf.ntz 1 1);
    [lia | | exact (zero_rest_pb_nowf g own WW NZ P)].
  intros r kept (Z0 & T0 & _). split; [lia|]. split; [exact Z0 | exact T0].
Qed.

 
Theorem gz_write_run_pb_nowf : gz_write_run_pb_stmt_nowf.
Proof.
  intros g a src len WW LN LS BS. apply GzRunNoWf.gz_runS_of_runL_nowf.
  eapply GzRunNoWf.gz_runL_weaken_nowf;
    [apply Z.le_refl | apply Z.le_refl | | exact (gz_write_runL2_nowf zero_pb_nowf g a src len WW LN LS BS)].
  intros r k ((W & F) & P1 & P2). split; [exact W|]. split; [exact F|]. split; [exact P1 | exact P2].
Qed.

 
Definition gzfwrite_run_stmt_nowf : Prop :=
  forall g a src size nitems,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    0 <= size < 2^64 -> 0 <= nitems < 2^64 ->
    (size = 0 \/ 2^64 <= size * nitems \/ size * nitems < 2^31) ->
    (0 < size * nitems < 2^31 -> size * nitems <= zlen src /\ byte_list src) ->
    GzRunNoWf.gz_runS_nowf 8 8 ZHooksD.G0 (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems) (gz_blks g)
      (fun r kept => (gz_mode g = GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (gz_mode g <> GZ_WRITE -> r = (0, g) /\ Permutation (gz_blks g) kept)
                     /\ 0 <= fst r <= nitems
                     /\ (gz_posbound g -> gz_u32 (gz_have g) ->
                         gz_pos g + gz_skip g + gz_have g + GzPutRun.gzfwrite_inc size nitems <= GZ_OFF_MAX ->
                         gz_posbound (snd r))).

 
Definition gzputc_run_stmt_nowf : Prop :=
  forall g a c,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunNoWf.gz_runS_nowf 16 16 ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c) (gz_blks g)
      (fun r kept => (gz_mode g = GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (gz_mode g <> GZ_WRITE -> r = (-1, g) /\ Permutation (gz_blks g) kept)
                     /\ (fst r = -1 \/ 0 <= fst r < 256)
                     /\ (gz_posbound g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + 1 <= GZ_OFF_MAX ->
                         gz_posbound (snd r))).

 
Definition gzputs_run_stmt_nowf : Prop :=
  forall g a str,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> byte_list str ->
    GzRunNoWf.gz_runS_nowf 8 8 ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g a str) (gz_blks g)
      (fun r kept => (gz_mode g = GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (gz_mode g <> GZ_WRITE -> r = (-1, g) /\ Permutation (gz_blks g) kept)
                     /\ (fst r = -1 \/ 0 <= fst r <= zlen str)
                     /\ (gz_posbound g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + zlen str <= GZ_OFF_MAX ->
                         gz_posbound (snd r))).

Section PutRunPfNoWf.
 
  Hypothesis HZERO : gz_zero_run_fine_pb_stmt_nowf.

 
  Hypothesis HWRITE : gz_write_run_pb_stmt_nowf.

 
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.

 
  Lemma zero_runL_nowf : forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
    GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0 (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
      (gz_blks g) (fun r kept => GzWriteRun.wrel g r kept /\ GzPutRunPf.zpb g r).
  Proof using HZERO.
    intros g W S.
    apply (GzCompRunNoWf.gz_runL_of_runLd_nowf (fun r => if gz_size (snd r) =? 0 then 7 else 8)).
    - intros r. destruct (gz_size (snd r) =? 0); lia.
    - exact (HZERO g W S).
  Qed.

 
  Lemma write_runL_nowf : forall g a src len, GzWriteRun.gz_wokw g -> 0 < len < 2^31 -> len <= zlen src -> byte_list src ->
    GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0
      (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (gz_blks g)
      (fun r kept => GzWriteRun.wrel g r kept /\ 0 <= fst r <= len /\ GzPutRunPf.wpb g len r).
  Proof using HWRITE HLFR.
    intros g a src len W L Z B. apply gz_runL_of_runS_lfr_nowf.
    - exact (HWRITE g a src len W L Z B).
    - destruct (HLFR ZHooksD.G0 g 0 a src len) as (_ & _ & _ & H & _). exact H.
  Qed.

 
  Lemma refuse_runL_nowf : forall g kept1 r msg,
    GzWriteRun.gz_wokw g -> Permutation (gz_blks (gz_error_m g Z_OK None None)) kept1 -> Z.of_nat (length msg) <= 40 ->
    GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0
      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk (gz_error_m g Z_OK None None) ZW_STREAM_ERROR (Some msg))
                   (fun g2 => ZIface.sret (r, g2))) kept1
      (fun rr kept => GzWriteRun.wrel g rr kept /\ fst rr = r /\ (gz_posbound g -> gz_posbound (snd rr))).
  Proof using.
    intros g kept1 r msg W P1 ML.
    pose proof W as (_ & _ & _ & HC).
    eapply (GzRunNoWf.gz_runL_weaken_nowf (1 + 0) (1 + 0) 8 8); [lia | lia | intros rr k H; exact H |].
    eapply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0); [lia | |].
    { apply GzCompRunNoWf.gz_error_runL_nowf.
      - intros E. rewrite GzPutRunPf.err0_err in E. discriminate E.
      - exact P1.
      - intros s Hs b. injection Hs as <-. apply GzPutRunPf.msg_req_ok; [| exact ML].
        unfold GzPathS.gz_path_ok in *. rewrite GzPutRunPf.err0_path. exact HC. }
    intros g2 kept2 (P2 & (alloc & E2)). subst g2.
    apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
    split; [| split; [reflexivity | cbn [snd]; intros PB; apply GzPutRunPf.errm_pb, GzPutRunPf.errm_pb; exact PB]].
    unfold GzWriteRun.wrel. cbn [fst snd].
    split; [apply GzErrorRun.gz_error_m_wokw, GzErrorRun.gz_error_m_wokw; exact W |].
    split; [exact P2 |]. split; [rewrite GzPutRunPf.errm_self; apply GzPutRunPf.err0_self |].
    intros _. apply GzPutRunPf.errm_s32. unfold gz_s32. try unfold ZW_STREAM_ERROR. lia.
  Qed.

 
  Theorem gzfwrite_run_nowf : gzfwrite_run_stmt_nowf.
  Proof using HWRITE HLFR.
    intros g a src size nitems Hw SR NR LC LS. apply GzRunNoWf.gz_runS_of_runL_nowf.
    unfold GzPut_m.gzfwrite_m.
    destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb].
    2:{ apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [intros HM; unfold GzWriteRun.wrel; cbn [fst snd];
                exact (conj (Hw HM) (conj (Permutation_refl _) (conj eq_refl (fun E => E)))) |].
        split; [intros _; exact (conj eq_refl (Permutation_refl _)) |].
        split; [cbn [fst]; lia | cbn [snd]; intros PB _ _; exact PB]. }
    assert (HM : gz_mode g = GZ_WRITE).
    { unfold GzPut_m.gz_guard_w in GW. apply andb_prop in GW. destruct GW as [GW _]. apply Z.eqb_eq in GW. exact GW. }
    pose proof (Hw HM) as W.
    pose proof W as (_ & HA & _).
    eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 8) (0 + 8) 8 8); [lia | lia | intros r k H; exact H |].
    eapply (GzRunNoWf.gz_runL_bind_nowf 0 0 8 8); [lia | |].
    { apply GzWriteRunNoWf.gz_error_none_runL_nowf; [exact HA | apply Permutation_refl]. }
    intros g1 kept1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    destruct (GzPutRunPf.errm_pos g Z_OK None None) as (Q1 & Q2 & Q3).
    destruct (negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems)) eqn:OV.
    - 
      eapply (GzRunNoWf.gz_runL_weaken_nowf 8 8 8 8); [lia | lia | | exact (refuse_runL_nowf g kept1 0 GzPut_m.MSG_SIZET W P1 ltac:(unfold GzPut_m.MSG_SIZET; cbn; lia))].
      intros rr k (WR & FR & PBR). split; [intros _; exact WR |]. split; [intros HN; contradiction |].
      split; [rewrite FR; lia | intros PB _ _; exact (PBR PB)].
    - cbv beta iota zeta.
      destruct (size * nitems =? 0) eqn:LZ.
      + apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd]; exact (conj W1 (conj P1 (conj (GzPutRunPf.err0_self g) (fun _ => GzPutRunPf.err0_s32 g)))) |].
        split; [intros HN; contradiction |].
        split; [cbn [fst]; lia | cbn [snd]; intros PB _ _; exact (GzPutRunPf.errm_pb g Z_OK None None PB)].
      + apply Z.eqb_neq in LZ.
        assert (SZ : size <> 0) by (intros E; apply LZ; rewrite E; reflexivity).
        assert (LN : 0 < size * nitems < 2^31).
        { apply andb_false_iff in OV. unfold GzPut_m.SIZE_T_MOD in OV.
          destruct OV as [OV | OV]; [rewrite negb_false_iff, Z.eqb_eq in OV; contradiction |].
          apply Z.leb_gt in OV. nia. }
        destruct (LS LN) as (LZS & BS).
        pose proof (GzRunNoWf.gz_runL_perm_nowf 8 8 ZHooksD.G0 _ _ kept1
                      (fun r kept => GzWriteRun.wrel (gz_error_m g Z_OK None None) r kept /\ 0 <= fst r <= size * nitems
                                     /\ GzPutRunPf.wpb (gz_error_m g Z_OK None None) (size * nitems) r) P1
                      (fun r k k' PK H => conj (GzPutRunPf.wrel_perm _ r k k' PK (proj1 H)) (proj2 H))
                      (write_runL_nowf _ a src (size * nitems) W1 LN LZS BS)) as HW3.
        eapply (GzRunNoWf.gz_runL_weaken_nowf (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
        eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0); [lia | exact HW3 |].
        intros [put g3] kept3 ((W3 & P3 & S3 & E3) & PR & PB3). cbv beta iota.
        apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd];
                exact (conj W3 (conj P3 (conj (eq_trans S3 (GzPutRunPf.err0_self g)) (fun _ => E3 (GzPutRunPf.err0_s32 g))))) |].
        split; [intros HN; contradiction |].
        split; [cbn [fst] in PR |- *; split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia] |].
        cbn [snd]. intros PB U SB. apply (proj1 PB3).
        * exact (GzPutRunPf.errm_pb g Z_OK None None PB).
        * rewrite Q3. exact U.
        * rewrite Q1, Q2, Q3. unfold GzPutRun.gzfwrite_inc in SB. rewrite OV in SB. exact SB.
  Qed.

 
  Theorem gzputc_run_nowf : gzputc_run_stmt_nowf.
  Proof using HZERO HWRITE HLFR.
    intros g a c Hw. apply GzRunNoWf.gz_runS_of_runL_nowf.
    unfold GzPut_m.gzputc_m.
    destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb].
    2:{ 
      apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      split; [intros HM; unfold GzWriteRun.wrel; cbn [fst snd];
              exact (conj (Hw HM) (conj (Permutation_refl _) (conj eq_refl (fun E => E)))) |].
      split; [intros _; exact (conj eq_refl (Permutation_refl _)) |].
      split; [left; reflexivity | cbn [snd]; intros PB _ _; exact PB]. }
    
    assert (HM : gz_mode g = GZ_WRITE).
    { unfold GzPut_m.gz_guard_w in GW. apply andb_prop in GW. destruct GW as [GW _]. apply Z.eqb_eq in GW. exact GW. }
    pose proof (Hw HM) as W.
    pose proof W as (W0 & HA & _).
    pose proof W0 as (_ & _ & _ & _ & SK0 & _).
    eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + (8 + (8 + 0))) (0 + (8 + (8 + 0))) 16 16); [lia | lia | intros r k H; exact H |].
    eapply (GzRunNoWf.gz_runL_bind_nowf 0 0 (8 + (8 + 0)) (8 + (8 + 0))); [lia | |].
    { apply GzWriteRunNoWf.gz_error_none_runL_nowf; [exact HA | apply Permutation_refl]. }
    intros g1 kept1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    destruct (GzPutRunPf.errm_pos g Z_OK None None) as (Q1 & Q2 & Q3).
    change (gz_skip (gz_error_m g Z_OK None None)) with (gz_skip g).
    
    eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 (8 + 0) (8 + 0)) with
      (R1 := fun (rg : Z * gzst) (k : list N) =>
               Permutation (gz_blks (snd rg)) k /\ GzWriteRun.gz_wokw (snd rg) /\ gz_self (snd rg) = gz_self g
               /\ gz_s32 (gz_err (snd rg))
               /\ (gz_posbound g -> gz_u32 (gz_have g) ->
                     gz_posbound (snd rg) /\ GzBoundS.gz_sum (snd rg) <= GzBoundS.gz_sum g
                     /\ gz_have (snd rg) = gz_have g));
      [lia | |].
    { destruct (gz_skip g =? 0) eqn:SK.
      - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. cbn [fst snd].
        refine (conj P1 (conj W1 (conj eq_refl (conj (GzPutRunPf.err0_s32 g) _)))).
        intros PB _. split; [exact (GzPutRunPf.errm_pb g Z_OK None None PB) |].
        split; [rewrite GzPutRunPf.errm_sum; lia | exact Q3].
      - apply Z.eqb_neq in SK.
        assert (S1 : 0 < gz_skip (gz_error_m g Z_OK None None)) by (change (gz_skip (gz_error_m g Z_OK None None)) with (gz_skip g); lia).
        pose proof (GzRunNoWf.gz_runL_perm_nowf 8 8 ZHooksD.G0 _ _ kept1
                      (fun r kept => GzWriteRun.wrel (gz_error_m g Z_OK None None) r kept
                                     /\ GzPutRunPf.zpb (gz_error_m g Z_OK None None) r) P1
                      (fun r k k' PK H => conj (GzPutRunPf.wrel_perm _ r k k' PK (proj1 H)) (proj2 H)) (zero_runL_nowf _ W1 S1)) as HZ1.
        refine (GzRunNoWf.gz_runL_weaken_nowf 8 8 8 8 _ _ _ _ _ ltac:(lia) ltac:(lia) _ HZ1).
        intros r k ((Wr & Pr & Sr & Er) & PBr & SMr & HVr).
        refine (conj Pr (conj Wr (conj Sr (conj (Er (GzPutRunPf.err0_s32 g)) _)))).
        intros PB U.
        assert (PB1 : gz_posbound (gz_error_m g Z_OK None None)) by exact (GzPutRunPf.errm_pb g Z_OK None None PB).
        assert (U1 : gz_u32 (gz_have (gz_error_m g Z_OK None None))) by (rewrite Q3; exact U).
        split; [exact (PBr PB1 U1) |].
        split; [rewrite <- (GzPutRunPf.errm_sum g Z_OK None None); exact (SMr PB1 U1) |].
        rewrite HVr. exact Q3. }
    intros [z g2] kept2 (P2 & W2 & S2 & E2 & PZ2). cbv beta iota.
    destruct (z =? -1).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd]; exact (conj W2 (conj P2 (conj S2 (fun _ => E2)))) |].
      split; [intros HN; contradiction |].
      split; [left; reflexivity | cbn [snd]; intros PB U _; exact (proj1 (PZ2 PB U))]. }
    assert (ZL : 1 <= zlen [c mod 256]) by (change (zlen [c mod 256]) with 1; lia).
    assert (BL : byte_list [c mod 256]).
    { unfold byte_list. constructor; [pose proof (Z.mod_pos_bound c 256 ltac:(lia)); lia | constructor]. }
    pose proof (GzRunNoWf.gz_runL_perm_nowf 8 8 ZHooksD.G0 _ _ kept2
                  (fun r kept => GzWriteRun.wrel g2 r kept /\ 0 <= fst r <= 1 /\ GzPutRunPf.wpb g2 1 r) P2
                  (fun r k k' PK H => conj (GzPutRunPf.wrel_perm _ r k k' PK (proj1 H)) (proj2 H))
                  (write_runL_nowf g2 a [c mod 256] 1 W2 ltac:(lia) ZL BL)) as HW3.
    eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0); [lia | exact HW3 |].
    intros [put g3] kept3 ((W3 & P3 & S3 & E3) & PR & PB3). cbv beta iota.
    apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
    split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd]; exact (conj W3 (conj P3 (conj (eq_trans S3 S2) (fun _ => E3 E2)))) |].
    split; [intros HN; contradiction |].
    split; [cbn [fst]; destruct (put =? 1); [right; apply Z.mod_pos_bound; lia | left; reflexivity] |].
    cbn [snd]. intros PB U SB.
    destruct (PZ2 PB U) as (PBg2 & SMg2 & HVg2). cbn [snd] in PBg2, SMg2, HVg2.
    apply (proj1 PB3).
    - exact PBg2.
    - rewrite HVg2. exact U.
    - unfold GzBoundS.gz_sum in SMg2. lia.
  Qed.

 
  Theorem gzputs_run_nowf : gzputs_run_stmt_nowf.
  Proof using HWRITE HLFR.
    intros g a str Hw BL. apply GzRunNoWf.gz_runS_of_runL_nowf.
    unfold GzPut_m.gzputs_m.
    destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb].
    2:{ apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [intros HM; unfold GzWriteRun.wrel; cbn [fst snd];
                exact (conj (Hw HM) (conj (Permutation_refl _) (conj eq_refl (fun E => E)))) |].
        split; [intros _; exact (conj eq_refl (Permutation_refl _)) |].
        split; [left; reflexivity | cbn [snd]; intros PB _ _; exact PB]. }
    assert (HM : gz_mode g = GZ_WRITE).
    { unfold GzPut_m.gz_guard_w in GW. apply andb_prop in GW. destruct GW as [GW _]. apply Z.eqb_eq in GW. exact GW. }
    pose proof (Hw HM) as W.
    pose proof W as (_ & HA & _).
    eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 8) (0 + 8) 8 8); [lia | lia | intros r k H; exact H |].
    eapply (GzRunNoWf.gz_runL_bind_nowf 0 0 8 8); [lia | |].
    { apply GzWriteRunNoWf.gz_error_none_runL_nowf; [exact HA | apply Permutation_refl]. }
    intros g1 kept1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    destruct (GzPutRunPf.errm_pos g Z_OK None None) as (Q1 & Q2 & Q3).
    cbv beta zeta.
    destruct (2147483648 <=? zlen str) eqn:LB.
    - 
      eapply (GzRunNoWf.gz_runL_weaken_nowf 8 8 8 8); [lia | lia | | exact (refuse_runL_nowf g kept1 (-1) GzPut_m.MSG_STRINT W P1 ltac:(unfold GzPut_m.MSG_STRINT; cbn; lia))].
      intros rr k (WR & FR & PBR). split; [intros _; exact WR |]. split; [intros HN; contradiction |].
      split; [left; exact FR | intros PB _ _; exact (PBR PB)].
    - apply Z.leb_gt in LB.
      assert (L0 : 0 <= zlen str) by (unfold zlen; lia).
      destruct (Z.eq_dec (zlen str) 0) as [LZ | LZ].
      + 
        rewrite LZ. unfold gz_write_m. cbn [Z.eqb].
        eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 8 8); [lia | lia | intros r k H; exact H |].
        eapply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0)
          with (R1 := fun (rg : Z * gzst) (k : list N) => rg = (0, gz_error_m g Z_OK None None) /\ k = kept1);
          [lia | apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity] |].
        intros rg k (-> & ->). cbv beta iota.
        apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd]; exact (conj W1 (conj P1 (conj (GzPutRunPf.err0_self g) (fun _ => GzPutRunPf.err0_s32 g)))) |].
        split; [intros HN; contradiction |].
        split; [right; cbn [fst snd negb andb Z.eqb]; lia | cbn [snd]; intros PB _ _; exact (GzPutRunPf.errm_pb g Z_OK None None PB)].
      + assert (LN : 0 < zlen str < 2^31) by lia.
        pose proof (GzRunNoWf.gz_runL_perm_nowf 8 8 ZHooksD.G0 _ _ kept1
                      (fun r kept => GzWriteRun.wrel (gz_error_m g Z_OK None None) r kept /\ 0 <= fst r <= zlen str
                                     /\ GzPutRunPf.wpb (gz_error_m g Z_OK None None) (zlen str) r) P1
                      (fun r k k' PK H => conj (GzPutRunPf.wrel_perm _ r k k' PK (proj1 H)) (proj2 H))
                      (write_runL_nowf _ a str (zlen str) W1 LN (Z.le_refl _) BL)) as HW3.
        eapply (GzRunNoWf.gz_runL_weaken_nowf (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
        eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0); [lia | exact HW3 |].
        intros [put g3] kept3 ((W3 & P3 & S3 & E3) & PR & PB3). cbv beta iota.
        apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd];
                exact (conj W3 (conj P3 (conj (eq_trans S3 (GzPutRunPf.err0_self g)) (fun _ => E3 (GzPutRunPf.err0_s32 g))))) |].
        split; [intros HN; contradiction |].
        split; [cbn [fst] in PR |- *; destruct (negb (zlen str =? 0) && (put =? 0)); [left; reflexivity | right; lia] |].
        cbn [snd]. intros PB U SB. apply (proj1 PB3).
        * exact (GzPutRunPf.errm_pb g Z_OK None None PB).
        * rewrite Q3. exact U.
        * rewrite Q1, Q2, Q3. exact SB.
  Qed.

End PutRunPfNoWf.
