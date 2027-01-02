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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzErrorRun GzWriteRun GzWriteRunPf GzCompRunPf GzWritePf GzPutRun GzPutRunPf GzCompRunCPf GzVprintfRunW6 GzPrintfRun GzPrintfRunPf GzCompRunNoWf GzRunNoWf GzWriteRunNoWf GzPutRunNoWf.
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
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
Ltac s32_const := unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity.
Ltac vw_s32_const := unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity.

 
Lemma wr_out_runL_nowf : forall garb fuel g own, byte_list (buf_bytes (gz_out g)) ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => wr_out hk fuel g) own (fun r kept => kept = own /\ GzCompRunCPf.wo_rel g (snd r)).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g own BL.
  - cbn [wr_out]. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [reflexivity | left; reflexivity]].
  - cbn [wr_out]. destruct (gz_next g <? ptr_off (gz_next_out g)) eqn:LT.
    2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [reflexivity | left; reflexivity]]. }
    apply Z.ltb_lt in LT.
    set (bs := zfirst (Z.min (ptr_off (gz_next_out g) - gz_next g) WMAX) (zskip (gz_next g) (buf_bytes (gz_out g)))).
    assert (BS : Forall (fun b => 0 <= b < 256) bs).
    { unfold bs, zfirst, zskip. apply GzCompRunCPf.Forall_firstn_c, GzCompRunCPf.Forall_skipn_c. exact BL. }
    assert (LB : ZIface.zlength bs <= ptr_off (gz_next_out g) - gz_next g).
    { unfold bs, zfirst, ZIface.zlength. rewrite length_firstn. unfold WMAX. lia. }
    unfold write0.
    eapply GzCompRunNoWf.bind00_nowf with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 0 <= fst rg <= ZIface.zlength bs)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply GzCompRunNoWf.bind00_nowf with (R1 := fun _ kept => kept = own); [apply GzCompRunNoWf.gz_runL_set_errno_nowf; reflexivity|].
      intros [] kept ->.
      eapply GzCompRunNoWf.bind00_nowf with (R1 := fun r kept => kept = own /\ (r = -1 \/ 0 <= r <= ZIface.zlength bs)).
      * apply GzCompRunNoWf.gz_runL_write_res_nowf; [exact BS | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1. destruct (r <? 0) eqn:RN.
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [reflexivity|]]. right. exists (gz_next g).
        split; [destruct g; reflexivity | lia].
      * apply Z.ltb_ge in RN.
        eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply IH; destruct g; exact BL].
        intros a kept (-> & WR). split; [reflexivity|]. right.
        destruct WR as [E|(nx & E & B1)].
        -- exists (gz_next g + r). rewrite E. split; [destruct g; reflexivity | lia].
        -- exists nx. rewrite E. split; [destruct g; reflexivity|]. destruct g; cbn in B1. cbn. lia.
Qed.

 
Lemma dloop_runL_nowf : forall fuel g flush ret own, GzCompRunCPf.wokBw g -> 0 <= flush <= 5 ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => dloop hk fuel g [] flush ret) own
    (fun r kept => kept = own /\ snd r = [] /\ GzCompRunCPf.dl_rel g (snd (fst r))).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g flush ret own WW FL.
  - cbn [dloop]. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | apply GzCompRunCPf.dl_refl; exact WW].
  - cbn [dloop].
    eapply GzCompRunNoWf.bind00_nowf with (R1 := fun og kept => kept = own /\ GzCompRunCPf.wo_rel g (snd og)).
    { destruct (_ || _).
      - apply wr_out_runL_nowf.
        pose proof (proj1 WW) as (_ & _ & _ & _ & _ & _ & _ & _ & Z0 & ZN).
        destruct (Z.eq_dec (gz_size g) 0) as [E|E].
        + destruct (Z0 E) as (_ & O0 & _). rewrite O0. apply Forall_nil.
        + destruct (ZN E) as (_ & _ & _ & D1 & D0). destruct (gz_direct g =? 0) eqn:DZ.
          * apply Z.eqb_eq in DZ. destruct (D0 DZ) as (bo & os & _ & _ & _ & EO & _ & BO & _). rewrite EO. exact BO.
          * apply Z.eqb_neq in DZ. pose proof (proj1 WW) as (_ & _ & _ & DR & _).
            destruct DR as [DR|DR]; [contradiction|]. destruct (D1 DR) as (O0 & _). rewrite O0. apply Forall_nil.
      - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | left; reflexivity]. }
    intros [ok g1] kept (-> & WR). cbn [snd] in WR. cbv beta iota.
    pose proof (GzCompRunCPf.wo_keep g g1 WW WR) as D1.
    destruct ok; cbn [negb].
    2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact D1]. }
    change (if gz_avail_out g1 =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1))
            else g1) with (GzCompRunCPf.ao_fix g1).
    pose proof (GzCompRunCPf.dl_trans _ _ _ D1 (GzCompRunCPf.ao_keep g1 (proj1 D1))) as D2.
    destruct (defl_step (GzCompRunCPf.ao_fix g1) [] flush) as [[[g3 ext3] rc] made] eqn:ED.
    destruct (GzCompRunCPf.ds_keep (GzCompRunCPf.ao_fix g1) flush g3 ext3 rc made (proj1 D2) FL ED) as (D3 & ->).
    pose proof (GzCompRunCPf.dl_trans _ _ _ D2 D3) as D4.
    destruct (rc =? ZW_STREAM_ERROR).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact D4]. }
    destruct (made =? 0).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact D4]. }
    eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply (IH g3 flush rc own (proj1 D4) FL)].
    intros a k (E1 & E2 & D5). split; [exact E1|]. split; [exact E2 | exact (GzCompRunCPf.dl_trans _ _ _ D4 D5)].
Qed.

 
Lemma wr_direct_runL_nowf : forall fuel g own, GzCompRunCPf.wokBw g ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => wr_direct hk fuel g []) own
    (fun r kept => kept = own /\ snd r = [] /\ GzCompRunCPf.dl_rel g (snd (fst r))).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g own WW.
  - cbn [wr_direct]. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | apply GzCompRunCPf.dl_refl; exact WW].
  - cbn [wr_direct]. destruct (gz_avail_in g =? 0) eqn:A0.
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | apply GzCompRunCPf.dl_refl; exact WW]. }
    apply Z.eqb_neq in A0. pose proof WW as (W & X).
    destruct (GzCompRunCPf.wok_in g W) as (I1 & I0).
    assert (NZ : gz_size g <> 0) by (intros E; exact (A0 (I0 E))).
    pose proof W as (_ & W1 & _ & _ & _ & _ & R & F & _ & ZN).
    destruct (ZN NZ) as (SZ & (bi & bs & EI & _ & BI) & _ & _ & _).
    destruct (I1 NZ) as [(A1 & _)|(q & ENI & Q0 & AP & QA)]; [contradiction|].
    set (bs1 := zfirst (Z.min (gz_avail_in g) WMAX) (in_src g [])).
    assert (BS : Forall (fun b => 0 <= b < 256) bs1).
    { unfold bs1, in_src. rewrite ENI, EI. cbn [buf_bytes]. unfold zfirst, zskip.
      apply GzCompRunCPf.Forall_firstn_c, GzCompRunCPf.Forall_firstn_c, GzCompRunCPf.Forall_skipn_c. exact BI. }
    assert (LB : ZIface.zlength bs1 <= gz_avail_in g).
    { unfold bs1, zfirst, ZIface.zlength. rewrite length_firstn. pose proof (GzCompRunCPf.wok_avail_nn g W). lia. }
    unfold write0.
    eapply GzCompRunNoWf.bind00_nowf with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 0 <= fst rg <= ZIface.zlength bs1)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply GzCompRunNoWf.bind00_nowf with (R1 := fun _ kept => kept = own); [apply GzCompRunNoWf.gz_runL_set_errno_nowf; reflexivity|].
      intros [] kept ->.
      eapply GzCompRunNoWf.bind00_nowf with (R1 := fun r kept => kept = own /\ (r = -1 \/ 0 <= r <= ZIface.zlength bs1)).
      * apply GzCompRunNoWf.gz_runL_write_res_nowf; [exact BS | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1.
      pose proof (GzCompRunCPf.dl_again 0 g (or_introl eq_refl) WW) as DA.
      destruct (r <? 0) eqn:RN.
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact DA].
      * apply Z.ltb_ge in RN.
        assert (R0 : 0 <= r <= gz_avail_in g) by lia.
        unfold in_adv. change (gz_next_in (gz_set_again 0 g)) with (gz_next_in g). rewrite ENI. cbv beta iota zeta.
        set (g2 := gz_set_avail_in (gz_avail_in (gz_set_again 0 g) - r) (gz_set_next_in (ptr_add (GpBuf q) r) (gz_set_again 0 g))).
        pose proof (proj1 DA) as (WA & XA').
        assert (D2 : GzCompRunCPf.dl_rel (gz_set_again 0 g) g2).
        { split; [split|].
          - apply (GzCompRunCPf.wok_frame (gz_set_again 0 g)); try reflexivity.
            + intros q' _ H; exact H.
            + left; reflexivity.
            + exact R.
            + exact F.
            + intros _. change (GzCompRunCPf.in_okv (ptr_add (GpBuf q) r) (gz_avail_in g - r) (gz_want g) (2 * gz_want g)).
              apply GzCompRunCPf.in_okv_adv;
                [right; exists q; split; [reflexivity|]; split; [exact Q0|]; split; [exact AP | exact QA] | lia | lia | lia].
            + intros E. exfalso. exact (NZ E).
            + exact WA.
          - apply (GzCompRunCPf.wokx_frame (gz_set_again 0 g)); try reflexivity. exact XA'.
          - split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|].
            split; [change (0 <= gz_avail_in g - r <= gz_avail_in g); lia|].
            split; [intros E; exfalso; exact (A0 E)|]. split; [exact (fun H => H)|]. split; reflexivity. }
        eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply (IH g2 own (proj1 D2))].
        intros a k (E1 & E2 & D3). split; [exact E1|]. split; [exact E2|]. exact (GzCompRunCPf.dl_trans _ _ _ (GzCompRunCPf.dl_trans _ _ _ DA D2) D3).
Qed.

 
Lemma gzerr_runL_nowf : forall g0 g err s own, GzCompRunCPf.dl_rel g0 g -> Permutation (gz_blks g0) own -> (length s <= 40)%nat ->
  gz_s32 err ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err (Some s)) own
    (fun g1 kept => GzCompRunCPf.wokBw g1 /\ Permutation (gz_blks g1) kept /\ GzCompRunCPf.cr g0 g1
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 g err s own (WW & BL & C0) P LS SE.
  assert (P' : Permutation (gz_blks g) own) by (rewrite BL; exact P).
  eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply GzCompRunNoWf.gz_error_runL_nowf].
  - intros g1 kept (P1 & alloc & E1). subst g1.
    pose proof (GzCompRunCPf.gz_error_m_wokw6 g err (Some s) alloc WW) as W1.
    pose proof (GzCompRunCPf.gz_error_m_err g err (Some s) alloc) as EE.
    destruct (GzErrorRun.gz_error_m_errmsg g err (Some s) alloc) as (e & m & EQ & _ & _).
    rewrite EQ in W1, P1, EE |- *.
    assert (Se : gz_s32 e)
      by (change (gz_err (gz_set_errmsg e m g)) with e in EE; destruct EE as [-> | ->]; [exact SE | exact GzCompRunCPf.s32_mem]).
    split; [exact W1|]. split; [exact P1|].
    split.
    { eapply GzCompRunCPf.cr_trans; [exact C0|]. pose proof (GzCompRunCPf.wok_avail_nn g (proj1 WW)) as A.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [change (0 <= gz_avail_in g <= gz_avail_in g); lia|].
      split; [intros _; reflexivity|]. split; [intros _; exact Se|]. split; reflexivity. }
    rewrite <- (Permutation_length P1), <- (Permutation_length P'). pose proof (GzCompRunCPf.len_errmsg g e m). lia.
  - exact (proj1 (proj2 WW)).
  - exact P'.
  - intros s' E b. injection E as <-. apply GzCompRunCPf.msg_req_ok; [exact (proj2 (proj2 (proj2 WW))) | exact LS].
Qed.

 
Lemma werr_runL_nowf : forall g0 g own, GzCompRunCPf.dl_rel g0 g -> Permutation (gz_blks g0) own ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) own
    (fun g1 kept => GzCompRunCPf.wokBw g1 /\ Permutation (gz_blks g1) kept /\ GzCompRunCPf.cr g0 g1
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 g own D P. unfold werr.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 1 1) with (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply GzCompRunNoWf.gz_runL_errno_nowf; intros; reflexivity |].
  intros e kept ->. apply gzerr_runL_nowf; [apply GzCompRunCPf.dl_if_again; exact D | exact P | apply GzCompRunCPf.strerror_len | s32_const].
Qed.

 
Lemma ret_err_nowf : forall g0 own (ext : list Z) g1 kept,
  GzCompRunCPf.wokBw g1 /\ Permutation (gz_blks g1) kept /\ GzCompRunCPf.cr g0 g1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1 ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun _ => ZIface.sret (-1, g1, ext)) kept (GzCompRunCPf.err_rel g0 own ext).
Proof.
  intros g0 own ext g1 kept (W & P & C & L). apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GzCompRunCPf.err_rel. cbn [fst snd].
  split; [exact W|]. split; [exact P|]. split; [exact C|]. split; [reflexivity|]. split; [reflexivity | exact L].
Qed.

 
Lemma err_ret_runL_nowf : forall g0 g err s own (ext : list Z), GzCompRunCPf.dl_rel g0 g -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err (Some s)) (fun g1 => ZIface.sret (-1, g1, ext))) own
    (GzCompRunCPf.err_rel g0 own ext).
Proof.
  intros g0 g err s own ext D P LS SE.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0); [lia | lia | lia | apply (gzerr_runL_nowf g0 g err s own D P LS SE) |].
  intros g1 kept H. apply ret_err_nowf. exact H.
Qed.

 
Lemma tail_runLd_nowf : forall g flush own, GzCompRunCPf.wokBw g -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf GzCompRunCPf.ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) own (GzCompRunCPf.rc_rel g own).
Proof.
  intros g flush own WW FL P. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH)).
  { apply GzCompRunNoWf.runLd_ret_nowf; [apply GzCompRunCPf.ntk_nn | lia |].
    split; [exact WW|]. split; [exact P|]. split; [exact (proj2 (proj2 (GzCompRunCPf.dl_refl g WW)))|]. split; [reflexivity|].
    left. split; reflexivity. }
  cbv zeta.
  assert (D0 : GzCompRunCPf.dl_rel g (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g))).
  { destruct (gz_reset g =? 0); [apply GzCompRunCPf.dl_refl; exact WW|].
    pose proof (GzCompRunCPf.rs_keep g WW) as R1. exact (GzCompRunCPf.dl_trans _ _ _ R1 (GzCompRunCPf.dl_reset 0 _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  eapply (GzCompRunNoWf.runLd_bind_gen_nowf (fun _ => 0) 0 (fun _ b => GzCompRunCPf.ntk b) (fun _ => 1) (fun _ => 0) GzCompRunCPf.ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply GzCompRunNoWf.gz_runLd_of_runL_nowf; apply dloop_runL_nowf; [exact (proj1 D0) | exact FL] |].
  intros [[co g1] ext1] kept (-> & E1 & D1). cbn [snd fst] in E1, D1. subst ext1.
  split; [cbv beta; lia|].
  pose proof (GzCompRunCPf.dl_trans _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply GzCompRunNoWf.runLd_ret_nowf; [apply GzCompRunCPf.ntk_nn | lia |].
    assert (D3 : GzCompRunCPf.dl_rel g (if flush =? ZW_FINISH then gz_set_reset 1 g1 else g1)).
    { destruct (flush =? ZW_FINISH); [exact (GzCompRunCPf.dl_trans _ _ _ D2 (GzCompRunCPf.dl_reset 1 g1 (or_intror eq_refl) (proj1 D2))) | exact D2]. }
    destruct D3 as (W3 & B3 & C3). cbn [fst snd].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [reflexivity|]. left; split; reflexivity.
  - eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzCompRunNoWf.gz_runLd_of_runL_nowf.
         eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply GzCompRunNoWf.gz_runL_errno_nowf; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (err_ret_runL_nowf g); [apply GzCompRunCPf.dl_if_fin, GzCompRunCPf.dl_if_again; exact D2 | exact P | apply GzCompRunCPf.strerror_len
                                 | s32_const]. }
    intros r k' H. apply GzCompRunCPf.err_to_rc. exact H.
  - eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzCompRunNoWf.gz_runLd_of_runL_nowf.
         apply (err_ret_runL_nowf g); [exact D2 | exact P | exact GzCompRunCPf.msg_corrupt_len | s32_const]. }
    intros r k' H. apply GzCompRunCPf.err_to_rc. exact H.
Qed.

 
Lemma comp_k_runLd_nowf : forall g flush own, GzCompRunCPf.wokBw g -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf GzCompRunCPf.ntk 1 ZHooksD.G0
    (fun hk => GzCompRunCPf.comp_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m [] flush (0, g)) own (GzCompRunCPf.rc_rel g own).
Proof.
  intros g flush own WW FL P. unfold GzCompRunCPf.comp_k. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (negb (gz_direct g =? 0)) eqn:DN.
  - eapply (GzCompRunNoWf.runLd_bind_gen_nowf (fun _ => 0) 0 (fun _ b => GzCompRunCPf.ntk b) (fun _ => 1) (fun _ => 0) GzCompRunCPf.ntk 1);
      [intros; cbv beta; lia | lia | intros; cbv beta; lia
      | apply GzCompRunNoWf.gz_runLd_of_runL_nowf; apply wr_direct_runL_nowf; exact WW |].
    intros [[ok g1] ext1] kept (-> & E1 & D1). cbn [fst snd] in E1, D1. subst ext1. split; [cbv beta; lia|].
    cbv beta iota. destruct ok.
    + apply GzCompRunNoWf.runLd_ret_nowf; [apply GzCompRunCPf.ntk_nn | lia |]. destruct D1 as (W1 & B1 & C1). cbn [fst snd].
      split; [exact W1|]. split; [rewrite B1; exact P|]. split; [exact C1|]. split; [reflexivity|]. left; split; reflexivity.
    + eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | | ].
      2: { apply GzCompRunNoWf.gz_runLd_of_runL_nowf.
           eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0); [lia | lia | lia | apply (werr_runL_nowf g g1 own D1 P) |].
           intros g2 kept2 H. apply ret_err_nowf. exact H. }
      intros r k' H. apply GzCompRunCPf.err_to_rc. exact H.
  - destruct (gz_finish g =? 0).
    + apply tail_runLd_nowf; assumption.
    + cbv zeta.
      pose proof (GzCompRunCPf.dl_finish 0 g (or_introl eq_refl) WW) as (WF & BF & CF).
      assert (PF : Permutation (gz_blks (gz_set_finish 0 g)) own) by (rewrite BF; exact P).
      destruct ((gz_avail_in (gz_set_finish 0 g) =? 0) && (flush =? ZW_FINISH)).
      * eapply GzCompRunNoWf.runLd_weaken_rel_nowf; [apply Z.le_refl | | apply tail_runLd_nowf; [exact WF | exact FL | exact PF]].
        intros r k' H. split; [lia | exact (GzCompRunCPf.rc_shift _ _ _ _ _ CF H)].
      * set (gf := gz_set_finish 0 g) in *.
        pose proof (proj1 WF) as WokF. destruct (GzCompRunCPf.wok_in gf WokF) as (I1 & I0).
        pose proof (GzCompRunCPf.wok_avail_nn gf WokF) as AF.
        assert (DA : GzCompRunCPf.dl_rel gf (gz_set_avail_in 0 gf)).
        { pose proof WokF as (_ & Wa & _ & _ & _ & A1 & R1' & F1 & _ & ZNF).
          split; [split|].
          - apply (GzCompRunCPf.wok_frame gf); try reflexivity.
            + intros q _ H; exact H.
            + exact A1.
            + exact R1'.
            + exact F1.
            + intros NZ. change (GzCompRunCPf.in_okv (gz_next_in gf) 0 (gz_want gf) (2 * gz_want gf)).
              destruct (ZNF NZ) as (SZF & _).
              destruct (I1 NZ) as [(_ & H)|(q & E & Q0 & _ & QA)]; [left; split; [reflexivity | exact H]|].
              left. split; [reflexivity|]. exists q. split; [exact E | lia].
            + exact WokF.
          - apply (GzCompRunCPf.wokx_frame gf); try reflexivity. exact (proj2 WF).
          - split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|].
            split; [change (0 <= 0 <= gz_avail_in gf); lia|]. split; [intros _; reflexivity|].
            split; [exact (fun H => H)|]. split; reflexivity. }
        eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunCPf.ntk 1 (fun a b => GzCompRunCPf.ntk b - GzCompRunCPf.ntk a) (fun a => if fst (fst a) =? -1 then 0 else 1)
                  (fun a => if fst (fst a) =? -1 then 1 else 0) GzCompRunCPf.ntk 1);
          [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst (fst a) =? -1); lia
          | apply tail_runLd_nowf; [exact (proj1 DA) | unfold ZW_FINISH; lia | rewrite (proj1 (proj2 DA)); exact PF] |].
        intros [[r1 g1] ext1] kept (W1 & P1 & C1 & E1 & RR). cbn [fst snd] in W1, P1, C1, E1, RR. subst ext1.
        assert (WR : GzCompRunCPf.wokBw (gz_set_avail_in (gz_avail_in gf) g1) /\ GzCompRunCPf.cr gf (gz_set_avail_in (gz_avail_in gf) g1)).
        { destruct C1 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
          pose proof W1 as (Wk1 & Wx1). pose proof Wk1 as (_ & _ & _ & _ & _ & A1 & R1' & F1 & _).
          split; [split|].
          - apply (GzCompRunCPf.wok_frame g1); try reflexivity.
            + intros q _ H; exact H.
            + exact A1.
            + exact R1'.
            + exact F1.
            + intros NZ. change (GzCompRunCPf.in_okv (gz_next_in g1) (gz_avail_in gf) (gz_want g1) (2 * gz_want g1)).
              change (gz_size g1 <> 0) in NZ. rewrite Ez in NZ.
              rewrite (Nx eq_refl), Ew. apply I1. exact NZ.
            + intros E0. change (gz_size g1 = 0) in E0. rewrite Ez in E0. exact (I0 E0).
            + exact Wk1.
          - apply (GzCompRunCPf.wokx_frame g1); try reflexivity. exact Wx1.
          - split; [exact Es|]. split; [exact Ez|]. split; [exact Ew|]. split; [exact Ei|]. split; [exact Ek|].
            split; [exact Ed|].
            split; [change (0 <= gz_avail_in gf <= gz_avail_in gf); lia|].
            split; [intros _; exact (Nx eq_refl)|]. split; [exact Er|]. split; [exact Ep | exact Eh]. }
        destruct WR as (WR & CR).
        destruct RR as [(R0 & ->)|(R0 & L1)]; subst r1.
        -- split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
           cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
           eapply GzCompRunNoWf.runLd_weaken_rel_nowf; [apply Z.le_refl | | apply tail_runLd_nowf; [exact WR | exact FL | exact P1]].
           intros r k' H. split.
           ++ assert (N0 : GzCompRunCPf.ntk ((0, g1), []) = 0) by reflexivity. rewrite N0. lia.
           ++ exact (GzCompRunCPf.rc_shift _ _ _ _ _ (GzCompRunCPf.cr_trans _ _ _ CF CR) H).
        -- split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
           cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
           apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunCPf.ntk; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
           split; [exact WR|]. split; [exact P1|]. split; [exact (GzCompRunCPf.cr_trans _ _ _ CF CR)|]. split; [reflexivity|].
           right. split; [reflexivity | exact L1].
Qed.

 
Lemma comp_x_nz_nowf : forall g flush own, GzCompRunCPf.wokBw g -> 0 <= flush <= 5 -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf GzCompRunCPf.ntk 1 ZHooksD.G0
    (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) own (GzCompRunCPf.rc_rel g own).
Proof.
  intros g flush own WW FL NZ P.
  assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
  unfold gz_comp_x. rewrite E.
  exact (comp_k_runLd_nowf g flush own WW FL P).
Qed.

 
Definition gz_comp_run_bufs_c_stmt_nowf : Prop :=
  forall g ext flush, GzWriteRun.gz_wokwc g -> 0 <= flush <= 5 -> gz_size g <> 0 ->
    (forall a, gz_next_in g = GpAt a -> 0 <= gz_avail_in g < 2 ^ 31 /\ gz_avail_in g <= zlen ext /\ byte_list ext) ->
    ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
    GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0
      (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) (gz_blks g)
      (fun r kept => GzWriteRun.wrelc g (fst r) kept /\ (GzWriteRun.gz_wokw g -> GzWriteRun.wrel g (fst r) kept)
                     /\ gz_avail_in (snd (fst r)) <= gz_avail_in g
                     /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 -> exists q1, gz_next_in (snd (fst r)) = GpBuf q1)
                     /\ gz_size (snd (fst r)) = gz_size g
                     /\ (gz_pos (snd (fst r)) = gz_pos g /\ gz_skip (snd (fst r)) = gz_skip g
                         /\ gz_have (snd (fst r)) = gz_have g)).

 
Lemma runL_conj_imp_nowf : forall {A} n j garb (m : GH -> SMG A) own (R1 R2 : A -> list N -> Prop) (P : Prop),
  GzRunNoWf.gz_runL_nowf n j garb m own R1 -> (P -> GzRunNoWf.gz_runL_nowf n j garb m own R2) ->
  GzRunNoWf.gz_runL_nowf n j garb m own (fun a k => R1 a k /\ (P -> R2 a k)).
Proof.
  intros A n j garb m own R1 R2 P H1 H2 gh.
  destruct (H1 gh) as (a & gh' & es & E & L & S & C & EV & T & K & Q & PK & HR).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact PK|]. split; [exact HR|]. intros HP.
  destruct (H2 HP gh) as (a2 & gh2 & es2 & E2 & L2 & _ & _ & _ & _ & _ & _ & _ & HR2).
  rewrite E in E2. injection E2 as Ea Eg. subst a2 gh2.
  rewrite L in L2. apply app_inv_tail in L2. apply (f_equal (@rev _)) in L2. rewrite !rev_involutive in L2. subst es2.
  exact HR2.
Qed.

 
Theorem gz_comp_run_bufs_c_nowf : gz_comp_run_bufs_c_stmt_nowf.
Proof.
  intros g ext flush (WC & WX) FL NZ HA HE.
  destruct (gz_next_in g) as [q|a] eqn:EN.
  - 
    assert (E0 : ext = []) by (apply HE; left; intros a E; first [discriminate E | rewrite EN in E; discriminate E]).
    subst ext.
    assert (WB : GzCompRunCPf.wokBw g).
    { split; [apply GzCompRunCPf.wokB_of_wokc; [exact WC | intros a E; first [discriminate E | rewrite EN in E; discriminate E]]
             | exact WX]. }
    eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | |
      apply (runL_conj_imp_nowf 1 1 ZHooksD.G0 _ (gz_blks g)
               (fun r kept => GzCompRunCPf.rc_rel g (gz_blks g) r kept)
               (fun r kept => GzCompRunPf.rc_rel g (gz_blks g) r kept) (GzWriteRun.gz_wokw g))].
    + intros r kept ((W & P & C & _ & _) & HS). destruct W as (Wb & Wx).
      pose proof C as (Cs & Cz & _ & _ & Ck & _ & (Ca0 & Ca) & _ & _ & Cp & Ch).
      split; [| split; [| split; [exact Ca | split; [| split; [exact Cz | split; [exact Cp | split; [exact Ck | exact Ch]]]]]]].
      * unfold GzWriteRun.wrelc. split; [split; [exact (GzCompRunCPf.wokc_of_wokB _ Wb) | exact Wx]|].
        split; [exact P|]. split; [exact Cs | exact (GzCompRunCPf.cr_s32 _ _ C)].
      * intros WW. destruct (HS WW) as (W2 & P2 & C2 & _ & _). unfold GzWriteRun.wrel.
        split; [exact W2|]. split; [exact P2|]. split; [exact (proj1 C2) | exact (GzCompRunPf.cr_s32 _ _ C2)].
      * intros q1 _ _. apply GzCompRunCPf.wokB_buf; [exact Wb | rewrite Cz; exact NZ].
    + apply (GzCompRunNoWf.gz_runL_of_runLd_nowf GzCompRunCPf.ntk 1 1); [intros r; pose proof (GzCompRunCPf.ntk_le1 r); lia|].
      apply comp_x_nz_nowf; [exact WB | exact FL | exact NZ | apply Permutation_refl].
    + intros WW. apply (GzCompRunNoWf.gz_runL_of_runLd_nowf GzCompRunPf.ntk 1 1); [intros r; pose proof (GzCompRunPf.ntk_le1 r); lia|].
      apply GzCompRunNoWf.comp_x_nz_nowf; [exact WW | exact FL | exact NZ | apply Permutation_refl].
  - 
    assert (DW : GD.dwok g ext).
    { split; [exact (GzCompRunCPf.wokr_of_wokc g WC)|]. split; [exact WX|]. split; [exists a; exact EN|].
      destruct (HA a ltac:(first [exact (eq_refl (GpAt a)) | exact EN])) as (A0 & AL & BX). split; [exact A0|]. split; [exact AL | exact BX]. }
    eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | |
      apply (GzCompRunNoWf.gz_runL_of_runLd_nowf GzCompRunPf.ntk 1 1); [intros r; pose proof (GzCompRunPf.ntk_le1 r); lia|];
      apply GzWriteRunNoWf.comp_x_d_nowf; [exact DW | exact FL | exact NZ | apply Permutation_refl]].
    intros r kept (W & P & C & _ & _). pose proof W as (Wr & Wx & (a1 & E1) & _).
    pose proof C as (Cs & Cz & _ & _ & Ck & _ & (Ca0 & Ca) & Cn & _ & Cp & Ch).
    assert (NZ1 : gz_size (snd (fst r)) <> 0) by (rewrite Cz; exact NZ).
    split; [| split; [| split; [exact Ca | split; [| split; [exact Cz | split; [exact Cp | split; [exact Ck | exact Ch]]]]]]].
    + unfold GzWriteRun.wrelc. split; [split; [exact (GzCompRunCPf.wokc_of_wokr_at _ Wr NZ1 (ex_intro _ a1 E1)) | exact Wx]|].
      split; [exact P|]. split; [exact Cs | exact (GzCompRunPf.cr_s32 _ _ C)].
    + intros (WW & WX0). unfold GzWriteRun.wrel.
      pose proof WW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (_ & _ & HP & _).
      try rewrite EN in HP.
      assert (AZ : gz_avail_in g = 0 /\ a = 0).
      { destruct HP as [(A0 & [Ea|(q & Eq & _)])|(q & Eq & _)]; [injection Ea as ->; split; [exact A0 | reflexivity]
        | discriminate Eq | discriminate Eq]. }
      destruct AZ as (A0 & ->).
      assert (A1 : gz_avail_in (snd (fst r)) = 0) by lia.
      assert (N1 : gz_next_in (snd (fst r)) = GpAt 0) by (rewrite (Cn A0); exact EN).
      split; [split; [exact (GzCompRunCPf.wok_of_wokr_at0 _ Wr A1 N1) | exact Wx]|].
      split; [exact P|]. split; [exact Cs | exact (GzCompRunPf.cr_s32 _ _ C)].
    + intros q1 E _. first [discriminate E | rewrite EN in E; discriminate E].
Qed.

 
Lemma vw_error_runL_nowf : forall garb g err msg own,
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  Permutation (gz_blks g) own ->
  (forall s, msg = Some s -> forall b,
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))) ->
  GzRunNoWf.gz_runL_nowf 1 1 garb (fun hk => GzErrorS.gz_error_h hk g err msg) own
    (fun g1 kept => Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc).
Proof.
  intros garb g err msg own HA P RQ. unfold GzErrorS.gz_error_h.
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 1) (0 + 1) 1 1); [lia | lia | intros a k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 1 1) with (R1 := fun _ kept => Permutation (VWE.gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (VWE.gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [VWE.msgblk app] in PM. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [VWE.msgblk app] in PM.
        assert (P2 : Permutation own (b :: VWE.gz_blks_nomsg g)) by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunNoWf.gz_runL_free_nowf.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (VWF.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3. rewrite N.eqb_refl in P3.
           apply Permutation_sym. exact P3.
  - intros [] kept PK. destruct msg as [s|].
    + destruct (err =? Z_MEM_ERROR) eqn:EE.
      * eapply (GzRunNoWf.gz_runL_weaken_nowf 0 0 1 1); [lia | lia | intros a k H; exact H |].
        apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split.
        -- cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply VWE.blks_errmsg | exact PK].
        -- exists None. cbn [gz_error_m]. rewrite EE. reflexivity.
      * eapply (GzRunNoWf.gz_runL_weaken_nowf (1 + 0) (1 + 0) 1 1); [lia | lia | intros a k H; exact H |].
        apply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0) with
          (R1 := fun r kept' => match r with None => kept' = kept
                               | Some (b, _) => kept' = kept ++ [b] end); [lia | |].
        -- apply GzCompRunNoWf.gz_runL_malloc_nowf; [exact (RQ s eq_refl) | reflexivity | intros t; reflexivity].
        -- intros r kept' E. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. cbn [option_map].
           destruct r as [[b f]|]; subst kept'.
           ++ split.
              ** cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply VWE.blks_errmsg|]. cbn [VWE.msgblk app].
                 eapply perm_trans; [apply Permutation_cons_append | apply Permutation_app_tail; exact PK].
              ** exists (Some b). reflexivity.
           ++ split.
              ** cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply VWE.blks_errmsg | exact PK].
              ** exists None. reflexivity.
    + eapply (GzRunNoWf.gz_runL_weaken_nowf 0 0 1 1); [lia | lia | intros a k H; exact H |].
      apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split.
      * cbn [gz_error_m]. eapply perm_trans; [apply VWE.blks_errmsg | exact PK].
      * exists None. reflexivity.
Qed.

 
Lemma vw_stall_runL_nowf : forall g, (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) -> GzPathS.gz_path_ok g ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => gzv_stall hk g) (gz_blks g)
    (fun p kept => Permutation (gz_blks (snd p)) kept /\ (VWW.gz_wokw g -> VWW.gz_wokw (snd p))
                   /\ gz_self (snd p) = gz_self g /\ gz_s32 (gz_err (snd p))
                   /\ (gz_pos (snd p) = gz_pos g /\ gz_skip (snd p) = gz_skip g /\ gz_have (snd p) = gz_have g)).
Proof.
  intros g HA HP. unfold gzv_stall.
  eapply (GzRunNoWf.gz_runL_weaken_nowf (1 + 0) (1 + 0) 1 1); [lia | lia | intros p k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0) with
    (R1 := fun g1 kept => Permutation (gz_blks g1) kept
                          /\ exists alloc, g1 = gz_error_m g Z_BUF_ERROR (Some STALL_MSG) alloc); [lia | |].
  - apply vw_error_runL_nowf; [exact HA | apply Permutation_refl |].
    intros s E b. injection E as <-.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT, gz_msg_size,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX.
    unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HP.
    change (Z.of_nat (length STALL_MSG)) with 25. lia.
  - intros g1 kept (P1 & alloc & ->). apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. cbn [snd].
    split; [exact P1 |]. split; [apply GzVprintfRunW6.vw_error_m_wokw |]. split; [apply GzVprintfRunW6.vw_error_m_self |].
    split; [| exact (GzVprintfRunW6.vw_error_m_psh g Z_BUF_ERROR (Some STALL_MSG) alloc)].
    destruct (GzVprintfRunW6.vw_error_m_err g Z_BUF_ERROR (Some STALL_MSG) alloc) as [-> | ->]; unfold Z_BUF_ERROR, Z_MEM_ERROR; vw_s32_const.
Qed.

Section VacRunNoWf.
 
  Hypothesis CB : forall g ext flush, VWW.gz_wokwc g -> 0 <= flush <= 5 -> gz_size g <> 0 ->
    (forall a, gz_next_in g = GpAt a ->
       0 <= gz_avail_in g < 2 ^ 31 /\ gz_avail_in g <= GzWrite_m.zlen ext /\ GzWrite_m.byte_list ext) ->
    ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
    GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0
      (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) (gz_blks g)
      (fun r kept => VWW.wrelc g (fst r) kept /\ (VWW.gz_wokw g -> VWW.wrel g (fst r) kept)
                     /\ gz_avail_in (snd (fst r)) <= gz_avail_in g
                     /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 -> exists q1, gz_next_in (snd (fst r)) = GpBuf q1)
                     /\ gz_size (snd (fst r)) = gz_size g
                     /\ (gz_pos (snd (fst r)) = gz_pos g /\ gz_skip (snd (fst r)) = gz_skip g
                         /\ gz_have (snd (fst r)) = gz_have g)).

 
  Lemma vw_vacate_runL_nowf : forall g, VWW.gz_wokwc g -> gz_size g <> 0 ->
    (forall a, gz_next_in g = GpAt a -> a = 0 /\ gz_avail_in g = 0) ->
    GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => vacate_x hk g) (gz_blks g) (GzVprintfRunW6.vw_post g).
  Proof using CB.
    intros g W S0 NUL. unfold vacate_x.
    destruct (gz_next_in g) as [q | a] eqn:HNX; cbv beta iota.
    - destruct (Z.leb_spec (q + gz_avail_in g) (gz_size g)) as [ROOM | NOROOM]; cbv beta iota.
      + apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GzVprintfRunW6.vw_post. cbn [fst snd].
        split; [apply Permutation_refl |]. split; [exact W |]. split; [reflexivity |]. split; [lia |].
        split; [left; reflexivity |].
        split; [| split; [intros H; discriminate H | split; [reflexivity | split; [intros H; exact H | split; [reflexivity | split; reflexivity]]]]].
        intros _. split.
        * intros a' E. exfalso. congruence.
        * intros q' E _. assert (q' = q) by congruence. subst q'. exact ROOM.
      + eapply (GzRunNoWf.gz_runL_weaken_nowf (1 + 0) (1 + 0) 1 1); [lia | lia | intros p k H; exact H |].
        apply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0) with
          (R1 := fun r kept => VWW.wrelc g (fst r) kept /\ (VWW.gz_wokw g -> VWW.wrel g (fst r) kept)
                               /\ gz_avail_in (snd (fst r)) <= gz_avail_in g
                               /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 ->
                                     exists q1, gz_next_in (snd (fst r)) = GpBuf q1)
                               /\ gz_size (snd (fst r)) = gz_size g
                               /\ (gz_pos (snd (fst r)) = gz_pos g /\ gz_skip (snd (fst r)) = gz_skip g
                                   /\ gz_have (snd (fst r)) = gz_have g)); [lia | |].
        { apply CB; [exact W | lia | exact S0 | |].
          - intros a' E. exfalso. congruence.
          - intros _. reflexivity. }
        intros [[r g1] e] kept (WRC & _ & HAV & HGP & HSZ & HPSH). cbn [fst snd] in WRC, HAV, HGP, HSZ, HPSH.
        destruct WRC as (W1 & P1 & S1 & E1c). cbn [fst snd] in W1, P1, S1, E1c.
        destruct (HGP q ltac:(first [exact HNX | congruence]) S0) as (q1 & HNX1).
        pose proof W1 as W1c.
        destruct W1c as [[HM1 [Wa [Wb [Wc [Wd [We [Wf [Wg [S01 S11]]]]]]]]] WX1].
        cbv beta iota zeta.
        destruct (Z.eqb_spec (gz_avail_in g1) 0) as [A1 | A1]; cbv beta iota.
        * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GzVprintfRunW6.vw_post. cbn [fst snd].
          split; [exact P1 |]. split; [exact (GzVprintfRunW6.vw_wokwc_avail0 g1 W1 A1) |]. split; [exact S1 |].
          split; [exact HAV |]. split; [left; reflexivity |].
          split; [| split; [intros H; discriminate H | split; [exact HSZ | split; [exact E1c | exact HPSH]]]].
          intros _. split.
          -- intros a' E. change (gz_next_in (gz_set_next_in (GpBuf 0) g1)) with (GpBuf 0) in E. discriminate E.
          -- intros q' _ Hp. change (gz_avail_in (gz_set_next_in (GpBuf 0) g1)) with (gz_avail_in g1) in Hp. lia.
        * assert (SZ1 : gz_size g1 <> 0) by (intros E; destruct (S01 E) as (_ & _ & _ & AV0); exact (A1 AV0)).
          destruct (S11 SZ1) as (E1 & (b & bs & Hin & Hl & Hb) & E3 & E4 & E5).
          assert (QB : 0 <= q1 /\ q1 + gz_avail_in g1 <= 2 * gz_want g1 /\ 0 < gz_avail_in g1).
          { destruct E3 as [(a' & E) | [(A0 & _) | (q' & E & Q0 & AV & QA)]].
            - exfalso. congruence.
            - exfalso. exact (A1 A0).
            - assert (q' = q1) by congruence. subst q'. lia. }
          destruct QB as (Q10 & QA1 & AP1).
          unfold gzv_inb, gzv_set_inb. rewrite Hin, HNX1. cbv beta iota.
          set (moved := firstn (Z.to_nat (gz_avail_in g1)) (skipn (Z.to_nat q1) bs)).
          set (s' := moved ++ skipn (length moved) bs).
          assert (LM : length moved = Z.to_nat (gz_avail_in g1)).
          { unfold moved. rewrite length_firstn, length_skipn. unfold GzWrite_m.zlen in Hl. lia. }
          assert (LS' : length s' = length bs).
          { unfold s'. rewrite length_app, length_skipn, LM. unfold GzWrite_m.zlen in Hl. lia. }
          assert (BLS' : GzWrite_m.byte_list s').
          { unfold GzWrite_m.byte_list, s', moved. apply Forall_app. split.
            - apply GzVprintfRunW6.vw_forall_firstn. apply GzVprintfRunW6.vw_forall_skipn. exact Hb.
            - apply GzVprintfRunW6.vw_forall_skipn. exact Hb. }
          assert (EB : gz_blks (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1)) = gz_blks g1).
          { unfold gz_blks. cbn [gz_set_next_in gz_set_in]. rewrite Hin. reflexivity. }
          apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GzVprintfRunW6.vw_post. cbn [fst snd].
          split; [rewrite EB; exact P1 |].
          split; [exact (GzVprintfRunW6.vw_wokwc_move g1 b bs q1 s' W1 SZ1 Hin HNX1 ltac:(lia) Q10 QA1 LS' BLS') |].
          split; [exact S1 |]. split; [exact HAV |].
          split; [destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)); [right | left]; reflexivity |].
          split.
          -- destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)) as [L | L]; intros Hv;
               [exfalso; cbv iota in Hv; discriminate Hv |].
             split.
             ++ intros a' E. change (gz_next_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1))) with (GpBuf 0) in E.
                discriminate E.
             ++ intros q' E _. change (gz_next_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1))) with (GpBuf 0) in E.
                injection E as <-.
                change (gz_avail_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1))) with (gz_avail_in g1).
                change (gz_size (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1))) with (gz_size g1). lia.
          -- split.
             ++ destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)) as [L | L]; intros Hv;
                  [| exfalso; cbv iota in Hv; discriminate Hv].
                split; [reflexivity | exact L].
             ++ split; [exact HSZ | split; [exact E1c | exact HPSH]].
    - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GzVprintfRunW6.vw_post. cbn [fst snd].
      destruct (NUL a ltac:(first [exact HNX | reflexivity])) as [Ea A0].
      split; [apply Permutation_refl |]. split; [exact W |]. split; [reflexivity |]. split; [lia |].
      split; [left; reflexivity |].
      split; [| split; [intros H; discriminate H | split; [reflexivity | split; [intros H; exact H | split; [reflexivity | split; reflexivity]]]]].
      intros _. split.
      + intros a' E. split; [congruence | exact A0].
      + intros q' E _. exfalso. congruence.
  Qed.

 
  Lemma vw_tail_runL_nowf : forall g r q,
    VWW.gz_wokwc g -> gz_size g <> 0 -> gz_next_in g = GpBuf q -> 0 <= q -> 0 <= gz_avail_in g -> 0 < r ->
    r < gz_size g -> q + gz_avail_in g <= gz_size g -> q + gz_avail_in g + r <= 2 * gz_want g ->
    GzRunNoWf.gz_runL_nowf 2 2 ZHooksD.G0 (fun hk => gzv_tail hk g r) (gz_blks g)
      (fun p kept => VWW.wrel g p kept /\ gz_skip (snd p) = gz_skip g /\ gz_have (snd p) = gz_have g
                     /\ (gz_pos (snd p) = SysState.s64 (gz_pos g + r) \/ gz_pos (snd p) = SysState.s64 (gz_pos g))).
  Proof using CB.
    intros g r q W S0 HNX Q0 A0 R0 RS QS QA. unfold gzv_tail. cbv zeta.
    assert (W2 : 2 * gz_want g <= 8388640) by (destruct W as [(_ & _ & W2 & _) _]; exact W2).
    assert (M32 : SysState.m32 (gz_avail_in g + r) = gz_avail_in g + r).
    { unfold SysState.m32. apply Z.mod_small. lia. }
    eapply (GzRunNoWf.gz_runL_weaken_nowf (1 + 1) (1 + 1) 2 2); [lia | lia | intros p k H; exact H |].
    apply (GzRunNoWf.gz_runL_bind_nowf 1 1 1 1)
      with (R1 := GzVprintfRunW6.vw_post (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)));
      [lia | |].
    - change (gz_blks g) with
        (gz_blks (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g))).
      apply vw_vacate_runL_nowf.
      + rewrite M32. exact (GzVprintfRunW6.vw_wokwc_setavail g q (gz_avail_in g + r) _ W S0 HNX Q0 ltac:(lia) ltac:(lia)).
      + exact S0.
      + intros a E. exfalso. change (gz_next_in (gz_set_pos (SysState.s64 (gz_pos g + r))
                                     (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g))) with (gz_next_in g) in E.
        congruence.
    - intros [v g2] kept (P2 & W2' & SF2 & AV2 & V01 & V0 & V1 & SZ2 & E2 & PO2 & SK2 & HV2). cbn [fst snd] in *.
      change (gz_pos (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (SysState.s64 (gz_pos g + r)) in PO2.
      change (gz_skip (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_skip g) in SK2.
      change (gz_have (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_have g) in HV2.
      change (gz_self (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_self g) in SF2.
      change (gz_avail_in (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (SysState.m32 (gz_avail_in g + r)) in AV2. rewrite M32 in AV2.
      change (gz_size (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_size g) in SZ2.
      change (gz_err (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_err g) in E2.
      cbv beta iota zeta.
      destruct (Z.eqb_spec v 1) as [Ev | Ev].
      + destruct (V1 Ev) as (NX2 & SL2).
        assert (SZ2' : gz_size g2 <> 0) by lia.
        assert (WS2 : gz_size g2 = gz_want g2) by exact (GzVprintfRunW6.vw_wokwc_size g2 W2' SZ2').
        assert (AV3 : SysState.m32 (gz_avail_in g2 - r) = gz_avail_in g2 - r).
        { unfold SysState.m32. apply Z.mod_small. lia. }
        assert (WW3 : VWW.gz_wokw (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2))).
        { apply GzVprintfRunW6.vw_wokwc_strict.
          - rewrite AV3. exact (GzVprintfRunW6.vw_wokwc_setavail g2 0 (gz_avail_in g2 - r) _ W2' SZ2' NX2 ltac:(lia) ltac:(lia) ltac:(lia)).
          - intros _. split.
            + intros a E. exfalso.
              change (gz_next_in (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)))
                with (gz_next_in g2) in E. congruence.
            + intros q' E _.
              change (gz_next_in (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)))
                with (gz_next_in g2) in E. rewrite NX2 in E. injection E as <-.
              change (gz_avail_in (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)))
                with (SysState.m32 (gz_avail_in g2 - r)).
              change (gz_size (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)))
                with (gz_size g2).
              rewrite AV3. lia. }
        set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)) in *.
        assert (BL3 : gz_blks g3 = gz_blks g2) by reflexivity.
        assert (SF3 : gz_self g3 = gz_self g2) by reflexivity.
        assert (ER3 : gz_err g3 = gz_err g2) by reflexivity.
        assert (PO3 : gz_pos g3 = SysState.s64 (gz_pos g)).
        { change (gz_pos g3) with (SysState.s64 (gz_pos g2 - r)). rewrite PO2. apply GzVprintfRunW6.vw_s64_undo. }
        assert (SK3 : gz_skip g3 = gz_skip g) by exact SK2.
        assert (HV3 : gz_have g3 = gz_have g) by exact HV2.
        destruct (negb (gz_again g3 =? 0)).
        * rewrite <- BL3 in P2.
          apply (GzRunNoWf.gz_runL_perm_nowf 1 1 ZHooksD.G0 _ (gz_blks g3) kept); [exact P2 | |].
          { intros a k k' Pk ((Hw & Hp & Hs & He) & X). split; [| exact X].
            split; [exact Hw|]. split; [eapply perm_trans; [exact Hp | exact Pk]|].
            split; [exact Hs | exact He]. }
          eapply (GzRunNoWf.gz_runL_weaken_nowf 1 1 1 1); [lia | lia | | apply vw_stall_runL_nowf].
          -- intros p k (Hp & Hw & Hs & He & PO & SK & HV).
             split; [| split; [rewrite SK; exact SK3 | split; [rewrite HV; exact HV3 | right; rewrite PO; exact PO3]]].
             unfold VWW.wrel. split; [exact (Hw WW3)|]. split; [exact Hp|].
             split; [rewrite Hs, SF3, SF2; reflexivity | intros _; exact He].
          -- destruct WW3 as (_ & HX & _). exact HX.
          -- destruct WW3 as (_ & _ & _ & HPO). exact HPO.
        * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold VWW.wrel. cbn [snd].
          split; [| split; [exact SK3 | split; [exact HV3 | right; exact PO3]]].
          split; [exact WW3|]. split; [rewrite BL3; exact P2|]. split; [rewrite SF3, SF2; reflexivity|].
          intros Hs. rewrite ER3. exact (E2 Hs).
      + assert (V0' : v = 0) by (destruct V01 as [H | H]; [exact H | exfalso; exact (Ev H)]).
        destruct (V0 V0') as (NUL2 & BND2).
        assert (WW2 : VWW.gz_wokw g2) by (apply GzVprintfRunW6.vw_wokwc_strict; [exact W2' | intros _; split; [exact NUL2 | exact BND2]]).
        destruct (negb (gz_err g2 =? Z_OK) && (gz_again g2 =? 0));
          (apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]); unfold VWW.wrel; cbn [snd];
          (split; [split; [exact WW2 | split; [exact P2 | split; [rewrite SF2; reflexivity | intros Hs; exact (E2 Hs)]]]
                  | split; [exact SK2 | split; [exact HV2 | left; exact PO2]]]).
  Qed.

End VacRunNoWf.

 
Definition gzprintf_run_stmt_nowf : Prop :=
  forall (g : GzStateS.gzst) (fmt : N) (a : Z) (str : list Z) (wc : Z),
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) -> GzWrite_m.byte_list str ->
    GzRunNoWf.gz_runS_nowf 16 16 ZHooksD.G0
      (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt a str wc)) (GzStateS.gz_blks g)
      (fun r kept => (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> r = (GzPrintf_m.Z_STREAM_ERROR, g) /\ Permutation (GzStateS.gz_blks g) kept)).

 
Lemma pr_last_nowf : forall g g5 out r kept q,
  VWW.gz_wokwc g5 -> gz_size g5 <> 0 -> gz_next_in g5 = GpBuf q -> 0 <= q -> 0 <= gz_avail_in g5 ->
  q + gz_avail_in g5 <= gz_size g5 ->
  Permutation (gz_blks g5) kept -> gz_self g5 = gz_self g -> gz_s32 (gz_err g5) -> gz_have g5 = gz_have g ->
  WM.byte_list out ->
  GzRunNoWf.gz_runL_nowf 2 2 ZHooksD.G0 (fun hk =>
    let off := GPM.gzv_off (gz_next_in g5) + gz_avail_in g5 in
    let n := gz_size g5 in
    let bs1 := GPM.gzv_splice (GPM.gzv_inb g5) (off + n - 1) [0] in
    let k := Z.min r (n - 1) in
    let bs2 := GPM.gzv_splice bs1 off (firstn (Z.to_nat k) out ++ [0]) in
    let g6 := GPM.gzv_set_inb bs2 g5 in
    if (r =? 0) || (r <? 0) || (n <=? r) || negb (nth (Z.to_nat (off + n - 1)) bs2 0 =? 0)
    then ZIface.sret (0, g6) else GPM.gzv_tail hk g6 r) kept (GzPrintfRunPf.pr_wpost g).
Proof.
  intros g g5 out r kept q W5 NZ NX Q0 A0 QA P5 SF5 ES5 HV5 BO.
  pose proof W5 as [[_ [_ [_ [_ [_ [_ [_ [_ [_ S1]]]]]]]]] _].
  destruct (S1 NZ) as (_ & (b & bs & Hin & Hl & Hb) & _ & _ & _).
  pose proof (VW6.vw_wokwc_size g5 W5 NZ) as WS.
  cbv zeta. unfold GPM.gzv_inb, GPM.gzv_set_inb. rewrite Hin, NX. cbv beta iota. cbn [GPM.gzv_off].
  set (bs2 := GPM.gzv_splice (GPM.gzv_splice bs (q + gz_avail_in g5 + gz_size g5 - 1) [0]) (q + gz_avail_in g5)
                (firstn (Z.to_nat (Z.min r (gz_size g5 - 1))) out ++ [0])).
  unfold WM.zlen in Hl.
  assert (L2 : length bs2 = length bs).
  { unfold bs2. rewrite GzPrintfRunPf.pr_splice_len; [rewrite GzPrintfRunPf.pr_splice_len; [reflexivity | lia | cbn [length]; lia] | lia |].
    rewrite GzPrintfRunPf.pr_splice_len by (cbn [length]; lia). rewrite length_app, length_firstn. cbn [length]. lia. }
  assert (BL2 : WM.byte_list bs2).
  { unfold bs2. apply GzPrintfRunPf.pr_splice_bl; [apply GzPrintfRunPf.pr_splice_bl; [exact Hb |] |].
    - unfold WM.byte_list. repeat constructor; lia.
    - apply GzPrintfRunPf.pp_bl_app; [apply VW6.vw_forall_firstn; exact BO | unfold WM.byte_list; repeat constructor; lia]. }
  set (g6 := gz_set_in (Some (b, bs2)) g5).
  pose proof (GzPrintfRunPf.pr_wokwc_setin g5 b bs bs2 W5 NZ Hin L2 BL2) as W6. fold g6 in W6.
  assert (EB : gz_blks g6 = gz_blks g5).
  { unfold g6, gz_blks. cbn [gz_set_in]. rewrite Hin. reflexivity. }
  match goal with |- context [if ?c then _ else _] => destruct c eqn:GD end.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
    assert (WW6 : VWW.gz_wokw g6).
    { apply VW6.vw_wokwc_strict; [exact W6 | intros _; split].
      - intros a E. exfalso. change (gz_next_in g6) with (gz_next_in g5) in E. congruence.
      - intros q' E _. change (gz_next_in g6) with (gz_next_in g5) in E. rewrite NX in E. injection E as <-.
        change (gz_avail_in g6) with (gz_avail_in g5). change (gz_size g6) with (gz_size g5). exact QA. }
    apply GzPrintfRunPf.pr_ret; [exact WW6 | rewrite EB; exact P5 | exact SF5 | exact ES5 | exact HV5].
  - apply Bool.orb_false_iff in GD as [GD GD4]. apply Bool.orb_false_iff in GD as [GD GD3].
    apply Bool.orb_false_iff in GD as [GD1 GD2].
    apply Z.eqb_neq in GD1. apply Z.ltb_ge in GD2. apply Z.leb_gt in GD3.
    assert (TL := vw_tail_runL_nowf gz_comp_run_bufs_c_nowf g6 r q W6 NZ NX Q0 A0 ltac:(lia) GD3 QA
                    ltac:(change (gz_avail_in g6) with (gz_avail_in g5); change (gz_want g6) with (gz_want g5); lia)).
    assert (TL' := GzRunNoWf.gz_runL_perm_nowf 2 2 ZHooksD.G0 _ (gz_blks g6) kept _ ltac:(rewrite EB; exact P5)
                     (fun a k k' Pk (H : VWW.wrel g6 a k /\ _) => conj (GzPrintfRunPf.pr_wrel_perm _ _ _ _ (proj1 H) Pk) (proj2 H)) TL).
    refine (GzRunNoWf.gz_runL_weaken_nowf 2 2 2 2 _ _ _ _ _ ltac:(lia) ltac:(lia) _ TL').
    intros p k ((Wp & Pp & Sp & Ep) & SK & HV & PO).
    split; [| rewrite HV; exact HV5].
    split; [exact Wp |]. split; [exact Pp |]. split; [rewrite Sp; exact SF5 | intros _; exact (Ep ES5)].
Qed.

 
Lemma pr_run_nowf : forall g out r, (gz_mode g = GZ_WRITE -> VWW.gz_wokw g) -> WM.byte_list out ->
  GzRunNoWf.gz_runL_nowf 16 16 ZHooksD.G0 (fun hk => GPM.gzvprintf_x hk g out r) (gz_blks g) (GzPrintfRunPf.pr_post g).
Proof.
  intros g out r WG BO. unfold GPM.gzvprintf_x.
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:REF.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [| split; [intros _; split; [reflexivity | apply Permutation_refl] | reflexivity]].
    intros MW. pose proof (WG MW) as W. split; [exact W |]. split; [apply Permutation_refl |].
    split; [reflexivity | intros H; exact H].
  - assert (MW : gz_mode g = GZ_WRITE).
    { apply Bool.orb_false_iff in REF. destruct REF as [R1 _]. apply Bool.negb_false_iff, Z.eqb_eq in R1. exact R1. }
    pose proof (WG MW) as W.
    apply (GzRunNoWf.gz_runL_weaken_nowf (0 + (7 + (1 + (1 + 2)))) (0 + (7 + (1 + (1 + 2)))) 16 16 ZHooksD.G0 _ _ (GzPrintfRunPf.pr_wpost g));
      [lia | lia | intros p kept H; exact (GzPrintfRunPf.pr_post_w g p kept MW H) |].
    apply (GzRunNoWf.gz_runL_bind_nowf 0 0 (7 + (1 + (1 + 2))) (7 + (1 + (1 + 2))))
      with (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g Z_OK None None); [lia | |].
    { apply GzWriteRunNoWf.gz_error_none_runL_nowf; [exact (proj1 (proj2 W)) | apply Permutation_refl]. }
    intros g1 kept1 (P1 & E1).
    assert (W1 : VWW.gz_wokw g1) by (rewrite E1; apply VW6.vw_error_m_wokw; exact W).
    assert (SF1 : gz_self g1 = gz_self g) by (rewrite E1; apply VW6.vw_error_m_self).
    assert (HV1 : gz_have g1 = gz_have g) by (rewrite E1; apply VW6.vw_error_m_psh).
    assert (ES1 : gz_s32 (gz_err g1)).
    { rewrite E1. destruct (VW6.vw_error_m_err g Z_OK None None) as [-> | ->];
        unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt | apply Z.leb_le | apply Z.ltb_lt]; reflexivity. }
    clear E1. cbv beta.
    
    apply (GzRunNoWf.gz_runL_bind_nowf 7 7 (1 + (1 + 2)) (1 + (1 + 2))) with (R1 := GCR.irel g1); [lia | |].
    { destruct (Z.eqb_spec (gz_size g1) 0) as [SZ | SZ].
      - eapply GzRunNoWf.gz_runL_perm_nowf; [exact P1 | intros a k k' Pk (WR & X); exact (conj (GzPrintfRunPf.pr_wrel_perm _ _ _ _ WR Pk) X) |].
        apply GzCompRunNoWf.init_runL6_nowf; [exact W1 | exact SZ].
      - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GCR.irel. cbn [fst snd].
        split; [split; [exact W1 | split; [exact P1 | split; [reflexivity | intros H; exact H]]] |].
        split; [right; split; [reflexivity | exact SZ] |]. split; [reflexivity | split; reflexivity]. }
    intros [ri g2] kept2 (WR2 & RS2 & SK2 & PO2 & HV2). cbn [fst snd] in WR2, RS2, SK2, PO2, HV2. cbv beta iota.
    destruct WR2 as (W2 & P2 & SF2 & ES2). cbn [snd] in W2, P2, SF2, ES2.
    destruct (Z.eqb_spec ri (-1)) as [RI | RI].
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      apply GzPrintfRunPf.pr_ret; [exact W2 | exact P2 | rewrite SF2; exact SF1 | exact (ES2 ES1) | rewrite HV2; exact HV1]. }
    destruct RS2 as [[RI' _] | [RI0 NZ2]]; [exfalso; exact (RI RI') |]. subst ri.
    
    apply (GzRunNoWf.gz_runL_bind_nowf 1 1 (1 + 2) (1 + 2)) with (R1 := GCR.zrel_pb g2 kept2); [lia | |].
    { destruct (gz_skip g2 =? 0) eqn:SKZ; cbn [negb].
      - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GCR.zrel_pb, GCR.zrel. cbn [fst snd].
        split; [| split; [intros PB U; split; [exact PB | split; [exact U | reflexivity]] | reflexivity]].
        split; [exact W2 |]. split; [exact P2 |]. split; [reflexivity |]. split; [reflexivity |].
        split; [intros H; exact H |].
        split; [intros B U; split; [exact B | split; [exact U | reflexivity]] | left; split; reflexivity].
      - unfold GzWrite_m.gz_zero_m. rewrite (proj2 (Z.eqb_neq _ _) NZ2).
        apply (GzRunNoWf.gz_runL_weaken_nowf (0 + 1) (0 + 1) 1 1 ZHooksD.G0 _ _ (GCR.zrel_pb g2 kept2));
          [lia | lia | intros a k H; exact H |].
        apply (GzRunNoWf.gz_runL_bind_nowf 0 0 1 1) with (R1 := fun p k => p = (0, g2) /\ k = kept2); [lia | |].
        { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity]. }
        intros p k (-> & ->). cbv beta iota. change (0 =? -1) with false. cbv iota.
        apply (GzCompRunNoWf.gz_runL_of_runLd_nowf GCR.ntz 1); [intros a; unfold GCR.ntz; destruct (fst a =? -1); lia |].
        exact (GzPutRunNoWf.zero_rest_pb_nowf g2 kept2 W2 NZ2 P2). }
    intros [rz g3] kept3 ((W3 & P3 & SF3 & SZ3 & ES3 & _ & _) & _ & HV3). cbn [fst snd] in *. cbv beta iota.
    destruct (Z.eqb_spec rz (-1)) as [RZ | RZ].
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      apply GzPrintfRunPf.pr_ret; [exact W3 | exact P3 | rewrite SF3, SF2; exact SF1 | exact (ES3 (ES2 ES1)) | rewrite HV3, HV2; exact HV1]. }
    
    assert (NZ3 : gz_size g3 <> 0) by (rewrite SZ3; exact NZ2).
    destruct (GzPrintfRunPf.pr_wok_bounds g3 W3 NZ3) as (NUL3 & _ & AV3).
    apply (GzRunNoWf.gz_runL_bind_nowf 1 1 2 2) with (R1 := VW6.vw_post g3); [lia | |].
    { eapply GzRunNoWf.gz_runL_perm_nowf; [exact P3 | intros a k k' Pk (Pa & X); exact (conj (perm_trans Pa Pk) X) |].
      exact (vw_vacate_runL_nowf gz_comp_run_bufs_c_nowf g3 (VWW.gz_wokw_wokwc g3 W3) NZ3 NUL3). }
    intros [v g4] kept4 (P4 & W4c & SF4 & AV4 & V01 & V0 & V1 & SZ4 & ES4 & _ & _ & HV4). cbn [fst snd] in *.
    assert (Ev : v = 0).
    { destruct V01 as [Ev | Ev]; [exact Ev | exfalso]. destruct (V1 Ev) as (_ & L). lia. }
    subst v. destruct (V0 eq_refl) as (NUL4 & BQ4).
    assert (W4 : VWW.gz_wokw g4) by (apply VW6.vw_wokwc_strict; [exact W4c | intros _; split; [exact NUL4 | exact BQ4]]).
    assert (NZ4 : gz_size g4 <> 0) by (rewrite SZ4; exact NZ3).
    assert (SF4' : gz_self g4 = gz_self g) by (rewrite SF4, SF3, SF2; exact SF1).
    assert (ES4' : gz_s32 (gz_err g4)) by exact (ES4 (ES3 (ES2 ES1))).
    assert (HV4' : gz_have g4 = gz_have g) by (rewrite HV4, HV3, HV2; exact HV1).
    destruct (GzPrintfRunPf.pr_wok_bounds g4 W4 NZ4) as (NUL4' & BQ4' & AV4').
    cbv beta iota.
    destruct (negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0)).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. apply GzPrintfRunPf.pr_ret; [exact W4 | exact P4 | exact SF4' | exact ES4' | exact HV4']. }
    change (0 =? 1) with false. rewrite andb_false_r. cbv iota.
    destruct (Z.eqb_spec (gz_avail_in g4) 0) as [A4 | A4].
    + apply (pr_last_nowf g (gz_set_next_in (GpBuf 0) g4) out r kept4 0
               (VW6.vw_wokwc_avail0 g4 W4c A4) NZ4 eq_refl ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)
               P4 SF4' ES4' HV4' BO).
    + assert (XQ : exists q4, gz_next_in g4 = GpBuf q4).
      { destruct (gz_next_in g4) as [q4 | a4] eqn:NX4; [exists q4; reflexivity |].
        exfalso. destruct (NUL4' a4 eq_refl) as (_ & A0). exact (A4 A0). }
      destruct XQ as (q4 & NX4). destruct (BQ4' q4 NX4 ltac:(lia)) as (Q4 & QA4).
      apply (pr_last_nowf g g4 out r kept4 q4 W4c NZ4 NX4 Q4 ltac:(lia) QA4 P4 SF4' ES4' HV4' BO).
Qed.

 
Lemma pr_runP_nowf : forall g fmt a str wc, (gz_mode g = GZ_WRITE -> VWW.gz_wokw g) -> WM.byte_list str ->
  GzRunNoWf.gz_runL_nowf 16 16 ZHooksD.G0
    (fun hk => GPM.gzprintf_x hk g (PAS.pf_fmt fmt) (PAS.pf_args fmt a str wc)) (gz_blks g) (GzPrintfRunPf.pr_post g).
Proof.
  intros g fmt a str wc WG BS. unfold GPM.gzprintf_x.
  destruct (PM2.printf_pieces2 (PAS.pf_fmt fmt) (PAS.pf_args fmt a str wc)) as [[ps r]|] eqn:EP.
  - apply pr_run_nowf; [exact WG | exact (GzPrintfRunPf.pp_op48 fmt a str wc ps r BS EP)].
  - apply pr_run_nowf; [exact WG | apply Forall_nil].
Qed.

 
Theorem gzprintf_run_nowf : gzprintf_run_stmt_nowf.
Proof.
  intros g fmt a str wc WG BS. apply GzRunNoWf.gz_runS_of_runL_nowf.
  apply (GzRunNoWf.gz_runL_weaken_nowf 16 16 16 16 ZHooksD.G0 _ _ (GzPrintfRunPf.pr_post g)); [lia | lia | | exact (pr_runP_nowf g fmt a str wc WG BS)].
  intros p kept (H1 & H2 & _). split; [exact H1 | exact H2].
Qed.
