(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzWrite_m GzErrorS StrError GzRunFacts GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRunPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model G_write_one.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_putc_smodelU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

 
Definition putc_zcont (a c : Z) (rg : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(z, g2) := rg in
  if z =? -1 then ZIface.sret (-1, g2)
  else ZIface.sbind (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 a [c mod 256] 1)
         (fun rg => G_putc_smodelU.putc_wcont c rg hk).

 
Lemma putc_zero_split : forall (a c : Z) (g1 : gzst) (d : DS) (st : PState)
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  gz_skip g1 <> 0 ->
  implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
    (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                 (fun rg => putc_zcont a c rg hk)) d) st Q ms ->
  implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (G_putc_model.putc_cont a c g1) d) st Q ms.
Proof.
  intros a c g1 d st Q ms SK H. unfold G_putc_model.putc_cont. rewrite (proj2 (Z.eqb_neq _ _) SK). exact H.
Qed.

 
Lemma putc_zcont_ok : forall a c z g2 hk, z <> -1 ->
  putc_zcont a c (z, g2) hk
  = ZIface.sbind (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 a [c mod 256] 1)
      (fun rg => G_putc_smodelU.putc_wcont c rg hk).
Proof. intros a c z g2 hk Z1. unfold putc_zcont. rewrite (proj2 (Z.eqb_neq _ _) Z1). reflexivity. Qed.

 
Lemma putc_zcont_eq : forall a c z g2 gh, z <> -1 ->
  gz_skip g2 = 0 -> 1 < gz_size g2 -> gz_u32 (gz_size g2) -> 0 <= G_putc_model.putc_have g2 ->
  G_putc_model.putc_have g2 < gz_size g2 ->
  putc_zcont a c (z, g2) (ZHooksS.hooksS ZHooksD.G0) gh = MRet ((c mod 256, G_putc_model.putc_g' g2 c), gh).
Proof.
  intros a c z g2 gh Z1 SK S1 SU H0 HL.
  pose proof (G_write_one.gz_write_one ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
                StrError.strerror_m g2 a (c mod 256) gh SK S1 SU) as GW.
  cbv zeta in GW. specialize (GW H0 HL).
  rewrite putc_zcont_ok by exact Z1.
  rewrite (G_putc_model.sbind_at _ _ _ _ _ GW). cbv beta iota. unfold G_putc_smodelU.putc_wcont.
  change (1 =? 1) with true. cbv iota. reflexivity.
Qed.

Section ZeroRun.
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.

   
  Lemma putc_zcont_runL : forall a c r, GzWriteRun.gz_wokw (snd r) ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (putc_zcont a c r) (gz_blks (snd r)) (fun _ _ => True).
  Proof using HWRUN HLFR.
    intros a c [z g2] W. cbn [snd] in W. unfold putc_zcont.
    destruct (z =? -1); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I] |].
    assert (ZL : 1 <= GzWrite_m.zlen [c mod 256]) by (change (GzWrite_m.zlen [c mod 256]) with 1; lia).
    assert (BL : GzWrite_m.byte_list [c mod 256]).
    { unfold GzWrite_m.byte_list. constructor; [pose proof (Z.mod_pos_bound c 256 ltac:(lia)); lia | constructor]. }
    eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 8 8 0 0);
      [lia | exact (GzPutRunPf.write_runL HWRUN HLFR g2 a [c mod 256] 1 W ltac:(lia) ZL BL) |].
    intros [put g3] k _. unfold G_putc_smodelU.putc_wcont. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  Qed.

  Lemma putc_zcont_lfr : forall a c r, GzRunFacts.gz_lfr ZHooksD.G0 (putc_zcont a c r).
  Proof using HLFR.
    intros a c [z g2]. unfold putc_zcont.
    destruct (z =? -1); [apply GzRunFacts.gz_lfr_ret |].
    apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
             (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 a [c mod 256] 1)).
    - destruct (HLFR ZHooksD.G0 g2 0 a [c mod 256] 1) as (_ & _ & _ & H & _). exact H.
    - intros [put g3]. unfold G_putc_smodelU.putc_wcont. apply GzRunFacts.gz_lfr_ret.
  Qed.

   
  Lemma putc_zrest_runL : forall a c g1, GzWriteRun.gz_wokw g1 -> 0 < gz_skip g1 ->
    GzRunFacts.gz_runL 16 16 ZHooksD.G0
      (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                   (fun rg => putc_zcont a c rg hk)) (gz_blks g1) (fun _ _ => True).
  Proof using HWRUN HLFR.
    intros a c g1 W SKP.
    eapply (GzRunFacts.gz_runL_weaken (8 + 8) (8 + 8) 16 16); [lia | lia | intros r k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 8 8 8 8) with (R1 := fun r kept => GzWriteRun.wrel g1 r kept); [lia | |].
    - apply (GzRunFacts.gz_runL_of_runLd (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 8);
        [intros r; destruct (gz_size (snd r) =? 0); lia |].
      eapply GzCompRunPf.runLd_weaken_rel; [apply Z.le_refl | | exact (GzCompRunPf.gz_zero_run_fine_pb g1 W SKP)].
      intros r kept (WR & _). split; [apply Z.le_refl | exact WR].
    - intros r kept (Wr & Pr & _).
      apply (GzRunFacts.gz_runL_perm 8 8 ZHooksD.G0 _ (gz_blks (snd r)) kept (fun _ _ => True));
        [exact Pr | intros _ _ _ _ H; exact H | exact (putc_zcont_runL a c r Wr)].
  Qed.

  Lemma putc_zrest_lfr : forall a c g1,
    GzRunFacts.gz_lfr ZHooksD.G0
      (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                   (fun rg => putc_zcont a c rg hk)).
  Proof using HLFR.
    intros a c g1.
    apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
             (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)).
    - destruct (HLFR ZHooksD.G0 g1 0 0 [] 0) as (_ & _ & H & _). exact H.
    - intros r. exact (putc_zcont_lfr a c r).
  Qed.

   
  Lemma putc_cont_zero_runL : forall a c g1, GzWriteRun.gz_wokw g1 -> 0 < gz_skip g1 ->
    GzRunFacts.gz_runL 16 16 ZHooksD.G0 (G_putc_model.putc_cont a c g1) (gz_blks g1) (fun _ _ => True).
  Proof using HWRUN HLFR.
    intros a c g1 W SKP. unfold G_putc_model.putc_cont.
    rewrite (proj2 (Z.eqb_neq (gz_skip g1) 0) ltac:(lia)).
    exact (putc_zrest_runL a c g1 W SKP).
  Qed.

  Lemma putc_cont_zero_lfr : forall a c g1, gz_skip g1 <> 0 ->
    GzRunFacts.gz_lfr ZHooksD.G0 (G_putc_model.putc_cont a c g1).
  Proof using HLFR.
    intros a c g1 SK. unfold G_putc_model.putc_cont. rewrite (proj2 (Z.eqb_neq _ _) SK).
    exact (putc_zrest_lfr a c g1).
  Qed.
End ZeroRun.
