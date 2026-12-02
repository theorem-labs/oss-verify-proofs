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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

Definition putc_wcont (c : Z) (rg : Z * gzst) (_ : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(put, g3) := rg in ZIface.sret (if put =? 1 then c mod 256 else -1, g3).

Lemma putc_slow_split : forall (a c : Z) (g1 : gzst) (d : DS) (st : PState)
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  gz_skip g1 = 0 ->
  implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
    (fun hk => ZIface.sbind (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 a [c mod 256] 1)
                 (fun rg => putc_wcont c rg hk)) d) st Q ms ->
  implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (G_putc_model.putc_cont a c g1) d) st Q ms.
Proof.
  intros a c g1 d st Q ms SK H. unfold G_putc_model.putc_cont. rewrite SK. exact H.
Qed.

Section SlowRun.
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.

  Lemma putc_cont_slow_runL : forall a c g1, GzWriteRun.gz_wokw g1 -> gz_skip g1 = 0 ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (G_putc_model.putc_cont a c g1) (gz_blks g1) (fun _ _ => True).
  Proof using HWRUN HLFR.
    intros a c g1 W SK. unfold G_putc_model.putc_cont. rewrite SK. cbn [Z.eqb].
    eapply (GzRunFacts.gz_runL_weaken (0 + (8 + 0)) (0 + (8 + 0)) 8 8); [lia | lia | intros r k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 0 0 (8 + 0) (8 + 0))
      with (R1 := fun (rg : Z * gzst) (k : list N) => rg = (0, g1) /\ k = gz_blks g1);
      [lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
    intros rg k (-> & ->). cbv beta iota. cbn [Z.eqb].
    assert (ZL : 1 <= GzWrite_m.zlen [c mod 256]) by (change (GzWrite_m.zlen [c mod 256]) with 1; lia).
    assert (BL : GzWrite_m.byte_list [c mod 256]).
    { unfold GzWrite_m.byte_list. constructor; [pose proof (Z.mod_pos_bound c 256 ltac:(lia)); lia | constructor]. }
    eapply (GzRunFacts.gz_runL_bind 8 8 0 0);
      [lia | exact (GzPutRunPf.write_runL HWRUN HLFR g1 a [c mod 256] 1 W ltac:(lia) ZL BL) |].
    intros [put g3] k _. cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  Qed.

  Lemma putc_cont_slow_lfr : forall a c g1, gz_skip g1 = 0 ->
    GzRunFacts.gz_lfr ZHooksD.G0 (G_putc_model.putc_cont a c g1).
  Proof using HLFR.
    intros a c g1 SK. unfold G_putc_model.putc_cont. rewrite SK. cbn [Z.eqb].
    apply (GzRunFacts.gz_lfr_bind ZHooksD.G0 (fun _ => ZIface.sret (0, g1))).
    - apply GzRunFacts.gz_lfr_ret.
    - intros [z g2]. cbv beta iota. destruct (z =? -1); [apply GzRunFacts.gz_lfr_ret |].
      apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
               (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 a [c mod 256] 1)).
      + destruct (HLFR ZHooksD.G0 g2 0 a [c mod 256] 1) as (_ & _ & _ & H & _). exact H.
      + intros [put g3]. apply GzRunFacts.gz_lfr_ret.
  Qed.
End SlowRun.
