(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcNoRoom
  GzErrorS GzRdOpsM GzReadM GzRdSFuel GzReadFuel StrError ZHooksS SysState GzRunFacts GzGrowS_proof
  GzReadRunPd GzReadDecompBPf GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS GzRdRunW GzRdRunWPS.
Local Open Scope Z_scope.
Local Notation fuel := GzReadM.GZ_RD_FUEL.

Definition model ch g := fun hk : ZHooksS.gzhooks ZHooksS.zgS =>
  GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
    (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel)
    hk (GzRdSFuel.GZ_RD_SFUEL g) fuel ch g.

Lemma wrong_mode ch g (hooks : ZHooksS.gzhooks ZHooksS.zgS) gh :
  gz_mode g <> GZ_READ -> model ch g hooks gh = Prog.MRet ((-1,g),gh).
Proof. intros mode. unfold model, GzRdOpsM.gzungetc_m. now rewrite (proj2 (Z.eqb_neq _ _) mode). Qed.

Lemma run ch g : GzRdDinvS.rd_entry g -> exists j,
  GzRunFacts.gz_runL 12 j ZHooksD.G0 (model ch g) (gz_blks g)
    (fun a kept => Permutation (gz_blks (snd a)) kept).
Proof.
  assert (law : GzRdRunW.gzungetc_runK_stmt).
  { eapply GzRdRunWPS.gzungetc_runK_of; first [exact GzReadRunPd.gz_fetch_runPdL | exact GzReadRunPd.gz_fetch_runPdS |
      exact GzReadDecompBPf.gz_decomp_user_runPdL_B | exact GzReadDecompBPf.gz_decomp_user_runPdS_B |
      exact GzRdWBridge.gz_rdW_of_oi | exact GzReadRunPd.gz_look_runW]. }
  exact (law g ch).
Qed.

Definition remaining g : Prop :=
  gz_again g = 1 \/ 0 < gz_skip g \/ gz_size g = 0 \/ (gz_how g = LOOK /\ gz_have g = 0).

Lemma remaining_iff g : GzReadM.gz_rhinv g -> (remaining g <-> ~ GzipUngetcNoRoom.positioned g).
Proof.
  intros (mode & how & buffers & have & _ & _ & _ & skip & again & _).
  assert (size : 0 <= gz_size g) by (destruct buffers as [(none & _)|(extent & _)]; lia).
  unfold remaining, GzipUngetcNoRoom.positioned.
  destruct (Z.eq_dec (gz_again g) 0), (Z.eq_dec (gz_skip g) 0), (Z.eq_dec (gz_size g) 0),
    (Z.eq_dec (gz_how g) LOOK), (Z.eq_dec (gz_have g) 0); intuition lia.
Qed.

Definition positioned_result ch g val out : Prop :=
  if ch <? 0 then val = -1 /\ out = g
  else if gz_have g =? 2 * gz_size g then
    if GzReadM.gz_serious g then val = -1 /\ out = g
    else val = -1 /\ exists allocated, out = gz_error_m g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) allocated
  else val = ch /\ out = GzipBufferedUngetc.pushed ch g.

Lemma positioned_trace ch g gh val out gx :
  GzReadM.gz_rhinv g -> GzipUngetcNoRoom.positioned g ->
  model ch g (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((val,out),gx) -> positioned_result ch g val out.
Proof.
  intros rh ready trace. unfold positioned_result.
  destruct (Z.ltb_spec ch 0) as [negative|positive].
  - unfold model in trace. rewrite GzipUngetcNoRoom.reject in trace by (exact ready || now left).
    injection trace as <- <- <-. now split.
  - destruct (Z.eqb_spec (gz_have g) (2*gz_size g)) as [full|space].
    + assert (diagnostic : gz_err g = 0 \/ gz_err g = -5 -> val = -1 /\ exists allocated,
          out = gz_error_m g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) allocated).
      { intro prior. exact (GzipUngetcNoRoom.diagnostic_result _ _ _ _ _ _ ch g gh val out gx
          ready positive full prior trace). }
      unfold GzReadM.gz_serious. destruct (Z.eqb_spec (gz_err g) ZIface.Z_OK) as [zero|nonzero];
        [apply diagnostic;now left|].
      destruct (Z.eqb_spec (gz_err g) ZIface.Z_BUF_ERROR) as [buffer|serious].
      * apply diagnostic;now right.
      * unfold model in trace. rewrite GzipUngetcNoRoom.reject in trace by (exact ready || (right;auto)).
        injection trace as <- <- <-. now split.
    + destruct rh as (_ & _ & _ & have & extent & _).
      assert (capacity : gz_have g <= 2*gz_size g).
      { destruct (Z_lt_dec 0 (gz_have g));[specialize (extent l);lia|pose proof ready as (_ & _ & _ & size & _);lia]. }
      assert (initialized : GzipBufferedUngetc.initialized g).
      { unfold GzipBufferedUngetc.initialized. destruct ready as (mode & again & skip & size & present). intuition lia. }
      unfold model in trace. rewrite GzipBufferedUngetc.buffered in trace by assumption.
      unfold GzipBufferedUngetc.result in trace. rewrite (proj2 (Z.ltb_ge ch 0) positive) in trace.
      injection trace as <- <- <-. now split.
Qed.

Theorem remaining_suffices (P : Z -> gzst -> Prop) ch g gh :
  gz_mode g = GZ_READ -> GzRdDinvS.rd_entry g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  (GzipUngetcNoRoom.positioned g -> forall val out, positioned_result ch g val out -> P val out) ->
  (remaining g -> forall val out gx, model ch g (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((val,out),gx) -> P val out) ->
  exists val out gx, model ch g (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((val,out),gx) /\ P val out.
Proof.
  intros mode entry wf positioned_post residual.
  destruct (run ch g entry) as [j runs]. destruct (runs gh wf) as ([val out] & gx & log & trace & _).
  exists val,out,gx. split;[exact trace|].
  destruct (GzGrowS_proof.rdW_of_entry g mode entry) as ((rh & _) & _).
  assert (cases : GzipUngetcNoRoom.positioned g \/ ~GzipUngetcNoRoom.positioned g).
  { unfold GzipUngetcNoRoom.positioned. destruct (Z.eq_dec (gz_again g) 0), (Z.eq_dec (gz_skip g) 0),
      (Z_lt_dec 0 (gz_size g)), (Z.eq_dec (gz_how g) LOOK), (Z_lt_dec 0 (gz_have g)); intuition lia. }
  destruct cases as [ready|other].
  - apply (positioned_post ready). eapply positioned_trace;eassumption.
  - exact (residual (proj2 (remaining_iff g rh) other) val out gx trace).
Qed.
