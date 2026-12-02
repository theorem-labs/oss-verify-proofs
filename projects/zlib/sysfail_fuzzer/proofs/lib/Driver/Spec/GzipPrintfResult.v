(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzPrintf_m GzipPrintfFormats ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_proof.
Import ListNotations.
Local Open Scope Z_scope.



Theorem signed_result {G : Type} (hk : ZHooksS.gzhooks G) g k n str width s rc g' s' :
  (k < 9)%N -> 0 <= n < 2^32 -> Forall (fun ch => 0 < ch < 256) str ->
  (length str <= 255)%nat -> 0 <= width <= GzPrintfArmS.ASTR_MAX ->
  GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k n str width) s = Prog.MRet ((rc,g'),s') ->
  GzStateS.gz_s32 (GzStateS.gz_err g') -> GzStateS.gz_s32 rc.
Proof.
  intros kr nr bytes len wr result err.
  destruct (GzipPrintfFormats.rendered k n str width kr nr bytes len wr) as (ps & count & rendered & bound & _).
  pose proof (proj1 (GzipPrintfFormats.format_model k n str width kr (proj1 wr))) as fmt.
  unfold GzPrintf_m.gzprintf_x in result. rewrite fmt, rendered in result.
  pose proof (SU_A48_proof.gzv_res48 hk g (concat ps) count s (rc,g') s' result) as cases.
  cbn [fst snd] in cases. destruct cases as [e|[e|[e|e]]]; rewrite e;
    unfold GzStateS.gz_s32,GzPrintf_m.Z_STREAM_ERROR,GzPrintfArmS.ASTR_MAX in *; lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintfRunPf GzWriteRun GzGrowS GzBoundS SysState.

Theorem growth g k n str width gh r g' gh' kept :
  (k < 9)%N -> 0 <= n < 2^32 -> Forall (fun ch => 0 < ch < 256) str ->
  (length str <= 255)%nat -> 0 <= width <= GzPrintfArmS.ASTR_MAX ->
  NoDup (GzStateS.gz_blks g) -> GzBoundS.gz_bndU g ->
  (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g /\ GzStateS.gz_have g = 0) ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzPrintf_m.gzprintf_x (ZHooksS.hooksS ZHooksD.G0) g (GzPrintfArmS.pf_fmt k)
    (GzPrintfArmS.pf_args k n str width) gh = Prog.MRet ((r,g'),gh') ->
  GzPrintfRunPf.pr_post g (r,g') kept ->
  GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzPrintfArmS.ASTR_MAX.
Proof.
  intros kr nr bytes len wr ids bound writable sys outcome (_ & refused & _).
  destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [mode|other].
  - destruct (writable mode) as ([wk wx] & empty).
    assert (entry : GzGrowS.gz_entry g).
    { split.
      - split; [exact ids|]. split; [right; exact (conj mode (conj wk wx))|]. split.
        + intros size. pose proof wk as (_ & _ & _ & _ & _ & _ & _ & _ & init & _).
          destruct (init size) as (i & o & _). exact (conj i o).
        + exact (proj1 wx).
      - intro read_mode. rewrite mode in read_mode. discriminate. }
    destruct (GzipPrintfFormats.rendered k n str width kr nr bytes len wr) as (ps & count & rendered & count_bound & _).
    pose proof (proj1 (GzipPrintfFormats.format_model k n str width kr (proj1 wr))) as fmt.
    pose proof (GzPrintfRunPf.gzprintf_grow g (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k n str width)
      gh (r,g') gh' entry bound (fun _ => empty) sys outcome (proj1 bound)) as (low & sum).
    cbn [snd] in low,sum. unfold GzGrowS.gzprintf_bound in sum. rewrite fmt, rendered in sum.
    split; [exact low|lia].
  - destruct (refused other) as (result & _). injection result as _ same. subst g'.
    split; [exact (proj1 bound)|unfold GzPrintfArmS.ASTR_MAX;lia].
Qed.
