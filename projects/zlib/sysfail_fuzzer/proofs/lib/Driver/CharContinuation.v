(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzRunNoWf GzWrite_m GzWriteRun GzWriteRunPf
  GzCompRunNoWf GzWriteRunNoWf GzErrorS ZHooksS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
Import ListNotations.
Open Scope Z_scope.
Local Notation hooks:= (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation zzero hk g:= (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
Local Notation write hk g a c:=(GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a [c mod 256] 1).
Definition reported c (rg:Z*gzst) : ZIface.SM ZHooksS.zgS (Z*gzst) :=
  let '(put,g):=rg in ZIface.sret (if put=?1 then c mod 256 else -1,g).
Definition after_seek a c (rg:Z*gzst) (hk:hooks) :=
  let '(z,g):=rg in if z=? -1 then ZIface.sret (-1,g)
  else ZIface.sbind (write hk g a c) (reported c).
Definition seek (g:gzst) (hk:hooks) := if gz_skip g=?0 then ZIface.sret (0,g) else zzero hk g.
Local Notation run n term own rel := (GzRunNoWf.gz_runL_nowf n n ZHooksD.G0 term own rel).
Local Notation logs term := (GzRunFacts.gz_lfr ZHooksD.G0 term).
Lemma seek_run g :
  GzWriteRun.gz_wokw g -> run 8 (seek g) (gz_blks g) (GzWriteRun.wrel g).
Proof.
  intro W. unfold seek. destruct (gz_skip g=?0) eqn:E.
  - apply GzRunNoWf.gz_runL_ret_nowf;[lia|lia|]. unfold GzWriteRun.wrel;cbn.
    exact (conj W (conj (Permutation_refl _) (conj eq_refl (fun x=>x)))).
  - apply Z.eqb_neq in E. pose proof (proj1 W) as (_ & _ & _ & _ & SK & _).
    apply (GzCompRunNoWf.gz_runL_of_runLd_nowf (fun r=>if gz_size (snd r)=?0 then 7 else 8)).
    + intros r;destruct (gz_size (snd r)=?0);lia.
    + apply GzCompRunNoWf.gz_zero_run_fine_nowf;[exact W|lia].
Qed.
Lemma after_seek_run a c rg :
  GzWriteRun.gz_wokw (snd rg) -> run 8 (after_seek a c rg) (gz_blks (snd rg)) (fun _ _=>True).
Proof.
  destruct rg as [z g]. cbn [snd]. intro W. unfold after_seek.
  destruct (z=? -1);[apply GzRunNoWf.gz_runL_ret_nowf;auto;lia|].
  eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0);[lia| |].
  - apply GzWriteRunNoWf.gz_write_runL_nowf;[exact W|lia|change (1<=1);lia|].
    constructor;[apply Z.mod_pos_bound;lia|constructor].
  - intros [put gr] k _. apply GzRunNoWf.gz_runL_ret_nowf;auto;lia.
Qed.
Lemma after_seek_logs a c rg : logs (after_seek a c rg).
Proof.
  destruct rg as [z g]. unfold after_seek. destruct (z=? -1);[apply GzRunFacts.gz_lfr_ret|].
  apply GzRunFacts.gz_lfr_bind;[apply GzWriteRunPf.lfr_write|intros [put gr];apply GzRunFacts.gz_lfr_ret].
Qed.
Lemma rest_run a c g : GzWriteRun.gz_wokw g -> run 16 (G_putc_model.putc_cont a c g) (gz_blks g) (fun _ _=>True).
Proof.
  intro W.
  change (run (8+8) (fun hk=>ZIface.sbind (seek g hk) (fun rg=>after_seek a c rg hk)) (gz_blks g) (fun _ _=>True)).
  eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 8 8);[lia|exact (seek_run g W)|].
  intros rg kept (W' & PERM & _).
  eapply (GzRunNoWf.gz_runL_perm_nowf 8 8 ZHooksD.G0 _ _ kept (fun _ _=>True));[exact PERM|auto|].
  apply after_seek_run;exact W'.
Qed.
Lemma rest_logs a c g : logs (G_putc_model.putc_cont a c g).
Proof.
  change (logs (fun hk=>ZIface.sbind (seek g hk) (fun rg=>after_seek a c rg hk))).
  apply GzRunFacts.gz_lfr_bind;[|apply after_seek_logs].
  unfold seek. destruct (gz_skip g=?0);[apply GzRunFacts.gz_lfr_ret|apply GzWriteRunPf.lfr_zero].
Qed.
