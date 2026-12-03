(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadStaticIndexedA GzipReadSharedServiceA
  GzipReadFileLoopCasesA GzipReadWrongModeA GzipGetcRegistrationA GzipGetcInvokeA.

Local Open Scope Z_scope.
Section Static.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z).

Definition service := forall g n, gz_mode g=GZ_READ -> GzipGetcInvokeA.conditions g ->
  0<n<=32768 -> GzipReadSharedServiceA.static_needed g n AddrAS.d_sc_io ->
  ~GzipReadPendingSkipContractsA.pending g -> GzipReadStaticIndexedA.specification resv D g n.

Local Lemma buffered_dec g n : {GzipReadCopyCasesA.buffered g n}+{~GzipReadCopyCasesA.buffered g n}.
Proof.
  unfold GzipReadCopyCasesA.buffered. destruct (GzipReadAtBufferedFileA.partial_dec g n),
    (GzipReadAtSkippedFileA.refills_dec g n),(GzipReadPendingEndA.beyond_dec g);tauto.
Qed.

Local Lemma pending_dec g : {GzipReadPendingSkipContractsA.pending g}+{~GzipReadPendingSkipContractsA.pending g}.
Proof.
  unfold GzipReadPendingSkipContractsA.pending. destruct (Z.eq_dec (gz_mode g) GZ_READ),
    (Z.eq_dec (gz_how g) COPY),(Z_lt_dec 0 (gz_size g)),(Z_lt_dec 0 (gz_skip g));tauto.
Qed.

Lemma at_handle (enough:33248<=D) (read:service) g n : gz_mode g=GZ_READ ->
  GzipGetcInvokeA.conditions g -> 0<=n<=32768 ->
  (GzipReadAtFileLoopA.empty_copy g -> GzReadM.gz_serious g=false) ->
  GzipReadStaticIndexedA.specification resv D g n.
Proof.
  intros mode conditions width status. apply (GzipReadCasesA.reduce_to resv D g n).
  - intros native. apply GzipReadStaticIndexedA.from_pinned,GzipReadStaticCallA.add_runtime;exact native.
  - lia.
  - exact width.
  - intros remaining. pose proof (proj1 remaining) as positive.
    destruct (GzipReadAtFileLoopA.empty_copy_dec g) as [empty|occupied].
    { apply GzipReadStaticIndexedA.from_pinned,GzipReadAtCopyA.at_handle;[lia|lia|exact empty|now apply status]. }
    destruct (buffered_dec g n) as [buffered|outside].
    { apply GzipReadStaticIndexedA.from_pinned,GzipReadCopyCasesA.at_handle;[lia|lia|exact buffered]. }
    destruct (pending_dec g) as [pending|idle].
    + apply GzipReadStaticIndexedA.from_pinned.
      apply (GzipReadPendingSkipCasesA.cover resv D g n enough (proj2 width));[|intros wrong;contradiction|exact remaining|exact occupied|exact outside].
      intros count. apply GzipReadPendingSkipCasesA.from_nonempty_report;[exact enough| |lia].
      intros size fuel limit valid.
      destruct (GzipReadAtFileLoopA.fuel_room fuel size ltac:(lia) valid) as [fit extra].
      apply GzipReadPendingExactA.nonempty;[exact enough|exact limit|lia|lia].
    + apply read;[exact mode|exact conditions|lia| |exact idle].
      exact (conj eq_refl (conj remaining (conj occupied outside))).
Qed.

Lemma normalized (enough:33248<=D) (read:service) g n : gz_mode g=GZ_READ ->
  ~GzipReadWrongModeA.serious n g -> GzipGetcInvokeA.conditions g -> 0<=n<=32768 ->
  GzipReadStaticIndexedA.specification resv D (GzipGetcRegistrationA.read_handle g) n.
Proof.
  intros mode accepted conditions width. apply (at_handle enough read);[| |exact width|].
  - unfold GzipGetcRegistrationA.read_handle;destruct (gz_again g=?0);exact mode.
  - unfold GzipGetcRegistrationA.read_handle;destruct (gz_again g=?0);[exact conditions|now apply GzipGetcInvokeA.clear].
  - exact (GzipReadFileLoopCasesA.public_status g accepted).
Qed.
End Static.
