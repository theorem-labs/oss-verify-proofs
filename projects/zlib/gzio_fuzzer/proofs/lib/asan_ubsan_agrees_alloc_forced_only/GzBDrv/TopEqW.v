(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import FO.FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import FO.RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.RT_state B.RT_rep B.RT_artfacts B.RT_iclifts B.R_isPoisoned B.I_consts B.I_iodefs B.TopA_iodefs B.X_xdefs B.X_open B.X_close B.X_exit B.I_read B.I_fprintf B.I_fwrite B.I_vprintf B.L_libA B.X_trinit B.D_iface B.D_defs B.D_kit B.D_libiface B.D_clx B.D_trdefs B.D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzB.StartupGzB GzB.CanonRowB GzB.EqRowB GzB.IcptVpB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.DrvTW GzBDrv.DrvDefs GzBDrv.DrvDefsW GzBDrv.D_rtaGW GzADrv.T3W.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation AIMG :=
  (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).

(** Byte payloads: decided, and the payloads the driver passes are bytes. *)
Definition bytesb (d : list Z) : bool := forallb (fun x => (0 <=? x) && (x <? 256)) d.
Definition DOKb (d : list Z) : Prop := Forall (fun x => 0 <= x < 256) d.

Lemma bytesb_DOK : forall d, bytesb d = true -> DOKb d.
Proof.
  intros d H. unfold bytesb in H. unfold DOKb. apply Forall_forall. intros x Hx. rewrite forallb_forall in H.
  specialize (H x Hx). apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma DOK_bytesb : forall d, DOKb d -> bytesb d = true.
Proof.
  intros d H. unfold bytesb. unfold DOKb in H. apply forallb_forall. intros x Hx. rewrite Forall_forall in H. specialize (H x Hx).
  apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
Qed.

Lemma DOK_skipn : forall n d, DOKb d -> DOKb (skipn n d).
Proof. unfold DOKb. intros n. induction n as [|n IH]; intros [|x d] H; cbn [skipn]; try exact H. inversion H; subst. apply IH. assumption. Qed.

Lemma DOK_payload : forall data : list byte, DOKb (payload_of (map bv_unsigned data)).
Proof.
  intros data. unfold payload_of. apply DOK_skipn. unfold DOKb. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

(** T_gzW reads its two functions only at the payloads the driver passes. *)
Section Ext.
Variables rc1 rc2 : list Z -> Fs -> list bool -> Z.
Variables fs1 fs2 : list Z -> Fs -> list bool -> Fs.
Variable d : list Z.
Hypothesis E : forall FS w, rc1 d FS w = rc2 d FS w /\ fs1 d FS w = fs2 d FS w.

Lemma fs_iterW_ext : forall n FS ws, fs_iterW fs1 d n FS ws = fs_iterW fs2 d n FS ws.
Proof. intros n. induction n as [|n IH]; intros FS ws; [reflexivity|]. cbn [fs_iterW]. rewrite (proj2 (E _ _)). apply IH. Qed.

Lemma gz_linesW_ext : forall n FS ws, gz_linesW rc1 fs1 d n FS ws = gz_linesW rc2 fs2 d n FS ws.
Proof.
  intros n. induction n as [|n IH]; intros FS ws; [reflexivity|]. cbn [gz_linesW].
  rewrite (proj1 (E _ _)), (proj2 (E _ _)), IH. reflexivity.
Qed.

Lemma gz_call_chunksW_ext : forall n FS ws, gz_call_chunksW rc1 fs1 d n FS ws = gz_call_chunksW rc2 fs2 d n FS ws.
Proof.
  intros [|n] FS ws; [reflexivity|]. cbn [gz_call_chunksW]. rewrite (proj1 (E _ _)), (proj2 (E _ _)), gz_linesW_ext.
  reflexivity.
Qed.
End Ext.

Lemma gz_file_traceW_ext : forall rc1 rc2 fs1 fs2 data FS ws,
  (forall FS0 w, rc1 (payload_of data) FS0 w = rc2 (payload_of data) FS0 w /\ fs1 (payload_of data) FS0 w = fs2 (payload_of data) FS0 w) ->
  gz_file_traceW rc1 fs1 data FS ws = gz_file_traceW rc2 fs2 data FS ws.
Proof.
  intros rc1 rc2 fs1 fs2 data FS ws E. unfold gz_file_traceW. cbv zeta.
  rewrite (gz_call_chunksW_ext rc1 rc2 fs1 fs2 _ E), (fs_iterW_ext rc1 rc2 fs1 fs2 _ E). reflexivity.
Qed.

Section TopEqW.
(** The reference call (GzEq/GzRef's [gz_call ..]) at the driver's fd table [fds0]. *)
Variable gc : list Z -> list (word * FdEntry) -> Fs -> list bool -> option (Z * list (word * FdEntry) * Fs * list bool).
Hypothesis GC_TOT : forall d FS w, DOKb d -> gz_fs_ok FS -> exists r FS' w', gc d fds0 FS w = Some (r, fds0, FS', w').
Hypothesis GC_KEEP : forall d FS w r fds' FS' w', DOKb d -> gz_fs_ok FS -> gc d fds0 FS w = Some (r, fds', FS', w') ->
  gz_fs_ok FS'.
Hypothesis GC_SPLIT : forall d FS w r fds' FS' w', DOKb d -> gz_fs_ok FS -> gc d fds0 FS w = Some (r, fds', FS', w') ->
  forall w2, exists w1, gc d fds0 FS w1 = Some (r, fds', FS', w2).
Hypothesis GC_01 : forall d FS w r fds' FS' w', DOKb d -> gc d fds0 FS w = Some (r, fds', FS', w') -> r = 0 \/ r = -1.

(** DRV's functions: the reference's on byte payloads (the driver passes no other). *)
Definition rc_g (d : list Z) (FS : Fs) (w : list bool) : Z := if bytesb d then rc_c gc fds0 d FS w else 0.
Definition fs_g (d : list Z) (FS : Fs) (w : list bool) : Fs := if bytesb d then fs_c gc fds0 d FS w else FS.

Lemma rc_g_01 : forall d FS w, rc_g d FS w = 0 \/ rc_g d FS w = -1.
Proof.
  intros d FS w. unfold rc_g, rc_c. destruct (bytesb d) eqn:Hb; [| left; reflexivity].
  destruct (gc d fds0 FS w) as [[[[r fds'] FS'] w']|] eqn:Hc; [| left; reflexivity].
  exact (GC_01 _ _ _ _ _ _ _ (bytesb_DOK d Hb) Hc).
Qed.

Lemma fs_g_ok : forall d FS w, gz_fs_ok FS -> gz_fs_ok (fs_g d FS w).
Proof.
  intros d FS w HF. unfold fs_g, fs_c. destruct (bytesb d) eqn:Hb; [| exact HF].
  destruct (gc d fds0 FS w) as [[[[r fds'] FS'] w']|] eqn:Hc; [| exact HF].
  exact (GC_KEEP _ _ _ _ _ _ _ (bytesb_DOK d Hb) HF Hc).
Qed.

Lemma T_gzW_g : forall argv fs, t_eq (T_gzW rc_g fs_g argv fs) (T_gzW (rc_c gc fds0) (fs_c gc fds0) argv fs).
Proof.
  intros argv fs tr. unfold T_gzW.
  assert (EQ : forall ok ws, gz_ctrace_ofW rc_g fs_g (argv_Z argv) fs ok ws
                             = gz_ctrace_ofW (rc_c gc fds0) (fs_c gc fds0) (argv_Z argv) fs ok ws).
  { intros ok ws. unfold gz_ctrace_ofW. destruct (negb _); [reflexivity|]. cbv zeta.
    destruct (if ok then open_class (nth 1 (argv_Z argv) []) fs else OCFail) as [| |data]; [reflexivity| reflexivity|].
    apply gz_file_traceW_ext. intros FS0 w. unfold rc_g, fs_g. rewrite (DOK_bytesb _ (DOK_payload data)).
    split; reflexivity. }
  split; intros (ok & ws & H); exists ok, ws; [rewrite <- EQ| rewrite EQ]; exact H.
Qed.

Hypothesis RC : rt_contracts RTA.
Hypothesis FUZZ : fuzz_one_gW RTA OUT_repA ERR_repA IO_FPA LIB_A rc_g fs_g gz_fs_ok.

(** The ASan image's canonical row (GzB/EqRowB's [canon_row_of]) at [ctW]'s trace set. *)
Theorem asan_canon_row : rz_cfg = alloc_forced_cfg -> EqRowB.canon_row_of (ctWT gc fds0) AIMG SanitizerBudgets.lim_target.
Proof.
  intros RZ en inp Hve Hvi N1 N2. pose proof (conj N1 N2) as HN.
  set (T := fun argv fs => T_gzW rc_g fs_g argv fs).
  assert (T_NIL : forall argv fs, gzio_name_ok fs /\ gzio_name_canon fs -> T argv fs []).
  { intros argv fs _. exists true, []. apply is_prefix_nil. }
  pose proof (drv_gzW_rta rc_g fs_g RC FUZZ rc_g_01 fs_g_ok) as DRV.
  destruct (CanonRowB.canon_row_of_srealizes RZ T SanitizerBudgets.lim_target
              (StartupGzB.startup_gz_target StartupGzCertB.HS_both_ok T T_NIL DRV) en inp Hve Hvi N1 N2) as (HT & HE).
  split; [| exact HE]. intros tr. rewrite HT. unfold T. cbv beta. rewrite (T_gzW_g (in_argv inp) (in_fs inp) tr).
  exact (T_gzW_ctW gc fds0 gz_fs_ok DOKb DOK_payload GC_TOT GC_KEEP GC_SPLIT GC_01 (in_argv inp) (in_fs inp) HN tr).
Qed.

End TopEqW.
