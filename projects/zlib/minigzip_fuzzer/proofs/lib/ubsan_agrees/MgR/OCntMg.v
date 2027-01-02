(** * MgR.OCntMg — minigzip's program opens at most 25 files on any branch (       , minigzip H_ROOM by Route C,
      pieces C2 and C3, 2026-11-03)

    The calls the program makes, counted with MgR.OCnt:
    - the instance's primitives open nothing: submission 5's malloc ([membed] of any event tree: brk / mmap / munmap /
      mprotect), [lift], GzSt / GzStW's syscall wrappers, the zlib calls' allocations (DInstance / IRealS), musl's
      stdio (Spec.Stdio, GzInst.GzStdioMg), the driver's io; [g_sys_openW] and [mg_fopen] open once
      ([oc_g_sys_openW], [oc_mg_fopen]); the record [gr_opsMg] meets MgR.OCnt's [GOK] ([gok_grMg]);
    -        's harness (MgH/MgHarness), over any record that meets [GOK]: file_compress opens 2 (fopen, gzopen),
      file_uncompress 2 (gzopen, fopen), and one LLVMFuzzerTestOneInput 6 (those, and the two fopens of IN_NAME
      around them) ([oc_mg_fuzz_one]);
    - the adapter (MgP/MgProg): (cfg & 3) + 1 <= 4 calls, so at most 24 ([oc_run_mg]);
    - the driver (MgH/MgMainModel): the sealed open of argv[1], then the run: 25 ([oc_main_model_mg]);
    - the program tree (MgP/MgMain's [prog_mg_s], the tree S9's [tree_of] names): 25 ([oc_prog_mg_s]).
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg GzModelsRS GzOpenMg GzOblMg GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgMainModel MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgR Require Import OCnt.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Submission 5's malloc and the lift to GSt                                 *)
(* ------------------------------------------------------------------------- *)

Section Mal.
Context {CE__ : Ceiling}.

Lemma oc_ev_step : forall e, ocntM (ev_step e) 0.
Proof. intros e. destruct e; unfold ev_step; ocM. Qed.
#[local] Hint Resolve oc_ev_step : ocnt.

Lemma oc_membed : forall {R} (t : stree ev Z R), ocntM (membed t) 0.
Proof. intros R t. induction t as [r|e k IH]; cbn [membed]; ocM. Qed.
#[local] Hint Resolve oc_membed : ocnt.

Lemma oc_raw_malloc : forall n, ocntM (raw_malloc n) 0.
Proof. intros n. unfold raw_malloc. ocM. Qed.

Lemma oc_raw_free : forall p, ocntM (raw_free p) 0.
Proof. intros p. unfold raw_free. ocM. Qed.

Lemma ocntM_lift : forall {A} (c : @M PState A) k, ocntM c k -> ocntM (lift c) k.
Proof.
  intros A c k H s. unfold lift. rewrite <- (Nat.add_0_r k).
  apply ocnt_ebind; [exact (H (gs_p s))| intros x; exact I].
Qed.

End Mal.

#[export] Hint Resolve oc_raw_malloc oc_raw_free : ocnt.
#[export] Hint Extern 1 (ocntM (lift _) _) => apply ocntM_lift : ocnt.

(* ------------------------------------------------------------------------- *)
(* musl's stdio (Spec.Stdio): the driver's stdout and stderr                 *)
(* ------------------------------------------------------------------------- *)

Section Sio.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

Lemma oc_wv_body : forall fd iovs, ocntM (@wv_body St fd iovs) 0.
Proof. intros. unfold wv_body. ocM. Qed.
#[local] Hint Resolve oc_wv_body : ocnt.

Lemma oc_stdio_writev : forall fd buf s, ocntM (@stdio_writev St fd buf s) 0.
Proof. intros. unfold stdio_writev. ocM. Qed.
#[local] Hint Resolve oc_stdio_writev : ocnt.

Lemma oc_upd_so : forall f, ocntM (upd_so get_so set_so f) 0.
Proof. intros. unfold upd_so. ocM. Qed.
#[local] Hint Resolve oc_upd_so : ocnt.

Lemma oc_rd_so : ocntM (rd_so get_so) 0.
Proof. unfold rd_so. ocM. Qed.
#[local] Hint Resolve oc_rd_so : ocnt.

Lemma oc_stdout_stdio_write : forall s, ocntM (stdout_stdio_write get_so set_so s) 0.
Proof. intros. unfold stdout_stdio_write. ocM. Qed.
#[local] Hint Resolve oc_stdout_stdio_write : ocnt.

Lemma oc_stdout_writefn : forall s, ocntM (stdout_writefn get_so set_so s) 0.
Proof. intros. unfold stdout_writefn. ocM. Qed.
#[local] Hint Resolve oc_stdout_writefn : ocnt.

Lemma oc_stdout_towrite : ocntM (stdout_towrite get_so set_so) 0.
Proof. unfold stdout_towrite. ocM. Qed.
#[local] Hint Resolve oc_stdout_towrite : ocnt.

Lemma oc_stdout_fwritex : forall s, ocntM (stdout_fwritex get_so set_so s) 0.
Proof. intros. unfold stdout_fwritex. ocM. Qed.
#[local] Hint Resolve oc_stdout_fwritex : ocnt.

Lemma oc_out_pieces : forall ps, ocntM (out_pieces get_so set_so ps) 0.
Proof. induction ps as [|p ps IH]; cbn [out_pieces]; ocM. Qed.
#[local] Hint Resolve oc_out_pieces : ocnt.

Lemma oc_stdout_vprintf : forall ps, ocntM (stdout_vprintf get_so set_so ps) 0.
Proof. intros. unfold stdout_vprintf. ocM. Qed.

Lemma oc_stdout_exit_flush : ocntM (stdout_exit_flush get_so set_so) 0.
Proof. unfold stdout_exit_flush. ocM. Qed.

Lemma oc_stderr_pieces : forall ps buf, ocntM (@stderr_pieces St buf ps) 0.
Proof. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; ocM. Qed.
#[local] Hint Resolve oc_stderr_pieces : ocnt.

Lemma oc_stderr_fprintf : forall ps, ocntM (@stderr_fprintf St ps) 0.
Proof. intros. unfold stderr_fprintf. ocM. Qed.

Lemma oc_stderr_fwrite : forall s, ocntM (@stderr_fwrite St s) 0.
Proof. intros. unfold stderr_fwrite. ocM. Qed.

Lemma oc_s_diag : forall d, ocntM (@s_diag St d) 0.
Proof. intros d. destruct d; cbn [s_diag]; first [apply oc_stderr_fprintf | apply oc_stderr_fwrite]. Qed.

End Sio.

#[export] Hint Resolve oc_stdout_vprintf oc_stdout_exit_flush oc_stderr_fprintf oc_stderr_fwrite oc_s_diag : ocnt.

(* ------------------------------------------------------------------------- *)
(* The instance's primitives                                                 *)
(* ------------------------------------------------------------------------- *)

Section Inst.
Context {CE__ : Ceiling}.

Lemma oc_pick_z : ocntM pick_z 0.
Proof. unfold pick_z. ocM. Qed.
#[local] Hint Resolve oc_pick_z : ocnt.

Lemma oc_g_malloc : forall n, ocntM (g_malloc n) 0.
Proof. intros. unfold g_malloc. ocM. Qed.
#[local] Hint Resolve oc_g_malloc : ocnt.

Lemma oc_g_free : forall o, ocntM (g_free o) 0.
Proof. intros. unfold g_free. ocM. Qed.
#[local] Hint Resolve oc_g_free : ocnt.

Lemma oc_g_fresh : forall p n, ocntM (g_fresh p n) 0.
Proof. intros. unfold g_fresh. ocM. Qed.
#[local] Hint Resolve oc_g_fresh : ocnt.

Lemma oc_g_sys_writeW : forall fd bs, ocntM (g_sys_writeW fd bs) 0.
Proof. intros. unfold g_sys_writeW. ocM. Qed.

Lemma oc_g_sys_readW : forall fd n, ocntM (g_sys_readW fd n) 0.
Proof. intros. unfold g_sys_readW. ocM. Qed.
#[local] Hint Resolve oc_g_sys_readW : ocnt.

Lemma oc_g_sys_lseekW : forall fd o w, ocntM (g_sys_lseekW fd o w) 0.
Proof. intros. unfold g_sys_lseekW. ocM. Qed.

Lemma oc_g_sys_close : forall fd, ocntM (g_sys_close fd) 0.
Proof. intros. unfold g_sys_close. ocM. Qed.
#[local] Hint Resolve oc_g_sys_close : ocnt.

Lemma oc_g_sys_fcntl : forall fd c a, ocntM (g_sys_fcntl fd c a) 0.
Proof. intros. unfold g_sys_fcntl. ocM. Qed.

Lemma oc_g_unlinkatW : forall p fl, ocntM (g_unlinkatW p fl) 0.
Proof. intros. unfold g_unlinkatW. ocM. Qed.
#[local] Hint Resolve oc_g_unlinkatW : ocnt.

(** The one open of the gz layer and of fopen. *)
Lemma oc_g_sys_openW : forall p fl md, ocntM (g_sys_openW p fl md) 1.
Proof.
  intros. unfold g_sys_openW. apply ocntM_bind0k; [apply ocntM_get|]. intros s. cbv zeta.
  destruct (open_guardW _ _ _); [apply ocntM_unr|].
  apply ocntM_bindk0; [apply ocntM_sys_open|]. intros v. ocM.
Qed.

(** The zlib calls' allocations. *)
Section ZW.
Context {St ptr : Type}.
Variable mal : Z -> @M St (option ptr).
Variable fre : option ptr -> @M St unit.
Variable fresh : ptr -> Z -> @M St (list Z).
Hypothesis Hmal : forall n, ocntM (mal n) 0.
Hypothesis Hfre : forall o, ocntM (fre o) 0.
Hypothesis Hfresh : forall p n, ocntM (fresh p n) 0.

Lemma oc_gd_init2_of : forall l s, ocntM (DInstance.gd_init2_of mal fre fresh l s) 0.
Proof. intros. unfold DInstance.gd_init2_of, DInstance.ofree, DInstance.ofresh. ocM. Qed.

Lemma oc_gd_end_of : forall d, ocntM (DInstance.gd_end_of fre d) 0.
Proof. intros. unfold DInstance.gd_end_of. ocM. Qed.

Lemma oc_gi_init2_of : ocntM (IRealS.gi_init2_of mal fresh) 0.
Proof. unfold IRealS.gi_init2_of. ocM. Qed.

Lemma oc_gi_inflate_of : forall i b a, ocntM (IRealS.gi_inflate_of mal fresh i b a) 0.
Proof. intros. unfold IRealS.gi_inflate_of. ocM. Qed.

Lemma oc_gi_end_of : forall i, ocntM (IRealS.gi_end_of fre i) 0.
Proof. intros. unfold IRealS.gi_end_of. ocM. Qed.
End ZW.

(** The record of the plain instance. *)
Lemma gok_grMg : forall vsnprintf, GOK (gr_opsMg vsnprintf).
Proof.
  intros vsnprintf. constructor; intros; unfold gr_opsMg, gzopsMg;
    cbn [gret gbind gunr gmalloc gfree gfresh gsys_write gsys_read gsys_lseek gsys_close gsys_open gsys_fcntl
         gd_init2 gd_end gi_init2 gi_inflate gi_end].
  - apply ocntM_ret.
  - apply ocntM_bind; assumption.
  - apply ocntM_unr.
  - apply oc_g_malloc.
  - apply oc_g_free.
  - apply oc_g_fresh.
  - apply oc_g_sys_writeW.
  - apply oc_g_sys_readW.
  - apply oc_g_sys_lseekW.
  - apply oc_g_sys_close.
  - apply oc_g_sys_openW.
  - apply oc_g_sys_fcntl.
  - apply (oc_gd_init2_of g_malloc g_free g_fresh oc_g_malloc oc_g_free oc_g_fresh).
  - apply (oc_gd_end_of g_free oc_g_free).
  - apply (oc_gi_init2_of g_malloc g_fresh oc_g_malloc oc_g_fresh).
  - apply (oc_gi_inflate_of g_malloc g_fresh oc_g_malloc oc_g_fresh).
  - apply (oc_gi_end_of g_free oc_g_free).
Qed.

(** musl's stdio on minigzip's FILEs (GzStdioMg). *)
Lemma oc_g_sys_ioctlFW : forall fd, ocntM (g_sys_ioctlFW fd) 0.
Proof. intros. unfold g_sys_ioctlFW. ocM. Qed.
#[local] Hint Resolve oc_g_sys_ioctlFW : ocnt.

Lemma oc_g_sys_readv2W : forall fd a b, ocntM (g_sys_readv2W fd a b) 0.
Proof. intros. unfold g_sys_readv2W. ocM. Qed.
#[local] Hint Resolve oc_g_sys_readv2W : ocnt.

Lemma oc_g_sys_writevFW : forall fd bufs, ocntM (g_sys_writevFW fd bufs) 0.
Proof. intros. unfold g_sys_writevFW. ocM. Qed.
#[local] Hint Resolve oc_g_sys_writevFW : ocnt.

Lemma oc_mg_wvF : forall fd b s, ocntM (mg_wvF fd b s) 0.
Proof. intros. unfold mg_wvF. ocM. Qed.
#[local] Hint Resolve oc_mg_wvF : ocnt.

Lemma oc_mg_fdopen : forall fd wr, ocntM (mg_fdopen fd wr) 0.
Proof. intros. unfold mg_fdopen. ocM. Qed.
#[local] Hint Resolve oc_mg_fdopen : ocnt.

Lemma oc_mg_fopen : forall p wr, ocntM (mg_fopen p wr) 1.
Proof. intros. unfold mg_fopen. apply ocntM_bindk0; [apply oc_g_sys_openW|]. intros fd. ocM. Qed.

Lemma oc_mg_stdio_read : forall f len, ocntM (mg_stdio_read f len) 0.
Proof. intros. unfold mg_stdio_read. ocM. Qed.
#[local] Hint Resolve oc_mg_stdio_read : ocnt.

Lemma oc_mg_fread_loop : forall n f len, ocntM (mg_fread_loop n f len) 0.
Proof. induction n as [|n IH]; intros; cbn [mg_fread_loop]; ocM. Qed.
#[local] Hint Resolve oc_mg_fread_loop : ocnt.

Lemma oc_mg_fread : forall f n, ocntM (mg_fread f n) 0.
Proof. intros. unfold mg_fread. ocM. Qed.

Lemma oc_mg_fwrite : forall f s, ocntM (mg_fwrite f s) 0.
Proof. intros. unfold mg_fwrite. ocM. Qed.

Lemma oc_mg_fclose : forall f, ocntM (mg_fclose f) 0.
Proof. intros. unfold mg_fclose. ocM. Qed.

Lemma oc_mg_perror : forall se msg e, ocntM (mg_perror se msg e) 0.
Proof. intros. unfold mg_perror. ocM. Qed.

(** The driver's pieces at the instance (GzProg). *)
Lemma oc_startup_g : ocntM startup_g 0.
Proof. unfold startup_g. ocM. Qed.

Lemma oc_drv_malloc_g : forall n, ocntM (drv_malloc_g n) 0.
Proof. intros. unfold drv_malloc_g. ocM. Qed.

Lemma oc_drv_free_g : forall p, ocntM (drv_free_g p) 0.
Proof. intros. unfold drv_free_g. ocM. Qed.

Lemma oc_io_diag_g : forall d, ocntM (io_diag io_g d) 0.
Proof. intros. unfold io_g, io_S. cbn [io_diag]. apply oc_s_diag. Qed.

Lemma oc_io_exit_g : ocntM (io_exit io_g) 0.
Proof. unfold io_g, io_S. cbn [io_exit]. apply oc_stdout_exit_flush. Qed.

Lemma oc_emit_out_mg : forall l, ocntM (emit_out_mg l) 0.
Proof. intros. unfold emit_out_mg. apply ocntM_lift. unfold emit_model_mg. ocM. Qed.

End Inst.

#[export] Hint Resolve oc_pick_z oc_g_malloc oc_g_free oc_g_unlinkatW oc_g_sys_close oc_mg_fread oc_mg_fwrite
  oc_mg_fclose oc_mg_perror oc_startup_g oc_drv_malloc_g oc_drv_free_g oc_io_diag_g oc_io_exit_g : ocnt.

(* ------------------------------------------------------------------------- *)
(*        's harness, over any record that meets GOK                         *)
(* ------------------------------------------------------------------------- *)

Section Harness.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Hypothesis HG : GOK gops.
Variable gfuel : nat.
Variable strerror : Z -> list Z.

Lemma oc_mg_error : forall msg, ocntM (mg_error msg) 0.
Proof. intros. unfold mg_error. ocM. Qed.
#[local] Hint Resolve oc_mg_error : ocnt.

Lemma oc_mg_unlink : forall p, ocntM (mg_unlink p) 0.
Proof. intros. unfold mg_unlink. ocM. Qed.
#[local] Hint Resolve oc_mg_unlink : ocnt.

Lemma oc_mg_fopen_at : forall p wr, ocntM (mg_fopen_at p wr) 1.
Proof. intros. unfold mg_fopen_at. apply oc_mg_fopen. Qed.

Lemma oc_mg_compress_loop : forall n fin out, ocntM (mg_compress_loop gops gfuel n fin out) 0.
Proof. induction n as [|n IH]; intros; cbn [mg_compress_loop]; ocM. Qed.
#[local] Hint Resolve oc_mg_compress_loop : ocnt.

Lemma oc_mg_gz_compress : forall n fin out, ocntM (mg_gz_compress gops gfuel n fin out) 0.
Proof. intros. unfold mg_gz_compress. ocM. Qed.
#[local] Hint Resolve oc_mg_gz_compress : ocnt.

Lemma oc_mg_uncompress_loop : forall n fin out, ocntM (mg_uncompress_loop gops gfuel n fin out) 0.
Proof. induction n as [|n IH]; intros; cbn [mg_uncompress_loop]; ocM. Qed.
#[local] Hint Resolve oc_mg_uncompress_loop : ocnt.

Lemma oc_mg_gz_uncompress : forall n fin out, ocntM (mg_gz_uncompress gops gfuel n fin out) 0.
Proof. intros. unfold mg_gz_uncompress, mg_gzu_tail, mg_gzu_end. ocM. Qed.
#[local] Hint Resolve oc_mg_gz_uncompress : ocnt.

Lemma oc_mg_check_loop : forall n d f off, ocntM (mg_check_loop n d f off) 0.
Proof. induction n as [|n IH]; intros; cbn [mg_check_loop]; ocM. Qed.
#[local] Hint Resolve oc_mg_check_loop : ocnt.

Lemma oc_mg_file_compress : forall n mode, ocntM (mg_file_compress gops gfuel strerror n mode) 2.
Proof.
  intros. unfold mg_file_compress. apply (ocntM_bind_le _ _ 1 1); [apply oc_mg_fopen_at| |lia].
  intros [fin|e]; [| ocM].
  apply (ocntM_bind_le _ _ 1 0); [apply (oc_gzopen gops HG)| |lia]. intros out. ocM.
Qed.

Lemma oc_mg_file_uncompress : forall n, ocntM (mg_file_uncompress gops gfuel strerror n) 2.
Proof.
  intros. unfold mg_file_uncompress. apply (ocntM_bind_le _ _ 1 1); [apply (oc_gzopen gops HG)| |lia].
  intros [fin|]; [| ocM].
  apply (ocntM_bind_le _ _ 1 0); [apply oc_mg_fopen_at| |lia]. intros o. ocM.
Qed.

(** One LLVMFuzzerTestOneInput: six opens. *)
Lemma oc_mg_fuzz_one : forall d, ocntM (mg_fuzz_one gops gfuel strerror d) 6.
Proof.
  intros d. unfold mg_fuzz_one. destruct (_ || _); [apply ocntM_ret|]. cbv zeta.
  apply (ocntM_bind_le _ _ 1 5); [apply oc_mg_fopen_at| |lia].
  intros [f|e]; [| ocM].
  apply ocntM_bind0k; [ocM|]. intros [w f']. cbv beta iota.
  apply ocntM_bind0k; [ocM|]. intros _.
  apply ocntM_bind0k; [ocM|]. intros r.
  apply ocntM_bind0k; [ocM|]. intros _.
  apply (ocntM_bind_le _ _ 2 3); [apply oc_mg_file_compress| |lia]. intros rc.
  (* mgz-ag1: the fixed harness (20a1fa55) reads back only after file_uncompress returned 0 *)
  cbv beta. destruct (rc =? 0); [| apply ocntM_ret].
  apply (ocntM_bind_le _ _ 2 1); [apply oc_mg_file_uncompress| |lia]. intros ru.
  cbv beta. destruct (ru =? 0); [| apply ocntM_ret].
  apply (ocntM_bind_le _ _ 1 0); [apply oc_mg_fopen_at| |lia]. intros o2. ocM.
Qed.

Variable out : list Z -> M GSt unit.
Hypothesis HO : forall l, ocntM (out l) 0.

Lemma oc_run_calls_mg : forall n d bad, ocntM (run_calls_mg gops gfuel strerror out d n bad) (6 * n).
Proof.
  induction n as [|n IH]; intros d bad; cbn [run_calls_mg]; [apply ocntM_ret|].
  apply (ocntM_bind_le _ _ 6 (6 * n)); [apply oc_mg_fuzz_one| |lia]. intros rc.
  apply ocntM_bind0k; [apply HO|]. intros _. apply IH.
Qed.

Lemma calls_le : forall c, (Z.to_nat (Z.land c 3 + 1) <= 4)%nat.
Proof.
  intros c. change 3 with (Z.ones 2). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound c (2 ^ 2) ltac:(lia)). lia.
Qed.

(** The adapter: at most four calls. *)
Lemma oc_target_run_mg : forall d cfg, ocntM (target_run_mg gops gfuel strerror out d cfg) 24.
Proof.
  intros d cfg. unfold target_run_mg. cbv zeta.
  apply ocntM_bind0k; [ocM|]. intros [owned|]; [| apply ocntM_ret].
  set (c := match cfg with [] => 0 | b :: _ => b end).
  apply (ocntM_bind_le _ _ (6 * Z.to_nat (Z.land c 3 + 1)) 0); [apply oc_run_calls_mg| |].
  - intros bad. ocM.
  - pose proof (calls_le c). lia.
Qed.

Lemma oc_run_mg : forall cfg payload, ocntM (run_mg gops gfuel strerror out cfg payload) 24.
Proof. intros. unfold run_mg. apply oc_target_run_mg. Qed.

End Harness.

(* ------------------------------------------------------------------------- *)
(* The driver and the program                                                *)
(* ------------------------------------------------------------------------- *)

Section Drv.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> M St unit.
Variable run : Z -> list Z -> M St Z.
Variable alloc_count : M St Z.
Variable k : nat.
Hypothesis Hdiag : forall d, ocntM (io_diag io d) 0.
Hypothesis Hmal : forall n, ocntM (drv_malloc n) 0.
Hypothesis Hfree : forall p, ocntM (drv_free p) 0.
Hypothesis Hinit : forall b, ocntM (alloc_init b) 0.
Hypothesis Hrun : forall c p, ocntM (run c p) k.
Hypothesis Hcount : ocntM alloc_count 0.

Lemma oc_read_loop_body : forall fd path st, ocntM (read_loop_body io drv_malloc drv_free read_stage fd path st) 0.
Proof. intros. unfold read_loop_body. ocM. Qed.
#[local] Hint Resolve oc_read_loop_body : ocnt.

(** The driver's sealed open of argv[1]. *)
Lemma oc_read_all_mg : forall path, ocntM (read_all_mg io drv_malloc drv_free read_stage path) 1.
Proof.
  intros. unfold read_all_mg. apply ocntM_bindk0; [apply ocntM_sys_open|]. intros r. ocM.
Qed.

Lemma oc_main_model_mg : forall argv,
  ocntM (main_model_mg io drv_malloc drv_free read_stage alloc_init run alloc_count argv) (1 + k).
Proof.
  intros argv. unfold main_model_mg. destruct (negb _).
  { apply (ocntM_bind_le _ _ 0 0); [apply Hdiag| intros; apply ocntM_ret| lia]. }
  apply (ocntM_bind_le _ _ 1 k); [apply oc_read_all_mg| |lia].
  intros [|buf content]; [apply ocntM_ret|]. cbv zeta.
  destruct (_ <? _).
  { apply (ocntM_bind_le _ _ 0 0); [apply Hdiag| intros; ocM| lia]. }
  destruct (_ <? _).
  { apply (ocntM_bind_le _ _ 0 0); [apply Hdiag| intros; ocM| lia]. }
  apply ocntM_bind0k; [apply Hinit|]. intros _.
  apply ocntM_bindk0; [apply Hrun|]. intros status. ocM.
Qed.

End Drv.

Section Prog.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Hypothesis HG : GOK gops.
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Variable out : list Z -> M GSt unit.
Hypothesis HO : forall l, ocntM (out l) 0.

Lemma oc_prog_with_rs : forall rstage argv,
  ocntM (prog_with_rs (run_mg gops gfuel strerror out) rstage argv) 25.
Proof.
  intros. unfold prog_with_rs. apply ocntM_bind0k; [apply oc_startup_g|]. intros _.
  apply ocntM_bindk0.
  - apply (oc_main_model_mg io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) (run_mg gops gfuel strerror out)
             (mret 0) 24 oc_io_diag_g oc_drv_malloc_g oc_drv_free_g (fun _ => ocntM_ret _ _)
             (oc_run_mg gops HG gfuel strerror out HO) (ocntM_ret _ _)).
  - intros code. unfold exit_model. ocM.
Qed.

(** THE PROGRAM TREE: at most 25 opens on any branch. *)
Theorem oc_prog_mg_s : forall segs rstage mo argv, ocnt (prog_mg_s gops gfuel strerror out segs rstage mo argv) 25.
Proof.
  intros. unfold prog_mg_s, prog_rs. rewrite <- (Nat.add_0_r 25).
  apply ocnt_ebind; [apply oc_prog_with_rs| intros [[] s]].
Qed.

End Prog.
