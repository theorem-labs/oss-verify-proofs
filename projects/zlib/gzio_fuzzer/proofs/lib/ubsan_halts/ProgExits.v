(* SPDX-License-Identifier: MIT *)
(** * ProgExits — gzio_fuzzer's program model (UBSan build) exits only with status 0 or 2

    Every exit node of [GzInst.GzProg.prog_g] is the one [Driver.exit_model] makes, and the code it passes is the
    value of [Driver.main_model]: 2 when the driver refuses the input, else the value of [GzProg.run_g] (the
    patched adapter's [target_run_p]: 0, or 2 when it cannot allocate the payload; [GzLibOk.target_run_p_ok]) or
    the allocation count (0 in this model).  No other computation of the program makes an exit node: the
    driver's and the instance's effects ([GzInst.GzSt]: allocator, system calls, stack cells; the adapter's line)
    are proved here, and the zlib calls the instance takes as parameters ([d_init2], [d_end], [i_init2],
    [i_inflate], [i_end]) are premises, discharged at gzio's models in [ModelsOk].  Proved through [ExitsIn.mok],
    as example_dict_fuzzer's lib/ubsan_halts/ProgExits. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad STree Malloc Stdio Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUD Require Import UDrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts Require Import ExitsIn GzLibOk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Create HintDb mokdb_gzp.

(* The specification monad, by its full name: another [M] may be in scope after these imports. *)
Local Notation MM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Monad.M (only parsing).

Ltac mok_hint := apply mok_mono_t; [ solve [ eauto 2 with mokdb_gzp ] | mok_true ].
Ltac mok_auto := repeat first [ mok_step | mok_hint ].

(** ** Standard output and standard error *)
Section StdioOk.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable P : Z -> Prop.

Lemma stdio_writev_ok : forall fd buf s, mok P (fun _ => True) (@stdio_writev St fd buf s).
Proof. intros fd buf s. unfold stdio_writev, wv_body. mok_auto. Qed.
#[local] Hint Resolve stdio_writev_ok : mokdb_gzp.

Lemma stdout_fwritex_ok : forall s, mok P (fun _ => True) (stdout_fwritex get_so set_so s).
Proof.
  intros s. unfold stdout_fwritex, stdout_towrite, stdout_writefn, stdout_stdio_write, upd_so, rd_so. mok_auto.
Qed.
#[local] Hint Resolve stdout_fwritex_ok : mokdb_gzp.

Lemma out_pieces_ok : forall ps, mok P (fun _ => True) (out_pieces get_so set_so ps).
Proof. induction ps as [|p ps IH]; cbn [out_pieces]; mok_auto. Qed.
#[local] Hint Resolve out_pieces_ok : mokdb_gzp.

Lemma stdout_vprintf_ok : forall ps, mok P (fun _ => True) (stdout_vprintf get_so set_so ps).
Proof. intros ps. unfold stdout_vprintf, stdout_towrite, upd_so. mok_auto. Qed.

Lemma stdout_exit_flush_ok : mok P (fun _ => True) (stdout_exit_flush get_so set_so).
Proof. unfold stdout_exit_flush, stdout_writefn, stdout_stdio_write, upd_so, rd_so. mok_auto. Qed.

Lemma stderr_pieces_ok : forall ps buf, mok P (fun _ => True) (@stderr_pieces St buf ps).
Proof. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; mok_auto. Qed.
#[local] Hint Resolve stderr_pieces_ok : mokdb_gzp.

Lemma stderr_fprintf_ok : forall ps, mok P (fun _ => True) (@stderr_fprintf St ps).
Proof. intros ps. unfold stderr_fprintf. mok_auto. Qed.

Lemma stderr_fwrite_ok : forall s, mok P (fun _ => True) (@stderr_fwrite St s).
Proof. intros s. unfold stderr_fwrite. mok_auto. Qed.
#[local] Hint Resolve stderr_fprintf_ok stderr_fwrite_ok : mokdb_gzp.

Lemma s_diag_ok : forall d, mok P (fun _ => True) (@s_diag St d).
Proof. intros d. unfold s_diag. mok_auto. Qed.

End StdioOk.
#[export] Hint Resolve stdio_writev_ok stdout_fwritex_ok out_pieces_ok stdout_vprintf_ok stdout_exit_flush_ok
  stderr_pieces_ok stderr_fprintf_ok stderr_fwrite_ok s_diag_ok : mokdb_gzp.

(** ** The allocator of [Spec.Prog], and the instance's effects ([GzInst.GzSt]) *)
Section InstOk.
Context {CE__ : Ceiling}.
Variable P : Z -> Prop.

Lemma ev_step_ok : forall e, mok P (fun _ => True) (ev_step e).
Proof. intros e. unfold ev_step. mok_auto. Qed.
#[local] Hint Resolve ev_step_ok : mokdb_gzp.

Lemma membed_ok : forall {R} (t : stree ev Z R), mok P (fun _ => True) (membed t).
Proof. intros R t. induction t as [r|e k IH]; cbn [membed]; mok_auto. Qed.
#[local] Hint Resolve membed_ok : mokdb_gzp.

Lemma raw_malloc_ok : forall n, mok P (fun _ => True) (raw_malloc n).
Proof. intros n. unfold raw_malloc. mok_auto. Qed.

Lemma raw_free_ok : forall p, mok P (fun _ => True) (raw_free p).
Proof. intros p. unfold raw_free. mok_auto. Qed.
#[local] Hint Resolve raw_malloc_ok raw_free_ok : mokdb_gzp.

Lemma lift_ok : forall {A} (Q : A -> Prop) (c : MM PState A), mok P Q c -> mok P Q (lift c).
Proof.
  intros A Q c H s. unfold lift.
  apply (tok_ebind P (fun p => Q (fst p))); [exact (H (gs_p s)) |].
  intros [a p] Ha. cbn in *. exact Ha.
Qed.
#[local] Hint Resolve lift_ok : mokdb_gzp.

Lemma pick_z_ok : mok P (fun _ => True) pick_z.
Proof. unfold pick_z. mok_auto. Qed.
#[local] Hint Resolve pick_z_ok : mokdb_gzp.

Lemma g_malloc_ok : forall n, mok P (fun _ => True) (g_malloc n).
Proof. intros n. unfold g_malloc. mok_auto. Qed.
Lemma g_free_ok : forall o, mok P (fun _ => True) (g_free o).
Proof. intros o. unfold g_free. mok_auto. Qed.
Lemma g_fresh_ok : forall p n, mok P (fun _ => True) (g_fresh p n).
Proof. intros p n. unfold g_fresh. mok_auto. Qed.
Lemma g_sys_write_ok : forall fd bs, mok P (fun _ => True) (g_sys_write fd bs).
Proof. intros. unfold g_sys_write. mok_auto. Qed.
Lemma g_sys_read_ok : forall fd n, mok P (fun _ => True) (g_sys_read fd n).
Proof. intros. unfold g_sys_read. mok_auto. Qed.
Lemma g_sys_lseek_ok : forall fd off wh, mok P (fun _ => True) (g_sys_lseek fd off wh).
Proof. intros. unfold g_sys_lseek. mok_auto. Qed.
Lemma g_sys_close_ok : forall fd, mok P (fun _ => True) (g_sys_close fd).
Proof. intros. unfold g_sys_close. mok_auto. Qed.
Lemma g_sys_open_ok : forall path fl md, mok P (fun _ => True) (g_sys_open path fl md).
Proof. intros. unfold g_sys_open, GzioNodes.open_node. mok_auto. Qed.
Lemma g_sys_fcntl_ok : forall fd cmd arg, mok P (fun _ => True) (g_sys_fcntl fd cmd arg).
Proof. intros. unfold g_sys_fcntl. mok_auto. Qed.
Lemma g_unlinkat_ok : forall path fl, mok P (fun _ => True) (g_unlinkat path fl).
Proof. intros. unfold g_unlinkat. mok_auto. Qed.
Lemma g_vla_open_ok : forall i, mok P (fun _ => True) (g_vla_open i).
Proof. intros. unfold g_vla_open. mok_auto. Qed.
Lemma g_vla_close_ok : mok P (fun _ => True) g_vla_close.
Proof. unfold g_vla_close. mok_auto. Qed.
Lemma emit_out_ok : forall l, mok P (fun _ => True) (emit_out l).
Proof.
  intros l. unfold emit_out. apply lift_ok. unfold emit_model.
  destruct (list_eq_dec Z.eq_dec l [48; 10]); [apply stdout_vprintf_ok|].
  destruct (list_eq_dec Z.eq_dec l [45; 49; 10]); [apply stdout_vprintf_ok| apply mok_unr].
Qed.

End InstOk.

(** ** The patched adapter at the instance's records, for any zlib calls with the exit fact *)
Section RunOk.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable P : Z -> Prop.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> MM GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> MM GSt Z.
Variable i_init2 : MM GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> MM GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> MM GSt Z.
Variable gfuel : nat.
Hypothesis MOK_DI2 : forall l s, mok P (fun _ => True) (d_init2 l s).
Hypothesis MOK_DEND : forall d, mok P (fun _ => True) (d_end d).
Hypothesis MOK_II2 : mok P (fun _ => True) i_init2.
Hypothesis MOK_IINF : forall i inb ao, mok P (fun _ => True) (i_inflate i inb ao).
Hypothesis MOK_IEND : forall i, mok P (fun _ => True) (i_end i).

Local Notation GOPS := (ggops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

Lemma run_g_ok : forall cfg payload, mok P (fun r => r = 0 \/ r = 2) (run_g GOPS ghops gfuel cfg payload).
Proof.
  intros cfg payload. unfold run_g.
  eapply target_run_p_ok.
  all: cbn [gmalloc gfree gfresh gsys_write gsys_read gsys_lseek gsys_close gsys_open gsys_fcntl gd_init2 gd_end
            gi_init2 gi_inflate gi_end gbind gret gunr h_stdout h_unlinkat h_vla_open h_vla_close ggops gzops ghops
            hzops].
  (* one premise per effect: picked by its head, so no lemma is tried against another effect *)
  all: intros;
       lazymatch goal with
       | |- _ = _ => reflexivity
       | |- mok _ _ (g_malloc _) => apply g_malloc_ok
       | |- mok _ _ (g_free _) => apply g_free_ok
       | |- mok _ _ (g_fresh _ _) => apply g_fresh_ok
       | |- mok _ _ (g_sys_write _ _) => apply g_sys_write_ok
       | |- mok _ _ (g_sys_read _ _) => apply g_sys_read_ok
       | |- mok _ _ (g_sys_lseek _ _ _) => apply g_sys_lseek_ok
       | |- mok _ _ (g_sys_close _) => apply g_sys_close_ok
       | |- mok _ _ (g_sys_open _ _ _) => apply g_sys_open_ok
       | |- mok _ _ (g_sys_fcntl _ _ _) => apply g_sys_fcntl_ok
       | |- mok _ _ (d_init2 _ _) => apply MOK_DI2
       | |- mok _ _ (d_end _) => apply MOK_DEND
       | |- mok _ _ i_init2 => exact MOK_II2
       | |- mok _ _ (i_inflate _ _ _) => apply MOK_IINF
       | |- mok _ _ (i_end _) => apply MOK_IEND
       | |- mok _ _ (emit_out _) => apply emit_out_ok
       | |- mok _ _ (g_unlinkat _ _) => apply g_unlinkat_ok
       | |- mok _ _ (g_vla_open _) => apply g_vla_open_ok
       | |- mok _ _ g_vla_close => apply g_vla_close_ok
       end.
Qed.

End RunOk.

(** ** The program of [GzInst.GzProg] *)
Section ProgOk.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> MM GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> MM GSt Z.
Variable i_init2 : MM GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> MM GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> MM GSt Z.
Variable gfuel : nat.
Hypothesis MOK_DI2 : forall l s, mok okr_code (fun _ => True) (d_init2 l s).
Hypothesis MOK_DEND : forall d, mok okr_code (fun _ => True) (d_end d).
Hypothesis MOK_II2 : mok okr_code (fun _ => True) i_init2.
Hypothesis MOK_IINF : forall i inb ao, mok okr_code (fun _ => True) (i_inflate i inb ao).
Hypothesis MOK_IEND : forall i, mok okr_code (fun _ => True) (i_end i).

Local Notation GOPS := (ggops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

Lemma io_g_diag_ok : forall d, mok okr_code (fun _ => True) (io_diag io_g d).
Proof. intros d. unfold io_g. cbn [io_diag io_S]. apply s_diag_ok. Qed.

Lemma io_g_exit_ok : mok okr_code (fun _ => True) (io_exit io_g).
Proof. unfold io_g. cbn [io_exit io_S]. apply stdout_exit_flush_ok. Qed.

Lemma drv_malloc_g_ok : forall n, mok okr_code (fun _ => True) (drv_malloc_g n).
Proof. intros n. unfold drv_malloc_g. apply lift_ok. apply raw_malloc_ok. Qed.

Lemma drv_free_g_ok : forall p, mok okr_code (fun _ => True) (drv_free_g p).
Proof. intros p. unfold drv_free_g. apply lift_ok. apply raw_free_ok. Qed.

Lemma run_g_okr : forall cfg payload, mok okr_code (fun r => r = 0 \/ r = 2) (run_g GOPS ghops gfuel cfg payload).
Proof. intros. apply run_g_ok; assumption. Qed.

#[local] Hint Resolve io_g_diag_ok io_g_exit_ok drv_malloc_g_ok drv_free_g_ok : mokdb_gzp.

Ltac main_step :=
  first [
    lazymatch goal with
    | |- mok _ _ (mbind (run_g _ _ _ _ _) _) =>
        apply (mok_bind okr_code (fun r => r = 0 \/ r = 2)); [ apply run_g_okr | intros ? ? ]
    | |- mok _ (fun c => c = 0 \/ c = 2) (mbind (if _ then _ else _) _) =>
        apply (mok_bind okr_code (fun r : Z => r = 0 \/ r = 2)); [ | intros ? ? ]
    end
  | mok_step
  | mok_hint ].

Lemma main_g_ok : forall rstage argv,
  mok okr_code (fun c => c = 0 \/ c = 2)
      (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) (run_g GOPS ghops gfuel) (mret 0) argv).
Proof.
  intros rstage argv. unfold main_model, read_all, read_loop_body.
  repeat main_step.
Qed.

Lemma prog_with_g_ok : forall rstage argv, mok okr_code (fun _ => True) (prog_with_g GOPS ghops gfuel rstage argv).
Proof.
  intros rstage argv. unfold prog_with_g.
  apply mok_bind_t; [ unfold startup_g; mok_auto | intros _; cbv beta ].
  apply (mok_bind okr_code (fun c => c = 0 \/ c = 2)); [ apply main_g_ok | intros c Hc; cbv beta ].
  unfold exit_model. apply mok_bind_t; [ apply io_g_exit_ok | intros _; cbv beta ].
  apply mok_sys; [ exact Hc | mok_true ].
Qed.

Theorem prog_g_exits_okr : forall segs rstage mo argv, texits_in okr_code (prog_g GOPS ghops gfuel segs rstage mo argv).
Proof.
  intros segs rstage mo argv. unfold prog_g.
  apply (texits_ebind okr_code (fun _ => True)); [ apply prog_with_g_ok | ].
  intros [e s] _. destruct e.
Qed.

End ProgOk.
