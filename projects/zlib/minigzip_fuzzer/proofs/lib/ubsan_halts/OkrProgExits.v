(** * OkrProgExits — minigzip_fuzzer's program tree exits only with status 0 or 2

    [prog_mg_exits_okr]: every exit node of MgP/MgProg's [prog_mg] at minigzip's operation record
    (GzInst/GzOpsMg's [gr_opsMg]) exits with 0 or 2 ([OkrExitsIn.texits_in okr_code]).  The only exit node of the
    program is Spec/Driver's [exit_model] at the code Spec/Driver's [main_model] returns: 2 for a refused argument
    list or input file, else the code of minigzip's run (MgP/MgProg's [target_run_mg]): 2 when the payload's malloc
    fails, else 0, because every LLVMFuzzerTestOneInput returns 0 (MgH/MgHarness's [mg_fuzz_one] returns 0 on every
    path), and the alloc counter of this driver is 0.  Every other computation of the program has the exit fact with
    no postcondition: its own lemma for each loop, and OkrExitsIn's [mok_step] for the rest. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode Ceiling Stage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzModelsRS GzOpsMg GzStdioMg GzProg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts Require Import OkrExitsIn OkrGzMok.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation P := okr_code.

(** A computation on submission 5's [PState], run on [gs_p]. *)
Lemma mok_lift : forall {A} (Q : A -> Prop) (c : M PState A), mok P Q c -> mok P Q (lift c).
Proof.
  intros A Q c H s. unfold lift.
  apply (tok_ebind P (fun p => Q (fst p))); [exact (H (gs_p s))|].
  intros [a p] Ha. cbn [tok fst]. exact Ha.
Qed.

Create HintDb okr_c.

Local Ltac okr_c :=
  repeat (first [ mok_step
                | apply mok_lift
                | (eapply mok_mono_t; [ solve [ eauto 2 with okr_c ] | intros; exact I ])
                | solve [ eauto 2 with okr_c ]
                | (match goal with IH : _ |- mok _ _ _ => solve [ eapply IH ] end)
                | okr_unfold ]).

(** ** The stdio loops *)

Lemma ok_stderr_pieces : forall St buf ps, mok P (fun _ => True) (@stderr_pieces St buf ps).
Proof. intros St buf ps. revert buf. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; okr_c. Qed.
#[export] Hint Resolve ok_stderr_pieces : okr_c.

Lemma ok_out_pieces : forall St get_so set_so ps, mok P (fun _ => True) (@out_pieces St get_so set_so ps).
Proof. intros St get_so set_so ps. induction ps as [|p ps IH]; cbn [out_pieces]; okr_c. Qed.
#[export] Hint Resolve ok_out_pieces : okr_c.

(** The allocator's event trees, run on [PState] (Spec/Prog's [membed]). *)
Lemma ok_membed : forall {CE__ : Ceiling} R (t : STree.stree Malloc.ev Z R), mok P (fun _ => True) (membed t).
Proof. intros CE__ R t. induction t as [r|e k IH]; cbn [membed]; okr_c. Qed.
#[export] Hint Resolve ok_membed : okr_c.

Section Inst.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

(** ** minigzip's operation record *)

Local Notation OPS := (gr_opsMg vsnprintf).

Lemma ok_mg_gbind : forall A B (Q : B -> Prop) (m : M GSt A) (f : A -> M GSt B),
  mok P (fun _ => True) m -> (forall a, mok P Q (f a)) -> mok P Q (gbind OPS m f).
Proof. intros A B Q m f H1 H2. cbn [gbind gr_opsMg gzopsMg]. apply mok_bind_t; assumption. Qed.

Lemma ok_mg_gret : forall A (Q : A -> Prop) (a : A), Q a -> mok P Q (gret OPS a).
Proof. intros A Q a H. cbn [gret gr_opsMg gzopsMg]. apply mok_ret; assumption. Qed.

Lemma ok_mg_gunr : forall A (Q : A -> Prop), mok P Q (@gunr _ _ _ _ OPS A).
Proof. intros A Q. cbn [gunr gr_opsMg gzopsMg]. apply mok_unr. Qed.

Local Ltac okr_prim_goal :=
  intros; cbn [gmalloc gfree gfresh gsys_write gsys_read gsys_lseek gsys_close gsys_open gsys_fcntl gd_init2 gd_end
              gi_init2 gi_inflate gi_end gr_opsMg gzopsMg]; okr_c.

Lemma ok_mg_gmalloc : forall n, mok P (fun _ => True) (gmalloc OPS n).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gfree : forall p, mok P (fun _ => True) (gfree OPS p).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gfresh : forall p n, mok P (fun _ => True) (gfresh OPS p n).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gsys_write : forall fd bs, mok P (fun _ => True) (gsys_write OPS fd bs).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gsys_read : forall fd n, mok P (fun _ => True) (gsys_read OPS fd n).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gsys_lseek : forall fd off wh, mok P (fun _ => True) (gsys_lseek OPS fd off wh).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gsys_close : forall fd, mok P (fun _ => True) (gsys_close OPS fd).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gsys_open : forall path fl md, mok P (fun _ => True) (gsys_open OPS path fl md).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gsys_fcntl : forall fd c a, mok P (fun _ => True) (gsys_fcntl OPS fd c a).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gd_init2 : forall l s, mok P (fun _ => True) (gd_init2 OPS l s).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gd_end : forall d, mok P (fun _ => True) (gd_end OPS d).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gi_init2 : mok P (fun _ => True) (gi_init2 OPS).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gi_inflate : forall i inb ao, mok P (fun _ => True) (gi_inflate OPS i inb ao).
Proof. okr_prim_goal. Qed.
Lemma ok_mg_gi_end : forall i, mok P (fun _ => True) (gi_end OPS i).
Proof. okr_prim_goal. Qed.

Local Ltac okr_ops_hyps :=
  first [ exact ok_mg_gbind | exact ok_mg_gret | exact ok_mg_gunr | exact ok_mg_gmalloc | exact ok_mg_gfree
        | exact ok_mg_gfresh | exact ok_mg_gsys_write | exact ok_mg_gsys_read | exact ok_mg_gsys_lseek
        | exact ok_mg_gsys_close | exact ok_mg_gsys_open | exact ok_mg_gsys_fcntl | exact ok_mg_gd_init2
        | exact ok_mg_gd_end | exact ok_mg_gi_init2 | exact ok_mg_gi_inflate | exact ok_mg_gi_end | exact O ].

Variable gfuel : nat.

Lemma ok_mg_gzopen : forall path mode, mok P (fun _ => True) (gzopen OPS path mode).
Proof. intros. eapply ok_gzopen. all: okr_ops_hyps. Qed.
Lemma ok_mg_gzread : forall f len, mok P (fun _ => True) (gzread OPS gfuel f len).
Proof. intros. eapply ok_gzread. all: okr_ops_hyps. Qed.
Lemma ok_mg_gzwrite : forall f buf len, mok P (fun _ => True) (gzwrite OPS gfuel f buf len).
Proof. intros. eapply ok_gzwrite. all: okr_ops_hyps. Qed.
Lemma ok_mg_gzclose : forall f, mok P (fun _ => True) (gzclose OPS gfuel f).
Proof. intros. eapply ok_gzclose. all: okr_ops_hyps. Qed.

#[local] Hint Resolve ok_mg_gmalloc ok_mg_gfree ok_mg_gzopen ok_mg_gzread ok_mg_gzwrite ok_mg_gzclose : okr_c.

(** ** The harness *)

Variable strerror : Z -> list Z.

Lemma ok_mg_fread_loop : forall fuel f len, mok P (fun _ => True) (mg_fread_loop fuel f len).
Proof. induction fuel as [|fuel IH]; intros; cbn [mg_fread_loop]; okr_c. Qed.
#[local] Hint Resolve ok_mg_fread_loop : okr_c.

Lemma ok_mg_compress_loop : forall fuel fin out, mok P (fun _ => True) (mg_compress_loop OPS gfuel fuel fin out).
Proof. induction fuel as [|fuel IH]; intros; cbn [mg_compress_loop]; okr_c. Qed.
#[local] Hint Resolve ok_mg_compress_loop : okr_c.

Lemma ok_mg_uncompress_loop : forall fuel fin out, mok P (fun _ => True) (mg_uncompress_loop OPS gfuel fuel fin out).
Proof. induction fuel as [|fuel IH]; intros; cbn [mg_uncompress_loop]; okr_c. Qed.
#[local] Hint Resolve ok_mg_uncompress_loop : okr_c.

Lemma ok_mg_check_loop : forall fuel d f off, mok P (fun _ => True) (mg_check_loop fuel d f off).
Proof. induction fuel as [|fuel IH]; intros; cbn [mg_check_loop]; okr_c. Qed.
#[local] Hint Resolve ok_mg_check_loop : okr_c.

(** LLVMFuzzerTestOneInput returns 0 on every path. *)
Lemma ok_mg_fuzz_one : forall d, mok P (fun r => r = 0) (mg_fuzz_one OPS gfuel strerror d).
Proof. intros. okr_c. Qed.

Variable out : list Z -> M GSt unit.
Hypothesis HOUT : forall l, mok P (fun _ => True) (out l).

(** No call is judged bad: every call returned 0. *)
Lemma ok_run_calls_mg : forall n d, mok P (fun b => b = false) (run_calls_mg OPS gfuel strerror out d n false).
Proof.
  induction n as [|n IH]; intros d; cbn [run_calls_mg].
  - apply mok_ret. reflexivity.
  - apply (mok_bind P (fun r => r = 0)); [apply ok_mg_fuzz_one|]. intros rc ->.
    apply mok_bind_t; [apply HOUT|]. intros _. cbn [orb negb Z.eqb]. apply IH.
Qed.

(** The adapter returns 0 or 2. *)
Lemma ok_target_run_mg : forall d cfg, mok P P (target_run_mg OPS gfuel strerror out d cfg).
Proof.
  intros d cfg. unfold target_run_mg. cbv zeta.
  apply mok_bind_t.
  - destruct (zlen d =? 0); okr_c.
  - intros [owned|]; [|apply mok_ret; right; reflexivity].
    apply (mok_bind P (fun b => b = false)); [apply ok_run_calls_mg|]. intros bad ->.
    apply mok_bind_t; [apply ok_mg_gfree|]. intros _. apply mok_ret. left; reflexivity.
Qed.

Lemma ok_run_mg : forall cfg payload, mok P P (run_mg OPS gfuel strerror out cfg payload).
Proof. intros. unfold run_mg. apply ok_target_run_mg. Qed.

End Inst.

(** ** The driver *)

Lemma ok_drv_malloc_g : forall {CE__ : Ceiling} n, mok P (fun _ => True) (drv_malloc_g n).
Proof. intros. okr_c. Qed.
Lemma ok_drv_free_g : forall {CE__ : Ceiling} p, mok P (fun _ => True) (drv_free_g p).
Proof. intros. okr_c. Qed.
Lemma ok_io_diag_g : forall {CE__ : Ceiling} d, mok P (fun _ => True) (io_diag io_g d).
Proof. intros. cbn [io_diag io_g io_S]. okr_c. Qed.
Lemma ok_io_exit_g : forall {CE__ : Ceiling}, mok P (fun _ => True) (io_exit io_g).
Proof. intros. cbn [io_exit io_g io_S]. okr_c. Qed.
#[export] Hint Resolve ok_drv_malloc_g ok_drv_free_g ok_io_diag_g ok_io_exit_g : okr_c.

Local Ltac okr_dif := match goal with |- mok _ _ (if ?b then _ else _) => destruct b end.

(** main returns 2 or the run's code; the alloc counter of this driver is 0. *)
Lemma ok_main_model : forall {CE__ : Ceiling} rstage (run : Z -> list Z -> M GSt Z) argv,
  (forall cfg payload, mok P P (run cfg payload)) ->
  mok P P (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv).
Proof.
  intros CE__ rstage run argv HRUN. unfold main_model.
  okr_dif.
  { apply mok_bind_t; [apply ok_io_diag_g|]. intros _. apply mok_ret. right; reflexivity. }
  apply mok_bind_t; [unfold read_all; okr_c|]. intros [|buf content]; [apply mok_ret; right; reflexivity|].
  cbv zeta.
  okr_dif.
  { apply mok_bind_t; [apply ok_io_diag_g|]. intros _. apply mok_bind_t; [apply ok_drv_free_g|]. intros _.
    apply mok_ret. right; reflexivity. }
  okr_dif.
  { apply mok_bind_t; [apply ok_io_diag_g|]. intros _. apply mok_bind_t; [apply ok_drv_free_g|]. intros _.
    apply mok_ret. right; reflexivity. }
  apply mok_bind_t; [apply mok_ret; exact I|]. intros _.
  apply (mok_bind P P); [apply HRUN|]. intros status Hs.
  apply (mok_bind P P).
  - okr_dif.
    + apply mok_bind_ret. apply mok_ret. left. vm_compute. reflexivity.
    + apply mok_ret. exact Hs.
  - intros status' Hs'. apply mok_bind_t; [apply ok_drv_free_g|]. intros _. apply mok_ret. exact Hs'.
Qed.

(** ** The program *)

Lemma ok_emit_out_mg : forall {CE__ : Ceiling} l, mok P (fun _ => True) (emit_out_mg l).
Proof. intros. okr_c. Qed.

Theorem prog_mg_exits_okr_at : forall vsnprintf gfuel (CE__ : Ceiling) segs rstage mo argv,
  texits_in okr_code (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs rstage mo argv).
Proof.
  intros vsnprintf gfuel CE__ segs rstage mo argv.
  unfold prog_mg, prog_r.
  assert (HP : mok P (fun _ => True)
                 (prog_with_r (run_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg) rstage (argv_Z argv))).
  { unfold prog_with_r.
    apply mok_bind_t; [unfold startup_g; okr_c|]. intros _.
    apply (mok_bind P P).
    - apply ok_main_model. intros cfg payload. apply ok_run_mg. apply ok_emit_out_mg.
    - intros code Hc. unfold exit_model. apply mok_bind_t; [apply ok_io_exit_g|]. intros _.
      apply mok_sys; [exact Hc | intros rsp a _; exact I]. }
  apply (texits_ebind P (fun _ => True)); [exact (HP _) | intros [[] _]].
Qed.

(** At the Plain build's read stage (the form OkrHaltsP's [HEXITS] takes). *)
Theorem prog_mg_exits_okr : forall vsnprintf gfuel (CE__ : Ceiling) segs mo argv,
  texits_in okr_code (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo argv).
Proof. intros. apply prog_mg_exits_okr_at. Qed.
