(** * MgP.MgMain — minigzip's program model over the sealed main model (            , 2026-11-03; TL 19:05Z item 2 (ii))

    The driver opens seal(argv[1]) (       's MgH/MgMainModel: [read_all_mg], [main_model_mg]).
    - [seal_noslash]: seal leaves a name with no slash alone.  A valid input's argv[1] has none ([path_okZ], which
      MDriver's [md_argv_Z_paths] gives from [valid_argv]), so on every valid input the sealed model IS the old one:
      [read_all_mg_ok], [main_model_mg_ok].
    - [prog_with_rs] / [prog_rs]: MgProg's [prog_with_r] / [prog_r] over [main_model_mg]; [prog_mg_s]: minigzip's
      program at the sealed main model; [prog_rs_eq] / [prog_mg_s_eq]: equal to the old program on a valid argv.
    - [read_all_spec_mg]: MDriver's [read_all_spec_g] at the sealed name, word for word.
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
(*        m25 (#2049): launch clause 2 in Lib/WalkSafe's form (         d1), a LEMMA HYPOTHESIS ONLY *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import WalkSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import MuslSealMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgMainModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Lemma seal_noslash : forall p, path_has_slash p = false -> seal p = p.
Proof.
  intros p H. unfold seal, sealb. reflexivity.
Qed.

Lemma read_all_mg_ok : forall {St ptr : Type} (io : IOStyle St) (drv_malloc : Z -> M St (option ptr))
    (drv_free : ptr -> M St unit) (read_stage : Z) (path : list Z),
  path_okZ path -> read_all_mg io drv_malloc drv_free read_stage path = read_all io drv_malloc drv_free read_stage path.
Proof. intros St ptr io drv_malloc drv_free read_stage path H. apply read_all_mg_unsealed. apply seal_noslash. exact (proj1 H). Qed.

Lemma main_model_mg_ok : forall {St ptr : Type} (io : IOStyle St) (drv_malloc : Z -> M St (option ptr))
    (drv_free : ptr -> M St unit) (read_stage : Z) (alloc_init : Z -> M St unit) (run : Z -> list Z -> M St Z)
    (alloc_count : M St Z) (argv : list (list Z)),
  Forall path_okZ (tl argv) ->
  main_model_mg io drv_malloc drv_free read_stage alloc_init run alloc_count argv
  = main_model io drv_malloc drv_free read_stage alloc_init run alloc_count argv.
Proof.
  intros St ptr io drv_malloc drv_free read_stage alloc_init run alloc_count argv H.
  unfold main_model_mg, main_model.
  destruct (negb (Z.of_nat (length argv) =? 2)) eqn:El; [reflexivity|].
  assert (Hl : length argv = 2%nat) by (apply negb_false_iff in El; apply Z.eqb_eq in El; lia).
  rewrite read_all_mg_ok; [reflexivity|].
  destruct argv as [|a0 [|a1 [|a2 r]]]; cbn [length] in Hl; try discriminate Hl.
  cbn [tl nth] in *. inversion H as [|? ? Hp _]. exact Hp.
Qed.

Section ProgS.
Context {CE__ : Ceiling}.
Variable run : Z -> list Z -> M GSt Z.

(** MgProg's [prog_with_r] / [prog_r] over the sealed main model. *)
Definition prog_with_rs (rstage : Z) (argv : list (list Z)) : M GSt Empty_set :=
  mbind startup_g (fun _ =>
  mbind (main_model_mg io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv) (fun code =>
  exit_model io_g code)).

Definition prog_rs (segs : list Segment) (rstage : Z) (mo : Model) (argv : list (list byte)) : itree node (exc unit) :=
  ebind (prog_with_rs rstage (argv_Z argv) (gs_init segs mo)) (fun p => match fst p : Empty_set with end).

Lemma prog_with_rs_eq : forall rstage argv, Forall path_okZ (tl argv) ->
  prog_with_rs rstage argv = prog_with_r run rstage argv.
Proof. intros rstage argv H. unfold prog_with_rs, prog_with_r. rewrite main_model_mg_ok by exact H. reflexivity. Qed.

Lemma prog_rs_eq : forall segs rstage mo argv, valid_argv argv -> prog_rs segs rstage mo argv = prog_r run segs rstage mo argv.
Proof.
  intros segs rstage mo argv H. unfold prog_rs, prog_r. rewrite prog_with_rs_eq; [reflexivity|].
  apply md_argv_Z_paths. exact H.
Qed.

End ProgS.

Section MgS.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Variable out : list Z -> M GSt unit.

(** minigzip's program at the sealed main model. *)
Definition prog_mg_s (segs : list Segment) (rstage : Z) (mo : Model) (argv : list (list byte)) : itree node (exc unit) :=
  prog_rs (run_mg gops gfuel strerror out) segs rstage mo argv.

Lemma prog_mg_s_eq : forall segs rstage mo argv, valid_argv argv ->
  prog_mg_s segs rstage mo argv = prog_mg gops gfuel strerror out segs rstage mo argv.
Proof. intros segs rstage mo argv H. unfold prog_mg_s, prog_mg. exact (prog_rs_eq _ segs rstage mo argv H). Qed.

End MgS.

(** MDriver's [read_all_spec_g] at the sealed name.         m25 (#2049, MDriver p7d1): from [own_kc] (launch clause 3
    in the precondition), clause 2 and a free descriptor as lemma hypotheses. *)
Lemma read_all_spec_mg : forall {CE__ : Ceiling} (rstage : Z) X F FS path, zlength path < 2^32 -> path_okZ path ->
  links_off_proc_sysb FS = true -> lowest_fd_none F = false ->
  mspec (own_kc X F FS) (read_all_mg io_g drv_malloc_g drv_free_g rstage path)
        (fun r s mo => match r with
                       | RdExit => exists X', own_w X' s mo
                       | RdDone buf content => own_k (buf :: X) F FS s mo /\ zlength content <= MAX_INPUT
                                               /\ Forall (fun b => 0 <= b < 256) content
                       end).
Proof.
  intros CE__ rstage X F FS path Hl Hp Hlinks Hfd. rewrite read_all_mg_ok by exact Hp.
  exact (read_all_spec_g rstage X F FS path Hl Hp Hlinks Hfd).
Qed.
