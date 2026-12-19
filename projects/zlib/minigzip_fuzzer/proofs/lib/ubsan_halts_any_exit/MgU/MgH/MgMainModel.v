(** * MgH.MgMainModel — minigzip's driver main model (       , 2026-11-03; TL 19:05Z item 2 (i)).

    minigzip's link wraps every [open] (   's [__wrap_open], GzH/MuslSealMg's [wrap_open_spec]), the driver's own
    open of its input included (P/Drv_main_B3 l.126: the call goes to 0x21e58).  So the driver opens
    [seal argv[1]] ("     <one component>" becomes the bare component), not argv[1].
    - [read_all_mg]: Spec/Driver's [read_all], word for word, but its first node opens
      [seal (map (Z_to_bv 8) path)].  The diagnostic on a failed open still names [path]: the driver passes the
      same pointer to fprintf, and seal only reads it.
    - [main_model_mg]: Spec/Driver's [main_model], word for word, with [read_all_mg].
    - [read_all_mg_unsealed]: when seal leaves the name alone, [read_all_mg] is [read_all]. *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSealMg.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section DriverMg.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> M St unit.
Variable run : Z -> list Z -> M St Z.
Variable alloc_count : M St Z.

Definition read_all_mg (path : list Z) : M St (@rd_result ptr) :=
  r <- msys (NOpen (seal (map (Z_to_bv 8) path))) dec_open ;;
  match r with
  | SErr _ => io_diag io (DCannotOpen path) ;;; mret RdExit
  | SVal fd =>
      b <- drv_malloc 65536 ;;
      match b with
      | None => io_diag io DOom ;;; mret RdExit
      | Some buf =>
          res <- mloop READ_FUEL (read_loop_body io drv_malloc drv_free read_stage fd path) (mkRd buf 65536 []) ;;
          match res with
          | RdExit => mret RdExit
          | RdDone buf' content => _ <- msys (NClose fd) dec_close ;; mret (RdDone buf' content)
          end
      end
  end.

Lemma read_all_mg_unsealed : forall path, seal (map (Z_to_bv 8) path) = map (Z_to_bv 8) path ->
  read_all_mg path = read_all io drv_malloc drv_free read_stage path.
Proof. intros path H. unfold read_all_mg, read_all. rewrite H. reflexivity. Qed.

Definition main_model_mg (argv : list (list Z)) : M St Z :=
  if negb (Z.of_nat (length argv) =? 2) then
    io_diag io (DUsage (nth 0 argv [])) ;;; mret 2
  else
    ra <- read_all_mg (nth 1 argv []) ;;
    match ra with
    | RdExit => mret 2
    | RdDone buf content =>
        let len := zlength content in
        if len <? HDR_MIN then io_diag io DShortHdr ;;; drv_free buf ;;; mret 2
        else
          let cfg_word := le16 content in
          let count_allocs := Z.testbit cfg_word 15 in
          let config_len := Z.land cfg_word 0x7fff in
          if len <? HDR_MIN + config_len then io_diag io DCfgOverrun ;;; drv_free buf ;;; mret 2
          else
            let bitmap := le32 (skipn (Z.to_nat (2 + config_len)) content) in
            let payload := skipn (Z.to_nat (6 + config_len)) content in
            let cfg := if 0 <? config_len then znth content 2 else 0 in
            alloc_init bitmap ;;;
            status <- run cfg payload ;;
            status' <- (if count_allocs then
                          n <- alloc_count ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
                        else mret status) ;;
            drv_free buf ;;;
            mret status'
    end.

(** With an unsealed name, the model is Spec/Driver's. *)
Lemma main_model_mg_unsealed : forall argv,
  seal (map (Z_to_bv 8) (nth 1 argv [])) = map (Z_to_bv 8) (nth 1 argv []) ->
  main_model_mg argv = main_model io drv_malloc drv_free read_stage alloc_init run alloc_count argv.
Proof. intros argv H. unfold main_model_mg, main_model. rewrite (read_all_mg_unsealed _ H). reflexivity. Qed.

End DriverMg.
