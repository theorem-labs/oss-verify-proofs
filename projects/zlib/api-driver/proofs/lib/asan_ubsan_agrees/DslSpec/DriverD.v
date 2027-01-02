(* [comment removed for export]




















 *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio Driver.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section DriverD.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable read_stage : Z.                                  (* address of cli.c's static [read_stage] (image constant) *)
Variable runD : Z -> list Z -> list Z -> M St (Z * Z).     (* (bitmap, config bytes, payload bytes) -> (status, allocation count) *)

(** the three pieces of the input after the 2-byte config word, for a content of [len >= 6 + config_len] bytes *)
Definition hdr_config (config_len : Z) (content : list Z) : list Z := firstn (Z.to_nat config_len) (skipn 2 content).
Definition hdr_bitmap (config_len : Z) (content : list Z) : Z := le32 (skipn (Z.to_nat (2 + config_len)) content).
Definition hdr_payload (config_len : Z) (content : list Z) : list Z := skipn (Z.to_nat (6 + config_len)) content.

(** cli.c's clamp of the count into the exit-status channel *)
Definition count_status (n : Z) : Z := if n <? COUNT_MAX then n else COUNT_MAX.

(** [main]; [argv] = the argument strings (without NULs).  Text = Spec/Driver.main_model up to the header checks. *)
Definition main_modelD (argv : list (list Z)) : M St Z :=
  if negb (Z.of_nat (length argv) =? 2) then
    io_diag io (DUsage (nth 0 argv [])) ;;; mret 2
  else
    ra <- read_all io drv_malloc drv_free read_stage (nth 1 argv []) ;;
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
            '(status, n) <- runD (hdr_bitmap config_len content) (hdr_config config_len content) (hdr_payload config_len content) ;;
            drv_free buf ;;;
            mret (if count_allocs then count_status n else status)
    end.
End DriverD.
