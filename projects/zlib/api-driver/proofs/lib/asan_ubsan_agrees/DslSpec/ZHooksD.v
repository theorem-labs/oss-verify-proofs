(* [comment removed for export]
















 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState Malloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslPrimD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

(* ===================================================================== *)
(** ** The ghost state and the logging hooks *)
(* ===================================================================== *)
Inductive zev : Type :=
  | ZA (b : N) (req : Z)      (* granted: block id b (= the schedule tick), malloc request [req] bytes *)
  | ZD (tick : Z)             (* denied by the schedule: the tick is consumed, zlib sees Z_NULL *)
  | ZF (b : N).               (* zfree of block b *)

Record zghost : Type := mkG { zg_tick : Z; zg_sched32 : Z; zg_cfg : list Z; zg_log : list zev (* newest first *) }.

(** the malloc request an image issues for zalloc(items, size) *)
Definition req_fa (items size : Z) : Z := 32 + items * size.          (* faultalloc's hook: 32-byte header (RV64 musl max_align_t) *)
Definition req_zc (items size : Z) : Z := ZIface.mul32 items size.    (* zutil.c zcalloc ->             unsigned * unsigned *)
(** the initial-content oracle at THE instance *)
Definition G0 : Z -> Z -> Z := fun _ _ => 0.

Definition hooksD (req : Z -> Z -> Z) (garb : Z -> Z -> Z) : zhooks zghost :=
  mkHooks
    (fun items size (g : zghost) =>
       let i := zg_tick g in
       let t1 := m32 (i + 1) in
       if aef_bit (zg_sched32 g) (sched_ext (zg_cfg g)) i
       then Prog.MRet (None, mkG t1 (zg_sched32 g) (zg_cfg g) (ZD i :: zg_log g))
       else Prog.MRet (Some (Z.to_N i, garb i), mkG t1 (zg_sched32 g) (zg_cfg g) (ZA (Z.to_N i) (req items size) :: zg_log g)))
    (fun b (g : zghost) => Prog.MRet (tt, mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZF b :: zg_log g))).

(* ===================================================================== *)
(** ** The replay and the lift *)
(* ===================================================================== *)
Section Lift.
  Context {St ptr T H : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation MD := (DslMonad.MD St ptr T H).
  Implicit Types (d : dstate ptr T H).

  Fixpoint blk_lookup (b : N) (bs : list (N * (ptr * Z))) : option (ptr * Z) :=
    match bs with
    | [] => None
    | (b', pq) :: bs' => if (b' =? b)%N then Some pq else blk_lookup b bs'
    end.
  Fixpoint blk_remove (b : N) (bs : list (N * (ptr * Z))) : list (N * (ptr * Z)) :=
    match bs with
    | [] => []
    | (b', pq) :: bs' => if (b' =? b)%N then bs' else (b', pq) :: blk_remove b bs'
    end.

  (** the events of a log, in issue order (the log is consed newest-first: callers pass [rev log]) *)
  Fixpoint replayD (log : list zev) : MD unit :=
    match log with
    | [] => ret tt
    | ZA b req :: l =>
        r <- liftP (dmalloc req) ;;
        match r with
        | None => unrD
        | Some p => modify (fun d => sd_blocks d ((b, (p, req)) :: d_blocks d)) ;;; replayD l
        end
    | ZD _ :: l => replayD l
    | ZF b :: l =>
        d <- getD ;;
        match blk_lookup b (d_blocks d) with
        | Some (p, _) => liftP (dfree p) ;;; modify (fun d => sd_blocks d (blk_remove b (d_blocks d))) ;;; replayD l
        | None => replayD l
        end
    end.

  (** run a zmodel entry point under the logging hooks from the D-state's schedule, replay, write the tick counter back *)
  Definition zliftD {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) : MD A :=
    d <- getD ;;
    match m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) with
    | Prog.MRet (a, g) => replayD (rev (zg_log g)) ;;; modify (fun d => sd_alloc_n d (zg_tick g)) ;;; ret a
    | _ => unrD
    end.
End Lift.
