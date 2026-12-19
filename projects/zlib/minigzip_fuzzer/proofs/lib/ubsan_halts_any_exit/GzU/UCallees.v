(** * GzU.UCallees — U4: the musl callee contracts the plain walks state inside their own files, at [usegs]

    The plain walk files state some callee contracts in their own sections, at [psegs] and the plain
    [gzio_callee_pc]: snprintf1 / open / lseek (GzP/GzOpenP), memcpy (GzP/GzWriteP), memset (GzP/GzZero); strlen
    and snprintf3 are GzLibP's, ported with gz_error in [UGzLibP].  Here: the same text at [usegs] and
    [GzPcU.gzio_callee_pc_u], with the same arguments (gops, cstack_of, addr, env, frame), for every U4 walk.  musl
    is not instrumented in the UBSan build, so the instance proves these as on the plain side, relocated. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzOpenP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UGzLibP.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section CalleesU.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

(** GzOpenP.snprintf1_cspec. *)
Definition snprintf1_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n Fm P1 : Z) (bs1 : list Z),
  zlen bs1 <= 80 -> zlen bs1 + 1 <= n -> n < 2 ^ 31 ->
  call_contract usegs env frame (gzio_callee_pc_u CSnprintf) (cstack_of CSnprintf) (O1 ++ (q, n) :: O2)
    (mret (zlen bs1)) [] (fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz (addr q) /\ a1 = wz n /\ 0 < addr q /\ addr q + n < 2 ^ 63
       /\ ro_bytes usegs Fm (gz_bytes (fmt_s ++ [0])) /\ a2 = wz Fm
       /\ cstr usegs m P1 bs1 /\ str_home addr sp (O1 ++ O2) P1 bs1 /\ str_slack m P1 bs1 /\ a3 = wz P1)
    (fun r _ m' a0' => a0' = wz r /\ u8arr usegs m' (addr q) (gz_bytes (bs1 ++ [0]))).

(** GzOpenP.open_cspec, with its [str_slack] (fix9;         2026-11-04: MU's __wrap_open runs seal_path's strchr,
    which reads the aligned word holding the NUL, as on the plain side;        2026-11-12: carried to the 1.4 text). *)
Definition open_cspec : Prop :=
  forall (O : list (ptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract usegs env frame (gzio_callee_pc_u COpen) (cstack_of COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       cstr usegs m P path /\ str_home addr sp O P path /\ str_slack m P path /\ a0 = wz P
       /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438)
    (fun r _ _ a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end).

(** GzOpenP.lseek_cspec. *)
Definition lseek_cspec : Prop :=
  forall (O : list (ptr * Z)) (fd off whence : Z),
  in_int fd -> 0 <= whence <= 2 -> - 2 ^ 63 <= off < 2 ^ 63 ->
  call_contract usegs env frame (gzio_callee_pc_u CLseek) (cstack_of CLseek) O (c_lseek gops fd off whence) []
    (fp_of addr O) (fun _ => O)
    (fun _ _ _ _ a0 a1 a2 _ _ _ _ _ => a0 = gzw fd /\ a1 = gzw off /\ a2 = wz whence)
    (fun r _ _ a0' => match r with inl o => a0' = wz o /\ 0 <= o < 2 ^ 63 | inr _ => a0' = wz (-1) end).

(** GzWriteP.memcpy_cspec. *)
Definition memcpy_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n off S : Z) (bs : list Z) (old : list byte),
  0 <= off -> off + zlen bs <= n -> Z.of_nat (length old) = zlen bs ->
  call_contract usegs env frame (gzio_callee_pc_u CMemcpy) (cstack_of CMemcpy) (O1 ++ (q, n) :: O2) (mret tt) []
    ((addr q, addr q + off) :: (addr q + off + zlen bs, addr q + n) :: fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ => a0 = wz (addr q + off) /\ a1 = wz S /\ a2 = wz (zlen bs)
       /\ 0 < addr q /\ addr q + n < 2 ^ 63 /\ u8arr usegs m (addr q + off) old /\ bytes_at usegs m S (gz_bytes bs)
       /\ (S + zlen bs <= addr q + off \/ addr q + off + zlen bs <= S))
    (fun _ _ m' a0' => a0' = wz (addr q + off) /\ u8arr usegs m' (addr q + off) (gz_bytes bs)).

(** GzZero.memset_cspec. *)
Definition memset_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n k c : Z) (bs : list byte),
  0 <= k <= n -> 0 <= c < 256 -> Z.of_nat (length bs) = k ->
  call_contract usegs env frame (gzio_callee_pc_u CMemset) (cstack_of CMemset) (O1 ++ (q, n) :: O2) (mret tt) []
    ((addr q + k, addr q + n) :: fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ => a0 = wz (addr q) /\ a1 = wz c /\ a2 = wz k
                                       /\ 0 < addr q /\ addr q + n < 2 ^ 63 /\ u8arr usegs m (addr q) bs)
    (fun _ _ m' a0' => a0' = wz (addr q) /\ u8arr usegs m' (addr q) (gz_bytes (zrep k c))).
End CalleesU.
