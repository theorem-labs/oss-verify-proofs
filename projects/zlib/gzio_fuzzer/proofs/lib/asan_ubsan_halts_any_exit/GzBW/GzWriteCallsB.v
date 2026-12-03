(* SPDX-License-Identifier: MIT *)
(** * GzBW.GzWriteCallsB — the callees the write side assumes on gzio's ASan image

    The plain write side's callee statements in [GzContractsB.call_contract_A]'s shape, each text word for word
    with the wrapper renamed and [psegs] read as [bsegs], at the ASan image's entries ([cpc_of]): no fake frame, no
    credit and no live chunk (fk 0, cr 0, lv 0):
    - [strlen_cspecA] ([strlen_cspec] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzLibP.v): ASan's strlen interceptor; its caller buffer is the string with
      its NUL (the interceptor checks that range);
    - [memset_cspecA] ([memset_cspec] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v): [__asan_memset]; its caller buffer is the [k] bytes it writes;
    - [memcpy_cspecA] ([memcpy_cspec] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v): [__asan_memcpy]; its caller buffers are the destination and
      the source;
    - [write_ok_specA] (Gz/GzCallees' [write_ok_spec]): ASan's write interceptor; its caller buffer is the bytes it
      reads;
    - [close_wr_cspecA] (gzclose_w's close of the written file): musl's close, no caller buffer.
    The caller buffers ([Bs], kit (b)) are the ranges the interceptors' ASan checks read ([RT_iface]'s
    [checked_src] / [checked_dst]); an owned block's come from [art_facts]' [af_acc_live] at the caller.
    Who discharges them: the interceptor contracts at [RTA] ([RT_iface]'s [strlen_icontract],
    [asan_memset_icontract], [asan_memcpy_icontract]; [GzA.IcptGz]'s write interceptor) under [implMA] (with 
    node-step lemma for [write]'s model node). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes ImageA Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB IcptSnB GzLibContractsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section WriteCallsA.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
(** The callees' entries on the ASan image and their stack budgets. *)
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable wr_ok : St -> Z -> Prop.

Local Notation call := (call_contract_A addr env frame cl_live cl_frames RT nstep).
Local Notation str_home := (str_homeA addr).

(** strlen(P): no effect, the length in a0. *)
Definition strlen_cspecA : Prop :=
  forall (O : list (ptr * Z)) (P : Z) (bs : list Z),
  call (cpc_of CStrlen) (cstack_of CStrlen) 0 0 0 O (mret (zlen bs)) []
    (fp_of addr O) (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ => cstr bsegs m P bs /\ str_home sp O P bs /\ str_slackA m P bs /\ a0 = wz P)
    (fun _ _ _ _ => [(P, zlen bs + 1)])
    (fun r _ _ a0' => a0' = wz r).

(** memset(q, c, k) into the first [k] bytes of the owned block [q] of [n] bytes (readable and writable there):
    [c] written there, the rest of [q] and the other owned blocks kept, [q] back in a0. *)
Definition memset_cspecA : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n k c : Z) (bs : list byte),
  0 <= k <= n -> 0 <= c < 256 -> Z.of_nat (length bs) = k ->
  call (cpc_of CMemset) (cstack_of CMemset) 0 0 0 (O1 ++ (q, n) :: O2) (mret tt) []
    ((addr q + k, addr q + n) :: fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ => a0 = wz (addr q) /\ a1 = wz c /\ a2 = wz k
                                       /\ 0 < addr q /\ addr q + n < 2 ^ 63 /\ u8arr bsegs m (addr q) bs)
    (fun _ _ _ _ => [(addr q, k)])
    (fun _ _ m' a0' => a0' = wz (addr q) /\ u8arr bsegs m' (addr q) (gz_bytes (zrep k c))).

Definition memcpy_cspecA : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n off S : Z) (bs : list Z) (old : list byte),
  0 <= off -> off + zlen bs <= n -> Z.of_nat (length old) = zlen bs ->
  call (cpc_of CMemcpy) (cstack_of CMemcpy) 0 0 0 (O1 ++ (q, n) :: O2) (mret tt) []
    ((addr q, addr q + off) :: (addr q + off + zlen bs, addr q + n) :: fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun c _ m sp a0 a1 a2 _ _ _ _ _ => a0 = wz (addr q + off) /\ a1 = wz S /\ a2 = wz (zlen bs)
       /\ 0 < addr q /\ addr q + n < 2 ^ 63 /\ u8arr bsegs m (addr q + off) old /\ bytes_at bsegs m S (gz_bytes bs)
       /\ (S + zlen bs <= addr q + off \/ addr q + off + zlen bs <= S)
       /\ (bv_unsigned sp <= S
           \/ (exists p k, In (p, k) (cl_live c ++ map (fun pn => (addr (fst pn), snd pn)) (O1 ++ O2))
                           /\ p <= S /\ S + zlen bs <= p + k)
           \/ exists f k, In (f, k) (cl_frames c) /\ f <= S /\ S + zlen bs <= f + fs_size k - 8)
       /\ S + zlen bs <= 2 ^ 47)
    (fun _ _ _ _ => [(addr q + off, zlen bs); (S, zlen bs)])
    (fun _ _ m' a0' => a0' = wz (addr q + off) /\ u8arr bsegs m' (addr q + off) (gz_bytes bs)).

(** write(fd, buf, n) on the write handle's file, which a write cannot fail on under forced-only
    ([wr_ok s fd]), [n] at most GZ_MAXPUT (gz_comp's chunks): all [n] bytes written.  It writes nothing the gz
    layer owns.  The buffer lies inside an owned block or above [sp]. *)
Definition write_ok_specA : Prop :=
  forall (O : list (ptr * Z)) (fd B : Z) (bs : list Z),
  in_int fd -> zlen bs <= GZ_MAXPUT ->
  call (cpc_of CWrite) (cstack_of CWrite) 0 0 0 O (c_write gops fd bs) [] (fp_of addr O) (fun _ => O)
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ =>
       wr_ok s fd /\ bytes_at bsegs m B (gz_bytes bs) /\ a0 = gzw fd /\ a1 = wz B /\ a2 = wz (zlen bs)
       /\ ((exists p k, In (p, k) O /\ addr p <= B /\ B + zlen bs <= addr p + k) \/ bv_unsigned sp <= B))
    (fun _ _ _ _ => [(B, zlen bs)])
    (fun r _ _ a0' => r = inl (zlen bs) /\ a0' = wz (zlen bs)).

(** close(fd) of the write handle's fd (gzclose_w; musl's close): [close_wr_spec] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzCloseW.v in
    [GzLibContractsB.close_rd_cspecA]'s shape, with the written file's [wr_ok]: 0, or -1; X is ERRNO_IV (a failed
    close writes errno), with errno's cell in the pre and R. *)
Definition close_wr_cspecA : Prop :=
  forall (O : list (ptr * Z)) (fd : Z),
  in_int fd ->
  call (cpc_of CClose) (cstack_of CClose) 0 0 0 O (c_close gops fd) ERRNO_IV (fp_of addr O) (fun _ => O)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => wr_ok s fd /\ a0 = wz fd /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r _ m' a0' => match r with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end
                       /\ errno_cellA m').

End WriteCallsA.
