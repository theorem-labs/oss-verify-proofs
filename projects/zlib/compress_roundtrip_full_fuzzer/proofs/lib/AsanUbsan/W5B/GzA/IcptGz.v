(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5B/GzA/IcptGz.v from W5A/GzA/IcptGz.v, stage md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): GzA/IcptGz.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta b30c849a7d2969456841f2524850d4bb *)
(* gzio_fuzzer's ASan image: the interceptor contracts its gz layer (and seal_open) needs that compress tier 1's
   A/RT_iface does not state (              ,           ;        P2b). Same shape as RT_iface's contracts: cps
   over ASTA, no events, so the gz walks consume them with RzCPS.cps_realizes as they do malloc_contract.
   - read_icontract_heap: RT_iface.read_icontract_file without its static-stage buffer (`buf = g_read_stage`):
     any buffer checked_dst covers, a heap chunk in gz_avail / gz_fetch / gz_read;
   - write_icontract_fileW / write_icontract_fileA: write to the temp file through a write-only or an append fd
     (gz_comp), the fd table and the file updated as lps's write_spec does (Lib/RelSpecF). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.RelSpecF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* the interceptor trampolines (__wrap_X: `j __interceptor_X`) the gz layer calls *)
Definition e_write : Z := (symaddr (Symbols.AsanUbsan.s____interceptor_index + 0xc8)).
Definition e_strrchr : Z := (symaddr (Symbols.AsanUbsan.s____interceptor_index + 0xb4)).
Definition e_vsnprintf : Z := (symaddr Symbols.AsanUbsan.s___interceptor_trampoline_vsnprintf).
Definition e_snprintf : Z := (symaddr Symbols.AsanUbsan.s___interceptor_trampoline_snprintf).
Definition e_memmove : Z := (symaddr (Symbols.AsanUbsan.s__ZN6__asan22FindDynamicShadowStartEv + 0x28)).
Definition e_asan_memmove : Z := (symaddr
  (Symbols.AsanUbsan.s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm + 0x84)).

Section IO.
Variable RT : rt_sig.

Definition read_icontract_heap : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (fd buf count : Z) p off data (lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 buf -> a2 = Z_to_bv 64 count ->
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> 0 < buf -> buf + count <= 2^47 -> checked_dst RT Σ m sp buf count ->
  fd_lookup F0 (Z_to_bv 64 fd) = Some (FdFile p off) -> Fs.fs_ino_data fs0 p = data ->
  (* R1 (       's vendored lps): off the -EINVAL position *)
  rw_pos_einvalb off count = false ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  let bs := file_read data off (Z_to_bv 64 count) in
  cps asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_read m)))
    (ASTA RT Σ (PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) fs0)
       (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (len_word bs) fc m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m'
          /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(buf, buf + Z.of_nat (length bs))] m m'
          /\ bytes_at asegs m' buf bs)).

(* write(fd, buf, |bs|) from bytes anywhere in client memory to a write-only file fd (gzopen "w") ... *)
Definition write_icontract_fileW : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (fd buf : Z) (bs : list byte) p off data (lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 buf -> a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  3 <= fd < 2^32 -> 0 < Z.of_nat (length bs) <= 0x7ffff000 -> 0 < buf -> buf + Z.of_nat (length bs) <= 2^47 ->
  bytes_at asegs m buf bs -> checked_src RT Σ m sp lo buf (Z.of_nat (length bs)) ->
  fd_lookup F0 (Z_to_bv 64 fd) = Some (FdFileW p off) -> Fs.fs_ino_data fs0 p = data -> modeled_file_gap data off bs = true ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_write m)))
    (ASTA RT Σ (PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFileW p (off + len_word bs)%bv)) (Fs.fs_set_ino_data fs0 p (file_write data off bs)))
       (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (len_word bs) fc m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m'
          /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m')).

(* ... and to an append fd (gzopen "a"), at a position off the -EINVAL one *)
Definition write_icontract_fileA : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (fd buf : Z) (bs : list byte) p off data (lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 buf -> a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  3 <= fd < 2^32 -> 0 < Z.of_nat (length bs) <= 0x7ffff000 -> 0 < buf -> buf + Z.of_nat (length bs) <= 2^47 ->
  bytes_at asegs m buf bs -> checked_src RT Σ m sp lo buf (Z.of_nat (length bs)) ->
  fd_lookup F0 (Z_to_bv 64 fd) = Some (FdFileA p off) -> Fs.fs_ino_data fs0 p = data ->
  rw_pos_einvalb off (Z.of_nat (length bs)) = false ->
  (* R1 (       's vendored lps): the append stays within lps's size cap *)
  Z.of_nat (length data) + Z.of_nat (length bs) <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.RelSpecF.append_max_bytes ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_write m)))
    (ASTA RT Σ (PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFileA p (append_new_pos data bs off)))
                     (Fs.fs_set_ino_data fs0 p (file_write data (len_word data) bs)))
       (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (len_word bs) fc m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m'
          /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m')).

End IO.

Section Mem.
Variable RT : rt_sig.

(* memmove to a destination at or below the source, overlap allowed (RT_iface.memcpy_icontract's shape without its
   disjointness premise): __asan_memmove for gzvprintf, the memmove interceptor for seal_open *)
Definition memmove_icontract (entry : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d s : Z) (bs : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 s -> a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  0 <= d <= s -> s <= 2^47 -> Z.of_nat (length bs) < 2^40 -> bytes_at asegs m s bs ->
  checked_src RT Σ m sp lo s (Z.of_nat (length bs)) -> checked_dst RT Σ m sp d (Z.of_nat (length bs)) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc entry m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 d) fc lo d (Z.of_nat (length bs)) m
               (fun m' => bytes_at asegs m' d bs)).

End Mem.
