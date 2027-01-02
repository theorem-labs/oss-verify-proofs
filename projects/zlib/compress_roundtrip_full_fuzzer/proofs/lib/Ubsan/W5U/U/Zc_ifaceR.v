(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the output buffer and length proof. *)
(** * W5U.U.Zc_ifaceR - the RT-form compress2 / uncompress2 statements at the UBSan round-trip image (RtImageU):
    unit-d's W5 M2-callees (d)/(e) and dz0 (destLen = 0) forms of live W5P/P/Zc_iface (compress2Mr / c2_rcr,
    uncompress2Mr / u2_rcsr / u2_slen_out, the destLen = 0 forms, zlib_okC at level -1..9), beside live
    W5U/U/Zc_iface (the gzio-tier forms: n <= 2^20 - 3, level 0..9, a free return code), which is imported
    unchanged for its contracts and the UBSan entries.  Names live W5U/U/Zc_iface also defines carry an R.
    The static source window is U's STATIC_SPLIT .. GLOBALS_TOP (        ..        ; plain         ..        ).
    Drafted by                                       (          s2; erratum ubsan-compress-erratum-1741).  NEW. *)
(* zlib 1.4 (                  , DEV draft r0,           s1): plain c2fam's 1.4 delta of W5P/P/Zc_iface carried to
   the R forms: u2_rcm (NEW), uncompress2Mr / u2_rcsr (destLen's cell := dlen - (left + avail_out), the code u2_rcm),
   runcompress2_stmtR (the destination block may be larger than dlen: U kU; dlen = 0 allowed), and
   runcompress2_stmtW (NEW, at the wrapper ZC_UNCOMPRESS2W with ZC_U2W_STACK). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Codec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.ZApiL
  ubsan_halts.Spec.ZHarnessL ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC
  ubsan_halts.Spec.ZTargetC ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit_cb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_wfile.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_iface.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zc := the_zapiC.

Section Api.
Variable R : zreps.

(** zlib_okC with deflateInit_ at every level the RT may pass (-1 = Z_DEFAULT_COMPRESSION .. 9) *)
Definition zlib_okCR : Prop :=
  (forall lv, -1 <= lv <= 9 -> deflateInit_stmtC R lv) /\ deflate_stmtC R /\ deflateEnd_stmtC R
  /\ inflateInit_stmt R /\ inflate_stmtG R /\ inflateEnd_stmtX R.
End Api.

Definition compress2Mr (N : Z) (src : list Z) (level : Z) : M PState (Z * list Z * Z) :=
  bind lops (deflate_initC lops zc) (fun r =>
  match r with
  | None => ret lops (Z_MEM_ERROR, [], 0)
  | Some blk =>
      match c2_pure zc N src level with
      | None => unreachable lops
      | Some (out, tout, e) => bind lops (deflate_endC lops blk) (fun _ => ret lops (e, out, tout))
      end
  end).

(** the result is the allocation failure's, or c2_pure's *)
Definition c2_rcr (cl : Z) (src : list Z) (lv : Z) (r : Z * list Z * Z) : Prop :=
  r = (Z_MEM_ERROR, [], 0) \/ c2_pure zc cl src lv = Some (snd (fst r), snd r, fst (fst r)).

Definition rcompress2_postR (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (C cl PL : Z) (oldc src : list Z) (lv : Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z * list Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(C, C + cl); (PL, PL + 8)] fc'
    /\ a0 = wint (fst (fst r))
    /\ Codec.packed Codec.Writable (seg_rom usegs) usegs zstore m' C oldc (snd (fst r)) (snd r) cl
       (rw_cells usegs m' PL [C8 (wz (snd r))]
    /\ c2_rcr cl src lv r).

Definition rcompress2_stmtR : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (cp : bptr) (C cl PL NI n lv : Z) (oldc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (cp, C, cl) LB -> u8arr usegs m C (to_bytes oldc) -> zlength oldc = cl ->
  rw_cells usegs m PL [C8 (wz cl)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  bytes_at usegs m NI (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> zlength src = n ->
  ((n = 0 /\ (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= NI < 0x40000) \/ exists b, In b LB /\ blk_addr b <= NI /\ NI + n <= blk_addr b + blk_size b) ->
  (NI + n <= C \/ C + cl <= NI) ->
  0 <= n <= 268435456 -> cl = zc_bound zc n -> -1 <= lv <= 9 ->
  lo <= bv_unsigned sp - ZC_WRAP_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz PL -> a2 = wz NI -> a3 = wz n -> a4 = wz lv ->
  implM usegs (compress2Mr cl src lv) s
        (rcompress2_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB C cl PL oldc src lv lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_COMPRESS2) fc None m (seg_rom usegs)).

(** W5 M2-callees (e), unit-d             uncompress2's code and the source length it writes back, in the model's
    terms. inflateInit's allocation failed: Z_MEM_ERROR, nothing written ([r] is ([], 0)) and *sourceLen unchanged;
    else the loop's last state [x] and code [err]: the model's u2_rc, and *sourceLen = slen0 - avail_in (uncompress2's
    `*sourceLen -= len + stream.avail_in` with len = 0 here), wrapped as the machine stores it; [x, err] is the pure
    loop's own end unless a window allocation was refused (err = Z_MEM_ERROR). *)
Definition u2_slen_out (slen0 : Z) (x : u2L zc) : Z := (slen0 - (u2_ain zc x mod 2 ^ 32)) mod 2 ^ 64.

(** c2fam at 1.4 (plain W5P/P/Zc_iface, carried to U by        ): uncompress2_z's return code as the machine computes
    it: `err == Z_BUF_ERROR && len + avail_in == 0` tests the 64-bit sum of len and the 32-bit avail_in
    (ZHarnessC.u2_rc tests the model's len + ain; the two agree when 0 <= ain < 2^32) *)
Definition u2_rcm (x : u2L zc) (err : Z) : Z :=
  if err =? Z_STREAM_END then Z_OK
  else if err =? Z_NEED_DICT then Z_DATA_ERROR
  else if (err =? Z_BUF_ERROR) && ((u2_len zc x + u2_ain zc x mod 2 ^ 32) mod 2 ^ 64 =? 0) then Z_DATA_ERROR
  else err.

(** W5 M2-callees (d), unit-d             uncompress2 with its code and the source length it writes back in the
    result, (code, bytes, *destLen, *sourceLen): ZTargetC.uncompress2M with those kept (slen0 = the *sourceLen it is
    called with), so a caller's model that returns them (M1's rzc_spec) relates to it result for result.
    1.4 (plain c2fam): *destLen = dlen - (left + avail_out) (u2_result's length; dlen on an allocation failure), the
    code is u2_rcm. *)
Definition uncompress2Mr (dlen : Z) (src : list Z) (slen0 : Z) : M PState (Z * list Z * Z * Z) :=
  bind lops (lib_malloc lops (zc_isize zc)) (fun s =>
  match s with
  | None => ret lops (Z_MEM_ERROR, [], dlen, slen0)
  | Some sp =>
      bind lops (u2_loopM lops zc (Z.to_nat (U2_FUEL dlen (zlength src))) (u2_x0 zc dlen src) None) (fun r =>
      let '(xe, w) := r in
      let '(x, err) := xe in
      let '(out, tout, rc) := u2_result zc dlen x err in
      bind lops (lib_free lops w) (fun _ => bind lops (lib_free lops (Some sp)) (fun _ =>
      ret lops (u2_rcm x err, out, tout, u2_slen_out slen0 x))))
  end).

(** the result is inflateInit's allocation failure's, or the loop's last state [x] and code [err], where [x, err] is
    the pure loop's own end unless a window allocation was refused (err = Z_MEM_ERROR) *)
Definition u2_rcsr (dlen : Z) (src : list Z) (slen0 : Z) (r : Z * list Z * Z * Z) : Prop :=
  r = (Z_MEM_ERROR, [], dlen, slen0)
  \/ (exists x err, r = (u2_rcm x err, rev_append (u2_orev zc x) [], dlen - (u2_left zc x + u2_aout zc x), u2_slen_out slen0 x)
        /\ (err = Z_MEM_ERROR \/ u2_loop zc dlen src = Some (x, err))).

Definition runcompress2_postR (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (U dlen PL PS : Z) (uc src : list Z) (slen0 : Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z * list Z * Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => let '(rc, out, tout, slen') := r in
    exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(U, U + dlen); (PL, PL + 8); (PS, PS + 8)] fc'
    /\ a0 = wint rc
    /\ Codec.expanded Codec.Writable (seg_rom usegs) usegs zstore m' U uc out tout dlen
       (rw_cells usegs m' PL [C8 (wz tout)]
    /\ rw_cells usegs m' PS [C8 (wz slen')]
    /\ u2_rcsr dlen src slen0 r).

Definition runcompress2_stmtR : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (up cpS : bptr) (U kU dlen PL C cl slen PS : Z) (uc comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (up, U, kU) LB -> dlen <= kU -> u8arr usegs m U (to_bytes uc) -> zlength uc = dlen ->
  rw_cells usegs m PL [C8 (wz dlen)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src ->
  rw_cells usegs m PS [C8 (wz slen)] -> bv_unsigned sp <= PS -> PS + 8 <= B -> PS mod 8 = 0 ->
  (PL + 8 <= PS \/ PS + 8 <= PL) ->
  up <> cpS ->
  0 <= dlen <= 268435456 -> cl <= 1073741824 ->
  lo <= bv_unsigned sp - ZC_WRAP_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS ->
  implM usegs (uncompress2Mr dlen src slen) s
        (runcompress2_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL PS uc src slen lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS2) fc None m (seg_rom usegs)).

(* [1.4 (       ): the destLen = 0 forms below have no 1.4 edition (          s1: Zc_uncompress2_0 is not carried;
    plain c2fam at 1.4 deleted them). They are kept only until the U bridges that still name them (RtCalleeBr2U,
    RtU2ArmU, RtCuSpecEqU) are re-twinned from plain 1.4; nothing at 1.4 proves runcompress2_stmt0.] *)
(** destLen = 0 (unit-d           , (a); uncompress2.c's `left = 1; dest = buf`, Z/Uncompr.uncompress2_m's tobuf
    branch): the loop runs as at a 1-byte destination, a stack byte of uncompress2's own frame the caller never sees;
    *destLen is not written; after the loop `left = 1` when total_out <> 0 and the code is Z_BUF_ERROR, so that is a
    data error *)
Definition u2_rc0 (err : Z) (x : u2L zc) : Z :=
  let lft := if negb (ic_total_out zc (u2_is zc x) =? 0) && (err =? Z_BUF_ERROR) then 1 else u2_left zc x in
  if err =? Z_STREAM_END then Z_OK
  else if err =? Z_NEED_DICT then Z_DATA_ERROR
  else if (err =? Z_BUF_ERROR) && negb (lft + u2_aout zc x =? 0) then Z_DATA_ERROR
  else err.

Definition uncompress2Mr0 (src : list Z) (slen0 : Z) : M PState (Z * list Z * Z * Z) :=
  bind lops (lib_malloc lops (zc_isize zc)) (fun s =>
  match s with
  | None => ret lops (Z_MEM_ERROR, [], 0, slen0)
  | Some sp =>
      bind lops (u2_loopM lops zc (Z.to_nat (U2_FUEL 1 (zlength src))) (u2_x0 zc 1 src) None) (fun r =>
      let '(xe, w) := r in
      let '(x, err) := xe in
      bind lops (lib_free lops w) (fun _ => bind lops (lib_free lops (Some sp)) (fun _ =>
      ret lops (u2_rc0 err x, [], 0, u2_slen_out slen0 x))))
  end).

Definition u2_rcsr0 (src : list Z) (slen0 : Z) (r : Z * list Z * Z * Z) : Prop :=
  r = (Z_MEM_ERROR, [], 0, slen0)
  \/ (exists x err, r = (u2_rc0 err x, [], 0, u2_slen_out slen0 x)
        /\ (err = Z_MEM_ERROR \/ u2_loop zc 1 src = Some (x, err))).

(** the post at *destLen = 0: *sourceLen is written; *destLen keeps its 0 (both cells are the call's footprint, as in
    the spec); the destination is not touched *)
Definition runcompress2_post0 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (PL PS : Z) (src : list Z) (slen0 : Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z * list Z * Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => let '(rc, out, tout, slen') := r in
    exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(PL, PL + 8); (PS, PS + 8)] fc'
    /\ a0 = wint rc
    /\ out = [] /\ tout = 0
    /\ rw_cells usegs m' PL [C8 (wz 0)]
    /\ rw_cells usegs m' PS [C8 (wz slen')]
    /\ u2_rcsr0 src slen0 r.

(** uncompress2(dest, &destLen, source, &sourceLen) with *destLen = 0: [dest] is never read or written.
    G380 route (E),            the source is one of [SRCS] (the harness: compress2 of the empty input,
    ZL2W/RtM2UDefs.rt_empty_streams) *)
Definition runcompress2_stmt0 (SRCS : list (list Z)) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (cpS : bptr) (U PL C cl slen PS : Z) (comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m PL [C8 (wz 0)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src -> In src SRCS ->
  rw_cells usegs m PS [C8 (wz slen)] -> bv_unsigned sp <= PS -> PS + 8 <= B -> PS mod 8 = 0 ->
  (PL + 8 <= PS \/ PS + 8 <= PL) ->
  cl <= 1073741824 ->
  lo <= bv_unsigned sp - ZC_WRAP_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS ->
  implM usegs (uncompress2Mr0 src slen) s
        (runcompress2_post0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB PL PS src slen lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS2) fc None m (seg_rom usegs)).

(** c2fam at 1.4 (plain W5P/P/Zc_iface l.429-450, carried to U by        ): the uncompress2 statement at the wrapper
    (       , the harness's callee pc) and its stack; the U wrapper's traps (destLen / sourceLen null or misaligned)
    are excluded by the PL / PS premises *)
Definition runcompress2_stmtW : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (up cpS : bptr) (U kU dlen PL C cl slen PS : Z) (uc comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (up, U, kU) LB -> dlen <= kU -> u8arr usegs m U (to_bytes uc) -> zlength uc = dlen ->
  rw_cells usegs m PL [C8 (wz dlen)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src ->
  rw_cells usegs m PS [C8 (wz slen)] -> bv_unsigned sp <= PS -> PS + 8 <= B -> PS mod 8 = 0 ->
  (PL + 8 <= PS \/ PS + 8 <= PL) ->
  up <> cpS ->
  0 <= dlen <= 268435456 -> cl <= 1073741824 ->
  lo <= bv_unsigned sp - ZC_U2W_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS ->
  implM usegs (uncompress2Mr dlen src slen) s
        (runcompress2_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL PS uc src slen lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS2W) fc None m (seg_rom usegs)).

End WithCeiling0.
