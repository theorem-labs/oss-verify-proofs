(* uncompress2_z's contract in the UBSan image, with s0 / s1 pointing at the uncompress2 frame's destLen / sourceLen
   copies (u+176 / u+168): zfree in a3 at inflateEnd, and the entry registers of inflateInit_'s walk s2 = strm, s1 =
   7176, s3 = len, s4 = left. *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7LibStmt.v, SHA-256
   3cd64093d50c44a17bf9f328085608a8f63c55beca7421d527674194a3fa6449; stated over the image's own segments in place of
   one run's; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: one definition that nothing uses left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7LibStmt.v, SHA-256
   54b1d1bba543f497bff36e708c56470959a2adf6d61e287f9eedd38192b9750d; with the module paths and addresses of this target;
   the room for the output is a variable of 0 to 262,144 bytes, since this harness computes the length that it passes.
   *)

From LinuxProcessSemantics.LinuxProcessSem Require State Run.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.World.TgtO_zlib_uncompress3_fuzzer_ubsan.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StoreOkAnd2More.
Import StoreOkAnd2More.StoreOk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasics. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.Frame.
Import StoreOkAnd2More.Hoare.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LiaFast.
Require Export OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.ZlibStmtBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require S7MemcpyBase_general.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Existing Instance fx0.

#[local] Abbreviation RSEGS := TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments.

Definition U7_BUF    : Z := 0x34230.
Import S7MemcpyBase_general.U7LibStmt.
Definition U7_WIN_N  : Z := 32768.
Definition U7_ZWD    : Z := 320.
Definition U7_RO_LO  : Z := 0x10000.
Definition U7_RO_HI  : Z := 0x22000.
Definition U7_IMG_TOP : Z := 0x95000.
Definition U7_ZCALLOC : Z := 0x17e24.
Definition U7_ZCFREE  : Z := 0x17e34.
Definition U7_ZA     : Z := 0x1526c.
Definition U7_RA_II  : Z := 0x14ef4.
Definition U7_T_ZW   : Z := 0x17c20.
Definition U7_ZB     : Z := 0x17c24.
Definition U7_T_ZE1  : Z := 0x17dec.
Definition U7_T_ZE2  : Z := 0x17e04.
Definition U7_ZC     : Z := 0x17e08.
Definition U7_RA2    : Z := 0x14fb4.   (* 1.4: uncompress2_z after jal inflateEnd *)
Definition U7_HARN_RA : Z := 0x15050.

Definition WA_U7 (u p : Z) : list (word * Z) :=
  [(Z_to_bv 64 (u - U7_FRA), U7_FRA + 112); (Z_to_bv 64 (u + 168), 8); (Z_to_bv 64 (u + 176), 8);
   (Z_to_bv 64 p, U7_INFL_N); (Z_to_bv 64 U7_BUF, U7_BUF_N)].

Definition in_fpw_U7 (u p q n : Z) (a : word) : Prop :=
  let x := bv_unsigned a in
  (u - U7_ZWD <= x < u + 208) \/ (p <= x < p + U7_INFL_N) \/ (U7_BUF <= x < U7_BUF + U7_BUF_N) \/ (q <= x < q + n).

Definition zw_local_stmt_U7 (zw_inv : ZWINV) : Prop :=
  forall u p q n zc sE sW (M M' : word -> option byte),
    (forall a, in_fpw_U7 u p q n a -> M' a = M a) -> zw_inv u p q n zc sE sW M -> zw_inv u p q n zc sE sW M'.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition lib_layout_U7  (zc : Z) (mem : word -> option byte) (u p q n : Z) : Prop :=
  u mod 16 = 0 /\ zc + U7_FRA <= u /\ u + 208 <= 2 ^ 47 /\ U7_IMG_TOP <= zc /\
  p mod 16 = 0 /\ 0 < p /\ p + U7_INFL_N <= zc /\
  (U7_BUF + U7_BUF_N <= p \/ p + U7_INFL_N <= U7_BUF) /\
  0 <= n < 2 ^ 26 /\ 1 <= q /\ q + n <= zc /\
  (q + n <= U7_BUF \/ U7_BUF + U7_BUF_N <= q) /\ (q + n <= p \/ p + U7_INFL_N <= q) /\
  (forall i, 0 <= i < n -> exists b, rdn RSEGS mem (Z_to_bv 64 (q + i)) 1 = Some [b]) /\
  (forall i, U7_RO_LO <= i < U7_RO_HI -> mem (Z_to_bv 64 i) = None) /\
  store_ok RSEGS mem (Z_to_bv 64 (u - U7_FRA)) (Z.to_nat (U7_FRA + 208)) = true /\
  store_ok RSEGS mem (Z_to_bv 64 p) (Z.to_nat U7_INFL_N) = true /\
  (p + U7_INFL_N <= 0x10000 \/ U7_IMG_TOP <= p) /\
  (n = 0 \/ q + n <= 0x10000 \/ U7_IMG_TOP <= q).
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition end_cells_U7  (mem : word -> option byte) (u p : Z) : Prop :=
  rdn RSEGS mem (Z_to_bv 64 (u - 8)) 8 = Some (Z_to_le_bytes 8 U7_RA2) /\
  rdn RSEGS mem (Z_to_bv 64 (u + 56)) 8 = Some (Z_to_le_bytes 8 p) /\
  rdn RSEGS mem (Z_to_bv 64 (u + 72)) 8 = Some (Z_to_le_bytes 8 U7_ZCFREE) /\
  rdn RSEGS mem (Z_to_bv 64 (u + 80)) 8 = Some (Z_to_le_bytes 8 0).
End FXG.

(* 1.4: uncompress2_z does not save s5, so the caller's s5 is carried with s6 .. s11 *) Definition S_ENTRY5 : list reg := [21]%bv ++ S_ENTRY. Definition end_regs_U7 (regs regs' : bvmap 5 word) (u blk : Z) (sE : list Z) : Prop :=
  getr regs' 13 = Z_to_bv 64 U7_ZCFREE /\   (* 1.4 UBSan: inflateEnd loads zfree into a3 *)
  getr regs' 11 = Z_to_bv 64 blk /\ getr regs' 10 = Z_to_bv 64 0 /\
  getr regs' 8 = Z_to_bv 64 (u) /\ getr regs' 2 = Z_to_bv 64 (u - 16) /\
  getr regs' 3 = getr regs 3 /\ getr regs' 4 = getr regs 4 /\
  sregs regs' S_ENTRY5 = sE.

Section CONTRACTS.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Variable zw_inv : ZWINV.

Definition za_stmt_U7 : Prop :=
  forall (regs : bvmap 5 word) (mem : word -> option byte) (u : Z) (pw qw : word) (n osz zc : Z),
  let p := bv_unsigned pw in
  let q := bv_unsigned qw in
  getr regs 2 = Z_to_bv 64 (u - 32) -> getr regs 18 = Z_to_bv 64 (u) -> getr regs 9 = Z_to_bv 64 7176 -> getr regs 10 = pw ->
  getr regs 19 = Z_to_bv 64 n -> getr regs 20 = Z_to_bv 64 osz -> 0 <= osz <= U7_BUF_N ->
  lib_layout_U7 zc mem u p q n ->
  rdn RSEGS mem (Z_to_bv 64 (u - 32)) 8 = Some (Z_to_le_bytes 8 U7_BUF) ->
  rdn RSEGS mem (Z_to_bv 64 (u - 24)) 8 = Some (Z_to_le_bytes 8 (u + 168)) ->
  rdn RSEGS mem (Z_to_bv 64 (u - 16)) 8 = Some (Z_to_le_bytes 8 (u + 176)) ->
  rdn RSEGS mem (Z_to_bv 64 (u - 8)) 8 = Some (Z_to_le_bytes 8 U7_RA_II) ->
  rdn RSEGS mem (Z_to_bv 64 (u)) 8 = Some (word_to_le_bytes 8 qw) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 8)) 4 = Some (Z_to_le_bytes 4 0) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 64)) 8 = Some (Z_to_le_bytes 8 U7_ZCALLOC) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 72)) 8 = Some (Z_to_le_bytes 8 U7_ZCFREE) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 80)) 8 = Some (Z_to_le_bytes 8 0) ->
  exists (regs' : bvmap 5 word) (mem' : word -> option byte) (pc' : Z),
    msteps RSEGS (mkst regs (Z_to_bv 64 U7_ZA) mem (seg_rom RSEGS)) (mkst regs' (Z_to_bv 64 pc') mem' (seg_rom RSEGS))
    /\ frame_mod mem mem' (WA_U7 u p)
    /\ (
           (pc' = U7_T_ZE2 /\ end_regs_U7 regs regs' u p (sregs regs S_ENTRY5) /\ end_cells_U7 mem' u p)
        \/
           (pc' = U7_T_ZW /\
            getr regs' 13 = Z_to_bv 64 U7_ZCALLOC /\ getr regs' 10 = Z_to_bv 64 0 /\
            getr regs' 11 = Z_to_bv 64 U7_WIN_N /\ getr regs' 12 = Z_to_bv 64 1 /\
            getr regs' 2 = Z_to_bv 64 (u - U7_ZWD) /\
            getr regs' 3 = getr regs 3 /\ getr regs' 4 = getr regs 4 /\
            zw_inv u p q n zc (sregs regs S_ENTRY5) (sregs regs' S_ALL) mem')).

Definition zb_stmt_U7 : Prop :=
  forall (regs : bvmap 5 word) (mem : word -> option byte) (u : Z) (pw qw ww : word) (n zc : Z) (sE sW : list Z),
  let p := bv_unsigned pw in
  let q := bv_unsigned qw in
  let w := bv_unsigned ww in
  getr regs 2 = Z_to_bv 64 (u - U7_ZWD) -> getr regs 10 = ww -> sregs regs S_ALL = sW ->
  zw_inv u p q n zc sE sW mem ->
  lib_layout_U7 zc mem u p q n ->
  w mod 16 = 0 -> 0 < w -> w + U7_WIN_N <= zc ->
  (U7_BUF + U7_BUF_N <= w \/ w + U7_WIN_N <= U7_BUF) -> (p + U7_INFL_N <= w \/ w + U7_WIN_N <= p) ->
  (q + n <= w \/ w + U7_WIN_N <= q) ->
  (w + U7_WIN_N <= 0x10000 \/ U7_IMG_TOP <= w) ->
  store_ok RSEGS mem ww (Z.to_nat U7_WIN_N) = true ->
  exists (regs' : bvmap 5 word) (mem' : word -> option byte),
    msteps RSEGS (mkst regs (Z_to_bv 64 U7_ZB) mem (seg_rom RSEGS)) (mkst regs' (Z_to_bv 64 U7_T_ZE1) mem' (seg_rom RSEGS))
    /\ frame_mod mem mem' (WA_U7 u p ++ [(ww, U7_WIN_N)])
    /\ end_regs_U7 regs regs' u w sE /\ end_cells_U7 mem' u p.

Definition zb0_stmt_U7 : Prop :=
  forall (regs : bvmap 5 word) (mem : word -> option byte) (u : Z) (pw qw : word) (n zc : Z) (sE sW : list Z),
  let p := bv_unsigned pw in
  let q := bv_unsigned qw in
  getr regs 2 = Z_to_bv 64 (u - U7_ZWD) -> getr regs 10 = Z_to_bv 64 0 -> sregs regs S_ALL = sW ->
  zw_inv u p q n zc sE sW mem ->
  lib_layout_U7 zc mem u p q n ->
  exists (regs' : bvmap 5 word) (mem' : word -> option byte),
    msteps RSEGS (mkst regs (Z_to_bv 64 U7_ZB) mem (seg_rom RSEGS)) (mkst regs' (Z_to_bv 64 U7_T_ZE2) mem' (seg_rom RSEGS))
    /\ frame_mod mem mem' (WA_U7 u p)
    /\ end_regs_U7 regs regs' u p sE /\ end_cells_U7 mem' u p.

End CONTRACTS.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition zc_stmt_U7  : Prop :=
  forall (regs : bvmap 5 word) (mem : word -> option byte) (u : Z) (v0 v1 v2 v3 v4 v5 : word),
  getr regs 2 = Z_to_bv 64 (u - 16) -> getr regs 8 = Z_to_bv 64 (u) ->
  u mod 16 = 0 -> U7_IMG_TOP <= u - 16 -> u + 208 <= 2 ^ 47 ->
  store_ok RSEGS mem (Z_to_bv 64 (u - 16)) (Z.to_nat 224) = true ->
  rdn RSEGS mem (Z_to_bv 64 (u - 8)) 8 = Some (Z_to_le_bytes 8 U7_RA2) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 152)) 8 = Some (Z_to_le_bytes 8 U7_HARN_RA) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 144)) 8 = Some (word_to_le_bytes 8 v0) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 136)) 8 = Some (word_to_le_bytes 8 v1) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 128)) 8 = Some (word_to_le_bytes 8 v2) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 120)) 8 = Some (word_to_le_bytes 8 v3) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 112)) 8 = Some (word_to_le_bytes 8 v4) ->
  (* 1.4: uncompress2_z saves ra and s0..s4 only (frame 160); v5 is kept, unused, so the arity is unchanged *)
  exists (regs' : bvmap 5 word) (mem' : word -> option byte),
    msteps RSEGS (mkst regs (Z_to_bv 64 U7_ZC) mem (seg_rom RSEGS)) (mkst regs' (Z_to_bv 64 U7_HARN_RA) mem' (seg_rom RSEGS))
    /\ frame_mod mem mem' [(Z_to_bv 64 (u + 56), 8)]
    /\ getr regs' 2 = Z_to_bv 64 (u + 160)
    /\ getr regs' 8 = v0 /\ getr regs' 9 = v1 /\ getr regs' 18 = v2
    /\ getr regs' 19 = v3 /\ getr regs' 20 = v4 /\ getr regs' 21 = getr regs 21
    /\ (forall r : reg, In r ([3; 4]%bv ++ S_ENTRY) -> getr regs' r = getr regs r).
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Record zlib_u2_contract_U7  : Type := ZU2C_U7 {
  zw_inv_U7   : ZWINV;
  zw_local_U7 : zw_local_stmt_U7 zw_inv_U7;
  run_za_U7   : za_stmt_U7 zw_inv_U7;
  run_zb_U7   : zb_stmt_U7 zw_inv_U7;
  run_zb0_U7  : zb0_stmt_U7 zw_inv_U7;
  run_zc_U7   : zc_stmt_U7 }.
End FXG.

