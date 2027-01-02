(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7LibStmt.v, SHA-256
   2005602718d4e6c142d8929c07694fe6ce5dab2fa894a2bd4c79a696c054784c; stated over the image's own segments in place of
   one run's; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one definition that nothing uses left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7LibStmt.v, SHA-256
   5ec4210ecb65361e30d9af53ee902e28c07660fc6cb98d3bca282e27d5acc719; with the module paths and addresses of this target;
   the room for the output is a variable of 0 to 262,144 bytes, since this harness computes the length that it passes.
   *)

From LinuxProcessSemantics.LinuxProcessSem Require State Run.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.World.SrcO_zlib_zlib_uncompress3_fuzzer_repro.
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

#[local] Abbreviation RSEGS := SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments.

Definition S7_BUF    : Z := 0x32f60.
Import S7MemcpyBase_general.S7LibStmt.
Definition S7_WIN_N  : Z := 32768.
Definition S7_ZWD    : Z := 288.
Definition S7_RO_LO  : Z := 0x10000.
Definition S7_RO_HI  : Z := 0x21000.
Definition S7_IMG_TOP : Z := 0x94000.
Definition S7_ZCALLOC : Z := 0x172c8.
Definition S7_ZCFREE  : Z := 0x172d8.
Definition S7_ZA     : Z := 0x151d4.
Definition S7_RA_II  : Z := 0x14e8c.
Definition S7_T_ZW   : Z := 0x1711c.
Definition S7_ZB     : Z := 0x17120.
Definition S7_T_ZE1  : Z := 0x17294.
Definition S7_T_ZE2  : Z := 0x172ac.
Definition S7_ZC     : Z := 0x172b0.
Definition S7_RA2    : Z := 0x14f4c.   (* 1.4: uncompress2_z after jal inflateEnd *)
Definition S7_HARN_RA : Z := 0x14fcc. (* 1.4: the uncompress2 wrapper after jal uncompress2_z *)

Definition WA_S7 (u p : Z) : list (word * Z) :=
  [(Z_to_bv 64 (u - S7_FRA), S7_FRA + 112); (Z_to_bv 64 (u + 168), 8); (Z_to_bv 64 (u + 176), 8);
   (Z_to_bv 64 p, S7_INFL_N); (Z_to_bv 64 S7_BUF, S7_BUF_N)].

Definition in_fpw_S7 (u p q n : Z) (a : word) : Prop :=
  let x := bv_unsigned a in
  (u - S7_ZWD <= x < u + 208) \/ (p <= x < p + S7_INFL_N) \/ (S7_BUF <= x < S7_BUF + S7_BUF_N) \/ (q <= x < q + n).

Definition zw_local_stmt_S7 (zw_inv : ZWINV) : Prop :=
  forall u p q n zc sE sW (M M' : word -> option byte),
    (forall a, in_fpw_S7 u p q n a -> M' a = M a) -> zw_inv u p q n zc sE sW M -> zw_inv u p q n zc sE sW M'.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition lib_layout_S7  (zc : Z) (mem : word -> option byte) (u p q n : Z) : Prop :=
  u mod 16 = 0 /\ zc + S7_FRA <= u /\ u + 208 <= 2 ^ 47 /\ S7_IMG_TOP <= zc /\
  p mod 16 = 0 /\ 0 < p /\ p + S7_INFL_N <= zc /\
  (S7_BUF + S7_BUF_N <= p \/ p + S7_INFL_N <= S7_BUF) /\
  0 <= n < 2 ^ 26 /\ 1 <= q /\ q + n <= zc /\
  (q + n <= S7_BUF \/ S7_BUF + S7_BUF_N <= q) /\ (q + n <= p \/ p + S7_INFL_N <= q) /\
  (forall i, 0 <= i < n -> exists b, rdn RSEGS mem (Z_to_bv 64 (q + i)) 1 = Some [b]) /\
  (forall i, S7_RO_LO <= i < S7_RO_HI -> mem (Z_to_bv 64 i) = None) /\
  store_ok RSEGS mem (Z_to_bv 64 (u - S7_FRA)) (Z.to_nat (S7_FRA + 208)) = true /\
  store_ok RSEGS mem (Z_to_bv 64 p) (Z.to_nat S7_INFL_N) = true /\
  (p + S7_INFL_N <= 0x10000 \/ S7_IMG_TOP <= p) /\
  (n = 0 \/ q + n <= 0x10000 \/ S7_IMG_TOP <= q).
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition end_cells_S7  (mem : word -> option byte) (u p : Z) : Prop :=
  rdn RSEGS mem (Z_to_bv 64 (u - 8)) 8 = Some (Z_to_le_bytes 8 S7_RA2) /\
  rdn RSEGS mem (Z_to_bv 64 (u + 56)) 8 = Some (Z_to_le_bytes 8 p) /\
  rdn RSEGS mem (Z_to_bv 64 (u + 72)) 8 = Some (Z_to_le_bytes 8 S7_ZCFREE) /\
  rdn RSEGS mem (Z_to_bv 64 (u + 80)) 8 = Some (Z_to_le_bytes 8 0).
End FXG.

(* 1.4: uncompress2_z does not save s5, so the caller's s5 is carried with s6 .. s11 *) Definition S_ENTRY5 : list reg := [21]%bv ++ S_ENTRY. Definition end_regs_S7 (regs regs' : bvmap 5 word) (u blk : Z) (sE : list Z) : Prop :=
  getr regs' 14 = Z_to_bv 64 S7_ZCFREE /\ getr regs' 11 = Z_to_bv 64 blk /\ getr regs' 10 = Z_to_bv 64 0 /\
  getr regs' 8 = Z_to_bv 64 (u) /\ getr regs' 2 = Z_to_bv 64 (u - 16) /\
  getr regs' 3 = getr regs 3 /\ getr regs' 4 = getr regs 4 /\
  sregs regs' S_ENTRY5 = sE.

Section CONTRACTS.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Variable zw_inv : ZWINV.

Definition za_stmt_S7 : Prop :=
  forall (regs : bvmap 5 word) (mem : word -> option byte) (u : Z) (pw qw : word) (n osz zc : Z),
  let p := bv_unsigned pw in
  let q := bv_unsigned qw in
  getr regs 2 = Z_to_bv 64 (u - 32) -> getr regs 9 = Z_to_bv 64 (u) -> getr regs 10 = pw ->
  getr regs 19 = Z_to_bv 64 n -> getr regs 20 = Z_to_bv 64 osz -> 0 <= osz <= S7_BUF_N ->
  lib_layout_S7 zc mem u p q n ->
  rdn RSEGS mem (Z_to_bv 64 (u - 32)) 8 = Some (Z_to_le_bytes 8 S7_BUF) ->
  rdn RSEGS mem (Z_to_bv 64 (u - 24)) 8 = Some (Z_to_le_bytes 8 (u + 168)) ->
  rdn RSEGS mem (Z_to_bv 64 (u - 16)) 8 = Some (Z_to_le_bytes 8 (u + 176)) ->
  rdn RSEGS mem (Z_to_bv 64 (u - 8)) 8 = Some (Z_to_le_bytes 8 S7_RA_II) ->
  rdn RSEGS mem (Z_to_bv 64 (u)) 8 = Some (word_to_le_bytes 8 qw) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 8)) 4 = Some (Z_to_le_bytes 4 0) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 64)) 8 = Some (Z_to_le_bytes 8 S7_ZCALLOC) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 72)) 8 = Some (Z_to_le_bytes 8 S7_ZCFREE) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 80)) 8 = Some (Z_to_le_bytes 8 0) ->
  exists (regs' : bvmap 5 word) (mem' : word -> option byte) (pc' : Z),
    msteps RSEGS (mkst regs (Z_to_bv 64 S7_ZA) mem (seg_rom RSEGS)) (mkst regs' (Z_to_bv 64 pc') mem' (seg_rom RSEGS))
    /\ frame_mod mem mem' (WA_S7 u p)
    /\ (
           (pc' = S7_T_ZE2 /\ end_regs_S7 regs regs' u p (sregs regs S_ENTRY5) /\ end_cells_S7 mem' u p)
        \/
           (pc' = S7_T_ZW /\
            getr regs' 13 = Z_to_bv 64 S7_ZCALLOC /\ getr regs' 10 = Z_to_bv 64 0 /\
            getr regs' 11 = Z_to_bv 64 S7_WIN_N /\ getr regs' 12 = Z_to_bv 64 1 /\
            getr regs' 2 = Z_to_bv 64 (u - S7_ZWD) /\
            getr regs' 3 = getr regs 3 /\ getr regs' 4 = getr regs 4 /\
            zw_inv u p q n zc (sregs regs S_ENTRY5) (sregs regs' S_ALL) mem')).

Definition zb_stmt_S7 : Prop :=
  forall (regs : bvmap 5 word) (mem : word -> option byte) (u : Z) (pw qw ww : word) (n zc : Z) (sE sW : list Z),
  let p := bv_unsigned pw in
  let q := bv_unsigned qw in
  let w := bv_unsigned ww in
  getr regs 2 = Z_to_bv 64 (u - S7_ZWD) -> getr regs 10 = ww -> sregs regs S_ALL = sW ->
  zw_inv u p q n zc sE sW mem ->
  lib_layout_S7 zc mem u p q n ->
  w mod 16 = 0 -> 0 < w -> w + S7_WIN_N <= zc ->
  (S7_BUF + S7_BUF_N <= w \/ w + S7_WIN_N <= S7_BUF) -> (p + S7_INFL_N <= w \/ w + S7_WIN_N <= p) ->
  (q + n <= w \/ w + S7_WIN_N <= q) ->
  (w + S7_WIN_N <= 0x10000 \/ S7_IMG_TOP <= w) ->
  store_ok RSEGS mem ww (Z.to_nat S7_WIN_N) = true ->
  exists (regs' : bvmap 5 word) (mem' : word -> option byte),
    msteps RSEGS (mkst regs (Z_to_bv 64 S7_ZB) mem (seg_rom RSEGS)) (mkst regs' (Z_to_bv 64 S7_T_ZE1) mem' (seg_rom RSEGS))
    /\ frame_mod mem mem' (WA_S7 u p ++ [(ww, S7_WIN_N)])
    /\ end_regs_S7 regs regs' u w sE /\ end_cells_S7 mem' u p.

Definition zb0_stmt_S7 : Prop :=
  forall (regs : bvmap 5 word) (mem : word -> option byte) (u : Z) (pw qw : word) (n zc : Z) (sE sW : list Z),
  let p := bv_unsigned pw in
  let q := bv_unsigned qw in
  getr regs 2 = Z_to_bv 64 (u - S7_ZWD) -> getr regs 10 = Z_to_bv 64 0 -> sregs regs S_ALL = sW ->
  zw_inv u p q n zc sE sW mem ->
  lib_layout_S7 zc mem u p q n ->
  exists (regs' : bvmap 5 word) (mem' : word -> option byte),
    msteps RSEGS (mkst regs (Z_to_bv 64 S7_ZB) mem (seg_rom RSEGS)) (mkst regs' (Z_to_bv 64 S7_T_ZE2) mem' (seg_rom RSEGS))
    /\ frame_mod mem mem' (WA_S7 u p)
    /\ end_regs_S7 regs regs' u p sE /\ end_cells_S7 mem' u p.

End CONTRACTS.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition zc_stmt_S7  : Prop :=
  forall (regs : bvmap 5 word) (mem : word -> option byte) (u : Z) (v0 v1 v2 v3 v4 v5 : word),
  getr regs 2 = Z_to_bv 64 (u - 16) -> getr regs 8 = Z_to_bv 64 (u) ->
  u mod 16 = 0 -> S7_IMG_TOP <= u - 16 -> u + 208 <= 2 ^ 47 ->
  store_ok RSEGS mem (Z_to_bv 64 (u - 16)) (Z.to_nat 224) = true ->
  rdn RSEGS mem (Z_to_bv 64 (u - 8)) 8 = Some (Z_to_le_bytes 8 S7_RA2) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 152)) 8 = Some (Z_to_le_bytes 8 S7_HARN_RA) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 144)) 8 = Some (word_to_le_bytes 8 v0) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 136)) 8 = Some (word_to_le_bytes 8 v1) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 128)) 8 = Some (word_to_le_bytes 8 v2) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 120)) 8 = Some (word_to_le_bytes 8 v3) ->
  rdn RSEGS mem (Z_to_bv 64 (u + 112)) 8 = Some (word_to_le_bytes 8 v4) ->
  (* 1.4: uncompress2_z saves ra and s0..s4 only (frame 160); v5 is kept, unused, so the arity is unchanged *)
  exists (regs' : bvmap 5 word) (mem' : word -> option byte),
    msteps RSEGS (mkst regs (Z_to_bv 64 S7_ZC) mem (seg_rom RSEGS)) (mkst regs' (Z_to_bv 64 S7_HARN_RA) mem' (seg_rom RSEGS))
    /\ frame_mod mem mem' [(Z_to_bv 64 (u + 56), 8)]
    /\ getr regs' 2 = Z_to_bv 64 (u + 160)
    /\ getr regs' 8 = v0 /\ getr regs' 9 = v1 /\ getr regs' 18 = v2
    /\ getr regs' 19 = v3 /\ getr regs' 20 = v4 /\ getr regs' 21 = getr regs 21
    /\ (forall r : reg, In r ([3; 4]%bv ++ S_ENTRY) -> getr regs' r = getr regs r).
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Record zlib_u2_contract_S7  : Type := ZU2C_S7 {
  zw_inv_S7   : ZWINV;
  zw_local_S7 : zw_local_stmt_S7 zw_inv_S7;
  run_za_S7   : za_stmt_S7 zw_inv_S7;
  run_zb_S7   : zb_stmt_S7 zw_inv_S7;
  run_zb0_S7  : zb0_stmt_S7 zw_inv_S7;
  run_zc_S7   : zc_stmt_S7 }.
End FXG.

