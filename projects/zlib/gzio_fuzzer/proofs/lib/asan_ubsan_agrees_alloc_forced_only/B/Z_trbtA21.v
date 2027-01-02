(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 66 of its 85 lines of code are new or changed and 1718 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trbtA21.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit Z_bkit Z_bkit2 Z_trbtA_iface Z_trbtA11 Z_trbtA13 Z_trbtA18 Z_trbtA19 Z_trbtA20.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.

Local Notation wz := (Z_to_bv 64).

Definition BT_FLAG : Z := 0xada64.
Definition BT_EPI : Z := 0xadaa0.

Section REL.
Variable L : dlay.

Lemma btA_rel1 : forall (T Fr mc stp : Z) (js j352 : list byte) (h1 h2 : word)
    (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells bsegs m (Z.shiftr Fr 3 + SHB) (btF_sh1 js) -> rw_cells bsegs m Fr [C8 (wz 0x41b58ab3); C8 h1; C8 h2] ->
  rw_cells bsegs m (bv_unsigned x9) (btB_slots L T Fr stp mc j352) -> mem_inv bsegs m ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> 0xcb168 <= Z.shiftr Fr 3 + SHB -> (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 -> 0 < dl_As L ->
  evt bsegs (fun ms' => exists x10' m',
      ms' = MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10' (wz Fr) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) x29 x30 x31)
               F (wz BT_FLAG) fc None m' (seg_rom bsegs)
      /\ munch [(Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (Fr, Fr + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (bv_unsigned x9) (btB_slots L T Fr stp mc j352))
    (MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) x29 x30 x31)
        F (wz GC_EXIT) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros SHF HDR SL MI F0 F64 FH SH0 SEPfs SP9 SPH SEPf9 SEPs9 Rs0.
  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (Fr, Fr + 8)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold btF_sh1 in SHF. unfold btB_slots, shl in SL. cbv zeta in SL. unfold GC_EXIT.
  zhide.
  zstep. sbz. sbz. sbz. sbz.
  zstep. zs2. zstep. zs.
  zstep. zstep. br_cases K; [exfalso; lia|].
  zstep. remember (Z.shiftr Fr 3 + SHB) as SF eqn:ESF. do 16 sbz. subst SF.
  apply evt_done. unfold BT_FLAG. do 2 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  unfold btB_slots, shl. cbv zeta. exact SL.
Qed.

Lemma btA_rel2 : forall (fl : Z) (x : byte) (T Fr : Z)
    (x1 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ro_cells bsegs m (Fr + 120) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 x] -> mem_inv bsegs m -> 0 < fl < 2^47 -> 0 < Fr -> Fr + 128 < 2^47 ->
  evt bsegs (fun ms' => exists m',
      ms' = MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 (wz fl) (wz Fr) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) x29 x30 x31)
               F (wz BT_EPI) fc None m' (seg_rom bsegs)
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)])
    (MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 (wz Fr) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) x29 x30 x31)
        F (wz BT_FLAG) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FLP FLC MI FL0 F0 FH.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold BT_FLAG.
  zhide.
  zstep. sbz. zstep.
  apply evt_done. unfold BT_EPI. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

Lemma btA_epi : forall (usp : Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (x1 x2 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells bsegs m (usp + -104) (btA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> mem_inv bsegs m -> 480 <= usp -> usp < 2^63 ->
  evt bsegs (fun ms' => ret_stF ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x10 m ms')
    (MS (mkR x1 x2 gp tp x5 x6 x7 (wz usp) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz BT_EPI) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros SAV MI U0 UH. unfold btA_saved in SAV. unfold BT_EPI.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zstep. do 13 zstep. zstep. zstep.
  apply evt_done. unfold ret_stF. do 16 eexists. reflexivity.
Qed.
End REL.
