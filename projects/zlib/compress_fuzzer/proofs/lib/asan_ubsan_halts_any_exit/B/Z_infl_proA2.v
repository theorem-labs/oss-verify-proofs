(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/R_qdrain.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 45 of its 59 lines of code are new or changed and 416 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments are brought up to
   date. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_infl_defsA Z_infl_proA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_ubsan_halts_any_exit.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

Definition IPRO_B : Z := 0x9e0e0.

Lemma ipro_wB : forall (usp spb Fr S flush : Z) (jh js j560 : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0x5f8f00 <= Fr -> Fr mod 64 = 0 -> (Fr + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 64 < 2^47 -> 0x7fff7f800000 <= spb -> spb + 688 < 2^47 ->
  0 <= usp < 2^63 -> Fr + 64 <= spb -> 0 < S < 2^47 ->
  rw_cells bsegs m Fr [CB 24 jh] -> rw_cells bsegs m (shad Fr) [CB 8 js] -> rw_cells bsegs m (spb + 560) [CB 8 j560] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (x12 x13 : word),
      ms = MS (mkR (wz Fr) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) (wz (-15)) x12 x13 (wz (-13)) a5 a6 a7
               (wz S) (wz flush) s5 (wz SHB) s10 s8 (wz (shad Fr)) s7 (wz (-2)) (wz Fr) t3 t4 t5 t6)
             F (wz IPRO_B) fc None m' (seg_rom bsegs)
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 8); (spb + 560, spb + 568)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' Fr [C8 (wz 1102416563); C8 (wz 0x16f81); C8 (wz ZA_INFLATE)] (* the frame descriptor, as in ifake of Z_infl_defsA *) /\ rw_cells bsegs m' (shad Fr) ifake_sh
      /\ rw_cells bsegs m' (spb + 560) [C8 (wz Fr)])
    (MS (mkR (wz IPRO_RA1) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             (wz S) (wz flush) s5 (wz SHB) s10 s8 s4 s7 s6 s11 t3 t4 t5 t6) F (ret_pc (wz IPRO_RA1)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros F0 F64 FHI FH SPA SPH USP SEPS HS HDR SHF SLOT MI. rewrite (ret_pc_even IPRO_RA1) by (unfold IPRO_RA1; lia).
  unfold IPRO_RA1, IPRO_B, ifake_sh, ZA_INFLATE in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 8); (spb + 560, spb + 568)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 64 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 8 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 8 <= spb) by (Z.div_mod_to_equations; lia).
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zhide.
  zstep. zstep. zstep. ifT.
  lstep. lstep. lstep. lstep. zstep. rewrite E3. zstep. zstep. zstep. zstep. lstep. lstep. lstep.
  zstep. zstep. ls. ls. ls. ls. zstep. ls. ls. ls. ls.
  zstep. zstep. ifT.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [first [exact MU| replace (Fr / 8 + 2147450888) with (Fr / 8 + 2147450880 + 8) by lia; exact MU]|].
  split; [exact WM|]. split; [assumption|]. split; [exact HDR|]. split; [exact SHF| exact SLOT].
Qed.
