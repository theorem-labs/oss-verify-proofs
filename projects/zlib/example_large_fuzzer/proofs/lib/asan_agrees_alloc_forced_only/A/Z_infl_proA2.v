(* Moved from the 1.3.1 proof onto the 1.4 inflate: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. *)
(* reloc-zl14c 9c41ed152d2db6222f30f7738fa3912c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZA_kit Z_infl_defsA Z_infl_proA.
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

Definition IPRO_B : Z := 0x9c93c.

Lemma ipro_wB : forall (usp spb Fr S : Z) (jh js j528 : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0x61a000 <= Fr -> Fr mod 64 = 0 -> (Fr + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 64 < 2^47 -> 0x7fff7f800000 <= spb -> spb + 656 < 2^47 ->
  0 <= usp < 2^63 -> Fr + 64 <= spb -> 0 < S < 2^47 ->
  rw_cells asegs m Fr [CB 24 jh] -> rw_cells asegs m (shad Fr) [CB 8 js] -> rw_cells asegs m (spb + 528) [CB 8 j528] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (x12 x13 : word),
      ms = MS (mkR (wz IPRO_RA1) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) (wz (-15)) x12 x13 (wz (-13)) a5 a6 a7 (wz S) s3 s4 (wz SHB) s6 (wz (-2)) (wz (shad Fr)) (wz Fr) s10 s11 t3 t4 t5 t6)
             F (wz IPRO_B) fc None m' (seg_rom asegs)
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 8); (spb + 528, spb + 536)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' Fr [C8 (wz 1102416563); C8 (wz 0x16f52); C8 (wz ZA_INFLATE)] /\ rw_cells asegs m' (shad Fr) ifake_sh
      /\ rw_cells asegs m' (spb + 528) [C8 (wz Fr)])
    (MS (mkR (wz IPRO_RA1) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) a1 a2 a3 a4 a5 a6 a7 (wz S) s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz IPRO_RA1)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros F0 F64 FHI FH SPA SPH USP SEPS HS HDR SHF SLOT MI. rewrite (ret_pc_even IPRO_RA1) by (unfold IPRO_RA1; lia).
  unfold IPRO_RA1, IPRO_B, ifake_sh, ZA_INFLATE in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 8); (spb + 528, spb + 536)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 64 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 8 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 8 <= spb) by (Z.div_mod_to_equations; lia).
  apply (rw_cells_split_CB asegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zhide.
  zstep. zstep. ifT.
  lstep. zstep. zstep. zstep. zstep. rewrite E3. zstep. zstep. zstep. zstep. lstep. lstep. lstep.
  zstep. zstep. ls. ls. ls. ls. zstep. ls. ls. ls. ls.
  zstep. zstep. ifT.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [first [exact MU| replace (Fr / 8 + 2147450888) with (Fr / 8 + 2147450880 + 8) by lia; exact MU]|].
  split; [exact WM|]. split; [assumption|]. split; [exact HDR|]. split; [exact SHF| exact SLOT].
Qed.
