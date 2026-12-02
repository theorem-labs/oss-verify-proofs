(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                       md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                     md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (0) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (0) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 7d92f539098bbd2121bdcffbf8850143 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Definition IPRO_RA1 : Z := 0xa0d7c.

Lemma ipro_wA0 : forall (usp lo S flush : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : mem),
  stk bsegs m lo usp -> lo <= usp - 672 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' : word) (j : list byte),
      ms = entry_st (wz IPRO_RA1) (wz (usp + -672)) gp tp t0 t1 t2 (wz usp) (wz (usp + -672))
             (wz 64) a1' (wz 1) a3 a4 a5 a6 a7 (wz S) (wz flush) s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 672, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -672)
      /\ rw_cells bsegs m1 (usp + -672) (C8 (wz 0) :: CB 560 j :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz S) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_INFLATE m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_INFLATE, IPRO_RA1, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, isaved_regs in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 672, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 672%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 672 _ [] [8; 560; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -672)) by lia. replace (32 * ((usp + -672) / 32)) with (usp + -672) by (Z.div_mod_to_equations; lia).
  zstep. zstep. lstep. lstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. zstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Lemma ipro_wA16 : forall (usp lo S flush : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : mem),
  stk bsegs m lo usp -> lo <= usp - 688 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' : word) (jg0 j jg : list byte),
      ms = entry_st (wz IPRO_RA1) (wz (usp + -688)) gp tp t0 t1 t2 (wz usp) (wz (usp + -688))
             (wz 64) a1' (wz 1) a3 a4 a5 a6 a7 (wz S) (wz flush) s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 688, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -688)
      /\ rw_cells bsegs m1 (usp + -688) (CB 16 jg0 :: C8 (wz 0) :: CB 544 j :: CB 16 jg :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz S) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_INFLATE m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_INFLATE, IPRO_RA1, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, isaved_regs in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 688, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 688%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 688 _ [] [16; 8; 544; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -672)) by lia. replace (32 * ((usp + -672) / 32)) with (usp + -688) by (Z.div_mod_to_equations; lia).
  zstep. zstep. lstep. lstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. zstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.
