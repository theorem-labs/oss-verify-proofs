(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                     md5                                 ; global table                     (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_proA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (0) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_proA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta d4e40cb99170bb2944f9d160ac92ec41 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Definition IPRO_RA1 : Z := 0x9f204.

(* [A14 build a8p2] at the stack-malloc call (       ) 1.4 holds SHB in s5 and flush in s6 (        over
          ..       ; 1.3.1 had flush in s5 and SHB in s9); the step count to the call is unchanged (28 + the jal). *)

Lemma ipro_wA0 : forall (usp lo S flush : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : mem),
  stk asegs m lo usp -> lo <= usp - 640 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (a1' : word) (j : list byte),
      ms = entry_st (wz IPRO_RA1) (wz (usp + -640)) gp tp t0 t1 t2 (wz usp) (wz (usp + -640))
             (wz 64) a1' (wz 1) a3 a4 a5 a6 a7 (wz S) s3 s4 (wz SHB) (wz flush) s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 640, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -640)
      /\ rw_cells asegs m1 (usp + -640) (C8 (wz 0) :: CB 528 j :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz S) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_INFLATE m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_INFLATE, IPRO_RA1, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, isaved_regs in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 640, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 640%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 640 _ [] [8; 528; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -640)) by lia. replace (32 * ((usp + -640) / 32)) with (usp + -640) by (Z.div_mod_to_equations; lia).
  zstep. zstep. lstep. lstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. zstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Lemma ipro_wA16 : forall (usp lo S flush : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : mem),
  stk asegs m lo usp -> lo <= usp - 656 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (a1' : word) (jg0 j jg : list byte),
      ms = entry_st (wz IPRO_RA1) (wz (usp + -656)) gp tp t0 t1 t2 (wz usp) (wz (usp + -656))
             (wz 64) a1' (wz 1) a3 a4 a5 a6 a7 (wz S) s3 s4 (wz SHB) (wz flush) s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 656, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -656)
      /\ rw_cells asegs m1 (usp + -656) (CB 16 jg0 :: C8 (wz 0) :: CB 512 j :: CB 16 jg :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz S) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_INFLATE m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_INFLATE, IPRO_RA1, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, isaved_regs in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 656, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 656%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 656 _ [] [16; 8; 512; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -640)) by lia. replace (32 * ((usp + -640) / 32)) with (usp + -656) by (Z.div_mod_to_equations; lia).
  zstep. zstep. lstep. lstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. zstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.
