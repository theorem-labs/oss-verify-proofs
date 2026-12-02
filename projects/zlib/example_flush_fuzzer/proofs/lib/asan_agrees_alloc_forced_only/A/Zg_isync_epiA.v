(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_proA2 Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.

Definition ISY_EPI_1B : Z := 0xa27d0.
Definition ISY_EPI_2 : Z := 0xa27fc.
Definition ISY_RETIRED : Z := 1172321806.     (* 0x45e0360e, kRetiredStackFrameMagic *)

(** the fake frame's shadow after the epilogue: 8 bytes 0xf5 (stack after return) *)
Definition isy_fake_shF : list cell :=
  [C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11))].

Lemma isy_epi1a : forall (Fr : Z) (h0 h22 h2 : word)
    (x1 x2 gp tp x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  0x61a000 <= Fr -> Fr mod 64 = 0 -> (Fr + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 64 < 2^47 ->
  rw_cells asegs m (shad Fr) ifake_sh -> rw_cells asegs m Fr [C8 h0; C8 h22; C8 h2] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (y12 : word),
      ms = MS (mkR x1 x2 gp tp x5 x6 x7 x8 x9 (wz Fr) x11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz Fr) (wz (shad Fr)) x26 x27 x28 x29 x30 x31)
              F (wz ISY_EPI_1B) fc None m' (seg_rom asegs)
      /\ munch [(shad Fr, shad Fr + 8); (Fr, Fr + 8)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (shad Fr) isy_fake_shF /\ rw_cells asegs m' Fr [C8 (wz ISY_RETIRED); C8 h22; C8 h2])
    (MS (mkR x1 x2 gp tp x5 x6 x7 x8 x9 (wz Fr) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz Fr) (wz (shad Fr)) x26 x27 x28 x29 x30 x31)
        F (wz ISY_X) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros F0 F64 FHI FH SHF HDR MI. unfold ifake_sh, isy_fake_shF, ISY_RETIRED in *.
  pose proof (shad_range Fr ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
  unfold shad, SHB in *.
  assert (SEPH : Fr + 64 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 8 <= Fr) by (clear - F0 FHI; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 8); (Fr, Fr + 8)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide. unfold ISY_X, ISY_EPI_1B.
  (* li a2,-8 ; sb a2,4(s9) ; lui ; addw ; sd a2,0(s8) ; beqz a0 (not taken) ; li a2,-11 ; 8 x sb a2,k(s9) *)
  lstep. ls. lstep. lstep. lstep. lstep. bf. lstep.
  ls. ls. ls. ls. ls. ls. ls. ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450880 + 8) with (Fr / 8 + 2147450888) in MU by lia; exact MU|]. split; [exact WM|]. split; [assumption|]. split; assumption.
Qed.

Lemma isy_epi1b : forall (Fr fl : Z) (x : byte)
    (x1 x2 gp tp x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  0 <= Fr -> Fr + 64 < 2^47 ->
  0 < fl < 2^47 -> ro_cells asegs m (Fr + 56) [C8 (wz fl)] -> rw_cells asegs m fl [C1 x] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem),
      ms = MS (mkR x1 x2 gp tp x5 x6 x7 x8 x9 (wz fl) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz ISY_EPI_2) fc None m' (seg_rom asegs)
      /\ munch [(fl, fl + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ rw_cells asegs m' fl [C1 (Z_to_bv 8 0)])
    (MS (mkR x1 x2 gp tp x5 x6 x7 x8 x9 (wz Fr) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ISY_EPI_1B) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros F0 FH FL0 FLP FLC MI.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide. unfold ISY_EPI_1B, ISY_EPI_2.
  (* ld a0,56(a0) ; sb zero,0(a0) ; j *)
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

Lemma isy_epi2 : forall (usp : Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (x1 x2 gp tp x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  224 <= usp < 2^63 ->
  rw_cells asegs m (usp - 104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> mem_inv asegs m ->
  evt asegs (fun ms => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      ms = MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 x11 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR x1 x2 gp tp x5 x6 x7 (wz usp) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ISY_EPI_2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros UR SAV MI. unfold isaved_regs in *.
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  replace (usp - 104) with (usp + -104) in SAV by lia.
  zhide. unfold ISY_EPI_2.
  (* mv a0,a1 ; add sp,s0,-224 ; the 13 restores ; add sp,sp,224 ; ret *)
  lstep. lstep. do 13 lstep. lstep. lstep.
  replace (usp + -224 + 224) with usp by lia.
  apply evt_done. do 14 eexists. reflexivity.
Qed.
