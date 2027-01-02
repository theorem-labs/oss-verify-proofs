(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/I_fprintfw.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 8907b143b0ee41c79022e42d838eddb1 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_vprintfw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.F_fwritex.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Definition fpfr (usp : Z) (junk : list byte) (ra s0 s1 s2 : word) : list cell :=
  [CB 8 junk; C8 (Z_to_bv 64 (usp + -48)); C8 (Z_to_bv 64 (usp + -48)); C8 (Z_to_bv 64 (usp + -48)); C8 s2; C8 s1; C8 s0; C8 ra].

Definition fpwA1_post (usp : Z) (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (t0 t1 t2 a3' a4' a5' a6' a7' t3 t4 t5 t6 : word) (junk : list byte),
    ms' = MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s____interceptor_fprintf + 0x80)%Z)) (Z_to_bv 64 (usp + -112)) gp tp t0 t1 t2 a1 a0 (Z_to_bv 64 (symaddr (RtSymsA.sec_rodata + 0xe8b7))) a1
                  (Z_to_bv 64 (usp + -48)) a3' a4' a5' a6' a7' (Z_to_bv 64 (usp + -48)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (symaddr Symbols.Asan.s__ZL13printf_commonPvPKcS_)) fc None m' (seg_rom asegs)
    /\ munch [(usp - 128, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (usp + -112)
    /\ rw_cells asegs m' (usp + -112) (fpfr usp junk ra s0 s1 s2)
    /\ rw_cells asegs m' (usp + -48) [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7].

Lemma fprintf_walkA1 : forall (usp lo : Z)
    ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  stk asegs m lo usp -> lo <= usp - 128 -> 0x5fc000 <= lo -> usp <= 2^47 -> pfcells m -> mem_inv asegs m ->
  evt asegs (fpwA1_post usp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7 F fc lo m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr Symbols.Asan.s___interceptor_trampoline_fprintf)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros ST LO LOLO SPH PFC MI.
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU112 : bv_unsigned (Z_to_bv 64 (usp + -112)) = usp + -112) by (apply unsigned_lit; lia).
  destruct PFC as (AI & GCF & CPF & RVP & RVF).
  carve_frame 112%nat ST. rename FR into FRp.
  apply (rw_cells_split_CB asegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRp; [| reflexivity].
  cbn [mk_CB_cells app] in FRp.
  xsteps_to (symaddr Symbols.Asan.s__ZN6__asan18TryAsanInitFromRtlEv)%Z.
  call try_init_spec; [exact AI | rewrite EU112; exact ST | rewrite EU112; lia | lia | assumption |].
  rename POST into ST.
  xsteps_to (symaddr Symbols.Asan.s__ZN6__asan18TryAsanInitFromRtlEv)%Z.
  call try_init_spec; [exact AI | exact ST | rewrite EU112; lia | lia | assumption |].
  rename POST into ST. rewrite EU112 in ST.
  xsteps_to (symaddr Symbols.Asan.s__ZL13printf_commonPvPKcS_)%Z.
  apply (proj1 (F_fwritex.rw_cells_app asegs _ _ [_; _; _; _; _; _; _; _] _)) in FRp. destruct FRp as [FRp1 FRva].
  cbn [cells_size csize Nat.add] in FRva. replace (usp + -112 + Z.of_nat 64) with (usp + -48) in FRva by lia.
  apply evt_done. unfold fpwA1_post. do 14 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FRp1| exact FRva].
Qed.

Lemma fprintf_walkA2 : forall (usp : Z) (junk : list byte) (ra0 c0 c1 c2 : word)
    ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m (usp + -112) (fpfr usp junk ra0 c0 c1 c2) -> ro_cells asegs m (symaddr Symbols.Asan.s__ZN14__interception13real_vfprintfE) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vfprintf))] ->
  usp <= 2^47 -> 112 <= usp -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' : word), ms' =
      MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s____interceptor_fprintf + 0xc0)%Z)) (Z_to_bv 64 (usp + -112)) gp tp t0 t1 t2 s0 s1 s1 s0 (Z_to_bv 64 (usp + -48)) a3' a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (symaddr Symbols.Asan.s_vfprintf)) fc None m (seg_rom asegs))
    (MS (mkR ra (Z_to_bv 64 (usp + -112)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr (Symbols.Asan.s____interceptor_fprintf + 0x80)%Z)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FRp1 RVF SPH SPL MI. unfold fpfr in FRp1.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU112 : bv_unsigned (Z_to_bv 64 (usp + -112)) = usp + -112) by (apply unsigned_lit; lia).
  do 8 lstep.
  apply evt_done. eexists. reflexivity.
Qed.

Lemma fprintf_walkB : forall (usp lo : Z) (junk : list byte) (a2 a3 a4 a5 a6 a7 : word)
    (ra' ra gp tp t0 t1 t2 s0 s1 s0' s1' a0 a1 a2' a3' a4' a5' a6' a7' s2 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : mem),
  stk asegs m lo (usp + -112) -> lo <= usp + -112 -> usp <= 2^47 ->
  rw_cells asegs m (usp + -112) (fpfr usp junk ra s0 s1 s2) ->
  rw_cells asegs m (usp + -48) [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
  mem_inv asegs m ->
  evt asegs (fun ms' => (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
                 ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0' t1' t2' s0 s1 a0 a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m (seg_rom asegs))
                 /\ stk asegs m lo usp)
    (MS (mkR ra' (Z_to_bv 64 (usp + -112)) gp tp t0 t1 t2 s0' s1' a0 a1 a2' a3' a4' a5' a6' a7' s2' s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr (Symbols.Asan.s____interceptor_fprintf + 0xc0)%Z)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros ST LO UT FRp1 FRva MI. unfold fpfr in FRp1.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU112 : bv_unsigned (Z_to_bv 64 (usp + -112)) = usp + -112) by (apply unsigned_lit; lia).
  do 6 lstep.
  release_frame FRp1 ST (usp + -48).
  release_frame FRva ST usp.
  apply evt_done. split; [| exact ST]. do 14 eexists. first [reflexivity | f_equal; f_equal; apply Z_to_bv_eqm; lia].
Qed.
