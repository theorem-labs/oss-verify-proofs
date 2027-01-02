(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/N_cmp.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 38b9bffcc7e8cdf588edeeadd8bce1b2 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.N_cmpw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Section WithRIP.
Hypothesis RIP : rip_stmt.

Lemma imemcmp_like : memcmp_like (symaddr Symbols.Asan.s____interceptor_memcmp) 2320.
Proof using RIP.
  unfold memcmp_like. intros until lo. intros -> -> -> LEN K1 B1 B2 P1 P1H P2 P2H SEP1 SEP2 CH1 CH2 M2S IC ST LO LOLO SPH S16 MI.
  unfold kHighShadowEnd in *.
  set (usp := bv_unsigned sp) in *. set (n := Z.of_nat (length l1)) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  pose proof (munch_refl [(lo, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof IC as (GCF & FLG & REALS & AI). unfold g_asan_inited in AI.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (EU48 : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).
  carve_frame 48%nat ST.
  do 9 lstep.
  call asan_inited_spec; [exact AI| assumption|].
  lstep. if_false.
  do 4 lstep.
  call try_init_spec; [exact AI| rewrite EU48; exact ST| rewrite EU48; lia| rewrite ?EU48; lia| assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (wz (usp + -48))) |- _ => rewrite EU48 in H; rename H into ST2 end.
  do 3 lstep. if_false.
  do 6 lstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CH1' : chk_ok mm p1 n) by (apply (chk_ok_munch m mm p1 n lo usp CH1 ltac:(lia) ltac:(lia) MU); unfold kHighShadowEnd; lia);
    assert (CH2' : chk_ok mm p2 n) by (apply (chk_ok_munch m mm p2 n lo usp CH2 ltac:(lia) ltac:(lia) MU); unfold kHighShadowEnd; lia);
    assert (M2S' : m2s_cells mm) by (apply (m2s_munch m mm lo usp M2S MU WM); unfold kHighShadowEnd; lia);
    assert (IC' : icells_cmp mm) by (apply (icells_cmp_munch m mm lo usp IC MU WM); unfold kHighShadowEnd; lia)
  end.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply (mcommon_spec RIP (symaddr Symbols.Asan.s_memcmp) 0 ltac:(lia) eq_refl ltac:(lia) musl_memcmp_like) with (lo := lo) (p1 := p1) (p2 := p2) (l1 := l1) (l2 := l2)
                    | post_call segs mm] end;
    [reflexivity| reflexivity| reflexivity| reflexivity| exact LEN| exact K1| exact B1| exact B2| exact P1| exact P1H| exact P2| exact P2H
    | rewrite EU48; fold n; lia| rewrite EU48; fold n; lia| exact CH1'| exact CH2'| exact M2S'| exact IC'
    | rewrite EU48; exact ST2| rewrite EU48; unfold MC_DEPTH; lia| unfold kHighShadowEnd; lia| rewrite EU48; lia
    | rewrite EU48; clear - S16; Z.div_mod_to_equations; lia| assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (wz (usp + -48))) |- _ => rewrite EU48 in H; rename H into ST4 end.
  clear CH1' CH2' M2S' IC'.
  do 4 lstep.
  release_frame FR ST4 usp.
  lstep. lstep.
  unfold mcl_post. sys_finish; rewrite EU; assumption.
Qed.

Lemma musl_bcmp_like : memcmp_like (symaddr Symbols.Asan.s_bcmp) 2320.
Proof using RIP.
  unfold memcmp_like. intros until lo. intros E0 E1 E2 LEN K1 B1 B2 P1 P1H P2 P2H SEP1 SEP2 CH1 CH2 M2S IC ST LO LOLO SPH S16 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  lstep. lstep.
  eapply imemcmp_like; eassumption.
Qed.

Lemma ibcmp_front_like : memcmp_like (symaddr Symbols.Asan.s____interceptor_bcmp) 4640.
Proof using RIP.
  unfold memcmp_like. intros until lo. intros -> -> -> LEN K1 B1 B2 P1 P1H P2 P2H SEP1 SEP2 CH1 CH2 M2S IC ST LO LOLO SPH S16 MI.
  unfold kHighShadowEnd in *.
  set (usp := bv_unsigned sp) in *. set (n := Z.of_nat (length l1)) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  pose proof (munch_refl [(lo, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof IC as (GCF & FLG & REALS & AI). unfold g_asan_inited in AI.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (EU48 : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).
  carve_frame 48%nat ST.
  do 9 lstep.
  call asan_inited_spec; [exact AI| assumption|].
  lstep. if_false.
  do 4 lstep.
  call try_init_spec; [exact AI| rewrite EU48; exact ST| rewrite EU48; lia| rewrite ?EU48; lia| assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (wz (usp + -48))) |- _ => rewrite EU48 in H; rename H into ST2 end.
  do 3 lstep. if_false.
  do 6 lstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CH1' : chk_ok mm p1 n) by (apply (chk_ok_munch m mm p1 n lo usp CH1 ltac:(lia) ltac:(lia) MU); unfold kHighShadowEnd; lia);
    assert (CH2' : chk_ok mm p2 n) by (apply (chk_ok_munch m mm p2 n lo usp CH2 ltac:(lia) ltac:(lia) MU); unfold kHighShadowEnd; lia);
    assert (M2S' : m2s_cells mm) by (apply (m2s_munch m mm lo usp M2S MU WM); unfold kHighShadowEnd; lia);
    assert (IC' : icells_cmp mm) by (apply (icells_cmp_munch m mm lo usp IC MU WM); unfold kHighShadowEnd; lia)
  end.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply (mcommon_spec RIP (symaddr Symbols.Asan.s_bcmp) 2320 ltac:(lia) eq_refl ltac:(lia) musl_bcmp_like) with (lo := lo) (p1 := p1) (p2 := p2) (l1 := l1) (l2 := l2)
                    | post_call segs mm] end;
    [reflexivity| reflexivity| reflexivity| reflexivity| exact LEN| exact K1| exact B1| exact B2| exact P1| exact P1H| exact P2| exact P2H
    | rewrite EU48; fold n; lia| rewrite EU48; fold n; lia| exact CH1'| exact CH2'| exact M2S'| exact IC'
    | rewrite EU48; exact ST2| rewrite EU48; unfold MC_DEPTH; lia| unfold kHighShadowEnd; lia| rewrite EU48; lia
    | rewrite EU48; clear - S16; Z.div_mod_to_equations; lia| assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (wz (usp + -48))) |- _ => rewrite EU48 in H; rename H into ST4 end.
  clear CH1' CH2' M2S' IC'.
  do 4 lstep.
  release_frame FR ST4 usp.
  lstep. lstep.
  unfold mcl_post. sys_finish; rewrite EU; assumption.
Qed.

Theorem ibcmp_like : memcmp_like 0x466ac 4640.
Proof using RIP.
  unfold memcmp_like. intros until lo. intros E0 E1 E2 LEN K1 B1 B2 P1 P1H P2 P2H SEP1 SEP2 CH1 CH2 M2S IC ST LO LOLO SPH S16 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  lstep.
  eapply ibcmp_front_like; eassumption.
Qed.
End WithRIP.
