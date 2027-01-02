(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_pcfmt.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 75 of its 92 lines of code are new or changed and 489 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzC3B/IVsnK1.v of this fuzz target, with its module paths changed. *)
                                                  
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_vprintfw I_vfsnw I_vsnw2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3B Require Import IWalk IVsn SnWriteK VfprintfK VsnprintfK IVsnWK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Local Ltac tr_chk C MU := apply (chkr_munch _ _ _ _ _ C MU); intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia.

Theorem ivfsn_snc_k : ivfsn_stmt_k PCSNC.
Proof using RIP.
  unfold ivfsn_stmt_k. intros until o. cbv zeta.
  intros -> -> -> FH FR CKC DST BY HF P1 VAA AOK MODEL FPF ROOM Hn Hbufp ST LO GLO Q47 Q16 SSP MI FRM HA0 HA QF FVA VAHI QCK CKF CKHI
    DD1 DD2 DD3 GD HSH IC STKC FMTC ROD CHD DSH RODF FRX PC.
  destruct PC as (PFC & VAR & PCS).
  set (q := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  pose proof (PCS q) as PCQ.
  unfold IVF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd in *.
  pose proof (rw_cells_bound _ _ _ _ FH) as FB. cbn [cells_size snfile_head gfile_cells csize Nat.add] in FB.
  pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (Zle_0_nat (length fmt)) as LF0. unfold zlength in HA.
  pose proof HA as HA'. unfold fmt_ok in HA'.
  assert (ESP : sp = Z_to_bv 64 q) by (symmetry; apply Z_to_bv_bv_unsigned).
  (* the interceptor's frame, printf_common, up to REAL vfprintf *)
  eapply evt_cut.
  { rewrite ESP. eapply (ivfsn_walkA_g RIP q Fp A VA lo);
      first [exact ST | exact PFC | exact MI | exact Q16 | (apply PCQ; lia) | lia | (unfold kHighShadowEnd; lia)]. }
  cbv beta. intros ms1 P. unfold ivfA_post in P.
  destruct P as (m1 & t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & MU1 & WM1 & MI1 & ST1 & FRf).
  assert (EU48 : bv_unsigned (Z_to_bv 64 (q + -48)) = q + -48) by (apply unsigned_lit; lia).
  (* REAL vfprintf at q - 48 *)
  assert (AOK1 : args_ok Fp (q + -48 - 352) 80 m1 lo (q + -48) (q + -48 - VF_FRAME) slots args).
  { replace (q + -48 - 352) with (q - 400) by lia. replace (q + -48 - VF_FRAME) with (q - 416) by (unfold VF_FRAME; lia).
    eapply args_ok_vf; [exact AOK | lia | | unfold kHighShadowEnd; lia | unfold SHADOW_HI; lia].
    eapply munch_weaken; [| exact MU1]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia. }
  assert (STK1 : forall p n, lo <= p -> p + n <= q + -48 -> chkr m1 p n).
  { intros p n' Hp1 Hp2. apply (chkr_munch _ m m1 p n' (STKC p n' Hp1 ltac:(lia)) MU1).
    intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia. }
  assert (IC1 : ictx m1) by (apply (ictx_munch _ m m1 IC MU1 WM1); intros ?x ?Hx; cbn [in_rl ICR outside] in *; lia).
  assert (FMTC1 : chkr m1 A (zlength fmt)) by tr_chk FMTC MU1.
  assert (ROD1 : rod_chk m1).
  { destruct ROD as (R1 & R2 & R3). split; [| split]; [tr_chk R1 MU1 | tr_chk R2 MU1 | tr_chk R3 MU1]. }
  assert (RODF1 : rod_chk_fp m1).
  { destruct RODF as (R1 & R2 & R3 & R4 & R5 & R6).
    split; [tr_chk R1 MU1|]. split; [tr_chk R2 MU1|]. split; [tr_chk R3 MU1|]. split; [tr_chk R4 MU1|]. split; [tr_chk R5 MU1 | tr_chk R6 MU1]. }
  assert (FRX1 : frx_cell m1).
  { unfold frx_cell in *. apply (ro_cells_transport bsegs _ m m1 _ _ FRX MU1). cbn [disjoint_from cells_size csize Nat.add]. lia. }
  assert (CHD1 : chkr m1 D (Z.min (zlength o) n)) by tr_chk CHD MU1.
  destruct SSP as (SSP1 & SSP2). unfold got_ssp, ssp_guard in SSP1, SSP2. unfold va_area in VAA.
  assert (LZB : length (zb fmt) = length fmt) by (unfold zb; apply length_map).
  pose proof (u64s_length slots) as LU. unfold zlength in *.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => transport_after_call bsegs m mm MU1 WM1 end.
  clear PCS PCQ PFC STKC IC FMTC ROD RODF FRX CHD AOK.
  eapply evt_cut.
  { eapply (vfprintf_sn_proof_k RIP) with (Fp := Fp) (CK := CK) (D := D) (n := n) (bufp := bufp) (A := A) (VA := VA) (dn := dn) (junkd := junkd)
      (fmt := fmt) (slots := slots) (args := args) (lo := lo) (canary := canary) (r := r) (o := o);
      rewrite ?EU48; unfold VF_FRAME, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, zlength.
    all: first [ reflexivity | exact FH | exact FR | exact CKC | exact DST | exact BY | exact HF | exact P1 | exact VAA | exact AOK1
               | exact MODEL | (intros ?B ?TOP ?fl0 ?j1 ?j2 ?lbfw ?frest ?me ?R0 ?F0; exact (FPF Fp _ _ _ _ _ _ _ _ R0 F0)) | exact ROOM | exact Hn
               | exact ST1 | split; [exact SSP1 | exact SSP2] | exact MI1 | exact FRM | exact IC1
               | exact STK1 | exact FMTC1 | exact ROD1 | exact RODF1 | exact FRX1 | exact CHD1 | exact DSH | exact HA | lia ]. }
  cbv beta. intros ms2 P. unfold vfprintf_sn_post_k in P. rewrite ?EU48 in P.
  destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & fjunk & m2 & -> & MU2 & WM2 & MI2 & FRM2
                 & FOK & ST2 & SSP' & DST2 & CK2 & FJ2).
  pose proof (rw_cells_transport bsegs _ _ _ _ _ FRf MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRf2.
  replace (ret_pc (Z_to_bv 64 0x4acdc)) with (Z_to_bv 64 0x4acdc) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  (* the interceptor's epilogue *)
  eapply evt_mono.
  { eapply (ivfsn_walkB q VA lo); [exact ST2 | lia | lia | exact FRf2 | exact MI2]. }
  cbv beta. intros ms3 ((v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & ->) & ST3).
  unfold vfprintf_sn_post_k. rewrite <- ESP.
  exists v0, v1, v2, c1, c2, c3, c4, c5, c6, c7, v3, v4, v5, v6, Ft, fc', fjunk, m2.
  split; [reflexivity|].
  split. { apply (munch_trans _ m m1 m2).
           - eapply munch_weaken; [| exact MU1]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia.
           - eapply munch_weaken; [| exact MU2]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia. }
  split; [exact (wmono_trans _ _ _ _ WM1 WM2)|]. split; [exact MI2|]. split; [exact FRM2|]. split; [exact FOK|].
  split; [exact ST3|]. split; [exact SSP'|]. split; [exact DST2|]. split; [exact CK2| exact FJ2].
Qed.
End WithRIP.
