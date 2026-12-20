(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.openssl.pem.lib.Common Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.openssl.pem.lib.Lib Require Import Tac ImageA RzCPS NodesA SysStep Arr FarCall.
From OSSVerify.Proofs.openssl.pem.lib.Lib Require Import StoreFast.
From OSSVerify.Proofs.openssl.pem.lib.P Require Import Th_kit Fz_T_kit Fz_T_ekit.
From OSSVerify.Proofs.openssl.pem.lib.A Require Import Shadow.
From OSSVerify.Proofs.openssl.pem.lib Require Import B.Layout B.RT_iface B.D_defs B.D_kit B.D_agree B.PLayout B.I_lkit B.I_ut B.RT_iface_pem B.D_libiface_pem B.Fz_kit B.Fz_ckit B.Fz_chk B.Fz_fkit A.Fz_ukit B.Fz_env B.Th_mutex B.Fz_M_free B.Fz_T_lock B.Fz_W1_defs B.Fz_W3_iface B.Fz_W2_exdl B.Fz_W2_exd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

(* [comment removed for export] *)
Definition nx_shadow_retired : list cell := map (fun z => C1 (Z_to_bv 8 z)) (repeat (-11) 32).
Definition nx_x1_post (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (f pd : Z) (m : mem) : machine_state -> Prop :=
  fun ms => exists (ra1 : word) (m' : mem),
    ms = MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -192 - pd)) gp tp t0 t1 t2 sp (Z_to_bv 64 (bv_unsigned sp + -192 - pd))
                 (Z_to_bv 64 (-11)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 f) s3 (Z_to_bv 64 f) s5 s6 s7 s8 s9 (Z_to_bv 64 (f / 8 + 2147450880)) s11 t3 t4 t5 t6)
            F (Z_to_bv 64 SITE_nx_release) fc None m' (seg_rom bsegs)
    /\ munch [(f, f + 8); (f / 8 + 2147450880, f / 8 + 2147450880 + 32)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ rw_cells bsegs m' f [C8 (Z_to_bv 64 W7_RETIRED_NX)]
    /\ rw_cells bsegs m' (f / 8 + 2147450880) nx_shadow_retired.

Lemma nx_x1_walk : forall ra1 sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ra0 w1 w4 w5 w6 w7 w10 : word)
    (F : bvmap 5 word) fc (m : mem) (f lo pd : Z) (hj sj : list byte) (j0 j8 j9 g1 g2 : list byte),
  (pd = 0 \/ pd = 16) -> lo <= bv_unsigned sp - 208 -> 0x10007fff8000 <= lo -> bv_unsigned sp <= 2^47 ->
  0 < f -> 0xbf8000 <= f -> f + 256 <= lo -> (f + 256 <= 0x7fff8000 \/ 0x10007fff8000 <= f) ->
  stk bsegs m lo (bv_unsigned sp + -192 - pd) ->
  rw_cells bsegs m (bv_unsigned sp + -192 - pd)
    (nxb_frame pd (CB 8 j0) (C8 w1) (C8 (Z_to_bv 64 f)) (C8 (Z_to_bv 64 f)) (C8 w4) (C8 w5) (C8 w6) (C8 w7) (CB 8 j8) (CB 8 j9) (C8 w10) g1 g2 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1 e0 ra0) ->
  rw_cells bsegs m f [CB 8 hj] -> rw_cells bsegs m (f / 8 + 2147450880) [CB 32 sj] -> mem_inv bsegs m ->
  evt bsegs (nx_x1_post sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 F fc f pd m)
    (MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -192 - pd)) gp tp t0 t1 t2 sp (Z_to_bv 64 (bv_unsigned sp + -192 - pd))
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (Z_to_bv 64 (f / 8 + 2147450880)) s11 t3 t4 t5 t6)
        F (Z_to_bv 64 SITE_nx_free) fc None m (seg_rom bsegs)).
Proof.
  intros until g2. intros HP HLO HLOS SPH F0 FIMG FLO FSH ST1 FR HDR SB MI. unfold SITE_nx_free in *. unfold nxb_frame in FR.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn [Z.of_N] in RSP.
  remember (bv_unsigned sp) as SP eqn:ESP.
  pose proof (munch_refl [(f, f + 8); (f / 8 + 2147450880, f / 8 + 2147450880 + 32)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (SHR : 0x7fff8000 <= f / 8 + 2147450880 /\ f / 8 + 2147450880 + 32 <= 0x10007fff8000).
  { pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)). assert (f / 8 + 32 <= 2^44) by (Z.div_mod_to_equations; lia). lia. }
  assert (EUf : bv_unsigned (Z_to_bv 64 f) = f) by (apply unsigned_lit; lia).
  pose proof (div8_facts f) as Q1.
  apply (rw_cells_split_CB bsegs _ (f / 8 + 2147450880) [] 32 sj [] (repeat 1%nat 32)) in SB; [| reflexivity]. cbn [repeat mk_CB_cells app] in SB.
  destruct HP as [-> | ->]; cbn [Z.eqb app] in FR.
  1: replace (SP + -192 - 0) with (SP + -192) in * by lia.
  2: replace (SP + -192 - 16) with (SP + -208) in * by lia.
  (* [comment removed for export] *)
  all: zstep; zstep; zstep.
  all: do 10 (zstep; lfix).
  all: zstep; zstep; zstep; lfix.
  all: zstep; if_cases KF; zify_cond KF; [exfalso; lia|].
  all: zstep; do 32 (zstep; lfix).
  all: subst SP.
  all: unfold nx_x1_post, SITE_nx_release, W7_RETIRED_NX, nx_shadow_retired; cbn [repeat map].
  all: try replace (bv_unsigned sp + -192 - 0) with (bv_unsigned sp + -192) by lia.
  all: try replace (bv_unsigned sp + -192 - 16) with (bv_unsigned sp + -208) by lia.
  all: apply evt_done; cbv beta; do 2 eexists; split; [reflexivity|].
  all: split; [assumption|]; split; [assumption|]; split; [assumption|]; split; assumption.
Qed.

(* [comment removed for export] *)
Definition nx_x2_post (ra0 sp gp tp e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 v : word) (F : bvmap 5 word) (fc : bv 32)
    (fl lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms = MS (mkR ra0 sp gp tp t0 t1 t2 e0 e1 v a1 a2 a3 a4 a5 a6 a7 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 t3 t4 t5 t6)
            F (ret_pc ra0) fc None m' (seg_rom bsegs)
    /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)].

Lemma nx_x2_walk : forall ra1 ra0 sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : word) (F : bvmap 5 word) fc (m : mem) (f fl lo pd : Z) (lowj : list byte),
  (pd = 0 \/ pd = 16) -> lo <= bv_unsigned sp - 208 -> 0x10007fff8000 <= lo -> bv_unsigned sp <= 2^47 ->
  0 < f -> f + 256 <= lo -> 0 < fl -> fl + 1 <= lo ->
  stk bsegs m lo (bv_unsigned sp + -192 - pd) ->
  rw_cells bsegs m (bv_unsigned sp + -192 - pd) [CB (Z.to_nat (88 + pd)) lowj; C8 e11; C8 e10; C8 e9; C8 e8; C8 e7; C8 e6; C8 e5; C8 e4; C8 e3; C8 e2; C8 e1; C8 e0; C8 ra0] ->
  ro_cells bsegs m (f + 248) [C8 (Z_to_bv 64 fl)] -> rw_cells bsegs m fl [C1 (Z_to_bv 8 1)] -> mem_inv bsegs m ->
  evt bsegs (nx_x2_post ra0 sp gp tp e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 s3 F fc fl lo m)
    (MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -192 - pd)) gp tp t0 t1 t2 sp (Z_to_bv 64 (bv_unsigned sp + -192 - pd))
             a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 f) s3 (Z_to_bv 64 f) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 SITE_nx_release) fc None m (seg_rom bsegs)).
Proof.
  intros until lowj. intros HP HLO HLOS SPH F0 FLO FL0 FLLO ST1 FR FLG FLB MI. unfold SITE_nx_release in *.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn [Z.of_N] in RSP.
  remember (bv_unsigned sp) as SP eqn:ESP. rewrite <- (Z_to_bv_bv_unsigned sp). rewrite <- ESP.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUf : bv_unsigned (Z_to_bv 64 f) = f) by (apply unsigned_lit; lia).
  assert (EUfl : bv_unsigned (Z_to_bv 64 fl) = fl) by (apply unsigned_lit; lia).
  destruct HP as [-> | ->].
  1: change (Z.to_nat (88 + 0)) with 88%nat in FR.
  2: change (Z.to_nat (88 + 16)) with 104%nat in FR.
  1: replace (SP + -192 - 0) with (SP + -192) in * by lia.
  2: replace (SP + -192 - 16) with (SP + -208) in * by lia.
  (* [comment removed for export] *)
  all: zstep; clear FLG; zstep; lfix; zstep; zstep; zstep.
  all: do 13 zstep.
  all: zstep.
  1: release_frame FR ST1 SP. 2: release_frame FR ST1 SP.
  all: zstep.
  all: subst SP; rewrite ?Z_to_bv_bv_unsigned.
  all: unfold nx_x2_post; apply evt_done; do 15 eexists; split; [reflexivity|].
  all: split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption| assumption].
Qed.
