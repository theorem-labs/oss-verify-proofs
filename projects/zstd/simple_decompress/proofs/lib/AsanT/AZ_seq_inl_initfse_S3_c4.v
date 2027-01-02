(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: taken from AZ_seq_inl_initfse_S3.v of this folder: the lemma [sq_inl_initfse_S3_c4] with its proof, unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Spec Require Import FseNCount FseLemmas ZdFrame ZdFrameThm ZdDCtx ZdSeqTable AsanEmbed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Lib Require Import Tac Arr Bytes ZBridge.
From OSSVerify.Proofs.zstd.simple_decompress.lib.LibA Require Import ExecF StepF Shadow.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Common Require Import FseWalkKit MemRange ZdSeqW ZdTbl KXExec KXSound KXFull KXBridge KXTac KXGo KXTree KXAuto KXMem KXMem2 KXPost KXGoF KXLean KXAsan KXAutoA KXUb KXUb2 SepHide.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Common Require Import KXLean KXLeanAll.
From OSSVerify.Proofs.zstd.simple_decompress.lib.AsanT Require Import BImg RtCells ABase AZ_kit AZ_kx AZ_globals AZ_globalsR AZ_huf_iface AZ_seq_bit_iface.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Common Require Import RunDraw.
From OSSVerify.Proofs.zstd.simple_decompress.lib.AsanT Require Import AZ_seq_inl_initfse_S3_base.
Import ListNotations. Import KXS.
Open Scope Z_scope.
Set Warnings "-notation-for-abbreviation".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac kxa_norm ::= unfold shspan in *.
Ltac kx_pull ::= kx_pull1; kx_pull1.
Ltac kx_lia ::= kx_bv_ranges; solve [kx_lia_pruned].

Section CANSEC1. Context {rc : runConstT}.

Lemma sq_inl_initfse_S3_c4 : sq_inl_initfse_S3_stmt_if (fun bc tl ptr SEQ n => bc + tl <= 64 /\ 8 <= n /\ SEQ + 1 <= ptr <= SEQ + 7 /\ ptr <= SEQ + n - 8 /\ (bc + tl) / 8 <= ptr - SEQ).
Proof.
  unfold sq_inl_initfse_S3_stmt_if, sq_inl_initfse_S3_entry. intros until t.
  intros HBD HST HF72 HF96 HF152 TB OK SQB R1 R2 R3 R4 R5 R5b R6 R7 R8 A1 A3 A4 DJ1 DJ2 DJF1 DJF2 DJF3 DJF4 DJF5 DJF6 DJFS DJFT RB RBB IB APB AROB APS AROST APF1 RGF1 APF2 RGF2 APF3 RGF3 AROS AROT ACL ART MI C. cbv beta in C.
  pose proof (seq_rdn_log bsegs m T k t TB OK) as RL. pose proof (seq_tl_range k t OK) as RT.
  remember (st_log t) as tl eqn:Etl.
  pose proof (sbitmask_know m tl MI ltac:(clear - RT; lia)) as BK. unfold SBITMASK in BK. change (0x22180) with 139648 in BK.
  assert (RP : 1 <= 2^tl <= 512) by (clear - RT; split; [pose proof (Z.pow_pos_nonneg 2 tl); lia | change 512 with (2^9); apply Z.pow_le_mono_r; lia]).
  remember (Z.of_nat (length sqb)) as n eqn:En.
  destruct ART as (GOT & RIC & SHB & INI & LAY & REAL).
  destruct AROB as (UB & RGB & RGBS). destruct AROST as (UST & RGST & RGSTS). destruct AROS as (US & RGS & RGSS). destruct AROT as (UT & RGT & RGTS).
  pose proof (aro_client_at RNG m 139648 128 ACL ltac:(cbn [ACLIENT_RO In]; tauto)) as (UM & RGM & RGMS).
  assert (BDB : BD + 40 <= 0x7fff8000 \/ 0x10007fff8000 <= BD) by (unfold app_blk, KLOW, KHIGH, KEND in APB; clear - APB; lia).
  assert (SPB2 : BD + 88 <= 0x7fff8000 \/ 0x10007fff8000 <= BD + 72) by (unfold app_blk, KLOW, KHIGH, KEND in APS; clear - APS; lia).
  assert (FB1 : FRB + 88 <= 0x7fff8000 \/ 0x10007fff8000 <= FRB + 72) by (unfold app_blk, KLOW, KHIGH, KEND in APF1; clear - APF1; lia).
  assert (FB2 : FRB + 104 <= 0x7fff8000 \/ 0x10007fff8000 <= FRB + 96) by (unfold app_blk, KLOW, KHIGH, KEND in APF2; clear - APF2; lia).
  assert (FB3 : FRB + 168 <= 0x7fff8000 \/ 0x10007fff8000 <= FRB + 152) by (unfold app_blk, KLOW, KHIGH, KEND in APF3; clear - APF3; lia).
  assert (MU : munch [(BD, BD + 40); (BD + 72, BD + 88); (FRB + 72, FRB + 88); (FRB + 96, FRB + 104); (FRB + 152, FRB + 168)] m m) by apply munch_refl.
  assert (WM : wmono bsegs m m) by apply wmono_refl.
  assert (RG : 4096 <= BD < 2^47 /\ 4096 <= SEQ < 2^47 /\ 4096 <= SEQ + n < 2^47) by lia.
  assert (T16 : 16 <= 8 * (1 + 2^tl)) by (clear - RP; lia).
  assert (UT16 : unpoisoned m T (T + 16)) by (eapply unpoisoned_sub; [exact UT | lia | clear - T16; lia]).
  assert (RGT16 : rng RNG T 16) by (eapply rng_sub'; [exact RGT | clear - T16; lia]).
  assert (RGTS16 : rng RNG (shad T) (shspan T 16))
    by (pose proof (shspan_sub T (8 * (1 + 2^tl)) T 16 ltac:(lia) ltac:(lia) ltac:(clear - T16; lia)) as [SS1 SS2];
        eapply rng_sub'; [exact RGTS | split; [exact SS1 | exact SS2]]).
  clear UT RGT RGTS.
  unfold sbd_cells in HBD. unfold bit_okS in IB.
  clear TB ACL APB APS APF1 APF2 APF3.
  hide DJ1. hide DJ2. hide DJF1. hide DJF2. hide DJF3. hide DJF4. hide DJF5. hide DJF6. hide DJFS. hide DJFT.
    destruct C as (C1 & C2 & C3 & C4 & QD).
  assert (QR : exists q r d, bc + tl = 8 * q + r /\ ptr = SEQ + d /\ 0 <= q <= 8 /\ 0 <= r <= 7 /\ 1 <= d <= 7 /\ d + 8 <= n /\ q <= d)
    by (exists ((bc + tl) / 8), ((bc + tl) mod 8), (ptr - SEQ); clear - C1 C3 C4 QD RB RT; lia).
  clear QD. destruct QR as (q & r & d & EQ & -> & Q1 & Q2 & Q3 & Q4 & QD).
  assert (EB : bc = 8 * q + r - tl) by (clear - EQ; lia). subst bc.
  kx_autoFLAx [KAUnp BD 40; KAUnp (BD + 72) 16; KAUnp SEQ n; KAUnp T 16; KAUnp 139648 128; KAApp BD 40; KAApp (BD + 72) 16; KAApp (FRB + 72) 16; KAApp (FRB + 96) 8; KAApp (FRB + 152) 16] [sq_inl_initfse_S3_exit] 400%nat
      [KZRange n 9 (2^47); KZRange q 0 8; KZRange r 0 7; KZRange (8 * q + r) 0 64; KZRange (8 * q + r - tl) 0 64; KZRange d 1 7; KZRange (d - q) 0 7; KZRange (n - d) 8 (2^47); KZRange (n - d + q) 8 (2^47);
       KZRange BD 4096 (2^47 - 88); KZRange FRB 4096 (2^47 - 168); KZRange T 4096 (2^47 - 16); KZRange SEQ 4096 (2^47); KZRange (SEQ + n) 4096 (2^47);
       KZRange tl 0 9; KZRange (2^tl) 1 512; KZAlign BD 8; KZAlign T 4; KZAlign FRB 8;
       KZWord (T + 4) 4 tl; KZWord (139648 + 4 * tl) 4 (2^tl - 1);
       KZWr BD 40; KZWr (BD + 72) 16; KZWr (FRB + 72) 16; KZWr (FRB + 96) 8; KZWr (FRB + 152) 16; KZDisj BD 40 (BD + 72) 16;
       KZDisj BD 40 SEQ n; KZDisj (BD + 72) 16 SEQ n; KZDisj BD 40 T 16; KZDisj (BD + 72) 16 T 16;
       KZDisj (FRB + 72) 16 BD 40; KZDisj (FRB + 72) 16 (BD + 72) 16; KZDisj (FRB + 72) 16 SEQ n; KZDisj (FRB + 72) 16 T 16; KZDisj (FRB + 96) 8 BD 40; KZDisj (FRB + 96) 8 (BD + 72) 16; KZDisj (FRB + 96) 8 SEQ n; KZDisj (FRB + 96) 8 T 16; KZDisj (FRB + 152) 16 BD 40; KZDisj (FRB + 152) 16 (BD + 72) 16; KZDisj (FRB + 152) 16 SEQ n; KZDisj (FRB + 152) 16 T 16;
       KZDisj (FRB + 72) 16 (FRB + 96) 8; KZDisj (FRB + 72) 16 (FRB + 152) 16; KZDisj (FRB + 96) 8 (FRB + 152) 16]
      [(SEQ, n); (BD, 40); (BD + 72, 16); (FRB + 72, 16); (FRB + 96, 8); (FRB + 152, 16)] [(BD, 40); (BD + 72, 16); (FRB + 72, 16); (FRB + 96, 8); (FRB + 152, 16)].
  all: try kx_cell_lit.
  all: try (lazymatch goal with |- _ /\ _ /\ _ /\ rdn _ _ _ _ = Some _ => split; [lia | split; [lia | split; [lia | assumption]]] end).
  all: try (lazymatch goal with |- accP _ _ _ => first [kx_acc RGST | kx_acc RGB | kx_acc RGS | kx_acc RGT16 | kx_acc RGM | kx_acc RGF1 | kx_acc RGF2 | kx_acc RGF3] end).
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | |- accP _ _ _ => fail | _ => kx_z end).
  all: try (lazymatch goal with |- evtF _ _ _ _ => fail | _ => try kx_side_pre;
            lazymatch goal with |- _ /\ _ /\ (?A + _ <= ?B \/ _) =>
              let X := base_of A in let Y := base_of B in unhide_related X Y;
              repeat match goal with H : hidden _ |- _ => clear H end; repeat split; lia end end).
  all: unhide.
  all: lazymatch goal with
    | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?UPC) _ _ _ _) => first [ assert (UPC = sq_inl_initfse_S3_exit) by (unfold sq_inl_initfse_S3_exit; reflexivity) | fail 99 "LEAF pc" UPC ]
    | |- evtF _ _ _ _ => fail 99 "evtF other"
    | |- accP _ _ _ => fail 99 "accP left"
    | |- sc_resid _ _ _ ?S => kx_side_pre; match goal with |- ?G => fail 99 "sc_resid left" G end
    | |- _ /\ _ /\ (?A + _ <= ?B \/ _) => fail 99 "disj left" A B
    | |- _ /\ _ /\ _ /\ rdn _ _ _ _ = Some _ => fail 99 "rdn conj left"
    | |- ?A /\ ?B => fail 99 "conj left" A
    | |- ?A <= ?B => fail 99 "le left"
    | |- rdn _ _ _ _ = _ => fail 99 "rdn left"
    | |- _ = _ => fail 99 "eq left"
    | |- _ => fail 99 "other goal"
  end.
  all: kx_mem.
  all: kx_abs.
  all: kx_mkR_fold.
  all: sq_inl_initfse_S3_close.
Qed.

End CANSEC1.
