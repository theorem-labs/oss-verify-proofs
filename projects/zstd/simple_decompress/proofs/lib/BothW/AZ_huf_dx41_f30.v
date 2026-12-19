(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Spec Require Import FseNCount ZdFrame.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Lib Require Import Tac Arr Bytes ZBridge Image InitMem.
From OSSVerify.Proofs.zstd.simple_decompress.lib.LibA Require Import ExecF StepF Shadow.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Common Require Import KXExec KXSound KXFull KXBridge KXTac KXGo KXTree KXAuto KXMem KXMem2 KXPost KXGoF KXLean KXAsan KXAutoA KXUb KXUb2 KXSx KXSx2 ZdCellKit.
From OSSVerify.Proofs.zstd.simple_decompress.lib Require Import BothW.BImg BothW.RtCells BothW.ABase BothW.AZ_kit BothW.AZ_globalsR BothW.AZ_huf_iface BothW.AZ_kx BothW.AZ_hufkit AsanT.AZ_hufkit2 BothW.AZ_huf_reloadi BothW.AZ_huf_dx1e BothW.AZ_libc_iface AsanT.AZ_huf_lbkit BothW.AZ_huf_dx41 BothW.AZ_huf_dx41_4a BothW.AZ_huf_dx41_c0 BothW.AZ_huf_dx41_i4 BothW.AZ_huf_dx41_fq BothW.AZ_huf_dx41_fla BothW.AZ_huf_dx41_flb BothW.AZ_huf_dx41_fm BothW.AZ_huf_dx41_f33 BothW.AZ_huf_dx41_f32 BothW.AZ_huf_dx41_f31.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Common Require Import RunDraw.
Import ListNotations. Import KXS.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Set Warnings "-notation-for-abbreviation".
#[local] Ltac kx_lia ::= kx_lia_fast.
#[local] Ltac kx_path_hyp E zs nz KXA BR ::= kx_rr_dedup; kx_path_hyp_fast E zs nz KXA BR.
#[local] Ltac kx_sx3 ::= kx_rr_dedup; repeat kx_sx3_1.     (* [comment removed for export] *)
Ltac kxa_norm ::= unfold shspan in *.
(* [comment removed for export] *)
#[local] Ltac kxl_rd_exact ::=
  lazymatch goal with
  | |- rd_at ?segs ?m ?A ?N =>
      match goal with
      | H : rw_cells segs m A _ |- _ => apply (kxl_rd_rw segs m A _ N H); reflexivity
      | H : ro_cells segs m A _ |- _ => apply (kxl_rd_ro segs m A _ N H); reflexivity
      | H : bytes_at segs m A ?bs, L : Z.of_nat (length ?bs) = N |- _ => rewrite <- L; exact (rd_at_bytes_at segs m A bs H)
      end
  end.
(* [comment removed for export] *)
#[local] Ltac kxl_lia ::= first [kxl_hyp | solve [kxl_lia_small] | kx_lia].
(* [comment removed for export] *)
#[local] Ltac kx_wr_at ::=
  lazymatch goal with
  | |- wr_at ?segs ?m ?A ?N =>
      first [ match goal with
              | H : wr_at segs m A ?N0 |- _ => apply (wr_at_sub segs m A N0 A N H); kx_lia
              | H : rw_cells segs m A ?cs |- _ =>
                  let n := eval lazy in (Z.of_nat (cells_size cs)) in apply (wr_at_sub segs m A n A N (proj2 H)); kx_lia
              | H : stk segs m A ?hi |- _ => apply (wr_at_sub segs m A (hi - A) A N); [apply (wr_at_stk segs m A hi H); kx_lia | kx_lia | kx_lia]
              end
            | match goal with
              | H : wr_at segs m ?A0 ?N0 |- _ => apply (wr_at_sub segs m A0 N0 A N H); kx_lia
              | H : u8arr segs m ?A0 ?bs |- _ => apply (wr_at_sub segs m A0 (Z.of_nat (length bs)) A N (proj2 H)); kx_lia
              | H : rw_cells segs m ?A0 ?cs |- _ =>
                  let n := eval lazy in (Z.of_nat (cells_size cs)) in apply (wr_at_sub segs m A0 n A N (proj2 H)); kx_lia
              | H : stk segs m ?lo ?hi |- _ => apply (wr_at_sub segs m lo (hi - lo) A N); [apply (wr_at_stk segs m lo hi H); kx_lia | kx_lia | kx_lia]
              end ]
  end.

(* [comment removed for export] *)
#[local] Ltac kx_rd_at ::=
  lazymatch goal with
  | |- rd_at ?segs ?m ?A ?N =>
      first [ match goal with
              | H : bytes_at segs m A ?bs |- _ => apply (rd_at_sub segs m A (Z.of_nat (length bs)) A N (rd_at_bytes_at segs m A bs H)); kx_lia
              | H : rw_cells segs m A ?cs |- _ =>
                  let n := eval lazy in (Z.of_nat (cells_size cs)) in apply (rd_at_sub segs m A n A N (rd_at_rw_cells segs m A cs H)); kx_lia
              | H : ro_cells segs m A ?cs |- _ =>
                  let n := eval lazy in (Z.of_nat (cells_size cs)) in apply (rd_at_sub segs m A n A N (rd_at_ro_cells segs m A cs H)); kx_lia
              end
            | let A' := eval lazy in A in
              lazymatch A' with Z0 => idtac | Zpos _ => idtac end;
              apply (rd_at_imgZ segs m A N); [lia | lia | lia | vm_compute; reflexivity]
            | match goal with
              | H : bytes_at segs m ?A0 ?bs |- _ => apply (rd_at_sub segs m A0 (Z.of_nat (length bs)) A N (rd_at_bytes_at segs m A0 bs H)); kx_lia
              | H : u8arr segs m ?A0 ?bs |- _ => apply (rd_at_sub segs m A0 (Z.of_nat (length bs)) A N (rd_at_u8arr segs m A0 bs H)); kx_lia
              | H : rw_cells segs m ?A0 ?cs |- _ =>
                  let n := eval lazy in (Z.of_nat (cells_size cs)) in apply (rd_at_sub segs m A0 n A N (rd_at_rw_cells segs m A0 cs H)); kx_lia
              | H : ro_cells segs m ?A0 ?cs |- _ =>
                  let n := eval lazy in (Z.of_nat (cells_size cs)) in apply (rd_at_sub segs m A0 n A N (rd_at_ro_cells segs m A0 cs H)); kx_lia
              | H : stk segs m ?lo ?hi |- _ => apply (rd_at_sub segs m lo (hi - lo) A N); [apply (rd_at_stk segs m lo hi H); kx_lia | kx_lia | kx_lia]
              end ]
  end.
Section CANSEC1. Context {rc : runConstT}.
Section DX41AM.
  Variables (RNG : footprint).
  Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : amem).
  Variables (SPV DST dcap SRC n DT tl rsv lo : Z) (src dtb : list byte).
  Hypothesis CTX : x41a_ctx SPV DST dcap SRC n DT tl rsv lo src dtb.
  Hypothesis ACTX : x41a_actx RNG m0 SPV DST dcap SRC n DT lo.
  Hypothesis HRL : huf_reload_int_stmtA.
  Hypothesis DHI : dst_hi dcap DST.
  Hypothesis NBOK : huf_nb_ok false dtb tl.
  Hypothesis TL11 : tl = 11.
  Hypothesis XMC : zd_memcpyZ_stmtA.

  Notation POST := (huf_dec_postA ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc SPV DST dcap lo 2720 [] m0 huf_noQ).
  Notation ST pc mm x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :=
    (MS (mkR x1 (Z_to_bv 64 (SPV + -480)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  Notation FRS mm w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 :=
    (rw_cells bsegs mm (SPV + -480) [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10; C8 w11; C8 w12]).
  Notation BD1 mm c b pad p st lm := (rw_cells bsegs mm (SPV + -376) [C8 c; C4 b; CB 4 pad; C8 p; C8 st; C8 lm]).
  Notation BD2 mm c b pad p st lm := (rw_cells bsegs mm (SPV + -144) [C8 c; C4 b; CB 4 pad; C8 p; C8 st; C8 lm]).
  Notation BD3 mm c b pad p st lm := (rw_cells bsegs mm (SPV + -184) [C8 c; C4 b; CB 4 pad; C8 p; C8 st; C8 lm]).
  Notation BD4 mm c b pad p st lm := (rw_cells bsegs mm (SPV + -224) [C8 c; C4 b; CB 4 pad; C8 p; C8 st; C8 lm]).
  Notation W0 := [(DST, DST + dcap); (SPV - 2720, SPV)].
  (* [comment removed for export] *)
  Notation WDM := [(DST, DST + dcap); (SPV - 480, SPV - 336); (SPV - 224, SPV - 104)].
  Notation SB := (Z_to_bv 64 0x7fff8000).
  Notation Q62 := (Z_to_bv 64 4611686018427387904).
  Notation OEND := (Z_to_bv 64 (DST + dcap)).

  (* [comment removed for export] *)
  Notation ARGS mm ip0 ip1 ip2 ip3 op0 op1 op2 op3 b0 b1 b2 b3 adt ilow oend ie0 ie1 ie2 ie3 :=
    (rw_cells bsegs mm (SPV + -376) [C8 ip0; C8 ip1; C8 ip2; C8 ip3; C8 op0; C8 op1; C8 op2; C8 op3; C8 b0; C8 b1; C8 b2; C8 b3;
                                     C8 adt; C8 ilow; C8 oend; C8 ie0; C8 ie1; C8 ie2; C8 ie3]).
  (* [comment removed for export] *)
  Notation LOCO mm p0 p1 p2 p3 u := (rw_cells bsegs mm (SPV + -224) [C8 p0; C8 p1; C8 p2; C8 p3; C8 u]).
  Notation LOCI mm i0 i1 i2 i3 u := (rw_cells bsegs mm (SPV + -184) [C8 i0; C8 i1; C8 i2; C8 i3; C8 u]).
  Notation LOCB mm c0 c1 c2 c3 u := (rw_cells bsegs mm (SPV + -144) [C8 c0; C8 c1; C8 c2; C8 c3; C8 u]).
  Notation SVS mm := (rw_cells bsegs mm (SPV + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  (* [comment removed for export] *)
  Notation WDF := [(DST, DST + dcap); (SPV - 480, SPV - 104)].
  Notation WD := [(DST, DST + dcap)].
  Notation TBLV := (Z_to_bv 64 139943).
  Ltac facts R1 R2 R3 TL RSV LO SPB KLO :=
    assert (GF : (4096 <= DST <= 140737488355328) /\ (0 <= dcap <= 4294967296) /\ (4096 <= DT <= 140737488338940) /\ (4096 <= SRC <= 140737488355328) /\
                 (4096 <= SRC + n <= 140737488355328) /\ (0 <= n <= 4294967296) /\ (17594333495296 <= SPV <= 140737488355328) /\ (1 <= tl <= 12) /\
                 (0 <= rsv <= 255) /\ (1 <= tl + 256 * rsv <= 65535) /\ (52 <= 64 - tl <= 63) /\ (17594333498016 <= SPV) /\ (4096 <= DT + 4 <= 140737488338944))
      by (clear - R1 R2 R3 TL RSV LO SPB KLO; lia);
    destruct GF as (GF1 & GF2 & GF3 & GF4 & GF5 & GF6 & GF7 & GF8 & GF9 & GF10 & GF11 & GF12 & GF13).
  Ltac afacts MU0 USRC UDT UDST RSRCS RDTS RDST RDSTS RSTK DSTA R1 R2 R3 LO SPB KLO :=
    let mm := lazymatch type of MU0 with munch _ _ ?mm => mm end in
    assert (AW0 : aappW [(SPV - 2720, SPV)]) by (apply aappW_cons_hi; [clear - LO KLO; lia | apply aappW_nil]);
    assert (UDTc : unpoisoned mm DT (DT + 16388))
      by (destruct (Z_lt_le_dec 0 dcap) as [Hd|Hd];
          [ eapply unp_carryW; [exact UDT | exact MU0 | apply aappW_cons_D; [exact DSTA | exact Hd | exact AW0] | clear - R3; lia | clear - R3; lia | clear - R3; lia]
          | eapply unp_carryW; [exact UDT | eapply munch_drop_empty; replace (DST + dcap) with DST in MU0 by (clear - Hd R1; lia); exact MU0
                               | exact AW0 | clear - R3; lia | clear - R3; lia | clear - R3; lia] ]);
    pose proof (rng_shspanZ _ _ _ RDTS) as RDTz;
    pose proof (unpoisoned_unpZ _ _ _ DT (DT + 16388) UDTc ltac:(lia) ltac:(lia) ltac:(unfold KXKEND; clear - R3; lia)) as UDTz;
    assert (RFR : rng RNG (SPV - 480) 480) by (eapply rng_sub; [exact RSTK | clear - LO; lia | clear - LO; lia]).
  Ltac dfacts MU0 UDST RDST RDSTS DSTA AW0 R1 :=
    let mm := lazymatch type of MU0 with munch _ _ ?mm => mm end in
    let D := fresh "DPOS" in
    assert (D : 0 < dcap) by lia;
    assert (UDSTc : unpoisoned mm DST (DST + dcap))
      by (eapply unp_carryW; [exact (UDST D) | exact MU0 | apply aappW_cons_D; [exact DSTA | exact D | exact AW0] | clear - R1; lia | clear - R1 D; lia | clear - R1; lia]);
    pose proof (RDST D) as RDSTc; pose proof (RDSTS D) as RDSTSc;
    assert (DSTAc : DST + dcap <= 0x7fff7000 \/ 0x10007fff8000 <= DST) by (clear - D DSTA; lia);
    pose proof (rng_shspanZ _ _ _ RDSTSc) as RDSTz;
    pose proof (unpoisoned_unpZ _ _ _ DST (DST + dcap) UDSTc ltac:(lia) ltac:(lia) ltac:(unfold KXKEND; clear - R1; lia)) as UDSTz;
    clear D.
  Ltac sfacts0 MU0 USRC DSTA AW0 R1 R2 :=
    let mm := lazymatch type of MU0 with munch _ _ ?mm => mm end in
    let N := fresh "NPOS" in
    assert (N : 0 < n) by lia;
    assert (USRCc : unpoisoned mm SRC (SRC + n))
      by (destruct (Z_lt_le_dec 0 dcap) as [Hd|Hd];
          [ eapply unp_carryW; [exact USRC | exact MU0 | apply aappW_cons_D; [exact DSTA | exact Hd | exact AW0] | clear - R2; lia | clear - R2 N; lia | clear - R2; lia]
          | eapply unp_carryW; [exact USRC | eapply munch_drop_empty; replace (DST + dcap) with DST in MU0 by (clear - Hd R1; lia); exact MU0
                               | exact AW0 | clear - R2; lia | clear - R2 N; lia | clear - R2; lia] ]);
    clear N.
  (* [comment removed for export] *)
  Ltac sfactsF BSS BSE LEN1 R2 DJ1 OS2 LO RSRC RSRCS USRCc :=
    lazymatch type of BSE with ?S + ?len <= SRC + n =>
      let sf := fresh "SF" in
      assert (sf : (4096 <= S <= 140737488355328) /\ (4096 <= S + len <= 140737488355328) /\ (1 <= len <= 4294967296) /\ S + len < 2^47 /\
                   (DST + dcap <= S \/ S + len <= DST) /\ (S + len <= lo \/ SPV <= S) /\
                   (SPV - 480 + 144 <= S \/ S + len <= SPV - 480) /\ (SPV - 224 + 120 <= S \/ S + len <= SPV - 224) /\
                   (0 <= S - 0 < 2 ^ 64 /\ 0 <= len < 2 ^ 64 /\ 0 <= S < 2 ^ 64))
        by (clear - BSS BSE LEN1 R2 DJ1 OS2 LO; lia);
      let a1 := fresh "SF" in let a2 := fresh "SF" in let a3 := fresh "SF" in let a4 := fresh "SF" in
      let a5 := fresh "SF" in let a6 := fresh "SF" in let a7 := fresh "SF" in let a8 := fresh "SF" in let a9 := fresh "SF" in
      destruct sf as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9);
      let rs := fresh "RS" in
      assert (rs : rng RNG S len) by (eapply rng_sub; [exact RSRC | clear - BSS; lia | clear - BSE LEN1; lia]);
      pose proof (rng_shspanZ_sub RNG SRC n S len RSRCS BSS ltac:(clear - LEN1; lia) BSE ltac:(clear - R2; lia));
      lazymatch type of USRCc with unpoisoned ?mm _ _ =>
        pose proof (unpoisoned_unpZ mm _ _ S (S + len) USRCc BSS BSE ltac:(unfold KXKEND; clear - BSE R2; lia))
      end
    end.
  Ltac zsfacts :=
    assert (ZS1 : 0 <= DST - 0 < 2 ^ 64 /\ 0 <= dcap < 2 ^ 64 /\ 0 <= DST < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS2 : 0 <= DT - 0 < 2 ^ 64 /\ 0 <= 16388 < 2 ^ 64 /\ 0 <= DT < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS3 : 0 <= SPV - 480 - -480 < 2 ^ 64 /\ 0 <= 144 < 2 ^ 64 /\ 0 <= SPV - 480 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS4 : 0 <= SPV + -480 - -480 < 2 ^ 64 /\ 0 <= 144 < 2 ^ 64 /\ 0 <= SPV + -480 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS5 : 0 <= SPV - 224 - -224 < 2 ^ 64 /\ 0 <= 120 < 2 ^ 64 /\ 0 <= SPV - 224 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS6 : 0 <= SPV + -224 - -224 < 2 ^ 64 /\ 0 <= 120 < 2 ^ 64 /\ 0 <= SPV + -224 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS7 : 0 <= SPV - 480 - -480 < 2 ^ 64 /\ 0 <= 480 < 2 ^ 64 /\ 0 <= SPV - 480 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS8 : 17594333498016 <= SPV <= 140737488355328) by (kx_clear_or; lia);
    assert (ZS9 : 0 <= SPV + -480 - -480 < 2 ^ 64 /\ 0 <= 104 < 2 ^ 64 /\ 0 <= SPV + -480 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS10 : 0 <= SPV + -376 - -376 < 2 ^ 64 /\ 0 <= 40 < 2 ^ 64 /\ 0 <= SPV + -376 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS11 : 0 <= SPV + -144 - -144 < 2 ^ 64 /\ 0 <= 40 < 2 ^ 64 /\ 0 <= SPV + -144 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS12 : 0 <= SPV + -184 - -184 < 2 ^ 64 /\ 0 <= 40 < 2 ^ 64 /\ 0 <= SPV + -184 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZS13 : 0 <= SPV + -224 - -224 < 2 ^ 64 /\ 0 <= 40 < 2 ^ 64 /\ 0 <= SPV + -224 < 2 ^ 64) by (kx_clear_or; lia).
  (* [comment removed for export] *)
  Ltac ffacts OS1 OS3 LO :=
    assert (FF : (DST + dcap <= SPV - 480 \/ SPV - 480 + 144 <= DST) /\ (DST + dcap <= SPV - 224 \/ SPV - 224 + 120 <= DST) /\
                 (SPV - 224 + 120 <= DT \/ DT + 16388 <= SPV - 224) /\ (SPV - 480 + 144 <= DT \/ DT + 16388 <= SPV - 480) /\
                 (DST + dcap <= SPV - 480 \/ SPV - 480 + 480 <= DST))
      by (clear - OS1 OS3 LO; lia);
    destruct FF as (DJF1 & DJF2 & DJF3 & DJF4 & DJF5).
  Ltac kclean :=
    repeat match goal with
           | H : SPV mod 16 = 0 |- _ => clear H
           | H : DT mod 4 = 0 |- _ => clear H
           | H : unpoisoned m0 _ _ |- _ => clear H
           | H : 0 < dcap -> unpoisoned m0 _ _ |- _ => clear H
           | H : rng RNG (shad _) _ |- _ => clear H
           | H : 0 < dcap -> rng RNG (shad _) _ |- _ => clear H
           | H : azstk RNG m0 _ _ |- _ => clear H
           | H : aro_client RNG m0 |- _ => clear H
           | H : art m0 |- _ => clear H
           | H : nth_error dtb _ = _ |- _ => clear H
           | H : dcap <= 0 \/ _ |- _ => clear H
           | H : Z.of_nat (length src) = n |- _ => clear H
           | H : SPV < 2^47 |- _ => clear H
           | H : 0x10007fff8000 <= lo |- _ => clear H
           end.
  (* [comment removed for export] *)
  Ltac aclean :=
    repeat match goal with
           | H : unpZ _ _ _ |- _ => clear H
           | H : unpoisoned _ _ _ |- _ => clear H
           | H : rng _ (KXSHLO + _ / 8) _ |- _ => clear H
           | H : rng _ (shad _) _ |- _ => clear H
           | H : aappW _ |- _ => clear H
           | H : _ + _ <= _ \/ _ + _ <= _ |- _ => clear H
           | H : _ + _ + _ <= _ \/ _ + _ <= _ + _ |- _ => clear H
           | H : 0 <= _ - 0 < 2 ^ 64 /\ _ |- _ => clear H
           end.
  (* [comment removed for export] *)
  Ltac kx_lia_or1 :=
    match goal with
    | H : _ \/ _ |- _ =>
        solve [ repeat match goal with H' : _ \/ _ |- _ => tryif constr_eq H' H then fail else clear H' end;
                repeat match goal with H' : _ -> _ |- _ => clear H' end; lia ]
    end.
  Ltac kx_lia_m1 := first [ solve [kx_clear_or; lia] | solve [kx_lia_or1] | kx_bv_ranges; solve [kx_clear_or; lia] | solve [kx_bv_ranges; kx_lia_or1] ].
  #[local] Ltac kx_lia ::= kx_lia_m1.
  #[local] Ltac kxl_lia ::= first [ kxl_hyp | solve [kx_clear_or; lia] | solve [kxl_lia_small] | kx_lia_m1 ].
  (* [comment removed for export] *)
  Ltac lclean2 :=
    repeat match goal with H : ?o = 0 \/ _ |- _ => revert H end;
    repeat match goal with
           | H : _ \/ _ |- _ => clear H
           | H : rng _ _ _ |- _ => clear H
           | H : rng_aimg _ |- _ => clear H
           | H : 4096 <= _ <= _ |- _ => clear H
           | H : 17594333495296 <= _ <= _ |- _ => clear H
           | H : 17594333498016 <= _ |- _ => clear H
           | H : _ + _ < 2 ^ 47 |- _ => clear H
           | H : atoms_ok _ _ |- _ => clear H
           | H : reads_ok _ _ _ _ _ |- _ => clear H
           | H : know_ok _ _ _ _ |- _ => clear H
           end;
    intros.
  Ltac aside := try kx_cell_lit; try kx_z; try match goal with H : rng_aimg _ |- accP _ _ _ => kx_acc H end.
  Ltac traps := try (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 0xa413c) _ _ _ _) => kx_trap_fast end).
  Ltac evr := (repeat match goal with H : 0 <= bv_unsigned (ev _ _) <= _ |- _ => clear H end); kx_ev_ranges.
  Ltac lside := lazymatch goal with
    | |- evtF _ _ _ _ => idtac
    | |- forall _, _ => idtac
    | |- munch _ ?a ?a => apply munch_refl
    | |- wmono _ ?a ?a => apply wmono_refl
    | |- SINVA _ _ _ => first [assumption | unfold SINVA in *; lia]
    | |- @eq Z _ _ => first [eassumption | reflexivity | lia]
    | |- Z_to_bv _ _ = Z_to_bv _ _ => first [reflexivity | f_equal; lia]
    | |- @eq word _ _ => first [eassumption | reflexivity | idtac]
    | |- _ /\ _ => first [assumption | lia | kx_lia | idtac]
    | |- _ \/ _ => first [assumption | lia | idtac]
    | |- Z.le _ _ => first [assumption | lia]
    | |- Z.lt _ _ => first [assumption | lia]
    | |- _ => eassumption
    end.

  (* [comment removed for export] *)
  Ltac sfactsW MU0 USRC DSTA AW0 R1 R2 RSRCS :=
    sfacts0 MU0 USRC DSTA AW0 R1 R2;
    pose proof (rng_shspanZ _ _ _ RSRCS) as RSz;
    lazymatch goal with U : unpoisoned ?mm SRC (SRC + n) |- _ =>
      pose proof (unpoisoned_unpZ mm _ _ SRC (SRC + n) U ltac:(lia) ltac:(clear - R2; lia) ltac:(unfold KXKEND; clear - R2; lia)) as USz end.
  (* [comment removed for export] *)
  Ltac kcleanF :=
    repeat match goal with
           | H : SPV mod 16 = 0 |- _ => clear H
           | H : unpoisoned m0 _ _ |- _ => clear H
           | H : 0 < dcap -> unpoisoned m0 _ _ |- _ => clear H
           | H : rng RNG (shad _) _ |- _ => clear H
           | H : 0 < dcap -> rng RNG (shad _) _ |- _ => clear H
           | H : azstk RNG m0 _ _ |- _ => clear H
           | H : aro_client RNG m0 |- _ => clear H
           | H : art m0 |- _ => clear H
           | H : nth_error dtb _ = _ |- _ => clear H
           | H : dcap <= 0 \/ _ |- _ => clear H
           | H : SPV < 2^47 |- _ => clear H
           | H : 0x10007fff8000 <= lo |- _ => clear H
           end.
  (* [comment removed for export] *)
  Ltac lclean3 :=
    repeat match goal with
           | H : _ \/ _ |- _ => clear H
           | H : _ + _ < 2 ^ 47 |- _ => clear H
           end.
  Ltac lsideF := lazymatch goal with
    | |- munch _ ?a ?a => apply munch_refl
    | |- wmono _ ?a ?a => apply wmono_refl
    | |- _ => lside
    end.
  Ltac zsfactsF :=
    assert (ZF1 : 0 <= DST - 0 < 2 ^ 64 /\ 0 <= dcap < 2 ^ 64 /\ 0 <= DST < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZF2 : 0 <= DT - 0 < 2 ^ 64 /\ 0 <= 16388 < 2 ^ 64 /\ 0 <= DT < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZF3 : 0 <= SRC - 0 < 2 ^ 64 /\ 0 <= n < 2 ^ 64 /\ 0 <= SRC < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZF4 : 0 <= SPV - 480 - -480 < 2 ^ 64 /\ 0 <= 376 < 2 ^ 64 /\ 0 <= SPV - 480 < 2 ^ 64) by (kx_clear_or; lia);
    assert (ZF5 : 17594333498016 <= SPV <= 140737488355328) by (kx_clear_or; lia).
  (* [comment removed for export] *)
  Notation KW mb x8 x15 x17 x18 x19 x20 x21 x23 x24 x26 x29 x30 x31 w0 w1 w2 w3 w4 w12 :=
    (forall mm' (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y16 y22 y25 y27 y28 : word),
        munch WD mb mm' -> wmono bsegs mb mm' -> munch W0 m0 mm' -> wmono bsegs m0 mm' -> mem_inv bsegs mm' ->
        stk bsegs mm' DST (DST + dcap) -> bytes_at bsegs mm' DT dtb ->
        (FRS mm' w0 w1 w2 w3 w4 (Z_to_bv 64 (SRC)) (Z_to_bv 64 (DT)) (Z_to_bv 64 (n)) (Z_to_bv 64 (151050438420815295)) (Z_to_bv 64 (dcap)) (Z_to_bv 64 (DST)) OEND w12) -> bytes_at bsegs mm' SRC src ->
        evtF bsegs RNG POST (ST 0xa0fb0 mm' y1 y5 y6 y7 x8 y9 y10 y11 y12 y13 y14 x15 y16 x17 x18 x19 x20 x21 y22 x23 x24 y25 x26 y27 y28 x29 x30 x31)).
  Ltac fix_ra E := lazymatch goal with |- evtF _ _ _ (MS (mkR (Z_to_bv 64 ?X) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) => first [constr_eq X E | replace X with E by lia] end.
  Ltac fix_s4 E := lazymatch goal with |- evtF _ _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 ?X) _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) => first [constr_eq X E | replace X with E by lia] end.
  Ltac fix_s11 E := lazymatch goal with |- evtF _ _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 ?X) _ _ _ _) _ _ _ _ _ _) => first [constr_eq X E | replace X with E by lia] end.
  Ltac fix_s9 E := lazymatch goal with |- evtF _ _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 ?X) _ _ _ _ _ _) _ _ _ _ _ _) => first [constr_eq X E | replace X with E by lia] end.
  Ltac fix_s6 E := lazymatch goal with |- evtF _ _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 ?X) _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) => first [constr_eq X E | replace X with E by lia] end.

  Notation x41_ferr := (AZ_huf_dx41_fq.x41_ferr RNG ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0 SPV DST dcap SRC n DT tl rsv lo src dtb CTX ACTX ).
  Notation x41_fx := (AZ_huf_dx41_fq.x41_fx RNG ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0 SPV DST dcap SRC n DT tl rsv lo src dtb CTX ACTX ).
  Notation x41_fl := (AZ_huf_dx41_fm.x41_fl RNG ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0 SPV DST dcap SRC n DT tl rsv lo src dtb CTX ACTX ).
  Notation x41_fe := (AZ_huf_dx41_fm.x41_fe RNG ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0 SPV DST dcap SRC n DT tl rsv lo src dtb CTX ACTX ).
  Notation X41PF := (AZ_huf_dx41_fq.X41PF ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SPV lo).
  Notation x41pf_transport := (AZ_huf_dx41_fq.x41pf_transport ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SPV lo).
  Notation x41_f3_1 := (AZ_huf_dx41_f31.x41_f3_1 RNG ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0 SPV DST dcap SRC n DT tl rsv lo src dtb CTX ACTX ).

  (* [comment removed for export] *)
  Lemma x41_f3_0 : forall mm eprev q i0 o0 je0 i1 o1 je1 i2 o2 je2 i3 o3 je3 (c0 c1 c2 c3 : word) (adt oew : word) (po0 po1 po2 po3 po4 pi0 pi1 pi2 pi3 pi4 pb0 pb1 pb2 pb3 pb4 : word)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x18 x19 x21 x22 x25 x27 x28 : word) (w0 w1 w2 w3 w4 : word),
    X41PF mm -> munch W0 m0 mm -> wmono bsegs m0 mm -> mem_inv bsegs mm -> stk bsegs mm DST (DST + dcap) -> bytes_at bsegs mm DT dtb ->
    (FRS mm w0 w1 w2 w3 w4 (Z_to_bv 64 (SRC)) (Z_to_bv 64 (DT)) (Z_to_bv 64 (n)) (Z_to_bv 64 (151050438420815295)) (Z_to_bv 64 (dcap)) (Z_to_bv 64 (DST)) OEND (Z_to_bv 64 (q))) ->
    (ARGS mm (Z_to_bv 64 (SRC + i0)) (Z_to_bv 64 (SRC + i1)) (Z_to_bv 64 (SRC + i2)) (Z_to_bv 64 (SRC + i3)) (Z_to_bv 64 (DST + o0)) (Z_to_bv 64 (DST + o1)) (Z_to_bv 64 (DST + o2)) (Z_to_bv 64 (DST + o3)) c0 c1 c2 c3 adt (Z_to_bv 64 (SRC)) oew (Z_to_bv 64 (SRC + je0)) (Z_to_bv 64 (SRC + je1)) (Z_to_bv 64 (SRC + je2)) (Z_to_bv 64 (SRC + je3))) ->
    LOCO mm po0 po1 po2 po3 po4 -> LOCI mm pi0 pi1 pi2 pi3 pi4 -> LOCB mm pb0 pb1 pb2 pb3 pb4 ->
    bytes_at bsegs mm SRC src ->
    0 <= eprev <= dcap -> q = (dcap + 3) / 4 -> DST + 3 * ((dcap + 3) / 4) < DST + dcap -> 0 < dcap -> 9 <= n -> 0 <= i0 -> i0 + 8 <= n -> 0 <= o0 <= dcap -> 1 <= bv_unsigned c0 -> 6 <= je0 <= n -> 0 <= i1 -> i1 + 8 <= n -> 0 <= o1 <= dcap -> 1 <= bv_unsigned c1 -> 6 <= je1 <= n -> 0 <= i2 -> i2 + 8 <= n -> 0 <= o2 <= dcap -> 1 <= bv_unsigned c2 -> 6 <= je2 <= n -> 0 <= i3 -> i3 + 8 <= n -> 0 <= o3 <= dcap -> 1 <= bv_unsigned c3 -> 6 <= je3 <= n ->
    evtF bsegs RNG POST (ST 0xa08f8 mm x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 (0)) (Z_to_bv 64 (9)) (Z_to_bv 64 (-1 * DT + -5)) x18 x19 (Z_to_bv 64 (DST + eprev)) x21 x22 (Z_to_bv 64 (DT + 4)) SB x25 TBLV x27 x28 (Z_to_bv 64 (2)) (Z_to_bv 64 (18446744073709551615)) (Z_to_bv 64 (64))).
  Proof using CTX ACTX.
    pose proof CTX as CTX'. x41a_ctx_open CTX'. pose proof ACTX as ACTX'. x41a_actx_open ACTX'.
    intros mm eprev q i0 o0 je0 i1 o1 je1 i2 o2 je2 i3 o3 je3 c0 c1 c2 c3 adt oew po0 po1 po2 po3 po4 pi0 pi1 pi2 pi3 pi4 pb0 pb1 pb2 pb3 pb4
      x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x18 x19 x21 x22 x25 x27 x28
      w0 w1 w2 w3 w4
      PV MU0 WM0 MI OUT DTB FR AR LO_ LI_ LB_ SRCB HEP HQ HQ3 DP N9 HI0 HJ0 HO0 HC0 HJE0 HI1 HJ1 HO1 HC1 HJE1 HI2 HJ2 HO2 HC2 HJE2 HI3 HJ3 HO3 HC3 HJE3.
    facts R1 R2 R3 TL RSV LO SPB KLO. afacts MU0 USRC UDT UDST RSRCS RDTS RDST RDSTS RSTK DSTA R1 R2 R3 LO SPB KLO. ffacts OS1 OS3 LO.
    sfactsW MU0 USRC DSTA AW0 R1 R2 RSRCS.
    dfacts MU0 UDST RDST RDSTS DSTA AW0 R1. kcleanF.
    assert (TBLC : tbl_in bsegs mm ACTZ_TBL41 64 1 0 0 63) by exact (actz_tbl41 mm MI).
    (* [comment removed for export] *)
    assert (PVD : disjoint_from WDF (SPV + -104) 104 /\ disjoint_from WDF lo (SPV + -480 - lo) /\
                  disjoint_from WD (SPV + -104) 104 /\ disjoint_from WD lo (SPV + -480 - lo) /\ disjoint_from WD (SPV + -376) 152 /\
                  disjoint_from WD (SPV + -224) 40 /\ disjoint_from WD (SPV + -184) 40 /\ disjoint_from WD (SPV + -144) 40)
      by (cbn [disjoint_from]; clear - R1 LO OS1; lia).
    destruct PVD as (PVD1 & PVD2 & PVD3 & PVD4 & PVD5 & PVD6 & PVD7 & PVD8).
    subst q.
    apply x41_held_intro in HI1. apply x41_held_intro in HJ1. apply x41_held_intro in HO1. apply x41_held_intro in HC1. apply x41_held_intro in HJE1. apply x41_held_intro in HI2. apply x41_held_intro in HJ2. apply x41_held_intro in HO2. apply x41_held_intro in HC2. apply x41_held_intro in HJE2. apply x41_held_intro in HI3. apply x41_held_intro in HJ3. apply x41_held_intro in HO3. apply x41_held_intro in HC3. apply x41_held_intro in HJE3.
    pose proof (bv_unsigned_in_range 64 c0) as HCR; unfold bv_modulus in HCR; change (2 ^ Z.of_N 64) with 18446744073709551616 in HCR.
    (* [comment removed for export] *)
    destruct (Z_lt_le_dec (dcap - eprev) ((dcap + 3) / 4)) as [SG|SG].
    all: lazymatch type of SG with
         | Z.lt _ _ =>
             assert (KF : (0 <= eprev <= 4294967296) /\ (0 <= (dcap + 3) / 4 <= 4294967296) /\ (1 <= (dcap + 3) / 4 - (dcap - eprev) <= 4294967296) /\ (1 <= dcap <= 4294967296) /\
                          (9 <= n <= 4294967296) /\ (0 <= i0 <= 4294967296) /\ (8 <= n - i0 <= 4294967296) /\ (0 <= o0 <= 4294967296) /\ (6 <= je0 <= 4294967296) /\
                          (1 <= bv_unsigned c0 <= 18446744073709551615) /\ (0 <= dcap - eprev <= 4294967296) /\ (4096 <= DST + eprev <= 140737488355328))
               by (clear - HEP HQ3 DP N9 SG R1 R2 HI0 HJ0 HO0 HC0 HJE0 HCR; lia)
         | Z.le _ _ =>
             assert (KF : (0 <= eprev <= 4294967296) /\ (0 <= (dcap + 3) / 4 <= 4294967296) /\ (0 <= dcap - eprev - (dcap + 3) / 4 <= 4294967296) /\ (1 <= dcap <= 4294967296) /\
                          (9 <= n <= 4294967296) /\ (0 <= i0 <= 4294967296) /\ (8 <= n - i0 <= 4294967296) /\ (0 <= o0 <= 4294967296) /\ (6 <= je0 <= 4294967296) /\
                          (1 <= bv_unsigned c0 <= 18446744073709551615) /\ (0 <= dcap - eprev <= 4294967296) /\ (4096 <= DST + eprev <= 140737488355328))
               by (clear - HEP HQ3 DP N9 SG R1 R2 HI0 HJ0 HO0 HC0 HJE0 HCR; lia)
         end.
    all: pose proof KF as KF'; destruct KF' as (KF1 & KF2 & KF3 & KF4 & KF5 & KI3 & KN3 & KO3 & KE3 & KC3 & KF6 & KF7).
    all: [> lazymatch type of KF3 with ?lo3 <= ?e3 <= ?hi3 =>
         kx_autoFLA (FR, AR) [KAUnp SRC n] [0xa1040; 0xa0a50; 0xa0d8c; 0xa413c] 130%nat
           [KZRange eprev 0 4294967296; KZRange ((dcap + 3) / 4) 0 4294967296; KZRange e3 lo3 hi3; KZRange (dcap - eprev) 0 4294967296; KZRange dcap 1 4294967296;
            KZRange n 9 4294967296; KZRange i0 0 4294967296; KZRange (n - i0) 8 4294967296; KZRange o0 0 4294967296; KZRange je0 6 4294967296;
            KZRange (bv_unsigned c0) 1 18446744073709551615;
            KZRange DST 4096 140737488355328; KZRange (DST + eprev) 4096 140737488355328; KZRange SRC 4096 140737488355328; KZRange (SRC + n) 4096 140737488355328;
            KZRange DT 4096 140737488338940; KZRange (DT + 4) 4100 140737488338944; KZRange SPV 17594333498016 140737488355328;
            KZTbl ACTZ_TBL41 64 1 0 0 63; KZImg 0x222a7 0x222e7]
           [(SRC, n); (SPV + -480, 104); (SPV + -376, 152); (0x222a7, 64)] [(SRC, n); (SPV - 480, 480)] end ..].
    all: [> aside ..].
    all: traps.
    all: clear KF KF1 KF2 KF3 KF4 KF5 KI3 KN3 KO3 KE3 KC3 KF6 KF7.
    all: try clear GF8 GF9 GF10 GF11 GF12 GF13; try clear AW0 UDTc RDTz UDTz RFR; try clear USRCc; try clear DJS DJK DJB DJFr DJW RS RSz USz; try clear DJF1 DJF2 DJF3 DJF4 DJF5; try clear UDSTc RDSTc RDSTSc DSTAc RDSTz UDSTz; try clear ZS1 ZS2 ZS3 ZS4 ZS5 ZS6 ZS7 ZS8; try clear ZS9.
    all: try clear RSz USz.
    all: aclean.
    (* [comment removed for export] *)
    all: try solve [exfalso; clear - SG KXBR; lia]. all: try solve [exfalso; clear - SG KXBR0; lia].
    all: try solve [exfalso; clear - SG KXBR1; lia]. all: try solve [exfalso; clear - SG KXBR2; lia].
    (* [comment removed for export] *)
    all: [> lazymatch goal with
         | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 0xa1040) _ _ _ _) =>
             kx_mem; lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mq _) =>
               eapply (x41_ferr mq); first [exact PV | exact LO_ | exact LI_ | exact LB_ | eassumption | reflexivity] end
         | |- _ => idtac
         end ..].
    all: [> lazymatch goal with
         | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 0xa0a50) _ _ _ _) => kx_gen_regsF [6%nat; 7%nat; 11%nat; 12%nat; 13%nat; 14%nat; 16%nat; 28%nat]
         | |- _ => kx_gen_regsF [6%nat; 7%nat; 11%nat; 12%nat; 13%nat; 14%nat; 16%nat; 28%nat]
         end ..].
    all: [> intros; evr; kx_mem ..].
    all: [> kx_sx3; kx_strip_mod ..].
    all: lclean3.
    (* [comment removed for export] *)
    all: lazymatch goal with
         | |- evtF _ _ _ (MS (mkR (Z_to_bv 64 ?RA) _ _ _ _ _ _ _ ?BC (Z_to_bv 64 ?IP) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ (Z_to_bv 64 ?pc) _ _ ?m1 _) =>
             (lazymatch IP with SRC + _ => idtac | _ => replace IP with (SRC + (IP - SRC)) by (clear; lia) end);
             replace BC with (Z_to_bv 64 (bv_unsigned BC)) by (apply Z_to_bv_bv_unsigned);
             lazymatch BC with ev _ ?J => kx_erange KXW (EVar J); cbn [edenot] in KXW end;   (* [comment removed for export] *)
             let PE := constr:(RA - DST) in
             fix_ra (DST + PE); fix_s4 (DST + PE);
             first [ constr_eq pc 658000;
                     fix_s11 (DST + PE - 3);
                     eapply (x41_fl (Z.to_nat dcap) m1 m1 o0 0 PE)
                   | constr_eq pc 658828; eapply (x41_fe m1 m1 o0 PE) ];
             lazymatch goal with
             | |- SINVA _ _ _ => unfold SINVA; clear - HI0 HJ0 KXW; lia
             | |- 0 <= bv_unsigned _ <= 64 => clear - KXW; lia
             | |- _ => lsideF
             end
         end.
    (* [comment removed for export] *)
    all: intros mm'; repeat (let y := fresh "yy" in intro y; lazymatch type of y with word => idtac end);
         intros MU' WM' MU0' WM0' MI' OUT' DTB' FR' SRCB'.
    all: lazymatch goal with
         | MU1 : munch WD ?m1 ?m2, WM1 : wmono bsegs ?m1 ?m2, AR1 : rw_cells bsegs ?m1 (SPV + -376) _, PV1 : X41PF ?m1,
           LO1 : rw_cells bsegs ?m1 (SPV + -224) _, LI1 : rw_cells bsegs ?m1 (SPV + -184) _, LB1 : rw_cells bsegs ?m1 (SPV + -144) _ |- _ =>
           pose proof (rw_cells_transport bsegs _ m1 m2 _ _ AR1 MU1 WM1 PVD5) as AR';
           pose proof (rw_cells_transport bsegs _ m1 m2 _ _ LO1 MU1 WM1 PVD6) as LO';
           pose proof (rw_cells_transport bsegs _ m1 m2 _ _ LI1 MU1 WM1 PVD7) as LI';
           pose proof (rw_cells_transport bsegs _ m1 m2 _ _ LB1 MU1 WM1 PVD8) as LB';
           pose proof (x41pf_transport m1 m2 _ PV1 MU1 WM1 PVD3 PVD4) as PV';
           clear AR1 LO1 LI1 LB1 PV1 MU1 WM1
         end.
    all: lazymatch goal with |- evtF _ _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 (DST + ?pe)) _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ ?m2 _) =>
         pose proof (munch_refl WDF m2) as MUA; pose proof (wmono_refl bsegs m2) as WMA;
         assert (RFR' : rng RNG (SPV - 480) 480) by (eapply rng_sub; [exact RSTK | clear - LO; lia | clear - LO; lia]);
         (* [comment removed for export] *)
         assert (KWF : (SPV - 376 + 152 <= SRC \/ SRC + n <= SPV - 376) /\ (SPV - 376 + 152 <= DT \/ DT + 16388 <= SPV - 376) /\
                       (DST + dcap <= SPV - 376 \/ SPV - 376 + 152 <= DST) /\ (17594333498016 <= SPV <= 140737488355328))
           by (clear - CTX; destruct CTX as (QLO & QSPB & _ & QKLO & _ & _ & _ & _ & QR1 & QR2 & QR3 & QOS1 & QOS2 & QOS3 & _); lia);
         destruct KWF as (KWF1 & KWF2 & KWF3 & KWF4);
         assert (KW1 : 0 <= pe <= 4294967296 /\ 0 <= o0 <= 4294967296 /\ 4096 <= DST + pe <= 140737488355328) by (clear - HO0 HEP HQ3 DP SG R1; lia);
         destruct KW1 as (KW1 & KW2 & KW3);
         kx_autoFLA (FR', AR') [KAApp (SPV - 376) 152] [0xa1040; 0xa08f8; 0xa1048; 0xa413c] 30%nat
           [KZRange pe 0 4294967296; KZRange o0 0 4294967296; KZRange dcap 1 4294967296;
            KZRange DST 4096 140737488355328; KZRange (DST + pe) 4096 140737488355328; KZRange SRC 4096 140737488355328; KZRange (SRC + n) 4096 140737488355328; KZRange n 9 4294967296;
            KZRange DT 4096 140737488338940; KZRange SPV 17594333498016 140737488355328; KZWr (SPV + -376) 152;
            KZDisj (SPV - 376) 152 SRC n; KZDisj (SPV - 376) 152 DT 16388; KZDisj DST dcap (SPV - 376) 152]
           [(SPV + -480, 104); (SPV + -376, 152)] [(SPV - 480, 480)] end.
    all: [> aside ..].
    all: traps.
    all: aclean.
    all: [> kx_mem ..].
    all: lclean2.
    all: try (replace (Z_to_bv 64 (0 + 1)) with (Z_to_bv 64 1) by reflexivity).
    all: unfold x41_held in *.
    all: lazymatch goal with MUA : munch WDF ?m1 ?m2, WMA : wmono bsegs ?m1 ?m2, PV' : X41PF ?m1 |- evtF _ _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Z_to_bv 64 ?X) _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) =>
           pose proof (x41pf_transport m1 m2 _ PV' MUA WMA PVD1 PVD2) as PV2; clear PV' MUA WMA;
           fix_s4 (DST + (X - DST)); eapply (x41_f3_1 m2 (X - DST) ((dcap + 3) / 4)); first [exact PV2 | eassumption | reflexivity | lia | idtac] end.
  Qed.
End DX41AM.
End CANSEC1.
