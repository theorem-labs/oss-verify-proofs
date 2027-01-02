(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Spec Require Import FseNCount ZdFrame.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Lib Require Import Tac Arr Bytes ZBridge.
From OSSVerify.Proofs.zstd.simple_decompress.lib.LibA Require Import ExecF StepF Shadow.
From OSSVerify.Proofs.zstd.simple_decompress.lib.Common Require Import MemRange KXExec KXSound KXFull KXBridge KXTac KXGo KXTree KXAuto KXMem KXMem2 KXPost KXGoF KXLean KXAsan KXAutoA KXSx KXSx2 KXUb KXUb2.
From OSSVerify.Proofs.zstd.simple_decompress.lib Require Import BothW.BImg BothW.RtCells BothW.ABase BothW.AZ_kit BothW.AZ_globalsR BothW.AZ_huf_iface BothW.AZ_kx BothW.AZ_hufkit AsanT.AZ_hufkit2 BothW.AZ_hufkit42 BothW.AZ_huf_reloadi BothW.AZ_huf_dx42 .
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

Section CANSEC1. Context {rc : runConstT}.
Section DX42B1A.
  Variables (RNG : footprint).
  Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : amem).
  Variables (SPV DST dcap SRC n DT tl rsv lo : Z) (src dtb : list byte).
  Hypothesis CTX : x42b_ctx SPV DST dcap SRC n DT tl rsv lo src dtb.
  Hypothesis X2OK : huf_x2_ok dtb tl.
  Hypothesis ACTX : x42b_actx RNG m0 SPV DST dcap SRC n DT lo.
  Hypothesis HRL : huf_reload_int_stmtA.

  Notation POST := (huf_dec_postA ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc SPV DST dcap lo 2608 [] m0 huf_noQ).
  Notation ST pc mm x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :=
    (MS (mkR x1 (Z_to_bv 64 (SPV + -384)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  (* [comment removed for export] *)
  Notation STC ra mm x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :=
    (MS (mkR (Z_to_bv 64 ra) (Z_to_bv 64 (SPV + -384)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 678828) fc None mm (seg_rom bsegs)).
  Notation FRS mm w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 :=
    (rw_cells bsegs mm (SPV + -384) [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10; C8 w11; C8 w12;
                                     C8 w13; C8 w14]).
  Notation BD4 mm c b pad p st lm := (rw_cells bsegs mm (SPV + -264) [C8 c; C4 b; CB 4 pad; C8 p; C8 st; C8 lm]).
  Notation BD3 mm c b pad p st lm := (rw_cells bsegs mm (SPV + -224) [C8 c; C4 b; CB 4 pad; C8 p; C8 st; C8 lm]).
  Notation BD2 mm c b pad p st lm := (rw_cells bsegs mm (SPV + -184) [C8 c; C4 b; CB 4 pad; C8 p; C8 st; C8 lm]).
  Notation BD1 mm c b pad p st lm := (rw_cells bsegs mm (SPV + -144) [C8 c; C4 b; CB 4 pad; C8 p; C8 st; C8 lm]).
  Notation FRQ mm := (rw_cells bsegs mm (SPV + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  Notation W0 := [(DST, DST + dcap); (SPV - 2608, SPV)].
  Notation WD4 := [(DST, DST + dcap); (SPV - 264, SPV - 224); (SPV - 400, SPV - 384)].
  Notation WD3 := [(DST, DST + dcap); (SPV - 224, SPV - 184); (SPV - 400, SPV - 384)].
  Notation WD2 := [(DST, DST + dcap); (SPV - 184, SPV - 144); (SPV - 400, SPV - 384)].
  Notation WD1 := [(DST, DST + dcap); (SPV - 144, SPV - 104); (SPV - 296, SPV - 280); (SPV - 400, SPV - 384)].
  Notation WD := [(DST, DST + dcap)].
  Notation SB := (Z_to_bv 64 0x7fff8000).
  Notation x42_end := (AZ_huf_dx42.x42_end RNG ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0 SPV DST dcap SRC n DT tl rsv lo src dtb CTX ACTX).
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Notation K1 mb dl pe x9 x18 x19 x27 x28 x29 x31 w0 w1 w4 w5 w7 w8 w10 w11 w12 :=
    (forall mm' (y1 y5 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y23 y24 y25 v12 : word) (c' b' p' st' lm' : word) (pad' : list byte),
        munch WD1 mb mm' -> wmono bsegs mb mm' -> munch W0 m0 mm' -> wmono bsegs m0 mm' -> mem_inv bsegs mm' ->
        stk bsegs mm' DST (DST + dcap) -> bytes_at bsegs mm' DT dtb -> stk bsegs mm' lo (SPV + -384) ->
        (FRS mm' w0 w1 (Z_to_bv 64 (dl)) (Z_to_bv 64 (DST + dcap - 7)) w4 w5 (Z_to_bv 64 (DST + dcap)) w7 w8 (Z_to_bv 64 (DST + pe)) w10 w11 v12 (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 (dcap))) ->
        BD1 mm' c' b' pad' p' st' lm' ->
        evtF bsegs RNG POST (ST 0xa8720 mm' y1 y5 (Z_to_bv 64 (DST + dcap)) y7 y8 x9 y10 y11 y12 y13 y14 y15 y16 (Z_to_bv 64 (DST + pe)) x18 x19 y20 SB y22 y23 y24 y25 (Z_to_bv 64 (2305843009213693952)) x27 x28 x29 (Z_to_bv 64 (DT + 4)) x31)).

  (* [comment removed for export] *)
  Ltac facts R1 R2 R3 TL RSV LO SPB KLO :=
    assert (GF : (4096 <= DST <= 140737488355328) /\ (0 <= dcap <= 4294967296) /\ (4096 <= DT <= 140737488338940) /\
                 (4096 <= SRC <= 140737488355328) /\ (4096 <= SRC + n <= 140737488355328) /\ (0 <= n <= 4294967296) /\
                 (17594333495296 <= SPV <= 140737488355328) /\ (1 <= tl <= 12) /\ (0 <= rsv <= 255) /\
                 (1 <= tl + 256 * rsv <= 65535) /\ (52 <= 64 - tl <= 63) /\ (17594333497904 <= SPV) /\ (4096 <= DT + 4 <= 140737488338944))
      by (clear - R1 R2 R3 TL RSV LO SPB KLO; lia);
    destruct GF as (GF1 & GF2 & GF3 & GF4 & GF5 & GF6 & GF7 & GF8 & GF9 & GF10 & GF11 & GF12 & GF13).
  (* [comment removed for export] *)
  Ltac afacts MU0 USRC UDT UDST RSRCS RDTS RDST RDSTS RSTK DSTA R1 R2 R3 LO SPB KLO :=
    let mm := lazymatch type of MU0 with munch _ _ ?mm => mm end in
    assert (AW0 : aappW [(SPV - 2608, SPV)]) by (apply aappW_cons_hi; [clear - LO KLO; lia | apply aappW_nil]);
    assert (UDTc : unpoisoned mm DT (DT + 16388))
      by (destruct (Z_lt_le_dec 0 dcap) as [Hd|Hd];
          [ eapply unp_carryW; [exact UDT | exact MU0 | apply aappW_cons_D; [exact DSTA | exact Hd | exact AW0] | clear - R3; lia | clear - R3; lia | clear - R3; lia]
          | eapply unp_carryW; [exact UDT | eapply munch_drop_empty; replace (DST + dcap) with DST in MU0 by (clear - Hd R1; lia); exact MU0
                               | exact AW0 | clear - R3; lia | clear - R3; lia | clear - R3; lia] ]);
    pose proof (rng_shspanZ _ _ _ RDTS) as RDTz;
    pose proof (unpoisoned_unpZ _ _ _ DT (DT + 16388) UDTc ltac:(lia) ltac:(lia) ltac:(unfold KXKEND; clear - R3; lia)) as UDTz;
    assert (RFR : rng RNG (SPV - 400) 400) by (eapply rng_sub; [exact RSTK | clear - LO; lia | clear - LO; lia]).
  (* [comment removed for export] *)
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
  (* [comment removed for export] *)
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
  Ltac sfacts BSS BSE LEN1 R2 DJ1 OS2 LO RSRC RSRCS USRCc :=
    lazymatch type of BSE with ?S + ?len <= SRC + n =>
      assert (SF : (4096 <= S <= 140737488355328) /\ (4096 <= S + len <= 140737488355328) /\ (1 <= len <= 4294967296) /\ S + len < 2^47 /\
                   (DST + dcap <= S \/ S + len <= DST) /\ (S + len <= lo \/ SPV <= S) /\
                   (SPV - 264 + 160 <= S \/ S + len <= SPV - 264) /\ (SPV - 400 + 136 <= S \/ S + len <= SPV - 400))
        by (clear - BSS BSE LEN1 R2 DJ1 OS2 LO; lia);
      destruct SF as (S0 & S1 & SL32 & S2 & DJS & DJK & DJB & DJFr);
      assert (RS : rng RNG S len) by (eapply rng_sub; [exact RSRC | clear - BSS; lia | clear - BSE LEN1; lia]);
      pose proof (rng_shspanZ_sub RNG SRC n S len RSRCS BSS ltac:(clear - LEN1; lia) BSE ltac:(clear - R2; lia)) as RSz;
      lazymatch type of USRCc with unpoisoned ?mm _ _ =>
        pose proof (unpoisoned_unpZ mm _ _ S (S + len) USRCc BSS BSE ltac:(unfold KXKEND; clear - BSE R2; lia)) as USz
      end
    end.
  (* [comment removed for export] *)
  Ltac ffacts OS1 OS3 LO :=
    assert (FF : (DST + dcap <= SPV - 400 \/ SPV - 400 + 136 <= DST) /\ (DST + dcap <= SPV - 264 \/ SPV - 264 + 160 <= DST) /\
                 (SPV - 264 + 160 <= DT \/ DT + 16388 <= SPV - 264) /\ (SPV - 400 + 136 <= DT \/ DT + 16388 <= SPV - 400) /\
                 (DST + dcap <= SPV - 400 \/ SPV - 400 + 400 <= DST))
      by (clear - OS1 OS3 LO; lia);
    destruct FF as (DJF1 & DJF2 & DJF3 & DJF4 & DJF5).
  (* [comment removed for export] *)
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
  Ltac aside := try kx_cell_lit; try kx_z; try match goal with H : rng_aimg _ |- accP _ _ _ => kx_acc H end.
  (* [comment removed for export] *)
  Ltac traps := try (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 706616) _ _ _ _) => kx_trap_fast end).
  (* [comment removed for export] *)
  Ltac evr := (repeat match goal with H : 0 <= bv_unsigned (ev _ _) <= _ |- _ => clear H end); kx_ev_ranges.
  (* [comment removed for export] *)
  Ltac lside := lazymatch goal with
    | |- evtF _ _ _ _ => idtac
    | |- forall _, _ => idtac
    | |- SINVA _ _ _ => first [assumption | unfold SINVA in *; lia]
    | |- @eq Z _ _ => first [eassumption | reflexivity | lia]
    | |- Z_to_bv _ _ = Z_to_bv _ _ => first [reflexivity | f_equal; lia]
    | |- @eq word _ _ => first [eassumption | reflexivity | idtac]
    | |- _ /\ _ => first [lia | kx_lia | idtac]
    | |- _ \/ _ => try lia
    | |- Z.le _ _ => lia
    | |- Z.lt _ _ => lia
    | |- _ => eassumption
    end.
  (* [comment removed for export] *)
  Lemma x42_z4b_1 : forall mb mm j pe idx dl (c0 b0 p0 st lm : word) pad
      (x1 x5 x7 x8 x9 x11 x13 x14 x15 x16 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x31 : word)
      (w0 w1 w4 w5 w7 w8 w10 w11 w12 : word),
    munch WD1 mb mm -> wmono bsegs mb mm -> munch W0 m0 mm -> wmono bsegs m0 mm -> mem_inv bsegs mm ->
    stk bsegs mm DST (DST + dcap) -> bytes_at bsegs mm DT dtb -> stk bsegs mm lo (SPV + -384) ->
    (FRS mm w0 w1 (Z_to_bv 64 (dl)) (Z_to_bv 64 (DST + dcap - 7)) w4 w5 (Z_to_bv 64 (DST + dcap)) w7 w8 (Z_to_bv 64 (DST + pe)) w10 w11 w12 (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 (dcap))) ->
    BD1 mm c0 b0 pad p0 st lm ->
    0 <= idx <= 4095 -> 0 <= j < pe -> pe <= dcap ->
    K1 mb dl pe x9 x18 x19 x27 x28 x29 x31 w0 w1 w4 w5 w7 w8 w10 w11 w12 ->
    evtF bsegs RNG POST (ST 0xa857c mm x1 x5 (Z_to_bv 64 (DST + dcap)) x7 x8 x9 (Z_to_bv 64 (DT + 4 * idx + 4)) x11 (Z_to_bv 64 (DST + j)) x13 x14 x15 x16 (Z_to_bv 64 (DST + pe)) x18 x19 x20 SB x22 x23 x24 x25 (Z_to_bv 64 (2305843009213693952)) x27 x28 x29 (Z_to_bv 64 (DT + 4)) x31).
  Proof using CTX X2OK ACTX HRL.
    pose proof CTX as CTX'. x42b_ctx_open CTX'. pose proof ACTX as ACTX'. x42b_actx_open ACTX'.
    intros mb mm j pe idx dl c0 b0 p0 st lm pad x1 x5 x7 x8 x9 x11 x13 x14 x15 x16 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x31
      w0 w1 w4 w5 w7 w8 w10 w11 w12
      MU WM MU0 WM0 MI OUT DTB STK FR BD HI HJ HPE K.
    facts R1 R2 R3 TL RSV LO SPB KLO. afacts MU0 USRC UDT UDST RSRCS RDTS RDST RDSTS RSTK DSTA R1 R2 R3 LO SPB KLO. ffacts OS1 OS3 LO. kclean.
    assert (KF : 0 <= j <= 4294967296 /\ 4096 <= DST + j <= 140737488355327) by (clear - HJ HPE R1; lia).
    pose proof KF as KF'; destruct KF' as (KF1 & KF2).
    kx_autoFLA (FR, BD) [KAUnp DT 16388; KAApp (SPV - 144) 40] [0xa8720] 60%nat
      [KZRange idx 0 4095; KZRange DT 4096 140737488338940; KZRange dcap 0 4294967296; KZRange pe 0 4294967296; KZRange j 0 4294967296; KZRange DST 4096 140737488355328;
       KZRange (DST + j) 4096 140737488355327; KZRange SPV 17594333495296 140737488355328;
       KZWr (SPV + -144) 40; KZDisj (SPV - 144) 40 DT 16388]
      [(DT, 16388); (SPV + -384, 120); (SPV + -144, 40)] [(DT, 16388); (SPV - 400, 400)].
    all: aside.
    all: traps.
    all: try clear GF8 GF9 GF10 GF11 GF12 GF13; try clear AW0 UDTc RDTz UDTz RFR; try clear USRCc; try clear DJS DJK DJB DJFr RS RSz USz; try clear DJF1 DJF2 DJF3 DJF4 DJF5; try clear UDSTc RDSTc RDSTSc DSTAc RDSTz UDSTz.
    all: kx_gen_regsF [10%nat; 11%nat; 13%nat]; intros.
    all: kx_mem.
    all: eapply K; lside.
  Qed.

  (* [comment removed for export] *)
  Lemma x42_z4_1 : forall mb mm j pe dl (c0 b0 p0 st lm : word) pad
      (x1 x5 x7 x8 x9 x10 x11 x13 x14 x15 x16 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x31 : word)
      (w0 w1 w4 w5 w7 w8 w10 w11 w12 : word),
    munch WD1 mb mm -> wmono bsegs mb mm -> munch W0 m0 mm -> wmono bsegs m0 mm -> mem_inv bsegs mm ->
    stk bsegs mm DST (DST + dcap) -> bytes_at bsegs mm DT dtb -> stk bsegs mm lo (SPV + -384) ->
    (FRS mm w0 w1 (Z_to_bv 64 (dl)) (Z_to_bv 64 (DST + dcap - 7)) w4 w5 (Z_to_bv 64 (DST + dcap)) w7 w8 (Z_to_bv 64 (DST + pe)) w10 w11 w12 (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 (dcap))) ->
    BD1 mm c0 b0 pad p0 st lm ->
    0 <= j <= pe -> pe <= dcap -> dl = tl + 256 * rsv ->
    K1 mb dl pe x9 x18 x19 x27 x28 x29 x31 w0 w1 w4 w5 w7 w8 w10 w11 w12 ->
    evtF bsegs RNG POST (ST 0xa850c mm x1 x5 (Z_to_bv 64 (DST + dcap)) x7 x8 x9 x10 x11 (Z_to_bv 64 (DST + j)) x13 x14 x15 x16 (Z_to_bv 64 (DST + pe)) x18 x19 x20 SB x22 x23 x24 x25 (Z_to_bv 64 (2305843009213693952)) x27 x28 x29 (Z_to_bv 64 (DT + 4)) x31).
  Proof using CTX X2OK ACTX HRL.
    pose proof CTX as CTX'. x42b_ctx_open CTX'. pose proof ACTX as ACTX'. x42b_actx_open ACTX'.
    intros mb mm j pe dl c0 b0 p0 st lm pad x1 x5 x7 x8 x9 x10 x11 x13 x14 x15 x16 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x31
      w0 w1 w4 w5 w7 w8 w10 w11 w12
      MU WM MU0 WM0 MI OUT DTB STK FR BD HJ HPE HDL K.
    subst dl. facts R1 R2 R3 TL RSV LO SPB KLO. afacts MU0 USRC UDT UDST RSRCS RDTS RDST RDSTS RSTK DSTA R1 R2 R3 LO SPB KLO. ffacts OS1 OS3 LO.
    destruct (Z_lt_le_dec j pe) as [ROOM|FULL]; cycle 1.
    - kclean.
      kx_autoFLA FR (@nil kza) [0xa8720] 10%nat [KZRange (j - pe) 0 4294967296; KZRange j 0 4294967296; KZRange dcap 0 4294967296; KZRange pe 0 4294967296;
        KZRange DST 4096 140737488355328; KZRange SPV 17594333495296 140737488355328] [(SPV + -384, 120)] [(SPV - 400, 400)].
      all: aside.
      all: try clear GF8 GF9 GF10 GF11 GF12 GF13; try clear AW0 UDTc RDTz UDTz RFR; try clear USRCc; try clear DJS DJK DJB DJFr RS RSz USz; try clear DJF1 DJF2 DJF3 DJF4 DJF5; try clear UDSTc RDSTc RDSTSc DSTAc RDSTz UDSTz.
      all: eapply K; lside.
    - dfacts MU0 UDST RDST RDSTS DSTA AW0 R1. kclean.
      assert (KF : 0 <= j <= 4294967296 /\ 4096 <= DST + j <= 140737488355327 /\ 1 <= pe - j <= 4294967296) by (clear - HJ HPE ROOM R1; lia).
      pose proof KF as KF'; destruct KF' as (KF1 & KF2 & KF3).
      assert (TLC : tl = 1 \/ tl = 2 \/ tl = 3 \/ tl = 4 \/ tl = 5 \/ tl = 6 \/ tl = 7 \/ tl = 8 \/ tl = 9 \/ tl = 10 \/ tl = 11 \/ tl = 12) by (clear - TL; lia).
      repeat (destruct TLC as [TLC|TLC]); rewrite TLC in FR;
        kx_autoFLA (FR, BD) [KAUnp DT 16388; KAUnp DST dcap; KAApp DST dcap; KAApp (SPV - 144) 40] [0xa857c] 40%nat
          [KZRange (pe - j) 1 4294967296; KZRange (dcap - j) 1 4294967296; KZRange j 0 4294967296; KZRange dcap 0 4294967296; KZRange pe 0 4294967296; KZRange DST 4096 140737488355328;
           KZRange (DST + j) 4096 140737488355327; KZRange DT 4096 140737488338940; KZRange rsv 0 255; KZRange SPV 17594333495296 140737488355328;
           KZWr DST dcap; KZDisj DST dcap DT 16388; KZDisj DST dcap (SPV - 400) 400; KZDisj (SPV - 144) 40 DT 16388]
          [(DT, 16388); (SPV + -384, 120); (SPV + -144, 40)] [(DT, 16388); (DST, dcap); (SPV - 400, 400)].
      all: aside.
      all: traps.
      all: try clear GF8 GF9 GF10 GF11 GF12 GF13; try clear AW0 UDTc RDTz UDTz RFR; try clear USRCc; try clear DJS DJK DJB DJFr RS RSz USz; try clear DJF1 DJF2 DJF3 DJF4 DJF5; try clear UDSTc RDSTc RDSTSc DSTAc RDSTz UDSTz.
      all: kx_gen_regsF [11%nat]; intros.
      all: kx_mem.
      (* [comment removed for export] *)
      all: match goal with T : tl = ?c |- _ =>
             replace (Z_to_bv 64 (c + 256 * rsv)) with (Z_to_bv 64 (tl + 256 * rsv)) in * by (rewrite T; reflexivity);
             try (replace (Z_to_bv 64 c) with (Z_to_bv 64 tl) in * by (rewrite T; reflexivity)) end.
      all: eapply (x42_z4b_1 mb); lside; exact K.
  Qed.

  (* [comment removed for export] *)
  Lemma x42_t4_1 : forall (k : nat) mb mm j pe dl sh nd (c0 b0 p0 st lm : word) pad
      (x1 x5 x7 x9 x10 x11 x13 x14 x15 x16 x18 x19 x22 x24 x25 x27 x28 x29 x31 : word)
      (w0 w1 w4 w5 w7 w8 w10 w11 w12 : word),
    munch WD1 mb mm -> wmono bsegs mb mm -> munch W0 m0 mm -> wmono bsegs m0 mm -> mem_inv bsegs mm ->
    stk bsegs mm DST (DST + dcap) -> bytes_at bsegs mm DT dtb -> stk bsegs mm lo (SPV + -384) ->
    (FRS mm w0 w1 (Z_to_bv 64 (dl)) (Z_to_bv 64 (DST + dcap - 7)) w4 w5 (Z_to_bv 64 (DST + dcap)) w7 w8 (Z_to_bv 64 (DST + pe)) w10 w11 w12 (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 (dcap))) ->
    BD1 mm c0 b0 pad p0 st lm ->
    pe - j <= Z.of_nat k -> 0 <= j -> j + 2 <= pe -> pe <= dcap -> dl = tl + 256 * rsv -> sh = 64 - tl -> nd = -1 * DT + -5 ->
    K1 mb dl pe x9 x18 x19 x27 x28 x29 x31 w0 w1 w4 w5 w7 w8 w10 w11 w12 ->
    evtF bsegs RNG POST (ST 0xa85cc mm x1 x5 (Z_to_bv 64 (DST + dcap)) x7 (Z_to_bv 64 (DST + pe + -2)) x9 x10 x11 (Z_to_bv 64 (DST + j)) x13 x14 x15 x16 (Z_to_bv 64 (DST + pe)) x18 x19 (Z_to_bv 64 (sh)) SB x22 (Z_to_bv 64 (nd)) x24 x25 (Z_to_bv 64 (2305843009213693952)) x27 x28 x29 (Z_to_bv 64 (DT + 4)) x31).
  Proof using CTX X2OK ACTX HRL.
    pose proof CTX as CTX'. x42b_ctx_open CTX'. pose proof ACTX as ACTX'. x42b_actx_open ACTX'.
    induction k as [|k IH]; intros mb mm j pe dl sh nd c0 b0 p0 st lm pad x1 x5 x7 x9 x10 x11 x13 x14 x15 x16 x18 x19 x22 x24 x25 x27 x28 x29 x31
      w0 w1 w4 w5 w7 w8 w10 w11 w12
      MU WM MU0 WM0 MI OUT DTB STK FR BD HK HJ0 HJ HPE HDL HSH HND K; [exfalso; lia|].
    facts R1 R2 R3 TL RSV LO SPB KLO. afacts MU0 USRC UDT UDST RSRCS RDTS RDST RDSTS RSTK DSTA R1 R2 R3 LO SPB KLO. ffacts OS1 OS3 LO.
    dfacts MU0 UDST RDST RDSTS DSTA AW0 R1. kclean.
    assert (TBL : tbl_in_log bsegs mm DT sh 4 7 1 2) by (rewrite HSH; exact (x42_tblA dtb tl DT mm DL TL X2OK DTB)).
    assert (KF : 0 <= j <= 4294967296 /\ 4096 <= DST + j <= 140737488355326 /\ 2 <= pe - j <= 4294967296) by (clear - HJ HPE HJ0 R1; lia).
    pose proof KF as KF'; destruct KF' as (KF1 & KF2 & KF3). subst nd.
    kx_autoFLA (FR, BD) [KAUnp DT 16388; KAUnp DST dcap; KAApp DST dcap; KAApp (SPV - 144) 40] [0xa85cc; 0xa850c] 70%nat
      [KZRange (pe - j) 2 4294967296; KZRange (dcap - j) 2 4294967296; KZRange j 0 4294967296; KZRange dcap 0 4294967296; KZRange pe 0 4294967296; KZRange DST 4096 140737488355328;
       KZRange (DST + j) 4096 140737488355326; KZRange DT 4096 140737488338940; KZRange sh 52 63; KZRange SPV 17594333495296 140737488355328;
       KZWr DST dcap; KZWr (SPV + -144) 40;
       KZDisj DST dcap DT 16388; KZDisj DST dcap (SPV - 400) 400; KZDisj (SPV - 144) 40 DT 16388; KZTblLog DT sh 4 7 1 2]
      [(DT, 16388); (SPV + -384, 120); (SPV + -144, 40)] [(DT, 16388); (DST, dcap); (SPV - 400, 400)].
    all: aside.
    all: traps.
    all: try clear GF8 GF9 GF10 GF11 GF12 GF13; try clear AW0 UDTc RDTz UDTz RFR; try clear USRCc; try clear DJS DJK DJB DJFr RS RSz USz; try clear DJF1 DJF2 DJF3 DJF4 DJF5; try clear UDSTc RDSTc RDSTSc DSTAc RDSTz UDSTz.
    all: kx_gen_regsF [10%nat; 11%nat; 13%nat; 14%nat]; intros.
    all: evr; kx_mem; kx_strip_mod.
    all: lazymatch goal with
         | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 0xa85cc) _ _ _ _) =>
             eapply (IH mb); lside; first [exact K | lia]
         | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 0xa850c) _ _ _ _) =>
             eapply (x42_z4_1 mb); lside; first [exact K | lia]
         end.
  Qed.

  (* [comment removed for export] *)
  Lemma x42_g4_1 : forall mb mm j pe dl sh nd (c0 b0 p0 st lm : word) pad
      (x1 x5 x7 x9 x10 x11 x13 x14 x15 x16 x18 x19 x22 x24 x25 x27 x28 x29 x31 : word)
      (w0 w1 w4 w5 w7 w8 w10 w11 w12 : word),
    munch WD1 mb mm -> wmono bsegs mb mm -> munch W0 m0 mm -> wmono bsegs m0 mm -> mem_inv bsegs mm ->
    stk bsegs mm DST (DST + dcap) -> bytes_at bsegs mm DT dtb -> stk bsegs mm lo (SPV + -384) ->
    (FRS mm w0 w1 (Z_to_bv 64 (dl)) (Z_to_bv 64 (DST + dcap - 7)) w4 w5 (Z_to_bv 64 (DST + dcap)) w7 w8 (Z_to_bv 64 (DST + pe)) w10 w11 w12 (Z_to_bv 64 (DT + 4)) (Z_to_bv 64 (dcap))) ->
    BD1 mm c0 b0 pad p0 st lm ->
    0 <= j <= pe -> pe <= dcap -> dl = tl + 256 * rsv -> sh = 64 - tl -> nd = -1 * DT + -5 ->
    K1 mb dl pe x9 x18 x19 x27 x28 x29 x31 w0 w1 w4 w5 w7 w8 w10 w11 w12 ->
    evtF bsegs RNG POST (ST 0xa8508 mm x1 x5 (Z_to_bv 64 (DST + dcap)) x7 (Z_to_bv 64 (DST + pe + -2)) x9 x10 x11 (Z_to_bv 64 (DST + j)) x13 x14 x15 x16 (Z_to_bv 64 (DST + pe)) x18 x19 (Z_to_bv 64 (sh)) SB x22 (Z_to_bv 64 (nd)) x24 x25 (Z_to_bv 64 (2305843009213693952)) x27 x28 x29 (Z_to_bv 64 (DT + 4)) x31).
  Proof using CTX X2OK ACTX HRL.
    pose proof CTX as CTX'. x42b_ctx_open CTX'. pose proof ACTX as ACTX'. x42b_actx_open ACTX'.
    intros mb mm j pe dl sh nd c0 b0 p0 st lm pad x1 x5 x7 x9 x10 x11 x13 x14 x15 x16 x18 x19 x22 x24 x25 x27 x28 x29 x31
      w0 w1 w4 w5 w7 w8 w10 w11 w12
      MU WM MU0 WM0 MI OUT DTB STK FR BD HJ HPE HDL HSH HND K.
    facts R1 R2 R3 TL RSV LO SPB KLO.
    kx_autoFLA tt (@nil kza) [0xa85cc; 0xa850c] 10%nat
      [KZRange j 0 4294967296; KZRange dcap 0 4294967296; KZRange pe 0 4294967296; KZRange DST 4096 140737488355328] (@nil (Z * Z)) (@nil (Z * Z)).
    all: aside.
    all: lazymatch goal with
         | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 0xa85cc) _ _ _ _) =>
             eapply (x42_t4_1 (Z.to_nat pe) mb); lside; first [exact K | lia]
         | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 0xa850c) _ _ _ _) =>
             eapply (x42_z4_1 mb); lside; first [exact K | lia]
         end.
  Qed.
End DX42B1A.
End CANSEC1.
