(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_dkit Zg_sto_head Zg_sto_emit Zg_sto_model.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS BitsModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface D_rlkit Z_flushpendA2 Z_fwA Z_slowA_pass
     Zg_defl_ifaceA Zg_stoA_defs Zg_stoA_kit Zg_stoA_kit2 Zg_stoA_head Zg_stoA_emit Zg_stoA_emit2 Zg_stoA_copy Zg_stoA_rdo.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section LW.
Variables (L : dlay) (flush used0 : Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Local Notation WI := (WINVS L flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

(* the 1.4 latch (0x8bd18): ld a0,200(sp) (j200 = last); bnez -> BRK0 0x8c4c4 (li s0,0) -> BRK.
   At 1.4 the break flag is s0 (x8), and s4 (x20) is flush on every edge into the latch. *)
Lemma stoA_latch : forall (mb : mem) (X : deflate_state) (last : Z) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (j168 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  WI mb X m j168 j192 (wz last) zp1 zp2 zp3 zresv -> 0 <= last <= 1 ->
  evt asegs (eq (if last =? 0
                 then MS (stoRA L sp gp tp x1 x5 x6 x7 x8 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_HEAD) fc None m (seg_rom asegs)
                 else MS (stoRA L sp gp tp x1 x5 x6 x7 (wz 0) (wz last) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_BRK) fc None m (seg_rom asegs)))
    (MS (stoRA L sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_LATCH) fc None m (seg_rom asegs)).
Proof.
  intros until zresv. intros W RL. pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM). unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.
  unfold stoRA, STA_LATCH, STA_HEAD, STA_BRK in *.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  zstep. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (last =? 0) with false by (symmetry; apply Z.eqb_neq; lia). zstep. apply evt_done. reflexivity.
  - replace (last =? 0) with true by (symmetry; apply Z.eqb_eq; lia). apply evt_done. replace last with 0 by lia. reflexivity.
Qed.
End LW.

Section TR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TSB : tr_stored_block_cpsAg RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Hypothesis ADL : adler32_specA.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_STO_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis FUSED : Forall (fun b => 0 <= b < 256) inp.

Local Notation SI := (SINVS RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SKS' := (SKS RT Σ0 PMc L flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation TP := (wz TP_A).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Ltac sinv_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LV; pose proof (de_low _ _ _ _ _ _ ENV) as LOW;
  pose proof (SINVS_AM RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVS_refl RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.

(* the 1.4 continuations. The WI binders are the kit's three slots (168 left, 192 len,
   200 last); stoRA's x20 is s4 = flush wherever the loop head can be reached; the break flag is s0 (x8). *)
Definition KBRK (T : TSet) (Σc : rts RT) (k : Z) (lz : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (stoRA L sp_ gp TP x1 x5 x6 x7 (wz lz) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_BRK) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

(* the register file at `jal _tr_stored_block` (0x8be54), head's KEMT *)
Definition KTSB1 (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz STA_TSB1_RA) (wz (sp_ + -320)) gp TP y5 y6 y7 (wz (sb_lastv X flush)) (wz (dl_As L + 96)) (wz (dl_As L)) (wz 0) (wz 0) (wz (sb_lastv X flush))
                              y14 y15 y16 y17 (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
                              (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31)
                         F (wz ZA_TR_STORED_BLOCK_G) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

(* after _tr_stored_block returns (emit's pre-state) *)
Definition KEA (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state) (len left bs ss last : Z) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X1 m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 (wz last) (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz len) (wz left) (wz flush) (wz ss) (wz bs)
                              (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31)
                         F (wz STA_TSB1_RA) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

(* the left dispatch `bne s2,s7` (0x8c090): s2 = strstart, s7 = block_start, s1 = s + 96; the rest is reloaded *)
Definition KDISP (T : TSet) (Σc : rts RT) (k : Z) (X4 : deflate_state) (len left bs ss last : Z) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X4 m (wz left) (wz len) (wz last) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 x8 (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz ss) x19 x20 x21 x22 (wz bs) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz STA_DISP) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

(* read_buf into next_out (0x8c1cc): len left to read in s2 *)
Definition KRDO (T : TSet) (Σc : rts RT) (k : Z) (n last : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (j168 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j168 j192 (wz last) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (stoRA L sp_ gp TP x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz n) x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_RDO) fc None m (seg_rom asegs))) c ->
    rz asegs c T.
Definition KLAT (T : TSet) (Σc : rts RT) (k : Z) (last : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (j168 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j168 j192 (wz last) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (stoRA L sp_ gp TP x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_LATCH) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Lemma glue_latch : forall (T : TSet) (Σc : rts RT) (k : Z) (last : Z) (X : deflate_state),
  0 <= last <= 1 ->
  (last = 0 -> SKS' T Σc k STA_HEAD X) ->
  (last = 1 -> KBRK T Σc k 0 X) ->
  KLAT T Σc k last X.
Proof.
  intros T Σc k last X RL KH KB. unfold KLAT. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'.
  pose proof (stoA_latch L flush used0 rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH m X last
                x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 F fc m j168 j192 zp1 zp2 zp3 zresv W0 RL) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & <- & Hc1').
  destruct (Z.eq_dec last 0) as [E0|E1].
  - rewrite E0 in Hc1'. change (0 =? 0) with true in Hc1'. cbv iota in Hc1'.
    unfold SKS in KH. exact (KH E0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m _ _ _ _ _ _ _ c1 SINV Hc1').
  - replace (last =? 0) with false in Hc1' by (symmetry; apply Z.eqb_neq; lia). cbv iota in Hc1'.
    unfold KBRK in KB. exact (KB ltac:(lia) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m _ _ _ _ _ _ _ c1 SINV Hc1').
Qed.

Lemma glue_head : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2^31 -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= 65536 ->
  (sb_broke X flush 32768 = true -> KBRK T Σc k 1 X) ->
  (sb_broke X flush 32768 = false -> KTSB1 T Σc k X) ->
  SKS' T Σc k STA_HEAD X.
Proof.
  intros T Σc k X RBV RAO RAI RBS RSTR KB KT. unfold SKS. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'.
  set (Q := fun ms : machine_state =>
      (sb_broke X flush 32768 = true /\ exists (m' : mem) (F' : bvmap 5 word) (fc' : bv 32) (j168' j192' j200' : word) (zq1 zq2 zq3 : list byte) (zqv : word)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 : word),
          ms = MS (stoRA L sp_ gp TP y1 y5 y6 y7 (wz 1) y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz flush) y21 y24 y28 y29 y30 y31) F' (wz STA_BRK) fc' None m' (seg_rom asegs)
          /\ WINVS L flush used0 rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m X m' j168' j192' j200' zq1 zq2 zq3 zqv)
      \/ (sb_broke X flush 32768 = false /\ exists (m' : mem) (F' : bvmap 5 word) (fc' : bv 32) (j168' j192' j200' : word) (zq1 zq2 zq3 : list byte) (zqv : word)
              (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
          ms = MS (mkR (wz STA_TSB1_RA) (wz (sp_ + -320)) gp TP y5 y6 y7 (wz (sb_lastv X flush)) (wz (dl_As L + 96)) (wz (dl_As L)) (wz 0) (wz 0) (wz (sb_lastv X flush))
                       y14 y15 y16 y17 (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
                       (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31)
                  F' (wz ZA_TR_STORED_BLOCK_G) fc' None m' (seg_rom asegs)
          /\ WINVS L flush used0 rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m X m' j168' j192' j200' zq1 zq2 zq3 zqv)).
  pose proof (stoA_head RT AF Σc L flush used0 rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL LV HFL m X Q RBV RAO RAI RBS RSTR AM
                ltac:(intros BR0; unfold Zg_stoA_head.KBRK; intros; apply evt_done; subst Q; left; split; [exact BR0| do 30 eexists; split; [reflexivity| eassumption]])
                ltac:(intros BR0; unfold Zg_stoA_head.KEMT; intros; apply evt_done; subst Q; right; split; [exact BR0| do 21 eexists; split; [reflexivity| eassumption]])
                x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & Q1 & Hc1'). clear Hc1. subst Q.
  destruct Q1 as [(BR & m1 & F1 & fc1 & j168' & j192' & j200' & zq1 & zq2 & zq3 & zqv & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y21 & y24 & y28 & y29 & y30 & y31 & -> & W1)
                  |(BR & m1 & F1 & fc1 & j168' & j192' & j200' & zq1 & zq2 & zq3 & zqv & y5 & y6 & y7 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & -> & W1)];
    pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  - exact (KB BR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m1 _ _ _ _ _ _ _ c1 SINV1 Hc1').
  - exact (KT BR _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m1 _ _ _ _ _ _ _ c1 SINV1 Hc1').
Qed.

Lemma cut_tsb1 : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  BINV 65536 X -> ds_pending (tr_stored_block X None 0 (sb_lastv X flush)) <= 65536 ->
  (forall Σ', KEA T Σ' (k + 0) (tr_stored_block X None 0 (sb_lastv X flush)) (sb_len X) (ds_strstart X - ds_block_start X) (ds_block_start X) (ds_strstart X) (sb_lastv X flush)) ->
  KTSB1 T Σc k X.
Proof.
  intros T Σc k X BI RP1 HK. unfold KTSB1. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openA BEL'.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (sb_lastv_range X flush) as Rlv.
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  apply (TSB Σc PMc (wz STA_TSB1_RA) (wz (sp_ + -320)) gp TP y5 y6 y7 (wz (sb_lastv X flush)) (wz (dl_As L + 96)) (wz (dl_As L)) (wz 0) (wz 0) (wz (sb_lastv X flush))
             y14 y15 y16 y17 (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
             (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L X None 0 (sb_lastv X flush) lo FDO MST eq_refl eq_refl).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact ST.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TSB_STACK_G, RT_STACK. lia.
  - exact BI.
  - exact RP1.
  - intros C. exfalso. apply C. reflexivity.
  - exact I.
  - lia.
  - exact Rlv.
  - exact Hc.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & ST1) & Hc2'). clear Hc2.
    destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. unfold STA_TSB1_RA in Hc2'. rewrite (ret_pc_even 0x8bea8) in Hc2' by lia.
    pose proof (sb_keep X None 0 (sb_lastv X flush)) as KK. cbv zeta in KK. destruct KK as (K1s & _).
    pose proof ENV as [_ _ _ _ TOP _ _ _ (f & kf & INf & Ff1 & Ff2) _ _ _]. unfold USTACK_TOP in TOP.
    assert (ZS1 : rw_cells asegs m1 (dl_S L) (zs_call_cells haI L (ds_strm (tr_stored_block X None 0 (sb_lastv X flush))) zp1 zp2 zp3 zresv)).
    { rewrite K1s. apply (rw_cells_agree asegs m m1 _ _ ZS).
      apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) x /\ outside [(lo, sp_ + -320); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] x) m m1);
        [intros a [Ha Ho]; exact (PRESc a Ha Ho)| lia| |].
      - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
      - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
        pose proof (la_Ss _ _ LAY) as Q1. pose proof (la_Sb _ _ LAY) as Q2. unfold apart in Q1, Q2.
        split; [right; right; right; left; exists f, kf; split; [exact INf| lia]| cbn [outside]; lia]. }
    pose proof (SINVS_call RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO ONO Σc Σ' k 0 X _ m m1
                  _ _ _ _ _ _ _ _ _ _ _ _ SINV RA SAME' PRESc
                  ltac:(intros x Hx; unfold slow_W in Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _);
                        refine (conj _ (conj H3 (conj H7 I))); clear - H1; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - Hx LO' Bs Bb BS; repeat split; lia)
                  ltac:(intros x Hx; cbn [outside]; pose proof (io_no _ _ _ _ _ IO) as NO0; pose proof (io_os _ _ _ _ _ IO) as SEPos; pose proof (io_ob _ _ _ _ _ IO) as SEPob;
                        unfold apart in SEPos, SEPob; clear - Hx NO0 LO' SEPos SEPob; repeat split; lia)
                  ST1 ZS1 ltac:(rewrite K1s; reflexivity)) as SINV1.
    unfold KEA in HK.
    exact (HK Σ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m1 _ _ _ _ _ _ _ c2 SINV1 Hc2').
Qed.
End TR.
