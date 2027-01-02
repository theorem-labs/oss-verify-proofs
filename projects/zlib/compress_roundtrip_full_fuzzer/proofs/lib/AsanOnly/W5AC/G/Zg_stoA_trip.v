(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_trip.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_trip.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta d9dea3373efc302343e8136f6dd9d541 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_dkit Asan.P.Zg_sto_head Asan.P.Zg_sto_emit ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflSafeS
  ubsan_halts.Z.BitsModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_flushpendA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_kit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_emit.
(* mmap-port             emit2 / copy / rdo are no longer Required here; nothing in this text uses them, and their
   1.4 editions Require this one's continuations. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section LW.
Context {ALLOC : allocator}.
Variables (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Local Notation WI := (WINVS L wsG hsG lbG flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

(* mmap-port             the 1.4 latch (       ): ld a0,200(sp) (j200 = last); bnez -> BRK0         (li s0,0) -> BRK.
   At 1.4 the break flag is s0 (x8), and s4 (x20) is flush on every edge into the latch. *)
Lemma stoA_latch : forall (mb : mem) (X : deflate_state) (last : Z) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j168 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  WI mb X m j168 j192 (wz last) zp1 zp2 zp3 zresv -> 0 <= last <= 1 ->
  evt asegs (eq (if last =? 0
                 then MS (stoRA L sp gp tp x1 x5 x6 x7 x8 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_HEAD) fc None m (seg_rom asegs)
                 else MS (stoRA L sp gp tp x1 x5 x6 x7 (wz 0) (wz last) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_BRK) fc None m (seg_rom asegs)))
    (MS (stoRA L sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_LATCH) fc None m (seg_rom asegs)).
Proof using L wsG hsG lbG GR flush used0 rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LO LOS SPH. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros W RL. pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM). unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.
  unfold stoRA, STA_LATCH, STA_HEAD, STA_BRK in *.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  zstep. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (last =? 0) with false by (symmetry; apply Z.eqb_neq; lia). zstep. apply evt_done. reflexivity.
  - replace (last =? 0) with true by (symmetry; apply Z.eqb_eq; lia). apply evt_done. replace last with 0 by lia. reflexivity.
Qed.
End LW.

Section TR.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TSB : tr_stored_block_cpsAg RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADL : adler32_specA.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_STO_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis FUSED : Forall (fun b => 0 <= b < 256) inp.

Local Notation SI := (SINVS RT Σ0 L wsG hsG lbG flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SKS' := (SKS RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation TP := (wz TP_A).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Ltac sinv_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV; pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW;
  pose proof (SINVS_AM RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVS_refl RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.

(* mmap-port             the 1.4 continuations. The WI binders are the kit's three slots (168 left, 192 len,
   200 last); stoRA's x20 is s4 = flush wherever the loop head can be reached; the break flag is s0 (x8). *)
Definition KBRK (T : TSet) (Σc : rts RT) (k : Z) (lz : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (stoRA L sp_ gp TP x1 x5 x6 x7 (wz lz) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_BRK) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.

(* the register file at `jal _tr_stored_block` (       ), head's KEMT *)
Definition KTSB1 (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz STA_TSB1_RA) (wz (sp_ + -320)) gp TP y5 y6 y7 (wz (sb_lastv X flush)) (wz (dl_As L + 96)) (wz (dl_As L)) (wz 0) (wz 0) (wz (sb_lastv X flush))
                              y14 y15 y16 y17 (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
                              (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31)
                         F (wz ZA_TR_STORED_BLOCK_G) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.

(* after _tr_stored_block returns (emit's pre-state) *)
Definition KEA (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state) (len left bs ss last : Z) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X1 m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 (wz last) (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz len) (wz left) (wz flush) (wz ss) (wz bs)
                              (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31)
                         F (wz STA_TSB1_RA) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.

(* the left dispatch `bne s2,s7` (       ): s2 = strstart, s7 = block_start, s1 = s + 96; the rest is reloaded *)
Definition KDISP (T : TSet) (Σc : rts RT) (k : Z) (X4 : deflate_state) (len left bs ss last : Z) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X4 m (wz left) (wz len) (wz last) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 x8 (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz ss) x19 x20 x21 x22 (wz bs) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz STA_DISP) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.

(* read_buf into next_out (       ): len left to read in s2 *)
Definition KRDO (T : TSet) (Σc : rts RT) (k : Z) (n last : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j168 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j168 j192 (wz last) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (stoRA L sp_ gp TP x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz n) x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_RDO) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.
Definition KLAT (T : TSet) (Σc : rts RT) (k : Z) (last : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j168 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j168 j192 (wz last) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (stoRA L sp_ gp TP x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_LATCH) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.

Lemma glue_latch : forall (T : TSet) (Σc : rts RT) (k : Z) (last : Z) (X : deflate_state),
  0 <= last <= 1 ->
  (last = 0 -> SKS' T Σc k STA_HEAD X) ->
  (last = 1 -> KBRK T Σc k 0 X) ->
  KLAT T Σc k last X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros T Σc k last X RL KH KB. unfold KLAT. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'.
  pose proof (stoA_latch (ALLOC := ALLOC) L flush used0 rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    ltac:(lia) LOS SPH m X last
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
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= (2 * wsG) ->
  (sb_broke X flush (mbG wsG lbG) = true -> KBRK T Σc k 1 X) ->
  (sb_broke X flush (mbG wsG lbG) = false -> KTSB1 T Σc k X) ->
  SKS' T Σc k STA_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros T Σc k X RBV RAO RAI RBS RSTR KB KT. unfold SKS. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'.
  set (Q := fun ms : machine_state =>
      (sb_broke X flush (mbG wsG lbG) = true /\ exists (m' : mem) (F' : bvmap 5 word) (fc' : fcsr0) (j168' j192' j200' : word) (zq1 zq2 zq3 : list byte) (zqv : word)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 : word),
          ms = MS (stoRA L sp_ gp TP y1 y5 y6 y7 (wz 1) y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz flush) y21 y24 y28 y29 y30 y31) F' (wz STA_BRK) fc' None m' (seg_rom asegs)
          /\ WINVS L wsG hsG lbG flush used0 rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m X m' j168' j192' j200' zq1 zq2 zq3 zqv)
      \/ (sb_broke X flush (mbG wsG lbG) = false /\ exists (m' : mem) (F' : bvmap 5 word) (fc' : fcsr0) (j168' j192' j200' : word) (zq1 zq2 zq3 : list byte) (zqv : word)
              (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
          ms = MS (mkR (wz STA_TSB1_RA) (wz (sp_ + -320)) gp TP y5 y6 y7 (wz (sb_lastv X flush)) (wz (dl_As L + 96)) (wz (dl_As L)) (wz 0) (wz 0) (wz (sb_lastv X flush))
                       y14 y15 y16 y17 (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
                       (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31)
                  F' (wz ZA_TR_STORED_BLOCK_G) fc' None m' (seg_rom asegs)
          /\ WINVS L wsG hsG lbG flush used0 rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m X m' j168' j192' j200' zq1 zq2 zq3 zqv)).
  pose proof (stoA_head (ALLOC := ALLOC) RT AF Σc L flush used0 rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 ltac:(lia) LOS SPH LAY BEL LV HFL m X Q RBV RAO RAI RBS ltac:(clear - RSTR GRw; lia) AM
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
  BINV (4 * lbG) X -> ds_pending (tr_stored_block X None 0 (sb_lastv X flush)) <= 4 * lbG ->
  (forall Σ', KEA T Σ' (k + 0) (tr_stored_block X None 0 (sb_lastv X flush)) (sb_len X) (ds_strstart X - ds_block_start X) (ds_block_start X) (ds_strstart X) (sb_lastv X flush)) ->
  KTSB1 T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros T Σc k X BI RP1 HK. unfold KTSB1. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (sb_lastv_range X flush) as Rlv.
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  apply (TSB Σc PMc (wz STA_TSB1_RA) (wz (sp_ + -320)) gp TP y5 y6 y7 (wz (sb_lastv X flush)) (wz (dl_As L + 96)) (wz (dl_As L)) (wz 0) (wz 0) (wz (sb_lastv X flush))
             y14 y15 y16 y17 (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
             (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L wsG hsG lbG X None 0 (sb_lastv X flush) lo FDO MST eq_refl eq_refl).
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
    rewrite EU in RA, PRESc. unfold STA_TSB1_RA in Hc2'. rewrite (ret_pc_even 0x8e2ac) in Hc2' by lia.
    pose proof (sb_keep X None 0 (sb_lastv X flush)) as KK. cbv zeta in KK. destruct KK as (K1s & _).
    pose proof ENV as [_ _ _ _ TOP _ _ _ HOME _ _ _]. unfold USTACK_TOP in TOP.
    assert (ZS1 : rw_cells asegs m1 (dl_S L) (zs_call_cells haG L (ds_strm (tr_stored_block X None 0 (sb_lastv X
      flush))) zp1 zp2 zp3 zresv)).
    { rewrite K1s. apply (rw_cells_agree asegs m m1 _ _ ZS).
      apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) x /\ outside [(lo, sp_ + -320); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] x) m m1);
        [intros a [Ha Ho]; exact (PRESc a Ha Ho)| lia| |].
      - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
      - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
        pose proof (lag_Ss _ _ _ _ _ LAY) as Q1. pose proof (lag_Sb _ _ _ _ _ LAY) as Q2. unfold apart in Q1, Q2.
        split; [home_ac| cbn [outside]; lia]. }
    pose proof (SINVS_call (ALLOC := ALLOC) RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11 me LOS SPH LAY BEL IO INO ONO Σc Σ' k 0 X _ m m1
                  _ _ _ _ _ _ _ _ _ _ _ _ SINV RA SAME' PRESc
                  ltac:(intros x Hx; unfold slow_W in Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _);
                        refine (conj _ (conj H3 (conj H7 I))); clear - GRw GRh GRl GRwa GRha GRla H1; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx LO' Bs Bb BS; repeat split; lia)
                  ltac:(intros x Hx; cbn [outside]; pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0; pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos; pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob;
                        unfold apart in SEPos, SEPob; clear - GRw GRh GRl GRwa GRha GRla Hx NO0 LO' SEPos SEPob; repeat split; lia)
                  ST1 ZS1 ltac:(rewrite K1s; reflexivity)) as SINV1.
    unfold KEA in HK.
    exact (HK Σ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m1 _ _ _ _ _ _ _ c2 SINV1 Hc2').
Qed.
End TR.
Arguments KBRK : clear implicits. Arguments KBRK {ALLOC}.
Arguments KTSB1 : clear implicits. Arguments KTSB1 {ALLOC}.
Arguments KEA : clear implicits. Arguments KEA {ALLOC}.
Arguments KDISP : clear implicits. Arguments KDISP {ALLOC}.
Arguments KRDO : clear implicits. Arguments KRDO {ALLOC}.
Arguments KLAT : clear implicits. Arguments KLAT {ALLOC}.
