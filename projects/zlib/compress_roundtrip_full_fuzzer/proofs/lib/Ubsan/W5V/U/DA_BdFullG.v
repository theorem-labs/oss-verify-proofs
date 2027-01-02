(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                   (u5/gfix33): mmap-port's 1.4 draft          (                 ) with 4 more 1.4 cures: the A-tail
   munch at 5968 (1.3.1: 5952), the D group's 5 hidden lists, the lookahead test reached by shape, and bd_tailG's entry
           reached by pc in the lookahead = 0 arm (the 1.3.1 count of 5 ran through the call). *)
(** * W5V.U.DA_BdFullG - the U twin (UBSan round-trip image RtImageU) of plain live                    (md5 of record in the unit table),
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D6.DA_BdFullG — geometry unit (mmap-port's template r2) of live ZL2D6.DA_BdFull (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live DA_BdFull unchanged. *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/DA_BdFull.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(*              D3 port (                     ) of live GzDA/DA_BdFull.v md5                                  onto rt292 *)
(** * GzDA.DA_BdFull: Z_FULL_FLUSH's part of deflate()'s block_done arm,         to         (row 2)

    After the empty stored block: CLEAR_HASH (head[hash_size - 1] = NIL, then memset at         of the other
    hash_size - 1 entries) and, if lookahead == 0, strstart = block_start = insert = 0
    ([DA_Model.bd_reset]); then [DA_BdTail.bd_tail].  The head cells as t1-uncompress's [GzW.DReset] does them
    for lm_init's CLEAR_HASH. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
(* port delta (rt292): [head_cleared] from W5P's own Z_dinit_kit (gzio took it from GzW.DReset) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_kitG3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DA_BdTailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac lens_chG LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; unfold clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_fill_nat, ?arr_len_set;
  first [assumption | match goal with |- ?g => fail 1 "LENSGOAL" g end].

(** The head's last index as the code forms it ([slli 32; srli 31] of [hash_size - 1]); mmap-port's
    Zg_dresetGG.shl32_shr31, restated here under its own name. *)
Lemma bdf_shl32_shr31 : forall x, 0 <= x < 2 ^ 31 ->
  Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 31 = 2 * x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia.
  rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; change (2 ^ 64) with 18446744073709551616;
                          change (2 ^ 31) with 2147483648 in Hx; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
  replace (x * 4294967296) with ((2 * x) * 2147483648) by lia. apply Z.div_mul. lia.
Qed.

Lemma bdf_head_cleared : forall m A (a : arr) HS, 1 <= HS ->
  rw_cells usegs m A [CB (Z.to_nat (2 * HS - 2)) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat (2 * HS - 2)))] ->
  rw_cells usegs m (A + (2 * HS - 2)) [C2 (wz 0)] -> arr_len a = HS ->
  u16arr usegs m A (av16 (arr_fill (arr_set a (HS - 1) DeflateState.NIL) 0 (HS - 1) 0) HS).
Proof.
  intros m A a HS HHS H1 H2 LEN. apply u8arr_of_rw_cells in H1. apply W5V.U.Z_dinit_kit.c2_u8arr in H2.
  unfold u16arr. rewrite (W5V.U.Z_dinit_kit.av16_zero _ HS) by (first [lia | intros i Hi; apply RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat (Z_to_bv 8 0) (Z.to_nat (2 * HS))) with (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat (2 * HS - 2)) ++ le2 (wz 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length.
    replace (A + Z.of_nat (Z.to_nat (2 * HS - 2))) with (A + (2 * HS - 2)) by lia. exact H2.
  - change (le2 (wz 0)) with (repeat (Z_to_bv 8 0) 2). change (Z_to_bv 8 (0 mod 256)) with (Z_to_bv 8 0). rewrite <- repeat_app.
    replace (Z.to_nat (2 * HS)) with (Z.to_nat (2 * HS - 2) + 2)%nat by lia. reflexivity.
Qed.

Section BDFULL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma bd_fullG : forall (Q : machine_state -> Prop) (Y : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m : mem),
  DINVG L WS HS LB rest0 lo r me Y m -> 0 <= ds_lookahead Y < 2^31 -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  fp_ok (bd_reset (clear_hash Y)) -> ds_lit_bufsize (bd_reset (clear_hash Y)) = LB ->
  Box (length (cs_out_rev (ds_strm (flush_pending (bd_reset (clear_hash Y))))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (flush_pending (bd_reset (clear_hash Y)))) < 2^31 ->
  (cs_avail_out (ds_strm (flush_pending (bd_reset (clear_hash Y)))) = 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending (bd_reset (clear_hash Y))) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending (bd_reset (clear_hash Y)))) <> 0 ->
   DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (flush_pending (bd_reset (clear_hash Y)))) ->
  evt usegs Q (MS (deflR3 L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xf6c)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros DI RLA RAO FPOK LBS ROOMF RAOF KB0 KB1.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  (* D6 G: DOUT stays folded (the store at the symbolic head index cannot be proved apart from it by the step
     tactic); it is carried across by [dout_munch] over MUf at the end *)
  destruct DR as [ZS ST]. open_zs ZS. pose proof (outv_length rest0 (ds_strm Y) (unbox _ ROOM)) as OL.
  pose proof (lgo_h _ _ _ _ LAY) as BKh. unfold blk_ok in BKh.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR3. unfold defl_frame in FR. unfold defl_WG in MU.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD.
  unfold dheadG, u16arr in Ghead.
  pose proof (av16_zlength (ds_head Y) (ds_hash_size Y) ltac:(lia)) as LH.
  destruct (u8arr_split3 _ (dl_Ah L) _ (Z.to_nat (2 * ds_hash_size Y - 2)) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
  replace (dl_Ah L + Z.of_nat (Z.to_nat (2 * ds_hash_size Y - 2))) with (dl_Ah L + (2 * ds_hash_size Y - 2)) in H2 by lia.
  apply rw_cells_of_u8arr in H1. rewrite length_firstn, Nat.min_l in H1 by lia.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 2 * HS)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  (* CLEAR_HASH at the hash size: head[hash_size - 1] = NIL at the address the code forms ([slli 32; srli 31]),
     mmap-port's Zg_dresetGG pattern *)
  do 6 zs.
  rewrite ?(bdf_shl32_shr31 (ds_hash_size Y + -1)) by lia.
  replace (dl_Ah L + 2 * (ds_hash_size Y + -1)) with (dl_Ah L + (2 * ds_hash_size Y - 2)) by lia.
  pose proof (lgo_sh _ _ _ _ LAY) as SEPsh. unfold apart in SEPsh.
  remember (dl_Ah L + (2 * ds_hash_size Y - 2)) as AH eqn:EAH in *.
  zs; try gdecide_false.
  subst AH.
  zs. zs.
  uwalk (symaddr (Symbols.Ubsan.s_deflate + 0xfb0)%Z) (symaddr (Symbols.Ubsan.s_deflate + 0x1224)%Z).
  remember (dl_Ah L + (2 * ds_hash_size Y - 2)) as AH eqn:EAH in *.
  zs. subst AH.
  uwalk (symaddr Symbols.Ubsan.s_memset) (symaddr (Symbols.Ubsan.s_deflate + 0x1224)%Z).
  replace (2 * (ds_hash_size Y + -1)) with (2 * ds_hash_size Y - 2) by lia.
  assert (DZS : dl_Ah L + (2 * ds_hash_size Y - 2) <= dl_S L) by lia.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply memset_callZ with (D := dl_Ah L) (C := 0) (N := 2 * ds_hash_size Y - 2); [exact H1| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
  rename POST into HC1. clear SEPsh.
  assert (LA : ds_lookahead (clear_hash Y) = ds_lookahead Y) by reflexivity.
  assert (ES : ds_strm (clear_hash Y) = ds_strm Y) by reflexivity.
  (*                  , 1.4: walk to the lookahead test by its shape, not by the 1.3.1 count *)
  repeat (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail | _ => zs end).
  if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  -
    assert (ER : bd_reset (clear_hash Y) = clear_hash Y).
    { unfold bd_reset. replace (ds_lookahead (clear_hash Y) =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite LA; lia). reflexivity. }
    rewrite ER in FPOK, LBS, ROOMF, RAOF, KB0, KB1.
    name_mem m2. tr_groupsG MUf WMf.
    assert (ST2 : DSTG m2 L (clear_hash Y)).
    { constructor; [do 5 eexists; unfold dsA_cells, clear_hash; dsred; close_cells GA| exact GB| exact GC
                   | do 5 eexists; unfold dsD_cells, clear_hash; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| | exact Gpend| lens_chG LENS| exact LAY1| exact GEO].
      unfold dheadG, clear_hash. dsred. apply bdf_head_cleared; [lia| exact HC1| exact H2| exact (lng_head _ LENS)]. }
    assert (DI2 : DINVG L WS HS LB rest0 lo r me (clear_hash Y) m2).
    { split; [split|].
      - rewrite ES. exists zp1, zp2, zp3, zresv. exact ZS.
      - exact ST2.
      - split; [exact SZ|].
        split; [rewrite ES; apply (dout_munch _ m m2 L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [rewrite ES; exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    pose proof (bd_tailG L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q (clear_hash Y)) as T. unfold deflR3 in T.
    eapply T; [exact DI2| rewrite ES; exact RAO| exact FPOK| exact LBS| exact ROOMF| exact RAOF| exact KB0| exact KB1].
  -
    assert (ER : bd_reset (clear_hash Y) = set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0).
    { unfold bd_reset. replace (ds_lookahead (clear_hash Y) =? 0) with true by (symmetry; apply Z.eqb_eq; rewrite LA; lia). reflexivity. }
    rewrite ER in FPOK, LBS, ROOMF, RAOF, KB0, KB1.
    (*                  , 1.4: walk to bd_tailG's entry         by pc (the 1.3.1 count of 5 ran through the call) *)
    repeat ((let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_deflate + 0xfd4)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail | _ => zs end)).
    name_mem m3. tr_groupsG MUf WMf.
    assert (ST3 : DSTG m3 L (set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0)).
    { constructor; [do 5 eexists; unfold dsA_cells, clear_hash; dsred; close_cells GA| exact GB| exact GC
                   | do 5 eexists; unfold dsD_cells, clear_hash; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| | exact Gpend| lens_chG LENS| exact LAY1| exact GEO].
      unfold dheadG, clear_hash. dsred. apply bdf_head_cleared; [lia| exact HC1| exact H2| exact (lng_head _ LENS)]. }
    assert (ESX : ds_strm (set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0) = ds_strm Y) by reflexivity.
    assert (SZ3 : dszG (set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0) WS HS LB) by exact SZ.
    assert (DI3 : DINVG L WS HS LB rest0 lo r me (set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0) m3).
    { split; [split|].
      - rewrite ESX. exists zp1, zp2, zp3, zresv. exact ZS.
      - exact ST3.
      - split; [exact SZ3|].
        split; [rewrite ESX; apply (dout_munch _ m m3 L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [rewrite ESX; exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    pose proof (bd_tailG L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q (set_insert (set_block_start (set_strstart (clear_hash Y) 0) 0) 0)) as T.
    unfold deflR3 in T.
    eapply T; [exact DI3| rewrite ESX; exact RAO| exact FPOK| exact LBS| exact ROOMF| exact RAOF| exact KB0| exact KB1].
Qed.
End BDFULL.
