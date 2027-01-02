(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_fast_fbBG — U G copy of                     at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)

(* gp-strip (                  ): live W5V/U/Zg_fast_fbB.v md5                                 , record proofs -> DEV STUB (record-base) *)
(*                   (u5/gfix24): this text = the r11/r12 copy md5          with Lemma fast_fbBG replaced by its 1.4 proof
   (see the comment above the lemma); the helper lemmas above the Section are the r12 copy's. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zgs_fbA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_gpureG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceGE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma lx63lo : forall x, 0 <= x < 2^63 -> Z.lxor x (2^63) = x + 2^63.
Proof.
  intros x H. symmetry. apply Z.add_nocarry_lxor.
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec n 63) as [->|NE].
  - rewrite (Z.pow2_bits_eqb 63 63) by lia. rewrite Z.eqb_refl. rewrite (proj2 (Z.testbit_false x 63 ltac:(lia))). reflexivity. rewrite Z.div_small by lia. reflexivity.
  - rewrite (Z.pow2_bits_eqb 63 n) by lia. destruct (63 =? n) eqn:E; [apply Z.eqb_eq in E; lia|]. now rewrite Bool.andb_false_r.
Qed.
Lemma lx63hi : forall x, 2^63 <= x < 2^64 -> Z.lxor x (2^63) = x - 2^63.
Proof.
  intros x H. assert (Z.lxor (x - 2^63) (2^63) = x).
  { rewrite <- (Z.add_nocarry_lxor (x-2^63) (2^63)); [lia|].
    apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec n 63) as [->|NE].
    - rewrite (Z.pow2_bits_eqb 63 63) by lia. rewrite Z.eqb_refl. rewrite (proj2 (Z.testbit_false (x-2^63) 63 ltac:(lia))). reflexivity. rewrite Z.div_small by lia. reflexivity.
    - rewrite (Z.pow2_bits_eqb 63 n) by lia. destruct (63 =? n) eqn:E; [apply Z.eqb_eq in E; lia|]. now rewrite Bool.andb_false_r. }
  rewrite <- H0. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. lia.
Qed.
Lemma ks_eq : forall bs ss, -2^62 <= bs < 2^62 -> 0 <= ss < 2^62 ->
  Z.b2z (2^63 <? Z.lxor (bs mod 2^64) (2^63)) = Z.b2z (Z.lxor ((ss - bs mod 2^64) mod 2^64) (2^63) <? Z.lxor ss (2^63)).
Proof.
  intros bs ss Hb Hs. rewrite (lx63lo ss) by lia.
  destruct (Z.lt_trichotomy bs 0) as [N|[Z0|P]].
  - assert (bs mod 2^64 = bs + 2^64) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
    rewrite H. rewrite (lx63hi (bs + 2^64)) by lia.
    assert ((ss - (bs + 2^64)) mod 2^64 = ss - bs) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
    rewrite H0. rewrite (lx63lo (ss - bs)) by lia.
    assert (2^63 <? bs + 2^64 - 2^63 = false) by (apply Z.ltb_ge; lia). rewrite H1.
    assert (ss - bs + 2^63 <? ss + 2^63 = false) by (apply Z.ltb_ge; lia). rewrite H2. reflexivity.
  - subst. rewrite Z.mod_0_l by lia. rewrite (lx63lo 0) by lia.
    rewrite Z.sub_0_r, Z.mod_small by lia.
    assert (2^63 <? 0 + 2^63 = false) by (apply Z.ltb_ge; lia). rewrite H.
    rewrite (lx63lo ss) by lia. rewrite Z.ltb_irrefl. reflexivity.
  - rewrite (Z.mod_small bs) by lia. rewrite (lx63lo bs) by lia.
    assert (E1 : (ss - bs) mod 2^64 = if ss - bs <? 0 then ss - bs + 2^64 else ss - bs).
    { destruct (Z.ltb_spec (ss - bs) 0).
      - symmetry; apply Z.mod_unique_pos with (q := -1); lia.
      - rewrite Z.mod_small by lia. reflexivity. }
    assert (E2 : Z.lxor ((ss - bs) mod 2^64) (2^63) = ss - bs + 2^63).
    { rewrite E1. destruct (Z.ltb_spec (ss - bs) 0).
      - rewrite lx63hi by lia. lia.
      - rewrite lx63lo by lia. reflexivity. }
    rewrite E2.
    assert (2^63 <? bs + 2^63 = true) by (apply Z.ltb_lt; lia). rewrite H.
    assert (ss - bs + 2^63 <? ss + 2^63 = true) by (apply Z.ltb_lt; lia). rewrite H0. reflexivity.
Qed.

Lemma ks_pos : forall bs ss, 0 <= bs <= ss -> ss < 2^62 ->
  Z.b2z (2^63 <? Z.lxor bs (2^63)) = Z.b2z (Z.lxor (ss - bs) (2^63) <? Z.lxor ss (2^63)).
Proof.
  intros bs ss H Hs. rewrite (lx63lo ss) by lia. rewrite (lx63lo bs) by lia. rewrite (lx63lo (ss - bs)) by lia.
  destruct (Z.eq_dec bs 0) as [->|NZ].
  - rewrite Z.sub_0_r. replace (2^63 <? 0 + 2^63) with false by (symmetry; apply Z.ltb_ge; lia). rewrite Z.ltb_irrefl. reflexivity.
  - replace (2^63 <? bs + 2^63) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (ss - bs + 2^63 <? ss + 2^63) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma land7_mod8 : forall x, x mod 8 = 0 -> Z.land x 7 = 0.
Proof. intros x H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact H. Qed.

Lemma xg_fbBG : forall a b, 0 < a -> 0 < b -> Z.lxor (Z.b2z (0 <? a)) (Z.b2z (b <? 1)) = 1.
Proof. intros a b Ha Hb. rewrite (proj2 (Z.ltb_lt 0 a) Ha). assert (b <? 1 = false) by (apply Z.ltb_ge; lia). rewrite H. reflexivity. Qed.

Section SITE.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtEG.
Hypothesis HTFB : tr_flush_bits_stmtG.

(*                   (u5/gfix24): the a0..a3 goals of the tr_flush_block call at 1.4 (the 1.4 base's solvers, at the G names). *)
Ltac gfb_regB X :=
  first [ reflexivity
        | match goal with E : ds_block_start X < 0 -> fb_buf X = None, N : ds_block_start X < 0 |- _ => rewrite (E N); reflexivity end
        | match goal with E : 0 <= ds_block_start X -> fb_buf X = Some (ds_block_start X), P : 0 <= ds_block_start X |- _ =>
            rewrite (E P); fold (wrap32 (ds_block_start X)); rewrite wrap32_id by lia; reflexivity end
        | (apply Z_to_bv_eqm; unfold fb_len, wrap64; change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones by lia;
           change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia) ].

(*                   (u5/gfix24): the site at 1.4 (        = Z_FAST_FBB). The two pre-call walks (block_start < 0 / >= 0,
   up to tr_flush_block) are the 1.4 base W5V/U/Zg_fast_fbB.v (md5                                 ) walks; the G calls
   (tr_flush_block_stmtEG, flush_pending_specG) and the post-call proof are       's 1.4 Zg_fast_fbCG (u5/gfix23) at
   last = 1: at 1.4 FLUSH_BLOCK(s, 1) calls flush_pending as fbC does (1.3.1 inlined it, the r12 copy's carve_frame 48). *)
Lemma fast_fbBG : forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m : mem),
  FINVG L WS HS LB flush rest0 lo r fj me X m ->
  flush_ok X 1 -> fb_entry X 1 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 1))) <= length rest0)%nat ->
  FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_FINB (flush_block_only X 1) ->
  evt usegs Q (MS (fastR L flush r x1 x5 x6 x7 (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x618)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros Q X x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m FINV FOK FBE RAO ROOM HK.
  pose proof CTX as CTX0.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  apply box in SP16.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 1); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  destruct FINV as (DR & DSZ & DOUT & _ & FR & STK & MU & WM & MI).
  destruct DSZ as (WSX & HSX & LBX).
  pose proof (conj WSX (conj HSX LBX)) as DSZ0.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DSTG ST. open_A GA. lay_openG LAY.
  pose proof BEL as BELc. below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). rewrite WSX in Rgw.
  assert (HW : WS <= 32768) by lia.
  destruct (fbo_buf_okG X 1 WS FOK WSX HW) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fboG X 1 LB FOK LBX) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  rewrite Z.mul_comm in BI, BI9, PB10, RPOL.
  unfold fastR. unfold fast_frame in FR.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  unfold Z_FAST_FBB.
  zs. zs.
  if_cases KB; zify_cond KB.
  - (* block_start < 0 : buf = NULL, the window pointer is 0 (the 1.4 base's walk) *)
    assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    do 5 zs.
    if_cases K1.
    + exfalso. zify_cond K1. change 9223372036854775808 with (2^63) in K1. rewrite ?zb_lxor_sign in K1 by lia. apply K1.
      assert (E1 : (2 ^ 63 <? (ds_block_start X mod 18446744073709551616 + 2 ^ 63) mod 2 ^ 64) = false) by (apply Z.ltb_nlt; lia).
      assert (E2 : (((ds_strstart X - ds_block_start X mod 18446744073709551616) mod 18446744073709551616 + 2 ^ 63) mod 2 ^ 64 <? (ds_strstart X + 2 ^ 63) mod 2 ^ 64) = false) by (apply Z.ltb_nlt; lia).
      rewrite E1, E2. reflexivity.
    + repeat ((let symaddr_p1 := constr:(symaddr Symbols.Ubsan.s__tr_flush_block) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail | _ => zs end)).

      assert (RL : relro_clean m) by (apply (slow_relroG L WS HS LB inp rest0 lo r me CTX0); exact MU).
      assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      unfold dout in DOUT. unfold slow_WG in MU.

      call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 1 lo).
      1:{ exact DR0. } 1:{ exact DSZ0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
      1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
      1:{ rewrite ESP. unfold dlay_belowG in BELc. destruct BELc as (B1 & B2 & B3 & B4 & B5 & B6 & B7). unfold dlay_belowG. repeat split; lia. } 1:{ exact BI. } 1:{ exact FBS. } 1:{ exact FBE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
      1:{ gfb_regB X. } 1:{ gfb_regB X. } 1:{ gfb_regB X. } 1:{ gfb_regB X. }
      name_mem mA. rewrite ESP in PC.
      pose proof (fbo_eq X 1) as EFB.
      destruct (tfb_keep X 1) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 1) as ES.
      unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
      remember (fbo1 X 1) as X1 eqn:EX1.
      assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
      assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
      assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
      clear DOUT OL.
      first [ match goal with H : DREPG _ _ _ |- _ => unfold DREPG in H; destruct H as [ZS ST] end
            | match goal with H : dzs _ _ _ |- _ => rename H into ZS end; match goal with H : DSTG _ _ _ |- _ => rename H into ST end ].
      rename POST into DSZ1. open_zs ZS.
      destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1].
      open_A GA.
      repeat change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in *. repeat rewrite <- EX1 in *.
      pose proof DSZ1 as DSZc. destruct DSZc as (W1 & H1 & L1).
      pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.

      do 4 zs. name_mem mB.
      tr_groupsG MUf WMf.
      remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
      assert (DSZ2 : dszG X2 WS HS LB) by (rewrite EX2; exact DSZ1).
      assert (ST2 : DSTG mB L X2).
      { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS1 | exact LAY1 | exact GEO1]. }
      clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.

      repeat ((let symaddr_p2 := constr:(symaddr Symbols.Ubsan.s_flush_pending) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p2) _ _ _ _) => fail | _ => zs end)).
      assert (EFP : flush_block_only X 1 = flush_pending X2) by (rewrite EX2, EX1; reflexivity).
      call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
      1:{ rewrite EX2. split; [do 4 eexists; exact ZS| rewrite <- EX2; exact ST2]. }
      1:{ exact DSZ2. }
      1:{ unfold dout. rewrite EX2. unfold outv in *. eassumption. }
      1:{ eassumption. }
      1:{ rewrite ESP. eassumption. }
      1:{ rewrite ESP. lia. }
      1:{ rewrite ESP. unfold dlay_belowG in BELc. destruct BELc as (B1 & B2 & B3 & B4 & B5 & B6 & B7). unfold dlay_belowG. repeat split; lia. }
      1:{ exact IO. }
      1:{ pose proof DSZ2 as (_ & _ & LBq). unfold fp_ok. cbv zeta. rewrite LBq. split; [rewrite Z.mul_comm; exact BI9| repeat split; lia]. }
      1:{ rewrite EX2. exact RAO1. }
      1:{ rewrite <- EFP. exact (unbox _ ROOM). }
      1:{ reflexivity. }
      name_mem mC. rewrite ESP in PC.
      pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] mC) as MUf.
      pose proof (wmono_refl usegs mC) as WMf.
      tr_groupsG MUf WMf.
      assert (SI : FINVG L WS HS LB flush rest0 lo r fj me (flush_block_only X 1) mC).
      { rewrite EFP. split; [eassumption|split; [eassumption|split; [eassumption|split; [rewrite <- EFP; exact ROOM|]]]].
        split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
      eapply HK. exact SI.
  - (* block_start >= 0 (the 1.4 base's walk: three checks K2 / K3 / K4) *)
    assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    do 4 zs.
    if_cases K2.
    + zify_cond K2. exfalso.
      assert (LN : 0 <= Z.land (ds_block_start X) 4294967295) by (apply Z.land_nonneg; right; lia).
      assert (E32 : Z.land (ds_block_start X) 4294967295 = ds_block_start X mod 4294967296) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; reflexivity).
      assert (LU : Z.land (ds_block_start X) 4294967295 <= 4294967295) by (rewrite E32; pose proof (Z.mod_pos_bound (ds_block_start X) 4294967296 ltac:(lia)); lia).
      match goal with H : (((_ + _) mod _) < _)%Z |- _ => rewrite Z.mod_small in H by lia; lia end.
    + do 4 zs.
      if_cases K3.
      * zify_cond K3. exfalso.
        assert (LN3 : 0 <= Z.land (ds_block_start X) 4294967295) by (apply Z.land_nonneg; right; lia).
        assert (E32' : Z.land (ds_block_start X) 4294967295 = ds_block_start X mod 4294967296) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; reflexivity).
        assert (LU3 : Z.land (ds_block_start X) 4294967295 <= 4294967295) by (rewrite E32'; pose proof (Z.mod_pos_bound (ds_block_start X) 4294967296 ltac:(lia)); lia).
        assert (B1 : (0 <? dl_Aw L) = true) by (apply Z.ltb_lt; lia).
        assert (B2 : ((dl_Aw L + Z.land (ds_block_start X) 4294967295) mod 18446744073709551616 <? 1) = false) by (apply Z.ltb_nlt; rewrite Z.mod_small by lia; lia).
        rewrite B1, B2 in K3. vm_compute in K3. discriminate K3.
      * do 4 zs.
        if_cases K4.
        -- repeat ((let symaddr_p3 := constr:(symaddr Symbols.Ubsan.s__tr_flush_block) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p3) _ _ _ _) => fail | _ => zs end)).

          assert (RL : relro_clean m) by (apply (slow_relroG L WS HS LB inp rest0 lo r me CTX0); exact MU).
          assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
          clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
          unfold dout in DOUT. unfold slow_WG in MU.

          call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 1 lo).
          1:{ exact DR0. } 1:{ exact DSZ0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
          1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
          1:{ rewrite ESP. unfold dlay_belowG in BELc. destruct BELc as (B1 & B2 & B3 & B4 & B5 & B6 & B7). unfold dlay_belowG. repeat split; lia. } 1:{ exact BI. } 1:{ exact FBS. } 1:{ exact FBE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
          1:{ gfb_regB X. } 1:{ gfb_regB X. } 1:{ gfb_regB X. } 1:{ gfb_regB X. }
          name_mem mA. rewrite ESP in PC.
          pose proof (fbo_eq X 1) as EFB.
          destruct (tfb_keep X 1) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 1) as ES.
          unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
          remember (fbo1 X 1) as X1 eqn:EX1.
          assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
          assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
          assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
          clear DOUT OL.
          first [ match goal with H : DREPG _ _ _ |- _ => unfold DREPG in H; destruct H as [ZS ST] end
                | match goal with H : dzs _ _ _ |- _ => rename H into ZS end; match goal with H : DSTG _ _ _ |- _ => rename H into ST end ].
          rename POST into DSZ1. open_zs ZS.
          destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1].
          open_A GA.
          repeat change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in *. repeat rewrite <- EX1 in *.
          pose proof DSZ1 as DSZc. destruct DSZc as (W1 & H1 & L1).
          pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.

          do 4 zs. name_mem mB.
          tr_groupsG MUf WMf.
          remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
          assert (DSZ2 : dszG X2 WS HS LB) by (rewrite EX2; exact DSZ1).
          assert (ST2 : DSTG mB L X2).
          { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                         | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS1 | exact LAY1 | exact GEO1]. }
          clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.

          repeat ((let symaddr_p4 := constr:(symaddr Symbols.Ubsan.s_flush_pending) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p4) _ _ _ _) => fail | _ => zs end)).
          assert (EFP : flush_block_only X 1 = flush_pending X2) by (rewrite EX2, EX1; reflexivity).
          call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
          1:{ rewrite EX2. split; [do 4 eexists; exact ZS| rewrite <- EX2; exact ST2]. }
          1:{ exact DSZ2. }
          1:{ unfold dout. rewrite EX2. unfold outv in *. eassumption. }
          1:{ eassumption. }
          1:{ rewrite ESP. eassumption. }
          1:{ rewrite ESP. lia. }
          1:{ rewrite ESP. unfold dlay_belowG in BELc. destruct BELc as (B1 & B2 & B3 & B4 & B5 & B6 & B7). unfold dlay_belowG. repeat split; lia. }
          1:{ exact IO. }
          1:{ pose proof DSZ2 as (_ & _ & LBq). unfold fp_ok. cbv zeta. rewrite LBq. split; [rewrite Z.mul_comm; exact BI9| repeat split; lia]. }
          1:{ rewrite EX2. exact RAO1. }
          1:{ rewrite <- EFP. exact (unbox _ ROOM). }
          1:{ reflexivity. }
          name_mem mC. rewrite ESP in PC.
          pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] mC) as MUf.
          pose proof (wmono_refl usegs mC) as WMf.
          tr_groupsG MUf WMf.
          assert (SI : FINVG L WS HS LB flush rest0 lo r fj me (flush_block_only X 1) mC).
          { rewrite EFP. split; [eassumption|split; [eassumption|split; [eassumption|split; [rewrite <- EFP; exact ROOM|]]]].
            split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
          eapply HK. exact SI.
        -- exfalso. zify_cond K4. change 9223372036854775808 with (2^63) in *. rewrite ?zb_lxor_sign in * by lia.
           rewrite ?Z.mod_small in K4 by lia.
           destruct (2 ^ 63 <? ds_block_start X + 2 ^ 63) eqn:E1; destruct (ds_strstart X - ds_block_start X + 2 ^ 63 <? ds_strstart X + 2 ^ 63) eqn:E2;
           rewrite ?E1, ?E2 in K4; vm_compute in K4; try discriminate K4; lia.
Qed.
End SITE.
