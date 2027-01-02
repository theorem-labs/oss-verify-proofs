(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_fast_fbCG — U G copy of                     at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)

(* gp-strip (                  ): live W5V/U/Zg_fast_fbC.v md5                                 , record proofs -> DEV STUB (record-base) *)
(*                   (u5/gfix23): this text = the r11/r12 copy md5          with the site at 1.4 (        = Z_FAST_FBC) and
   both pre-call walks (block_start < 0 / >= 0, up to tr_flush_block) re-walked from the 1.4 base W5V/U/Zg_fast_fbC.v
   md5                                 ; the G calls (tr_flush_block_stmtEG, flush_pending_specG) and the post-call
   proof are the r12 copy's. *)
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

Lemma gfb_land63 : forall x, 0 <= x < 2^63 -> Z.land x (2^63) = 0.
Proof.
  intros x Hx. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 63 i) as [<-|Hne]; [|now rewrite andb_false_r].
  assert (Z.testbit x 63 = false) as ->; [|reflexivity].
  destruct (Z.eq_dec x 0) as [->|Hx0]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|]. apply Z.log2_lt_pow2; lia.
Qed.
Lemma gfb_lx_lt : forall x, 0 <= x < 2^63 -> Z.lxor x (2^63) = x + 2^63.
Proof. intros x Hx. rewrite <- Z.add_nocarry_lxor by (apply gfb_land63; lia). reflexivity. Qed.
Lemma gfb_lx_ge : forall x, 2^63 <= x < 2^64 -> Z.lxor x (2^63) = x - 2^63.
Proof.
  intros x Hx. replace x with (Z.lxor (x - 2^63) (2^63)) at 1.
  - rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
  - rewrite gfb_lx_lt by lia. lia.
Qed.

Ltac gfb_brF := match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false by (vm_compute; reflexivity) end; cbv iota.
Ltac gfb_brT := match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true by (vm_compute; reflexivity) end; cbv iota.

Ltac gfb_brT2 := match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true by (destruct (0 <? ds_block_start _); vm_compute; reflexivity) end; cbv iota.

(*        gfix23: the a0..a3 goals of the tr_flush_block call at 1.4 (the 1.4 base's solvers, at the G names). *)
Ltac gfb_regC X :=
  first [ reflexivity
        | match goal with E : ds_block_start X < 0 -> fb_buf X = None, N : ds_block_start X < 0 |- _ => rewrite (E N); reflexivity end
        | (unfold fb_buf; destruct (Z.leb 0 (ds_block_start X)) eqn:Eb;
           [ apply Z.leb_le in Eb; cbv iota beta; rewrite (wrap32_id (ds_block_start X) ltac:(lia)), (land32 (ds_block_start X) ltac:(lia)); reflexivity
           | apply Z.leb_gt in Eb; exfalso; lia ])
        | (apply Z_to_bv_eqm; unfold fb_len; rewrite wrap64_mod, Z.mod_mod;
           replace (ds_strstart X mod 4294967296) with (ds_strstart X) by (symmetry; apply Z.mod_small; lia); lia)
        | (apply Z_to_bv_eqm; unfold fb_len; rewrite wrap64_mod, Z.mod_mod; lia) ].

Section SITE.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtEG.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma fast_fbCG : forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m : mem),
  FINVG L WS HS LB flush rest0 lo r fj me X m ->
  flush_ok X 0 -> fb_entry X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_FINC (flush_block_only X 0) ->
  evt usegs Q (MS (fastR L flush r x1 x5 x6 x7 (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x65c)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros Q X x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m FINV FOK FBE RAO ROOM HK.
  pose proof CTX as CTX0.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  apply box in SP16.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 0); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  destruct FINV as (DR & DSZ & DOUT & _ & FR & STK & MU & WM & MI).
  destruct DSZ as (WSX & HSX & LBX).
  pose proof (conj WSX (conj HSX LBX)) as DSZ0.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DSTG ST. open_A GA. lay_openG LAY.
  pose proof BEL as BELc. below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). rewrite WSX in Rgw.
  assert (HW : WS <= 32768) by lia.
  destruct (fbo_buf_okG X 0 WS FOK WSX HW) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fboG X 0 LB FOK LBX) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  rewrite Z.mul_comm in BI, BI9, PB10, RPOL.
  unfold fastR. unfold fast_frame in FR.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  unfold Z_FAST_FBC.
  (*        gfix23: the 1.4 base's prelude facts (flip63 / subwrap from Zgs_fbA, slk_xor63 from Z_slow_kit). *)
  assert (RBSn : -9223372036854775808 <= ds_block_start X < 9223372036854775808) by (pose proof RBS as R; change (2^63) with 9223372036854775808 in R; lia).
  assert (Fs : ds_strstart X mod 4294967296 = ds_strstart X) by (apply Z.mod_small; lia).
  assert (F1 : Z.lxor (ds_block_start X mod 18446744073709551616) 9223372036854775808 = ds_block_start X + 9223372036854775808)
    by (apply flip63; lia).
  assert (F3 : Z.lxor (ds_strstart X - ds_block_start X) 9223372036854775808 = ds_strstart X - ds_block_start X + 9223372036854775808)
    by (apply slk_xor63; lia).
  assert (F2' : (ds_strstart X - ds_block_start X mod 18446744073709551616) mod 18446744073709551616
               = ds_strstart X - ds_block_start X).
  { pose proof (Z.div_mod (ds_block_start X) 18446744073709551616 ltac:(lia)) as DM.
    replace (ds_strstart X - ds_block_start X mod 18446744073709551616)
      with ((ds_strstart X - ds_block_start X) + (ds_block_start X / 18446744073709551616) * 18446744073709551616) by lia.
    rewrite (Z.mod_add (ds_strstart X - ds_block_start X) (ds_block_start X / 18446744073709551616) 18446744073709551616) by lia. apply Z.mod_small; lia. }
  assert (F4' : Z.lxor (ds_strstart X) 9223372036854775808 = ds_strstart X + 9223372036854775808)
    by (apply slk_xor63; lia).
  assert (AW : 0 < dl_Aw L /\ dl_Aw L + 4294967296 < 18446744073709551616) by lia.
  destruct AW as [AW1 AW2].
  zs. zstep.
  if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - assert (NEG : ds_block_start X < 0) by (first [lia | (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia)]).
    do 4 zs. zstep.
    if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    all: try (rewrite F1, F2', F4', F3 in K2).
    all: try (replace (9223372036854775808 <? ds_block_start X + 9223372036854775808) with false in K2 by (symmetry; apply Z.ltb_ge; lia)).
    all: try (replace (ds_strstart X - ds_block_start X + 9223372036854775808 <? ds_strstart X + 9223372036854775808) with false in K2 by (symmetry; apply Z.ltb_ge; lia)).
    all: try (exfalso; apply K2; reflexivity).
      repeat ((let symaddr_p1 := constr:(symaddr Symbols.Ubsan.s__tr_flush_block) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail | _ => zs end)).

      assert (RL : relro_clean m) by (apply (slow_relroG L WS HS LB inp rest0 lo r me CTX0); exact MU).
      assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      unfold dout in DOUT. unfold slow_WG in MU.

      call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 0 lo).
      1:{ exact DR0. } 1:{ exact DSZ0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
      1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
      1:{ rewrite ESP. unfold dlay_belowG in BELc. destruct BELc as (B1 & B2 & B3 & B4 & B5 & B6 & B7). unfold dlay_belowG. repeat split; lia. } 1:{ exact BI. } 1:{ exact FBS. } 1:{ exact FBE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
      1:{ gfb_regC X. } 1:{ gfb_regC X. } 1:{ gfb_regC X. } 1:{ gfb_regC X. }
      name_mem mA. rewrite ESP in PC.
      pose proof (fbo_eq X 0) as EFB.
      destruct (tfb_keep X 0) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 0) as ES.
      unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
      remember (fbo1 X 0) as X1 eqn:EX1.
      assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
      assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
      assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
      clear DOUT OL.
      first [ match goal with H : DREPG _ _ _ |- _ => unfold DREPG in H; destruct H as [ZS ST] end
            | match goal with H : dzs _ _ _ |- _ => rename H into ZS end; match goal with H : DSTG _ _ _ |- _ => rename H into ST end ].
      rename POST into DSZ1. open_zs ZS.
      destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1].
      open_A GA.
      repeat change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in *. repeat rewrite <- EX1 in *.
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
      assert (EFP : flush_block_only X 0 = flush_pending X2) by (rewrite EX2, EX1; reflexivity).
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
      assert (SI : FINVG L WS HS LB flush rest0 lo r fj me (flush_block_only X 0) mC).
      { rewrite EFP. split; [eassumption|split; [eassumption|split; [eassumption|split; [rewrite <- EFP; exact ROOM|]]]].
        split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
      eapply HK. exact SI.
  - assert (POS : 0 <= ds_block_start X) by (first [lia | (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia)]).
    (*        gfix23: the 1.4 walk of the block_start >= 0 arm (the base's three checks K5 / K6 / K7). *)
    do 3 zs. zstep.
    if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
    all: try (rewrite (land32 (ds_block_start X)) in K5 by lia).
    all: try (exfalso; lia).
    do 3 zs. zstep.
    if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
    all: try (rewrite (land32 (ds_block_start X)) in K6 by lia).
    all: try (exfalso; lia).
    all: try (replace (0 <? dl_Aw L) with true in K6 by (symmetry; apply Z.ltb_lt; lia)).
    all: try (replace ((dl_Aw L + ds_block_start X) mod 18446744073709551616 <? 1) with false in K6 by (symmetry; apply Z.ltb_ge; lia)).
    all: try (exfalso; cbn in K6; discriminate).
    do 3 zs. zstep.
    assert (C1 : (9223372036854775808 <? ds_block_start X + 9223372036854775808) = (0 <? ds_block_start X)).
    { destruct (Z.eq_dec (ds_block_start X) 0) as [Hz|Hz].
      - rewrite Hz. cbn. reflexivity.
      - rewrite (proj2 (Z.ltb_lt 0 (ds_block_start X)) ltac:(lia)). rewrite (proj2 (Z.ltb_lt 9223372036854775808 (ds_block_start X + 9223372036854775808)) ltac:(lia)). reflexivity. }
    assert (F5 : Z.lxor (ds_strstart X mod 4294967296 - ds_block_start X) 9223372036854775808 = ds_strstart X - ds_block_start X + 9223372036854775808)
      by (rewrite Fs; apply slk_xor63; lia).
    assert (F6 : Z.lxor (ds_block_start X) 9223372036854775808 = ds_block_start X + 9223372036854775808) by (apply slk_xor63; lia).
    assert (C2 : (ds_strstart X - ds_block_start X + 9223372036854775808 <? ds_strstart X + 9223372036854775808) = (0 <? ds_block_start X)).
    { destruct (Z.eq_dec (ds_block_start X) 0) as [Hz|Hz].
      - rewrite Hz. rewrite (proj2 (Z.ltb_ge (ds_strstart X - 0 + 9223372036854775808) (ds_strstart X + 9223372036854775808)) ltac:(lia)). cbn. reflexivity.
      - rewrite (proj2 (Z.ltb_lt 0 (ds_block_start X)) ltac:(lia)). rewrite (proj2 (Z.ltb_lt (ds_strstart X - ds_block_start X + 9223372036854775808) (ds_strstart X + 9223372036854775808)) ltac:(lia)). reflexivity. }
    if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
    all: try rewrite F2' in K7.
    all: try rewrite F6 in K7.
    all: try rewrite F3 in K7.
    all: try rewrite F4' in K7.
    all: try rewrite F5 in K7.
    all: try rewrite C1 in K7.
    all: try rewrite C2 in K7.
    all: try (exfalso; apply K7; reflexivity).
          repeat ((let symaddr_p3 := constr:(symaddr Symbols.Ubsan.s__tr_flush_block) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p3) _ _ _ _) => fail | _ => zs end)).

          assert (RL : relro_clean m) by (apply (slow_relroG L WS HS LB inp rest0 lo r me CTX0); exact MU).
          assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
          clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
          unfold dout in DOUT. unfold slow_WG in MU.

          call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 0 lo).
          1:{ exact DR0. } 1:{ exact DSZ0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
          1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
          1:{ rewrite ESP. unfold dlay_belowG in BELc. destruct BELc as (B1 & B2 & B3 & B4 & B5 & B6 & B7). unfold dlay_belowG. repeat split; lia. } 1:{ exact BI. } 1:{ exact FBS. } 1:{ exact FBE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
          1:{ gfb_regC X. } 1:{ gfb_regC X. } 1:{ gfb_regC X. } 1:{ gfb_regC X. }
          name_mem mA. rewrite ESP in PC.
          pose proof (fbo_eq X 0) as EFB.
          destruct (tfb_keep X 0) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 0) as ES.
          unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
          remember (fbo1 X 0) as X1 eqn:EX1.
          assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
          assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
          assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
          clear DOUT OL.
          first [ match goal with H : DREPG _ _ _ |- _ => unfold DREPG in H; destruct H as [ZS ST] end
                | match goal with H : dzs _ _ _ |- _ => rename H into ZS end; match goal with H : DSTG _ _ _ |- _ => rename H into ST end ].
          rename POST into DSZ1. open_zs ZS.
          destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1].
          open_A GA.
          repeat change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in *. repeat rewrite <- EX1 in *.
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
          assert (EFP : flush_block_only X 0 = flush_pending X2) by (rewrite EX2, EX1; reflexivity).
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
          assert (SI : FINVG L WS HS LB flush rest0 lo r fj me (flush_block_only X 0) mC).
          { rewrite EFP. split; [eassumption|split; [eassumption|split; [eassumption|split; [rewrite <- EFP; exact ROOM|]]]].
            split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
          eapply HK. exact SI.
Qed.
End SITE.
