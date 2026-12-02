(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                 md5                                  *)
(* w5u-carry (       ): U/Zgs_fbA.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe DeflateOverlay
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeLF RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zgs_fbA: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma lbs_fbo2 : forall X last, ds_lit_bufsize (fbo2 X last) = ds_lit_bufsize X.
Proof.
  intros X last. unfold fbo2, fbo1.
  transitivity (ds_lit_bufsize (tr_flush_block X (fb_buf X) (fb_len X) last)); [reflexivity|].
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.FlushBlockModel.k_tr_flush_block ds_lit_bufsize
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.FlushBlockModel.keeps_lit_bufsize).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.FlushBlockModel.tfb_X0.
  destruct (_ && _); [destruct X|]; reflexivity.
Qed.

Lemma fbo_fp : forall X last, flush_block_only X last = flush_pending (fbo2 X last).
Proof.
  intros X last. unfold flush_block_only, fbo2, fbo1. reflexivity.
Qed.

Lemma fbo2_facts : forall X last, flush_ok X last -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (fbo2 X last) /\ ds_lit_bufsize (fbo2 X last) * 4 = 65536 /\ 0 <= cs_avail_out (ds_strm (fbo2 X last)) < 2^31
  /\ ds_strm (fbo2 X last) = ds_strm (fbo1 X last) /\ ds_strstart (fbo1 X last) = ds_strstart X
  /\ cs_out_rev (ds_strm (fbo1 X last)) = cs_out_rev (ds_strm X).
Proof.
  intros X last F LB W.
  destruct (flush_ok_fbo X last F LB) as (_ & _ & _ & _ & _ & _ & _ & BI2 & P9 & P10 & PO1 & PO2 & TO).
  destruct (tfb_keep X last) as (SS & _ & EO & EA).
  assert (LBS : ds_lit_bufsize (fbo2 X last) = 16384) by (rewrite lbs_fbo2; exact LB).
  assert (SM : ds_strm (fbo2 X last) = ds_strm (fbo1 X last)) by reflexivity.
  unfold fbo3 in P9, P10, PO1, PO2, TO.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - unfold fp_ok. cbv zeta. rewrite LBS. split; [exact BI2|]. repeat split; lia.
  - rewrite LBS. reflexivity.
  - rewrite SM, EA. exact W.
  - exact SM.
  - exact SS.
  - exact EO.
Qed.

Lemma flip63 : forall b, -9223372036854775808 <= b < 9223372036854775808 ->
  Z.lxor (b mod 18446744073709551616) 9223372036854775808 = b + 9223372036854775808.
Proof.
  intros b H. destruct (Z.lt_ge_cases b 0) as [Hn|Hp].
  - rewrite slk_modneg by lia.
    replace (b + 18446744073709551616) with ((b + 9223372036854775808) + 9223372036854775808) by lia.
    apply slk_xor63_hi. lia.
  - rewrite slk_mod64 by lia. apply slk_xor63. lia.
Qed.

Lemma subwrap : forall ss bs, 0 <= ss < 4294967296 -> -9223372036854775808 <= bs < 9223372036854775808 ->
  0 <= ss - bs < 4294967296 -> (ss mod 4294967296 - bs mod 18446744073709551616) mod 18446744073709551616 = ss - bs.
Proof.
  intros ss bs Hs Hb Hd. rewrite (Z.mod_small ss 4294967296) by lia.
  destruct (Z.lt_ge_cases bs 0) as [Hn|Hp].
  - rewrite slk_modneg by lia. lia.
  - rewrite slk_mod64 by lia. lia.
Qed.

Lemma land32 : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof.
  intros x H. replace 4294967295 with (Z.ones 32) by reflexivity.
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Lemma fbX_facts : forall X, 0 <= ds_strstart X - ds_block_start X < 2 ^ 32 -> 0 <= ds_strstart X <= 2 * ds_w_size X -> ds_w_size X = 32768 ->
  fb_buf_ok (fb_buf X) (fb_len X) /\ 0 <= fb_len X < 2 ^ 64.
Proof.
  intros X H1 H2 H3. unfold fb_buf_ok, fb_buf, fb_len.
  pose proof (wrap64_id (ds_strstart X - ds_block_start X) ltac:(lia)) as E64.
  rewrite E64.
  destruct (Z.leb_spec 0 (ds_block_start X)) as [B|B].
  - pose proof (wrap32_id (ds_block_start X) ltac:(lia)) as E32.
    rewrite E32. split; [split; lia | lia].
  - split; [exact I | lia].
Qed.

Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Lemma sframe_size : forall fj r, cells_size (slow_frame fj r) = 128%nat.
Proof. intros fj r. unfold slow_frame. reflexivity. Qed.

Section SITE.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : 0 <= flush <= 5.

Lemma slow_fbA : forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m : mem),
  SINV L flush rest0 lo r fj me X m ->
  flush_ok X 0 -> fb_entry X 0 -> ds_lit_bufsize X = 16384 -> ds_w_size X = 32768 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  SK L flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x658)%Z) (flush_block_only X 0) ->
  evt usegs Q (MS (slowR L flush r x1 x5 x6 x7 (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x5d8)%Z)) fc None m (seg_rom usegs)).
Proof using HTFB HTFBLK CTX inp.
  intros Q X x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m SI FOK FBE LB WS AV OL SKc.
  pose proof CTX as CTXc.
  destruct CTX as [SCLO SCSP SCLAY SCBEL0 SCIO SCRELRO SCDIN]. unfold Z_SLOW_STACK in SCLO.
  unfold dlay_below in SCBEL0. pose proof SCBEL0 as SCBEL_c.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in RSP.
  unfold SINV in SI. destruct SI as (DR & DO & BX & RW & STK & MU & WM & MI).
  unfold slow_W in MU.
  pose proof DR as DRc.
  unfold DREP in DR. destruct DR as [ZS ST].
  pose proof ZS as ZSc.
  open_zs ZS. open_DST ST. pose proof GA as GAc. open_A GA. lay_open LAY.
  unfold slowR.
  destruct (flush_ok_fbo X 0 FOK LB) as (FB0 & BI0 & RS0 & LO0 & SS0 & LA0 & WIN0 & BI2 & P9 & P10 & PO1 & PO2 & TO0).
  assert (Fs : ds_strstart X mod 4294967296 = ds_strstart X) by (apply Z.mod_small; lia).
  assert (F1 : Z.lxor (ds_block_start X mod 18446744073709551616) 9223372036854775808 = ds_block_start X + 9223372036854775808)
    by (apply flip63; lia).
  assert (F2 : (ds_strstart X mod 4294967296 - ds_block_start X mod 18446744073709551616) mod 18446744073709551616
               = ds_strstart X - ds_block_start X) by (apply subwrap; lia).
  assert (F3 : Z.lxor (ds_strstart X - ds_block_start X) 9223372036854775808 = ds_strstart X - ds_block_start X + 9223372036854775808)
    by (apply slk_xor63; lia).
  assert (F4 : Z.lxor (ds_strstart X mod 4294967296) 9223372036854775808 = ds_strstart X + 9223372036854775808)
    by (rewrite Fs; apply slk_xor63; lia).
  zs.
  zstep.
  if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* a2 < 0 *)
    unfold slow_frame in RW.
    do 7 zs.
    if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    all: try (rewrite F1, F2, F4, F3 in K2).
    all: try (replace (9223372036854775808 <? ds_block_start X + 9223372036854775808) with false in K2 by (symmetry; apply Z.ltb_ge; lia)).
    all: try (replace (ds_strstart X - ds_block_start X + 9223372036854775808 <? ds_strstart X + 9223372036854775808) with false in K2 by (symmetry; apply Z.ltb_ge; lia)).
    all: try (exfalso; apply K2; reflexivity).
    zs. zs. zs.
    eapply evt_cut.
    { eapply HTFBLK with (L:=L) (s:=X) (buf:=fb_buf X) (len:=fb_len X) (last:=0) (lo:=lo).
      all: try first [ exact DRc | exact MI | exact FB0 | exact FBE | exact BI0 | reflexivity
                 | (rewrite unsigned_lit by lia; exact STK)
                 | (rewrite unsigned_lit by lia; unfold Z_TRFB_STACK; lia)
                 | (rewrite unsigned_lit by lia; lia)
                 | (rewrite unsigned_lit by lia; unfold dlay_below; destruct SCBEL_c as (B1 & B2 & B3 & B4 & B5 & B6 & B7); repeat split; lia)
                 | (eapply slow_relro; [exact CTXc | eassumption])
                 | exact (proj1 (fbX_facts X RS0 SS0 WS))
                 | exact (proj2 (fbX_facts X RS0 SS0 WS))
                 | (unfold fb_buf; destruct (Z.leb_spec 0 (ds_block_start X)) as [B|B]; [exfalso; lia | reflexivity])
                 | (apply Z_to_bv_eqm; unfold fb_len; rewrite wrap64_mod, Z.mod_mod; replace (ds_strstart X mod 4294967296) with (ds_strstart X) by (symmetry; apply Z.mod_small; lia); lia)
                 | lia ].
    }
    intros ms' P. unfold tr_flush_block_post in P.
    destruct P as (t0 & t1 & t2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m1 & -> & MUc & WMc & MIc & STc & DRc1).
    rewrite !unsigned_lit in MUc, STc by lia.
    pose proof SCIO as I0. io_open I0.
    pose proof (io_os _ _ _ _ SCIO) as IOs. pose proof (io_ob _ _ _ _ SCIO) as IOb. unfold apart in IOs, IOb.
    pose proof MUc as MUk. pose proof WMc as WMk.
    pose proof (dout_munch _ m m1 L rest0 (ds_strm X) DO BX MUk WMk ltac:(cbn [disjoint_from]; repeat split; first [exact I | lia])) as DO1.
    assert (EOR : cs_out_rev (ds_strm (fbo2 X 0)) = cs_out_rev (ds_strm X))
      by exact (proj2 (proj2 (proj2 (proj2 (proj2 (fbo2_facts X 0 FOK LB AV)))))).
    assert (DO1' : dout m1 L rest0 (ds_strm (fbo2 X 0))).
    { unfold dout, outv in DO1 |- *. rewrite EOR. exact DO1. }
    assert (BX2 : Box (length (cs_out_rev (ds_strm (fbo2 X 0))) <= length rest0)%nat).
    { apply box. rewrite EOR. exact (unbox _ BX). }
    clear DO1.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m1 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS DO BX hA1 hA2 hA3 hA4 hA5 zhS zhL zhS0 zhL0.
    unfold DREP in DRc1. destruct DRc1 as [ZS1 ST1].
    open_zs ZS1. open_DST ST1. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] m1) as MUf. pose proof (wmono_refl usegs m1) as WMf.
    zs. zs. zs. zs.
    pose proof (dout_munch _ m1 m0 L rest0 (ds_strm (fbo2 X 0)) DO1' BX2 MUf WMf ltac:(cbn [disjoint_from]; repeat split; first [exact I | lia])) as DO3.
    eapply evt_cut.
    { eapply flush_pending_spec with (L:=L) (d:=fbo2 X 0) (rest0:=rest0) (nin:=zlength inp) (lo:=lo).
      all: try first [ exact HTFB | exact (proj1 (fbo2_facts X 0 FOK LB AV))
                     | exact (proj1 (proj2 (fbo2_facts X 0 FOK LB AV)))
                     | exact (proj1 (proj2 (proj2 (fbo2_facts X 0 FOK LB AV))))
                     | exact (proj2 (proj2 (proj2 (fbo2_facts X 0 FOK LB AV))))
                     | reflexivity | lia | exact LB | exact WS ].
      1: { unfold fbo2, fbo1. unfold DREP. split.
        - dsred. do 4 eexists. exact ZS1.
        - tr_groups MUf WMf.
          constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY0].
  all: (rewrite zx32_wz; [reflexivity | pose proof (proj1 (tfb_keep X 0)) as TK; unfold fbo1 in TK; rewrite TK; lia]). }
      1: exact DO3.
      all: try first [ exact MIc | (rewrite unsigned_lit by lia; exact STc) | (rewrite unsigned_lit by lia; lia)
         | (rewrite unsigned_lit by lia; unfold dlay_below; repeat split; lia) | exact SCIO | (rewrite <- fbo_fp; exact OL) ].
      }
    intros ms2 P2.
    destruct P2 as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & DR2 & DO2).
    rewrite ?unsigned_lit in MU2, ST2 by lia.
    fix_ret.
    rewrite <- fbo_fp in DR2, DO2.
    lazymatch type of MU2 with munch ?W2 _ _ =>
      assert (MUt : munch W2 m m2) by (
        eapply munch_trans; [eapply munch_weaken; [| exact MUk]; unfold sub_fp; intros x Hx; cbn [outside] in Hx |- *; repeat split; first [exact I | lia] | exact MU2])
    end.
    assert (WMt : wmono usegs m m2) by (exact (wmono_trans usegs _ _ _ WMk WM2)).
    assert (RW2 : rw_cells usegs m2 (bv_unsigned (r_sp r) + -128) (slow_frame fj r)).
    { assert (RWf : rw_cells usegs m0 (bv_unsigned (r_sp r) + -128) (slow_frame fj r)) by exact RW.
      eapply rw_cells_transport; [exact RWf | exact MU2 | exact WM2 | rewrite sframe_size; cbn [disjoint_from]; repeat split; first [exact I | lia]]. }
    refine (SKc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m2 _).
    unfold SINV.
    refine (conj DR2 (conj DO2 (conj ltac:(apply box; exact OL) (conj _ (conj ST2 (conj _ (conj (wmono_trans usegs _ _ _ WM WM2) MI2))))))).
    { exact RW2. }
    { unfold slow_W. eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp; intros x Hx; cbn [outside] in Hx |- *; repeat split; first [exact I | lia]. }
  - (* a2 >= 0 *)
    unfold slow_frame in RW.
    do 5 zs.
    if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
    all: try (rewrite (land32 (ds_block_start X)) in K5 by lia).
    all: try (exfalso; lia).
    do 4 zs.
    if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
    all: try (rewrite (land32 (ds_block_start X)) in K6 by lia).
    all: try (exfalso; lia).
    all: try (replace (0 <? dl_Aw L) with true in K6 by (symmetry; apply Z.ltb_lt; lia)).
    all: try (replace ((dl_Aw L + ds_block_start X) mod 18446744073709551616 <? 1) with false in K6 by (symmetry; apply Z.ltb_ge; lia)).
    all: try (exfalso; cbn in K6; discriminate).
    do 6 zs.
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
    all: rewrite F6, F5, F4 in K7.
    all: rewrite C1 in K7.
    all: rewrite C2 in K7.
    all: try (exfalso; apply K7; reflexivity).
    zs. zs. zs.
    eapply evt_cut.
    { eapply HTFBLK with (L:=L) (s:=X) (buf:=fb_buf X) (len:=fb_len X) (last:=0) (lo:=lo).
      all: try first [ exact DRc | exact MI | exact FB0 | exact FBE | exact BI0 | reflexivity
                 | (rewrite unsigned_lit by lia; exact STK)
                 | (rewrite unsigned_lit by lia; unfold Z_TRFB_STACK; lia)
                 | (rewrite unsigned_lit by lia; lia)
                 | (rewrite unsigned_lit by lia; unfold dlay_below; destruct SCBEL_c as (B1 & B2 & B3 & B4 & B5 & B6 & B7); repeat split; lia)
                 | (eapply slow_relro; [exact CTXc | eassumption])
                 | exact (proj1 (fbX_facts X RS0 SS0 WS))
                 | exact (proj2 (fbX_facts X RS0 SS0 WS))
                 | (unfold fb_buf; destruct (Z.leb_spec 0 (ds_block_start X)) as [B|B]; [exfalso; lia | reflexivity])
                 | (apply Z_to_bv_eqm; unfold fb_len; rewrite wrap64_mod, Z.mod_mod; replace (ds_strstart X mod 4294967296) with (ds_strstart X) by (symmetry; apply Z.mod_small; lia); lia)
                 | (unfold fb_buf; destruct (Z.leb 0 (ds_block_start X)) eqn:Eb; [ apply Z.leb_le in Eb; cbv iota beta; rewrite (wrap32_id (ds_block_start X) ltac:(lia)), (land32 (ds_block_start X) ltac:(lia)); reflexivity | apply Z.leb_gt in Eb; exfalso; lia ])
                 | lia ].
    }
    intros ms' P. unfold tr_flush_block_post in P.
    destruct P as (t0 & t1 & t2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m1 & -> & MUc & WMc & MIc & STc & DRc1).
    rewrite !unsigned_lit in MUc, STc by lia.
    pose proof SCIO as I0. io_open I0.
    pose proof (io_os _ _ _ _ SCIO) as IOs. pose proof (io_ob _ _ _ _ SCIO) as IOb. unfold apart in IOs, IOb.
    pose proof MUc as MUk. pose proof WMc as WMk.
    pose proof (dout_munch _ m m1 L rest0 (ds_strm X) DO BX MUk WMk ltac:(cbn [disjoint_from]; repeat split; first [exact I | lia])) as DO1.
    assert (EOR : cs_out_rev (ds_strm (fbo2 X 0)) = cs_out_rev (ds_strm X))
      by exact (proj2 (proj2 (proj2 (proj2 (proj2 (fbo2_facts X 0 FOK LB AV)))))).
    assert (DO1' : dout m1 L rest0 (ds_strm (fbo2 X 0))).
    { unfold dout, outv in DO1 |- *. rewrite EOR. exact DO1. }
    assert (BX2 : Box (length (cs_out_rev (ds_strm (fbo2 X 0))) <= length rest0)%nat).
    { apply box. rewrite EOR. exact (unbox _ BX). }
    clear DO1.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m1 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS DO BX hA1 hA2 hA3 hA4 hA5 zhS zhL zhS0 zhL0.
    unfold DREP in DRc1. destruct DRc1 as [ZS1 ST1].
    open_zs ZS1. open_DST ST1. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] m1) as MUf. pose proof (wmono_refl usegs m1) as WMf.
    zs. zs. zs. zs.
    pose proof (dout_munch _ m1 m0 L rest0 (ds_strm (fbo2 X 0)) DO1' BX2 MUf WMf ltac:(cbn [disjoint_from]; repeat split; first [exact I | lia])) as DO3.
    eapply evt_cut.
    { eapply flush_pending_spec with (L:=L) (d:=fbo2 X 0) (rest0:=rest0) (nin:=zlength inp) (lo:=lo).
      all: try first [ exact HTFB | exact (proj1 (fbo2_facts X 0 FOK LB AV))
                     | exact (proj1 (proj2 (fbo2_facts X 0 FOK LB AV)))
                     | exact (proj1 (proj2 (proj2 (fbo2_facts X 0 FOK LB AV))))
                     | exact (proj2 (proj2 (proj2 (fbo2_facts X 0 FOK LB AV))))
                     | reflexivity | lia | exact LB | exact WS ].
      1: { unfold fbo2, fbo1. unfold DREP. split.
        - dsred. do 4 eexists. exact ZS1.
        - tr_groups MUf WMf.
          constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY0].
  all: (rewrite zx32_wz; [reflexivity | pose proof (proj1 (tfb_keep X 0)) as TK; unfold fbo1 in TK; rewrite TK; lia]). }
      1: exact DO3.
      all: try first [ exact MIc | (rewrite unsigned_lit by lia; exact STc) | (rewrite unsigned_lit by lia; lia)
         | (rewrite unsigned_lit by lia; unfold dlay_below; repeat split; lia) | exact SCIO | (rewrite <- fbo_fp; exact OL) ].
      }
    intros ms2 P2.
    destruct P2 as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & DR2 & DO2).
    rewrite ?unsigned_lit in MU2, ST2 by lia.
    fix_ret.
    rewrite <- fbo_fp in DR2, DO2.
    lazymatch type of MU2 with munch ?W2 _ _ =>
      assert (MUt : munch W2 m m2) by (
        eapply munch_trans; [eapply munch_weaken; [| exact MUk]; unfold sub_fp; intros x Hx; cbn [outside] in Hx |- *; repeat split; first [exact I | lia] | exact MU2])
    end.
    assert (WMt : wmono usegs m m2) by (exact (wmono_trans usegs _ _ _ WMk WM2)).
    assert (RW2 : rw_cells usegs m2 (bv_unsigned (r_sp r) + -128) (slow_frame fj r)).
    { assert (RWf : rw_cells usegs m0 (bv_unsigned (r_sp r) + -128) (slow_frame fj r)) by exact RW.
      eapply rw_cells_transport; [exact RWf | exact MU2 | exact WM2 | rewrite sframe_size; cbn [disjoint_from]; repeat split; first [exact I | lia]]. }
    refine (SKc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m2 _).
    unfold SINV.
    refine (conj DR2 (conj DO2 (conj ltac:(apply box; exact OL) (conj _ (conj ST2 (conj _ (conj (wmono_trans usegs _ _ _ WM WM2) MI2))))))).
    { exact RW2. }
    { unfold slow_W. eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp; intros x Hx; cbn [outside] in Hx |- *; repeat split; first [exact I | lia]. }
Qed.
End SITE.
