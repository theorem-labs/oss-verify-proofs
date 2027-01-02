(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_adepot1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 367 of its 385 lines of code are new or changed and 457 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_HfFbC.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model Z_slow_frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW RefDeflSafeLF RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_bkit Z_trees_iface Z_slowA_defs Z_slowA_pass.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Iface DAB_HfDefs DAB_HfKit DAB_FbKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.
Local Ltac closed_brC := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.

(** zlib 1.4's FLUSH_BLOCK(s, 1) answer (G's B/Zg_fastA_fbC form) *)
Definition fin_codeB (Y : deflate_state) : Z :=
  bs_code (if cs_avail_out (ds_strm Y) =? 0
           then (if negb (ds_pending Y =? 0) || negb (ds_wrap Y =? 0) then finish_started else finish_done)
           else finish_done).

Section FC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVHB L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma HFC_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Lemma HFC_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof using LV. apply LV. do 3 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRHB, FRMHB, hufB_slots, hufB_saved, gshB in FRL; cbn [app] in FRL.
Local Ltac zext_ss X :=
  rewrite ?Z.mod_small by lia;
  try replace (Z.land (ds_strstart X) 4294967295) with (ds_strstart X) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).

(** 0xa3978 .. 0xa3a70 *)
Lemma hfcB_w1 : forall (mb : mem) (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv ->
  flush_ok X 1 -> ds_lit_bufsize X = 16384 -> ds_w_size X = 32768 ->
  evt bsegs (fun ms => exists (y14 : word),
      ms = MS (mkR (wz HB_FBC_RA) (wz (sp + -208)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 172))
                   (wz (dl_As L)) (wz (bufvB L X)) (wz (fb_len X)) (wz 1) y14 x15 x16 x17
                   (wz SHB) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L + 180))
                   (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (dl_As L + 5888)) (wz (dl_As L + 5904)) x26
                   (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x28 x29 x30 x31)
              F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bsegs))
    (MS (hufRB L sp x1 gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_FBC) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W FOK LBS WSX. winv_intro W. unfold hufRB, gshB, HB_FBC, HB_FBC_RA, ZA_TR_FLUSH_BLOCK in *.
  destruct (P.Z_slow_model.fbo_buf_ok X 1 FOK WSX) as (BOK & ELEN & EBP & EBN).
  destruct (P.Z_slow_model.flush_ok_fbo X 1 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  rewrite WSX in Rss, Rla.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof HFC_INs as INs. pose proof HFC_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DST ST. open_A GA.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.

  zstep. ck3. sl. zs.
  zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia; try (change 18446744073709551615 with (Z.ones 64) in KS; rewrite Z.land_ones in KS by lia).
  -
    assert (NEG : ds_block_start X < 0) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
    zstep. zstep. sl.
    zs. zext_ss X.
    zstep. zstep. zstep.
    first [rewrite (sub_guardB (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. gF.
    zstep. zstep. zstep.
    apply evt_done. eexists. unfold bufvB. rewrite (EBN NEG), ELEN.
    first [ replace (wz (ds_strstart X + - Z.land (ds_block_start X) 18446744073709551615)) with (wz (ds_strstart X - ds_block_start X))
              by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia)
          | replace (ds_strstart X + - ds_block_start X) with (ds_strstart X - ds_block_start X) by lia ].
    reflexivity.
  -
    assert (POS : 0 <= ds_block_start X) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
    open_win Gwin.
    zstep. zstep. sl. zstep. zs. zstep. zstep. rewrite ?Z.mod_small by lia.
    replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
      by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep. gF. zstep. zstep. zstep. gX.
    zstep. zstep. if_true.
    zs. zext_ss X.
    zstep. zstep. zstep.
    first [rewrite (sub_guardB_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guardB (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. gF.
    zstep. zstep. zstep.
    apply evt_done. eexists. unfold bufvB. rewrite (EBP POS), ELEN.
    replace (ds_strstart X + - ds_block_start X) with (ds_strstart X - ds_block_start X) by lia.
    reflexivity.
Qed.

(** 0xa3a74 .. 0xa3aa0 *)
Lemma hfcB_w2 : forall (mb : mem) (X1 : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X1 m zp1 zp2 zp3 zresv ->
  0 <= ds_strstart X1 <= 65536 ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = MS (mkR (wz HB_FPC_RA) (wz (sp + -208)) gp tp t0 t1 t2 (wz (dl_As L)) (wz (Z.shiftr (dl_As L) 3 + SHB))
                   (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
                   (wz SHB) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L + 180))
                   (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (dl_As L + 5888)) (wz (dl_As L + 5904)) x26
                   (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
              F (wz ZA_FLUSH_PENDING) fc None m' (seg_rom bsegs)
      /\ WI mb (set_block_start X1 (ds_strstart X1)) m' zp1 zp2 zp3 zresv)
    (MS (mkR (wz HB_FBC_RA) (wz (sp + -208)) gp tp t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 172))
             v a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L + 180))
             (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (dl_As L + 5888)) (wz (dl_As L + 5904)) x26
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
        F (wz HB_FBC_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W Rss. winv_intro W. unfold HB_FBC_RA, HB_FPC_RA, ZA_FLUSH_PENDING in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof HFC_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart in QSs.
  open_DST ST. open_A GA.

  zstep. sl. zstep. sl. zs. zstep. zs. zstep. zstep. sl. zs.
  zstep.
  tr_groupsA MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [unfold FRHB, FRMHB, hufB_slots, hufB_saved, gshB; cbn [app]; exact FRL|]. split.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
  - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

(** 0xa3aa4 .. 0xa3b1c: the finish code in a0 at the epilogue; a1 / a2 are clobbered *)
Lemma hfcB_w3 : forall (mb : mem) (Xf : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb Xf m zp1 zp2 zp3 zresv ->
  0 <= cs_avail_out (ds_strm Xf) < 2^31 -> 0 <= ds_pending Xf < 2^31 -> - 2 <= ds_wrap Xf <= 2 ->
  evt bsegs (fun ms => exists (y11 y12 : word),
       ms = MS (mkR (wz HB_FPC_RA) (wz (sp + -208)) gp tp t0 t1 t2 (wz (dl_As L)) (wz (Z.shiftr (dl_As L) 3 + SHB))
                    (wz (fin_codeB Xf)) y11 y12 a3 a4 a5 a6 a7
                    (wz SHB) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L + 180))
                    (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (dl_As L + 5888)) (wz (dl_As L + 5904)) x26
                    (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
               F (wz HB_EPI) fc None m (seg_rom bsegs))
    (MS (mkR (wz HB_FPC_RA) (wz (sp + -208)) gp tp t0 t1 t2 (wz (dl_As L)) (wz (Z.shiftr (dl_As L) 3 + SHB))
             v a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L + 180))
             (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (dl_As L + 5888)) (wz (dl_As L + 5904)) x26
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
        F (wz HB_FPC_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W Rao RPf RWf. winv_intro W. unfold fin_codeB, HB_FPC_RA, HB_EPI in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof HFC_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart in QSs.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  open_DST ST. open_A GA.

  zstep. sl. zs.
  gF. zstep. al8 (dl_S L). gF. zstep. ck3. sl.
  (* lw a0,0(a0) (avail_out) *)
  zs.
  destruct (Z.eq_dec (cs_avail_out (ds_strm Xf)) 0) as [A0|A0].
  - (* beqz a0 taken: add a0,s0,40; its shadow; ld a1,0(a0) (pending); li a0,2; bnez a1,EPI *)
    replace (cs_avail_out (ds_strm Xf) =? 0) with true by (symmetry; apply Z.eqb_eq; exact A0).
    zstep. brT.
    zstep. ck3. sl. zs. zstep.
    destruct (Z.eq_dec (ds_pending Xf) 0) as [P0|P0].
    + (* pending = 0: add a1,s0,48; its shadow; lw a1,0(a1) (wrap); bnez a1,EPI; j; li a0,3; j EPI *)
      replace (ds_pending Xf =? 0) with true by (symmetry; apply Z.eqb_eq; exact P0).
      zstep. brF.
      zstep. ck3. zstep. closed_brC. zs.
      assert (HW : ds_wrap Xf = -2 \/ ds_wrap Xf = -1 \/ ds_wrap Xf = 0 \/ ds_wrap Xf = 1 \/ ds_wrap Xf = 2) by lia.
      destruct HW as [EW|[EW|[EW|[EW|EW]]]]; rewrite EW; zstep; closed_brC.
      1,2,4,5: apply evt_done; do 2 eexists; reflexivity.
      zstep. zstep. zstep. apply evt_done. do 2 eexists. reflexivity.
    + replace (ds_pending Xf =? 0) with false by (symmetry; apply Z.eqb_neq; exact P0).
      zstep. brT. apply evt_done. do 2 eexists. reflexivity.
  - (* beqz a0 not taken: li a0,3; j EPI *)
    replace (cs_avail_out (ds_strm Xf) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A0).
    zstep. brF. zstep. zstep. apply evt_done. do 2 eexists. reflexivity.
Qed.
End FC.

Section FCG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_HR_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation HI := (HINVB RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKB' := (HKB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKBret' := (HKBret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma hufB_fbC : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  flush_ok Y 1 -> fb_entry Y 1 -> ds_lit_bufsize Y = 16384 -> ds_w_size Y = 32768 -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  - 2 <= ds_wrap Y <= 2 ->
  (length (cs_out_rev (ds_strm (flush_block_only Y 1))) <= length rest0)%nat ->
  ZA_TRFB_COST <= rt_credit RT Σc ->
  (forall Σ', HKBret' T Σ' (k + ZA_TRFB_COST) (fin_codeB (flush_block_only Y 1)) (flush_block_only Y 1)) ->
  HKB' T Σc k HB_FBC Y.
Proof.
  intros T Σc k Y FOK FE LBS WSX RAO WRP ROOMF CRED KRET. unfold HKB.
  intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  assert (WRF : ds_wrap (flush_block_only Y 1) = ds_wrap Y).
  { destruct (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z.RefDeflSafeLF.PF_fields _ _ (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P.Z_slow_frame.PF_fbo Y 1))
      as (_ & (_ & _ & _ & _ & _ & _ & _ & EW) & _). exact EW. }
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof LO as G_LO'. unfold ZA_HR_STACK, RT_STACK in G_LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (de_live _ _ _ _ _ _ ENV) as LV. pose proof (de_low _ _ _ _ _ _ ENV) as LOW. pose proof (de_top _ _ _ _ _ _ ENV) as TOP. unfold USTACK_TOP in TOP.
  pose proof (HINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINVHB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ SINV) as W0.
  assert (EU : bv_unsigned (wz (sp_ + -208)) = sp_ + -208) by (apply unsigned_lit; lia).
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob.
  pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.

  destruct (P.Z_slow_model.fbo_buf_ok Y 1 FOK WSX) as (BOK & ELEN & EBP & EBN).
  destruct (P.Z_slow_model.flush_ok_fbo Y 1 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  destruct (fbo2_facts Y 1 FOK LBS RAO) as (FP2 & LB2 & RAO2 & ES2 & E1 & EO).
  rewrite WSX in Rss, Rla.
  set (X1 := P.Z_slow_model.fbo1 Y 1) in *. set (X2 := P.Z_slow_model.fbo2 Y 1) in *.
  assert (EX2 : X2 = set_block_start X1 (ds_strstart X1)) by reflexivity.
  assert (EXF : flush_block_only Y 1 = flush_pending X2) by apply fbo_fp.

  pose proof (hfcB_w1 RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                m Y x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 FOK LBS WSX) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (y14 & ->) & Hc1'). clear Hc1.

  apply (TRFBLK Σc PMc (wz HB_FBC_RA) (wz (sp_ + -208)) gp (wz TP_A) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 172))
           (wz (dl_As L)) (wz (bufvB L Y)) (wz (fb_len Y)) (wz 1) y14 x15 x16 x17
           (wz SHB) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L + 180))
           (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (dl_As L + 5888)) (wz (dl_As L + 5904)) x26
           (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x28 x29 x30 x31 F fc m L Y (fb_buf Y) (fb_len Y) 1 lo FDO MST eq_refl eq_refl).
  - unfold bufvB. destruct (fb_buf Y); reflexivity.
  - reflexivity.
  - reflexivity.
  - split; [exists zp1, zp2, zp3, zresv; exact ZS| exact ST].
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TRFB_STACK, RT_STACK. lia.
  - exact CRED.
  - exact BI.
  - exact FBS.
  - exact FE.
  - exact BOK.
  - unfold fb_len. apply wrap64_range.
  - lia.
  - exact (fc_ok fc).
  - exact Hc1'.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc1'.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & DREP1) & Hc2'). clear Hc2.
    destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. unfold HB_FBC_RA in Hc2'. rewrite (ret_pc_even 0xa3a34) in Hc2' by lia.
    change (tr_flush_block Y (fb_buf Y) (fb_len Y) 1) with X1 in DREP1.
    destruct DREP1 as [(zq1 & zq2 & zq3 & zqv & ZS1) ST1].
    pose proof (HINVB_call RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO ONO Σc Σ' k ZA_TRFB_COST Y X1 m m1
                  _ _ _ _ _ _ _ _ _ SINV RA SAME' PRESc
                  ltac:(intros x Hx; unfold slow_W in Hx; cbn [outside] in Hx |- *;
                        first [lia | (destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _); refine (conj _ (conj H2 (conj H3 (conj H7 I)))); clear - H1; lia)])
                  ltac:(intros x Hx; cbn [outside]; clear - Hx G_LO' Bs Bb BS; repeat split; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - Hx NO0 G_LO' SEPos SEPob SEPoS; repeat split; lia)
                  ST1 ZS1 EO) as SINV1.
    pose proof RA as (ART1 & MI1 & WM1 & STK1).
    pose proof (HINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ SINV1) as AM1.
    pose proof (WINVHB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ SINV1) as W1.
    pose proof SAME' as (EL' & _). pose proof SAME as (EL & _).
    assert (LV' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; exact (LV cc Hcc)).
    assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by exact (de_low _ _ _ _ _ _ (proj1 (proj2 SINV1))).

    pose proof (hfcB_w2 RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV' LOW'
                  m1 X1 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F1 fc1 m1 zq1 zq2 zq3 zqv AM1 W1 ltac:(lia)) as W.
    walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (m2 & -> & W2) & Hc3'). clear Hc3.
    rewrite <- EX2 in W2.
    pose proof (HINVB_of_WINVHB RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1 W2) as SINV2.
    pose proof SINV2 as (SAME2 & ENV2 & PRES2 & WMe2 & FR2 & ST2 & ZS2 & OUT2 & ROOM2 & DIN2).

    apply (FLP Σ' PMc (wz HB_FPC_RA) (wz (sp_ + -208)) gp (wz TP_A) t0 t1 t2 (wz (dl_As L)) (wz (Z.shiftr (dl_As L) 3 + SHB))
             (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L + 180))
             (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (dl_As L + 5888)) (wz (dl_As L + 5904)) x26
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6 F1 fc1 m2 L X2 rest0 (zlength inp) lo FDO MST eq_refl eq_refl).
    + split; [do 4 eexists; exact ZS2| exact ST2].
    + exact OUT2.
    + rewrite EU. exact ENV2.
    + rewrite EU. unfold ZA_FP_STACK, RT_STACK. lia.
    + pose proof SAME' as (_ & _ & _ & _ & CR'). unfold ZA_FP_COST. unfold ZA_TRFB_COST in CRED, CR'. lia.
    + rewrite EU. unfold dlay_below in *. lia.
    + first [exact IO | (eapply dio_sep_lower; [| exact IO]; first [rewrite EU; lia | lia])].
    + destruct ONO as [E0|IC]; [left; exact E0| right; rewrite EL', EL; exact IC].
    + exact FP2.
    + exact LB2.
    + exact RAO2.
    + rewrite <- EXF. exact ROOMF.
    + exact (fc_ok fc1).
    + exact Hc3'.
    + intros c4 (Σ'' & Hc4 & SAME''). clear Hc3'.
      destruct (ASTA_unpack RT Σ'' _ _ c4 Hc4) as (ms4 & (v' & m3 & RST' & RA' & PRES' & DREP3 & DOUT3) & Hc4'). clear Hc4.
      destruct RST' as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
      rewrite EU in RA', PRES'. unfold HB_FPC_RA in Hc4'. rewrite (ret_pc_even 0xa3a64) in Hc4' by lia.
      rewrite <- EXF in DREP3, DOUT3.
      destruct DREP3 as [(zr1 & zr2 & zr3 & zrv & ZS3) ST3].
      pose proof (HINVB_callo RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO Σ' Σ'' (k + ZA_TRFB_COST) ZA_FP_COST
                    X2 (flush_block_only Y 1) m2 m3
                    _ _ _ _ _ _ _ _ _ SINV2 RA' SAME'' PRES'
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fp_W; cbn [outside] in Hx |- *;
                          first [lia | (destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _);
                                        refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))); clear - H1; lia)])
                    ltac:(intros x Hx; unfold fp_W; cbn [outside]; clear - Hx G_LO' Bs Bb BS NO0 SEPos SEPob SEPoS BEL; unfold dlay_below in *; repeat split; lia)
                    ST3 ZS3 DOUT3 ROOMF) as SINV3.
      replace (k + ZA_TRFB_COST + ZA_FP_COST) with (k + ZA_TRFB_COST) in SINV3 by (unfold ZA_FP_COST; lia).
      pose proof (HINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ SINV3) as AM3.
      pose proof (WINVHB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ SINV3) as W3.
      pose proof SAME'' as (EL'' & _).
      assert (LV'' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ'')) by (intros cc Hcc; rewrite EL'', EL'; exact (LV cc Hcc)).
      assert (LOW'' : rt_sp0 RT Σ'' - STACK_WIN <= lo) by exact (de_low _ _ _ _ _ _ (proj1 (proj2 SINV3))).
      assert (RAOF : 0 <= cs_avail_out (ds_strm (flush_block_only Y 1)) < 2^31).
      { pose proof (P.Z_slow_frame.fbo_avail_out Y 1 FOK LBS RAO). lia. }
      assert (RPF : 0 <= ds_pending (flush_block_only Y 1) < 2^31).
      { rewrite (P.Z_slow_model.fbo_eq Y 1).
        pose proof (P.Z_slow_model.fbo3_strm Y 1) as ES3. destruct (P.Z_slow_model.tfb_keep Y 1) as (_ & _ & _ & EAO3).
        destruct (P.Z_slow_model.flush_ok_fbo Y 1 FOK LBS) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RP3 & _).
        assert (FL3 : 0 <= fp_len (P.Z_slow_model.fbo3 Y 1) <= ds_pending (P.Z_slow_model.fbo3 Y 1)).
        { unfold fp_len. rewrite ES3, EAO3, wrap32_id by lia.
          destruct (Z.ltb_spec (cs_avail_out (ds_strm Y)) (ds_pending (P.Z_slow_model.fbo3 Y 1))); lia. }
        destruct (fp_len (P.Z_slow_model.fbo3 Y 1) =? 0); [lia|].
        unfold fp_tail. cbv zeta. destruct (ds_pending (P.Z_slow_model.fbo3 Y 1) - fp_len (P.Z_slow_model.fbo3 Y 1) =? 0); dsred; lia. }
      assert (WRP3 : - 2 <= ds_wrap (flush_block_only Y 1) <= 2) by (rewrite WRF; exact WRP).

      pose proof (hfcB_w3 RT AF Σ'' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV'' LOW''
                    m3 (flush_block_only Y 1) u0 u1 u2 v' b1 b2 b3 b4 b5 b6 b7 x26 u3 u4 u5 u6 F2 fc2 m3 zr1 zr2 zr3 zrv AM3 W3 RAOF RPF WRP3) as W.
      walk_cps W c4 Hc4' Σ'' MST. intros c5 Hc5. clear Hc4'.
      destruct (ASTA_unpack RT Σ'' _ _ c5 Hc5) as (ms5 & (y11 & y12 & ->) & Hc5'); clear Hc5.
      eapply (KRET Σ''); [exact SINV3| exact Hc5'].
Qed.
End FCG.
