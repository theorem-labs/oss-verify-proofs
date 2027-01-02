(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_unwindimpl.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 236 of its 258 lines of code are new or changed and 442 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_RlMatch.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZA_trkit ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_bkit Z_defl_iface Z_slowA_defs Z_slowA_pass.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model DAA_RlModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_HfDefs DAB_RlDefs DAB_RlKit DAB_RlFillw DAB_RlScan.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac gD := zstep; gdecide_false.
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

Section M.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j0 : list byte).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVRB L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Local Notation ERB9' := (ERB9 L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Local Notation ERMB' := (ERMB L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma MB_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Lemma MB_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof using LV. apply LV. left. reflexivity. Qed.
Lemma MB_ORlc : shz_or RT Σ Z_LENGTH_CODE 256. Proof using AF. apply (shz_or_lits RT AF Σ _ 256 _ acc_lits_length_code); unfold Z_LENGTH_CODE; lia. Qed.
Lemma MB_ORdc : shz_or RT Σ Z_DIST_CODE 512. Proof using AF. apply (shz_or_lits RT AF Σ _ 512 _ acc_lits_dist_code); unfold Z_DIST_CODE; lia. Qed.

(** the loop head [RB_HEAD] (s9 free: the head sets it) *)
Definition ERHB (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (rleRB L sp x1 gp tp x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31) F (wz RB_HEAD) fc None m (seg_rom bsegs)).

Definition RB_D2 : Z := 0xa4264.

(** the continuation at 0xa42a4: a1 = the shadow address of &sym_next *)
Definition KD1B (Q : machine_state -> Prop) (mb : mem) (Z1 : deflate_state) : Prop :=
  forall (x1 x5 x10 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Z1 m zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (rleRB L sp x1 gp tp x5 x10 (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) x12 x13 x14 x15 x16 x17
                           (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31)
                    F (wz RB_D2) fc None m (seg_rom bsegs)).

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRRB, FRMRB, rleB_slots, hufB_saved, gshB in FRL; cbn [app] in FRL.

(** the match test [RB_MATCH] with match_length < 3: to the literal *)
Lemma rleB_mtest : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state)
    (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv -> 0 <= ds_match_length Y < 3 ->
  ERB9' Q mb RB_LIT Y ->
  evt bsegs Q (MS (rleRB L sp x1 gp tp x5 x10 x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31) F (wz RB_MATCH) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W ML KL. pose proof W as W0. winv_intro W.
  unfold ERB9, rleRB, gshB, RB_LIT in KL. unfold rleRB, gshB, RB_MATCH.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof MB_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM.
  open_DST ST. open_A GA.
  zstep. sl. zs.
  zstep. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [| exfalso; lia].
  eapply KL. exact W0.
Qed.

Lemma rleB_dist1 : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state)
    (x1 x5 x10 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv ->
  trip_inv Y -> 3 <= ds_match_length Y -> ds_w_size Y = 32768 -> ds_lit_bufsize Y = 16384 ->
  KD1B Q mb (rdist1 Y) ->
  evt bsegs Q (MS (rleRB L sp x1 gp tp x5 x10 x11 x12 (wz (ds_match_length Y)) x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31)
                  F (wz RB_MATCH_T) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W SV ML3 WS LBS HK. winv_intro W. unfold KD1B, rleRB, gshB, RB_D2 in HK. unfold rleRB, gshB, RB_MATCH_T.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayA_ranges haI L LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof MB_INs as INs. pose proof MB_INb as INb. pose proof MB_ORlc as ORlc. unfold Z_LENGTH_CODE in ORlc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  open_DST ST. open_A GA. open_D GD. open_pend Gpend. open_ct Glt.
  pose proof (ln_pend _ LENS) as Lpend. pose proof (ln_ltf _ LENS) as Lltf.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb. unfold apart, sh_apart in Qsb, Qzb.

  (* sym_buf's shadow, sym_next's shadow, sym_buf, sym_next++ *)
  ck3. sl.
  ck3. zs. sl.
  zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  (* sym_buf[sym_next++] = 1 *)
  zstep.
  pb_store Gpend (ds_pending_buf Y) 65536 (dl_Ab L) (16384 + ds_sym_next Y) (wrap8 (wrap16 1)) ltac:(reflexivity).
  (* sym_buf[sym_next++] = 0 *)
  zstep. sl. zstep. zs. sl.
  zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  pb_store Gpend (arr_set (ds_pending_buf Y) (16384 + ds_sym_next Y) (wrap8 (wrap16 1))) 65536 (dl_Ab L) (16384 + ds_sym_next Y + 1)
    (wrap8 (Z.shiftr (wrap16 1) 8)) ltac:(reflexivity).
  (* sym_buf[sym_next++] = len *)
  zstep. sl. zstep. zs. sl.
  zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  (* len = match_length - 3; &_length_code; len & 255; ~&_length_code *)
  zstep. zstep. zstep. zstep. zstep.
  try replace (Z.land (ds_match_length Y + -3) 255) with (wrap8 (ds_match_length Y - 3)) by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_match_length Y - 3) < 256) by (apply wrap8_range).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf Y) (16384 + ds_sym_next Y) (wrap8 (wrap16 1))) (16384 + ds_sym_next Y + 1) (wrap8 (Z.shiftr (wrap16 1) 8)))
    65536 (dl_Ab L) (16384 + ds_sym_next Y + 2) (wrap8 (wrap8 (ds_match_length Y - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  (* UBSan: &_length_code + len does not wrap; the entry's shadow (rodata); the code *)
  gD.
  zstep.
  ck3. sl.
  match goal with MIx : mem_inv bsegs _ |- _ =>
    pose proof (u8ro_read bsegs _ Z_LENGTH_CODE (av8 length_code_a 256) (wrap8 (ds_match_length Y - 3)) _ (wa (Z_LENGTH_CODE + wrap8 (ds_match_length Y - 3))) (rod_length_code _ MIx)
                  (av8_nth length_code_a 256 (wrap8 (ds_match_length Y - 3)) ltac:(lia)) ltac:(lia) eq_refl) as RDlc end.
  unfold Z_LENGTH_CODE in RDlc.
  pose proof (length_code_range (wrap8 (ds_match_length Y - 3)) Rlc) as Rcode.
  remember (arr_get length_code_a (wrap8 (ds_match_length Y - 3))) as lcode eqn:Elcode.
  zs. clear RDlc. cbv beta. rewrite (bv8_small lcode) by lia.
  (* dyn_ltree[lcode + 257].Freq++: (lcode + 257) << 2, UBSan's ~(s+212) test, the address, its shadow *)
  zstep. zstep. rewrite ?Z.shiftl_mul_pow2 by lia. try change (2 ^ 2) with 4.
  zstep. rewrite (zb_lxor_ones (dl_As L + 212)) by lia. gD.
  zstep. zstep.
  match goal with |- context [wz ?e] => match e with context [lcode] =>
    replace (wz e) with (wz (dl_As L + 212 + 4 * lcode + 1028)) by (f_equal; lia) end end.
  ck3. sl.
  pose proof (u16arr_read bsegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc Y) (ds_dyn_ltree_dl Y) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc Y) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc Y) (ds_dyn_ltree_dl Y) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc Y) (lcode + 257) + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).

  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (rdist1 Y) mm zp1 zp2 zp3 zresv) end.
  { subst lcode. unfold rdist1. cbv zeta. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRRB, FRMRB, rleB_slots, hufB_saved, gshB; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply HK. exact W2.
Qed.

Lemma rleB_dist2 : forall (Q : machine_state -> Prop) (mb : mem) (Z1 : deflate_state)
    (x1 x5 x10 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb Z1 m zp1 zp2 zp3 zresv ->
  3 <= ds_match_length Z1 <= 258 -> 0 <= ds_lookahead Z1 <= 65536 -> ds_match_length Z1 <= ds_lookahead Z1 ->
  0 <= ds_strstart Z1 -> ds_strstart Z1 + ds_match_length Z1 <= 65536 ->
  0 <= ds_sym_next Z1 < 2^18 -> 0 <= ds_sym_end Z1 < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc Z1) i < 65536) ->
  (ds_sym_next Z1 <> ds_sym_end Z1 -> ERHB Q mb (rdist2 Z1)) ->
  (ds_sym_next Z1 = ds_sym_end Z1 -> ERB9' Q mb RB_FBA (rdist2 Z1)) ->
  evt bsegs Q (MS (rleRB L sp x1 gp tp x5 x10 (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) x12 x13 x14 x15 x16 x17
                         (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31)
                  F (wz RB_D2) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W Rml Rla MLLA Rss Rssml Rsn Rse Rdfc KH KF. winv_intro W.
  unfold ERHB, ERB9, rleRB, gshB, RB_HEAD, RB_FBA in KH, KF. unfold rleRB, gshB, RB_D2.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayA_ranges haI L LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof MB_INs as INs. pose proof MB_ORdc as ORdc. unfold Z_DIST_CODE in ORdc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] m) as MUf.
  open_DST ST. open_A GA. open_D GD. open_ct Gdt.
  pose proof (ln_dtf _ LENS) as Ldtf.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart in QSs.
  unfold Z_DIST_CODE.

  (* &_dist_code, its shadow (rodata, a constant address), _dist_code[0] *)
  zstep. zstep.
  pose proof (ORdc m 148832 (wz (18604 + SHB)) (AM _ MU WM) ltac:(lia) eq_refl) as RDsh.
  ck3. clear RDsh. sl.
  match goal with MIx : mem_inv bsegs _ |- _ =>
    pose proof (u8ro_read bsegs _ Z_DIST_CODE (av8 dist_code_a 512) 0 _ (wa (Z_DIST_CODE + 0)) (rod_dist_code _ MIx)
                  (av8_nth dist_code_a 512 0 ltac:(lia)) ltac:(lia) eq_refl) as RDdc end.
  unfold Z_DIST_CODE in RDdc.
  pose proof (dist_code_range 0 ltac:(lia)) as Rdc30.
  remember (arr_get dist_code_a 0) as dc eqn:Edc.
  zs. clear RDdc. cbv beta. rewrite (bv8_small dc) by lia.
  (* UBSan: dc <= 60; dc << 2; ~(s+2504) test; the address; dyn_dtree[dc].Freq++ *)
  zstep. gD.
  zstep. rewrite ?Z.shiftl_mul_pow2 by lia. try change (2 ^ 2) with 4.
  zstep. rewrite (zb_lxor_ones (dl_As L + 2504)) by lia. gD.
  zstep. zstep.
  match goal with |- context [wz ?e] => match e with context [dc] =>
    replace (wz e) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; lia) end end.
  ck3. sl.
  pose proof (u16arr_read bsegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc Z1) (ds_dyn_dtree_dl Z1) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc Z1) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD. zstep.
  ct_store_fc Gdt (ds_dyn_dtree_fc Z1) (ds_dyn_dtree_dl Z1) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc Z1) dc + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rdfc; lia).
  (* the sym_end test's loads; lookahead - match_length; strstart + match_length; match_length = 0 *)
  zstep. sl.
  ck3. zs. sl.
  zstep. zs. sl.
  zstep. zs. sl.
  zs. zs. zs.
  zstep. sl.
  zs. zstep. zs. zs.

  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (rdist2 Z1) mm zp1 zp2 zp3 zresv) end.
  { subst dc. unfold rdist2. cbv zeta.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRRB, FRMRB, rleB_slots, hufB_saved, gshB; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH ltac:(lia)). exact W2.
  - zstep. eapply (KF ltac:(lia)). exact W2.
Qed.
End M.
