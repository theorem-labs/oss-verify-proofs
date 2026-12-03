(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_asan_malloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 190 of its 214 lines of code are new or changed and 606 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_RlMatch.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZA_trkit ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_defl_iface Z_slowA_defs Z_slowA_pass Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_RlModel DAA_RlDefs DAA_RlKit DAA_RlKit2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.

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

Section M.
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
Local Notation WI := (WINVR L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation ERA' := (ERA L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation ERB' := (ERB L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma M_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Lemma M_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof using LV. apply LV. left. reflexivity. Qed.
Lemma M_ORlc : shz_or RT Σ Z_LENGTH_CODE 256. Proof using AF. apply (shz_or_lits RT AF Σ _ 256 _ acc_lits_length_code); unfold Z_LENGTH_CODE; lia. Qed.
Lemma M_ORdc : shz_or RT Σ Z_DIST_CODE 512. Proof using AF. apply (shz_or_lits RT AF Σ _ 512 _ acc_lits_dist_code); unfold Z_DIST_CODE; lia. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRR, FRMR, rleA_slots, slowA_saved in FRL; cbn [app] in FRL.

Definition RA_D2 : Z := 0x94cb4.

(** the continuation at 0x93e30: a1 = &_dist_code *)
Definition KD1 (Q : machine_state -> Prop) (mb : mem) (Z1 : deflate_state) (j0 j120 : list byte) : Prop :=
  forall (x1 x5 x6 x10 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Z1 m zp1 zp2 zp3 zresv j0 j120 ->
    evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 (wz Z_DIST_CODE) x10 x12 x13 x14 x15 x16 x17 x31) F (wz RA_D2) fc None m (seg_rom asegs)).

Lemma rleA_dist1 : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (j0 j120 : list byte)
    (x1 x5 x6 x10 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv j0 j120 ->
  trip_inv Y -> 3 <= ds_match_length Y -> ds_w_size Y = 32768 -> ds_lit_bufsize Y = 16384 ->
  KD1 Q mb (rdist1 Y) j0 j120 ->
  evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 x10 (wz (ds_match_length Y)) x12 x13 x14 x15 x16 x17 x31) F (wz RA_MATCH) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W SV ML3 WS LBS HK. winv_intro W. unfold KD1, rleRB, rleRA, RA_D2 in HK. unfold rleRB, rleRA, RA_MATCH.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayA_ranges haI L LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof M_INs as INs. pose proof M_INb as INb. pose proof M_ORlc as ORlc. unfold Z_LENGTH_CODE in ORlc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  open_DST ST. open_A GA. open_D GD. open_pend Gpend. open_ct Glt.
  pose proof (ln_pend _ LENS) as Lpend. pose proof (ln_ltf _ LENS) as Lltf.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb. unfold apart, sh_apart in Qsb, Qzb.

  (* sym_buf, sym_next *)
  ck3. zstep. if_false.
  ck3. zs. zstep. if_false.
  zs. zstep. zstep. zs.
  (* sym_buf[sym_next++] = 1 *)
  ck3. zstep. if_false.
  zstep.
  pb_store Gpend (ds_pending_buf Y) 65536 (dl_Ab L) (16384 + ds_sym_next Y) (wrap8 (wrap16 1)) ltac:(reflexivity).
  (* sym_buf[sym_next++] = 0 *)
  zs. zs. zstep. zstep. zs. ck3. zstep. if_false.
  pb_store Gpend (arr_set (ds_pending_buf Y) (16384 + ds_sym_next Y) (wrap8 (wrap16 1))) 65536 (dl_Ab L) (16384 + ds_sym_next Y + 1)
    (wrap8 (Z.shiftr (wrap16 1) 8)) ltac:(reflexivity).
  (* sym_buf[sym_next++] = len *)
  zs. zs. zstep. zstep. zs. ck3. zstep. if_false.
  zstep.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf Y) (16384 + ds_sym_next Y) (wrap8 (wrap16 1))) (16384 + ds_sym_next Y + 1) (wrap8 (Z.shiftr (wrap16 1) 8)))
    65536 (dl_Ab L) (16384 + ds_sym_next Y + 2) (wrap8 (wrap8 (ds_match_length Y - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  (* _length_code[len] *)
  zstep. zstep. zstep.
  replace (Z.land (ds_match_length Y + -3) 255) with (wrap8 (ds_match_length Y - 3)) by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_match_length Y - 3) < 256) by (apply wrap8_range).
  zstep.
  ck3. zstep. if_false.
  match goal with MIx : mem_inv asegs _ |- _ =>
    pose proof (u8ro_read asegs _ Z_LENGTH_CODE (av8 length_code_a 256) (wrap8 (ds_match_length Y - 3)) _ (wa (Z_LENGTH_CODE + wrap8 (ds_match_length Y - 3))) (rod_length_code _ MIx)
                  (av8_nth length_code_a 256 (wrap8 (ds_match_length Y - 3)) ltac:(lia)) ltac:(lia) eq_refl) as RDlc end.
  unfold Z_LENGTH_CODE in RDlc.
  pose proof (length_code_range (wrap8 (ds_match_length Y - 3)) Rlc) as Rcode.
  remember (arr_get length_code_a (wrap8 (ds_match_length Y - 3))) as lcode eqn:Elcode.
  zs. clear RDlc. cbv beta. rewrite (bv8_small lcode) by lia.
  (* dyn_ltree[lcode + 257].Freq++ *)
  zstep. zstep. zstep.
  replace (wz (lcode ≪ 2 + (dl_As L + 212) + 1028)) with (wz (dl_As L + 212 + 4 * lcode + 1028)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  ck3. zstep. if_false.
  pose proof (u16arr_read asegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc Y) (ds_dyn_ltree_dl Y) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc Y) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc Y) (ds_dyn_ltree_dl Y) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc Y) (lcode + 257) + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).

  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (rdist1 Y) mm zp1 zp2 zp3 zresv j0 j120) end.
  { subst lcode. unfold rdist1. cbv zeta. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleA_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. zstep.
  eapply HK. exact W2.
Qed.

Lemma rleA_dist2 : forall (Q : machine_state -> Prop) (mb : mem) (Z1 : deflate_state) (j0 j120 : list byte)
    (x1 x5 x6 x10 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Z1 m zp1 zp2 zp3 zresv j0 j120 ->
  3 <= ds_match_length Z1 <= 258 -> 0 <= ds_lookahead Z1 <= 65536 -> ds_match_length Z1 <= ds_lookahead Z1 ->
  0 <= ds_strstart Z1 -> ds_strstart Z1 + ds_match_length Z1 <= 65536 ->
  0 <= ds_sym_next Z1 < 2^18 -> 0 <= ds_sym_end Z1 < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc Z1) i < 65536) ->
  (ds_sym_next Z1 <> ds_sym_end Z1 -> ERA' Q mb RA_HEAD (rdist2 Z1) j0 j120) ->
  (ds_sym_next Z1 = ds_sym_end Z1 -> ERB' Q mb RA_FBA (rdist2 Z1) j0 j120) ->
  evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 (wz Z_DIST_CODE) x10 x12 x13 x14 x15 x16 x17 x31) F (wz RA_D2) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W Rml Rla MLLA Rss Rssml Rsn Rse Rdfc KH KF. winv_intro W.
  unfold ERA, ERB, rleRB, rleRA, RA_HEAD, RA_FBA in KH, KF. unfold rleRB, rleRA, RA_D2.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayA_ranges haI L LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof M_INs as INs. pose proof M_ORdc as ORdc. unfold Z_DIST_CODE in ORdc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] m) as MUf.
  open_DST ST. open_A GA. open_D GD. open_ct Gdt.
  pose proof (ln_dtf _ LENS) as Ldtf.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart in QSs.
  unfold Z_DIST_CODE.

  (* _dist_code[0]: its shadow address folds to a constant *)
  zstep. zstep.
  pose proof (ORdc m 143328 (wz (17916 + SHB)) (AM _ MU WM) ltac:(lia) eq_refl) as RDsh.
  zstep. clear RDsh. zstep. if_false.
  match goal with MIx : mem_inv asegs _ |- _ =>
    pose proof (u8ro_read asegs _ Z_DIST_CODE (av8 dist_code_a 512) 0 _ (wa (Z_DIST_CODE + 0)) (rod_dist_code _ MIx)
                  (av8_nth dist_code_a 512 0 ltac:(lia)) ltac:(lia) eq_refl) as RDdc end.
  unfold Z_DIST_CODE in RDdc.
  pose proof (dist_code_range 0 ltac:(lia)) as Rdc30.
  remember (arr_get dist_code_a 0) as dc eqn:Edc.
  zs. clear RDdc. cbv beta. rewrite (bv8_small dc) by lia.
  (* dyn_dtree[dc].Freq++ *)
  zstep. zstep. zstep.
  replace (wz (dl_As L + 2504 + dc ≪ 2)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  ck3. zstep. if_false.
  pose proof (u16arr_read asegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc Z1) (ds_dyn_dtree_dl Z1) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc Z1) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD. zstep.
  ct_store_fc Gdt (ds_dyn_dtree_fc Z1) (ds_dyn_dtree_dl Z1) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc Z1) dc + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rdfc; lia).
  (* the sym_end test's loads; lookahead - match_length, match_length = 0, strstart + match_length *)
  ck3. zs. zstep. if_false.
  zstep. zstep. zs. zstep. if_false.
  zstep. zs. zstep. if_false.
  zs. zs. zs.
  zstep. zstep. if_false.
  zs. zstep. zs. zs.

  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (rdist2 Z1) mm zp1 zp2 zp3 zresv j0 j120) end.
  { subst dc. unfold rdist2. cbv zeta.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleA_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH ltac:(lia)). exact W2.
  - zstep. eapply (KF ltac:(lia)). exact W2.
Qed.
End M.
