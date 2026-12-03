(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_fast_lit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 155 of its 172 lines of code are new or changed and 56 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_HfLit.v of this fuzz target, with its module paths changed. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_bkit Z_defl_iface Z_slowA_defs Z_slowA_pass.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_HfDefs DAB_HfKit.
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

Section LT.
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

Definition EHB (Q : machine_state -> Prop) (mb : mem) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (hufRB L sp x1 gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bsegs)).

(** the same at the loop's FLUSH_BLOCK site [HB_FBA], where a5 holds strstart (the arm's stored_len reads it:
    `sll a0,a5,32; srl a0,a0,32; ...; sub a2,a0,a2`) *)
Definition EHBa (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (hufRB L sp x1 gp tp x5 x6 x7 x10 x11 x12 x13 x14 (wz (ds_strstart X)) x16 x17 x26 x28 x29 x30 x31)
                    F (wz HB_FBA) fc None m (seg_rom bsegs)).

Lemma THB_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Lemma THB_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof using LV. apply LV. do 3 right. left. reflexivity. Qed.
Lemma THB_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof using LV. apply LV. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRHB, FRMHB, hufB_slots, hufB_saved, gshB in FRL; cbn [app] in FRL.

Lemma hufB_lit : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv ->
  trip_inv (set_match_length X 0) -> 1 <= ds_lookahead X -> ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  (ds_sym_next X + 3 <> ds_sym_end X -> EHB Q mb HB_HEAD (tlit1 (set_match_length X 0))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> EHBa Q mb (tlit1 (set_match_length X 0))) ->
  evt bsegs Q (MS (hufRB L sp x1 gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_LIT) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W SV LA1 WS LBS KH0 KA0. winv_intro W.
  replace (ds_strstart (tlit1 (set_match_length X 0))) with (ds_strstart X + 1) in KA0 by reflexivity.
  unfold EHB, EHBa, hufRB, gshB, HB_HEAD, HB_FBA in KH0, KA0. unfold hufRB, gshB, HB_LIT in *.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  cbn [ds_strstart ds_lookahead ds_ins_h ds_hash_mask ds_w_mask ds_hash_shift ds_match_length ds_match_start ds_max_lazy_match
       ds_sym_next ds_sym_end ds_window ds_head ds_pending_buf ds_dyn_ltree_fc ds_dyn_dtree_fc ds_w_size ds_lit_bufsize ds_hash_size
       ds_window_size ds_prev ds_lit_bufsize set_match_length] in Rstr, Rsl, Rlook, Rih, Rhm, Rwm, Rhs, Rms, Rlazy, Rsn, Rse, Rwb, Rhb, Rpb, Rlfc, Rdfc.
  clear Rml.
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayA_ranges haI L LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof THB_INs as INs. pose proof THB_INw as INw. pose proof THB_INb as INb.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  open_DST ST. pose proof Gwin as Gwin0. open_A GA. open_D GD. open_win Gwin. open_pend Gpend. open_ct Glt.
  pose proof (ln_pend _ LENS) as Lpend. pose proof (ln_ltf _ LENS) as Lltf.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb. pose proof (la_Ss _ _ LAY) as QSs.
  unfold apart, sh_apart in Qsb, Qzb, QSs.
  pose proof (la_sw _ _ LAY) as Qsw. unfold apart in Qsw.

  (* match_length = 0: ld 72(sp) (its shadow), lb, bnez; ld 80(sp), sw zero *)
  zstep. zstep. sl. zstep. zs.
  (* window[strstart]: the window field's shadow, strstart's shadow and the field, strstart *)
  zstep. zstep. sl.
  zstep. zstep. zs. sl.
  zs. zstep.
  (* UBSan: window + strstart does not wrap, is not null, window is not null *)
  gF. zstep. zstep. zstep. gX. gF.
  ck3. sl.
  zstep. sl.
  ld8 Gwin (ds_window X) 65536 (dl_Aw L) (ds_strstart X) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart X) ltac:(lia)) as Rc.
  clear Gwin LW.
  (* sym_buf[sym_next++] = 0 *)
  zstep. zs. sl.
  zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  pb_store Gpend (ds_pending_buf X) 65536 (dl_Ab L) (16384 + ds_sym_next X) (wrap8 0) ltac:(reflexivity).
  (* sym_buf[sym_next++] = 0 *)
  zstep. sl.
  zstep. zs. sl.
  zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  pb_store Gpend (arr_set (ds_pending_buf X) (16384 + ds_sym_next X) (wrap8 0)) 65536 (dl_Ab L) (16384 + ds_sym_next X + 1) (wrap8 0) ltac:(reflexivity).
  (* sym_buf[sym_next++] = c *)
  zstep. sl.
  zstep. zs. sl.
  zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  remember (arr_get (ds_window X) (ds_strstart X)) as c eqn:Ec.
  assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
  zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (16384 + ds_sym_next X) (wrap8 0)) (16384 + ds_sym_next X + 1) (wrap8 0))
    65536 (dl_Ab L) (16384 + ds_sym_next X + 2) (wrap8 (wrap8 c)) ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).
  (* dyn_ltree[c].Freq++: UBSan's ~(s+212) < 4c test, the address, its shadow *)
  zstep. rewrite (zb_lxor_ones (dl_As L + 212)) by lia. zstep. brF.
  zstep. zstep.
  replace (wz (dl_As L + 212 + c * 4)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; lia).
  ck3. sl.
  pose proof (u16arr_read bsegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * wrap8 c)
                (wz (arr_get (ds_dyn_ltree_fc X) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD. zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).
  (* the sym_end test's loads (sym_next, sym_end), lookahead - 1, strstart + 1 *)
  zstep. sl.
  ck3. zs. sl.
  zstep. zs. sl.
  zs. zstep. zs.
  zstep. sl.
  zs. zstep. zs.

  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (tlit1 (set_match_length X 0)) mm zp1 zp2 zp3 zresv) end.
  { subst c. unfold tlit1. cbv zeta. dsred. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRHB, FRMHB, hufB_slots, hufB_saved, gshB; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | unfold dwin; dsred; exact Gwin0| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH0 ltac:(lia)). exact W2.
  - eapply (KA0 ltac:(lia)). exact W2.
Qed.
End LT.
