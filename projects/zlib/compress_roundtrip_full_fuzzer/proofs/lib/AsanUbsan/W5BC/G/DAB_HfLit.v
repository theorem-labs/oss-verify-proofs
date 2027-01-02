(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_HfLit.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_HfLit.v from live:BOBGzDAB/DAB_HfLit.v, source md5                                  *)
(** * GzDAB.DAB_HfLit — deflate_huff's literal on gzio's combined image B (port-design-2,           )

            ..         ([hufB_lit]): match_length = 0, then _tr_tally_lit on window[strstart] (the three sym_buf
    bytes and the dyn_ltree count), lookahead - 1, strstart + 1 (into a5), every access behind its shadow check,
    every pointer step behind UBSan's wrap / null-transition checks (to the trap [HB_TRAP]) and the dyn_ltree index
    behind its bound check; the state is [tlit1 (set_match_length X 0)].  sym_next == sym_end goes on to the loop's
    FLUSH_BLOCK at [HB_FBA] (a5 = strstart), anything else back to the loop head.  GzDAA.DAA_HfLit's walk with the
    UBSan steps of GzDAB.DAB_RlLit. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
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
  ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflFast2 ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeW
  ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfKit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
(** a shadow check of a fully addressable byte: address (srli, add), the shadow load (0), its branch not taken *)
Ltac shck := zstep; zstep; zstep; zstep; if_false.
(** one UBSan check (a branch to the trap), not taken *)
Ltac utr := ustep HB_TRAP.
(** the pointer checks of p = base + off: p < base, (base <> 0) xor (p = 0), base = 0 *)
Ltac uptr := utr; zstep; zstep; zstep; utr; utr.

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
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVHB L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation EHB' := (EHB L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation EHBa' := (EHBa L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

Lemma HL_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma HL_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma HL_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRHB, FRMHB, hufB_slots, slowA_saved in FRL; cbn [app] in FRL.

Lemma hufB_lit : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv ->
  trip_inv (set_match_length X 0) -> 1 <= ds_lookahead X -> ds_w_size X = wsG -> ds_lit_bufsize X = lbG ->
  (ds_sym_next X + 3 <> ds_sym_end X -> EHB' Q mb HB_HEAD (tlit1 (set_match_length X 0))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> EHBa' Q mb (tlit1 (set_match_length X 0))) ->
  evt bosegs Q (MS (hufRB L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_LIT) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W SV LA1 WS LBS KH0 KA0. winv_intro W.
  replace (ds_strstart (tlit1 (set_match_length X 0))) with (ds_strstart X + 1) in KA0 by reflexivity.
  unfold EHB, EHBa, hufRB, HB_HEAD, HB_FBA in KH0, KA0. unfold hufRB, HB_LIT, wnot in *.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  cbn [ds_strstart ds_lookahead ds_ins_h ds_hash_mask ds_w_mask ds_hash_shift ds_match_length ds_match_start ds_max_lazy_match
       ds_sym_next ds_sym_end ds_window ds_head ds_pending_buf ds_dyn_ltree_fc ds_dyn_dtree_fc ds_w_size ds_lit_bufsize ds_hash_size
       ds_window_size ds_prev ds_lit_bufsize set_match_length] in Rstr, Rsl, Rlook, Rih, Rhm, Rwm, Rhs, Rms, Rlazy, Rsn, Rse, Rwb, Rhb, Rpb, Rlfc, Rdfc.
  clear Rml.
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _
    & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof HL_INs as INs. pose proof HL_INw as INw. pose proof HL_INb as INb.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  open_DSTAGs ST. pose proof Gwin as Gwin0. open_A GA. open_D GD. open_winGs Gwin. open_pendGs Gpend. open_ct Glt.
  pose proof (lnag_pend _ LENS) as Lpend. pose proof (lnag_ltf _ LENS) as Lltf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_sb _ _ _ _ _ LAY) as Qsb. pose proof (lag_zb _ _ _ _ _ LAY) as Qzb. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs.
  unfold apart, sh_apart in Qsb, Qzb, QSs.
  pose proof (lag_sw _ _ _ _ _ LAY) as Qsw. unfold apart in Qsw.

  (* match_length = 0: its shadow (address from sp+72), the store through sp+80 *)
  zstep. zstep. zstep. if_false.
  zstep. zs.
  (* window[strstart]: the shadow of &window (sp+88), the shadow of strstart, window (via sp+96), strstart, the pointer
     checks, the byte's shadow, the shadow of &sym_buf, then c *)
  zstep. zstep. zstep. if_false.
  zstep. zstep. zs. zstep. if_false.
  zs. zstep. uptr.
  shck.
  zstep. zstep. if_false.
  ld8 Gwin (ds_window X) (2 * wsG) (dl_Aw L) (ds_strstart X) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart X) ltac:(lia)) as Rc.
  clear Gwin LW.
  (* sym_buf[sym_next++] = 0: the shadow of &sym_next, sym_buf, sym_next, sym_next + 1 stored, the pointer checks, the
     byte's shadow, the store *)
  zstep. zs. zstep. if_false.
  zs. zstep. zstep. zs. uptr. shck.
  pb_store Gpend (ds_pending_buf X) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X) (wrap8 0) ltac:(reflexivity).
  (* = 0 *)
  zstep. zstep. if_false.
  zstep. zs. zstep. if_false.
  zs. zstep. zstep. zs. uptr. shck.
  pb_store Gpend (arr_set (ds_pending_buf X) (lbG + ds_sym_next X) (wrap8 0)) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X + 1) (wrap8 0) ltac:(reflexivity).
  (* = c *)
  zstep. zstep. if_false.
  zstep. zs. zstep. if_false.
  zs. zstep. zstep. zs. uptr. shck.
  zstep.
  remember (arr_get (ds_window X) (ds_strstart X)) as c eqn:Ec.
  assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (lbG + ds_sym_next X) (wrap8 0)) (lbG + ds_sym_next X + 1) (wrap8 0))
    (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X + 2) (wrap8 (wrap8 c)) ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).
  (* dyn_ltree[c].Freq++: the index bound (~(s + 212) from sp+64 against 4c), &dyn_ltree from sp+56, its shadow *)
  rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
  zstep. utr. zstep. zstep.
  replace (wz (dl_As L + 212 + c * 4)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; lia).
  shck.
  pose proof (u16arr_read bosegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * wrap8 c)
                (wz (arr_get (ds_dyn_ltree_fc X) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD. zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).
  (* the sym_end test's loads (sym_next, sym_end, each behind its shadow), lookahead - 1, strstart + 1 into a5 *)
  zstep. zstep. if_false.
  ck3. zs. zstep. if_false.
  zstep. zs. zstep. if_false.
  zs. zstep. zs.
  zstep. zstep. if_false.
  zs. zstep. zs.

  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (tlit1 (set_match_length X 0)) mm zp1 zp2 zp3 zresv) end.
  { subst c. unfold tlit1. cbv zeta. dsred. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRHB, FRMHB, hufB_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exn_5; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | unfold dwinGs; dsred; exact Gwin0| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH0 ltac:(lia)). exact W2.
  - eapply (KA0 ltac:(lia)). exact W2.
Qed.
End LT.
