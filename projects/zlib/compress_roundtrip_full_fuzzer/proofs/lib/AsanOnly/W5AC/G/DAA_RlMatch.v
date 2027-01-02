(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_RlMatch.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): GzDAA/DAA_RlMatch.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 2cf923c0616923c9afd761498a8b79a8 *)
(** * GzDAA.DAA_RlMatch: deflate_rle's distance-1 match on gzio's ASan image (gzio P2a)

            ..        , _tr_tally_dist(s, 1, match_length - 3), every access behind its shadow check:
    - [rleA_dist1] (to        ): the three sym_buf bytes 1, 0, len and dyn_ltree[_length_code[len] + 257].Freq++,
      the state [DAA_RlModel.rdist1 Y];
    - [rleA_dist2] (from        ): dyn_dtree[_dist_code[0]].Freq++, lookahead - match_length, strstart +
      match_length, match_length = 0, the state [rdist2]; sym_next == sym_end goes on to the loop's FLUSH_BLOCK at
             , anything else back to the loop head.
    The twins of tier 1's [A.Zg_fastA_dist1.fastA_tdist1] / [A.Zg_fastA_dist2.fastA_tdist2], and of the plain
    [GzDA.Rl_match]. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_RlModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlKit2.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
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
Local Notation WI := (WINVR L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation ERA' := (ERA L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation ERB' := (ERB L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma M_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma M_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.
Lemma M_ORlc : shz_or RT Σ Z_LENGTH_CODE 256. Proof. apply (shz_or_lits RT AF Σ _ 256 _ acc_lits_length_code); unfold Z_LENGTH_CODE; lia. Qed.
Lemma M_ORdc : shz_or RT Σ Z_DIST_CODE 512. Proof. apply (shz_or_lits RT AF Σ _ 512 _ acc_lits_dist_code); unfold Z_DIST_CODE; lia. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRR, FRMR, rleA_slots, slowA_saved in FRL; cbn [app] in FRL.

Definition RA_D2 : Z := 0x90964.

(** the continuation at        : a1 = &_dist_code.          1.4 (       ): a0 = &_dist_code, a1 free *)
Definition KD1 (Q : machine_state -> Prop) (mb : mem) (Z1 : deflate_state) (j0 j120 : list byte) : Prop :=
  forall (x1 x5 x6 x11 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Z1 m zp1 zp2 zp3 zresv j0 j120 ->
    evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 (wz Z_DIST_CODE) x11 x12 x13 x14 x15 x16 x17 x31) F (wz RA_D2) fc None m (seg_rom asegs)).

Lemma rleA_dist1 : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (j0 j120 : list byte)
    (x1 x5 x6 x10 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv j0 j120 ->
  trip_inv Y -> 3 <= ds_match_length Y -> ds_w_size Y = wsG -> ds_lit_bufsize Y = lbG ->
  KD1 Q mb (rdist1 Y) j0 j120 ->
  evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 x10 (wz (ds_match_length Y)) x12 x13 x14 x15 x16 x17 x31) F (wz RA_MATCH) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W SV ML3 WS LBS HK. winv_intro W. unfold KD1, rleRB, rleRA, RA_D2 in HK. unfold rleRB, rleRA, RA_MATCH.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _
    & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof M_INs as INs. pose proof M_INb as INb. pose proof M_ORlc as ORlc. unfold Z_LENGTH_CODE in ORlc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  open_DSTAGs ST. open_A GA. open_D GD. open_pendGs Gpend. open_ct Glt.
  pose proof (lnag_pend _ LENS) as Lpend. pose proof (lnag_ltf _ LENS) as Lltf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_sb _ _ _ _ _ LAY) as Qsb. pose proof (lag_zb _ _ _ _ _ LAY) as Qzb. unfold apart, sh_apart in Qsb, Qzb.

  (* sym_buf, sym_next *)
  ck3. zstep. if_false.
  ck3. zs. zstep. if_false.
  zs. zstep. zstep. zs.
  (* sym_buf[sym_next++] = 1 *)
  ck3. zstep. if_false.
  zstep.
  pb_store Gpend (ds_pending_buf Y) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next Y) (wrap8 (wrap16 1)) ltac:(reflexivity).
  (* sym_buf[sym_next++] = 0 *)
  zs. zs. zstep. zstep. zs. ck3. zstep. if_false.
  pb_store Gpend (arr_set (ds_pending_buf Y) (lbG + ds_sym_next Y) (wrap8 (wrap16 1))) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next Y + 1)
    (wrap8 (Z.shiftr (wrap16 1) 8)) ltac:(reflexivity).
  (* sym_buf[sym_next++] = len *)
  zs. zs. zstep. zstep. zs. ck3. zstep. if_false.
  (*         1.4: the GOT load of _length_code is GONE (auipc + ld at 1.3.1         /        ); the table address is
     formed pc-relative AFTER the store (auipc a0; zext.b a1,a1; add a0,a0,-56 =         = Z_LENGTH_CODE), as
            's 1.4 Z_slowA_dist1. *)
  zstep.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf Y) (lbG + ds_sym_next Y) (wrap8 (wrap16 1))) (lbG + ds_sym_next Y + 1) (wrap8 (Z.shiftr (wrap16 1) 8)))
    (4 * lbG) (dl_Ab L) (lbG + ds_sym_next Y + 2) (wrap8 (wrap8 (ds_match_length Y - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  (* _length_code[len] *)
  zstep.
  zstep. zstep.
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
  (*         1.4: no GOT load of _dist_code (1.3.1         /        ); a0 = &_dist_code is formed pc-relative after the
     store (auipc a0; add a0,a0,-772 =         = Z_DIST_CODE) *)
  zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc Y) (ds_dyn_ltree_dl Y) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc Y) (lcode + 257) + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).
  zstep. zstep.

  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (rdist1 Y) mm zp1 zp2 zp3 zresv j0 j120) end.
  { subst lcode. unfold rdist1. cbv zeta. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleA_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply HK. exact W2.
Qed.

Lemma rleA_dist2 : forall (Q : machine_state -> Prop) (mb : mem) (Z1 : deflate_state) (j0 j120 : list byte)
    (x1 x5 x6 x11 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Z1 m zp1 zp2 zp3 zresv j0 j120 ->
  3 <= ds_match_length Z1 <= 258 -> 0 <= ds_lookahead Z1 <= 65536 -> ds_match_length Z1 <= ds_lookahead Z1 ->
  0 <= ds_strstart Z1 -> ds_strstart Z1 + ds_match_length Z1 <= 2 * wsG ->
  0 <= ds_sym_next Z1 < 2^18 -> 0 <= ds_sym_end Z1 < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc Z1) i < 65536) ->
  (ds_sym_next Z1 <> ds_sym_end Z1 -> ERA' Q mb RA_HEAD (rdist2 Z1) j0 j120) ->
  (ds_sym_next Z1 = ds_sym_end Z1 -> ERB' Q mb RA_FBA (rdist2 Z1) j0 j120) ->
  evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 (wz Z_DIST_CODE) x11 x12 x13 x14 x15 x16 x17 x31) F (wz RA_D2) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rml Rla MLLA Rss Rssml Rsn Rse Rdfc KH KF. winv_intro W.
  unfold ERA, ERB, rleRB, rleRA, RA_HEAD, RA_FBA in KH, KF. unfold rleRB, rleRA, RA_D2.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _
    & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof M_INs as INs. pose proof M_ORdc as ORdc. unfold Z_DIST_CODE in ORdc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] m) as MUf.
  open_DSTAGs ST. open_A GA. open_D GD. open_ct Gdt.
  pose proof (lnag_dtf _ LENS) as Ldtf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  unfold Z_DIST_CODE.

  (* _dist_code[0]: its shadow address folds to a constant *)
  zstep. zstep.
  (*         carry fix (          ): the mover moved _dist_code         ->         (       ->       ) but kept its
     shadow 17916 (=        >> 3); at the RT the shadow is        >> 3 = 17820 *)
  pose proof (ORdc m 142688 (wz (17836 + SHB)) (AM _ MU WM) ltac:(lia) eq_refl) as RDsh.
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

  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (rdist2 Z1) mm zp1 zp2 zp3 zresv j0 j120) end.
  { subst dc. unfold rdist2. cbv zeta.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleA_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH ltac:(lia)). exact W2.
  - zstep. eapply (KF ltac:(lia)). exact W2.
Qed.
End M.
Arguments KD1 : clear implicits. Arguments KD1 {ALLOC}.
