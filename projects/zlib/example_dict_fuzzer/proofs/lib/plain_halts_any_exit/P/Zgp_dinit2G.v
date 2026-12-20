(* reloc-zl14c 86f208466f05438bf45065e9ffd778f0 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import Target Driver Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Layout Exit Startup_glue Printf_lib Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Zh_kit Z_kit Z_dview Zp_drep Zp_dkit Printf_pieces Zp_zrd Zp_trees_iface Zgp_dend2 Zp_dinit_kit Zp_dreset Zgp_dinit_pieces Zgp_cfgtab Zgp_dresetG Zgp_dinit_model2 Zgp_dinit_iface2 Zgp_dinit2G_tail.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Deflate RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import HarnessSmall ZApiInst ZTaint.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import BoundPat.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import ZPat.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require F_memset.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Local Notation MP := (OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec.Monad.M PState).

Ltac kill_br K := exfalso; zify_cond K; rewrite ?unsigned_lit, ?signed_wz, ?bv_swrap32_id in K by lia;
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia; change (Z.ones 64) with 18446744073709551615 in K); lia.
Ltac br_taken := first [ if_true | let K := fresh "K" in if_cases K; [ clear K | kill_br K ] ].
Ltac br_fall := first [ if_false | let K := fresh "K" in if_cases K; [ kill_br K | clear K ] ].
Ltac in_owS E := injection E as ->; repeat first [solve [left; reflexivity] | apply in_or_app; right | right].

Lemma ml_cases : forall ml, 1 <= ml <= 9 -> ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9.
Proof. intros ml H. lia. Qed.
Lemma wb_cases : forall w, 9 <= w <= 15 -> w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15.
Proof. intros w H. lia. Qed.
Ltac enum_ml HML := let H := fresh "EM" in
  destruct (ml_cases _ HML) as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]; rewrite ?H; try apply Z_to_bv_eqm; vm_compute; first [reflexivity | (split; [discriminate | reflexivity])].
Ltac enum_wb HWB := let H := fresh "EW" in
  destruct (wb_cases _ HWB) as [H|[H|[H|[H|[H|[H|H]]]]]]; rewrite ?H; try apply Z_to_bv_eqm; vm_compute; first [reflexivity | (split; [discriminate | reflexivity])].

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma jw_zeroW : forall junk off, 0 <= off -> (forall k : Z, off <= k < off + 8 -> nth (Z.to_nat k) junk (Z_to_bv 8 0) = Z_to_bv 8 0) -> jw junk off = wz 0.
Proof.
  intros junk off H0 HZ. unfold jw. f_equal.
  rewrite (init_u64_ole (orc junk) (orc_range junk)). rewrite Z.add_0_r.
  apply ole_zero. intros k Hk. unfold orc. rewrite (HZ k) by lia. reflexivity.
Qed.

Section DINIT_TAIL.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HTRI : tr_init_stmt.
  Local Notation dinit_env_munchH := (dinit_env_munch HBR HFRAME).
  Local Notation dinit_pres_munchH := (dinit_pres_munch HND HBR HBD).
  Local Notation buf_inH := (buf_in HBR).
  Local Notation buf_disjH := (buf_disj HND HBR HBD).
  Local Notation "x ;;- k" := (bind lops x (fun _ => k)) (at level 62, right associativity).

  Definition sx5 (wb ml : Z) (jks : list byte) : deflate_state := s_lbs (s_setup (orc jks) 0%N dinit_cs 1 wb ml) ml.

  Definition G5 (jks jkw jkp jkh jkb : list byte) (k : N) : Z -> Z :=
    match k with 0%N => orc jks | 1%N => orc jkw | 2%N => orc jkp | 3%N => orc jkh | _ => orc jkb end.

  Lemma dinit2G_tailW : forall (lva wba ml st : Z), (lva = -1 \/ 0 <= lva <= 9) -> 8 <= wba <= 15 -> 1 <= ml <= 9 -> 0 <= st <= 4 ->
    let lv := eff_level lva in let wb := eff_wbits wba in
    let ws := Z.shiftl 1 wb in let hs := Z.shiftl 1 (ml + 7) in let lb := Z.shiftl 1 (ml + 6) in
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
         (m : mem) (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (canary : word)
         (ps : bptr) (As : Z) (jks : list byte) (m1 : mem)
         (pw pp ph pb : bptr) (Aw Ap Ah Ab : Z) (jkw jkp jkh jkb : list byte) (mP2 mP3 mP4 mP5 : mem) (st5 : PState) (errv5 : word)
         (dt0 : word) (p30 : list byte) (adl0 resv0 : word)
         (ra0 v50 v51 v52 d51 d52 d53 d54 d55 d56 d57 v53 v54 v55 v56 : word),
    strm_in_frame sp S B -> lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
    lx_env mP5 st5 (([(pb, Ab, lb * 4)] ++ [(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB
           (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv5 canary ->
    lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP5 -> ps_so st5 = ps_so s -> ps_fa st5 = ps_fa s ->
    rw_cells psegs m1 As [CB (Z.to_nat 5968) jks] ->
    (forall k, 8 <= Z.of_nat k < 5968 -> nth k jks (Z_to_bv 8 0) = Z_to_bv 8 0) ->
    rblock_range As 5968 ->
    agree_on (As + 212) (As + 5881) m1 mP5 ->
    BK (Some pw) Aw (2 * ws) mP2 mP5 -> BK (Some pp) Ap (2 * ws) mP3 mP5 -> BK (Some ph) Ah (2 * hs) mP4 mP5 ->
    (rblock_range Aw (2 * ws) /\ rw_cells psegs mP2 Aw [CB (Z.to_nat (2 * ws)) jkw]) ->
    (rblock_range Ap (2 * ws) /\ rw_cells psegs mP3 Ap [CB (Z.to_nat (2 * ws)) jkp]) ->
    (rblock_range Ah (2 * hs) /\ rw_cells psegs mP4 Ah [CB (Z.to_nat (2 * hs)) jkh]) ->
    (rblock_range Ab (lb * 4) /\ rw_cells psegs mP5 Ab [CB (Z.to_nat (lb * 4)) jkb]) ->
    rw_cells psegs mP5 As (dsA_raw (wz S) (jw jks 16) (jw jks 32) (wz 0) (wz Aw) (wz Ap) (wz Ah) (sx5 wb ml jks)
                                   (jp jks 12 4) (jp jks 52 4) (jp jks 73 3) (jp jks 92 4) (jp jks 148 4)) ->
    rw_cells psegs mP5 (As + 5881) (dsD_raw (jw jks 5888) (sx5 wb ml jks) (jp jks 5881 7) (jp jks 5908 4) (jp jks 5938 2) (jp jks 5944 4) (jp jks 5960 4)) ->
    rw_cells psegs mP5 S (zs_raw As ni ai ti no ao to p1 p2 (wz 0) (wz 0) dt0 p30 adl0 resv0) ->
    rw_cells psegs mP5 (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    implM psegs (ret lops (ps, pw, pp, ph, pb)) st5
      (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
      (MS (mkR ra0 (wz (bv_unsigned sp + -80)) gp (wz RATP) v50 v51 v52 (wz S) (wz As) (wz Ab) d51 d52 d53 d54 d55 d56 d57
               (wz st) (wz lv) (wz (As + 5888)) (wz 1) (wz wb) (wz ml) s8 s9 s10 s11 v53 v54 v55 v56)
          F (wz 0x16518) fc None mP5 (seg_rom psegs)).
  Proof.
    intros lva wba ml st Hlva Hwba Hml Hst. cbv zeta. intros until v56. intros SIF LOSP SP16 FRM ENV5 PR5 ESO5 EFA5 CBs HZs BRs AGs5 BKw BKp BKh BUFw BUFp BUFh BUFb GA GD ZS FR.
    set (lv := eff_level lva) in *. set (wb := eff_wbits wba) in *.
    assert (Hlv : 0 <= lv <= 9) by (subst lv; unfold eff_level; destruct (Z.eqb_spec lva (-1)); lia).
    assert (Hwb : 9 <= wb <= 15) by (subst wb; unfold eff_wbits; destruct (Z.eqb_spec wba 8); lia).
    destruct (dinit2G_sizes wb ml Hwb Hml) as (Rws & Rhs & Rlb & Aws & Ahs & Alb).
    set (ws := Z.shiftl 1 wb) in *. set (hs := Z.shiftl 1 (ml + 7)) in *. set (lb := Z.shiftl 1 (ml + 6)) in *.
    pose proof ENV5 as (HP5 & _ & ZLS & _ & _ & AUX & SPB & B63 & STK & CEIL & GLO & ERRC & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof SIF as SIF'. unfold strm_in_frame, ZS_SIZEOF in SIF'. pose proof LOSP as LOSP'. unfold Z_DEFLATEINIT_STACK, RMALLOC_STACK in LOSP'.
    pose proof GLO as GLO'. unfold GLOBALS_TOP in GLO'.
    assert (E80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
    rewrite E80 in STK, SPB.
    destruct BRs as (BRs1 & BRs2 & _ & BRs3 & BRs4).
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
    assert (INs : In (ps, As, 5968) ((([(pb, Ab, lb * 4)] ++ [(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) ++ LB))
      by (apply in_or_app; left; apply in_or_app; right; left; reflexivity).
    unfold zs_raw, zs_pub in ZS. cbn [app] in ZS. unfold dsA_raw, sx5 in GA. unfold dsD_raw, sx5 in GD.
    cbn [s_lbs s_setup set_status set_wrap set_gzhead set_w_bits set_w_size set_w_mask set_hash_bits set_hash_size set_hash_mask set_hash_shift set_high_water set_lit_bufsize
         ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match
         ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water] in GA, GD.
    fold ws in GA. fold hs in GA. fold lb in GA. fold lb in GD.
    unfold MallocRep.wz, Z_ZCALLOC, Z_ZCFREE in ZS.
    pose proof (munch_refl (WI S As) mP5) as MU5. pose proof (wmono_refl psegs mP5) as WM5. unfold WI in MU5.
    unfold implM. iprefix.
    zs. zs. zs. zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mF end.
    assert (MIF : mem_inv psegs mF) by eassumption.
    assert (ENVF : lx_env mF st5 (([(pb, Ab, lb * 4)] ++ [(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB
                          (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv5 canary)
      by (eapply (dinit_env_munchH mP5 mF); [exact ENV5| exact MU5| exact WM5| exact MIF| exact INs| rewrite E80; lia| lia| lia| lia]).
    assert (PRF : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mF)
      by (eapply (dinit_pres_munchH LB _ m mP5 mF st5 (([(pb, Ab, lb * 4)] ++ [(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]));
          [exact PR5| exact MU5| exact WM5| exact HP5| apply in_or_app; right; left; reflexivity| lia]).

    destruct BUFw as ((BRw1 & BRw2 & _ & BRw3 & BRw4) & CBw). destruct BUFp as ((BRp1 & BRp2 & _ & BRp3 & BRp4) & CBp).
    destruct BUFh as ((BRh1 & BRh2 & _ & BRh3 & BRh4) & CBh). destruct BUFb as ((BRb1 & BRb2 & _ & BRb3 & BRb4) & CBb).
    assert (EUw : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia). assert (EUp : bv_unsigned (wz Ap) = Ap) by (apply unsigned_lit; lia).
    assert (EUh : bv_unsigned (wz Ah) = Ah) by (apply unsigned_lit; lia). assert (EUb : bv_unsigned (wz Ab) = Ab) by (apply unsigned_lit; lia).
    zs. if_false.
    zs. zs. if_false.
    zs. zs. if_false.
    zs. if_false.

    do 9 zs.
    zstep. replace (le1 (wz 8)) with [Z_to_bv 8 8] by (vm_compute; reflexivity). mem_after_store.
    zs.
    do 10 zs. zs. zs.
    release_frame FR STK (bv_unsigned sp).
    cbn [oadr] in GA.
    cbn [oblk app] in HP5.

    assert (SEP : apart As 5968 Aw (2 * ws) /\ apart As 5968 Ap (2 * ws) /\ apart As 5968 Ah (2 * hs) /\ apart As 5968 Ab (lb * 4)
                  /\ apart Aw (2 * ws) Ap (2 * ws) /\ apart Aw (2 * ws) Ah (2 * hs) /\ apart Aw (2 * ws) Ab (lb * 4)
                  /\ apart Ap (2 * ws) Ah (2 * hs) /\ apart Ap (2 * ws) Ab (lb * 4) /\ apart Ah (2 * hs) Ab (lb * 4)).
    { unfold apart.
      pose proof (fun b1 b2 (I1 : In b1 [(pb, Ab, lb * 4)]) I2 => heap_sep st5 [(pb, Ab, lb * 4)] _ mP5 b1 b2 HND HBD HP5 I1 I2) as X1.
      pose proof (fun b1 b2 (I1 : In b1 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs)]) I2 => heap_sep st5 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs)] _ mP5 b1 b2 HND HBD HP5 I1 I2) as X2.
      pose proof (fun b1 b2 (I1 : In b1 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs); (pp, Ap, 2 * ws)]) I2 =>
                    heap_sep st5 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs); (pp, Ap, 2 * ws)] _ mP5 b1 b2 HND HBD HP5 I1 I2) as X3.
      pose proof (fun b1 b2 (I1 : In b1 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs); (pp, Ap, 2 * ws); (pw, Aw, 2 * ws)]) I2 =>
                    heap_sep st5 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs); (pp, Ap, 2 * ws); (pw, Aw, 2 * ws)] _ mP5 b1 b2 HND HBD HP5 I1 I2) as X4.
      pose proof (X1 _ (ph, Ah, 2 * hs) (or_introl eq_refl) (or_introl eq_refl)) as Y1.
      pose proof (X1 _ (pp, Ap, 2 * ws) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as Y2.
      pose proof (X1 _ (pw, Aw, 2 * ws) (or_introl eq_refl) (or_intror (or_intror (or_introl eq_refl)))) as Y3.
      pose proof (X1 _ (ps, As, 5968) (or_introl eq_refl) (or_intror (or_intror (or_intror (or_introl eq_refl))))) as Y4.
      pose proof (X2 (ph, Ah, 2 * hs) (pp, Ap, 2 * ws) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as Y5.
      pose proof (X2 (ph, Ah, 2 * hs) (pw, Aw, 2 * ws) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as Y6.
      pose proof (X2 (ph, Ah, 2 * hs) (ps, As, 5968) (or_intror (or_introl eq_refl)) (or_intror (or_intror (or_introl eq_refl)))) as Y7.
      pose proof (X3 (pp, Ap, 2 * ws) (pw, Aw, 2 * ws) (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl)) as Y8.
      pose proof (X3 (pp, Ap, 2 * ws) (ps, As, 5968) (or_intror (or_intror (or_introl eq_refl))) (or_intror (or_introl eq_refl))) as Y9.
      pose proof (X4 (pw, Aw, 2 * ws) (ps, As, 5968) (or_intror (or_intror (or_intror (or_introl eq_refl)))) (or_introl eq_refl)) as Y10.
      cbn [blk_addr blk_size fst snd] in Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8, Y9, Y10. clear - Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 Y9 Y10. lia. }
    destruct SEP as (Qsw & Qsp & Qsh & Qsb & Qwp & Qwh & Qwb & Qph & Qpb & Qhb).

    assert (LAY : dlay_ok (dinit2_L S As Aw Ap Ah Ab wb ml)).
    { unfold dinit2_L. fold ws. fold hs. fold lb. constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_ws dl_hs dl_lb].
      - exact Rws. - exact Rhs. - exact Rlb. - exact (conj Aws (conj Ahs Alb)).
      - unfold blk_ok. clear - BRs1 BRs2 BRs3 BRs4. lia.
      - unfold blk_ok. clear - BRw1 BRw2 BRw3 BRw4. lia.
      - unfold blk_ok. clear - BRp1 BRp2 BRp3 BRp4. lia.
      - unfold blk_ok. clear - BRh1 BRh2 BRh3 BRh4. lia.
      - unfold blk_ok. clear - BRb1 BRb2 BRb3 BRb4. lia.
      - clear - SIF' B63 RSP LOSP' CEIL. lia.
      - exact Qsw. - exact Qsp. - exact Qsh. - exact Qsb. - exact Qwp. - exact Qwh. - exact Qwb. - exact Qph. - exact Qpb. - exact Qhb.
      - unfold apart. clear - SIF' LOSP' CEIL BRs3. lia.
      - unfold apart. clear - SIF' LOSP' CEIL BRw3. lia.
      - unfold apart. clear - SIF' LOSP' CEIL BRp3. lia.
      - unfold apart. clear - SIF' LOSP' CEIL BRh3. lia.
      - unfold apart. clear - SIF' LOSP' CEIL BRb3. lia. }
    remember (dinit2_L S As Aw Ap Ah Ab wb ml) as L eqn:EL.

    assert (ENVJ : lx_env m0 st5 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs); (pp, Ap, 2 * ws); (pw, Aw, 2 * ws); (ps, As, 5968)] LB
                          (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv5 canary).
    { eapply (dinit_env_munchH mP5 m0); [exact ENV5| unfold WI; exact MU5| exact WM5| exact MIF| exact INs| rewrite E80; lia| lia| lia| lia]. }
    assert (PRJ : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m m0).
    { eapply (dinit_pres_munchH LB _ m mP5 m0 st5 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs); (pp, Ap, 2 * ws); (pw, Aw, 2 * ws); (ps, As, 5968)]);
        [exact PR5| unfold WI; exact MU5| exact WM5| exact HP5| right; right; right; right; left; reflexivity| lia]. }
    pose proof ENVJ as (_ & _ & ZLSJ & _). pose proof (relro_clean_of_zl _ ZLSJ) as RCJ.

    assert (AGJ : agree_on (As + 212) (As + 5881) m1 m0)
      by (eapply (dinit_ags_munch m1 mP5 m0 S As); [exact AGs5| unfold WI; exact MU5| exact WM5| lia| lia| lia]).
    assert (AGw : agree_on Aw (Aw + 2 * ws) mP2 m0).
    { eapply agree_on_trans; [exact (BKw pw eq_refl)|]. apply (agree_on_of_munch _ _ _ _ _ MU5 WM5); [lia| lia|]. cbn [disjoint_from]. clear - Qsw SIF' LOSP' CEIL BRw3 RSP. unfold apart in Qsw. lia. }
    assert (AGp : agree_on Ap (Ap + 2 * ws) mP3 m0).
    { eapply agree_on_trans; [exact (BKp pp eq_refl)|]. apply (agree_on_of_munch _ _ _ _ _ MU5 WM5); [lia| lia|]. cbn [disjoint_from]. clear - Qsp SIF' LOSP' CEIL BRp3 RSP. unfold apart in Qsp. lia. }
    assert (AGh : agree_on Ah (Ah + 2 * hs) mP4 m0).
    { eapply agree_on_trans; [exact (BKh ph eq_refl)|]. apply (agree_on_of_munch _ _ _ _ _ MU5 WM5); [lia| lia|]. cbn [disjoint_from]. clear - Qsh SIF' LOSP' CEIL BRh3 RSP. unfold apart in Qsh. lia. }
    assert (AGb : agree_on Ab (Ab + lb * 4) mP5 m0).
    { apply (agree_on_of_munch _ _ _ _ _ MU5 WM5); [lia| lia|]. cbn [disjoint_from]. clear - Qsb SIF' LOSP' CEIL BRb3 RSP. unfold apart in Qsb. lia. }

    remember (init_u64 (orc jks) 32 0 - Ab) as po eqn:Epo.
    assert (ST : DSTi m0 L (spre2G (G5 jks jkw jkp jkh jkb) po wb ml lv st)).
    { pose proof (recast_Bi m1 As jks 0%N dinit_cs CBs) as GB. pose proof (recast_C m1 As jks 0%N dinit_cs CBs) as GC.
      pose proof (recast_lt m1 As jks 0%N dinit_cs CBs) as Glt. pose proof (recast_dt m1 As jks 0%N dinit_cs CBs) as Gdt.
      pose proof (recast_bt m1 As jks 0%N dinit_cs CBs) as Gbt. pose proof (recast_blc m1 As jks 0%N dinit_cs CBs) as Gblc.
      pose proof (recast_heap m1 As jks 0%N dinit_cs CBs) as Gheap. pose proof (recast_dep m1 As jks 0%N dinit_cs CBs) as Gdep.
      pose proof (recast_bytes mP2 Aw jkw (2 * ws) CBw ltac:(lia)) as Gwin. pose proof (recast_ush mP3 Ap jkp ws CBp ltac:(lia)) as Gprev.
      pose proof (recast_ush mP4 Ah jkh hs CBh ltac:(lia)) as Ghead. pose proof (recast_bytes mP5 Ab jkb (lb * 4) CBb ltac:(lia)) as Gpend.
      replace (Z.shiftl lb 2) with (lb * 4) in GA by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity). change MIN_MATCH with 3 in GA.
      replace (Z.shiftl lb 1 + lb + -3) with ((lb - 1) * 3) in GD by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 1) with 2; lia).
      unfold jw in GA. subst L. constructor.
      - abstract (do 5 eexists; rewrite spre2G_A_cells; cbn [dinit2_L dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_ws dl_hs dl_lb G5]; close_cells GA).
      - abstract (do 9 eexists; rewrite spre2G_Bi_cells; unfold s_raw; cbn [dinit2_L dl_As G5]; eapply (Z_dview.rw_cells_agree m1 m0); [exact GB| lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 72 by reflexivity end; eapply agree_on_sub; [exact AGJ| lia| lia]]).
      - abstract (unfold dsC; rewrite spre2G_C_cells; unfold s_raw; cbn [dinit2_L dl_As G5]; eapply (Z_dview.rw_cells_agree m1 m0); [exact GC| lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 8 by reflexivity end; eapply agree_on_sub; [exact AGJ| lia| lia]]).
      - abstract (do 5 eexists; rewrite spre2G_D_cells; cbn [dinit2_L dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_ws dl_hs dl_lb G5]; close_cells GD).
      - abstract (apply spre2G_lt; unfold s_raw; cbn [G5]; apply (dlt_agree m1 m0 _ _ Glt); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_dt; unfold s_raw; cbn [G5]; apply (ddt_agree m1 m0 _ _ Gdt); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_bt; unfold s_raw; cbn [G5]; apply (dbt_agree m1 m0 _ _ Gbt); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_blc; unfold s_raw; cbn [G5]; apply (dblc_agree m1 m0 _ _ Gblc); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_heap; unfold s_raw; cbn [G5]; apply (dheap_agree m1 m0 _ _ Gheap); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_dep; unfold s_raw; cbn [G5]; apply (ddep_agree m1 m0 _ _ Gdep); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_win; [reflexivity|]; cbn [dinit2_L dl_Aw dl_ws G5]; eapply (Z_dview.u8arr_agree mP2 m0); [exact Gwin| rewrite av8_length; rewrite Z2Nat.id by lia; exact AGw]).
      - abstract (apply spre2G_prev; [reflexivity|]; cbn [dinit2_L dl_Ap dl_ws G5]; eapply (Z_dview.u16arr_agree mP3 m0); [exact Gprev| rewrite av16_length; rewrite Z2Nat.id by lia; exact AGp]).
      - abstract (apply spre2G_head; [reflexivity|]; cbn [dinit2_L dl_Ah dl_hs G5]; eapply (Z_dview.u16arr_agree mP4 m0); [exact Ghead| rewrite av16_length; rewrite Z2Nat.id by lia; exact AGh]).
      - abstract (apply spre2G_pend; [reflexivity|]; cbn [dinit2_L dl_Ab dl_lb G5]; eapply (Z_dview.u8arr_agree mP5 m0); [exact Gpend| rewrite av8_length; rewrite Z2Nat.id by lia; exact AGb]).
      - apply spre2G_dlens; cbn [dinit2_L dl_ws dl_hs dl_lb]; [lia| lia| reflexivity| reflexivity| reflexivity].
      - exact LAY. }
    destruct (spre2G_facts (G5 jks jkw jkp jkh jkb) po wb ml lv st) as (Fchk & Fwrap & Flev & Fws & Fhs).
    assert (HM0 : ds_matches (spre2G (G5 jks jkw jkp jkh jkb) po wb ml lv st) = 0).
    { change (ds_matches (spre2G (G5 jks jkw jkp jkh jkb) po wb ml lv st)) with (init_u32 (orc jks) 5928 0).
      rewrite (init_u32_ole (orc jks) (orc_range jks)), Z.mul_0_r, Z.add_0_r.
      apply ole_zero. intros k Hk. unfold orc. rewrite HZs by lia. reflexivity. }
    eapply evt_mono.
    { eapply (deflateResetG_spec HTRI L (spre2G (G5 jks jkw jkp jkh jkb) po wb ml lv st) ni ai ti no ao to p1 p2 (wz 0) (wz 0) dt0 p30 adl0 resv0 lo).
      - exact ST.
      - subst L. unfold zs_raw, zs_pub. cbn [app dinit2_L dl_S dl_As]. exact ZS.
      - exact RCJ.
      - exact Fchk.
      - rewrite Fwrap. lia.
      - rewrite Flev. exact Hlv. - rewrite Fws. subst L. reflexivity. - rewrite Fhs. subst L. reflexivity. - exact HM0. - reflexivity.
      - exact STK.
      - subst L. unfold dlay_below. cbn [dinit2_L dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_ws dl_hs dl_lb]. clear - SIF' LOSP' CEIL GLO' BRs3 BRw3 BRp3 BRh3 BRb3. lia.
      - unfold Z_DRESET_STACK. clear - LOSP'. lia.
      - exact MIF.
      - subst L. reflexivity. }
    intros ms' POST. cbv beta.
    destruct POST as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & EA0 & ZS' & ST').
    rewrite dinit2G_state_eq in ST'.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm st5 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
    cbn [ret lops Target.ops]. apply implM_ret. apply evt_done.
    unfold deflateInit2_postG2. do 15 eexists. exists F, fc, m'.
    split; [reflexivity|]. cbv beta iota.
    exists As, Aw, Ap, Ah, Ab, (G5 jks jkw jkp jkh jkb).
    cbv zeta. fold lv. fold wb. rewrite <- EL.
    subst L. cbn [dinit2_L dl_S dl_As dl_Ah dl_hs] in MU'. cbn [dinit2_L dl_S dl_As] in ZS'.

    assert (LBR : forall bx, In bx LB -> blk_addr bx + blk_size bx <= lo
                                    /\ (blk_addr bx + blk_size bx <= As \/ As + 5968 <= blk_addr bx) /\ (blk_addr bx + blk_size bx <= Ah \/ Ah + 2 * hs <= blk_addr bx)).
    { intros bx Hb. pose proof (HBR _ _ _ bx HP5 ltac:(do 5 right; exact Hb)) as (_ & _ & _ & X1 & _).
      pose proof (heap_sep st5 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs); (pp, Ap, 2 * ws); (pw, Aw, 2 * ws); (ps, As, 5968)] LB mP5 (ps, As, 5968) bx HND HBD HP5
                    ltac:(do 4 right; left; reflexivity) Hb) as X2.
      pose proof (heap_sep st5 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs); (pp, Ap, 2 * ws); (pw, Aw, 2 * ws); (ps, As, 5968)] LB mP5 (ph, Ah, 2 * hs) bx HND HBD HP5
                    ltac:(right; left; reflexivity) Hb) as X3.
      cbn [blk_addr blk_size fst snd] in X2, X3. clear - X1 X2 X3 CEIL. lia. }

    assert (ENVE : lx_env m' st5 [(pb, Ab, lb * 4); (ph, Ah, 2 * hs); (pp, Ap, 2 * ws); (pw, Aw, 2 * ws); (ps, As, 5968)] LB sp (wz RATP) B lo errv5 canary).
    { eapply (lx_env_munch _ m0 m'); [exact HFRAME| exact ENVJ| exact MU'| exact WM'| exact MI'| exact STK'| clear - SIF'; lia| |].
      - constructor; [left; cbn [fst]; clear - CEIL; lia|].
        constructor; [left; cbn [fst]; clear - CEIL SIF' LOSP'; lia|].
        constructor; [right; right; exists (ps, As, 5968); split; [do 4 right; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]|].
        constructor; [right; right; exists (ph, Ah, 2 * hs); split; [right; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]| constructor].
      - intros a Ha. cbn [outside fst snd]. clear - Ha SIF' LOSP' CEIL GLO' BRs3 BRh3 BRs4 BRh4 B63 RSP.
        split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    split.
    { unfold lx_post_env. unfold zd_blocks. cbn [dinit2_L dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_ws dl_hs dl_lb]. split; [exists errv5; exact ENVE|]. split; [exact FRM|]. split; [| split; [exact ESO5| exact EFA5]].
      eapply lx_pres_trans; [exact PRJ|]. eapply lx_pres_of_munch; [exact MU'| exact WM'|].
      intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [rin_ivs fst snd] in NX; unfold ZS_SIZEOF in NX; cbn [outside fst snd].
      - clear - NX Ha SIF' LOSP' CEIL BRs3 BRh3. split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]].
      - destruct (LBR bx Hb) as (Y1 & Y2 & Y3). clear - NX Hr Y1 Y2 Y3 SIF' LOSP' CEIL. split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]].
      - clear - NX Ha GLO' SIF' LOSP' CEIL BRs4 BRh4. split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    split; [rewrite EA0; unfold wint, ZApi.Z_OK, MallocRep.wz; apply bv_eq; reflexivity|].
    unfold zs_raw in ZS'. apply Startup_glue.rw_cells_app in ZS'. destruct ZS' as [ZP ZQ].
    split; [exact ZP|].
    split.
    -
      split; [| exact ST']. unfold dzq. cbn [zs_msg zs_data_type zs_adler zsG]. exists p30, resv0.
      unfold zs_priv_cells. cbn [dinit2_L dl_S dl_As].
      lazymatch type of ZQ with rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 in ZQ by reflexivity end.
      close_cells ZQ.
    - unfold dlay_ceil. cbn [dinit2_L dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_ws dl_hs dl_lb]. clear - BRs3 BRw3 BRp3 BRh3 BRb3. lia.
  Qed.
End DINIT_TAIL.

Section DINITG.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HTRI : tr_init_stmt.
  Local Notation dinit_env_munchH := (dinit_env_munch HBR HFRAME).
  Local Notation dinit_pres_munchH := (dinit_pres_munch HND HBR HBD).
  Local Notation buf_inH := (buf_in HBR).
  Local Notation buf_disjH := (buf_disj HND HBR HBD).

  Lemma dinit_mzalloc : forall {A : Type} (K : bptr -> MP A) (POST : A -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LBc : list block) (items size n lo B : Z) (errv : word),
    RHEAP s LBc m ->
    rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RMALLOC_STACK ->
    rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m -> tp = Z_to_bv 64 RATP ->
    a1 = wz items -> a2 = wz size -> n = items * size -> 0 <= items < 2^31 -> 0 <= size < 2^31 -> items * size < 2^32 ->
    (forall (p : bptr) (s' : PState) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (errv' : word),
       mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' (errno_addr tp) [C4 errv'] -> rauxv_ok m' B ->
       rheap_pres LBc (bv_unsigned sp) m m' -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
       (exists Ab junk, a0' = wz Ab /\ rblock_range Ab n /\ RHEAP s' ((p, Ab, n) :: LBc) m' /\ rw_cells psegs m' Ab [CB (Z.to_nat n) junk]) ->
       implM psegs (K p) s' POST
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implM psegs (bind lops (must_mallocP n) K) s POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ZCALLOC) fc None m (seg_rom psegs)).
  Proof using MALLOC.
    intros until errv. intros HP AUX SPB STK CEIL LOSP ERRC MI TP E1 E2 EN RI RS RN KONT.
    unfold must_mallocP. apply implM_bind_assoc.
    eapply (dinit_zalloc MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s LBc items size n lo B errv);
      [ exact HP | exact AUX | exact SPB | exact STK | exact CEIL | exact LOSP | exact ERRC | exact MI | exact TP | exact E1 | exact E2 | exact EN | exact RI | exact RS | exact RN | ].
    intros r s' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' errv' MI' ST' ERR' AUX' HPR' EFA' ESO' RES.
    destruct r as [p|].
    - cbv beta iota. apply implM_retb. eapply KONT; eassumption.
    - cbv beta iota. cbn [bind lops Target.ops unreachable]. apply implM_unr.
  Qed.

  Definition WZ (As : Z) : list ivl := [(As + 8, As + 5968)].

  Lemma dinit_env_munchZ : forall m m' st OW LB (sp' : word) B lo errv canary As ps,
    lx_env m st OW LB sp' (wz RATP) B lo errv canary -> munch (WZ As) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    In (ps, As, 5968) (OW ++ LB) -> As + 5968 <= lo -> lo <= B ->
    lx_env m' st OW LB sp' (wz RATP) B lo errv canary.
  Proof.
    intros m m' st OW LB sp' B lo errv canary As ps ENV MU WM MI' IN LA LB'.
    pose proof ENV as (HP & _ & _ & _ & _ & _ & SPB & _ & STK & CEIL & GLO & _).
    pose proof (HBR _ _ _ _ HP IN) as (R1 & _ & _ & R2 & IMG). cbn [blk_addr blk_size fst snd] in R1, R2, IMG.
    unfold GLOBALS_TOP in GLO.
    assert (STK' : stk psegs m' lo (bv_unsigned sp')).
    { eapply (stk_transport_disjoint psegs (WZ As) m m' lo (bv_unsigned sp')); [exact STK| exact MU| exact WM|].
      unfold WZ. cbn [disjoint_from]. lia. }
    eapply (lx_env_munch (WZ As) m m'); [exact HFRAME| exact ENV| exact MU| exact WM| exact MI'| exact STK'| exact SPB| |].
    - unfold WZ. constructor; [right; right; exists (ps, As, 5968); split; [exact IN| cbn [blk_addr blk_size fst snd]; lia]| constructor].
    - intros a Ha. unfold WZ. cbn [outside fst snd]. split; [lia| exact I].
  Qed.

  Lemma dinit_pres_munchZ : forall LB SP m0 m m' st OW S As ps,
    lx_pres LB SP [(S, S + 112)] m0 m -> munch (WZ As) m m' -> wmono psegs m m' ->
    RHEAP st (OW ++ LB) m -> In (ps, As, 5968) OW -> As + 5968 <= SP ->
    lx_pres LB SP [(S, S + 112)] m0 m'.
  Proof.
    intros LB SP m0 m m' st OW S As ps PR MU WM HP IN LS.
    eapply lx_pres_trans; [exact PR|]. eapply lx_pres_of_munch; [exact MU| exact WM|].
    pose proof (HBR _ _ _ _ HP (in_or_app _ _ _ (or_introl IN))) as (R1 & _ & _ & R2 & IMG). cbn [blk_addr blk_size fst snd] in R1, R2, IMG.
    intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [rin_ivs fst snd] in NX; unfold WZ; cbn [outside fst snd]; (split; [|exact I]); try lia.
    all: pose proof (heap_sep st OW LB m (ps, As, 5968) bx HND HBD HP IN Hb) as SEP; cbn [blk_addr blk_size fst snd] in SEP; lia.
  Qed.
  Theorem deflateInit2_proofG2 : forall lva wba ml st : Z,
    (lva = -1 \/ 0 <= lva <= 9) -> 8 <= wba <= 15 -> 1 <= ml <= 9 -> 0 <= st <= 4 -> deflateInit2_stmtG2 lva wba ml st.
  Proof using HTRI HFRAME HBD HBR HND MALLOC.
    intros lva wba ml st Hlva Hwba Hml Hst. unfold deflateInit2_stmtG2. intros until canary. intros ENV ZS SIF LOSP SP16 FRM -> -> -> -> -> -> -> ->.
    pose proof ENV as (HP & _ & ZLS & _ & _ & AUX & SPB & B63 & STK & CEIL & GLO & ERRC & TP & MI). cbn [app] in HP.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    subst tp. unfold errno_addr in ERRC.
    unfold Z_DEFLATEINIT_STACK, RMALLOC_STACK in LOSP. unfold strm_in_frame, ZS_SIZEOF in SIF.
    assert (LBR : forall bx, In bx LB -> blk_addr bx + blk_size bx <= lo).
    { intros bx Hb. pose proof (HBR _ _ _ bx HP Hb) as (_ & _ & _ & X1 & _). lia. }
    pose proof GLO as GLO'. unfold GLOBALS_TOP in GLO'.
    pose proof (got_zalloc_relro _ (relro_clean_of_zl _ ZLS)) as GOT.
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (E80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
    unfold zs_pub in ZS. cbn [app] in ZS.
    destruct (zs_tail_recast m S [C8 (Zlib_iface.wz ni); C4 (Zlib_iface.wz ai); CB 4 p1; C8 (Zlib_iface.wz ti); C8 (Zlib_iface.wz no); C4 (Zlib_iface.wz ao); CB 4 p2;
                                  C8 (Zlib_iface.wz to); C8 jmsg; C8 jstate; C8 (Zlib_iface.wz 0); C8 (Zlib_iface.wz 0); C8 (Zlib_iface.wz 0)] jrest ZS) as (dt0 & p30 & adl0 & resv0 & ZS').
    clear ZS. rename ZS' into ZS. cbn [app] in ZS.
    pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m) as MU. pose proof (wmono_refl psegs m) as WM.

    destruct (dinit2G_sizes (eff_wbits wba) ml ltac:(unfold eff_wbits; destruct (Z.eqb_spec wba 8); lia) Hml) as (Rws & Rhs & Rlb & Aws & Ahs & Alb).
    unfold dinit_prog2.
    unfold implM. iprefix. unfold Z_DEFLATEINIT2_, A_ZVERSION, ZS_SIZEOF, wint, MallocRep.wz in *.
    assert (RLV : - 2^31 <= lva < 2^31) by lia. assert (RWB : - 2^31 <= wba < 2^31) by lia. assert (RML : - 2^31 <= ml < 2^31) by lia. assert (RST : - 2^31 <= st < 2^31) by lia.
    rewrite ?(Z.mod_small wba (2^64)) by lia. rewrite ?(Z.mod_small ml (2^64)) by lia. rewrite ?(Z.mod_small st (2^64)) by lia.

    carve_frame 80%nat STK.
    do 11 zstep. (* 1.4: + sd s8,0(sp) *)
    zstep. zstep. zstep. if_false.
    zstep. zstep. if_false.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      let bs := eval vm_compute in (option.default [] (image_bytes psegs 0x103f5 1)) in
      assert (VER : ro_cells psegs mm 0x103f5 [CB (length bs) bs])
        by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
    cbn [length] in VER.
    zstep. zstep. zstep. if_false.
    zstep. zstep. if_false.

    zs. zs. zs. if_true.
    zs. zs. zs. zs. zs. zs. if_false.
    zs. zs. zs. zs. zs.

    lazymatch goal with |- evt _ ?Q (MS _ ?FF _ ?fcx _ ?mm ?ro) =>
      assert (JN : forall lv, lv = eff_level lva ->
                evt psegs Q (MS (mkR ra (wz (bv_unsigned sp + -80)) gp (wz RATP) (wz S) (wz 112) t2 s0 s1 (wz (-2)) (wz lv) (wz 8) (wz wba) (wz ml) (wz st)
                                 (wz 107836) (wz (-1)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FF (wz 0x16330) fcx None mm ro)) end.
    2:{ destruct Hlva as [Elva|Hlv].
        - subst lva. if_false. zs. zstep. br_taken. apply (JN 6). reflexivity.
        - rewrite (Z.mod_small lva (2^64)) by lia. br_taken. zstep. br_fall. apply (JN lva). unfold eff_level; destruct (Z.eqb_spec lva (-1)); lia. }
    intros lv Elv.
    assert (Hlv : 0 <= lv <= 9) by (subst lv; unfold eff_level; destruct (Z.eqb_spec lva (-1)); lia).
    assert (RLVe : - 2^31 <= lv < 2^31) by lia.

    zs. zstep. br_taken.
    zs. zs. zs. zstep. br_fall.
    zs. zstep. br_fall.
    zs. zstep. br_fall.
    zs. zs. zstep. br_fall.
    zs. zs. zstep. br_fall.
    zs. zs. zs. rewrite Z.land_0_r. zstep. br_fall.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    clear GOT VER.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ENV0 : lx_env mm s [] LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv canary) end.
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (S, S + 112)] m _); [exact HFRAME| exact ENV| exact MU| exact WM| eassumption| rewrite E80; exact STK| rewrite E80; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor; [left; cbn [fst]; lia| constructor]].
      - intros a Ha. cbn [outside fst snd]. split; [lia| split; [lia| exact I]]. }
    assert (PR0 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m m0).
    { eapply lx_pres_of_munch; [exact MU| exact WM|].
      intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [rin_ivs fst snd] in NX; cbn [outside fst snd]; (split; [|split; [|exact I]]); try lia.
      specialize (LBR bx Hb). lia. }
    pose proof ENV0 as (HP0 & _ & _ & _ & _ & AUX0 & SPB0 & _ & STK0 & _ & _ & ERR0 & _ & MI0). cbn [app] in HP0. rewrite E80 in STK0, SPB0. unfold errno_addr in ERR0.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm s (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.

    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m0 s LB 1 5968 5968 lo B errv);
      [ exact HP0 | exact AUX0 | rewrite E80; exact SPB0 | rewrite E80; exact STK0 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR0 | exact MI0
      | reflexivity | reflexivity | reflexivity | reflexivity | lia | lia | lia | ].
    intros ps st1 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 m1 errv1 MI1 ST1 ERR1 AUX1 HPR1 EFA1 ESO1 RES1.
    rewrite E80 in ST1, HPR1.
    replace (ret_pc (wz 91156)) with (wz 91156) by (symmetry; rpc).
    assert (PR1 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m m1).
    { eapply lx_pres_trans; [exact PR0|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR1| lia| intros bx Hb; exact Hb]. }
    pose proof (Drv_kit.rw_cells_agree _ _ _ _ _ (agree_of_lx_pres _ _ _ _ _ (lx_pres_of_heap_pres _ _ [] _ _ HPR1)) ZS
                  ltac:(intros a Ha; cbn in Ha; apply stack_client; [lia| cbn [rin_ivs]; tauto])) as ZS1.
    pose proof (Drv_kit.rw_cells_agree _ _ _ _ _ (agree_of_lx_pres _ _ _ _ _ (lx_pres_of_heap_pres _ _ [] _ _ HPR1)) FR
                  ltac:(intros a Ha; cbn in Ha; apply stack_client; [lia| cbn [rin_ivs]; tauto])) as FR1.
    clear ZS FR.

    destruct RES1 as (As & jks & -> & BRs & HP1 & CBs).
    pose proof (box _ CBs) as CBX. pose proof (box _ BRs) as BRX.
    destruct BRs as (BRs1 & BRs2 & _ & BRs3 & BRs4).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 st1 [(ps, As, 5968)] LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv1 canary).
    { eapply (lx_env_heap m0 m1 s st1); [exact ENV0| rewrite E80; exact HPR1| exact HP1| exact MI1| rewrite E80; exact ST1| exact ERR1| exact AUX1]. }

    pose proof (recast_lenZ m1 As jks CBs) as LJ.
    assert (CBs' : rw_cells psegs m1 As [CB (length jks) jks]) by (rewrite (recast_len m1 As jks CBs); exact CBs).
    pose proof (cb_subZ m1 As jks 8 5960 CBs' ltac:(lia) ltac:(lia) ltac:(lia)) as C8r.
    pose proof (cb_subZ m1 As jks 0 8 CBs' ltac:(lia) ltac:(lia) ltac:(lia)) as C8l. rewrite Z.add_0_r in C8l.
    remember (sub jks (Z.to_nat 0) (Z.to_nat 8) ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960)) as jkz eqn:Ejkz.
    assert (HZz : forall k, 8 <= Z.of_nat k < 5968 -> nth k jkz (Z_to_bv 8 0) = Z_to_bv 8 0).
    { intros k Hk. subst jkz. rewrite app_nth2.
      - apply nth_repeat.
      - rewrite sub_length; [lia| rewrite (recast_len m1 As jks CBs); lia]. }
    unfold implM. iprefix.
    zs. zs. zs. br_fall.
    zs. zs. zs. zs. zs.

    lazymatch goal with |- evt _ ?Q (MS _ ?FF _ ?fcx _ ?mm ?ro) =>
      assert (JN2 : forall wb, wb = eff_wbits wba ->
                evt psegs Q (MS (mkR (wz 91156) (wz (bv_unsigned sp + -80)) gp (wz RATP) u0 u1 u2 (wz S) (wz As) (wz 5888) (wz 8)
                                 c2 c3 c4 c5 c6 c7 (wz st) (wz lv) (wz (As + 5888)) (wz 1) (wz wb) (wz ml) s8 s9 s10 s11 u3 u4 u5 u6) FF (wz 91192) fcx None mm ro)) end.
    2:{ destruct (Z.eq_dec wba 8) as [Ew|Nw].
        - subst wba. br_fall. zs. apply (JN2 9). reflexivity.
        - br_taken. apply (JN2 wba). unfold eff_wbits; destruct (Z.eqb_spec wba 8); lia. }
    intros wb Ewb0. remember (eff_wbits wba) as wb_ eqn:Ewb. subst wb. rename wb_ into wb.
    assert (Hwb : 9 <= wb <= 15) by (subst wb; unfold eff_wbits; destruct (Z.eqb_spec wba 8); lia).
    remember (Z.shiftl 1 wb) as ws eqn:Ews. remember (Z.shiftl 1 (ml + 7)) as hs eqn:Ehs. remember (Z.shiftl 1 (ml + 6)) as lb eqn:Elb.

    zs. zs. zs. zs. zstep.
    eapply evt_cut; [eapply F_memset.memset_callZ with (D := As + 8) (C := 0) (N := 5960); [exact C8r| eassumption| lia| lia| lia| lia] |].
    intros msz POSTZ. unfold F_memset.memset_postZ in POSTZ. destruct_exs POSTZ.
    destruct POSTZ as (Ez & MUz & WMz & MIz & CBzr). subst msz.
    lazymatch type of MUz with munch _ _ ?mm => rename mm into mz end.
    clear C8r CBs' CBs.
    change (0 mod 256) with 0 in CBzr.
    transport_after_call psegs m1 mz MUz WMz.
    try (replace (ret_pc (wz 91212)) with (wz 91212) by (symmetry; rpc)).
    assert (CBz : rw_cells psegs mz As [CB (Z.to_nat 5968) jkz]).
    { assert (J : rw_cells psegs mz As ([CB (Z.to_nat 8) (sub jks (Z.to_nat 0) (Z.to_nat 8))] ++ [CB (Z.to_nat 5960) (repeat (Z_to_bv 8 0) (Z.to_nat 5960))])).
      { apply Startup_glue.rw_cells_app. split; [exact C8l|]. cbn [cells_size csize].
        replace (As + Z.of_nat (Z.to_nat 8 + 0)) with (As + 8) by lia. exact CBzr. }
      subst jkz. eapply Zh_kit.rw_cells_recast; [exact J| |].
      - cbn [cells_wf cell_wf app]. split; [|exact I].
        rewrite length_app, repeat_length, sub_length; lia.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity. }
    pose proof (box _ CBz) as CBXz. clear C8l CBzr.
    assert (MUz' : munch (WZ As) m1 mz) by (unfold WZ; replace (As + 5968) with (As + 8 + 5960) by lia; exact MUz).
    assert (ENVz : lx_env mz st1 [(ps, As, 5968)] LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv1 canary)
      by (eapply (dinit_env_munchZ m1 mz); [exact ENV1| exact MUz'| exact WMz| exact MIz| left; reflexivity| lia| lia]).
    assert (PRz : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mz).
    { destruct ENV1 as (HPx & _). eapply (dinit_pres_munchZ LB _ m m1 mz st1 [(ps, As, 5968)]); [exact PR1| exact MUz'| exact WMz| exact HPx| left; reflexivity| lia]. }
    clear MUz MUz' WMz.
    pose proof (recast_A mz As jkz 0%N dinit_cs CBz) as GA.
    pose proof (recast_D mz As jkz 0%N dinit_cs CBz HZz) as GD.
    pose proof (box _ (recast_Bi mz As jkz 0%N dinit_cs CBz)) as RBi. pose proof (box _ (recast_C mz As jkz 0%N dinit_cs CBz)) as RC.
    pose proof (recast_lt mz As jkz 0%N dinit_cs CBz) as Rlt. pose proof (recast_dt mz As jkz 0%N dinit_cs CBz) as Rdt.
    pose proof (recast_bt mz As jkz 0%N dinit_cs CBz) as Rbt. pose proof (recast_blc mz As jkz 0%N dinit_cs CBz) as Rblc.
    pose proof (recast_heap mz As jkz 0%N dinit_cs CBz) as Rheap. pose proof (recast_dep mz As jkz 0%N dinit_cs CBz) as Rdep.
    unfold dsA_raw in GA. unfold dsD_raw in GD.
    cbn [ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match
         ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water] in GA, GD.
    pose proof (agree_on_refl (As + 212) (As + 5881) mz) as AGs.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mz) as MU1. pose proof (wmono_refl psegs mz) as WM1.
    zs. zs. zs. zs. zs. zs.
    zs. rewrite (Z.mod_small wb 32) by lia. rewrite <- Ews. rewrite (bv_swrap32_id ws) by lia.
    zs. rewrite (Z.mod_small ml 32) by lia. replace (Z.shiftl 128 ml) with hs by (rewrite Ehs; enum_ml Hml). rewrite (bv_swrap32_id hs) by lia.
    zs. zs. zs.
    zs. zs. zs. zs. zs. zs.
    replace (Z.shiftr (Z.land (Z.land (ml + 9) 255 * 171) 18446744073709551615) 9) with ((ml + 7 + MIN_MATCH - 1) / MIN_MATCH) by (enum_ml Hml).
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE2 end.
    assert (ENV2 : lx_env mE2 st1 ([(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv1 canary)
      by (eapply (dinit_env_munchH mz mE2); [exact ENVz| exact MU1| exact WM1| eassumption| left; reflexivity| rewrite E80; lia| lia| lia| lia]).
    assert (HPe2 : RHEAP st1 (([(ps, As, 5968)]) ++ LB) mz) by (destruct ENVz as (HPx & _); exact HPx).
    assert (PR2 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE2)
      by (eapply (dinit_pres_munchH LB _ m mz mE2 st1 ([(ps, As, 5968)])); [exact PRz| exact MU1| exact WM1| exact HPe2| left; reflexivity| lia]).
    assert (AGs2 : agree_on (As + 212) (As + 5881) mz mE2)
      by (eapply (dinit_ags_munch mz mz mE2 S As); [exact AGs| exact MU1| exact WM1| lia| lia| lia]).
    pose proof ENV2 as (HPx2 & _ & _ & _ & _ & AUX2 & SPB2 & _ & STK2 & _ & _ & ERR2 & _ & MI2). rewrite E80 in STK2, SPB2. unfold errno_addr in ERR2.
    assert (HPc2 : RHEAP st1 ((ps, As, 5968) :: LB) mE2) by (exact HPx2).
    assert (INs2 : In (ps, As, 5968) ((ps, As, 5968) :: LB)) by (left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm st1 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE2 st1 ((ps, As, 5968) :: LB) ws 2 (2 * ws) lo B errv1);
      [ exact HPc2 | exact AUX2 | rewrite E80; exact SPB2 | rewrite E80; exact STK2 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR2 | exact MI2
      | reflexivity | reflexivity | reflexivity | lia | lia | lia | lia | ].
    intros pw st2 v20 v21 v22 d20 d21 d22 d23 d24 d25 d26 d27 v23 v24 v25 v26 mP2 errv2 MIp2 STp2 ERRp2 AUXp2 HPR2 EFA2 ESO2 RES2.
    rewrite E80 in STp2, HPR2.
    destruct RES2 as (Aw & jkw & -> & BRw & HPp2 & CBw). pose proof (conj BRw CBw) as BUFrw.
    assert (HPc2p : RHEAP st2 (([(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mP2) by exact HPp2.
    replace (ret_pc (wz 91324)) with (wz 91324) by (symmetry; rpc).
    assert (ENV2p : lx_env mP2 st2 (([(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv2 canary).
    { eapply (lx_env_heap mE2 mP2 st1 st2); [exact ENV2| rewrite E80; eapply rheap_pres_weaken; [exact HPR2| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]
        | rewrite <- app_assoc; cbn [app]; exact HPc2p| exact MIp2| rewrite E80; exact STp2| exact ERRp2| exact AUXp2]. }
    assert (PR2p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP2).
    { eapply lx_pres_trans; [exact PR2|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR2| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs2p : agree_on (As + 212) (As + 5881) mz mP2).
    { eapply agree_on_trans; [exact AGs2|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR2); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs2| cbn [blk_addr blk_size fst snd]; lia]. }
    pose proof (BK_refl (Some pw) Aw (2 * ws) mP2) as BKrw2p.
    assert (ESOs2 : ps_so st2 = ps_so s) by (rewrite ESO2; exact ESO1).
    assert (EFAs2 : ps_fa st2 = ps_fa s) by (rewrite EFA2; exact EFA1).
    tr_blk HPR2 GA GA2 (ps, As, 5968) INs2. tr_blk HPR2 GD GD2 (ps, As, 5968) INs2. tr_up HPR2 ZS1 ZS2. tr_up HPR2 FR1 FR2.
    clear GA GD ZS1 FR1.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP2) as MU2. pose proof (wmono_refl psegs mP2) as WM2.
    unfold implM. iprefix.
    do 7 zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE3 end.
    assert (ENV3 : lx_env mE3 st2 (([(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv2 canary)
      by (eapply (dinit_env_munchH mP2 mE3); [exact ENV2p| exact MU2| exact WM2| eassumption| apply in_or_app; left; apply in_or_app; right; left; reflexivity| rewrite E80; lia| lia| lia| lia]).
    assert (HPe3 : RHEAP st2 ((([(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) ++ LB) mP2) by (destruct ENV2p as (HPx & _); exact HPx).
    assert (PR3 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE3)
      by (eapply (dinit_pres_munchH LB _ m mP2 mE3 st2 (([(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)])); [exact PR2p| exact MU2| exact WM2| exact HPe3| apply in_or_app; right; left; reflexivity| lia]).
    assert (AGs3 : agree_on (As + 212) (As + 5881) mz mE3)
      by (eapply (dinit_ags_munch mz mP2 mE3 S As); [exact AGs2p| exact MU2| exact WM2| lia| lia| lia]).
    assert (BKrw3 : BK (Some pw) Aw (2 * ws) _ mE3)
      by (eapply BK_munch; [exact BKrw2p| exact MU2| exact WM2| intros q E; eapply (buf_disjH st2 ([(pw, Aw, 2 * ws)]) LB mP2 q Aw (2 * ws) S As ps lo); [exact HPc2p| in_owS E| lia| exact CEIL]]).
    pose proof ENV3 as (HPx3 & _ & _ & _ & _ & AUX3 & SPB3 & _ & STK3 & _ & _ & ERR3 & _ & MI3). rewrite E80 in STK3, SPB3. unfold errno_addr in ERR3.
    assert (HPc3 : RHEAP st2 (([(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mE3) by (rewrite <- app_assoc in HPx3; cbn [app] in HPx3; exact HPx3).
    assert (INs3 : In (ps, As, 5968) (([(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB)) by (apply in_or_app; right; left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm st2 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE3 st2 (([(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) ws 2 (2 * ws) lo B errv2);
      [ exact HPc3 | exact AUX3 | rewrite E80; exact SPB3 | rewrite E80; exact STK3 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR3 | exact MI3
      | reflexivity | reflexivity | reflexivity | lia | lia | lia | lia | ].
    intros pp st3 v30 v31 v32 d30 d31 d32 d33 d34 d35 d36 d37 v33 v34 v35 v36 mP3 errv3 MIp3 STp3 ERRp3 AUXp3 HPR3 EFA3 ESO3 RES3.
    rewrite E80 in STp3, HPR3.
    destruct RES3 as (Ap & jkp & -> & BRp & HPp3 & CBp). pose proof (conj BRp CBp) as BUFrp.
    assert (HPc3p : RHEAP st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mP3) by exact HPp3.
    replace (ret_pc (wz 91352)) with (wz 91352) by (symmetry; rpc).
    assert (ENV3p : lx_env mP3 st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv3 canary).
    { eapply (lx_env_heap mE3 mP3 st2 st3); [exact ENV3| rewrite E80; eapply rheap_pres_weaken; [exact HPR3| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]
        | rewrite <- app_assoc; cbn [app]; exact HPc3p| exact MIp3| rewrite E80; exact STp3| exact ERRp3| exact AUXp3]. }
    assert (PR3p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP3).
    { eapply lx_pres_trans; [exact PR3|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR3| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs3p : agree_on (As + 212) (As + 5881) mz mP3).
    { eapply agree_on_trans; [exact AGs3|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR3); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs3| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (BKrw3p : BK (Some pw) Aw (2 * ws) _ mP3) by (eapply BK_hpres; [exact BKrw3| exact HPR3| intros q E; eapply buf_inH; [exact HPc3| in_owS E]]).
    pose proof (BK_refl (Some pp) Ap (2 * ws) mP3) as BKrp3p.
    assert (ESOs3 : ps_so st3 = ps_so s) by (rewrite ESO3; exact ESOs2).
    assert (EFAs3 : ps_fa st3 = ps_fa s) by (rewrite EFA3; exact EFAs2).
    tr_blk HPR3 GA2 GA3 (ps, As, 5968) INs3. tr_blk HPR3 GD2 GD3 (ps, As, 5968) INs3. tr_up HPR3 ZS2 ZS3. tr_up HPR3 FR2 FR3.
    clear GA2 GD2 ZS2 FR2.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP3) as MU3. pose proof (wmono_refl psegs mP3) as WM3.
    unfold implM. iprefix.
    do 7 zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE4 end.
    assert (ENV4 : lx_env mE4 st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv3 canary)
      by (eapply (dinit_env_munchH mP3 mE4); [exact ENV3p| exact MU3| exact WM3| eassumption| apply in_or_app; left; apply in_or_app; right; left; reflexivity| rewrite E80; lia| lia| lia| lia]).
    assert (HPe4 : RHEAP st3 ((([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) ++ LB) mP3) by (destruct ENV3p as (HPx & _); exact HPx).
    assert (PR4 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE4)
      by (eapply (dinit_pres_munchH LB _ m mP3 mE4 st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)])); [exact PR3p| exact MU3| exact WM3| exact HPe4| apply in_or_app; right; left; reflexivity| lia]).
    assert (AGs4 : agree_on (As + 212) (As + 5881) mz mE4)
      by (eapply (dinit_ags_munch mz mP3 mE4 S As); [exact AGs3p| exact MU3| exact WM3| lia| lia| lia]).
    assert (BKrw4 : BK (Some pw) Aw (2 * ws) _ mE4)
      by (eapply BK_munch; [exact BKrw3p| exact MU3| exact WM3| intros q E; eapply (buf_disjH st3 ([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP3 q Aw (2 * ws) S As ps lo); [exact HPc3p| in_owS E| lia| exact CEIL]]).
    assert (BKrp4 : BK (Some pp) Ap (2 * ws) _ mE4)
      by (eapply BK_munch; [exact BKrp3p| exact MU3| exact WM3| intros q E; eapply (buf_disjH st3 ([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP3 q Ap (2 * ws) S As ps lo); [exact HPc3p| in_owS E| lia| exact CEIL]]).
    pose proof ENV4 as (HPx4 & _ & _ & _ & _ & AUX4 & SPB4 & _ & STK4 & _ & _ & ERR4 & _ & MI4). rewrite E80 in STK4, SPB4. unfold errno_addr in ERR4.
    assert (HPc4 : RHEAP st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mE4) by (rewrite <- app_assoc in HPx4; cbn [app] in HPx4; exact HPx4).
    assert (INs4 : In (ps, As, 5968) (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB)) by (apply in_or_app; right; left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm st3 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE4 st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) hs 2 (2 * hs) lo B errv3);
      [ exact HPc4 | exact AUX4 | rewrite E80; exact SPB4 | rewrite E80; exact STK4 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR4 | exact MI4
      | reflexivity | reflexivity | reflexivity | lia | lia | lia | lia | ].
    intros ph st4 v40 v41 v42 d40 d41 d42 d43 d44 d45 d46 d47 v43 v44 v45 v46 mP4 errv4 MIp4 STp4 ERRp4 AUXp4 HPR4 EFA4 ESO4 RES4.
    rewrite E80 in STp4, HPR4.
    destruct RES4 as (Ah & jkh & -> & BRh & HPp4 & CBh). pose proof (conj BRh CBh) as BUFrh.
    assert (HPc4p : RHEAP st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mP4) by exact HPp4.
    replace (ret_pc (wz 91380)) with (wz 91380) by (symmetry; rpc).
    assert (ENV4p : lx_env mP4 st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv4 canary).
    { eapply (lx_env_heap mE4 mP4 st3 st4); [exact ENV4| rewrite E80; eapply rheap_pres_weaken; [exact HPR4| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]
        | rewrite <- app_assoc; cbn [app]; exact HPc4p| exact MIp4| rewrite E80; exact STp4| exact ERRp4| exact AUXp4]. }
    assert (PR4p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP4).
    { eapply lx_pres_trans; [exact PR4|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR4| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs4p : agree_on (As + 212) (As + 5881) mz mP4).
    { eapply agree_on_trans; [exact AGs4|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR4); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs4| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (BKrw4p : BK (Some pw) Aw (2 * ws) _ mP4) by (eapply BK_hpres; [exact BKrw4| exact HPR4| intros q E; eapply buf_inH; [exact HPc4| in_owS E]]).
    assert (BKrp4p : BK (Some pp) Ap (2 * ws) _ mP4) by (eapply BK_hpres; [exact BKrp4| exact HPR4| intros q E; eapply buf_inH; [exact HPc4| in_owS E]]).
    pose proof (BK_refl (Some ph) Ah (2 * hs) mP4) as BKrh4p.
    assert (ESOs4 : ps_so st4 = ps_so s) by (rewrite ESO4; exact ESOs3).
    assert (EFAs4 : ps_fa st4 = ps_fa s) by (rewrite EFA4; exact EFAs3).
    tr_blk HPR4 GA3 GA4 (ps, As, 5968) INs4. tr_blk HPR4 GD3 GD4 (ps, As, 5968) INs4. tr_up HPR4 ZS3 ZS4. tr_up HPR4 FR3 FR4.
    clear GA3 GD3 ZS3 FR3.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP4) as MU4. pose proof (wmono_refl psegs mP4) as WM4.
    unfold implM. iprefix.
    do 5 zs. rewrite (Z.mod_small ml 32) by lia. replace (Z.shiftl 64 ml) with lb by (rewrite Elb; enum_ml Hml). rewrite (bv_swrap32_id lb) by lia.
    do 4 zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE5 end.
    assert (ENV5 : lx_env mE5 st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv4 canary)
      by (eapply (dinit_env_munchH mP4 mE5); [exact ENV4p| exact MU4| exact WM4| eassumption| apply in_or_app; left; apply in_or_app; right; left; reflexivity| rewrite E80; lia| lia| lia| lia]).
    assert (HPe5 : RHEAP st4 ((([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) ++ LB) mP4) by (destruct ENV4p as (HPx & _); exact HPx).
    assert (PR5 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE5)
      by (eapply (dinit_pres_munchH LB _ m mP4 mE5 st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)])); [exact PR4p| exact MU4| exact WM4| exact HPe5| apply in_or_app; right; left; reflexivity| lia]).
    assert (AGs5 : agree_on (As + 212) (As + 5881) mz mE5)
      by (eapply (dinit_ags_munch mz mP4 mE5 S As); [exact AGs4p| exact MU4| exact WM4| lia| lia| lia]).
    assert (BKrw5 : BK (Some pw) Aw (2 * ws) _ mE5)
      by (eapply BK_munch; [exact BKrw4p| exact MU4| exact WM4| intros q E; eapply (buf_disjH st4 ([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP4 q Aw (2 * ws) S As ps lo); [exact HPc4p| in_owS E| lia| exact CEIL]]).
    assert (BKrp5 : BK (Some pp) Ap (2 * ws) _ mE5)
      by (eapply BK_munch; [exact BKrp4p| exact MU4| exact WM4| intros q E; eapply (buf_disjH st4 ([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP4 q Ap (2 * ws) S As ps lo); [exact HPc4p| in_owS E| lia| exact CEIL]]).
    assert (BKrh5 : BK (Some ph) Ah (2 * hs) _ mE5)
      by (eapply BK_munch; [exact BKrh4p| exact MU4| exact WM4| intros q E; eapply (buf_disjH st4 ([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP4 q Ah (2 * hs) S As ps lo); [exact HPc4p| in_owS E| lia| exact CEIL]]).
    pose proof ENV5 as (HPx5 & _ & _ & _ & _ & AUX5 & SPB5 & _ & STK5 & _ & _ & ERR5 & _ & MI5). rewrite E80 in STK5, SPB5. unfold errno_addr in ERR5.
    assert (HPc5 : RHEAP st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mE5) by (rewrite <- app_assoc in HPx5; cbn [app] in HPx5; exact HPx5).
    assert (INs5 : In (ps, As, 5968) (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB)) by (apply in_or_app; right; left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm st4 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE5 st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) lb 4 (lb * 4) lo B errv4);
      [ exact HPc5 | exact AUX5 | rewrite E80; exact SPB5 | rewrite E80; exact STK5 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR5 | exact MI5
      | reflexivity | reflexivity | reflexivity | lia | lia | lia | lia | ].
    intros pb st5 v50 v51 v52 d50 d51 d52 d53 d54 d55 d56 d57 v53 v54 v55 v56 mP5 errv5 MIp5 STp5 ERRp5 AUXp5 HPR5 EFA5 ESO5 RES5.
    rewrite E80 in STp5, HPR5.
    destruct RES5 as (Ab & jkb & -> & BRb & HPp5 & CBb). pose proof (conj BRb CBb) as BUFrb.
    assert (HPc5p : RHEAP st5 (([(pb, Ab, lb * 4)] ++ [(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mP5) by exact HPp5.
    replace (ret_pc (wz 91416)) with (wz 91416) by (symmetry; rpc).
    assert (ENV5p : lx_env mP5 st5 (([(pb, Ab, lb * 4)] ++ [(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv5 canary).
    { eapply (lx_env_heap mE5 mP5 st4 st5); [exact ENV5| rewrite E80; eapply rheap_pres_weaken; [exact HPR5| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]
        | rewrite <- app_assoc; cbn [app]; exact HPc5p| exact MIp5| rewrite E80; exact STp5| exact ERRp5| exact AUXp5]. }
    assert (PR5p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP5).
    { eapply lx_pres_trans; [exact PR5|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR5| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs5p : agree_on (As + 212) (As + 5881) mz mP5).
    { eapply agree_on_trans; [exact AGs5|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR5); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs5| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (BKrw5p : BK (Some pw) Aw (2 * ws) _ mP5) by (eapply BK_hpres; [exact BKrw5| exact HPR5| intros q E; eapply buf_inH; [exact HPc5| in_owS E]]).
    assert (BKrp5p : BK (Some pp) Ap (2 * ws) _ mP5) by (eapply BK_hpres; [exact BKrp5| exact HPR5| intros q E; eapply buf_inH; [exact HPc5| in_owS E]]).
    assert (BKrh5p : BK (Some ph) Ah (2 * hs) _ mP5) by (eapply BK_hpres; [exact BKrh5| exact HPR5| intros q E; eapply buf_inH; [exact HPc5| in_owS E]]).
    pose proof (BK_refl (Some pb) Ab (lb * 4) mP5) as BKrb5p.
    assert (ESOs5 : ps_so st5 = ps_so s) by (rewrite ESO5; exact ESOs4).
    assert (EFAs5 : ps_fa st5 = ps_fa s) by (rewrite EFA5; exact EFAs4).
    tr_blk HPR5 GA4 GA5 (ps, As, 5968) INs5. tr_blk HPR5 GD4 GD5 (ps, As, 5968) INs5. tr_up HPR5 ZS4 ZS5. tr_up HPR5 FR4 FR5.
    clear GA4 GD4 ZS4 FR4.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP5) as MU5. pose proof (wmono_refl psegs mP5) as WM5.

    subst ws hs lb. subst wb. subst lv.
    assert (EGZ : jw jkz 56 = wz 0) by (apply jw_zeroW; [lia| intros k Hk; apply HZz; rewrite Z2Nat.id by lia; lia]).
    rewrite EGZ in GA5.
    replace (Z.shiftr (Z.land (Z.land (ml + 9) 255 * 171) 18446744073709551615) 9) with ((ml + 7 + MIN_MATCH - 1) / MIN_MATCH) in GA5 by (enum_ml Hml).
    pose proof (dinit2G_tailW HND HBR HBD HFRAME HTRI lva wba ml st Hlva Hwba Hml Hst) as TL. cbv zeta in TL.
    eapply (TL ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m s LB S ni ai ti no ao to p1 p2 lo B canary
              ps As jkz mz pw pp ph pb Aw Ap Ah Ab jkw jkp jkh jkb mP2 mP3 mP4 mP5 st5 errv5 dt0 p30 adl0 resv0 _);
      [ exact SIF | exact LOSP | exact SP16 | exact FRM | exact ENV5p | exact PR5p | exact ESOs5 | exact EFAs5 | exact (unbox _ CBXz) | exact HZz | exact (unbox _ BRX) | exact AGs5p
      | exact BKrw5p | exact BKrp5p | exact BKrh5p | exact BUFrw | exact BUFrp | exact BUFrh | exact BUFrb | (unfold dsA_raw, sx5; cbn; exact GA5) | (unfold dsD_raw, sx5; cbn; exact GD5) | exact ZS5 | exact FR5 ].
Qed.
End DINITG.
End WithCeiling0.
