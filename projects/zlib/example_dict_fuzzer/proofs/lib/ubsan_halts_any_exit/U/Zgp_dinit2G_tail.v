(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.Decode asan_agrees_alloc_forced_only.Lib.Arr
  asan_agrees_alloc_forced_only.Lib.FP asan_agrees_alloc_forced_only.Lib.MonadX.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Driver asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Startup_glue
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Zh_kit Z_dview Zp_drep Zp_dkit Printf_pieces Zp_zrd Zp_trees_iface Zp_dinit_kit Zgp_dinit_model2 Zp_dreset Zgp_dinit_pieces Zgp_cfgtab Zgp_dresetG Zgp_dinit_model2 Zgp_dinit_iface2 Zp_ukit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Deflate RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst
  ZTaint.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import BoundPat.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZPat.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Local Notation MP := (OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M PState).
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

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

  Lemma dinit2G_tail : forall (lva wba ml st : Z), (lva = -1 \/ 0 <= lva <= 9) -> 8 <= wba <= 15 -> 1 <= ml <= 9 -> 0 <= st <= 4 ->
    let lv := eff_level lva in let wb := eff_wbits wba in
    let ws := Z.shiftl 1 wb in let hs := Z.shiftl 1 (ml + 7) in let lb := Z.shiftl 1 (ml + 6) in
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
         (m : mem) (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (canary : word)
         (ps : bptr) (As : Z) (jks : list byte) (m1 : mem)
         (pw pp ph pb : bptr) (Aw Ap Ah Ab : Z) (jkw jkp jkh jkb : list byte) (mP2 mP3 mP4 mP5 : mem) (st5 : PState) (errv5 : word)
         (dt0 : word) (p30 : list byte) (adl0 resv0 : word) (fj : list byte)
         (ra0 v50 v51 v52 d51 d52 d53 d54 d55 d56 d57 v53 v54 v55 v56 v57 : word),
    strm_in_frame sp S B -> lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
    lx_env mP5 st5 (([(pb, Ab, lb * 4)] ++ [(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB
           (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv5 canary ->
    lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP5 -> ps_so st5 = ps_so s -> ps_fa st5 = ps_fa s ->
    rw_cells usegs m1 As [CB (Z.to_nat 5968) jks] ->
    (forall k, 8 <= Z.of_nat k < 5968 -> nth k jks (Z_to_bv 8 0) = Z_to_bv 8 0) ->
    rblock_range As 5968 ->
    agree_on (As + 212) (As + 5881) m1 mP5 ->
    BK (Some pw) Aw (2 * ws) mP2 mP5 -> BK (Some pp) Ap (2 * ws) mP3 mP5 -> BK (Some ph) Ah (2 * hs) mP4 mP5 ->
    (rblock_range Aw (2 * ws) /\ rw_cells usegs mP2 Aw [CB (Z.to_nat (2 * ws)) jkw]) ->
    (rblock_range Ap (2 * ws) /\ rw_cells usegs mP3 Ap [CB (Z.to_nat (2 * ws)) jkp]) ->
    (rblock_range Ah (2 * hs) /\ rw_cells usegs mP4 Ah [CB (Z.to_nat (2 * hs)) jkh]) ->
    (rblock_range Ab (lb * 4) /\ rw_cells usegs mP5 Ab [CB (Z.to_nat (lb * 4)) jkb]) ->
    rw_cells usegs mP5 As (dsA_raw (wz S) (jw jks 16) (jw jks 32) (wz 0) (wz Aw) (wz Ap) (wz Ah) (sx5 wb ml jks)
                                   (jp jks 12 4) (jp jks 52 4) (jp jks 73 3) (jp jks 92 4) (jp jks 148 4)) ->
    rw_cells usegs mP5 (As + 5881) (dsD_raw (jw jks 5888) (sx5 wb ml jks) (jp jks 5881 7) (jp jks 5908 4) (jp jks 5938 2) (jp jks 5944 4) (jp jks 5960 4)) ->
    rw_cells usegs mP5 S (zs_raw As ni ai ti no ao to p1 p2 (wz 0) (wz 0) dt0 p30 adl0 resv0) ->
    rw_cells usegs mP5 (bv_unsigned sp + -80) [CB 8 fj; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    implM usegs (ret lops (ps, pw, pp, ph, pb)) st5
      (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
      (MS (mkR ra0 (wz (bv_unsigned sp + -80)) gp (wz RATP) v50 v51 v52 (wz S) (wz As) (wz Ab) d51 d52 d53 d54 d55 d56 d57
               (wz (As + 5888)) (wz st) (wz lv) (wz 1) (wz ml) v57 s8 s9 s10 s11 v53 v54 v55 v56)
          F (wz 0x166c8) fc None mP5 (seg_rom usegs)).
  Proof.
    intros lva wba ml st Hlva Hwba Hml Hst. cbv zeta. intros until v57. intros SIF LOSP SP16 FRM ENV5 PR5 ESO5 EFA5 CBs HZs BRs AGs5 BKw BKp BKh BUFw BUFp BUFh BUFb GA GD ZS FR.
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
    pose proof (munch_refl (WI S As) mP5) as MU5. pose proof (wmono_refl usegs mP5) as WM5. unfold WI in MU5.
    unfold implM. iprefix.
    zs. zs. zs. zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mF end.
    assert (MIF : mem_inv usegs mF) by eassumption.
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

    zs. ustep 0x167ac.

    do 9 zs.
    zstep. replace (le1 (wz 8)) with [Z_to_bv 8 8] by (vm_compute; reflexivity). mem_after_store.
    zs.
    do 9 zs. zs. zs.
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
      - abstract (do 9 eexists; rewrite spre2G_Bi_cells; unfold s_raw; cbn [dinit2_L dl_As G5]; eapply (U.Z_dview.rw_cells_agree m1 m0); [exact GB| lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 72 by reflexivity end; eapply agree_on_sub; [exact AGJ| lia| lia]]).
      - abstract (unfold dsC; rewrite spre2G_C_cells; unfold s_raw; cbn [dinit2_L dl_As G5]; eapply (U.Z_dview.rw_cells_agree m1 m0); [exact GC| lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 8 by reflexivity end; eapply agree_on_sub; [exact AGJ| lia| lia]]).
      - abstract (do 5 eexists; rewrite spre2G_D_cells; cbn [dinit2_L dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_ws dl_hs dl_lb G5]; close_cells GD).
      - abstract (apply spre2G_lt; unfold s_raw; cbn [G5]; apply (dlt_agree m1 m0 _ _ Glt); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_dt; unfold s_raw; cbn [G5]; apply (ddt_agree m1 m0 _ _ Gdt); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_bt; unfold s_raw; cbn [G5]; apply (dbt_agree m1 m0 _ _ Gbt); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_blc; unfold s_raw; cbn [G5]; apply (dblc_agree m1 m0 _ _ Gblc); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_heap; unfold s_raw; cbn [G5]; apply (dheap_agree m1 m0 _ _ Gheap); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_dep; unfold s_raw; cbn [G5]; apply (ddep_agree m1 m0 _ _ Gdep); cbn [dinit2_L dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spre2G_win; [reflexivity|]; cbn [dinit2_L dl_Aw dl_ws G5]; eapply (U.Z_dview.u8arr_agree mP2 m0); [exact Gwin| rewrite av8_length; rewrite Z2Nat.id by lia; exact AGw]).
      - abstract (apply spre2G_prev; [reflexivity|]; cbn [dinit2_L dl_Ap dl_ws G5]; eapply (U.Z_dview.u16arr_agree mP3 m0); [exact Gprev| rewrite av16_length; rewrite Z2Nat.id by lia; exact AGp]).
      - abstract (apply spre2G_head; [reflexivity|]; cbn [dinit2_L dl_Ah dl_hs G5]; eapply (U.Z_dview.u16arr_agree mP4 m0); [exact Ghead| rewrite av16_length; rewrite Z2Nat.id by lia; exact AGh]).
      - abstract (apply spre2G_pend; [reflexivity|]; cbn [dinit2_L dl_Ab dl_lb G5]; eapply (U.Z_dview.u8arr_agree mP5 m0); [exact Gpend| rewrite av8_length; rewrite Z2Nat.id by lia; exact AGb]).
      - apply spre2G_dlens; cbn [dinit2_L dl_ws dl_hs dl_lb]; [lia| lia| reflexivity| reflexivity| reflexivity].
      - exact LAY. }
    assert (HM0 : ds_matches (spre2G (G5 jks jkw jkp jkh jkb) po wb ml lv st) = 0).
    { change (ds_matches (spre2G (G5 jks jkw jkp jkh jkb) po wb ml lv st)) with (init_u32 (orc jks) 5928 0).
      rewrite (init_u32_ole (orc jks) (orc_range jks)), Z.mul_0_r, Z.add_0_r.
      apply ole_zero. intros k Hk. unfold orc. rewrite HZs by lia. reflexivity. }
    destruct (spre2G_facts (G5 jks jkw jkp jkh jkb) po wb ml lv st) as (Fchk & Fwrap & Flev & Fws & Fhs).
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
      change (implM usegs tm st5 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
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
End WithCeiling0.
