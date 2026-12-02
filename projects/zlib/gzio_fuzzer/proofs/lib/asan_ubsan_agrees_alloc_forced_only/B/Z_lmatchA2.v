(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_lmatch.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 165 of its 189 lines of code are new or changed and 446 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_lmatchA2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_lmatch_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz LmatchModel FillWinModel RefDeflFastM RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_lmatchA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Notation wz := (Z_to_bv 64).

Ltac lm_pro_tail :=
  zstep;
  zs;
  lazymatch goal with |- context [bv_wrap 32 (ds_max_chain_length ?d) ≫ ((if ?c then 2 else 0) mod 32)] =>
    set (chain0 := if c then ds_max_chain_length d ≫ 2 else ds_max_chain_length d) in *;
    replace (wz (bv_swrap 32 (bv_wrap 32 (ds_max_chain_length d) ≫ ((if c then 2 else 0) mod 32)))) with (wz chain0);
    [| f_equal; subst chain0; unfold bv_wrap, bv_modulus; cbn [Z.of_N]; change (2 ^ 32) with 4294967296; rewrite (Z.mod_small (ds_max_chain_length d)) by lia;
       assert (SH : 0 <= ds_max_chain_length d ≫ 2 <= ds_max_chain_length d) by
         (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]);
       destruct c; [change (2 mod 32) with 2; rewrite bv_swrap32_id by lia; reflexivity| change (0 mod 32) with 0; rewrite Z.shiftr_0_r, bv_swrap32_id by lia; reflexivity] ];
    assert (RCH : 1 <= chain0 < 2^31) by
      (subst chain0; split; [assumption|]; destruct c; [rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; apply Z.div_lt_upper_bound; lia| lia]);
    idtac
  end;

  zstep; rewrite (zb_lxor_ones (dl_Aw _)) by lia;
  zstep; zstep; zstep;
  zstep; zstep;

  zstep; zstep; zstep;
  zstep; zstep;

  zstep; zstep; zstep;
  zstep; zstep; zstep;

  zstep; rewrite scan_flag by lia; zs; zstep;
  replace (wz (-1)) with (wz 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity);
  replace (wz (-3)) with (wz 18446744073709551613) by (apply Z_to_bv_eqm; reflexivity).

(** gzio K1 (P/Z_lmatch's lm_curs_hd, patch 541): the chain starts at cur *)
Lemma lm_curs_hdA : forall (P : Z -> Prop) f s c ch b n l e1 e, Forall P (lm_curs f s c ch b n l e1 e) -> P c.
Proof. intros P f s c ch b n l e1 e H. destruct f; cbn [lm_curs] in H; inversion H; assumption. Qed.

Section SPEC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma longest_match_specA : forall (Σ : rts RT) (L : dlay) (d : deflate_state) (cur lo sp : Z)
         (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DST haI bsegs m L d -> mem_inv bsegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (dl_As L, 5968) (rt_live RT Σ) -> In (dl_Aw L, 65536) (rt_live RT Σ) -> In (dl_Ap L, 65536) (rt_live RT Σ) ->
  stk bsegs m lo sp -> lo + 160 <= sp -> 0x7fff7f800000 <= lo -> sp + 16 <= 2^47 -> dlay_below L lo sp ->
  lm_ok d cur -> ds_w_size d = 32768 ->
  a0 = wz (dl_As L) -> a1 = wz cur ->
  evt bsegs (lm_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (fst (longest_match d cur)) (snd (longest_match d cur)) lo m)
      (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_LONGEST_MATCH) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST MI CC HA LOW INs INw INp STK LO LOS SPH BEL LMOK WS -> ->. unfold ZA_LONGEST_MATCH.
  destruct LMOK as (Hwb & Hpb & Hs0 & Hs258 & Hwm & Hpl & Hnice & Hlook & Hgood & Hmc & Hch & Hcur & Hvis & Hres).
  (* gzio K1: prev_length may be 0 (best_len 0 reads window[strstart - 1]); cur >= 1 is first on the chain *)
  assert (Hss1 : 1 <= ds_strstart d).
  { pose proof Hvis as Hv. unfold lm_visited in Hv. cbv zeta in Hv.
    pose proof (lm_curs_hdA _ _ _ _ _ _ _ _ _ _ Hv) as H1. cbv beta in H1. lia. }
  rewrite WS in Hwb, Hpb, Hs258, Hwm.
  pose proof (st_lay _ _ _ _ _ _ ST) as LAYx.
  pose proof (munch_refl [(sp - 160, sp); (dl_As L, dl_As L + 212)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). pose proof (dlayA_ranges haI L LAYx) as (Rs & _).
    apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]].
    - intros x Hx. left. unfold USTACK_TOP. lia.
    - intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
  assert (HREST : forall m' ms, munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] m m' -> wmono bsegs m m' ->
            dsA bsegs m' L (set_match_start d ms) -> DST haI bsegs m' L (set_match_start d ms)).
  { intros m' ms MUx WMx GAx. below_openA BEL. lay_openA LAYx. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY].
    clear GA. tr_groupsA MUx.
    constructor; [exact GAx| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY]. }
  open_DST ST. open_A GA. open_win Gwin. open_u16 Gprev. lay_openA LAY. below_openA BEL.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU160 : bv_unsigned (wz (sp + -160)) = sp + -160) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (RWS : 0 <= ds_w_size d < 2^31) by lia.
  carve_frame 160%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 160 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 14 zstep. zstep.

  zstep. al8 (dl_As L). gF.

  zstep. zstep. clear G1. zstep.

  zstep. ck3. sl.
  zstep. ck3. sl.
  zs.
  zstep. ck3. zstep. sl.
  zs.

  zstep. gF. zstep. zstep. zstep. gX.

  zstep. ck3. sl.
  zstep. ck3. zs. sl.
  zstep. ck3. zs. zstep. sl.
  zstep. ck3. sl.
  zstep. ck3. zs. zstep. sl.

  gF. zstep. gN.
  zs. gF.
  pose proof (Hwb (ds_strstart d + ds_prev_length d - 1) ltac:(lia)). pose proof (Hwb (ds_strstart d + ds_prev_length d) ltac:(lia)).
  zstep. gF. zstep. zstep. zstep. zstep. gS1.
  zstep. gF. zstep. zstep. zstep. zstep. gS.

  ck3. zs. sl.
  ck3.
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + ds_prev_length d - 1) ltac:(assumption).
  sl.
  zstep. ck3.
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + ds_prev_length d) ltac:(assumption).
  sl.
  zstep. ck3. zs. sl.

  zs. zs. zs. zs. zs. zs. zs. rewrite limit_mask by lia.
  set (limit0 := if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0) in *.
  assert (T5 : 0 <= limit0 < 65536) by (subst limit0; destruct (Z.ltb_spec (ds_w_size d - 262) (ds_strstart d)); lia).
  zstep.
  zs. zs. zs.
  replace (Z.lxor (Z.b2z (ds_prev_length d <? ds_good_match d)) 1 ≪ 1) with (if ds_good_match d <=? ds_prev_length d then 2 else 0)
    by (destruct (Z.ltb_spec (ds_prev_length d) (ds_good_match d)); destruct (Z.leb_spec (ds_good_match d) (ds_prev_length d)); try lia; reflexivity).

  zstep.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - set (nice0 := if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d) in *.
    replace (wz (ds_nice_match d)) with (wz nice0) in FR by (f_equal; subst nice0; destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia).
    assert (T4 : 0 <= nice0 <= 258) by (subst nice0; destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia).
    lm_pro_tail.
    assert (VIS0 : Forall (fun c => 0 <= c < ds_strstart d)
            (lm_curs (Z.to_nat chain0) (set_match_start d (ds_match_start d)) cur chain0 (ds_prev_length d) nice0 limit0
               (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)))).
    { rewrite set_ms_self. exact Hvis. }
    assert (EQ : longest_match d cur =
               (let r := longest_match_loop (Z.to_nat chain0) (set_match_start d (ds_match_start d)) cur chain0 (ds_prev_length d) nice0 limit0
                           (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)) in
                (fst r, if snd r <=? ds_lookahead d then snd r else ds_lookahead d))).
    { rewrite set_ms_self. unfold longest_match, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL. cbv zeta. subst nice0 limit0 chain0.
      replace (ds_w_size d - (258 + 3 + 1)) with (ds_w_size d - 262) by lia.
      match goal with |- context [longest_match_loop ?f ?s ?c ?ch ?b ?n ?l ?e1 ?e] =>
        destruct (longest_match_loop_ms f s c ch b n l e1 e) as [msF EF]; destruct (longest_match_loop f s c ch b n l e1 e) as [sF bF] end.
      cbn [fst snd] in *. subst sF. change (ds_lookahead (set_match_start d msF)) with (ds_lookahead d).
      destruct (bF <=? ds_lookahead d); reflexivity. }
    rewrite EQ. cbv zeta. cbn [fst snd].
    assert (T1 : ds_w_mask d = 32767) by lia.
    assert (T6 : 0 <= ds_strstart d /\ ds_strstart d + 258 < 65536) by lia.
    eapply (lmA_loop RT AF Σ L d lo sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m Hwb Hpb T6 Hlook HREST LO LOS SPH LAY Bs LOW INs INw INp AM
              nice0 limit0 T4 T5 T1
              (Z.to_nat chain0) (ds_match_start d) cur chain0 (ds_prev_length d)
              (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)));
      [| | exact STK| exact MU| exact WM| | exact Gwin| exact Gprev| reflexivity| lia| lia| lia| lia| lia| exact VIS0].
    + unfold lmRA. exact GA.
    + unfold lmA_frame, lmA_saved. cbn [app]. exact FR.
    + assumption.
  - zstep.
    set (nice0 := if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d) in *.
    replace (wz (ds_lookahead d)) with (wz nice0) in FR by (f_equal; subst nice0; destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia).
    assert (T4 : 0 <= nice0 <= 258) by (subst nice0; destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia).
    lm_pro_tail.
    assert (VIS0 : Forall (fun c => 0 <= c < ds_strstart d)
            (lm_curs (Z.to_nat chain0) (set_match_start d (ds_match_start d)) cur chain0 (ds_prev_length d) nice0 limit0
               (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)))).
    { rewrite set_ms_self. exact Hvis. }
    assert (EQ : longest_match d cur =
               (let r := longest_match_loop (Z.to_nat chain0) (set_match_start d (ds_match_start d)) cur chain0 (ds_prev_length d) nice0 limit0
                           (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)) in
                (fst r, if snd r <=? ds_lookahead d then snd r else ds_lookahead d))).
    { rewrite set_ms_self. unfold longest_match, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL. cbv zeta. subst nice0 limit0 chain0.
      replace (ds_w_size d - (258 + 3 + 1)) with (ds_w_size d - 262) by lia.
      match goal with |- context [longest_match_loop ?f ?s ?c ?ch ?b ?n ?l ?e1 ?e] =>
        destruct (longest_match_loop_ms f s c ch b n l e1 e) as [msF EF]; destruct (longest_match_loop f s c ch b n l e1 e) as [sF bF] end.
      cbn [fst snd] in *. subst sF. change (ds_lookahead (set_match_start d msF)) with (ds_lookahead d).
      destruct (bF <=? ds_lookahead d); reflexivity. }
    rewrite EQ. cbv zeta. cbn [fst snd].
    assert (T1 : ds_w_mask d = 32767) by lia.
    assert (T6 : 0 <= ds_strstart d /\ ds_strstart d + 258 < 65536) by lia.
    eapply (lmA_loop RT AF Σ L d lo sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m Hwb Hpb T6 Hlook HREST LO LOS SPH LAY Bs LOW INs INw INp AM
              nice0 limit0 T4 T5 T1
              (Z.to_nat chain0) (ds_match_start d) cur chain0 (ds_prev_length d)
              (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)));
      [| | exact STK| exact MU| exact WM| | exact Gwin| exact Gprev| reflexivity| lia| lia| lia| lia| lia| exact VIS0].
    + unfold lmRA. exact GA.
    + unfold lmA_frame, lmA_saved. cbn [app]. exact FR.
    + assumption.
Qed.
End SPEC.
