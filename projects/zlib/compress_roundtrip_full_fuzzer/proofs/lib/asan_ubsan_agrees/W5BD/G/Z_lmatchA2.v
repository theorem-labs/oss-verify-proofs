(* W5BD clone (                         ,                       ): W5BR/G/Z_lmatchA2.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_lmatchA2.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_lmatchA2.v from live:BOBB/Z_lmatchA2.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_lmatch_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.LmatchModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_lmatchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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

Section SPEC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma longest_match_specA : forall {wsG hsG lbG : Z} (Σ : rts RT) (L : dlay) (d : deflate_state) (cur lo sp : Z)
         (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DSTAGs haI bosegs m L d wsG hsG lbG -> mem_inv bosegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (dl_As L, 5968) (rt_live RT Σ) -> In (dl_Aw L, 2 * wsG) (rt_live RT Σ) -> In (dl_Ap L, 2 * wsG) (rt_live RT Σ) ->
  stk bosegs m lo sp -> lo + 160 <= sp -> 0x7fff7f800000 <= lo -> sp + 16 <= 2^47 -> dlay_belowAG L wsG hsG lbG lo sp ->
  lm_ok d cur -> ds_w_size d = wsG ->
  a0 = wz (dl_As L) -> a1 = wz cur ->
  evt bosegs (lm_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG (fst (longest_match d cur)) (snd (longest_match d cur)) lo m)
      (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_LONGEST_MATCH) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros ST MI CC HA LOW INs INw INp STK LO LOS SPH BEL LMOK WS -> ->. unfold ZA_LONGEST_MATCH.
  destruct LMOK as (Hwb & Hpb & Hs0 & Hs258 & Hwm & Hpl & Hnice & Hlook & Hgood & Hmc & Hch & Hcur & Hvis & Hres).
  (* gzio K1: prev_length may be 0 (best_len 0 reads window[strstart - 1]); cur >= 1 is first on the chain *)
  assert (Hss1 : 1 <= ds_strstart d).
  { pose proof Hvis as Hv. unfold lm_visited in Hv. cbv zeta in Hv.
    pose proof (lmA_curs_hd _ _ _ _ _ _ _ _ _ _ Hv) as H1. cbv beta in H1. lia. }
  rewrite WS in Hwb, Hpb, Hs258, Hwm.
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAYx.
  pose proof (munch_refl [(sp - 160, sp); (dl_As L, dl_As L + 212)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). pose proof (dlayAG_ranges haI L _ _ _ LAYx) as (Rs & _).
    apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]].
    - intros x Hx. left. unfold USTACK_TOP. lia.
    - intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
  assert (HREST : forall m' ms, munch [(sp - 160, sp); (dl_As L, dl_As L + 212)] m m' -> wmono bosegs m m' ->
            dsA bosegs m' L (set_match_start d ms) -> DSTAGs haI bosegs m' L (set_match_start d ms) wsG hsG lbG).
  { intros m' ms MUx WMx GAx. below_openAG BEL. lay_openAG LAYx. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY ?GEOd ?SZd]; geo_facts.
    clear GA. tr_groupsAGs MUx.
    constructor; [exact GAx| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption]. }
  open_DSTAGs ST. open_A GA. open_winGs Gwin. open_u16Gs Gprev. lay_openAG LAY. below_openAG BEL.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU160 : bv_unsigned (wz (sp + -160)) = sp + -160) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (RWS : 0 <= ds_w_size d < 2^31) by lia.
  carve_frame 160%nat STK.
  apply (rw_cells_split_CB bosegs _ _ [] 160 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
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
  zstep. gF. zstep. zstep. zstep. zstep. gS.
  zstep. gF. zstep. zstep. zstep. zstep. gS.

  ck3. zs. sl.
  ck3.
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (ds_strstart d + ds_prev_length d - 1) ltac:(assumption).
  sl.
  zstep. ck3.
  ld8 Gwin (ds_window d) (2 * wsG) (dl_Aw L) (ds_strstart d + ds_prev_length d) ltac:(assumption).
  sl.
  zstep. ck3. zs. sl.

  zs. zs. zs. zs. zs. zs. zs. rewrite limit_mask by lia.
  set (limit0 := if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0) in *.
  assert (T5 : 0 <= limit0 < 2 * wsG) by (subst limit0; destruct (Z.ltb_spec (ds_w_size d - 262) (ds_strstart d)); lia).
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
    assert (T1 : ds_w_mask d = wsG - 1) by lia.
    assert (T6 : 0 <= ds_strstart d /\ ds_strstart d + 258 < 2 * wsG) by lia.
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
    assert (T1 : ds_w_mask d = wsG - 1) by lia.
    assert (T6 : 0 <= ds_strstart d /\ ds_strstart d + 258 < 2 * wsG) by lia.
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
