(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                      md5                                 ; global table                     (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_itabA_next.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_itabA_next.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_itab_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_itab_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_itab_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_itab_next.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.ItableModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_itab_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_itabA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_itabA_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Section NEXT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_nextsym : forall X root max cnt wk tb ms (huff sym len incr : Z)
    x1 x5 x6 x7 x10 x11 x15 x16 x17 x24 x25 x28 x29 x30 x31 s32 s64 s80,
  ITL X root max PC_IT_HUFF (mkLS x1 x5 x6 x7 x10 x11 x15 x16 x17 x24 x25 x28 x29 x30 x31 s32 s64 s80) cnt wk tb ms ->
  x15 = wz len -> x24 = wz huff -> x11 = wz incr -> x31 = wz sym ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) -> incr = it_incr_back huff len ->
  0 <= sym < 288 -> 1 <= len <= 15 -> 0 <= huff < 65536 -> 1 <= max <= 15 -> ty16 wk -> ty16 cnt -> arr_len cnt = 16 ->
  (let c := wrap16 (arr_get cnt len - 1) in c = 0 -> len <> max ->
   let w' := arr_get wk (sym + 1) in sym + 1 < 288 /\ 0 <= w' /\ 0 <= tx_lofs X + w' < 320 /\ 1 <= arr_get (tx_lens X) (tx_lofs X + w') <= 15) ->
  (* [A14] g-residue 11-11: 1.4's temps here are t2 (x7) and t0 (x5), so t1 (x6, bits) and a7 (x17, drop) are
     carried (1.3.1: temps t1 / a7); 1.4 reloads t4 = match from slot 72 at         *)
  evt asegs (fun ms' => exists x7' x10' x11' x16' x5',
    let c := wrap16 (arr_get cnt len - 1) in
    ITL X root max (if (c =? 0) && (len =? max) then PC_IT_DONE else PC_IT_NEXT)
        (mkLS x1 x5' x6 x7' x10' x11' (wz (if (c =? 0) && negb (len =? max) then arr_get (tx_lens X) (tx_lofs X + arr_get wk (sym + 1)) else len))
              x16' x17 (wz (it_huff_next huff len)) x25 x28 (wz (tx_match X)) x30 (wz (sym + 1)) s32 s64 s80)
        (arr_set cnt len c) wk tb ms') ms.
Proof using AF.
  intros until s80; intros HL E15 E24 E11 E31 XO XR IST0 Hincr Rsym Rlen Rhuff Rmax TYW TYC LC Hnx. pose proof XO as XO'.
  itl_open HL; subst x15 x24 x11 x31; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (ilens_munch asegs (tx_m0 X) m _ _ _ (ist_lens _ _ _ _ _ IST0) MU (W1_apart_lens X XO')) as Gl.
  unfold ilens, u16arr in Gl. change (is_lens (tx_s X)) with (tx_lens X) in Gl. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.av16_zlength (tx_lens X) 320 ltac:(lia)) as L16l.
  assert (Rincr : 0 <= incr <= 16384).
  { rewrite Hincr, it_incr_back_rec, shl32_pow2' by lia. pose proof (incr_rec_range huff 32 (2 ^ (len - 1)) ltac:(apply Z.pow_nonneg; lia)).
    assert (2 ^ (len - 1) <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia). change (2 ^ 14) with 16384 in *. lia. }
  pose proof (TYC len) as Rcl. set (cl := arr_get cnt len) in *. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
  pose proof (land_le_r (Z.land (incr + -1) 18446744073709551615) huff ltac:(lia)) as Rl.
  unfold PC_IT_HUFF. zs. zs. rewrite zext32_x2 by lia. zs.

  (* [A14] 1.4: ld t4,72(s1) between the shadow load and its branch *)
  zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. zs.
  pose proof (u16arr_read asegs _ (tx_Fr X + 32) (av16 cnt 16) len (wz cl) (wa (tx_Fr X + 32 + 2 * len)) CNT (av16_nth cnt 16 len ltac:(lia)) ltac:(lia) eq_refl) as RD.
  zs. clear RD. zs. zs. zs. pose proof (huff_next_mach huff len Rhuff Rlen) as HN; cbv zeta in HN; rewrite <- Hincr in HN; rewrite HN; clear HN.
  zs. zs. zs. zs. zs.
  st16 CNT cnt 16 (tx_Fr X + 32) len (wrap16 (cl - 1)) ltac:(rewrite le2_swrap16_add by lia; do 3 f_equal; lia).
  zs. br_cases K; rewrite dec48_land in K by lia.
  -
    apply evt_done. do 5 eexists. cbv zeta. fold cl.
    replace (wrap16 (cl - 1) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb]. unfold PC_IT_NEXT. itl_close.
  -
    assert (Hc0 : wrap16 (cl - 1) = 0) by lia.
    zs. br_cases K2.
    +
      apply evt_done. do 5 eexists. cbv zeta. fold cl. replace (wrap16 (cl - 1) =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      replace (len =? max) with true by (symmetry; apply Z.eqb_eq; lia). cbn [andb negb]. unfold PC_IT_DONE. itl_close.
    +
      destruct (Hnx Hc0 ltac:(lia)) as (Rs1 & Rw1 & Rli & Rln).
      zs. zs. rewrite zext32_x2 by lia. zs.
      zs. zs. zs. zs. if_false.
      ld16 Gw wk 288 (il_As (tx_L X) + 808) (sym + 1) ltac:(apply TYW).
      zs. replace (arr_get wk (sym + 1) ≪ 1) with (2 * arr_get wk (sym + 1)) by (rewrite Z.shiftl_mul_pow2 by lia; lia). zs.
      zs. zs. zs. zs. if_false.
      pose proof (u16arr_read asegs _ (il_As (tx_L X) + 168) (av16 (tx_lens X) 320) (tx_lofs X + arr_get wk (sym + 1)) _
                    (wa (tx_lensA X + 2 * arr_get wk (sym + 1))) Gl (av16_nth (tx_lens X) 320 (tx_lofs X + arr_get wk (sym + 1)) ltac:(lia))
                    ltac:(lia) ltac:(unfold tx_lensA; f_equal; lia)) as RD.
      zs. rewrite zx16_small by lia. clear RD.
      apply evt_done. do 5 eexists. cbv zeta. fold cl. replace (wrap16 (cl - 1) =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      replace (len =? max) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb negb]. unfold PC_IT_NEXT. itl_close.
Qed.
End NEXT.
