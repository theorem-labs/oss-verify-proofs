(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_itab.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 96 of its 167 lines of code are new or changed and 2263 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_dkit Zh_kit Z_itab_pure Z_itab_ldefs Z_itab_sort.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inftrees ItableModel ItableModel2 RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout Z_bkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface R_cache_defs R_isPoisoned D_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_iimgA ZA_itab_kit Z_infl_ifaceA Z_itabA_defs Z_itabA_ldefs Z_itabA_next.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_itabA_sort () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_defs4itxA00I47Corelib4Init9Datatypes4list00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_sort4ITSM00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_defs3ITM00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_defs6tx_spaK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_defs5tx_FrK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit4u16sC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;ZA_itab_kit5av16sC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4av16C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5il_AsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_defs4tx_LC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr6u32arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4av32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_defs7tx_lensC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit3zshK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_defs5tx_W1C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_defs5tx_m0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<Z_itabA_defs3ITM01".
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
Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Lemma mul32_shr32 : forall x, 0 <= x -> (x * 4294967296) ≫ 32 = x.
Proof. intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296. rewrite Z.div_mul by lia. reflexivity. Qed.
Lemma shl1 : forall x, x ≪ 1 = 2 * x.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Record ITSM (X : itxA) (loc : list cell) (cnt o w tb : arr) (m : mem) : Prop := mkITSM {
  sm_loc : rw_cells bsegs m (tx_spa X + 16) loc;   (* the frame record starts at 16 at 1.4 (Z_itabA_defs it_loc) *)
  sm_ofs : u8arr bsegs m (tx_Fr X + 98) (u16s (av16s o 1 15));
  sm_cnt : u8arr bsegs m (tx_Fr X + 32) (u16s (av16 cnt 16));
  sm_work : u8arr bsegs m (il_As (tx_L X) + 808) (u16s (av16 w 288));
  sm_codes : u32arr bsegs m (il_As (tx_L X) + 1384) (av32 tb 1444);
  sm_lens : u8arr bsegs m (il_As (tx_L X) + 168) (u16s (av16 (tx_lens X) 320));
  sm_zc : zsh bsegs m (tx_Fr X + 32) 4;
  sm_zo : zsh bsegs m (tx_Fr X + 96) 4;
  sm_mi : mem_inv bsegs m;
  sm_mu : munch (tx_W1 X) (tx_m0 X) m;
  sm_wm : wmono bsegs (tx_m0 X) m }.

Lemma ITSM_ITM : forall X loc cnt o w tb m, ITSM X loc cnt o w tb m -> ITM X loc cnt o w tb m.
Proof. ltac2:(KReplay.run1 (kr_t_Z_itabA_sort ()) [] "p%1p'2g0000g001Lg001lO1g003CS10Q10Q10Q10g004VS11g0059S12g005WS13Q13Q13Q13Q13Q13g006<S14O1O1S15O1S16O1S17O1S18O1O1O1g006aQ11Q12Q16O1O1O1pB1000g007CS19f6f5f4f3f2f1f0O7Q19f7f6f5f4f3f2f1g008_f8f7f6f5f4f3f2O7f0g00::g00;RS1:f<g00<iS1;g00=FfBO1g00>bS1<Q17O1S1=O2fAO4g00?@S1>Q1:f=Q1;g00@TS1?fCO1Q1<Q13g00AoS1@Q13Q13Q13Q1@Q14O1O1O1S1AO1S1BO1O1O1O2g00BTS1Cg00Cgf@Q1<Q14O1Q1<Q1@Q1@Q1@Q14O1O1O1O1O3O1O4Q1>Q1:f>Q1;Q1?fDO1Q1<Q18O1S1DO2Q1Cg00EAS1EfBQ1=O2O1O4Q1>Q1:f?Q1;g00FVS1Fg00GkS1GfEO1O1Q1<Q13Q13Q13Q1@Q13Q1@Q1AO1O1O1O1O1O1O1O2Q1CQ1EfAQ1<Q13Q13Q13Q13Q13Q1@Q15O1O1O1O1O1O1O1O2O1O4g00IEQ1:f@Q1;Q1FQ1GfFO1O1Q1<Q13Q13Q13Q1@Q13Q1@Q1@Q13Q1@Q13Q14O1O1S1HO1S1IO1S1JO1O1O1O1O1O1O1O2g00JZfAQ1<Q13Q13Q1@Q13Q13Q1@Q13Q1@Q1HO1O1O1O1O1O1O1O1O1O2O4Q1>Q1:fAQ1;Q1FQ1GfGO1O1Q1<Q13Q13Q13Q1JO1O1O1O1O2Q1CQ1Eg00KofGO1Q1<Q13Q13Q13Q13Q13Q1IO1O1O1O1O1O1O2O1O4g00MLS1KQ1:fBQ1;Q1?fHO1Q1DO2g00N_S1LQ1LQ1LQ1Lg00O>O1O1O1O1S1MO4Q1KQ1:fCQ1;Q1?fIO1Q1<Q13Q13Q1BO1O1O1O2Q1MO4g00O]Q1:fDO2g00Q3g00RIfKO1g00SdS1NfKO1fEO3g00U?Q1:Q1NfLO1fFO3g00VUfMfLfKfJfIfHfGf:f9f8f7f6f4f3f2f1f0OAi201KpB0120i211JpB0121i221IpB0122i231HpB0123i241GpB0124i251FpB0125i261EpB0126i271DpB0127i281CpB0128i291BpB0129i2:1ApB012:f:f9f8f7f6f5f4f3f2f1f0O;i2;6sm_loci2<6sm_ofsi2=6sm_cnti2>7sm_worki2?8sm_codesi2@7sm_lensi2A5sm_zci2B5sm_zoi2C5sm_mii2D5sm_mui2E5sm_wmn7000000010000001;112;12<12=12>12?12@12A12B12C12D12Ei2F2H0pB012Fi2G1mpB012Gi2H2tbpB012Hi2I1wpB012Ii2J1opB012Ji2K3cntpB012Ki2L3locpB012Li2M1XpB012Mo").
Qed.

Definition sort_post (X : itxA) (loc : list cell) (cnt o w tb : arr) (root max min : Z) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 x10 x11 x16 x17 x25 x28 x29 x30 x31 m',
    ms' = MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) x16 x17
                 (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) x25
                 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31) (tx_F X) (wz PC_IT_TYPE) (tx_fc X) None m' (seg_rom bsegs)
    /\ ITSM X loc cnt o w tb m'.

Section SORT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_sort_loop : forall n X loc cnt o0 w0 tb (m : mem) (sym root max min : Z)
    (x1 x10 x11 x25 x31 : word),
  let o := fst (itm_sort_k (tx_lens X) (tx_lofs X) sym o0 w0) in
  let w := snd (itm_sort_k (tx_lens X) (tx_lofs X) sym o0 w0) in
  ITSM X loc cnt o w tb m -> Z.of_nat (cells_size loc) = 112 ->   (* 14 cells at 1.4 (it_loc gains c16) *)
  itx_okA X -> itx_rtA RT Σ X -> 0 <= sym < tx_codes X -> tx_codes X - sym <= Z.of_nat n ->
  (forall i, 0 <= arr_get o0 i < 65536) -> arr_len o0 = 16 -> ty16 w0 -> arr_len w0 = 288 -> ty16 (tx_lens X) ->
  (forall i, 0 <= i < tx_codes X -> arr_get (tx_lens X) (tx_lofs X + i) <= 15) ->
  snd (itm_sort_ok_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 288) = true ->
  evt bsegs (sort_post X loc cnt (fst (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) (snd (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) tb root max min)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) (wz (18446744073709551615 - (tx_Fr X + 96))) (wz 0) (wz (18446744073709551615 - tx_lensA X)) (wz (tx_usp X)) (wz (tx_spa X)) x10 x11
             (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) (wz (tx_Fr X + 96)) (wz sym)
             (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) x25
             (wz (shad (tx_Fr X))) (wz (tx_Fr X)) (wz 16) (wz (tx_codes X)) (wz 1) x31) (tx_F X) (wz PC_IT_SORT) (tx_fc X) None m (seg_rom bsegs)).
Proof using AF.
  induction n as [|n IH]; intros until x31; intros o w SM SZ XO XR Rsym Rn TYO0 LO0 TYW0 LW0 TYL L15 SOK; [lia|].
  pose proof XO as XO'. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  destruct SM as [LOC OFS CNT Gw Gc Gl ZC ZO MI MU WM]. unfold tx_W1 in MU. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  assert (ELA : tx_lensA X = il_As (tx_L X) + 168 + 2 * tx_lofs X) by reflexivity.
  pose proof (av16s_zlength o 1 15 ltac:(lia)) as L16o. pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c.
  pose proof (av16_zlength w 288 ltac:(lia)) as L16w. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32. pose proof (av16_zlength (tx_lens X) 320 ltac:(lia)) as L16l.
  pose proof (itm_sort_k_len (tx_lens X) (tx_lofs X) sym o0 w0) as [LO LW]. fold o in LO. fold w in LW.
  pose proof (itm_sort_k_offs_ty (tx_lens X) (tx_lofs X) sym o0 w0 TYO0) as TYO. fold o in TYO.
  pose proof (itm_sort_k_work_range (tx_lens X) (tx_lofs X) sym o0 w0 TYW0) as TYW. fold w in TYW.
  set (l := arr_get (tx_lens X) (tx_lofs X + sym)). pose proof (TYL (tx_lofs X + sym)) as Rl. pose proof (L15 sym ltac:(lia)) as Rl15. fold l in Rl, Rl15.

  assert (TAIL : forall (m1 : mem) (y10 y11 y31 : word),
    ITSM X loc cnt (fst (itm_sort_k (tx_lens X) (tx_lofs X) (sym + 1) o0 w0)) (snd (itm_sort_k (tx_lens X) (tx_lofs X) (sym + 1) o0 w0)) tb m1 ->
    evt bsegs (sort_post X loc cnt (fst (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) (snd (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) tb root max min)
      (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) (wz (18446744073709551615 - (tx_Fr X + 96))) (wz 0) (wz (18446744073709551615 - tx_lensA X)) (wz (tx_usp X)) (wz (tx_spa X)) y10 y11
               (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) (wz (tx_Fr X + 96)) (wz sym)
               (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) x25
               (wz (shad (tx_Fr X))) (wz (tx_Fr X)) (wz 16) (wz (tx_codes X)) (wz 1) y31) (tx_F X) (wz PC_IT_SORTN) (tx_fc X) None m1 (seg_rom bsegs))).
  { intros m1 y10 y11 y31 SM1. pose proof SM1 as [LOC1 OFS1 CNT1 Gw1 Gc1 Gl1 ZC1 ZO1 MI1 MU1 WM1].
    unfold PC_IT_SORTN. zs. zs. br_cases KE.
    -
      replace (sym + 1) with (tx_codes X) in SM1 by lia.
      apply evt_done. unfold sort_post, PC_IT_TYPE. do 14 eexists. split; [reflexivity| exact SM1].
    - eapply (IH X loc cnt o0 w0 tb m1 (sym + 1)); [exact SM1| exact SZ| exact XO'| exact XR| lia| lia| exact TYO0| exact LO0| exact TYW0| exact LW0| exact TYL| exact L15| exact SOK]. }
  rewrite itm_sort_k_step in TAIL by lia. unfold sort_body in TAIL.
  rewrite (surjective_pairing (itm_sort_k (tx_lens X) (tx_lofs X) sym o0 w0)) in TAIL. fold o w l in TAIL.
  unfold PC_IT_SORT.

  zs. rewrite (shl1 sym). ustep PC_IT_TRAP. ustep PC_IT_TRAP. zs.
  zs. zs. zs. zs. if_false.
  pose proof (u16arr_read bsegs _ (il_As (tx_L X) + 168) (av16 (tx_lens X) 320) (tx_lofs X + sym) _ (wa (tx_lensA X + 2 * sym)) Gl
                (av16_nth (tx_lens X) 320 (tx_lofs X + sym) ltac:(lia)) ltac:(lia) ltac:(unfold tx_lensA; f_equal; lia)) as RD.
  zs. rewrite zx16_small by lia. clear RD. fold l. zs. br_cases K.
  -
    replace (l =? 0) with true in TAIL by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in TAIL.
    apply TAIL. split; assumption.
  - replace (l =? 0) with false in TAIL by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in TAIL.
    pose proof (TYO l) as Rol. set (ol := arr_get o l) in *.
    assert (Rol2 : ol < 288).
    { pose proof (itm_sort_ok_k_inv (tx_lens X) (tx_lofs X) o0 w0 288 sym ltac:(lia)
                    (itm_sort_ok_k_le (tx_lens X) (tx_lofs X) o0 288 (tx_codes X) (sym + 1) ltac:(lia) SOK)) as [_ B].
      fold o l in B. specialize (B ltac:(lia)). lia. }

    ustep PC_IT_TRAP. zs. rewrite (shl1 l). ustep PC_IT_TRAP. zs.
    zs. zs. zs. zs. if_false.
    pose proof (u16arr_read bsegs _ (tx_Fr X + 98) (av16s o 1 15) (l - 1) _ (wa (tx_Fr X + 96 + 2 * l)) OFS
                  (av16s_nth o 1 15 (l - 1) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD.
    replace (1 + (l - 1)) with l in RD by lia. fold ol in RD.
    zs. rewrite zx16_small by lia. clear RD. zs. zs. rewrite (shl1 ol). zs.

    pose proof (u16arr_store_ok bsegs _ (tx_Fr X + 98) (av16s o 1 15) (l - 1) (wa (tx_Fr X + 98 + 2 * (l - 1))) OFS
                  ltac:(rewrite av16s_length; lia) eq_refl) as SOK0.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?wv)) _) =>
      let E := addr_expr a0 in
      pose proof (av16s_write m0 (tx_Fr X + 98) o 1 15 (l - 1) wv (wrap16 (ol + 1)) OFS ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(apply le2_wz_wrap16)) as OFS';
      unfold u16arr in OFS'; replace (tx_Fr X + 98 + 2 * (l - 1)) with E in OFS' by lia end.
    replace (1 + (l - 1)) with l in OFS' by lia.
    pose proof (av16s_zlength (arr_set o l (wrap16 (ol + 1))) 1 15 ltac:(lia)) as L16o'.
    clear OFS L16o. store_done. rename OFS' into OFS. try clear SOK0.

    ustep PC_IT_TRAP. zs. zs. rewrite xor_guard1 by lia. ustep PC_IT_TRAP. ustep PC_IT_TRAP. ustep PC_IT_TRAP. ustep PC_IT_TRAP.
    zs. zs. zs. zs. if_true.
    unfold PC_IT_SORTS.
    st16 Gw w 288 (il_As (tx_L X) + 808) ol (wrap16 sym) ltac:(apply le2_wz_wrap16).
    apply TAIL. split; try assumption.
Qed.

Lemma itab_sort : forall X loc cnt o0 w0 tb (m : mem) (root max min : Z)
    (x1 x5 x6 x7 x10 x11 x17 x28 x29 x30 x31 : word),
  ITSM X loc cnt o0 w0 tb m -> Z.of_nat (cells_size loc) = 112 ->   (* 14 cells at 1.4 (it_loc gains c16) *)
  itx_okA X -> itx_rtA RT Σ X -> (forall i, 0 <= arr_get o0 i < 65536) -> arr_len o0 = 16 -> ty16 w0 -> arr_len w0 = 288 -> ty16 (tx_lens X) ->
  (forall i, 0 <= i < tx_codes X -> arr_get (tx_lens X) (tx_lofs X + i) <= 15) ->
  snd (itm_sort_ok_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 288) = true ->
  evt bsegs (sort_post X loc cnt (fst (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) (snd (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) tb root max min)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11
             (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) (wz (tx_Fr X + 96)) x17
             (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) (wz (tx_codes X))
             (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31) (tx_F X) (wz PC_IT_SORT0) (tx_fc X) None m (seg_rom bsegs)).
Proof using AF.
  intros until x31; intros SM SZ XO XR TYO0 LO0 TYW0 LW0 TYL L15 SOK.
  pose proof XO as XO'. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof SM as [LOC OFS CNT Gw Gc Gl ZC ZO MI MU WM].
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  assert (ELA : tx_lensA X = il_As (tx_L X) + 168 + 2 * tx_lofs X) by reflexivity.
  assert (RLA : 0 < tx_lensA X /\ tx_lensA X + 2 * 320 < 2 ^ 62 /\ tx_lensA X mod 2 = 0) by (rewrite ELA; Z.div_mod_to_equations; lia).
  unfold PC_IT_SORT0. zs. br_cases K.
  -
    rewrite !itm_sort_k_0 by lia. cbn [fst snd].
    apply evt_done. unfold sort_post, PC_IT_TYPE. do 14 eexists. split; [reflexivity| exact SM].
  - ustep PC_IT_TRAP. zs. zs. rewrite (zb_lxor_ones (tx_Fr X + 96)) by lia. zs. al2 (tx_lensA X). zs. rewrite shl_32. zs. rewrite (zb_lxor_ones (tx_lensA X)) by lia. zs.
    zs. rewrite mul32_shr32 by lia. zs. replace (0 <? il_As (tx_L X) + 808) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z]. zs.
    eapply (itab_sort_loop (Z.to_nat (tx_codes X)) X loc cnt o0 w0 tb m 0);
      [cbv zeta; rewrite !itm_sort_k_0 by lia; cbn [fst snd]; exact SM| exact SZ| exact XO'| exact XR| lia| lia| exact TYO0| exact LO0| exact TYW0| exact LW0| exact TYL| exact L15| exact SOK].
Qed.
End SORT.
