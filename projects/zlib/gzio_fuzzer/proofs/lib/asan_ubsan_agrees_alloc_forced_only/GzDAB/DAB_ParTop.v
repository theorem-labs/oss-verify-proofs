(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_slow_kit Zl_dparams.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_iface Zg_defl_ifaceA Zg_defl_iface2A Z_slowA_defs Zg_slowA_ledger Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zl_defl_ifaceA Zl_dparamsA_kit Zl_dparamsA_kit2 Zl_dparamsA_epi Zl_dparamsA_tbl Zl_dparamsA_lv2 Zl_dparamsA_front Zl_dparamsA_flush.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Stmt4 DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require DeflateParams.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** Model facts over [DAB_ParStmt]'s definitions (the projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_ParTop.v proofs, unchanged) *)

Lemma dparams_strmB : forall s level strategy, ds_strm (set_strategy (dparams_set_level s level) strategy) = ds_strm s.
Proof.
  intros s level strategy. unfold dparams_set_level.
  destruct (configuration_table level) as [[[good lazy] nice] chain].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; reflexivity.
Qed.

Lemma W_set_strategyB : forall s v, za_W (set_strategy s v) = za_W s.
Proof. intros s v. apply za_W_same; reflexivity. Qed.

Lemma W_dparams_lvB : forall s level strategy, za_W (set_strategy (dparams_set_level s level) strategy) = za_W s.
Proof.
  intros s level strategy. unfold dparams_set_level.
  destruct (configuration_table level) as [[[good lazy] nice] chain].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; apply za_W_same; reflexivity.
Qed.

Lemma dpf_rangeB : forall s level strategy, 0 <= dparams_forced s level strategy <= 1.
Proof.
  intros s level strategy. unfold dparams_forced.
  destruct (deflateStateCheck s); [lia|]. destruct (_ || _ || _ || _); [lia|].
  destruct (dparams_flushes _ _ _); [apply dfc_range| lia].
Qed.

Lemma dpf_okB : forall s level strategy, deflateStateCheck s = false -> dp_valid level strategy ->
  dparams_forced s level strategy = if dparams_flushes s (dp_level level) strategy then defl_forced_core s Z_BLOCK else 0.
Proof.
  intros s level strategy HC HV. unfold dparams_forced. rewrite HC. unfold dp_valid in HV.
  replace ((dp_level level <? 0) || (9 <? dp_level level) || (strategy <? 0) || (Z_FIXED <? strategy)) with false; [reflexivity|].
  symmetry. rewrite !Bool.orb_false_iff, !Z.ltb_ge. lia.
Qed.

(** the level change's state, as the table walk writes it (P.Zl_dparams.dp_set_level_eq for the ASan library's model copy) *)
Lemma dp_set_level_eqB : forall X level strategy,
  set_strategy (dparams_set_level X level) strategy = P.Zl_dparams.dp_tbl_st (P.Zl_dparams.dp_pre X) level strategy.
Proof.
  intros X level strategy. unfold dparams_set_level, P.Zl_dparams.dp_tbl_st, P.Zl_dparams.dp_pre.
  destruct ((ds_level X =? 0) && negb (ds_matches X =? 0)); [destruct (ds_matches X =? 1)|];
    destruct (configuration_table level) as [[[g l] n] c]; reflexivity.
Qed.

(** the two copies of the flush test agree (the front walk states Z.DeflateParams'; the statement the ASan library's model's) *)
Lemma dpf_same : forall s level strategy, DeflateParams.dparams_flushes s level strategy = dparams_flushes s level strategy.
Proof. reflexivity. Qed.

(** ** After the prologue: the frame written, nothing else (the entry lemma of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_ParKit.v, on bsegs and 112) *)
Section ENTRY.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis LO : lo + Zl_defl_ifaceA.ZA_DPARAMS_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.

Lemma SINVP_entry : forall (d : deflate_state) (m1 : mem) (j0 : list byte),
  denvA RT Σ0 me L sp_ lo -> DREP haI bsegs me L d -> din bsegs me L inp -> dout bsegs me L rest0 (ds_strm d) ->
  Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  munch [(lo, sp_)] me m1 -> wmono bsegs me m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (sp_ + -112) ->
  rw_cells bsegs m1 (sp_ + -112) (FRMP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0) ->
  exists zp1 zp2 zp3 zresv, SINVP RT Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me Σ0 0 d m1 j0 zp1 zp2 zp3 zresv.
Proof.
  intros d m1 j0 ENV [ZS ST] DIN DOUT RMd MU1 WM1 MI1 STK1 FR1.
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP ALs SP0 LV FRM0 ZSH FRS LIBm].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof LO as LO'. unfold Zl_defl_ifaceA.ZA_DPARAMS_STACK, ZA_DEFL_STACK, RT_STACK in LO'.
  assert (ART1 : ART RT Σ0 m1).
  { apply (ART_of_munch RT AF Σ0 me m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil].
    intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS). exists zp1, zp2, zp3, zresv.
  split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]]|]. split.
  { constructor.
    - exact ART1.
    - exact MI1.
    - exact STK1.
    - exact LOW.
    - unfold USTACK_TOP in *; lia.
    - clear - AL; Z.div_mod_to_equations; lia.
    - lia.
    - exact LV.
    - exact FRM0.
    - apply (zsh_munch bsegs _ me m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
    - exact FRS.
    - apply (LIB_A_of_munch me m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx.
      unfold SEGTOP_A in Rx. cbn [outside]. lia. }
  split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
  split; [exact WM1|]. split; [exact FR1|]. split.
  { apply (DST_agree haI bsegs me m1 L d ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
  split.
  { (* A.ZG_dview's agree_iv forms, qualified: B.D_kit's rw_cells_agree / bytes_at_agree (agree_on) shadow them here *)
    pose proof (rw_cells_bound bsegs me _ _ ZS) as ZB.
    assert (EZ : Z.of_nat (cells_size (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv)) = 112).
    { unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity. }
    apply (ZG_dview.rw_cells_agree bsegs me m1 _ _ ZS). rewrite EZ in ZB |- *.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
  split; [| split; [exact RMd|]].
  { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
  unfold din in *. apply (ZG_dview.bytes_at_agree bsegs me m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
  try unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia].
Qed.
End ENTRY.

(** ** The post "the continuation at this state" (KQP (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_ParKit.v), on bsegs) *)
Section KQS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis MST : mat_stable PMc.

Definition KQPB (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> rz bsegs c T.

Lemma KQPB_close : forall T Σc ms0 c, evt bsegs (KQPB T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> rz bsegs c T.
Proof.
  intros T Σc ms0 c W Hc. to_cps RT AF W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.
End KQS.

(** ** The theorem *)
Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis HDEFL : deflate_in_cpsG4 RT.

Theorem deflateParams_proofB : deflateParams_cpsA RT.
Proof.
  unfold deflateParams_cpsA.
  intros until lo. intros FDO MST -> -> -> -> DR DIN DOUT ENV DEPTH CRED BEL IO INO ONO SYE RLA RAI SN0 MA0 PATH AVN ROOM.
  intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP ALs SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold DAB_ParStmt.ZA_DPARAMS_STACK, ZA_DEFL_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  assert (DEPTHk : lo + Zl_defl_ifaceA.ZA_DPARAMS_STACK <= sp_) by exact DEPTH.
  pose proof (st_lay _ _ _ _ _ _ (proj2 DR)) as LAY.
  assert (G_LO : lo + 512 <= sp_) by lia.
  destruct PATH as (HST & RLV & RSG & RLF & RLI & RSI & PV).
  pose proof (dsc_ok d HST) as DSC.
  pose proof (proj1 (dpf_rangeB d level strategy)) as FO0.
  assert (WP0 : forall X, za_W X = za_W d -> 0 <= za_wpost d X (dparams_forced d level strategy)).
  { intros X EW. unfold za_wpost. rewrite EW. apply Z.div_pos; lia. }
  revert PV ROOM Hk. generalize (deflateParams_core_bad d level strategy DSC) as EBAD.
  generalize (deflateParams_core d level strategy) as R. intros R EBAD PV ROOM Hk.

  (* the returns *)
  assert (KX : forall Σc k X rc, R = (X, rc) -> k <= za_wpost d X (dparams_forced d level strategy) ->
            SKPret RT Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m T Σc k rc X).
  { intros Σc k X rc ER KB.
    apply (dpA_epi RT AF Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTHk G_LOS G_SPH T Σc
             (za_wpost d X (dparams_forced d level strategy)) k rc X KB).
    intros c' Hc'. apply Hk. rewrite ER. cbn [fst snd]. rewrite Z_to_bv_mod64. exact Hc'. }
  (* the level change: W kept *)
  assert (KLV : forall Σc k lv X, 0 <= lv <= 9 -> 0 <= strategy <= 4 -> k <= za_wpost d X (dparams_forced d level strategy) ->
            dparams_lvA lv strategy R X ->
            SKPlv RT Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m T Σc k lv strategy X).
  { intros Σc k lv X RL9 RS4 KB (RLX & RMX & HEQ & HNE).
    apply (glue_lv RT AF MSET Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m FDO MST DEPTHk G_LOS G_SPH LAY BEL IO ALs INO ONO
             T Σc k lv strategy X RL9 RS4 RLX RMX).
    - intros NE Z0 M0. exact (proj1 (HNE NE) Z0 M0).
    - intros EQ. apply (KX Σc k (set_strategy X strategy) 0 (HEQ EQ)). unfold za_wpost in KB |- *. rewrite W_set_strategyB. exact KB.
    - intros NE.
      apply (glue_tbl RT AF Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTHk G_LOS G_SPH LAY BEL IO ALs ONO
               T Σc k lv strategy (P.Zl_dparams.dp_pre X) RL9 RS4).
      rewrite <- dp_set_level_eqB.
      apply (KX Σc k (set_strategy (dparams_set_level X lv) strategy) 0 (proj2 (HNE NE))).
      unfold za_wpost in KB |- *. rewrite W_dparams_lvB. exact KB. }
  (* the room for the output so far *)
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. destruct (dp_valid_dec level strategy) as [HV|NV].
    + destruct (PV HV) as [PFL PNF].
      destruct (dparams_flushes d (dp_level level) strategy) eqn:EF.
      * destruct (PFL eq_refl) as (PG & _ & _ & _ & _ & OLE1 & _). cbv zeta in PG. destruct PG as ([OLE0 _] & _).
        eapply Nat.le_trans; [exact OLE0|]. eapply Nat.le_trans; [exact OLE1| exact ROOM].
      * destruct (PNF eq_refl) as (_ & _ & E1 & E2). destruct (Z.eq_dec (ds_level d) (dp_level level)) as [EL|NL].
        -- rewrite (E1 EL) in ROOM. exact ROOM.
        -- destruct (E2 NL) as [_ ER]. rewrite ER in ROOM. cbn [fst] in ROOM. rewrite dparams_strmB in ROOM. exact ROOM.
    + rewrite (EBAD NV) in ROOM. exact ROOM. }

  pose proof DR as [(zp1 & zp2 & zp3 & zresv & ZS0) ST0'].
  refine (KQPB_close RT AF PMc MST T Σ _ c _ Hc). unfold entry_st.
  eapply evt_cut.
  { exact (dpA_frontw2 RT AF Σ L lo sp_ gp (wz TP_A) G_LO G_LOS G_SPH LAY BEL LOW LV m d level strategy
             ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (fcv fc) zp1 zp2 zp3 zresv
             ST0 MI0 ART0 LIBm ST0' ZS0 ZSH HST RLI RSI RLV RSG RLF). }
  intros ms (m1 & j0 & PST & MU1 & WM1 & MI1 & STK1 & FR1).
  destruct (SINVP_entry RT AF Σ L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m DEPTHk G_LOS G_SPH LAY BEL IO ALs d m1 j0
              ENV DR DIN DOUT RMd MU1 WM1 MI1 STK1 FR1) as (zq1 & zq2 & zq3 & zqv & SINV).
  destruct PST as [[NV (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->)]
                  |[HV (y5 & y13 & y14 & y15 & y16 & y17 & ->)]].
  - (* Z_STREAM_ERROR *)
    apply evt_done. intros c' Hc'.
    exact (KX Σ 0 d (-2) (EBAD NV) (WP0 d eq_refl) x1 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              F fc m1 j0 zq1 zq2 zq3 zqv c' SINV Hc').
  - rewrite dpf_same.
    destruct (PV HV) as [PFL PNF]. pose proof HV as HV'. unfold dp_valid, Z_FIXED in HV'.
    destruct (dparams_flushes d (dp_level level) strategy) eqn:EF; cbv iota.
    + (* deflate(strm, Z_BLOCK) first *)
      apply evt_done. intros c' Hc'.
      destruct (PFL eq_refl) as (PG & RAI1 & RSS1 & RLA1 & RBS1 & OLE1 & RRC & EM2 & EM5 & LVP).
      assert (FE : dparams_forced d level strategy = defl_forced_core d 5) by (rewrite (dpf_okB d level strategy DSC HV), EF; reflexivity).
      assert (KB : 0 + za_wpost d (fst (deflate_core d 5)) (defl_forced_core d 5) <= za_wpost d (fst (deflate_core d 5)) (dparams_forced d level strategy))
        by (rewrite FE; lia).
      assert (PF : SKPfl RT Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m T Σ 0 (dp_level level) strategy d).
      { apply (glue_flush RT AF HDEFL Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m FDO MST DEPTHk G_LOS G_SPH LAY BEL IO ALs INO ONO
                 T Σ 0 (dp_level level) strategy d ltac:(lia) ltac:(lia) PG AVN SYE RLA SN0 MA0).
        - unfold DAB_ParStmt.ZA_DPARAMS_COSTG in CRED. rewrite FE in CRED. exact CRED.
        - eapply Nat.le_trans; [exact OLE1| exact ROOM].
        - cbv zeta. split; [exact RAI1|]. split; [exact RSS1|]. split; [exact RLA1|]. split; [exact RBS1| exact RRC].
        - intros Σ' E. exact (KX Σ' _ _ _ (EM2 E) KB).
        - intros Σ' NE HC. exact (KX Σ' _ _ _ (EM5 NE HC) KB).
        - intros Σ' NE A0 S0. exact (KLV Σ' _ (dp_level level) _ ltac:(lia) ltac:(lia) KB (LVP NE A0 S0)). }
      exact (PF ra y5 t1 t2 y13 y14 y15 y16 y17 s3 s9 s10 s11 t3 t4 t5 t6 F fc m1 j0 zq1 zq2 zq3 zqv c' SINV Hc').
    + (* no flush: the level change *)
      apply evt_done. intros c' Hc'.
      exact (KLV Σ 0 (dp_level level) d ltac:(lia) ltac:(lia) (WP0 d eq_refl) (PNF eq_refl)
                ra y5 t1 t2 (wz (dl_S L)) y13 y14 y15 y16 y17 s3 s9 s10 s11 t3 t4 t5 t6 F fc m1 j0 zq1 zq2 zq3 zqv c' SINV Hc').
Qed.
End THM.
