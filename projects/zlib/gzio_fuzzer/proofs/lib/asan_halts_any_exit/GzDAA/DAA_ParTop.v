(* SPDX-License-Identifier: MIT *)
(** * GzDAA.DAA_ParTop: deflateParams (0x8d1c0) on gzio's ASan image

    [deflateParams_proofA] proves [DAA_ParStmt.deflateParams_cpsA] from deflate's own ASan statement
    ([DAA_Stmt4.deflate_in_cpsG4], the flush) and the runtime's memset contract (CLEAR_HASH), as the plain
    [deflateParams_spec4] (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzDP/DP_Proof.v) does: the entry ([DAA_ParFront.parA_front]) and its three exits, each
    closed at its continuation with the invariant [DAA_ParKit.PINVA_entry] makes after the prologue: the
    Z_STREAM_ERROR return ([DAA_ParEpi.parA_epig]), the level change ([DAA_ParLv3.stage_lvA]) and the flush
    ([DAA_ParFl.stage_flA], whose exits are the two error returns and the level change).  slide_hash is dict's
    [GzDPA.DPA_Slide] proof, through [DAA_ParLv2.lvA_test]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Zg_defl_ifaceA Zg_defl_iface2A Zg_slowA_ledger Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDAA Require Import DAA_Stmt4 DAA_ParModel DAA_ParDefs DAA_ParStmt DAA_ParKit DAA_ParEpi DAA_ParFront DAA_ParFl DAA_ParLv3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** the level change keeps the stream (the plain [dparams_strm] (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzDP/DP_Kit.v)) *)
Lemma dparams_strmA : forall s level strategy, ds_strm (set_strategy (dparams_set_level s level) strategy) = ds_strm s.
Proof.
  intros s level strategy. unfold dparams_set_level.
  destruct (configuration_table level) as [[[good lazy] nice] chain].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; reflexivity.
Qed.

(** ... and W *)
Lemma W_set_strategy : forall s v, za_W (set_strategy s v) = za_W s.
Proof. intros s v. apply za_W_same; reflexivity. Qed.

Lemma W_dparams_lv : forall s level strategy, za_W (set_strategy (dparams_set_level s level) strategy) = za_W s.
Proof.
  intros s level strategy. unfold dparams_set_level.
  destruct (configuration_table level) as [[[good lazy] nice] chain].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; apply za_W_same; reflexivity.
Qed.

(** deflateParams' forced flag ([DAA_ParStmt.dparams_forced]) on its paths *)
Lemma dpf_range : forall s level strategy, 0 <= dparams_forced s level strategy <= 1.
Proof.
  intros s level strategy. unfold dparams_forced.
  destruct (deflateStateCheck s); [lia|]. destruct (_ || _ || _ || _); [lia|].
  destruct (dparams_flushes _ _ _); [apply dfc_range| lia].
Qed.


Lemma dpf_ok : forall s level strategy, deflateStateCheck s = false -> dp_valid level strategy ->
  dparams_forced s level strategy = if dparams_flushes s (dp_level level) strategy then defl_forced_core s Z_BLOCK else 0.
Proof.
  intros s level strategy HC HV. unfold dparams_forced. rewrite HC. unfold dp_valid in HV.
  replace ((dp_level level <? 0) || (9 <? dp_level level) || (strategy <? 0) || (Z_FIXED <? strategy)) with false; [reflexivity|].
  symmetry. rewrite !Bool.orb_false_iff, !Z.ltb_ge. lia.
Qed.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis HDEFL : deflate_in_cpsG4 RT.

Theorem deflateParams_proofA : deflateParams_cpsA RT.
Proof.
  unfold deflateParams_cpsA.
  intros until lo. intros FDO MST -> -> -> -> DR DIN DOUT ENV DEPTH CRED BEL IO INO ONO SYE RLA RAI SN0 MA0 PATH AVN ROOM.
  intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP ALs SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (st_lay _ _ _ _ _ _ (proj2 DR)) as LAY.
  assert (G_LO : lo + 512 <= sp_) by lia.
  destruct PATH as (HST & RLV & RSG & RLF & RLI & RSI & PV).
  pose proof (dsc_ok d HST) as DSC.
  pose proof (proj1 (dpf_range d level strategy)) as FO0.
  (* the spend 0 against a state with d's W *)
  assert (WP0 : forall X, za_W X = za_W d -> 0 <= za_wpost d X (dparams_forced d level strategy)).
  { intros X EW. unfold za_wpost. rewrite EW. apply Z.div_pos; lia. }
  revert PV ROOM Hk. generalize (deflateParams_core_bad d level strategy DSC) as EBAD.
  generalize (deflateParams_core d level strategy) as R. intros R EBAD PV ROOM Hk.

  (* the returns *)
  assert (KX : forall Σc k X rc, R = (X, rc) -> k <= za_wpost d X (dparams_forced d level strategy) ->
            PKE RT Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m T Σc k rc X).
  { intros Σc k X rc ER KB.
    apply (parA_epig RT AF Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTH G_LOS G_SPH T Σc
             (za_wpost d X (dparams_forced d level strategy)) k rc X KB).
    intros c' Hc'. apply Hk. rewrite ER. cbn [fst snd]. exact Hc'. }
  (* the level change: W kept *)
  assert (KLV : forall Σc k lv X, 0 <= lv <= 9 -> 0 <= strategy <= 4 -> k <= za_wpost d X (dparams_forced d level strategy) ->
            dparams_lvA lv strategy R X ->
            PKLV RT Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m T Σc k lv strategy X).
  { intros Σc k lv X RL9 RS4 KB HLV.
    apply (stage_lvA RT AF AXF MSET Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m FDO MST DEPTH G_LOS G_SPH LAY BEL IO ALs INO ONO
             T Σc k lv strategy X R RL9 RS4 HLV).
    intros Σ'. assert (ER : R = (fst R, 0) /\ za_W (fst R) = za_W X).
    { destruct HLV as (_ & _ & E1 & E2). destruct (Z.eq_dec (ds_level X) lv) as [EL|NL].
      - rewrite (E1 EL). split; [reflexivity| cbn [fst]; apply W_set_strategy].
      - rewrite (proj2 (E2 NL)). split; [reflexivity| cbn [fst]; apply W_dparams_lv]. }
    destruct ER as [ER EW].
    apply (KX Σ' k (fst R) 0 ER). unfold za_wpost in KB |- *. rewrite EW. exact KB. }
  (* the room for the output so far *)
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. destruct (dp_valid_dec level strategy) as [HV|NV].
    + destruct (PV HV) as [PFL PNF].
      destruct (dparams_flushes d (dp_level level) strategy) eqn:EF.
      * destruct (PFL eq_refl) as (PG & _ & _ & _ & _ & OLE1 & _). cbv zeta in PG. destruct PG as ([OLE0 _] & _).
        eapply Nat.le_trans; [exact OLE0|]. eapply Nat.le_trans; [exact OLE1| exact ROOM].
      * destruct (PNF eq_refl) as (_ & _ & E1 & E2). destruct (Z.eq_dec (ds_level d) (dp_level level)) as [EL|NL].
        -- rewrite (E1 EL) in ROOM. exact ROOM.
        -- destruct (E2 NL) as [_ ER]. rewrite ER in ROOM. cbn [fst] in ROOM. rewrite dparams_strmA in ROOM. exact ROOM.
    + rewrite (EBAD NV) in ROOM. exact ROOM. }

  refine (KQP_close RT AF PMc MST T Σ _ c _ Hc). unfold entry_st.
  apply (parA_front RT AF Σ L lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d G_LO G_LOS G_SPH LAY BEL ENV DR
           (KQP RT PMc T Σ) level strategy t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc HST RLI RSI RLV RSG RLF).
  - (* Z_STREAM_ERROR *)
    intros NV j0 m' x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 (MU1 & WM1 & MI1 & STK1 & FR1).
    apply evt_done. intros c' Hc'.
    destruct (PINVA_entry RT AF Σ L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 m DEPTH G_LOS G_SPH LAY BEL IO ALs d m' j0
                ENV DR DIN DOUT RMd MU1 WM1 MI1 STK1 FR1) as (zp1 & zp2 & zp3 & zresv & SINV).
    exact (KX Σ 0 d (-2) (EBAD NV) (WP0 d eq_refl) x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F fc m'
              zp1 zp2 zp3 zresv j0 c' SINV Hc').
  - (* no flush: the level change *)
    intros HV EF j0 m' x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31 (MU1 & WM1 & MI1 & STK1 & FR1).
    apply evt_done. intros c' Hc'.
    destruct (PINVA_entry RT AF Σ L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 m DEPTH G_LOS G_SPH LAY BEL IO ALs d m' j0
                ENV DR DIN DOUT RMd MU1 WM1 MI1 STK1 FR1) as (zp1 & zp2 & zp3 & zresv & SINV).
    destruct (PV HV) as [_ PNF]. pose proof HV as HV'. unfold dp_valid, Z_FIXED in HV'.
    exact (KLV Σ 0 (dp_level level) d ltac:(lia) ltac:(lia) (WP0 d eq_refl) (PNF EF) x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31 F fc m'
              zp1 zp2 zp3 zresv j0 c' SINV Hc').
  - (* deflate(strm, Z_BLOCK) first *)
    intros HV EF j0 m' x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x23 x24 x25 x28 x29 x30 x31 (MU1 & WM1 & MI1 & STK1 & FR1).
    apply evt_done. intros c' Hc'.
    destruct (PINVA_entry RT AF Σ L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 m DEPTH G_LOS G_SPH LAY BEL IO ALs d m' j0
                ENV DR DIN DOUT RMd MU1 WM1 MI1 STK1 FR1) as (zp1 & zp2 & zp3 & zresv & SINV).
    destruct (PV HV) as [PFL _]. pose proof HV as HV'. unfold dp_valid, Z_FIXED in HV'.
    destruct (PFL EF) as (PG & RAI1 & RSS1 & RLA1 & RBS1 & OLE1 & RRC & EM2 & EM5 & LVP).
    assert (FE : dparams_forced d level strategy = defl_forced_core d 5) by (rewrite (dpf_ok d level strategy DSC HV), EF; reflexivity).
    assert (KB : 0 + za_wpost d (fst (deflate_core d 5)) (defl_forced_core d 5) <= za_wpost d (fst (deflate_core d 5)) (dparams_forced d level strategy))
      by (rewrite FE; lia).
    assert (PF : PKFL RT Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m T Σ 0 (dp_level level) strategy d).
    { apply (stage_flA RT AF HDEFL Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m FDO MST DEPTH G_LOS G_SPH LAY BEL IO ALs INO ONO
               T Σ 0 (dp_level level) strategy d ltac:(lia) ltac:(lia) PG AVN SYE RLA SN0 MA0).
      - unfold ZA_DPARAMS_COSTG in CRED. rewrite FE in CRED. exact CRED.
      - eapply Nat.le_trans; [exact OLE1| exact ROOM].
      - cbv zeta. split; [exact RAI1|]. split; [exact RSS1|]. split; [exact RLA1|]. split; [exact RBS1| exact RRC].
      - intros Σ' E. exact (KX Σ' _ _ _ (EM2 E) KB).
      - intros Σ' NE HC. exact (KX Σ' _ _ _ (EM5 NE HC) KB).
      - intros Σ' NE A0 S0. exact (KLV Σ' _ (dp_level level) _ ltac:(lia) ltac:(lia) KB (LVP NE A0 S0)). }
    exact (PF x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x23 x24 x25 x28 x29 x30 x31 F fc m' zp1 zp2 zp3 zresv j0 c' SINV Hc').
Qed.
End THM.
