(* The enqueue stage of a free over drain_stmtP and free_postLP: HMAP says that the runtime maps of the state
   after the release are among the free's start maps; every enqueue keeps the maps. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeKdef.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_thread.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_leaves.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_poison.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_setshadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_sec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_tlsgetaddr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_intalloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_quar_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qput.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qenqueue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qenqueue_N.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qenqueue_F.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qenqueue_M.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qenqueue_MF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_asan_free.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_refill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_trans.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_malstate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_geo0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillstmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillwf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rfkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillrun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_count.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillrev.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbmiss OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbgeo OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_free_fsb2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestmtP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeKdefP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeHP.

Lemma rtm_incl_eq : forall Σ Σ' : rtsA, rt_maps Σ' = rt_maps Σ -> incl (rt_maps Σ') (rt_maps Σ).
Proof. intros Σ Σ' E. rewrite E. apply incl_refl. Qed.

Section StageP.
Variables (Σ Σ1 : rtsA) (PMc : Model -> Prop) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' : word)
          (F : bvmap 5 word) (fc : bv 32) (m m4 : mem) (lo M n p : Z) (T : TSet).
Hypothesis DRAINP : drain_stmtP.
Hypothesis FC : fixed_commit_nodeK.
Hypothesis FCV : fixed_commit_nodeV.
Hypothesis FDO : vmkeep_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HW1 : rt_wf0 Σ1.
Hypothesis HP : pend_e Σ1 M n.
Hypothesis HPR : pot_room Σ1.
Hypothesis EL : live Σ1 = live_remove p (live Σ).
Hypothesis EF : frames Σ1 = frames Σ.
Hypothesis ELY : lay Σ1 = lay Σ.
Hypothesis EC : credit Σ1 = credit Σ.
Hypothesis HMAP : incl (rt_maps Σ1) (rt_maps Σ).
Hypothesis HLO : l_ACEIL (lay Σ) <= lo.
Hypothesis HLO2 : lo + 0x10000 <= bv_unsigned sp.
Hypothesis Husp : bv_unsigned sp + 16 <= USTACK_TOP.
Hypothesis ART4 : ARTc Σ1 m4.
Hypothesis MI4 : mem_inv asegs m4.
Hypothesis WM4 : wmono asegs m m4.
Hypothesis FK4 : fsb_keep (lay Σ1) m m4.
Hypothesis ST4 : stk asegs m4 lo (bv_unsigned sp + -2208).
Hypothesis RP4 : rt_pres (live Σ1) (frames Σ1) (bv_unsigned sp) m m4.
Hypothesis ICF : icpt_frame m4 (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5.
Hypothesis FR4 : qput_frame m4 (bv_unsigned sp + -2208) (Z_to_bv 64 (l_T (lay Σ1) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 0x57aa0)
    (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (M + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
    (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6.
Hypothesis HkP : forall c', free_postLP Σ PMc ra sp gp (Z_to_bv 64 0x5fd150) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c' -> realizes asegs c' T.
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation entry := (enq_entry_st (bv_unsigned sp) (l_T (lay Σ1)) M n gp t0' t1' t2' a5' a6' a7' s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m4).

Lemma es_finP : forall Σ2 F' c2, live Σ2 = live Σ1 -> frames Σ2 = frames Σ1 -> lay Σ2 = lay Σ1 -> credit Σ2 = credit Σ1 -> incl (rt_maps Σ2) (rt_maps Σ1) ->
  AST SEGTOP_A (rtA_allow Σ2) (enq_post Σ2 (live Σ1) (frames Σ1) ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc lo m)
    (fun mo => ARTM_A Σ2 mo /\ PMc mo) c2 -> realizes asegs c2 T.
Proof using DRAINP FDO MST EL EF ELY EC HMAP HLO HLO2 Husp HkP.
  intros Σ2 F' c2 E1 E2 E3 E4 E5 Hc2.
  apply (fin_from_enqP DRAINP Σ Σ2 PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc m lo p T c2 FDO MST
           ltac:(rewrite E1; exact EL) ltac:(rewrite E2; exact EF) ltac:(rewrite E3; exact ELY) ltac:(rewrite E4; exact EC) (incl_tran E5 HMAP)
           HLO HLO2 Husp); [|exact HkP].
  rewrite E1, <- EF. exact Hc2.
Qed.

Lemma es_newP : forall (j0 : nat) cf,
  (ql Σ1 = [] \/ exists pre ents0, nth_error (r_st (pr Σ1 24)) j0 = Some CkBatch /\ ql Σ1 = pre ++ [(p_abeg (l_SB (lay Σ1)) 24 j0, ents0)]
                                   /\ length ents0 = 1021%nat) ->
  AST SEGTOP_A (rtA_allow Σ1) (eq entry) (fun mo => ARTM_A Σ1 mo /\ PMc mo) cf -> realizes asegs cf T.
Proof using All.
  intros j0 cf Hq HA.
  pose proof (es_n _ _ _ HW1 HP) as Hn. pose proof (es_sp _ _ _ _ ELY HLO HLO2) as Hsp.
  assert (HLO' : l_ACEIL (lay Σ1) <= lo) by (rewrite ELY; exact HLO).
  destruct (ca Σ1 24) as [|x l0] eqn:Hca.
  - assert (H24 : 1 <= 24 <= 30) by lia.
    assert (H31 : 1 <= 24 <= 31) by lia.
    pose proof ST4 as (Hlo0 & _ & _).
    pose proof (pend_room_e Σ1 M n HW1 HP Hca) as HROOM.
    pose proof (rv_aw_wf Σ1 24 HW1 H24 HROOM) as HXwf.
    pose proof (rv_aw_bytes Σ1 24 HW1 H24 HROOM) as HXb.
    pose proof (rf_pot_grow2 Σ1 24 H31 HW1) as HPG.
    pose proof (refill_wf0 Σ1 24 H31 HW1 Hca HROOM HPR) as HWR.
    assert (HM : MEMK = 64) by reflexivity.
    assert (HMC : MCOST_PRIM = 2 ^ 20) by reflexivity.
    pose proof HPR as HPR0. unfold pot_room in HPR0. rewrite HM, HMC in HPR0.
    assert (HW1a : rt_wf0 (aw_push Σ1 (refill_aw Σ1 24))).
    { apply awp_wf0; [exact HW1 | exact HXwf |]. rewrite HM. lia. }
    assert (HWB : rt_wf0 (refillΣ (aw_push Σ1 (refill_aw Σ1 24)) 24)).
    { change (rt_wf0 (aw_push (refillΣ Σ1 24) (refill_aw Σ1 24))).
      apply awp_wf0; [exact HWR | exact HXwf |].
      change (aw (refillΣ Σ1 24)) with (aw Σ1). change (credit (refillΣ Σ1 24)) with (credit Σ1).
      rewrite HM. lia. }
    destruct (refill_jB Σ1 HW1 HROOM) as (jB & HjB & HjBidle).
    assert (HV : exists j0' st0, nth_error (r_st (pr (refillΣ Σ1 24) 24)) j0' = Some st0
      /\ ((j0' = jB /\ st0 = CkIdle /\ ql Σ1 = [])
          \/ (st0 = CkBatch /\ exists pre ents0, ql Σ1 = pre ++ [(p_abeg (l_SB (lay Σ1)) 24 j0', ents0)] /\ length ents0 = 1021%nat))).
    { destruct Hq as [Hq|(pre & ents0 & Hn0 & Hq & Hl)].
      - exists jB, CkIdle. split; [exact HjBidle | left; auto].
      - exists j0, CkBatch. split; [exact (rfs_keep Σ1 24 H31 HW1 24 j0 CkBatch Hn0) | right; split; [reflexivity | exists pre, ents0; auto]]. }
    destruct HV as (j0' & st0 & Hj0 & Hvar).
    assert (HUB : usp <= 2 ^ 47) by (unfold USTACK_TOP in Husp; lia).
    assert (W1 : forall ms, eq entry ms -> evt asegs (mfg_post Σ1 M n ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m) ms).
    { intros ms H. subst ms.
      exact (miss_front_g Σ1 M n m j0 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' F fc m4 lo HW1 Hn HLO' HLO2 Husp ART4 MI4 WM4 FK4 ST4 RP4 ICF FR4 Hca Hq). }
    apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ1) _ _ _ (fl_ASTA_mat_stable Σ1 PMc MST) W1) HA).
    intros c1 Hc1. destruct Hc1 as (Hmc & HP1 & HPM & HZ).
    destruct HP1 as (u0 & u1 & u2 & u4 & u5 & u6 & u7 & u3 & u8 & u9 & u10 & m5 & jf & E5 & ART5 & MI5 & WM5 & ST5 & RP5 & ICF5 & FR5 & RW5 & FK5).
    assert (HSP' : l_ACEIL (lay Σ1) + 0x400 <= usp) by lia.
    refine (cps_realizes asegs _ _ _ c1 (refill_revc Σ1 PMc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m5 24 lo FCV (vmkeep_vmgrow _ FDO) MST HW1 ART5 H24 Hca HROOM HPR MI5 ?[Pst] HLO' ?[Pl2] ?[Psp]) ?[Hent] ?[Hk]).
    [Hent]: { split; [exact Hmc|]. split; [exact (eq_sym E5)|]. split; [exact HPM | exact HZ]. }
    [Pst]: { rewrite zbu; [exact ST5 | lia]. }
    [Pl2]: { rewrite zbu; lia. }
    [Psp]: { rewrite zbu; lia. }
    [Hk]: {
    intros c2 Hc2.
    refine (cps_realizes asegs _ _ _ c2 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow (refillΣA Σ1 24)) _ _
              (fun ms' => exists F', enq_post (enq_new (refillΣA Σ1 24) [] jB M n) (live Σ1) (frames Σ1) ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc lo m ms')
              (fl_ASTA_mat_stable (refillΣA Σ1 24) PMc MST) ?[W2]) Hc2 ?[Hk2]).
    [W2]: {
      intros ms (m1 & WM1 & MU1 & HRF).
      destruct HRF as (m6 & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & E6) & ART6 & MI6 & WM6 & ST6 & MU6).
      subst ms.
      rewrite zbu in ST6 by lia. rewrite zbu in MU6 by lia.
      assert (WM' : wmono asegs m m1) by exact (wmono_trans asegs _ _ _ WM5 WM1).
      assert (FK' : fsb_keep (lay Σ1) m m1).
      { pose proof HW1 as (LOf & (RGf & _) & _). pose proof (RGf 24 H31) as (Uf & _).
        exact (fsb_keep_trans _ m m5 m1 FK5 (fsb_keep_munch _ _ m5 m1 MU1
                 (fsb_miss_of_pair _ _ (fsb_rvw (lay Σ1) LOf 24 (r_muser (pr Σ1 24)) ltac:(lia) ltac:(lia))))). }
      assert (RP' : rt_pres (live Σ1) (frames Σ1) usp m m1).
      { intros a Ha.
        rewrite (MU1 a (av_outside Σ1 24 usp HW1 H24 (bv_unsigned a) (av_client Σ1 24 usp HW1 H24 HSP' (bv_unsigned a) Ha))).
        exact (RP5 a Ha). }
      assert (ICF' : icpt_frame m1 usp ra s0 s1 s2 s3 s4 s5).
      { exact (icpt_frame_transport _ m5 m1 usp ra s0 s1 s2 s3 s4 s5 ICF5 MU1 WM1 (sh_dis Σ1 24 (usp - 2128) 2128 HW1 H24 ltac:(lia))). }
      assert (FR' : qput_frame m1 (usp + -2208) (Z_to_bv 64 (l_T (lay Σ1) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0)
          (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
          (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6).
      { exact (rw_cells_sh Σ1 24 m5 m1 (usp + -2208) _ HW1 H24 ltac:(lia) MU1 WM1 FR5). }
      assert (RW' : rw_cells asegs m1 (usp + -2208 + -64) [CB 8 jf; C8 (Z_to_bv 64 M); C8 (Z_to_bv 64 (l_T (lay Σ1) + 208));
                C8 (Z_to_bv 64 (usp + -2128)); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 (l_T (lay Σ1) + 80)); C8 (Z_to_bv 64 QUAR);
                C8 (Z_to_bv 64 0x3a378)]).
      { exact (rw_cells_sh Σ1 24 m5 m1 (usp + -2208 + -64) _ HW1 H24 ltac:(lia) MU1 WM1 RW5). }
      assert (Hm := miss_enq_g (aw_push Σ1 (refill_aw Σ1 24)) M n m jB j0' st0 usp HW1a HP Hca HWB (es_sp _ _ _ _ ELY HLO HLO2) HjB Hj0 Hvar
                      ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc m1 m6 lo jf (Z_to_bv 64 qenq_refill_ret) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                      eq_refl HLO' HLO2 Husp WM' FK' RP' ICF' FR' RW' ART6 MI6 WM6 ST6 MU6).
      refine (evt_mono asegs _ _ _ (evt_eq asegs _ _ _ ?[E] Hm) _).
      [E]: { rewrite (ret_pc_even qenq_refill_ret); [reflexivity | try unfold qenq_refill_ret; lia | reflexivity]. }
      intros ms' H. exists F'. exact H. }
    [Hk2]: {
      intros c3 Hc3. apply AST_exI in Hc3 as [F' Hc3].
      apply (es_finP (enq_new (refillΣA Σ1 24) [] jB M n) F' c3 eq_refl eq_refl eq_refl eq_refl (incl_refl _)).
      eapply AST_conseq; [exact Hc3 | intros ms H; exact H |].
      intros mo (Ha & Hp). split; [|exact Hp].
      exact (artm_conv (refillΣA Σ1 24) (enq_new (refillΣA Σ1 24) [] jB M n) mo eq_refl eq_refl (rt_eager_en _ _ _ _ _) Ha). }
    }
  - assert (Hne : x :: l0 <> []) by discriminate.
    destruct (exists_last Hne) as (cal & a & Hcal). rewrite Hcal in Hca.
    destruct (ca_last Σ1 cal a HW1 Hca) as (jB & -> & HjBidle).
    assert (HV : exists j0' st0, nth_error (r_st (pr Σ1 24)) j0' = Some st0
      /\ ((j0' = jB /\ st0 = CkIdle /\ ql Σ1 = [])
          \/ (st0 = CkBatch /\ exists pre ents0, ql Σ1 = pre ++ [(p_abeg (l_SB (lay Σ1)) 24 j0', ents0)] /\ length ents0 = 1021%nat))).
    { destruct Hq as [Hq|(pre & ents0 & Hn0 & Hq & Hl)].
      - exists jB, CkIdle. split; [exact HjBidle | left; auto].
      - exists j0, CkBatch. split; [exact Hn0 | right; split; [reflexivity | exists pre, ents0; auto]]. }
    destruct HV as (j0' & st0 & Hj0 & Hvar).
    assert (W1 : forall ms, eq entry ms -> evt asegs (enq_post (enq_new Σ1 cal jB M n) (live Σ1) (frames Σ1) ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m) ms).
    { intros ms H. subst ms.
      exact (new_enq_g Σ1 M n m cal jB j0' st0 (bv_unsigned sp) HW1 HP Hca Hj0 Hvar Hsp ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' F fc m4 lo eq_refl ART4 MI4 WM4 FK4 ST4 HLO' HLO2 Husp RP4 ICF FR4). }
    apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ1) _ _ _ (fl_ASTA_mat_stable Σ1 PMc MST) W1) HA).
    intros c1 Hc1. apply (es_finP (enq_new Σ1 cal jB M n) F c1 eq_refl eq_refl eq_refl eq_refl (incl_refl _)).
    eapply AST_conseq; [exact Hc1 | intros ms H; exact H |].
    intros mo (Ha & Hp). split; [|exact Hp].
    exact (artm_conv Σ1 (enq_new Σ1 cal jB M n) mo eq_refl eq_refl (rt_eager_en Σ1 cal jB M n) Ha).
Qed.

Theorem enq_stageP : forall cf, AST SEGTOP_A (rtA_allow Σ1) (eq entry) (fun mo => ARTM_A Σ1 mo /\ PMc mo) cf -> realizes asegs cf T.
Proof using All.
  intros cf Hc. pose proof (es_n _ _ _ HW1 HP) as Hn1. pose proof (es_sp _ _ _ _ ELY HLO HLO2) as Hsp.
  pose proof HW1 as (_ & _ & _ & _ & (_ & _ & QB & _ & Q5 & _) & _).
  destruct (ql Σ1) as [|b l] eqn:EQL; [exact (es_newP 0 cf (or_introl EQL) Hc)|].
  destruct (exists_last (l := b :: l) ltac:(discriminate)) as (pre & (b0 & ents) & Eql).
  destruct (proj1 (Forall_forall _ _) QB (b0, ents) ltac:(rewrite Eql; apply in_or_app; left; apply in_or_app; right; left; reflexivity))
    as (j0 & Hj0 & Eb0). cbn [fst] in Eb0.
  assert (HQL : ql Σ1 = pre ++ [(p_abeg (l_SB (lay Σ1)) 24 j0, ents)]) by (rewrite EQL, Eql, Eb0; reflexivity).
  pose proof (proj1 (Forall_forall _ _) Q5 (b0, ents) ltac:(rewrite Eql; apply in_or_app; left; apply in_or_app; right; left; reflexivity)) as HL5.
  cbn [snd] in HL5.
  destruct (Nat.lt_ge_cases (length ents) 1021) as [HL|HL].
  -
    assert (W1 : forall ms, eq entry ms ->
                   evt asegs (enq_post (set_ql Σ1 (pre ++ [(p_abeg (l_SB (lay Σ1)) 24 j0, ents ++ [(M, n)])])) (live Σ1) (frames Σ1)
                                       ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m) ms)
      by (intros ms <-; exact (app_enq_g Σ1 M n m pre j0 ents usp HW1 HP HQL Hj0 HL Hsp
                                 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' F fc m4 lo
                                 eq_refl ART4 MI4 WM4 FK4 ST4 ltac:(rewrite ELY; exact HLO) HLO2 Husp RP4 ICF FR4)).
    apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ1) _ _ _ (fl_ASTA_mat_stable Σ1 PMc MST) W1) Hc).
    intros c1 Hc1. apply (es_finP (set_ql Σ1 (pre ++ [(p_abeg (l_SB (lay Σ1)) 24 j0, ents ++ [(M, n)])])) F c1 eq_refl eq_refl eq_refl eq_refl (incl_refl _)).
    eapply AST_conseq; [exact Hc1 | intros ms H; exact H|]. intros mo (HM & HP'). split; [|exact HP'].
    apply (artm_eq Σ1); [reflexivity | reflexivity | reflexivity | exact HM].
  -
    apply (es_newP j0 cf); [|exact Hc]. right. exists pre, ents. split; [exact Hj0|]. split; [exact HQL | clear - HL HL5; lia].
Qed.

End StageP.
