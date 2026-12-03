(*                       the DU twin of           's                                 (        ): FUNEXT-FREE twins of
   three lemmas of      's                           (         , md5         ): pend_kill_def, pend_kill_inf,
   pend_laws_librepPend, with the SAME statements. Their proofs are DU A_hputLP's, copied verbatim (l.352-576, l.611-625); the
   ONLY edits are the two transport lines, where ZKillPend.implM_addnb / zkillD_def_addnb / zkillD_inf_addnb
   (functional_extensionality) become           's ArmI/ZKillPendT implM_addnbT / zkillD_def_addnbT / zkillD_inf_addnbT
   (no axiom; ZKillPendT is build-neutral, its home is the DP ArmI path). The Section variables, laws and the abbreviations
   binding A_hputLP's closed constants are           's lines, re-pointed from the DP to the DU A_hputLP. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model P_aflag P_mut_lib U_hclear H_hput.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Import ZKillPend.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import PendRep_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import A_hputLP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require ZKillPendT.   (*             the funext-free grants transport *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation KILLDP := (z_killD zkillD_defP zkillD_infP : Z -> option DslZlib.zobj -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit).

(** the handle dsl_hput files (A_sites.hput_e, restated) *)
Notation hput_e := hput_e_r2 (only parsing).   (*              ,      PendRep_r2.hput_e_r2 is the 11-15 body *)

Section HputLT.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtPx srep_def srep_inf trep tfp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtPx srep_def srep_inf trep tfp P_INFLATE_END (zkillD_infP z st) pv F i d.

  (** A_hputLP's definitions and laws at this Section's variables (About, round a6) *)
  #[local] Abbreviation srep_of := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hputLP.srep_of srep_def srep_inf).
  #[local] Abbreviation librepPend := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hputLP.librepPend srep_def srep_inf trep tfp).
  #[local] Abbreviation srep_of_frame := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hputLP.srep_of_frame srep_def srep_inf srep_def_frame srep_inf_frame).
  #[local] Abbreviation librepPend_frame :=
    (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hputLP.librepPend_frame srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp).
  #[local] Abbreviation librepPend_vm := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hputLP.librepPend_vm srep_def srep_inf trep tfp).
  #[local] Abbreviation srep_of_remap := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hputLP.srep_of_remap srep_def srep_inf srep_def_map srep_inf_map).
  #[local] Abbreviation librepPend_clear := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hputLP.librepPend_clear srep_def srep_inf trep tfp).
  #[local] Abbreviation librepPend_file :=
    (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hputLP.librepPend_file srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame srep_def_map srep_inf_map).

  Lemma pend_kill_def : forall o pv n nb F d i z ds pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtP (librepPend o pv n nb) hpP P_DEFLATE_END (zkillD_defP z ds) pv' F i d.
  Proof.
    intros o pv n nb F d i z ds pv' EP. unfold kill_stmtP.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM.
    destruct MK as (errv & V & REL & WF & BAND & CH & SCR & HP & LRP & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LRP as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO).
    set (dc := sd_blocks d bl0) in *.
    set (F' := ctx_nl F NL).
    assert (AOK' : pactx_ok F') by (apply ctx_nl_ok; exact AOK).
    assert (HPK : RHEAP s (ac_lb F' ++ LA ++ LBL0) m).
    { eapply RHEAP_perm; [exact HP|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
    assert (IO1 : ids_ok (nb ++ bl0) (d_alloc_n d)) by (rewrite <- EB; exact (di_ids _ DINV)).
    assert (IO0 : ids_ok bl0 (d_alloc_n d)).
    { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1. exact (NoDup_app_remove_l _ _ N1). }
    assert (DINVc : dinv dc) by (apply dinv_blocks; [exact DINV| exact IO0]).
    assert (WFc : vm_wf dc) by (destruct WF; constructor; assumption).
    assert (MKc : MemInvPKc (librepPat srep_def srep_inf trep tfp LA HA) hpP F' i pv' dc s m c LA LBL0).
    { exists errv. repeat (split; [first [exact V| exact REL| exact WFc| exact BAND| exact CH| exact SCR| exact HPK| exact (conj eq_refl LX)
                                         | exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                                         | exact MEMI| exact ST]|]). exact AUX. }
    (* the victim's blocks are not the grants *)
    assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (def_blks ds)).
    { apply Forall_forall. intros b' Hb Hn. pose proof (LibRepP.lux_perm LX) as PMX.
      assert (Hb' : In b' (obj_blks (h_p (nth (N.to_nat i) (d_h dc) h_empty)))) by (change (d_h dc) with (d_h d); rewrite <- nthN_nth, EP; exact Hb).
      destruct (proj1 (in_map_iff fst bl0 b') (slot_ids_in _ _ _ _ PMX Hb')) as (x & Ex & Hx).
      exact (FRS b' x Hn Hx Ex). }
    assert (ED : hclr i d = addnb nb (hclr i dc)).
    { rewrite <- hclr_addnb. f_equal. symmetry. apply addnb_sdb. exact EB. }
    rewrite ED.
    pose proof (AM_KILL_DEFX F' dc i z ds pv' EP LA HA) as KSt. unfold kill_stmtP in KSt.
    eapply implMD_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.implM_addnbT nb psegs (zkillD_defP z ds) (hclr i dc) s _ _ (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.zkillD_def_addnbT nb z ds FA)).
      eapply (KSt s); first [exact AOK'| exact MKc| exact DINVc| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM]. }
    cbv beta. intros [[] dk] st2 ms2 (r0 & Er & PO). destruct r0 as [[] dk0]. unfold liftnb in Er. cbn [fst snd] in Er. injection Er as Edk. subst dk.
    unfold kill_postP in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
    pose proof MIc2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    destruct LR2 as [-> LX2].
    pose proof (kf_sub _ _ KF2) as DKB.
    pose proof (kf_eq _ _ KF2) as EDK.
    assert (DKT : d_t dk0 = d_t d) by (rewrite EDK; reflexivity).
    assert (DKH : d_h dk0 = set_nthN i (d_h d) h_empty) by (rewrite EDK; reflexivity).
    assert (DKT' : d_t (addnb nb dk0) = d_t d) by (rewrite <- DKT; destruct dk0; reflexivity).
    assert (DKH' : d_h (addnb nb dk0) = set_nthN i (d_h d) h_empty) by (rewrite <- DKH; destruct dk0; reflexivity).
    (* the victim's z_stream sits in a payload arena block; its word is not the pending one *)
    assert (HL16 : length (d_h d) = 16%nat) by exact (vw_h_len d WF).
    assert (HI : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hl|Hl]; [exact Hl|].
      exfalso. rewrite nthN_nth, nth_overflow in EP by lia. discriminate EP. }
    assert (HLC : length (pws c) = 16%nat).
    { unfold pws. rewrite length_map. pose proof REL as RR. unfold vm_rel in RR.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
      match goal with H : hs_rel _ _ _ |- _ => rewrite <- (hs_rel_length _ _ _ H) end.
      unfold hclr. cbn [d_h sd_h]. rewrite set_nthN_set_nth, length_set_nth. exact HL16. }
    assert (VIC : exists B0, In B0 (lib_arena LA) /\ pv' = blk_addr B0 + 16 /\ 16 + 112 <= blk_size B0).
    { pose proof (LibRepP.lux_slot_rep LX) as SLX. destruct (SLX (N.to_nat i) HI) as (_ & _ & R).
      change (d_h dc) with (d_h d) in R. rewrite <- nthN_nth, EP in R. destruct R as [(B0 & HB0 & EB0 & RB0) _].
      exists B0. split; [exact (LibRepP.pay_arena_sub _ _ HB0)|].
      rewrite set_nthN_set_nth, nth_set_nth_same in EB0 by lia.
      split; [exact EB0|]. cbv [SIZEOF_z_stream] in RB0. lia. }
    assert (NEP : pv' <> pv).
    { intros E. apply (DW (N.to_nat i) HI); [rewrite <- nthN_nth, EP; discriminate|].
      rewrite set_nthN_set_nth, nth_set_nth_same by lia. exact E. }
    (* the pending stream survived the destructor *)
    assert (SR2 : srep_of m2 (bmap (nb ++ bl0) (NL ++ LBL0)) HA pv o).
    { eapply srep_of_frame; [exact SR|]. intros a Ha. destruct Ha as [Ha|(b' & B & Hb & EBb & Ra)].
      - destruct IA as (Bp & HBp & EBp & RBp). destruct VIC as (B0 & HB0 & EB0 & RB0).
        unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha, RBp.
        apply PA2.
        + exists Bp. split; [apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp)| lia].
        + apply (strm_apart s (ac_lb F ++ LA ++ NL ++ LBL0) m Bp B0 pv pv' a HP); try lia.
          * apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp).
          * apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact HB0.
      - assert (Hn : In b' (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
        rewrite (bmap_app_in nb NL bl0 LBL0 b' LRn Hn) in EBb. pose proof (bmap_In _ _ _ _ EBb) as HBn.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact HBn))
          as (R1 & _ & _ & R4 & _).
        refine (proj1 (PR2 a ltac:(lia) _)). unfold pclient. cbn [ac_lb]. right. left. exists B. split; [apply in_or_app; right; exact HBn| exact Ra]. }
    assert (SR3 : srep_of m2 (bmap (nb ++ d_blocks dk0) (NL ++ LBL2)) HA pv o) by (eapply srep_of_remap; [exact LRn| exact PM| exact SR2]).
    assert (DINVk : dinv (addnb nb dk0)).
    { unfold addnb. apply dinv_blocks; [exact DINV2|]. pose proof (di_ids _ DINV2) as IOk.
      assert (DKN : d_alloc_n dk0 = d_alloc_n d) by (rewrite EDK; reflexivity). rewrite DKN in IOk |- *.
      apply (ids_ok_addnb nb (d_blocks dk0) bl0 (d_alloc_n d) IO1 IOk). intros b' x Hb Hx. exact (FRS b' x Hb (DKB x Hx)). }
    assert (KFk : kill_frame (addnb nb (hclr i dc)) (addnb nb dk0)) by (apply kill_frame_addnb; exact KF2).
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    assert (WFk : vm_wf (addnb nb dk0)) by (destruct WF2; constructor; assumption).
    { cbn [snd]. exists LA, (NL ++ LBL2), errv2.
      do 6 (split; [first [exact V2| exact REL2| exact WFk| exact BAND2| exact CH2| exact SCR2]|]).
      split.
      { eapply RHEAP_perm; [exact HP2|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
      split; [| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact UR2
                                          | exact MEMI2| exact ST2]|]); exact AUX2].
      { exists NL, LBL2, (d_blocks dk0), HA. split; [reflexivity|]. split; [exact LRn|]. split; [apply d_blocks_addnb|].
        split; [rewrite sdb_addnb_back; exact LX2|]. split; [exact LP|]. split; [exact PM|].
        split; [intros b' x Hb Hx; exact (FRS b' x Hb (DKB x Hx))|]. split; [exact IA|]. split; [exact PVR|].
        split; [exact SR3|]. split; [intros a Ha Ht; apply (TA a Ha); rewrite DKT' in Ht; exact Ht|].
        split; [| rewrite DKT'; exact ZO].
        intros j Hj HN. rewrite DKH', set_nthN_set_nth in HN.
        destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE]; [exfalso; exact (HN (hp_nth_set_nth_empty (d_h d) (N.to_nat i)))|].
        rewrite nth_set_nth_other in HN by exact NE.
        intros E. apply (DW j Hj HN). rewrite set_nthN_set_nth, nth_set_nth_other by exact NE. exact E. } }
    split; [exact (presP_nl F NL _ m m2 PR2)|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINVk|]. split; [exact KFk|].
    intros a Ha HB HW. apply (WMk a Ha); [| exact HW]. change (ac_lb F') with (ac_lb F ++ NL).
    destruct HB as (b' & Hb & Rb). exists b'. split; [| exact Rb]. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; left; exact Hb| right; exact Hb].
  Qed.


  Lemma pend_kill_inf : forall o pv n nb F d i z st pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtP (librepPend o pv n nb) hpP P_INFLATE_END (zkillD_infP z st) pv' F i d.
  Proof.
    intros o pv n nb F d i z st pv' EP. unfold kill_stmtP.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM.
    destruct MK as (errv & V & REL & WF & BAND & CH & SCR & HP & LRP & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LRP as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO).
    set (dc := sd_blocks d bl0) in *.
    set (F' := ctx_nl F NL).
    assert (AOK' : pactx_ok F') by (apply ctx_nl_ok; exact AOK).
    assert (HPK : RHEAP s (ac_lb F' ++ LA ++ LBL0) m).
    { eapply RHEAP_perm; [exact HP|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
    assert (IO1 : ids_ok (nb ++ bl0) (d_alloc_n d)) by (rewrite <- EB; exact (di_ids _ DINV)).
    assert (IO0 : ids_ok bl0 (d_alloc_n d)).
    { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1. exact (NoDup_app_remove_l _ _ N1). }
    assert (DINVc : dinv dc) by (apply dinv_blocks; [exact DINV| exact IO0]).
    assert (WFc : vm_wf dc) by (destruct WF; constructor; assumption).
    assert (MKc : MemInvPKc (librepPat srep_def srep_inf trep tfp LA HA) hpP F' i pv' dc s m c LA LBL0).
    { exists errv. repeat (split; [first [exact V| exact REL| exact WFc| exact BAND| exact CH| exact SCR| exact HPK| exact (conj eq_refl LX)
                                         | exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                                         | exact MEMI| exact ST]|]). exact AUX. }
    (* the victim's blocks are not the grants *)
    assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (inf_blks st)).
    { apply Forall_forall. intros b' Hb Hn. pose proof (LibRepP.lux_perm LX) as PMX.
      assert (Hb' : In b' (obj_blks (h_p (nth (N.to_nat i) (d_h dc) h_empty)))) by (change (d_h dc) with (d_h d); rewrite <- nthN_nth, EP; exact Hb).
      destruct (proj1 (in_map_iff fst bl0 b') (slot_ids_in _ _ _ _ PMX Hb')) as (x & Ex & Hx).
      exact (FRS b' x Hn Hx Ex). }
    assert (ED : hclr i d = addnb nb (hclr i dc)).
    { rewrite <- hclr_addnb. f_equal. symmetry. apply addnb_sdb. exact EB. }
    rewrite ED.
    pose proof (AM_KILL_INFX F' dc i z st pv' EP LA HA) as KSt. unfold kill_stmtP in KSt.
    eapply implMD_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.implM_addnbT nb psegs (zkillD_infP z st) (hclr i dc) s _ _ (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.zkillD_inf_addnbT nb z st FA)).
      eapply (KSt s); first [exact AOK'| exact MKc| exact DINVc| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM]. }
    cbv beta. intros [[] dk] st2 ms2 (r0 & Er & PO). destruct r0 as [[] dk0]. unfold liftnb in Er. cbn [fst snd] in Er. injection Er as Edk. subst dk.
    unfold kill_postP in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
    pose proof MIc2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    destruct LR2 as [-> LX2].
    pose proof (kf_sub _ _ KF2) as DKB.
    pose proof (kf_eq _ _ KF2) as EDK.
    assert (DKT : d_t dk0 = d_t d) by (rewrite EDK; reflexivity).
    assert (DKH : d_h dk0 = set_nthN i (d_h d) h_empty) by (rewrite EDK; reflexivity).
    assert (DKT' : d_t (addnb nb dk0) = d_t d) by (rewrite <- DKT; destruct dk0; reflexivity).
    assert (DKH' : d_h (addnb nb dk0) = set_nthN i (d_h d) h_empty) by (rewrite <- DKH; destruct dk0; reflexivity).
    (* the victim's z_stream sits in a payload arena block; its word is not the pending one *)
    assert (HL16 : length (d_h d) = 16%nat) by exact (vw_h_len d WF).
    assert (HI : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hl|Hl]; [exact Hl|].
      exfalso. rewrite nthN_nth, nth_overflow in EP by lia. discriminate EP. }
    assert (HLC : length (pws c) = 16%nat).
    { unfold pws. rewrite length_map. pose proof REL as RR. unfold vm_rel in RR.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
      match goal with H : hs_rel _ _ _ |- _ => rewrite <- (hs_rel_length _ _ _ H) end.
      unfold hclr. cbn [d_h sd_h]. rewrite set_nthN_set_nth, length_set_nth. exact HL16. }
    assert (VIC : exists B0, In B0 (lib_arena LA) /\ pv' = blk_addr B0 + 16 /\ 16 + 112 <= blk_size B0).
    { pose proof (LibRepP.lux_slot_rep LX) as SLX. destruct (SLX (N.to_nat i) HI) as (_ & _ & R).
      change (d_h dc) with (d_h d) in R. rewrite <- nthN_nth, EP in R. destruct R as [(B0 & HB0 & EB0 & RB0) _].
      exists B0. split; [exact (LibRepP.pay_arena_sub _ _ HB0)|].
      rewrite set_nthN_set_nth, nth_set_nth_same in EB0 by lia.
      split; [exact EB0|]. cbv [SIZEOF_z_stream] in RB0. lia. }
    assert (NEP : pv' <> pv).
    { intros E. apply (DW (N.to_nat i) HI); [rewrite <- nthN_nth, EP; discriminate|].
      rewrite set_nthN_set_nth, nth_set_nth_same by lia. exact E. }
    (* the pending stream survived the destructor *)
    assert (SR2 : srep_of m2 (bmap (nb ++ bl0) (NL ++ LBL0)) HA pv o).
    { eapply srep_of_frame; [exact SR|]. intros a Ha. destruct Ha as [Ha|(b' & B & Hb & EBb & Ra)].
      - destruct IA as (Bp & HBp & EBp & RBp). destruct VIC as (B0 & HB0 & EB0 & RB0).
        unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha, RBp.
        apply PA2.
        + exists Bp. split; [apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp)| lia].
        + apply (strm_apart s (ac_lb F ++ LA ++ NL ++ LBL0) m Bp B0 pv pv' a HP); try lia.
          * apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ HBp).
          * apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact HB0.
      - assert (Hn : In b' (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
        rewrite (bmap_app_in nb NL bl0 LBL0 b' LRn Hn) in EBb. pose proof (bmap_In _ _ _ _ EBb) as HBn.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact HBn))
          as (R1 & _ & _ & R4 & _).
        refine (proj1 (PR2 a ltac:(lia) _)). unfold pclient. cbn [ac_lb]. right. left. exists B. split; [apply in_or_app; right; exact HBn| exact Ra]. }
    assert (SR3 : srep_of m2 (bmap (nb ++ d_blocks dk0) (NL ++ LBL2)) HA pv o) by (eapply srep_of_remap; [exact LRn| exact PM| exact SR2]).
    assert (DINVk : dinv (addnb nb dk0)).
    { unfold addnb. apply dinv_blocks; [exact DINV2|]. pose proof (di_ids _ DINV2) as IOk.
      assert (DKN : d_alloc_n dk0 = d_alloc_n d) by (rewrite EDK; reflexivity). rewrite DKN in IOk |- *.
      apply (ids_ok_addnb nb (d_blocks dk0) bl0 (d_alloc_n d) IO1 IOk). intros b' x Hb Hx. exact (FRS b' x Hb (DKB x Hx)). }
    assert (KFk : kill_frame (addnb nb (hclr i dc)) (addnb nb dk0)) by (apply kill_frame_addnb; exact KF2).
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    assert (WFk : vm_wf (addnb nb dk0)) by (destruct WF2; constructor; assumption).
    { cbn [snd]. exists LA, (NL ++ LBL2), errv2.
      do 6 (split; [first [exact V2| exact REL2| exact WFk| exact BAND2| exact CH2| exact SCR2]|]).
      split.
      { eapply RHEAP_perm; [exact HP2|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app. }
      split; [| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact UR2
                                          | exact MEMI2| exact ST2]|]); exact AUX2].
      { exists NL, LBL2, (d_blocks dk0), HA. split; [reflexivity|]. split; [exact LRn|]. split; [apply d_blocks_addnb|].
        split; [rewrite sdb_addnb_back; exact LX2|]. split; [exact LP|]. split; [exact PM|].
        split; [intros b' x Hb Hx; exact (FRS b' x Hb (DKB x Hx))|]. split; [exact IA|]. split; [exact PVR|].
        split; [exact SR3|]. split; [intros a Ha Ht; apply (TA a Ha); rewrite DKT' in Ht; exact Ht|].
        split; [| rewrite DKT'; exact ZO].
        intros j Hj HN. rewrite DKH', set_nthN_set_nth in HN.
        destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE]; [exfalso; exact (HN (hp_nth_set_nth_empty (d_h d) (N.to_nat i)))|].
        rewrite nth_set_nth_other in HN by exact NE.
        intros E. apply (DW j Hj HN). rewrite set_nthN_set_nth, nth_set_nth_other by exact NE. exact E. } }
    split; [exact (presP_nl F NL _ m m2 PR2)|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINVk|]. split; [exact KFk|].
    intros a Ha HB HW. apply (WMk a Ha); [| exact HW]. change (ac_lb F') with (ac_lb F ++ NL).
    destruct HB as (b' & Hb & Rb). exists b'. split; [| exact Rb]. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; left; exact Hb| right; exact Hb].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** NEW r2 (      's fixed statement): the pending view's laws, PendRep_r2.pend_laws at librepP / hpP *)
  (* ------------------------------------------------------------------- *)
  (** pl_clear: clearing a slot without a library payload keeps the pending view (lrx_clear on the grants-free table) *)
  Theorem pend_laws_librepPend : forall kind o pv n nb, 0 < pv < 2^64 ->
    ((kind = K_DEF /\ exists z ds, o = ZO_def z ds) \/ (kind = K_INF /\ exists z st, o = ZO_inf z st)) ->
    pend_laws (librepP srep_def srep_inf trep tfp) hpP (librepPend o pv n nb) kind o pv n nb.
  Proof.
    intros kind o pv n nb PVR KO. constructor.
    - exact PVR.
    - intros m m' d ps LA LBL H AG AB. exact (librepPend_frame o pv n nb m m' d ps LA LBL H AG AB).
    - intros m d d' ps LA LBL H Eh Et Eb Ea. exact (librepPend_vm o pv n nb m d d' ps LA LBL H Eh Et Eb Ea).
    - intros m d ps LA LBL e (NL & LBL0 & bl0 & HA & -> & LR & EB & LX & LP & PM & FRS & IA & PVR' & SR & TA & DW & ZO) He.
      exact (lr_kinds_ok srep_def srep_inf trep tfp m (sd_blocks d bl0) ps LA LBL0 e (ex_intro _ HA LX) He).
    - intros m d ps LA LBL i H NP. exact (librepPend_clear o pv n nb m d ps LA LBL i H NP).
    - intros F d i z ds pv' EP. exact (pend_kill_def o pv n nb F d i z ds pv' EP).
    - intros F d i z st pv' EP. exact (pend_kill_inf o pv n nb F d i z st pv' EP).
    - intros m d ps LA LBL i H Hi HE. exact (librepPend_file kind o pv n nb m d ps LA LBL i KO H Hi HE).
  Qed.
End HputLT.
