(*                        (for                , claim                     ,                     ;         R3,    ,    ,    ,    ):
   THE PROOF of                                            (         ,         ) at the DU instance librep := LibRepP.librepP
   srep_def srep_inf trep tfp, hp := LibRepP.hpP: the DU twin of          's plain proof (md5         ), made by            
                           Edits only: the D17b/DU modules (DU P_fr_lib at Tr2/Sp),       's DU ZdStmtDU (zd_libDU, zd_pending,
   ZD_STACK_U); the r2 UBSan frame: the cells at SPF+1152 / SPF+1204 (P_PEND_OFF_r2 / P_BITS_OFF_r2 of the DU statement), the
   store-set bound SPF+1208 (the DU saves), the three DU bands C / A / B in place of the plain band A + prime.
   HYPOTHESES (as the plain proof, 11-15 P_dquery.v l.239-251): srep_def_frame, srep_inf_frame, trep_frame, trep_fp,
   ZD : ZdStmtDU.zd_libDU srep_def trep. The plain header follows. *)
(*                      for        (        R3.4,    ;       's yes          ;                                   ): PROOF of
   SITE deflatePending_siteO_r2 (statement r2 by          ,                                         md5         ) at the
   CONCRETE instance librep := Tr2/LibRepP.librepP srep_def srep_inf trep tfp, hp := LibRepP.hpP, in       's fixed form: the
   11-15 Section laws the step uses as premises with their 11-15 names (srep_def_frame, srep_inf_frame, trep_frame, trep_fp:
   P_dquery.v l.239-245), the zlib contract record as ONE premise ZD : Tr2/Sp/ZdStmtDU.zd_libDU srep_def trep (P_dquery.v
   l.251; RULING      never walked here). Route: 11-15 P_dquery.v l.313-333 (def_slot_low11: the slot's srep_def and footprint
   from LibRepP.lux_slot_rep and RHEAP's block ranges), l.531-561 (zd_pending with the outputs above the heap), then the
   relation re-framed over deflatePending's writes [the two locals; (lo, SPF)] (lr_frame_ok of LibRepP and the built r2 frame
   library Tr2/Pf/P_fr_lib, the minv_reframe proof with bound SPF + 1224 and the cell record kept, as 11-15 minvc_step1240).
   The helper lemmas are this module's own copies of the twin proof deflateBound_siteO_r2_proof's (suffix _dpd). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import deflatePending_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section DpdProof.
  Context {rc : runConstT}.

  Lemma aok_dpd : forall F, pactx_ok F ->
    ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
    /\ In (ac_buf F) (ac_lb F).
  Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

  (** a store set below SPF, or inside the window at/above SPF, keeps [presP F Wn] (11-15 PA_hnO.presP_storeO's argument,
      over a list of intervals) *)
  Lemma presP_munchW_dpd : forall F st L m m' W (Wn : Z -> Prop),
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F <= fst iv /\ forall a, fst iv <= a < snd iv -> Wn a)) W ->
    presP F Wn m m'.
  Proof.
    intros F st L m m' W Wn HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL.
    pose proof (aok_dpd F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : (ac_sp F <= a /\ ~ Wn a) \/ a < ac_lo F -> outside W a).
    { intros H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [[F1 F1']|[F1 F1']]; [lia|].
      destruct H1 as [[H1 H1']|H1]; [| lia]. intros X. apply H1'. apply F1'. lia. }
    unfold pclient, GLOBALS_TOP, PRELRO_LO in HC. destruct HC as [HC|[HC|[HC _]]].
    - apply OUT. left. exact HC.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      apply OUT. right. lia.
    - apply OUT. right. lia.
  Qed.

  Section WithRep.
    Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
    Variable hp : option DslZlib.zobj -> Z -> Prop.
    Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.

    (** the relation at the same D-state and cell record over stores below SPF + 1224 (Tr2/Pf/P_fr_lib.minv_reframe's proof,
        l.459-518, with that bound and the cell record kept: 11-15 P_dquery.v l.164-219 minvc_step1240, the same change) *)
    Lemma minvc_same_dpd : forall F (d : DS) st m m' W (c : vmc),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1208) ->
      disjoint_from W (ac_sp F + P_BANDC_OFF) 16 -> disjoint_from W (ac_sp F + P_BAND_OFF) 48 -> disjoint_from W (ac_sp F + P_BANDB_OFF) 112 ->
      disjoint_from W (ac_sp F + P_V_OFF) VSIZE ->
      mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
      MemInvPc librep hp F d st m' c.
    Proof.
      intros F d st m m' W c AOK MC MU WM WB DJ0 DJ1 DJ2 DJV MI' ST'.
      destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
      assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
      pose proof (aok_dpd F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
      exists LA, LBL, errv.
      split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; exact DJV]. }
      split; [exact REL|]. split; [exact WF|].
      split. { destruct BAND as (af & rp & PCc & PC & PCb). exists af, rp. unfold PCONSTS in *. split; [| split].
               - eapply rw_cells_transport; [exact PCc| exact MU| exact WM| exact DJ0].
               - eapply rw_cells_transport; [exact PC| exact MU| exact WM| exact DJ1].
               - eapply rw_cells_transport; [exact PCb| exact MU| exact WM| rewrite const_cellsB_size; exact DJ2]. }
      split. { eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
               intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| reflexivity].
               intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
               eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
      split. { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
               assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
               { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
                 - destruct Ha as (b & Hb & Hr).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
                 - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
               unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
      split; [eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]|].
      split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
      split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
      split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
      split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
      split; [exact MI'|]. split; [exact ST'|].
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
    Qed.
  End WithRep.

  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  (** the 11-15 Section laws (P_dquery.v l.239-245) *)
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> LibRepP.ihdr_range a \/ in_block (lib_arena LA) a.
  (** the zlib contracts (P_dquery.v l.251) *)
  Hypothesis ZD : ZdStmtDU.zd_libDU srep_def trep.
  #[local] Abbreviation LIB := (LibRepP.librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (LibRepP.librepPx srep_def srep_inf trep tfp).

  (** P_dquery.v l.313-333: a K_DEF slot of an opened invariant: its representation, its footprint below ATOP *)
  Lemma def_slot_low11_dpd : forall F (d : DS) st m c LA LBL HA slot z ds hn pv,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    srep_def m (LibRepP.bmap (d_blocks d) LBL) HA pv z ds
    /\ (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks (LibRepP.bmap (d_blocks d) LBL) (def_blks ds) a -> 0 <= a < ATOP).
  Proof.
    intros F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL.
    pose proof (LibRepP.lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold LibRepP.slot_rep in SR.
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL. rewrite NTH, PWSL in SR. cbn [h_kind h_p LibRepP.kind_of] in SR.
    destruct SR as (_ & _ & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply in_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|].
    intros a [Ha|(b0 & blk0 & Hb0 & Hblk0 & R0)].
    - unfold LibRepP.fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. clear -Ha EPV SBSZ SB1 SB4. lia.
    - assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply LibRepP.bmap_In; exact Hblk0).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & _ & R4 & _). clear -R0 R1 R4. lia.
  Qed.

  Theorem deflatePending_siteO_r2_proof : deflatePending_siteO_r2_stmt LIB LibRepP.hpP.
  Proof.
    unfold deflatePending_siteO_r2_stmt, dpd_postO.
    intros F d st m c slot z ds hnv jp jb x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC SLT NTH PCC BCC RA FRM.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LR as [HA LRX].
    pose proof (aok_dpd F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. unfold P_PEND_OFF_r2, P_BITS_OFF_r2 in *.
    destruct (def_slot_low11_dpd F d st m c LA LBL HA slot z ds hnv (nthN slot (pws c) 0) HP LRX SLT NTH eq_refl) as (SREP & SFP).
    destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pend] bits] eqn:EPD.
    eapply evt_cut.
    { eapply (ZdStmtDU.zd_pending _ _ ZD d (LibRepP.bmap (d_blocks d) LBL) HA m FR fc
                x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (ac_lo F) (nthN slot (pws c) 0) (ac_sp F + 1152) (ac_sp F + 1204) z ds jp jb);
        [ exact SREP | exact MEMI
        | unfold wz; rewrite unsigned_lit by lia; exact ST
        | unfold wz; rewrite unsigned_lit by lia; unfold ZdStmtDU.ZD_STACK_U; lia
        | unfold wz; rewrite unsigned_lit by lia; exact A16
        | exact RA | exact FRM | exact PCC | exact BCC
        | clear -A16; Z.div_mod_to_equations; lia | clear -A16; Z.div_mod_to_equations; lia
        | unfold wz; rewrite unsigned_lit by lia; lia | unfold wz; rewrite unsigned_lit by lia; lia | lia
        | intros a Ha; split; intros X; [pose proof (SFP a (or_introl X)) as Ra| pose proof (SFP a (or_intror X)) as Ra]; clear -Ha Ra CE ALO; lia ]. }
    intros ms' PO. rewrite EPD in PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2 & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & RCR & PR & BR & MU & WM & MI' & ST' & PC' & BC').
    unfold wz in MU, ST'. rewrite unsigned_lit in MU, ST' by lia.
    apply evt_done. cbv beta iota.
    exists t0', t1', t2', a1, a2, a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|]. split; [exact PR|]. split; [exact BR|].
    split.
    { eapply (minvc_same_dpd LIB LibRepP.hpP
                (LibRepP.lr_frame_ok srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp) F d st m m' _ c);
        [ exact AOK | exact MC | exact MU | exact WM | unfold wbelow; repeat constructor; cbn; lia
        | unfold P_BANDC_OFF; cbn; lia | unfold P_BAND_OFF; cbn; lia | unfold P_BANDB_OFF; cbn; lia | unfold P_V_OFF, VSIZE; cbn; lia
        | exact MI' | exact ST' ]. }
    split; [exact PC'|]. split; [exact BC'|].
    split.
    { eapply (presP_munchW_dpd F st (LA ++ LBL) m m' _); [exact HP| exact AOK| exact MU| exact WM|].
      constructor; [cbn; right; split; [lia| intros a Ha; left; lia]|].
      constructor; [cbn; right; split; [lia| intros a Ha; right; lia]|].
      constructor; [cbn; left; lia| constructor]. }
    split; [exact MU| exact WM].
  Qed.
End DpdProof.
