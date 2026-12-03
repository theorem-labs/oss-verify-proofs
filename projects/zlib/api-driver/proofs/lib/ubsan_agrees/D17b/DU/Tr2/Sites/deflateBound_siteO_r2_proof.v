(*                      for        (        R3.4,      ;                                    ): PROOF of the UBSan (DU) SITE
   deflateBound_siteO_r2 (statement by          ,                                          md5 56067087) at the CONCRETE DU
   instance librep := D17b/DU/Tr2/LibRepP.librepP srep_def srep_inf trep tfp, hp := LibRepP.hpP (         's DU LibRepP
   fae5162c), in       's fixed form: the 11-15 Section laws the step uses as premises with their 11-15 names (srep_def_frame,
   srep_inf_frame, trep_frame, trep_fp: P_dquery.v l.239-245; plus whatever further LibRepP law lr_frame_ok / lr_vm_ok close
   over), the zlib contract record as ONE premise ZD : D17b/DU/Tr2/Sp/ZdStmtDU.zd_libDU srep_def trep (P_dquery.v l.251;
               its discharge is the unchanged 11-15 ZdLib build; never walked here). The DU twin of          's plain proof
                                               (0fb5d587), the same route: 11-15 P_dquery.v l.313-333 (def_slot_low11: the
   slot's srep_def from LibRepP.lux_slot_rep), l.562-576 (zd_bound with LibRepP.lux_trep; the header-NUL premise is the site's
   own premise), then the relation re-framed over deflateBound's stack writes [lo, SPF) by the DU frame library
   D17b/DU/Tr2/Sp/PA_fr_lib.minvc_step (the cell record and the D-state kept).
                            (claim reclaimed by            , on the     's order): built against       alone and published;
   the proof text is          's draft          with this comment and one fix: the wbelow premise of minvc_step closes by
   unfolding P_LOCALS_OFF (PSpFrame, 1152) for lia (cbn leaves it folded). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import deflateBound_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section DbdProofU.
  Context {rc : runConstT}.

  (** a store set below SPF, or inside the window at/above SPF, keeps [presP F Wn] (11-15 PA_hnO.presP_storeO's argument,
      over a list of intervals; the plain twin's presP_munchW) *)
  Lemma presP_munchW : forall F st L m m' W (Wn : Z -> Prop),
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F <= fst iv /\ forall a, fst iv <= a < snd iv -> Wn a)) W ->
    presP F Wn m m'.
  Proof.
    intros F st L m m' W Wn HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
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
  (** the zlib contracts (P_dquery.v l.251), the DU record *)
  Hypothesis ZD : ZdStmtDU.zd_libDU srep_def trep.
  #[local] Abbreviation LIB := (LibRepP.librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (LibRepP.librepPx srep_def srep_inf trep tfp).

  (** P_dquery.v l.313-333: a K_DEF slot of an opened invariant: its representation, its footprint below ATOP *)
  Lemma def_slot_low11 : forall F (d : DS) st m c LA LBL HA slot z ds hn pv,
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
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|].
    intros a [Ha|(b0 & blk0 & Hb0 & Hblk0 & R0)].
    - unfold LibRepP.fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. clear -Ha EPV SBSZ SB1 SB4. lia.
    - assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply LibRepP.bmap_In; exact Hblk0).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & _ & R4 & _). clear -R0 R1 R4. lia.
  Qed.

  Theorem deflateBound_siteO_r2_proof : deflateBound_siteO_r2_stmt LIB LibRepP.hpP.
  Proof.
    unfold deflateBound_siteO_r2_stmt, dbd_postO.
    intros F d st m c slot z ds hnv slen x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC SLT NTH NUL SLR RA FRM.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LR as [HA LRX].
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct (def_slot_low11 F d st m c LA LBL HA slot z ds hnv (nthN slot (pws c) 0) HP LRX SLT NTH eq_refl) as (SREP & SFP).
    pose proof (LibRepP.lux_trep LRX) as TR.
    eapply evt_cut.
    { eapply (ZdStmtDU.zd_bound _ _ ZD d (LibRepP.bmap (d_blocks d) LBL) HA LA (d_t d) m FR fc
                x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (ac_lo F) (nthN slot (pws c) 0) slen z ds);
        [ exact SREP | exact TR | exact NUL | exact MEMI
        | unfold wz; rewrite unsigned_lit by lia; exact ST
        | unfold wz; rewrite unsigned_lit by lia; unfold ZdStmtDU.ZD_STACK_U; lia
        | unfold wz; rewrite unsigned_lit by lia; exact A16
        | exact RA | exact FRM | exact SLR ]. }
    intros ms' PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & BNDR & MU & WM & MI' & ST').
    unfold wz in MU, ST'. rewrite unsigned_lit in MU, ST' by lia.
    apply evt_done.
    exists t0', t1', t2', a1, a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact BNDR|].
    assert (BAND' : PCONSTS_any F m').
    { eapply pconsts_transport; [exact BAND| exact MU| exact WM| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia]. }
    assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    split.
    - eapply (minvc_step LIB LibRepP.hpP).
      1: intros; eapply LibRepP.lr_frame_ok; eassumption.
      1: intros; eapply LibRepP.lr_vm_ok; eassumption.
      all: first [ exact AOK | exact MC | exact BAND' | exact MU | exact WM | exact MI' | exact ST' | exact V' | exact REL | exact WF | reflexivity
                 | (unfold PA_fr_lib.wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia) ].
    - eapply (presP_munchW F st (LA ++ LBL) m m' _ (fun _ => False)); [exact HP| exact AOK| exact MU| exact WM|].
      constructor; [cbn; left; lia| constructor].
  Qed.
End DbdProofU.
