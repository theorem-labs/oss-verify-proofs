(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import deflatePending_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section DpdProofSU.
  Context {rc : runConstT}.

  

  Lemma presSU_munch_dpdSU : forall F st L m m' lo sp pc bc,
    RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> munch [(pc, pc + 4); (bc, bc + 4); (lo, sp)] m m' -> wmono psegsUS m m' ->
    ac_lo F <= lo -> sp <= ac_sp F - SU_DS_FRAME -> lo <= sp -> sp <= pc -> sp <= bc ->
    presSU F (fun a => pc <= a < pc + 4 \/ bc <= a < bc + 4) m m'.
  Proof.
    intros F st L m m' lo sp pc bc HP AOK MU WM LO HI LS SP SB a Ha HC. pose proof ATOP_lo as AL.
    pose proof AOK as (A16 & ALO & ADEP & AAB & AB47 & INB & PKC). unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside].
    unfold pclientSU, GLOBALS_TOP, PRELRO_LO, SU_DS_FRAME in HC. cbv beta in HC. destruct HC as [HC|[HC|[HC _]]].
    - destruct HC as [HC HW]. split; [intros X; apply HW; left; exact X|]. split; [intros X; apply HW; right; exact X|].
      split; [lia| exact I].
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      repeat split; try exact I; lia.
    - repeat split; try exact I; lia.
  Qed.

   
  Lemma stk_rebuild_dpdSU : forall m m' lo sp pc bc hi cp cb,
    stk psegsUS m sp hi -> munch [(pc, pc + 4); (bc, bc + 4); (lo, sp)] m m' -> wmono psegsUS m m' ->
    stk psegsUS m' lo sp -> rw_cells psegsUS m' pc [C4 cp] -> rw_cells psegsUS m' bc [C4 cb] ->
    lo <= sp -> sp <= pc -> pc + 4 <= bc -> bc + 4 <= hi ->
    stk psegsUS m' lo hi.
  Proof.
    intros m m' lo sp pc bc hi cp cb SH MU WM SL PC BC H1 H2 H3 H4.
    destruct (stk_split psegsUS m sp pc hi SH ltac:(lia)) as [G1 R1].
    destruct (stk_split psegsUS m pc (pc + 4) hi R1 ltac:(lia)) as [_ R2].
    destruct (stk_split psegsUS m (pc + 4) bc hi R2 ltac:(lia)) as [G3 R3].
    destruct (stk_split psegsUS m bc (bc + 4) hi R3 ltac:(lia)) as [_ G5].
    assert (G1' : stk psegsUS m' sp pc)
      by (eapply stk_transport_disjoint; [exact G1| exact MU| exact WM| cbn [disjoint_from]; repeat split; lia]).
    assert (G3' : stk psegsUS m' (pc + 4) bc)
      by (eapply stk_transport_disjoint; [exact G3| exact MU| exact WM| cbn [disjoint_from]; repeat split; lia]).
    assert (G5' : stk psegsUS m' (bc + 4) hi)
      by (eapply stk_transport_disjoint; [exact G5| exact MU| exact WM| cbn [disjoint_from]; repeat split; lia]).
    assert (G2 : stk psegsUS m' pc (pc + 4)) by exact (stk_of_rw_cells psegsUS m' pc [C4 cp] PC).
    assert (G4 : stk psegsUS m' bc (bc + 4)) by exact (stk_of_rw_cells psegsUS m' bc [C4 cb] BC).
    eapply stk_merge; [exact SL| | lia].
    eapply stk_merge; [exact G1'| | lia].
    eapply stk_merge; [exact G2| | lia].
    eapply stk_merge; [exact G3'| | lia].
    eapply stk_merge; [exact G4| exact G5'| lia].
  Qed.

   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> LibRepP.ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegsUS m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      DslZlibS.zt_ihdr t = 0 -> DslZlibS.zt_heads t = [] -> DslZlibS.zt_ibufs t = [] -> DslZlibS.zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegsUS m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegsUS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> DslZlibS.zt_win t' = DslZlibS.zt_win t -> DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> trep m t' LA HA.
  Hypothesis srep_def_mono : forall m L HA HA' pv z ds, srep_def m L HA pv z ds -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_def m L HA' pv z ds.
  Hypothesis srep_inf_mono : forall m L HA HA' pv z st, srep_inf m L HA pv z st -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_inf m L HA' pv z st.
   
  Hypothesis ZD : ZdStmtDU.zd_libDU srep_def trep.
  #[local] Abbreviation LIB := (LibRepP.librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (LibRepP.librepPx srep_def srep_inf trep tfp).

   
  Lemma def_slot_low11SU : forall F (d : DS) st m c LA LBL HA slot z ds hn,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    srep_def m (LibRepP.bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ds
    /\ (forall a, LibRepP.fp_strm (nthN slot (pws c) 0) a \/ LibRepP.fp_blks (LibRepP.bmap (d_blocks d) LBL) (def_blks ds) a -> 0 <= a < ATOP).
  Proof.
    intros F d st m c LA LBL HA slot z ds hn HP LRX SLT NTH.
    pose proof (LibRepP.lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold LibRepP.slot_rep in SR.
    rewrite nthN_nth in NTH. rewrite !nthN_nth. rewrite NTH in SR. cbn [h_kind h_p] in SR.
    destruct SR as (_ & _ & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|].
    intros a [Ha|(b0 & blk0 & Hb0 & Hblk0 & R0)].
    - unfold LibRepP.fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. clear -Ha EPV SBSZ SB1 SB4. lia.
    - assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; right; eapply LibRepP.bmap_In; exact Hblk0).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & _ & R4 & _). clear -R0 R1 R4. lia.
  Qed.

  Theorem deflatePending_siteO_r2_proofSU : deflatePending_siteOSU_stmt LIB LibRepP.hpP.
  Proof.
    unfold deflatePending_siteOSU_stmt, dpd_postOSU.
    intros F sp d st m c frame slot z ds hnv jp jb x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC FRC FRS FRB TOP SP16 SPD DEP SLT NTH PCC BCC RA FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    destruct LR as [HA LRX].
    pose proof AOK as (A16 & ALO & ADEP & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, DPD_DEPTH_SU, DPD_PEND_OFF_SU, DPD_BITS_OFF_SU in *.
    destruct (def_slot_low11SU F d st m c LA LBL HA slot z ds hnv HP LRX SLT NTH) as (SREP & SFP).
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STlo SThi].
    destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pend] bits] eqn:EPD.
    eapply evt_cut.
    { eapply (ZdStmtDU.zd_pending _ _ ZD d (LibRepP.bmap (d_blocks d) LBL) HA m FR fc
                x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (ac_lo F) (nthN slot (pws c) 0) (sp + 80) (sp + 244) z ds jp jb);
        [ exact SREP | exact MEMI
        | unfold wz; rewrite unsigned_lit by lia; exact STlo
        | unfold wz; rewrite unsigned_lit by lia; unfold ZdStmtDU.ZD_STACK_U; lia
        | unfold wz; rewrite unsigned_lit by lia; exact SP16
        | exact RA | exact FRM | exact PCC | exact BCC
        | clear -SP16; Z.div_mod_to_equations; lia | clear -SP16; Z.div_mod_to_equations; lia
        | unfold wz; rewrite unsigned_lit by lia; lia | unfold wz; rewrite unsigned_lit by lia; lia | lia
        | intros a Ha; split; intros X; [pose proof (SFP a (or_introl X)) as Ra| pose proof (SFP a (or_intror X)) as Ra];
          clear -Ha Ra ALO DEP; lia ]. }
    intros ms' PO. rewrite EPD in PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2 & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & RCR & PR & BR
                    & MU & WM & MI' & ST' & PC' & BC').
    unfold wz in MU, ST'. rewrite unsigned_lit in MU, ST' by lia.
    assert (ST2 : stk psegsUS m' (ac_lo F) (ac_sp F))
      by (eapply (stk_rebuild_dpdSU m m' (ac_lo F) sp (sp + 80) (sp + 244)); [exact SThi| exact MU| exact WM| exact ST'| exact PC'| exact BC'| lia| lia| lia| lia]).
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      cbn [disjoint_from]. unfold SU_V_OFF. repeat split; lia. }
    assert (FRC' : rw_cells psegsUS m' sp frame).
    { eapply rw_cells_transport; [exact FRC| exact MU| exact WM|]. cbn [disjoint_from]. repeat split; lia. }
    apply evt_done. cbv beta iota.
    exists t0', t1', t2', a1, a2, a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|]. split; [exact PR|]. split; [exact BR|].
    split.
    { eapply (minvc_step LIB LibRepP.hpP).
      1: intros; eapply LibRepP.lr_frame_ok; eassumption.
      1: intros; eapply LibRepP.lr_vm_ok; eassumption.
      all: first [ exact AOK | exact MC | exact MU | exact WM | exact MI' | exact ST2 | exact V' | exact REL | exact WF | reflexivity
                 | (unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) ]. }
    split; [exact PC'|]. split; [exact BC'|].
    split.
    { eapply (presSU_munch_dpdSU F st (LA ++ LBL) m m' (ac_lo F) sp (sp + 80) (sp + 244));
        [exact HP| exact AOK| exact MU| exact WM| lia| unfold SU_DS_FRAME; lia| lia| lia| lia]. }
    split; [exact MU|]. split; [exact WM| exact FRC'].
  Qed.
End DpdProofSU.
