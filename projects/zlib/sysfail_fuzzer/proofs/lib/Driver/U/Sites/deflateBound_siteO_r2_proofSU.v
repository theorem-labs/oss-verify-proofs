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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import deflateBound_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section DbdProofSU.
  Context {rc : runConstT}.

  

  Lemma presSU_munch1 : forall F st L m m' lo hi,
    RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
    ac_lo F <= lo -> hi <= ac_sp F - SU_DS_FRAME ->
    presSU F (fun _ => False) m m'.
  Proof.
    intros F st L m m' lo hi HP AOK MU WM LO HI a Ha HC. pose proof ATOP_lo as AL.
    pose proof AOK as (A16 & ALO & ADEP & AAB & AB47 & INB & PKC). unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
    unfold pclientSU, GLOBALS_TOP, PRELRO_LO, SU_DS_FRAME in HC. destruct HC as [HC|[HC|[HC _]]].
    - destruct HC as [HC _]. lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      lia.
    - lia.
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

   
  Lemma def_slot_repSU : forall (d : DS) m c LA LBL HA slot z ds hn,
    LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    srep_def m (LibRepP.bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ds.
  Proof.
    intros d m c LA LBL HA slot z ds hn LRX SLT NTH.
    pose proof (LibRepP.lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold LibRepP.slot_rep in SR.
    rewrite nthN_nth in NTH. rewrite nthN_nth. rewrite NTH in SR. cbn [h_kind h_p] in SR.
    destruct SR as (_ & _ & _ & SREP). exact SREP.
  Qed.

  Theorem deflateBound_siteO_r2_proofSU : deflateBound_siteOSU_stmt LIB LibRepP.hpP.
  Proof.
    unfold deflateBound_siteOSU_stmt, dbd_postOSU.
    intros F sp d st m c frame slot z ds hnv slen x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC FRC FRB SP16 SPD DEP SLT NTH NUL SLR RA FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    destruct LR as [HA LRX].
    pose proof AOK as (A16 & ALO & ADEP & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME, DBD_DEPTH_SU, ZdStmtDU.ZD_STACK_U in *.
    pose proof (def_slot_repSU d m c LA LBL HA slot z ds hnv LRX SLT NTH) as SREP.
    pose proof (LibRepP.lux_trep LRX) as TR.
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STlo SThi].
    eapply evt_cut.
    { eapply (ZdStmtDU.zd_bound _ _ ZD d (LibRepP.bmap (d_blocks d) LBL) HA LA (d_t d) m FR fc
                x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (ac_lo F) (nthN slot (pws c) 0) slen z ds);
        [ exact SREP | exact TR | exact NUL | exact MEMI
        | unfold wz; rewrite unsigned_lit by lia; exact STlo
        | unfold wz; rewrite unsigned_lit by lia; unfold ZdStmtDU.ZD_STACK_U; lia
        | unfold wz; rewrite unsigned_lit by lia; exact SP16
        | exact RA | exact FRM | exact SLR ]. }
    intros ms' PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & BNDR
                    & MU & WM & MI' & ST').
    unfold wz in MU, ST'. rewrite unsigned_lit in MU, ST' by lia.
     
    assert (SThi' : stk psegsUS m' sp (ac_sp F)).
    { eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. cbn [disjoint_from]. split; [right; lia| exact I]. }
    assert (ST2 : stk psegsUS m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST'| exact SThi'| lia]).
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      cbn [disjoint_from]. split; [right; unfold SU_V_OFF; lia| exact I]. }
    assert (FRC' : rw_cells psegsUS m' sp frame).
    { eapply rw_cells_transport; [exact FRC| exact MU| exact WM|]. cbn [disjoint_from]. split; [right; lia| exact I]. }
    apply evt_done.
    exists t0', t1', t2', a1, a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact BNDR|].
    split; [| split].
    - eapply (minvc_step LIB LibRepP.hpP).
      1: intros; eapply LibRepP.lr_frame_ok; eassumption.
      1: intros; eapply LibRepP.lr_vm_ok; eassumption.
      all: first [ exact AOK | exact MC | exact MU | exact WM | exact MI' | exact ST2 | exact V' | exact REL | exact WF | reflexivity
                 | (unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) ].
    - eapply (presSU_munch1 F st (LA ++ LBL) m m' (ac_lo F) sp); [exact HP| exact AOK| exact MU| exact WM| lia| unfold SU_DS_FRAME; lia].
    - exact FRC'.
  Qed.
End DbdProofSU.
