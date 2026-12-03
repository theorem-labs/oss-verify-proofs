(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA A_hsiteS ShadowKitA A_u32 ASpKitSA ASpPresSA BlkFactsKA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdDeflRepA ZdStmtA ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require Import deflatePending_siteSA deflatePending_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Section DPendSiteSAProof.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinvA : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
  #[local] Abbreviation LBa := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.LBa.

  

  Hypothesis PEND : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA m L HA pv z ds.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA LIB hp.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Theorem pending_writes : forall (F : actxA) (loc : bool) (FB : Z) (RNG : footprint) (sp pp pb : Z) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z) (jp jb : word)
      (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAc LIB hp AI F RNG d s m c ->
    sp <= ac_sp F - 32 -> sp mod 16 = 0 -> ac_sp F - ARM_STACK_A + DPD_DEPTH_SA <= sp ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
    (loc = true -> In (ds_fkblkA FB) (ac_fk F) /\ FB mod 32 = 0 /\ FB <> ac_fr F) ->
    cposA loc F FB sp pp -> cposA loc F FB sp pb ->
    rw_cells psegsAS m pp [C4 jp] -> rw_cells psegsAS m pb [C4 jb] -> pp mod 4 = 0 -> pb mod 4 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.slice_okA RNG m pp 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.slice_okA RNG m pb 4 ->
    (pp + 4 <= pb \/ pb + 4 <= pp) ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    evtF psegsAS RNG
      (fun ms => dpd_postSA LIB hp AI F RNG sp pp pb d s m c ds jp jb FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ms /\
        munch [(pp,pp+4);(pb,pb+4);(ac_lo F+4096,sp)] m (ms_mem ms))
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz pp) (wz pb)
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz A_DEFLATEPENDING) fc None m (seg_rom psegsAS)).
  Proof.
    intros F loc FB RNG sp pp pb d s m c slot z ds hnv jp jb x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MC SPT SP16 SPD SLT NTH FBK CPP CPB CP CB P4 Q4 SLP SLB APT RA FC.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LIB hp AI F RNG d s m c) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ & ASTR).
    fold (LBa F LA LBL) in HP.
    destruct LRp as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof img_hi_lowSA as IMGT.
    unfold ARM_STACK_A, DPD_DEPTH_SA in *.
    set (pv := nthN slot (pws c) 0).
    set (lo := ac_lo F + 4096).
    destruct (callpreSA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA hp AI SREP_DA F RNG d s m c LA LBL errv HA slot z ds hnv pv lo sp x1 fc AOK FP MO LX SLT NTH eq_refl eq_refl
                SPT SP16 SPD RA FC) as (SR & ZP & SA & ZF).
    destruct (cell_factsSA AI F RNG (psa_m s) LA LBL m loc FB sp pp HP AOK FBK ltac:(lia) CPP)
      as (PI1 & PL1 & P01 & PH1 & PA1 & PV1 & PB1).
    destruct (cell_factsSA AI F RNG (psa_m s) LA LBL m loc FB sp pb HP AOK FBK ltac:(lia) CPB)
      as (PI2 & PL2 & P02 & PH2 & PA2 & PV2 & PB2).
    assert (DJ : forall A n, 0 <= n -> A + n <= ATOP -> (A + n <= pp \/ pp + 4 <= A) -> (A + n <= pb \/ pb + 4 <= A) ->
                 disjoint_from ([(pp, pp + 4); (pb, pb + 4)] ++ [(lo, sp)]) A n).
    { intros A n N0 H1 H2 H3. cbn [disjoint_from app]. unfold lo. refine (conj _ (conj _ (conj _ I))); lia. }
    assert (IMG : forall A n, 0 <= n -> A + n <= AddrAS.img_hi ->
                  disjoint_from ([(pp, pp + 4); (pb, pb + 4)] ++ [(lo, sp)]) A n)
      by (intros A n N0 H; apply DJ; [exact N0| lia| lia| lia]).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (PEND RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL) HA m FR fc)
        with (lo := lo) (pv := pv) (z := z) (ds := ds) (pendc := pp) (bitsc := pb) (jp := jp) (jb := jb).
      1: exact SR. 1: exact ZP. 1: exact SA. 1: exact ZF. 1: exact CP. 1: exact CB. 1: exact P4. 1: exact Q4.
      1: exact PI1. 1: exact PI2.
      1: { rewrite MState.unsigned_lit by lia. destruct PL1 as [X|X]; [left; unfold lo; lia| right; exact X]. }
      1: { rewrite MState.unsigned_lit by lia. destruct PL2 as [X|X]; [left; unfold lo; lia| right; exact X]. }
      1: exact APT.
      1: { pose proof LX as (_ & (_ & SLOTS) & _).
           assert (HI : (N.to_nat slot < 16)%nat) by lia.
           pose proof (SLOTS (N.to_nat slot) HI) as SRL. rewrite <- !nthN_nth, NTH in SRL. fold pv in SRL.
           unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.slot_repA in SRL.
           cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.kind_ofA] in SRL.
           destruct SRL as (_ & _ & (bi & Hbi & Epv & Hni) & _).
           assert (HbiA : In bi (ac_lb F ++ LA ++ LBL))
             by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InSA; exact Hbi).
           intros a Ha. split.
           - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.fp_strmA. intros Pa.
             pose proof (PB1 bi HbiA) as D1. pose proof (PB2 bi HbiA) as D2.
             unfold ab3_addr, ab3_size in *. clear - Pa Ha D1 D2 Epv Hni. lia.
           - intros (b & blk & Hb & E & Pa).
             pose proof (bmapA_InSA _ _ _ _ E) as INL.
             assert (HbA2 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INL).
             pose proof (PB1 blk HbA2) as D1. pose proof (PB2 blk HbA2) as D2. clear - Pa Ha D1 D2. lia. }
      1: exact SLP. 1: exact SLB. }
    intros ms'. unfold dpd_postSA.
    destruct (deflatePending14_m ds) as [[rcv pending] bits] eqn:EPD.
    intros POST. cbv beta iota in POST |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdStmtA.zd_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & ST' & SZ' & SR' & PND & BTS & CP' & CB').
    assert (USP : bv_unsigned (wz sp) = sp) by (apply MState.unsigned_lit; lia).
    rewrite USP in MU, ST', SZ'.
     
    assert (STK' : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsAS m (ac_lo F) lo (ac_sp F) STK0 ltac:(unfold lo; lia)) as [SB SU].
      destruct (stk_split psegsAS m lo sp (ac_sp F) SU ltac:(unfold lo; lia)) as [_ SU2].
      apply (stk_merge psegsAS m' (ac_lo F) lo (ac_sp F)); [| | unfold lo; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stk_munchA; [exact SB| exact MU| exact WM|].
        cbn [disjoint_from app]. unfold lo in *. refine (conj _ (conj _ (conj _ I))); lia.
      - apply (stk_merge psegsAS m' lo sp (ac_sp F)); [exact ST'| | unfold lo; lia].
        eapply (stk_keepSA _ m m' sp (ac_sp F) pp pb); [exact SU2| exact MU| exact WM| exact CP'| exact CB'|].
        intros x Hx N1 N2. cbn [outside app]. refine (conj N1 (conj N2 (conj _ I))). lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| |];
        apply IMG; [lia| intro X; vm_compute in X; discriminate X| lia| intro X; vm_compute in X; discriminate X]. }
    assert (SZS' : stk_shz0 psegsAS m' (ac_sp F) 131072).
    { unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u32.shz0_munch psegsAS _ m m'); [| | | | exact SZS| exact MU].
      - lia.
      - lia.
      - lia.
      - intros x Hx. cbn [outside app]. unfold lo. unfold SHB, HIGHMEM_LO in *.
        refine (conj _ (conj _ (conj _ I))); lia. }
    assert (BLKD : forall b, In b LA -> disjoint_from ([(pp, pp + 4); (pb, pb + 4)] ++ [(lo, sp)]) (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP HbA) as (_ & B1 & B3).
      pose proof (PB1 b HbA) as D1. pose proof (PB2 b HbA) as D2.
      apply DJ; lia. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD _ m m' d d LA SCR eq_refl MU);
        [apply IMG; [lia| intro X; vm_compute in X; discriminate X] .. | exact BLKD]. }
    assert (V' : VAT psegsAS m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      destruct VLOC as (cf & INF & FS). pose proof (FKA _ INF) as FBK0. cbn in FBK0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FBK0.
      apply DJ; unfold V_A, SA_V_OFF, SA_V_SIZE, VSIZE in *; lia. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d))).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYS| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (SBUF' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (MC' : MemInvAc LIB hp AI F RNG d s m' c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.minvc_close_armGA LIB hp AI
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_frameA _ _ LAWS)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_vmA _ _ LAWS) GS_FRAME ACI_FILE ACI_BUF
                loc F FB RNG d d s s m m' _ [] c c LA LBL errv);
        [exact MO| exact AOK| exact FBK| exact MU| exact WM| | | exact MI'| exact STK'| exact SO'
        | reflexivity| exact SZS'| exact SCR'| exact V'| exact REL| exact WF| reflexivity .. | exact SYS'| exact SBUF'| exact GZ].
      - cbn [app]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warmGA.
        constructor; [exact (warm_cellSA loc F FB sp pp ltac:(lia) CPP)|].
        constructor; [exact (warm_cellSA loc F FB sp pb ltac:(lia) CPB)|].
        constructor; [exact (warm_stkSA loc F FB lo sp ltac:(unfold lo; lia) ltac:(lia))| constructor].
      - intros iv []. }
    split; [|rewrite EMS;exact MU].
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, fc', m'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCV|]. split; [exact PND|]. split; [exact BTS|].
    split; [exact MC'|]. split; [exact CP'|]. split; [exact CB'|].
    split.
    { exact (pres_dpdSA AI RNG (psa_m s) F LA LBL m m' loc FB pp pb lo sp
               (fun a => pp <= a < pp + 4 \/ pb <= a < pb + 4)
               HP AOK FBK CPP CPB ltac:(unfold lo; lia) ltac:(unfold lo; lia) ltac:(lia)
               (fun a Ha => or_introl Ha) (fun a Ha => or_intror Ha) MU WM). }
    split; [exact WM|].
    intros a Ha NC. apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside app].
    refine (conj (fun X => NC (or_introl X)) (conj (fun X => NC (or_intror X)) (conj _ I))). lia.
  Qed.
End DPendSiteSAProof.
