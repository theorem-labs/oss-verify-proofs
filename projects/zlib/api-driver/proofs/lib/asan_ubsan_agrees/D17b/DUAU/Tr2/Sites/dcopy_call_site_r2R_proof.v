(*                      (                                     ;                    / plan          ): THE PROOF of the AU site
                                        (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dcopy_call_site_r2R,
             8ed9ed61), the deflateCopy call of AU arm 12 after its dsl_zalloc granted the 128-byte block, at the library view
   LibRepA.librepA over free representations. The sibling is the placed ed.3 (        ) word for word plus ONE premise,
   `AMalloc_iface.aresv_ok (ac_L F) RESV`, which the only AU copy contract A_copyCS.copy_call_stmtA (l.133) needs and no premise
   of ed.3 implies (this seat's finding       ; the     's route (S)       ). Module: Sites.dcopy_call_site_r2R_proof.
   ROUTE: the ASan copy tail D17b/DUA/Tr2/Sp/A_copyTA.copy_tail_genA (          r2-e1) cut at the call's post: the contract
   call (l.611-639), the post (l.640-694), the two closes A_pendCloseA.pend_closeA_fpk (success: the copy pending at the
   destination) and plain_closeA_fpk (failure). The grant is the site's own premise (zinl_grantA): the invariant at the grown
   arena list is rebuilt from its conjuncts (zsite_commonA, the grant facts, ed.3's penvA) with the library view grown by
   LibRepAP.lrx_arenaA / lrx_vmA at the header map the old-list view names.
   THE SECTION (each item a premise of the closed theorem, in this order):
   - REPL (LibRepA.rep_lawsA) and LAWS (AsanLawsA_r2.asan_lawsA_r2), the published law bundles; inside, the 11-15 law names are
     re-derived from them (TFP TAR SDF SIF TRF from REPL, PI = A_hputLP.PEND_INTRO_A_ok, LVM = LibRepAP.lrx_vmA, GS_ACI and every
     ACI_x from LAWS's fields), as          's ASan A_A12_proof does;
   - ACI_GOTSTD / ACI_STDC (RelroLawsA), HCI (A_hookStmt.hook_ciA): A_pendCloseA's and A_copyTA's own premises;
   - DCOPY: deflateCopy's call in A_copyCS's shape at srep_defA / def_blksA / keep_def12A / Api14.deflateCopy14_m with its
     ticks tkD <= 5, stack STKD <= ARM_STACK_A, free traces TRSD among ATRACES_A (ASan A_A12_proof's DCOPY form). STK bound =
     ARM_STACK_A (contract stacks 16384 / 8304 > the site's 8192;                          ): the call's stack premises come from
     the arm's room (MemInvAc's stk, zsite_commonA's stk_shz0), and the site's DCOPY_STACK_A premise goes unused. No AU proof
     of deflateCopy exists yet (ASan's is Zd/A_dcTopC.deflateCopy_A), so it stays a hypothesis (    b).
   Local by      keep_def12A (ASan Sp/A12_keepA, word for word), mk_zt_def12A (ASan Pf/A_A12_proof l.105), ztinv_slotA (ASan
               l.150), minvc_closeHA (A_copyTA l.345). The block slice and the call's preservation are          's placed
   Pf/AU_A14_proof.blk_sliceA14 / presF_callA14 (Section Slice14). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Api14 DeflateHpk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState PropExec FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA ShadowWrA StdioFilesA PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.   (* dho_hpk (ASan A_A12_proof l.110) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA A_sitesA A_ksiteS A_hputLS A_hputLP A_hsiteS A_hsiteA
  A_pendCloseA A_copyCS LibRepAP AFpZoneA ShadowKitA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 zalloc_siteA_r2 dcopy_call_site_r2R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A14_proof.   (* Slice14: blk_sliceA14, presF_callA14 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.
Module DC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dcopy_call_site_r2R.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.
Module HL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.
Module PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendCloseA.
Module CS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.
Module LP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.
Module S14 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A14_proof.
Module AL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.

(* ===================================================================== *)
(** **     local copies (image free)                                     *)
(* ===================================================================== *)
(** what a deflate copy keeps of its                                                   , word for word *)
Definition keep_def12A (s s' : deflate_state) : Prop :=
  ds_gzhead s' = ds_gzhead s /\ ds_status s' = ds_status s /\ ds_wrap s' = ds_wrap s /\ ds_gzindex s' = ds_gzindex s.

(** the copy agrees with the table where its source did (ASan Pf/A_A12_proof.mk_zt_def12A, at the AU names) *)
Lemma mk_zt_def12A : forall t z s s' n, zt_slot_okA t (A_hsiteS.hput_eA K_DEF (ZO_def z s) n) -> keep_def12A s s' ->
  zt_slot_okA t (A_hsiteS.hput_eA (kind_ofA (Some (ZO_def z s'))) (ZO_def z s') n).
Proof.
  intros t z s s' n H (E1 & E2 & E3 & E4). unfold zt_slot_okA, A_hsiteS.hput_eA in *. cbn [h_p h_n] in *.
  destruct H as (H & D). split; [rewrite E1; exact H|].
  apply (A_deffU.dho_hpk t n s s'); [unfold DeflateHpk.hpk; rewrite E1, E2, E3, E4; reflexivity| exact D].
Qed.

(** every slot of a ztinv state agrees with the table (ASan Sp/A_copyTA.ztinv_slotA, at the AU names) *)
Lemma ztinv_slotA : forall (d : DS) i, ZtInvU.ztinv d -> (i < length (DSt.d_h d))%nat ->
  zt_slot_okA (DSt.d_t d) (nth i (DSt.d_h d) h_empty).
Proof.
  intros d i H Hi. pose proof H as (_ & _ & DG & IH & _ & FT & XL & (RD & RI) & IC & WB & DH).
  pose proof (nth_In (DSt.d_h d) h_empty Hi) as IN. unfold zt_slot_okA.
  destruct (h_p (nth i (DSt.d_h d) h_empty)) as [[bs|bs|z ds|z st]|] eqn:E; try exact I.
  - split; [| exact (DH _ z ds IN E)].
    destruct (DG _ z ds IN E) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [exact Gin|]. split; [exact GN|]. split; [| exact (RD _ z ds IN E)].
    apply (XL _ z ds IN E). intros G0. rewrite G0 in Gin. pose proof H as ((HF & _) & IB & _).
    pose proof (LP.zi_head_posA _ HF 0 Gin). lia.
  - split; [| exact (IC _ z st IN E)].
    destruct (RI _ z st IN E) as [G0|Gv]; [left; exact G0| right]. split; [exact Gv|].
    apply (FT _ z st IN E). intros G0. rewrite G0 in Gv. pose proof H as ((HF & _) & IB & _).
    pose proof (LP.zi_head_posA _ HF 0 (LP.zi_view_headA _ IB 0 Gv)). lia.
Qed.

Section DcopySiteProofA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).

  (** the law bundles *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  Hypothesis LAWS : AL.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : RelroLawsA.stdc_lawA.
  (** the copy call's hook (A_hookStmt; A_copyTA's HCI) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** deflateCopy's whole call in A_copyCS's shape (ASan A_A12_proof's DCOPY), bounded for this site *)
  Variables (tkD STKD : Z) (TRSD : list (list Z)).
  Hypothesis DCOPY : CS.copy_call_stmtA AI RESV srep_defA def_blksA keep_def12A
    (fun hk st => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateCopy14_m hk st) tkD DC.A_DEFLATECOPY STKD TRSD.
  Hypothesis TKD : 0 <= tkD <= 5.
  (* the call's stack within the arm's room (MemInvAc's stk / stk_shz0 over ARM_STACK_A); NOT the site's DCOPY_STACK_A: the
     ASan deflateCopy_AI's DC_STACK_C is 16384 (       check) *)
  Hypothesis STKD_OK : 0 < STKD <= ARM_STACK_A.
  Hypothesis TRSD_IN : incl TRSD ATRACES_A.

  (** MemInvAc at a fixed header map closes into librepA (A_copyTA.minvc_closeHA, any hp) *)
  Lemma minvc_closeHA : forall HA F RNG d s m c,
    MemInvAc (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG d s m c ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m c.
  Proof.
    intros HA F RNG d s m c (LA & LBL & errv & H). exists LA, LBL, errv.
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
  Qed.

  (** THE SITE: the sibling                           (         ,         ): the placed ed.3 word for word plus the premise
      `aresv_ok (ac_L F) RESV` after `actx_siteA F -> fpA F RNG ->` (the     's route (S),       ) *)
  Theorem dcopy_call_site_r2R_proof : DC.dcopy_call_site_r2_stmt RESV srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  Proof.
    unfold DC.dcopy_call_site_r2_stmt.
    intros F d s0 s RNG m0 m c LA LBL errv p A pv hnv slot z ds
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP ARS GR PENV IB1 IB2 IB3 DI PCFE TK SLT NTH PWS PVR HNR SZD RA2 FRM.
    (* ---- the laws, under their 11-15 names ---- *)
    pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TAR & TRC & TRB & TRT).
    pose proof (A_hputLP.PEND_INTRO_A_ok srep_defA srep_infA trepA tfpA REPL) as PI.
    assert (LVM : forall HA m (d d' : DS) ps LA LBL, librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
              DSt.d_h d' = DSt.d_h d -> DSt.d_t d' = DSt.d_t d -> DSt.d_blocks d' = DSt.d_blocks d ->
              DSt.d_arena d' = DSt.d_arena d -> librepAx srep_defA srep_infA trepA tfpA m d' ps LA LBL HA)
      by (intros HA0 m1 d1 d1' ps LA1 LBL1 H Eh Et Eb _; exact (LP.lrx_vmA srep_defA srep_infA trepA tfpA m1 d1 d1' ps LA1 LBL1 HA0 H Eh Et Eb)).
    pose proof (AL.al_gs_frame _ _ LAWS) as GS_ACI. pose proof (AL.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    pose proof (AL.al_aci_errno _ _ LAWS) as ACI_ERRNO. pose proof (AL.al_aci_auxv _ _ LAWS) as ACI_AUXV.
    pose proof (AL.al_aci_file _ _ LAWS) as ACI_FILE. pose proof (AL.al_aci_buf _ _ LAWS) as ACI_BUF.
    pose proof (AL.al_aci_ssp _ _ LAWS) as ACI_SSP. pose proof (AL.al_aci_bufh _ _ LAWS) as ACI_BUFH.
    pose proof (AL.al_aci_rseg _ _ LAWS) as ACI_RSEG.
    (* ---- the grant ---- *)
    destruct GR as (ZC & VH & BR & LIVE & V & REL & WF & CH & SCR & HP & LR & BLK & RQ0 & RSQ0).
    destruct ZC as (MI & STK & ERR & AUX & SOE & AEF & SO & PAY & CFG & UP & RT & SZ & SW & SZV & GS & FRK & PR0 & ZP0).
    set (dg := ZA.zgrantA d p (16 + 112)) in *.
    set (cg := set_arena c A (mv_live c + (16 + 112))) in *.
    pose proof (A_sitesA.zgrantA_fields d p (16 + 112)) as (EA & EH & ET & EB & EP & EC & EL). fold dg in EA, EH, ET, EB, EP, EC, EL.
    destruct LR as [HA LX0].
    assert (PWSg : pws cg = pws c) by reflexivity.
    assert (LXg : librepAx srep_defA srep_infA trepA tfpA m dg (pws cg) ((p, A, 16 + 112) :: LA) LBL HA).
    { rewrite PWSg. eapply LP.lrx_vmA; [apply (LP.lrx_arenaA srep_defA srep_infA trepA tfpA TAR); exact LX0| exact EH| exact ET| exact EB]. }
    assert (MO : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG dg s m cg ((p, A, 16 + 112) :: LA) LBL errv).
    { split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH|]. split; [exact SCR|].
      split; [exact HP|]. split; [exact LXg|]. split; [exact AEF|]. split; [exact SO|].
      split; [exact PAY|]. split; [exact CFG|]. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [exact ERR|]. split; [exact UP|]. split; [exact MI|]. split; [exact STK|]. split; [exact AUX|].
      split; [exact RT|]. split; [exact SZ|]. split; [exact SW|]. split; [exact SZV|]. split; [exact GS|].
      split; [exact VH| exact PENV]. }
    (* ---- the context, the footprint, the two blocks ---- *)
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & AMV & VIM & VAB & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ALS as ALSn. unfold ARM_STACK_A in ALSn.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof LX0 as (_ & (_ & SLR0) & LRL & _ & _ & LEN4 & LH16 & LP16 & _ & ZTI & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (Gan : DSt.d_alloc_n dg = DSt.d_alloc_n d) by reflexivity.
    assert (Gpc : DSt.d_pc dg = DSt.d_pc d) by reflexivity. assert (Gfe : DSt.d_fe dg = DSt.d_fe d) by reflexivity.
    (* the new block (the arena's head): the copy's destination is its payload's first 112 bytes *)
    assert (INQ : In (to_ablock (p, A, 16 + 112)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    destruct (S14.blk_sliceA14 AI _ _ _ _ _ p A (16 + 112) (A + 16) 112 HP INQ ltac:(lia)
                ltac:(replace (A + 16 - A) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
      as (RQ & RQS & ZQ & BKQ & A16 & ATQ).
    assert (BKQ' := BKQ). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKQ'.
    (* the              [slot]'s stream, in an old payload arena block *)
    pose proof (SLR0 (N.to_nat slot) ltac:(lia)) as SL.
    rewrite <- !nthN_nth, PWS, NTH in SL.
    unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & _ & ILA & SRC).
    destruct ILA as (sb & SBin & SBE & SBS).
    pose proof (PC.pay_arena_In _ _ SBin) as SBL.
    destruct sb as [[psb Asb] nsb]. unfold ab3_addr, ab3_size in SBE, SBS. cbn [fst snd] in SBE, SBS.
    assert (INS : In (to_ablock (psb, Asb, nsb)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; right; exact SBL).
    destruct (S14.blk_sliceA14 AI _ _ _ _ _ psb Asb nsb pv 112 HP INS ltac:(lia)
                ltac:(rewrite SBE; replace (Asb + 16 - Asb) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
      as (RS & RSS & _ & BKS & _ & _).
    (* the destination is apart from the source stream and from the source's blocks *)
    assert (APART : forall a, A + 16 <= a < A + 16 + 112 ->
              ~ fp_strmA pv a /\ ~ fp_blksA (bmapA (DSt.d_blocks dg) LBL) (def_blksA ds) a).
    { intros a Ha. split.
      - intros FS. unfold fp_strmA in FS.
        pose proof (PC.head_apartA F (p, A, 16 + 112) LA LBL (psb, Asb, nsb) ND ltac:(apply in_or_app; left; exact SBL)) as NE.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INQ INS NE)
          as DJ.
        cbn in DJ. lia.
      - intros (b & blk & Hb & Lb & Rb). pose proof (PC.bmapA_In _ _ _ _ Lb) as INB'.
        pose proof (PC.head_apartA F (p, A, 16 + 112) LA LBL blk ND ltac:(apply in_or_app; right; exact INB')) as NE.
        assert (INB2 : In (to_ablock blk) (LBa F ((p, A, 16 + 112) :: LA) LBL))
          by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact INB').
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INQ INB2 NE)
          as DJ.
        destruct blk as [[pk Ak] nk]. unfold ab3_addr, ab3_size in Rb. cbn in DJ, Rb. lia. }
    (* ==== the copy call (DCOPY, A_copyCS form (i)) at sp = ac_sp F ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (DCOPY (ac_L F) RNG dg s (ac_lb F ++ (p, A, 16 + 112) :: LA) LBL (ac_fk F) HA m
                x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc (ac_lo F) pv (A + 16) z ds
                (repeat (Z_to_bv 8 0) (Z.to_nat 112))).
      (* the premises one per sentence (    ) *)
      - rewrite <- app_assoc. exact HP.
      - exact ARS.
      - exact HCI.
      - exact LRL.
      - exact AEF.
      - exact (vw_sched32 _ WF).
      - pose proof (vw_alloc_n _ WF). lia.
      - rewrite Gan. lia.
      - exact (vw_cfg _ WF).
      - exact (di_ids _ DI).
      - exact MI.
      - exact RT.
      - rewrite unsigned_lit by lia. exact STK.
      - exact ALO.
      - unfold HIGHMEM_LO. lia.
      - rewrite unsigned_lit by lia. unfold ARM_STACK_A in *. lia.
      - rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. clear - A32. Z.div_mod_to_equations. lia.
      - rewrite unsigned_lit by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
        eapply (ShadowKitA.shz0_sub psegs); [| | | | | exact SZ]; unfold ARM_STACK_A in *; lia.
      - reflexivity.
      - exact RA2.
      - exact FRM.
      - apply atraces_inA; [exact ATR| hnf; left; reflexivity].
      - exact UZ1.
      - apply Forall_forall. intros t Ht. apply atraces_inA; [exact ATR| exact (TRSD_IN t Ht)].
      - exact SRC.
      - lia.
      - exists (psb, Asb, nsb). split; [apply in_or_app; right; right; exact SBL|].
        unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - exact BLK.
      - clear - A16. Z.div_mod_to_equations. lia.
      - lia.
      - exact ZQ.
      - unfold amem_rng, SHB, HIGHMEM_LO. lia.
      - lia.
      - left. lia.
      - exists (p, A, 16 + 112). split; [apply in_or_app; right; left; reflexivity|].
        unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - exact APART.
      - exact FSTK.
      - exact FSTKS.
      - exact FIMG.
      - exact FIMGS.
      - exact RQ.
      - exact RQS.
      - exact RS.
      - exact RSS. }
    (* ==== the call's post ==== *)
    cbv beta. intros [[od rcv] d1] s1' RNG1 ms1 PO.
    cbv beta iota delta [CS.copy_postA] in PO.
    destruct PO as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1
                    & m1 & nb & NL & -> & FRM01 & ED1 & AN1 & IDS1 & NDnb & LRn & HP1 & SO1 & AEF1 & MI1 & RT1 & ST1 & SZ1
                    & ZP1 & RCR & OS).
    rewrite unsigned_lit in ST1, SZ1, ZP1 by lia.
    rewrite <- app_assoc in HP1, ZP1.
    split; [exact FPLE1|].
    unfold DC.dcopy_postA. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1.
    split; [reflexivity|]. split; [exact FRM01|]. split; [exact RCR|].
    (* ---- the D-state after the call ---- *)
    assert (E1 : DSt.d_h d1 = DSt.d_h dg /\ DSt.d_t d1 = DSt.d_t dg /\ DSt.d_blocks d1 = nb ++ DSt.d_blocks dg
                 /\ DSt.d_arena d1 = DSt.d_arena dg /\ DSt.d_prog d1 = DSt.d_prog dg /\ DSt.d_cfg d1 = DSt.d_cfg dg)
      by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1).
    assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 cg) by (rewrite ED1; exact REL).
    assert (WF1 : vm_wf d1) by (rewrite ED1; destruct WF; constructor; cbn; try assumption; rewrite ?Gan in *; lia).
    assert (DIg : dinv dg) by (apply A_sitesA.zgrantA_dinv; [exact DI| lia| exact LIVE]).
    assert (FRS : forall b x, In b (map fst nb) -> In x (DSt.d_blocks dg) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DIg) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI1 : dinv d1).
    { rewrite ED1. destruct DIg as [W L0 Ar H0 HB [FI NDb]]. constructor; cbn; try assumption.
      - destruct W; constructor; cbn; try assumption; lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply List.NoDup_app; [exact NDnb| exact NDb|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    split; [exact DI1|].
    split.
    { rewrite ED1. constructor; cbn; try reflexivity; try lia; eexists []; reflexivity. }
    (* ---- the frame: every client address outside the destination and the hook's counters ---- *)
    assert (XB : forall a, CS.copyX (A + 16) a ->
                 (exists b, In b ((p, A, 16 + 112) :: LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a [Hs|Hh]; [left| right; exact Hh]. exists (p, A, 16 + 112). split; [left; reflexivity|].
      unfold fp_strmA in Hs. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    split.
    { eapply (S14.presF_callA14 AI F RNG RNG1 s s1' ((p, A, 16 + 112) :: LA) LBL NL (ac_sp F) m m1 (CS.copyX (A + 16)));
        [ exact AOK | exact HP | exact HP1 | lia | lia | exact ZP1 | exact XB ]. }
    destruct od as [dd|].
    - (* ======== Z_OK: the copy is A_hputLS's pending stream at the destination ======== *)
      destruct OS as (RC0 & PMd & SRd & GZd). split; [exact RC0|]. exists nb.
      assert (OK0 : zt_slot_okA (DSt.d_t d) (A_hsiteS.hput_eA K_DEF (ZO_def z ds) hnv)).
      { pose proof (ztinv_slotA d (N.to_nat slot) ZTI ltac:(rewrite LH16; lia)) as X.
        rewrite <- nthN_nth, NTH in X. exact X. }
      pose proof (mk_zt_def12A _ z ds dd hnv OK0 GZd) as ZOKd.
      assert (MP1 : MemInvAo (HL.librepPendA srep_defA srep_infA trepA tfpA (ZO_def z dd) (A + 16) hnv nb) hp AI glob_shzA
                      F RNG1 d1 s1' m1 cg ((p, A, 16 + 112) :: LA) (NL ++ LBL) errv).
      { eapply (PC.pend_closeA_fpk srep_defA srep_infA trepA tfpA AI TFP TAR PI hp glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
                  ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG F RNG RNG1 d dg d1 s s1' m m1 cg
                  (p, A, 16 + 112) LA LBL NL errv (ac_sp F) (ZO_def z dd) hnv nb HA).
        all: first [ exact AOK | exact MO | exact LX0 | reflexivity | exact FPLE1 | exact ZP1 | exact HP1 | exact SO1
                   | exact AEF1 | exact MI1 | exact RT1 | exact ST1 | exact REL1 | exact WF1 | exact Ea1 | exact Et1 | exact Ep1
                   | exact Ec1 | exact Eh1 | exact Eb1 | exact LRn | exact FRS | exact PMd | exact SRd | exact ZOKd
                   | (cbn; lia) | lia ]. }
      apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG1 d1 s1' m1 cg)).
      exists ((p, A, 16 + 112) :: LA), (NL ++ LBL), errv. exact MP1.
    - (* ======== the copy failed: no grant ======== *)
      destruct OS as (RCN & -> & ->). split; [exact RCN|].
      assert (MP1 : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG1 d1 s1' m1 cg
                      ((p, A, 16 + 112) :: LA) ([] ++ LBL) errv).
      { eapply (PC.plain_closeA_fpk srep_defA srep_infA trepA tfpA AI TFP TAR hp glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
                  ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG SDF SIF TRF LVM F RNG RNG1 d dg d1
                  s s1' m m1 cg (p, A, 16 + 112) LA LBL errv (ac_sp F) HA).
        all: first [ exact AOK | exact MO | exact LX0 | reflexivity | exact FPLE1 | exact ZP1 | exact HP1 | exact SO1
                   | exact AEF1 | exact MI1 | exact RT1 | exact ST1 | exact REL1 | exact WF1 | exact Ea1 | exact Et1 | exact Ep1
                   | exact Ec1 | exact Eh1 | (rewrite Eb1; reflexivity) | (cbn; lia) | lia ]. }
      apply (minvc_closeHA HA).
      apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG1 d1 s1' m1 cg)).
      exists ((p, A, 16 + 112) :: LA), ([] ++ LBL), errv. exact MP1.
  Qed.
End DcopySiteProofA.
