(*                      (        R3, R7,    ,    ,    ,    ,    ,    ,     b; claim                     ,              's
   word       , for       ): the PROOF of the site                                  (         ,         ) at the concrete
   representation LibRepP.librepP / hpP. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.dsethdr_siteO_r2_proof.
   ROUTE: the 11-15 arm 8 tail, w2 D17b/DP/Sp/P_dhdrO_tail.v l.292-366 (dhdr_tail's middle), the same steps over the r2
   vocabulary: the pinned relation at [b] moved to [d] (Tr2/LibRepP.lrx_vm: the slots, the table and the blocks of [d] are
   [b]'s); the header-node site HDNEW (the relation over [pre ++ LA0] at the table with the new record, the struct filed
   under the new id); the slot (Tr2/Sp/PA_defslotO.def_slot_lowO); the call law ZdStmt2DP.zd2_setheader; the new slot's
   agreement with the table (A_deffU.dho_newrec); the re-file Tr2/Sp/P_dhdrO_refile.refile_def_out_zG (         's    
   port); the arm's own blocks [pre] are kept since the call writes the stream's library blocks and the stack below SPF only.
   SECTION HYPOTHESES = the 11-15 Section Arm8T's (P_dhdrO_tail.v l.183-196) that this part uses, by name:
     srep_def_frame :183, srep_inf_frame :185, srep_def_map :187, srep_inf_map :189, trep_frame :191, trep_fp :193 (laws of
     the representation); ZD2 : zd_lib2DP srep_def trep :195 (the contract stays a premise, RULING     b);
     HDNEW : hd_new_site_stmtO srep_def srep_inf trep tfp :196 (Tr2/Sp/A_hdnewO_stmt,          's     port; its proof at
     the concrete tables is 11-15 A_hdnewO.hd_new_siteO, being ported to Tr2/Sp/A_hdnewO.v, claim             ).
   (11-15 Arm8T's TW is not used here: the note is after the site.) Local pure lemmas (RULING    ) name their 11-15
   source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model PA_supd PA_supdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_infO_lib.   (* rw_cells_nil17 only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_refileOG PA_defslotO A_hdnewO_stmt P_dhdrO_refile.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepPin_r2 LibRepDef_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import dsethdr_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** local pure lemmas (RULING    )                                     *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/A_hdnewO.v:59 *)
Lemma nodup_app_disjO {A} : forall (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND]. destruct H1 as [<-|H1].
  - apply NI. apply in_or_app. right. exact H2.
  - exact (IH l2 x ND H1 H2).
Qed.

(** the same with a prefix list in front (mine) *)
Lemma nodup_mid_lastO {A} : forall (l0 l1 l2 : list A) x, List.NoDup (l0 ++ l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l0 as [|a l0 IH]; intros l1 l2 x ND H1 H2; cbn [app] in ND.
  - exact (nodup_app_disjO l1 l2 x ND H1 H2).
  - apply List.NoDup_cons_iff in ND. destruct ND as [_ ND]. exact (IH l1 l2 x ND H1 H2).
Qed.

(** 11-15 D17b/DP/Sp/P_dhdrO_tail.v:115, :117 *)
Lemma vm_wf_sd_tO : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct W. constructor; assumption. Qed.
Lemma dinv_sd_tO : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof.
  intros d t D. destruct D as [W L A H0 B Ids].
  constructor; [apply vm_wf_sd_tO; exact W| exact L| exact A| exact H0| exact B| exact Ids].
Qed.

(** 11-15 D17b/DP/Sp/P_dhdrO_tail.v:126: deflateSetHeader_m: the same blocks; the gzhead is the id, or nothing changed *)
Lemma dsh_facts8 : forall ds hid ds' rcv, deflateSetHeader_m ds hid = (ds', rcv) ->
  def_blks ds' = def_blks ds /\ ((ds' = set_gzhead ds hid /\ rcv = Z_OK) \/ (ds' = ds /\ rcv = Z_STREAM_ERROR)).
Proof.
  intros ds hid ds' rcv E. unfold deflateSetHeader_m in E.
  destruct (_ || _)%bool; injection E as <- <-; split; first [reflexivity | left; split; reflexivity | right; split; reflexivity].
Qed.

(** 11-15 D17b/DU/Zd/ZdRdiSymLoU.v:731 (its module does not build on r2): deflateSetHeader_m keeps the block invariant; the
    proof unfolds the call as its two halves ZdRdiLf2U.lf2_sethdr (:64) and ZdRdiSymLoU.symlo_sethdr (:523) do (the gzhead
    is in neither half) *)
Lemma blk_sethdr : forall ds hid, ZdRdiBlkDefU.dsk_blk ds -> ZdRdiBlkDefU.dsk_blk (fst (DeflateApi2.deflateSetHeader_m ds hid)).
Proof.
  intros ds hid B. unfold DeflateApi2.deflateSetHeader_m.
  destruct (_ || _)%bool; cbn [fst]; exact B.
Qed.

Section DsethdrSiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis ZD2 : zd_lib2DP srep_def trep.
  Hypothesis HDNEW : hd_new_site_stmtO srep_def srep_inf trep tfp.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  (** 11-15 D17b/DP/Sp/P_dprimeO_slot.v:81 (r2: the 7th pactx_ok name PKC): the scratch layer rides a library call that
      writes inside the slot's own footprint and the stack below SPF *)
  Lemma scratch_strm9 : forall F (d : DS) st m m' c LA LBL HA slot z ds hn pv (W : list (Z * Z)),
    pactx_ok F -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    incl W (strm_ivls (bmap (d_blocks d) LBL) pv ds) ->
    munch (W ++ [(ac_lo F, ac_sp F)]) m m' -> wmono psegs m m' ->
    scratch_ok m d LA -> scratch_ok m' d LA.
  Proof using Type.
    intros F d st m m' c LA LBL HA slot z ds hn pv W AOK HP LRX SLT NTH PWSL INC MU WM SCR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct (PA_defslotO.def_slot_lowO srep_def srep_inf trep tfp F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL)
      as (SREP & (sblk & INpay & INsblk & EPV & SBSZ & SB1 & SB2 & SB4 & SB5) & SIV).
    set (L := bmap (d_blocks d) LBL) in *.
    set (XL := fun a : Z => fp_strm pv a \/ fp_blks L (def_blks ds) a).
    assert (XDOM : PA_supd.libdom LA LBL XL).
    { intros a [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists sblk. split; [exact INsblk|]. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0]. }
    assert (WX : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> XL a) (strm_ivls L pv ds)).
    { unfold strm_ivls. constructor.
      - cbn [fst snd]. intros a Ra. left. unfold fp_strm, ZSTRM_SIZE in *. change (Z.of_N SIZEOF_z_stream) with 112. exact Ra.
      - apply PA_refileOG.blk_ivls_forallG. intros b blk Hb E. cbn [fst snd]. intros a Ra. right.
        exists b, blk. split; [exact Hb| split; [exact E| exact Ra]]. }
    assert (LOSP : ac_lo F <= ac_sp F) by lia.
    assert (PR : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (PA_supd.lupX (ac_lo F) (ac_sp F) XL) m m').
    { eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ _ m m' HP MU WM); [| exact CE| clear -AL CE; lia].
      apply Forall_app. split.
      - apply Forall_forall. intros iv Hiv. left. intros a Ra. right.
        exact (proj1 (Forall_forall _ _) WX iv (INC iv Hiv) a Ra).
      - constructor; [| constructor]. right. cbn [fst snd]. clear -LOSP. lia. }
    exact (PA_supd.scratch_ok_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XDOM CE LOSP PR d d SCR eq_refl).
  Qed.

  (** THE SITE at librepP / hpP *)
  Theorem dsethdr_siteO_r2_proof : dsethdr_siteO_r2_stmt LIB hpP.
  Proof.
    unfold dsethdr_siteO_r2_stmt.
    intros F d b st m c LA0 pre LBL errv g hb eb nb cb pe pn pcm slot z1 ds1 hn1
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK V REL WF BAND CH SCR HP EAR EH ET EB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX DIT
           SLT NTH USED INhb HBS HCELLS HFITS EXM ENM ECM EDN HNUL HXLEN HBE HBN HBC DE DN DC X1E FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (LOSP : ac_lo F <= ac_sp F) by lia.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (H16 : length (d_h d) = 16%nat) by exact (vw_h_len _ (di_wf _ DIT)).
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    unfold dsethdr_postO, dsethdr_d, dsethdr_rc, dsethdr_hid.
    (* ---- the pin opened: the relation held at [b] stands at [d] (the same slots, table and blocks) ---- *)
    destruct LR as [HA0 LRXb].
    assert (LRX0 : LIBX m d (pws c) LA0 LBL HA0) by (eapply lrx_vm; [exact LRXb| exact EH| exact ET| exact EB]).
    (* ---- the struct's block ---- *)
    assert (INhbL : In hb (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INhb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INhbL) as (RH1 & RH2 & RH3 & RH4 & RH5).
    (* ==== the header-node site: the table gains the record, the relation stands over the whole arena ==== *)
    pose proof (HDNEW F st m d (pws c) LA0 LBL pre HA0 g hb eb nb cb pe pn pcm LRX0 HP INhb HBS HCELLS HFITS HBE HBN HBC DE DN DC) as HN8.
    cbv zeta in HN8. destruct HN8 as (HA' & HAH & HIDP & LRX' & HIN & HLK & HNI).
    change (fst (zt_new_head (d_t d) g)) with (zt_next_hid (d_t d)).
    set (hid := zt_next_hid (d_t d)) in *.
    set (t' := snd (zt_new_head (d_t d) g)) in *.
    set (dT' := sd_t d t') in *.
    destruct (deflateSetHeader_m ds1 hid) as [ds2 rcz] eqn:ESH. cbn [fst snd].
    (* ---- the invariant's parts at the new table (the VM's own fields are those of d) ---- *)
    assert (H16' : length (d_h dT') = 16%nat) by exact H16.
    assert (NTH' : nthN slot (d_h dT') h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |}) by exact NTH.
    assert (NTHn' : nth (N.to_nat slot) (d_h dT') h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |}) by exact NTHn.
    assert (REL' : vm_rel hpP (ac_pay F) (ac_cfg F) dT' c) by exact REL.
    assert (WF' : vm_wf dT') by (apply vm_wf_sd_tO; exact WF).
    assert (DIT' : dinv dT') by (apply dinv_sd_tO; exact DIT).
    assert (CH' : arena_chain psegs m (mv_arena c) (d_arena dT') (pre ++ LA0)) by exact CH.
    assert (SCR' : scratch_ok m dT' (pre ++ LA0)) by exact SCR.
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m dT') by exact AEF.
    assert (PAY' : bytes_at psegs m (ac_pay F) (to_bytes (d_prog dT'))) by exact PAY.
    assert (CFG' : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg dT'))) by exact CFG.
    assert (IB2' : ac_cfg F + zlength (d_cfg dT') <= ac_pay F) by exact IB2.
    assert (IB3' : ac_pay F + zlength (d_prog dT') <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by exact IB3.
    (* ---- the slot at the new table ---- *)
    assert (ZTI : ZtInvU.ztinv dT') by (eapply LibRepP.lux_ztinv; exact LRX').
    pose proof (LibRepP.ztinv_slot dT' (N.to_nat slot) ZTI ltac:(rewrite H16'; exact SLT')) as OK1.
    rewrite NTHn' in OK1.
    assert (DHO1 : ZtInvU.def_hdr_ok (d_t dT') hn1 ds1) by exact (LibRepP.zt_slot_ok_defhdr _ _ z1 ds1 OK1 eq_refl).
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL : nthN slot (pws c) 0 = pv) by reflexivity.
    destruct (PA_defslotO.def_slot_lowO srep_def srep_inf trep tfp F dT' st m c (pre ++ LA0) LBL HA' slot z1 ds1 hn1 pv HP LRX' SLT NTH' PWSL)
      as (SREP & (sblk & INpay & INsblk & EPV & SBSZ & SB1 & SB2 & SB4 & SB5) & SIV).
    set (L := bmap (d_blocks dT') LBL) in *.
    assert (ZDPRE : zd_pre m (ac_lo F) (Z_to_bv 64 (ac_sp F)) x1 fc).
    { unfold zd_pre. rewrite (unsigned_lit (ac_sp F)) by lia.
      split; [exact MEMI|]. split; [exact ST|]. split; [unfold ZD_STACK_P; lia|].
      split; [exact A16|]. split; [exact X1E| exact FRM]. }
    assert (SAP : stk_apart L pv ds1 (ac_lo F) (Z_to_bv 64 (ac_sp F))).
    { unfold stk_apart. rewrite (unsigned_lit (ac_sp F)) by lia.
      eapply Forall_impl; [| exact SIV]. intros [l h] (H1 & H2 & _). cbn [fst snd] in *. right. clear -H2 CE. lia. }
    (* ==== deflateSetHeader(strm, head) ==== *)
    unfold wz.
    eapply evt_cut.
    { eapply (zd2_setheader _ _ ZD2 L HA' m FR fc _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _
                (ac_lo F) pv (blk_addr hb + 16) hid z1 ds1);
        [ exact SREP | exact ZDPRE | exact SAP | exact HIDP | exact HAH | clear - RH1 RH4 HBS AH; lia ]. }
    intros ms6 PO6. rewrite ESH in PO6. cbv beta iota in PO6.
    destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR & MU56 & WM56 & MI6 & ST6 & SREP6).
    rewrite unsigned_lit in MU56, ST6 by lia.
    (* ---- the call's model facts; the new slot agrees with the new table ---- *)
    destruct (dsh_facts8 ds1 hid ds2 rcz ESH) as (EBLK & CASES).
    pose proof (LibRepP.lux_slot_blk LRX' (N.to_nat slot) z1 ds1 SLT' ltac:(rewrite NTHn'; reflexivity)) as BLK0.
    pose proof (blk_sethdr ds1 hid BLK0) as BLK1. rewrite ESH in BLK1. cbn [fst] in BLK1.
    assert (ZOK : zt_slot_ok (d_t dT') {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}).
    { destruct CASES as [[E2 _]|[E2 _]].
      - unfold zt_slot_ok. cbn [h_p h_n].
        assert (EG : ds_gzhead ds2 = hid) by (rewrite E2; reflexivity).
        assert (XLK : hd_lookup (zt_heads (d_t dT')) hid = g) by exact HLK.
        split.
        + right. rewrite EG, XLK. split; [exact HIN|]. split; [exact HNUL|]. split; [exact HXLEN| exact HNI].
        + apply (A_deffU.dho_newrec (d_t dT') hn1 ds1 ds2 DHO1 USED); rewrite E2; reflexivity.
      - rewrite E2. exact OK1. }
    (* ---- the re-file ---- *)
    assert (INCs : incl (blk_ivls L (def_blks ds1)) (strm_ivls L pv ds1)).
    { intros iv Hiv. unfold strm_ivls. apply in_cons. exact Hiv. }
    pose proof (scratch_strm9 F dT' st m m6 c (pre ++ LA0) LBL HA' slot z1 ds1 hn1 pv (blk_ivls L (def_blks ds1))
                  AOK HP LRX' SLT NTH' PWSL INCs MU56 WM56 SCR') as SCR6.
    pose proof (refile_def_out_zG srep_def srep_inf trep tfp srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp
                  F dT' st m m6 c (pre ++ LA0) LBL HA' errv slot z1 z1 ds1 ds2 hn1 hn1 pv (blk_ivls L (def_blks ds1)) [] (ac_sp F) []
                  AOK V REL' WF' CH' SCR' HP LRX' AEF' SO PAY' CFG' IB1 IB2' IB3' ERR UP UR AUX DIT' SLT NTH' PWSL
                  ltac:(apply incl_appl; exact INCs) (Forall_nil _) LOSP (P_infO_lib.rw_cells_nil17 m (ac_sp F) ltac:(lia))
                  ltac:(cbn; lia) MU56 WM56 MI6 ST6 SREP6 EBLK ZOK SCR6 BAND BLK1) as RF6.
    cbv zeta in RF6. destruct RF6 as (MC6 & _ & PR56 & DI6 & _).
    (* ==== the post ==== *)
    apply evt_done. cbv beta.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc6, m6.
    split; [reflexivity|]. split; [exact FRM6|]. split; [exact RCR|]. split; [exact MC6|]. split; [exact DI6|].
    split; [exact PR56|].
    (* ---- the arm's own blocks [pre]: the call wrote the stream's library blocks and the stack below SPF only ---- *)
    intros a (x & Hx & Rx).
    assert (HxL : In x (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hx).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HxL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    apply MU56. rewrite wa_unsigned by (clear - Rx Q1 Q2 Q3 Q4 AH; lia).
    apply outside_appG.
    - apply outside_blk_ivlsG. intros (b0 & blk0 & Hb0 & Eb0 & R0).
      assert (Hb0L : In blk0 (ac_lb F ++ (pre ++ LA0) ++ LBL))
        by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Eb0).
      destruct (bptr_eq_dec (blk_id x) (blk_id blk0)) as [E|NE].
      + pose proof (nodup_map_inj blk_id _ x blk0 (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) HxL Hb0L E) as <-.
        pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite !map_app in ND.
        apply (nodup_mid_lastO _ _ _ (blk_id x) ND).
        * apply in_or_app. left. apply in_map. exact Hx.
        * apply in_map. eapply bmap_In. exact Eb0.
      + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HxL Hb0L NE). lia.
    - cbn [outside]. split; [clear - Rx Q1 Q2 Q3 Q4 CE; lia| exact I].
  Qed.
End DsethdrSiteProof.
