(* DU NOTE (           ): on DU the proof has NO block-invariant step and NO interim hypothesis: the DU Tr2/LibRepP has no
   dsk_blk invariant, so the plain proof's LibRepP.lux_slot_blk / ZdRdiSymLoU.blk_reset14 (BLK_RESET14) steps are absent and my
   DU Tr2/Sp/PA_refileOG takes no such premise. HYPOTHESES: srep_def_frame, srep_inf_frame, srep_def_map, srep_inf_map,
   trep_frame, trep_fp (11-15 D17b/DP/Sp/PA_refileOG.v:123-133; DU: the same laws) and ZD2 : ZdStmt2DU.zd_lib2DU srep_def trep
   (      's DU contract record; 11-15 D17b/DU/Zd/ZdStmt2DU). rw_cells_nil17 restated (   ): DU P_infO_lib fails in l0p. *)
(*                        (          ,                , claim                             ): the r2 UBSan (DU) twin of my                text
   (md5             ), same module and lemma names (   ), made by                            in          's DU PA_supd conventions:
   the D17b/DU modules (AddrU, DUImg, DU RMalloc*, StdioFiles, RDriver_iface, RMalloc_ifaceP, DU Tr2 vocabulary, DU Tr2/Sp
   twins, DU Tr2/LibRepP), D17b/DU/Sp/USpPres for PSpPres,       's DU ZdStmtDU / ZdStmt2DU; pactx_ok with 6 names (no C1
   conjunct in DU); pconsts_transport with the three DU band facts; PVO = 504. The DP header follows. *)
(*                        (for                , claim                          ;         R3, R7,    ,    ,    ,    ): THE PROOF
   of                                          (         ,         ; its plain twin                   ) at the concrete instance librep := LibRepP.librepP srep_def
   srep_inf trep tfp, hp := LibRepP.hpP, in       's fixed form: the 11-15 Section laws of the representation by name and the
   zlib contract record ZD2 (D17b/DP/Tr2/Sp/ZdStmt2DP.zd_lib2DU) as premises (     the contract stays a premise; no zlib walk).
   ROUTE: the reset step of the 11-15 plain arm 9, D17b/DP/Sp/P_dprimeO_r.v l.182-216, with the call's sp = SPF and the return
   address a parameter: the K_DEF slot by PA_defslotO.def_slot_lowO; deflateReset by ZD2's zd2_reset; the model facts
   ZArmsDef2.def_blks_of_bk / reset_bk, A_deffU.reset_any_gzhead / dho_reset_m, LibRepP.lux_slot_blk, ZdRdiSymLoU.blk_reset14;
   the scratch layer by arm 9's scratch_strm9 (11-15 D17b/DP/Sp/P_dprimeO_slot.v:81, restated below); the re-file at the OLD n
   by PA_refileOG.refile_def_out0G (Tr2/Sp ports:       's pieces                 /                , this seat).
   HYPOTHESES (11-15 sources): srep_def_frame, srep_inf_frame, srep_def_map, srep_inf_map, trep_frame, trep_fp
   (D17b/DP/Sp/P_dprimeO_r.v Section, = D17b/DP/Sp/PA_refileOG.v:123-133); ZD2 (D17b/DP/Sp/P_dprimeO_r.v Section, ZD2;
   D17b/DP/Zd/ZdStmt2DP.zd_lib2DU). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_defslotO PA_refileOG.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* the plain-root image-free theme file, as the DU statement imports it *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import deflateReset_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** RULING            's D17b/DU/Tr2/Sp/P_infO_lib.v [rw_cells_nil17] (11-15 D17b/DP/Sp/P_infO_lib.v), same statement and
    proof: that DU module does not build in       round l0p *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Section DresetSiteProof.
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
  Hypothesis ZD2 : zd_lib2DU srep_def trep.
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  (** arm 9's [scratch_strm9] (11-15 D17b/DP/Sp/P_dprimeO_slot.v:81, same statement and proof over the Tr2 ports): the scratch
      layer rides a library call that writes inside the slot's own footprint and the stack below SPF *)
  Lemma scratch_strm9 : forall F (d : DS) st m m' c LA LBL HA slot z ds hn pv (W : list (Z * Z)),
    pactx_ok F -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    incl W (strm_ivls (bmap (d_blocks d) LBL) pv ds) ->
    munch (W ++ [(ac_lo F, ac_sp F)]) m m' -> wmono psegs m m' ->
    scratch_ok m d LA -> scratch_ok m' d LA.
  Proof using Type.
    intros F d st m m' c LA LBL HA slot z ds hn pv W AOK HP LRX SLT NTH PWSL INC MU WM SCR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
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

  (** THE SITE at the instance *)
  Theorem deflateReset_siteO_r2_proof : deflateReset_siteO_r2_stmt (librepP srep_def srep_inf trep tfp) hpP.
  Proof.
    unfold deflateReset_siteO_r2_stmt.
    intros F d st m c slot z ds hnv x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FR fc AOK MC DI SLT NTH RA2 FRM.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [HA LRX] & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    assert (SPR : 0 <= ac_sp F < 2^64) by (unfold P_TR_FRAME in AAB; unfold ARM_STACK_P in ALO; lia).
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL : nthN slot (pws c) 0 = pv) by reflexivity.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NTHn : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
      by (rewrite <- nthN_nth; exact NTH).
    destruct (PA_defslotO.def_slot_lowO srep_def srep_inf trep tfp F d st m c LA LBL HA slot z ds hnv pv HP LRX SLT NTH PWSL)
      as (SREP & (sblk & INpay & INsblk & EPV & SBSZ & SB1 & SB2 & SB4 & SB5) & SIV).
    set (L := bmap (d_blocks d) LBL) in *.
    assert (ZDPRE : zd_pre m (ac_lo F) (wz (ac_sp F)) x1 fc).
    { unfold zd_pre, wz. rewrite (unsigned_lit (ac_sp F)) by lia.
      split; [exact MEMI|]. split; [exact ST|]. split; [unfold ZD_STACK_U, ARM_STACK_P in *; lia|].
      split; [exact A16|]. split; [exact RA2| exact FRM]. }
    assert (SAP : stk_apart L pv ds (ac_lo F) (wz (ac_sp F))).
    { unfold stk_apart, wz. rewrite (unsigned_lit (ac_sp F)) by lia.
      eapply Forall_impl; [| exact SIV]. intros [l h] (H1 & H2 & _). cbn [fst snd] in *. right. clear -H2 CE. lia. }
    assert (PVI : pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) by (clear -EPV SBSZ SB5; lia).
    unfold dreset_postO.
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
    eapply evt_cut.
    { eapply (zd2_reset _ _ ZD2 L HA m FR fc _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _ (ac_lo F) pv z ds);
        [ exact SREP | exact ZDPRE | exact SAP | exact UR | exact CE | exact PVI ]. }
    intros ms6 PO6. rewrite ER in PO6. cbv beta iota in PO6.
    destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR
                     & MU56 & WM56 & MI6 & ST6 & SREP6).
    unfold wz in MU56, ST6. rewrite unsigned_lit in MU56, ST6 by lia.
    (* ---- the reset's model facts; the re-file at the OLD n (the gzhead kept or cleared) ---- *)
    assert (EBLK : def_blks dsr = def_blks ds) by exact (ZArmsDef2.def_blks_of_bk _ _ (ZArmsDef2.reset_bk true ds (mkZCall [] 0 z) dsr zr ER)).
    assert (GZH : ds_gzhead dsr = ds_gzhead ds \/ ds_gzhead dsr = 0) by exact (A_deffU.reset_any_gzhead true _ _ _ _ ER).
    assert (HOK : ZtInvU.def_hdr_ok (d_t d) hnv ds -> ZtInvU.def_hdr_ok (d_t d) hnv dsr).
    { intros D. pose proof (A_deffU.dho_reset_m _ _ ds (mkZCall [] 0 z) D) as X. rewrite ER in X. cbn [fst snd] in X. exact X. }
    (* DU: no block-invariant step (DU Tr2/LibRepP has no dsk_blk invariant; DU PA_refileOG takes no such premise) *)
    pose proof (scratch_strm9 F d st m m6 c LA LBL HA slot z ds hnv pv (strm_ivls L pv ds)
                  AOK HP LRX SLT NTH PWSL (incl_refl _) MU56 WM56 SCR) as SCR6.
    assert (LOSP : ac_lo F <= ac_sp F) by (unfold ARM_STACK_P in *; lia).
    pose proof (PA_refileOG.refile_def_out0G srep_def srep_inf trep tfp srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp
                  F d st m m6 c LA LBL HA errv slot z (zr_strm zr) ds dsr hnv pv (strm_ivls L pv ds) [] (ac_sp F) []
                  AOK V REL WF CH SCR HP LRX ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX DI SLT NTH PWSL
                  ltac:(apply incl_appl; apply incl_refl) (Forall_nil _) LOSP (rw_cells_nil17 m (ac_sp F) ltac:(lia))
                  ltac:(cbn; lia) MU56 WM56 MI6 ST6 SREP6 EBLK GZH HOK SCR6 BAND) as RF6.
    cbv zeta in RF6. destruct RF6 as (MC6 & _ & PR56 & DI6 & _).
    apply evt_done.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc6, m6.
    split; [reflexivity|]. split; [exact FRM6|]. split; [exact RCR|].
    split; [unfold def_slot_set; exact MC6|]. split; [unfold def_slot_set; exact DI6| exact PR56].
  Qed.
End DresetSiteProof.
