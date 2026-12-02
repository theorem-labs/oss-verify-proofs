(*                               (                              ; the split agreed with           and                 ;
              /     ):                          = the UBSan twin of          's                          (        ; itself
   the 11-15 w2 D17b/DP/Sp/A_ihdrO.v, plain tactics, over the r2 vocabulary; 11-15 has no UBSan text). ONLY its imports
   moved to the DU vocabulary (D17b/DP AddrP, DPImg, RMalloc*, StdioFiles, RDriver_iface -> D17b/DU; D17b/DP/Tr2 PSpFrame,
   ArmStmtP, LibRepP -> D17b/DU/Tr2; D17b/DP/Tr2/Sp ZtRepP, ZtLawsP, ZtLawsPfP, ZtRepLawsP, A_ihdrO_stmt -> D17b/DU/Tr2/Sp
   ZtRepU (      ), ZtLawsU (             ), ZtLawsPfU, ZtRepLawsU (mine), A_ihdrO_stmt, also in the qualified names);
   statements, proofs and names unchanged. Gives ib_put_site_ok (IBPUT) and set_ihdr_site_ok (SETIHDR) for
   du/igethdr_siteO_r2. Tool                      Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_ihdrO. *)
(*                          , a trial text in my tree F/trial/th8 (o15): THE PROOFS OF ARM 18's TWO TABLE SITES on the
   ORIGINAL (no-patch) plain image, the statements of my A_ihdrO_stmt r0 (        ;         YES       ):
   - ib_put_site_ok : ib_put_site_stmtO. The law: ZtLawsPfU.trep_ibuf_put_ok (TREP_IBUF_PUT); the model invariants:
     LibRepP.ztinv_ibuf_put; the footprint only shrinks (the new view clears no buffer: ZtRepU.view_ranges is empty,
     ZtLawsPfU.flat_views_update_subl).
   - set_ihdr_site_ok : set_ihdr_site_stmtO. The law: ZtLawsPfU.trep_set_ihdr_ok (TREP_SET_IHDR) with its frame from
     ZtRepLawsU.trep_fp_ok; the model invariants: LibRepP.ztinv_set_ihdr; the statics' first 40 bytes and every slot
     ride across the 48-byte write (the slots lie in heap blocks: LibRepP.rheap_not_statics).
   Over o15's LibRepP (           Orig r2: librepPx carries DEF_BLK, unchanged here: d_h does not move).
   The two srep frame laws are Section hypotheses, as in the O tops that cite these sites. r0. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZtLawsU ZtLawsPfU ZtRepLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require A_ihdrO_stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section IhdrSitesOPf.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  #[local] Abbreviation LIBPX := (librepPx srep_def srep_inf ZtRepU.trep ZtRepU.tfp).

  (** a slot's footprint lies in the library's domain (P_infpushO.slot_fp_domP, restated) *)
  Lemma slot_fp_domIH : forall m (d : DS) ps LA LBL HA j a,
    LIBPX m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.

  (** THE VIEW SITE *)
  Theorem ib_put_site_ok : A_ihdrO_stmt.ib_put_site_stmtO srep_def srep_inf.
  Proof.
    intros m d ps LA LBL HA hid b LX Hin Hnot Hihdr NODEF E1 E2 E3.
    pose proof LX as (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB).
    set (t' := zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) hid b)).
    assert (TR' : ZtRepU.trep m t' LA HA).
    { apply (ZtLawsPfU.trep_ibuf_put_ok m (d_t d) LA HA hid b TR Hihdr).
      cbv zeta. rewrite E1, E2, E3.
      split; [intros l X; exact X|]. split; [intros l X; exact X|]. split; [intros l X; exact X|].
      split; [intros X; exact X|]. split; [intros X; exact X| intros X; exact X]. }
    assert (V0 : ZtRepU.view_ranges HA t' (hid, b) = []).
    { unfold ZtRepU.view_ranges. change (zt_heads t') with (zt_heads (d_t d)).
      rewrite (ZtLawsPfU.cleared_none _ _ (fun N => eq_trans E1 N)), (ZtLawsPfU.cleared_none _ _ (fun N => eq_trans E2 N)),
              (ZtLawsPfU.cleared_none _ _ (fun N => eq_trans E3 N)).
      reflexivity. }
    assert (TF : forall a, ZtRepU.tfp t' LA HA a -> ZtRepU.tfp (d_t d) LA HA a).
    { intros a [Ha|(r & Hr & Ra)]; [left; exact Ha| right; exists r; split; [| exact Ra]].
      eapply ZtLawsPfU.subl_incl; [| exact Hr]. unfold ZtRepU.trep_ranges.
      change (zt_ibufs t') with (ib_update (zt_ibufs (d_t d)) hid b). change (zt_heads t') with (zt_heads (d_t d)).
      apply ZtLawsPfU.subl_app; [apply ZtLawsPfU.subl_refl|]. apply ZtLawsPfU.subl_app; [| apply ZtLawsPfU.subl_refl].
      exact (ZtLawsPfU.flat_views_update_subl HA (d_t d) t' hid b (zt_ibufs (d_t d)) eq_refl V0). }
    pose proof (ztinv_ibuf_put d hid b ZI Hin NODEF) as ZI'.
    unfold librepPx. cbn [d_t d_h d_blocks sd_t].
    split; [exact ST|]. split; [split; [exact TR'| exact SL]|]. split; [exact LR|]. split; [exact PM|].
    split; [intros i a Hi HLi Hs Ht; exact (AP i a Hi HLi Hs (TF a Ht))|].
    split; [exact HL| split; [exact H16| split; [exact P16| split; [exact DW| split; [exact ZI'| split; [| exact DB]]]]]].
    intros i a bs Hi HBi Hs Ht. exact (BT i a bs Hi HBi Hs (TF a Ht)).
  Qed.

  (** THE IHDR SITE *)
  Theorem set_ihdr_site_ok : A_ihdrO_stmt.set_ihdr_site_stmtO srep_def srep_inf.
  Proof.
    intros st m m' d ps LB LA LBL HA hid LX HP Hnz Hib IHR MU WM.
    pose proof LX as (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB).
    pose proof ATOP_hi as AH.
    assert (HEAP : forall b a, In b (LB ++ LA ++ LBL) -> blk_addr b <= a < blk_addr b + blk_size b -> m' (wa a) = m (wa a)).
    { intros b a Hb Ra. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      pose proof (rheap_not_statics st _ m b a HP Hb Ra) as NS.
      apply MU. rewrite wa_unsigned by (clear - Ra R1 R4 AH; lia). cbn. split; [| exact I]. clear - NS. lia. }
    assert (IAP : ZtLawsU.ihdr_apart LA).
    { intros a (bq & Hbq & Rbq) Hi. apply lib_arena_sub in Hbq.
      apply (rheap_not_statics st _ m bq a HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hbq) Rbq).
      unfold ihdr_range, PDSL_STATICS in *. clear - Hi. lia. }
    assert (HH : In hid (map fst (zt_heads (d_t d)))).
    { pose proof ZI as (_ & IB & _). apply in_map_iff in Hib. destruct Hib as ([i bi] & Ei & Hi). cbn [fst] in Ei. subst i.
      exact (IB hid bi Hi). }
    assert (AGT : forall a, ZtRepU.tfp (d_t d) LA HA a -> ~ ihdr_range a -> m' (wa a) = m (wa a)).
    { intros a Ha NI. destruct (ZtRepLawsU.trep_fp_ok _ _ _ _ _ TR Ha) as [IH|(b0 & Hb0 & R0)]; [contradiction|].
      apply (HEAP b0 a); [apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hb0| exact R0]. }
    pose proof (ZtLawsPfU.trep_set_ihdr_ok m m' (d_t d) LA HA hid TR IAP HH IHR AGT) as TR'.
    pose proof (ztinv_set_ihdr d hid ZI (fun _ => Hib)) as ZI'.
    unfold librepPx. cbn [d_t d_h d_blocks sd_t].
    split.
    { destruct ST as [(cs & Hsz & RW) FA]. split.
      - exists cs. split; [exact Hsz|]. eapply rw_cells_transport; [exact RW| exact MU| exact WM|]. rewrite Hsz. cbn. unfold PDSL_STATICS. lia.
      - unfold fa_ready1 in *. eapply rw_cells_transport; [exact FA| exact MU| exact WM|]. cbn. unfold PDSL_STATICS. lia. }
    split; [split; [exact TR'|]|].
    { intros i Hi. eapply (slot_rep_frame srep_def srep_inf srep_def_frame srep_inf_frame); [exact (SL i Hi)|].
      intros a Ha. destruct (slot_fp_domIH m d ps LA LBL HA i a LX Hi Ha) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
      - apply (HEAP b0 a); [apply in_or_app; right; apply in_or_app; right; exact Hb0| exact R0].
      - apply (HEAP b0 a); [apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hb0| clear - R0; lia]. }
    split; [exact LR|]. split; [exact PM|]. split; [exact AP|].
    split; [exact HL| split; [exact H16| split; [exact P16| split; [exact DW| split; [exact ZI'| split; [exact BT| exact DB]]]]]].
  Qed.
End IhdrSitesOPf.
