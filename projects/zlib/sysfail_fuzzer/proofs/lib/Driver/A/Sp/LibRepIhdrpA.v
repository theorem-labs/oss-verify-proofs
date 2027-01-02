(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SrepMonoA LibLawsSlotOpenA LibLawsGlueA LibRepRefileA A_hsiteSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Notation ARENA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA.
#[local] Notation AHEAP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP.
#[local] Notation AIface := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.



Section IhdrpA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Lemma ib_update_has_keyR : forall l id b, In id (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_update l id b)).
  Proof.
    induction l as [|[i x] r IH]; intros id b; cbn; [left; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn; [left; exact E| right; apply IH].
  Qed.
  Lemma ib_lookup_update_sameR : forall l id b,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_update l id b) id = b.
  Proof.
    induction l as [|[i x] r IH]; intros id b; cbn; [rewrite Z.eqb_refl; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn.
    - rewrite E, Z.eqb_refl. reflexivity.
    - replace (i =? id) with false by (symmetry; apply Z.eqb_neq; exact NE). apply IH.
  Qed.
  Lemma hd_lookup_inR : forall l id, In id (map fst l) -> In (id, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup l id) l.
  Proof.
    induction l as [|[i x] r IH]; intros id Hin; cbn in Hin |- *; [destruct Hin|].
    destruct (Z.eqb_spec i id) as [E|NE]; [left; subst; reflexivity|].
    right. apply IH. destruct Hin as [E|H]; [contradiction| exact H].
  Qed.
  Lemma hd_update_has_keyR : forall l id h, In id (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_update l id h)).
  Proof.
    induction l as [|[i x] r IH]; intros id h; cbn; [left; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn; [left; exact E| right; apply IH].
  Qed.
  Lemma hd_lookup_update_sameR : forall l id h,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_update l id h) id = h.
  Proof.
    induction l as [|[i x] r IH]; intros id h; cbn; [rewrite Z.eqb_refl; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|NE]; cbn.
    - rewrite E, Z.eqb_refl. reflexivity.
    - replace (i =? id) with false by (symmetry; apply Z.eqb_neq; exact NE). apply IH.
  Qed.
  Lemma in_ib_updateR : forall l id b e, In e (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_update l id b) -> In e l \/ e = (id, b).
  Proof.
    induction l as [|[i x] r IH]; intros id b e H; cbn in H.
    - destruct H as [<-|[]]. right. reflexivity.
    - destruct (i =? id) eqn:E; cbn in H.
      + apply Z.eqb_eq in E. subst i. destruct H as [<-|H]; [right; reflexivity| left; right; exact H].
      + destruct H as [<-|H]; [left; left; reflexivity|].
        destruct (IH id b e H) as [H'|H']; [left; right; exact H'| right; exact H'].
  Qed.

   
  Lemma tfp_final_t1R : forall (t t1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) LA HA hid g a,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t
      = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_update (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t1) hid
          {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra := gzh_extra g; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name := gzh_name g;
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm := gzh_comment g |} ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t1) hid = g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA t LA HA a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA t1 LA HA a.
  Proof.
    intros t t1 LA HA hid g a EH EI EL [Ha|(r & Hr & Ra)]; [left; exact Ha| right; exists r; split; [| exact Ra]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trep_rangesA in *. rewrite EH, EI in Hr.
    apply in_app_or in Hr as [Hr|Hr]; [apply in_or_app; left; exact Hr|]. apply in_or_app; right.
    apply in_app_or in Hr as [Hr|Hr]; [| apply in_or_app; right; exact Hr]. apply in_or_app; left.
    apply in_flat_map in Hr as (e & He & Hre).
    assert (VE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.view_rangesA HA t e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.view_rangesA HA t1 e)
      by (destruct e as [id0 b0]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.view_rangesA; rewrite EH; reflexivity).
    rewrite VE in Hre.
    destruct (in_ib_updateR _ _ _ _ He) as [He'| ->].
    - apply in_flat_map. exists e. split; [exact He'| exact Hre].
    - exfalso. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.view_rangesA in Hre. rewrite EL in Hre.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm] in Hre.
      destruct (gzh_extra g), (gzh_name g), (gzh_comment g); cbn in Hre; destruct Hre.
  Qed.

  

  Lemma trep_set_ihdrR : forall m1 m2 t (LA : list ablk3) HA hid,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA m1 t LA HA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.ihdr_repA m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr t hid) HA ->
    (forall x, 0 <= x < 2^64 -> (exists b, In b (ARENA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) ->
       m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr t hid) LA HA.
  Proof.
    intros m1 m2 t LA HA hid (IH & WR & HR & ND & VP & RA & IB & VR & NDV) IH' AG.
    split; [exact IH'|].
    split; [| split; [| split; [exact ND| split; [exact VP| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]].
    - destruct WR as (L4 & b & Eb & Sz & RW). split; [exact L4|]. exists b. split; [exact Eb|]. split; [exact Sz|].
      assert (EW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr t hid) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win t) by reflexivity. assert (EB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.win_bytesA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr t hid) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.win_bytesA t) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.win_bytesA; rewrite EW; reflexivity). rewrite EB. eapply rw_cells_keepA; [exact RW|]. intros x Hx0 Hx.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.zbytesA_size, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.win_bytesA_length,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.zof_ntonatA in Hx.
      apply AG; [exact Hx0|]. exists b. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.sc_win_lib_arenaA LA b Eb L4)| lia].
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) HR e He) as HE.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.head_repA_frame m1 m2 LA HA e HE).
      intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.head_rangeA_arena m1 LA HA e r x HE Hr Hx).
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) VR e He) as VE.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.view_repA m2 LA HA t e).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.view_repA_frame m1 m2 LA HA t e VE).
      intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.view_rangeA_arena m1 LA HA t e r x VE Hr Hx).
  Qed.

   
  Lemma ztinvA_set_ihdrR : forall (d : DS) hid, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d ->
    In hid (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv (sd_t d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d) hid)).
  Proof.
    intros d hid (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13) Hib.
    exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj (fun _ => Hib) (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11 (conj Z12 Z13)))))))))))).
  Qed.

   
  Lemma heap_not_ihdrR : forall (AI : AIface) L RNG st LH m (b : ablk3) x,
    AHEAP AI L RNG st LH m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock b) LH ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b ->
    ~ ihdr_rangeA x /\ ~ ihdr_rangeA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of x).
  Proof.
    intros AI L RNG st LH m b x HP Hb R.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LH m _ HP Hb) as (B1 & B2 & B3).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock in B1, B2, B3. cbn in B1, B2, B3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size in R.
    pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ihdr_rangeA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in *.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [lia|]. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma munch_ihdr_keepR : forall (m1 m2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem) (P : Z -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_ihdr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_ihdr + 48)] m1 m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m1 m2 ->
    (forall a, P a -> ~ ihdr_rangeA a) -> keepsA m1 m2 P.
  Proof.
    intros m1 m2 P MU WM NI a Ha0 Ha. split.
    - apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by exact Ha0.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [| exact I].
      pose proof (NI a Ha) as N. unfold ihdr_rangeA in N. exact N.
    - exact (WM _).
  Qed.

   
  Lemma slot_fp_heapR : forall sd si gd gi gr m (bl : list (N * (aptrA * Z))) LBL HA LA pv e a,
    slot_repA sd si gd gi gr m (bmapA bl LBL) HA LA pv e -> slot_fpA (bmapA bl LBL) pv e a ->
    exists b x, In b (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b
                /\ (a = x \/ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of x).
  Proof.
    intros sd si gd gi gr m bl LBL HA LA pv e a (K & HP & R) Hs. unfold slot_fpA in Hs.
    assert (BL : forall b blk x, bmapA bl LBL b = Some blk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk ->
                 exists b0 x0, In b0 (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b0 <= x0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b0 /\ x = x0).
    { intros b blk x Eb Rb. exists blk, x. split; [apply in_or_app; right; eapply bmapA_In; exact Eb| split; [exact Rb| reflexivity]]. }
    assert (AR : forall x, (exists blk, In blk (ARENA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size blk) ->
                 exists b0 x0, In b0 (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b0 <= x0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b0 /\ x = x0).
    { intros x (blk & Hb & Rb). exists blk, x. split; [apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepRefileA.lib_arenaA_subR; exact Hb| split; [exact Rb| reflexivity]]. }
    assert (SH : forall (Q : Z -> Prop), (forall x, Q x -> exists b0 x0, In b0 (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b0 <= x0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b0 /\ x = x0) ->
                 with_shadowA Q a ->
                 exists b x, In b (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b
                             /\ (a = x \/ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of x)).
    { intros Q QH [Ha|(a' & Ha' & ->)].
      - destruct (QH a Ha) as (b0 & x0 & Hb0 & R0 & ->). exists b0, x0. auto.
      - destruct (QH a' Ha') as (b0 & x0 & Hb0 & R0 & ->). exists b0, x0. auto. }
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try contradiction.
    - destruct R as (_ & _ & IA). destruct (AR a (in_lib_arenaA_bytes _ _ _ a IA Hs)) as (b0 & x0 & Hb0 & R0 & ->).
      exists b0, x0. auto.
    - destruct R as (_ & _ & IA). destruct (AR a (in_lib_arenaA_bytes _ _ _ a IA Hs)) as (b0 & x0 & Hb0 & R0 & ->).
      exists b0, x0. auto.
    - destruct R as [IA _]. revert Hs. apply SH. intros x [Hx|(b & blk & Hb & Eb & Rb)].
      + exact (AR x (in_lib_arenaA_strm _ _ x IA Hx)).
      + exact (BL b blk x Eb Rb).
    - destruct R as [IA _]. revert Hs. apply SH. intros x [Hx|(b & blk & Hb & Eb & Rb)].
      + exact (AR x (in_lib_arenaA_strm _ _ x IA Hx)).
      + exact (BL b blk x Eb Rb).
    - revert Hs. apply SH. intros x (b & blk & Hb & Eb & Rb). exact (BL b blk x Eb Rb).
  Qed.

   
  Lemma hdr_ptrsR : forall m LA HA id g s pe pn pc,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.head_repA m LA HA (id, g) -> HA id = Some s ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.hdr_cellsA m s g pe pn pc ->
    0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.obuf_ptrA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.hkeyA id 1) (gzh_extra g) pe
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.obuf_ptrA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.hkeyA id 2) (gzh_name g) pn
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.obuf_ptrA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.hkeyA id 3) (gzh_comment g) pc.
  Proof.
    intros m LA HA id g s pe pn pc (_ & (s' & HAs & _ & GC) & OE & ON & OC) HAid HC PER PNR PCR.
    rewrite HAid in HAs. injection HAs as <-.
    destruct GC as (_ & _ & _ & ex & nm & cm & PE & PN & PC & _ & _ & _ & _ & CX & _ & _ & CN & _ & CC & _).
    destruct HC as (_ & _ & _ & _ & HX & _ & _ & HN & _ & HCm & _).
    assert (EQ : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> Z_to_bv 64 x = Z_to_bv 64 y -> x = y).
    { intros x y Hx Hy E. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit x Hx),
        <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit y Hy), E. reflexivity. }
    assert (RG : forall key o p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.obuf_ptrA HA key o p ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.obuf_cellsA m LA HA key o -> 0 <= p < 2^64).
    { intros key [l|] p P C; cbn in P, C; [| subst p; lia].
      destruct C as (q & Hq & _ & _ & Q0 & Q1 & _). rewrite P in Hq. injection Hq as <-. pose proof (Nat2Z.is_nonneg (length l)). lia. }
    pose proof (EQ _ _ (RG _ _ _ PE OE) PER (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.rw_cells_C8_eqHA _ _ _ _ CX HX)) as ->.
    pose proof (EQ _ _ (RG _ _ _ PN ON) PNR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.rw_cells_C8_eqHA _ _ _ _ CN HN)) as ->.
    pose proof (EQ _ _ (RG _ _ _ PC OC) PCR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.rw_cells_C8_eqHA _ _ _ _ CC HCm)) as ->.
    exact (conj PE (conj PN PC)).
  Qed.

  Theorem IHDRP_TA_ok : forall srep_defA srep_infA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface),
    rep_lawsA srep_defA srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA
      gz_defrepA gz_infrepA gz_rhinvA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SrepMonoA.SREP_DEF_MONO_A srep_defA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SrepMonoA.SREP_INF_MONO_A srep_infA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotOpenA.IHDRP_TA
      (librepA srep_defA srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA
         gz_defrepA gz_infrepA gz_rhinvA)
      AI srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA.
  Proof.
    intros sd si gd gi gr AI RL SDMP SIMP.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    intros m d ps LA LBL i z st (HA & LX) Hi Hz HH.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in Hz.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    destruct (SL (N.to_nat i) Hi') as (Ki & HPi & Ri). rewrite Hz in Ri, HPi. destruct Ri as [IAi SRi].
    assert (HSi : (exists z0 ds0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_def z0 ds0))
                  \/ (exists z0 st0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_inf z0 st0)))
      by (right; exists z, st; exact Hz).
    assert (EO : obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)) = inf_blksA st) by (rewrite Hz; reflexivity).
    exists HA. split; [rewrite nthN_nth; exact SRi|]. split; [exact TR|].
    intros pre m' d' LBL' z' st' F nb NL HA' NEW hs pe pn pcm g hid t1
           HB Eh Ew Eib Eih Ehd HF Eb EL Hnb ND ND' PM' ZI' MO TRm SR' TF1 NWF AG APN HIDP HAH TR1 HC PER PNR PCR MXE MXN MXC.
    destruct HB as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    assert (EH1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t1
                  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_update (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d)) hid g)
      by reflexivity.
    assert (EI1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d))
      by reflexivity.
    assert (HIN : In hid (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d'))))
      by (rewrite Ehd, EH1; apply hd_update_has_keyR).
    assert (HLK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d')) hid = g)
      by (rewrite Ehd, EH1; apply hd_lookup_update_sameR).
    assert (TFX : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA (d_t d') (pre ++ LA) HA' a ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA (d_t d) LA HA a \/ NEW a).
    { intros a Ta.
      assert (T1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA t1 (pre ++ LA) HA' a).
      { apply (tfp_final_t1R (d_t d') t1 (pre ++ LA) HA' hid g a Ehd); [rewrite Eib, EI1; reflexivity| | exact Ta].
        rewrite EH1. apply hd_lookup_update_sameR. }
      exact (TF1 a T1). }
     
    assert (LX' : librepAx sd si OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA gd gi gr
                    m' d' ps (pre ++ LA) LBL' HA').
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepRefileA.lu_refile_genA_top sd si
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA gd gi gr RL SDMP SIMP
                AI L0 RNG0 S0 LB0 FK0 m m' d d' ps pre LA LBL LBL' HA HA' (N.to_nat i) _ (inf_blksA st) NEW NEW F nb NL
                LX Hi' HSi EO Eh MO TRm TFX (fun a H => conj (proj1 (NWF a H)) (proj1 (proj2 (NWF a H)))) (fun a H => or_intror H)
                HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP AG _ _).
      - unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity| split; [exact HPi| split; [| exact SR']]].
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepRefileA.in_lib_arenaA_appR pre LA _ _ HL IAi).
      - right. do 2 eexists. reflexivity. }
    pose proof (LIB_LAWS_AH_ok sd si OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA gd gi gr RL HA')
      as LLH.
    exists (fun m0 d0 ps0 LA0 LBL0 => LA0 = pre ++ LA /\ LBL0 = LBL'
              /\ librepAx sd si OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA gd gi gr
                   m0 d0 ps0 LA0 LBL0 HA').
    split; [| split; [| split; [| split]]].
    - intros m0 m0' d0 ps0 LA0 LBL0 (E1 & E2 & LX0) KG ARB. split; [exact E1| split; [exact E2|]].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsGlueA.LR_FRAME_lawA_of _ _ LLH m0 m0' d0 ps0 LA0 LBL0 LX0 KG ARB).
    - intros m0 d0 d0' ps0 LA0 LBL0 (E1 & E2 & LX0) EH0 ET0 EB0 EA0. split; [exact E1| split; [exact E2|]].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsGlueA.LR_VM_lawA_of _ _ LLH m0 d0 d0' ps0 LA0 LBL0 LX0 EH0 ET0 EB0 EA0).
    - intros m0 d0 ps0 LA0 LBL0 (_ & _ & LX0). exists HA'. exact LX0.
    - exact (conj eq_refl (conj eq_refl LX')).
    -  
      intros m1 m2 d1 ps1 LA1 LBL1 (E1 & E2 & LXp) Eh1 Et1 Eb1 Ea1 HB1 RW MU WM. subst LA1 LBL1.
      exists HA'.
      destruct HB1 as (L1 & RNG1 & S1 & LB1 & FK1 & HP1).
      pose proof LXp as (ST1 & (TR1' & SL1) & LR1 & PM1 & AP1 & HL1 & H161 & P161 & DW1 & ZI1 & BT1).
      assert (HNI : forall b x, In b ((pre ++ LA) ++ LBL') ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b ->
                    ~ ihdr_rangeA x /\ ~ ihdr_rangeA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of x)).
      { intros b x Hb R. apply (heap_not_ihdrR AI L1 RNG1 S1 _ m1 b x HP1); [| exact R].
        apply in_or_app. left. apply in_map. apply in_or_app. right. exact Hb. }
      assert (KX : forall x, 0 <= x < 2^64 -> ~ ihdr_rangeA x ->
                   m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)).
      { intros x Hx0 NI. apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by exact Hx0.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [| exact I]. unfold ihdr_rangeA in NI. exact NI. }
      assert (HDR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.head_repA m (pre ++ LA) HA' (hid, g)).
      { destruct TR1 as (_ & _ & FH & _). rewrite Forall_forall in FH. apply FH.
        assert (EL1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t1) hid = g)
          by (rewrite EH1; apply hd_lookup_update_sameR).
        rewrite <- EL1. apply hd_lookup_inR. rewrite EH1. apply hd_update_has_keyR. }
      destruct (hdr_ptrsR m (pre ++ LA) HA' hid g hs pe pn pcm HDR HAH HC PER PNR PCR) as (OPE & OPN & OPC).
      assert (HV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.hviewA
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid) hid
                   = {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra := gzh_extra g; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name := gzh_name g;
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm := gzh_comment g |}).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.hviewA.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid))
          with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d1)).
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid))
          with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d1)).
        rewrite Et1, Eib, ib_lookup_update_sameR, HLK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_sync.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm].
        destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity. }
      assert (IHR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.ihdr_repA m2
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid) HA').
      { exists hs, pe, pn, pcm, (gzh_extra_max g), (gzh_name_max g), (gzh_comm_max g),
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0))).
        split.
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.rw_cells_resplitA; [exact RW| | reflexivity| reflexivity].
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_wf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell_wf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes].
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le4. repeat split. }
        split; [cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes]; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le4 _)|].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid)) with hid.
        replace (hid =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota zeta.
        rewrite HV.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d1) hid))
          with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d1)).
        rewrite Et1, HLK.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm].
        split; [exact HIN|]. split; [exact HAH|].
        split; [exact OPE|]. split; [exact OPN|]. split; [exact OPC|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact MXE|]. split; [exact MXN| exact MXC]. }
      assert (AGT : forall x, 0 <= x < 2^64 ->
                    (exists b, In b (ARENA (pre ++ LA)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) ->
                    m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)).
      { intros x Hx0 (b & Hb & Rb). apply KX; [exact Hx0|].
        apply (proj1 (HNI b x ltac:(apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepRefileA.lib_arenaA_subR; exact Hb) Rb)). }
      pose proof (trep_set_ihdrR m1 m2 (d_t d1) (pre ++ LA) HA' hid TR1' IHR AGT) as TR'.
      assert (Hib1 : In hid (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d1))))
        by (rewrite Et1, Eib; apply ib_update_has_keyR).
      pose proof (ztinvA_set_ihdrR d1 hid ZI1 Hib1) as ZI1'.
      unfold librepAx. cbn [d_t d_h d_blocks sd_t].
      split.
      { assert (K : forall Y cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAS m1 Y cs ->
                      (forall a, Y <= a < Y + Z.of_nat (cells_size cs) -> statics_rngA a \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fa_ready + 1)) ->
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAS m2 Y cs).
        { intros Y cs RW0 IN. eapply rw_cells_keepA; [exact RW0|]. intros a Ha0 Ha1. apply KX; [exact Ha0|].
          unfold ihdr_rangeA. destruct (IN a Ha1) as [Hs|Hs]; [unfold statics_rngA in Hs|]; lia. }
        destruct ST1 as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
        split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
          (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
          first [left; unfold statics_rngA; lia| right; lia]. }
      split; [split; [exact TR'|]|].
      { intros j Hj. assert (S1j := SL1 j Hj).
        assert (K1 : keepsA m1 m2 (slot_fpA (bmapA (d_blocks d1) LBL') (nth j ps1 0) (nth j (d_h d1) h_empty))).
        { apply (munch_ihdr_keepR m1 m2 _ MU WM). intros a Ha.
          destruct (slot_fp_heapR sd si gd gi gr m1 (d_blocks d1) LBL' HA' (pre ++ LA) _ _ a S1j Ha) as (b & x & Hb & Rb & [->| ->]).
          - exact (proj1 (HNI b x Hb Rb)).
          - exact (proj2 (HNI b x Hb Rb)). }
        eapply slot_repA_frame; eassumption. }
      split; [exact LR1|]. split; [exact PM1|]. split; [exact AP1|].
      split; [exact HL1| split; [exact H161| split; [exact P161| split; [exact DW1| split; [exact ZI1'| exact BT1]]]]].
  Qed.
End IhdrpA.
