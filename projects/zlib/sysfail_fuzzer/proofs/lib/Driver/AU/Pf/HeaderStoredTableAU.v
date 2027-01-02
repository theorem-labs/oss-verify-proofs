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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateTableFrameA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Notation ARENA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA.
#[local] Notation AHEAP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP.
#[local] Notation AIface := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.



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
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA t LA HA a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA t1 LA HA a.
  Proof.
    intros t t1 LA HA hid g a EH EI EL [Ha|(r & Hr & Ra)]; [left; exact Ha| right; exists r; split; [| exact Ra]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trep_rangesA in *. rewrite EH, EI in Hr.
    apply in_app_or in Hr as [Hr|Hr]; [apply in_or_app; left; exact Hr|]. apply in_or_app; right.
    apply in_app_or in Hr as [Hr|Hr]; [| apply in_or_app; right; exact Hr]. apply in_or_app; left.
    apply in_flat_map in Hr as (e & He & Hre).
    assert (VE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.view_rangesA HA t e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.view_rangesA HA t1 e)
      by (destruct e as [id0 b0]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.view_rangesA; rewrite EH; reflexivity).
    rewrite VE in Hre.
    destruct (in_ib_updateR _ _ _ _ He) as [He'| ->].
    - apply in_flat_map. exists e. split; [exact He'| exact Hre].
    - exfalso. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.view_rangesA in Hre. rewrite EL in Hre.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_extra OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_name OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_comm] in Hre.
      destruct (gzh_extra g), (gzh_name g), (gzh_comment g); cbn in Hre; destruct Hre.
  Qed.

  

  Lemma trep_set_ihdrR : forall m1 m2 t (LA : list ablk3) HA hid,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA m1 t LA HA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.ihdr_repA m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr t hid) HA ->
    (forall x, 0 <= x < 2^64 -> (exists b, In b (ARENA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) ->
       m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr t hid) LA HA.
  Proof.
    intros m1 m2 t LA HA hid (IH & WR & HR & ND & VP & RA & IB & VR & NDV) IH' AG.
    split; [exact IH'|].
    split; [| split; [| split; [exact ND| split; [exact VP| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]].
    - destruct WR as (L4 & b & Eb & Sz & RW). split; [exact L4|]. exists b. split; [exact Eb|]. split; [exact Sz|].
      assert (EW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr t hid) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win t) by reflexivity. assert (EB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.win_bytesA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr t hid) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.win_bytesA t) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.win_bytesA; rewrite EW; reflexivity). rewrite EB. eapply rw_cells_keepA; [exact RW|]. intros x Hx0 Hx.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.zbytesA_size, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.win_bytesA_length,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.zof_ntonatA in Hx.
      apply AG; [exact Hx0|]. exists b. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.sc_win_lib_arenaA LA b Eb L4)| change (ArmStmtSAU.ab3_addr b<=x<ArmStmtSAU.ab3_addr b+ArmStmtSAU.ab3_size b);lia].
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) HR e He) as HE.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.head_repA_frame m1 m2 LA HA e HE).
      intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.head_rangeA_arena m1 LA HA e r x HE Hr Hx).
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) VR e He) as VE.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.view_repA m2 LA HA t e).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.view_repA_frame m1 m2 LA HA t e VE).
      intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.view_rangeA_arena m1 LA HA t e r x VE Hr Hx).
  Qed.

   
  Lemma ztinvA_set_ihdrR : forall (d : DS) hid, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d ->
    In hid (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv (sd_t d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_ihdr (d_t d) hid)).
  Proof.
    intros d hid (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13) Hib.
    exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj (fun _ => Hib) (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11 (conj Z12 Z13)))))))))))).
  Qed.

   
  Lemma heap_not_ihdrR : forall (AI : AIface) L RNG st LH m (b : ablk3) x,
    AHEAP AI L RNG st LH m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b) LH ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b ->
    ~ ihdr_rangeA x /\ ~ ihdr_rangeA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x).
  Proof.
    intros AI L RNG st LH m b x HP Hb R.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LH m _ HP Hb) as (B1 & B2 & B3).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock in B1, B2, B3. cbn in B1, B2, B3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size in R.
    pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ihdr_rangeA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [lia|]. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma munch_ihdr_keepR : forall (m1 m2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (P : Z -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr + 48)] m1 m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m1 m2 ->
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
    exists b x, In b (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b
                /\ (a = x \/ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x).
  Proof.
    intros sd si gd gi gr m bl LBL HA LA pv e a (K & HP & R) Hs. unfold slot_fpA in Hs.
    assert (BL : forall b blk x, bmapA bl LBL b = Some blk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size blk ->
                 exists b0 x0, In b0 (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b0 <= x0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b0 /\ x = x0).
    { intros b blk x Eb Rb. exists blk, x. split; [apply in_or_app; right; eapply bmapA_In; exact Eb| split; [exact Rb| reflexivity]]. }
    assert (AR : forall x, (exists blk, In blk (ARENA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size blk) ->
                 exists b0 x0, In b0 (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b0 <= x0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b0 /\ x = x0).
    { intros x (blk & Hb & Rb). exists blk, x. split; [apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateTableFrameA.lib_arenaA_subR; exact Hb| split; [exact Rb| reflexivity]]. }
    assert (SH : forall (Q : Z -> Prop), (forall x, Q x -> exists b0 x0, In b0 (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b0 <= x0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b0 /\ x = x0) ->
                 with_shadowA Q a ->
                 exists b x, In b (LA ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b
                             /\ (a = x \/ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x)).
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

End IhdrpA.
