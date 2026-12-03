(*                      (                              , sites/au/igethdr_siteA_r2.TAKEN;                    /        /
         ): the PROOF of the AU site                                     REVISION 2 (mine,         ; supersedes         )
   at the AU instance (RA-1) librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA,
   librepH := LibRepA.librepAH (the same four), hp := LibRepA.hpA.
   Its module: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.igethdr_siteA_r2_proof.
   This file ALSO proves CLOSE_OK for the row AU_A18: the site file's igethdr_close_okA at the instance (           
           its one home; revision 2 added the two premises it needs,                      ).
   Route: the DU twin                                           (           ,         ) over the AU representation: the
   pinned relation opened at its header map and moved from the pre-grant state b to d; the new header filed by
   ZtLawsA.LU_NEW_HEAD_A, PROVED at the instance by DUAU/Tr2/LuNewHeadA.lu_new_headA (mine,                         ,
   79831456) from ZtLawsPfA.trepA_new_head_ok, ZdRepLawsA.srep_defA_ha, ZiRepLawsA.srep_infA_ha; the driver
   view by ZtLawsPfA.trepA_ibuf_put_ok (lx_ibuf_putA below); hd_put the identity (the record's done is 0); the call by
   ZI_GH (Zi/A_ighStmt.inflateGetHeader_stmtA,       the zlib contract stays a premise); the slot re-filed by
                              (            , placed: the 11-15 arm's REFILE_H, here PROVED); closed into MemInvAc at
   librepAH HA'. Small pure lemmas without a built r2 twin are restated under their DU names (          ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ighStmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZtLawsA ZtLawsPfA LibRepFullA LuNewHeadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP A_refileIS A_refileIH RelroLawsA LuSyncA A_ksiteA ShadowKitA A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import igethdr_siteA_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

#[local] Abbreviation SD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA.
#[local] Abbreviation SI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA.
#[local] Abbreviation TR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA.
#[local] Abbreviation TF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
#[local] Abbreviation LIBA := (librepA SD SI TR TF).
#[local] Abbreviation LIBAH := (librepAH SD SI TR TF).
#[local] Abbreviation LXA := (librepAx SD SI TR TF).
Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.

(* ===================================================================== *)
(** ** local lemmas                                                       *)
(* ===================================================================== *)

(** the library relation at a header map reads d only through d_t, d_h, d_blocks (and ztinv, by LibRepAP.ztinvA_ext) *)
Lemma lx_moveA : forall {rc : runConstT} m (b d : DS) ps LA LBL HA,
  LXA m b ps LA LBL HA -> d_t d = d_t b -> d_h d = d_h b -> d_blocks d = d_blocks b -> LXA m d ps LA LBL HA.
Proof.
  intros rc m b d ps LA LBL HA LX ET EH EB. unfold librepAx in *. rewrite ET, EH, EB.
  destruct LX as (ST & TRP & LRL & PRM & SAP & L4 & LH & LP & SWA & ZTI & BAP).
  repeat (split; [assumption|]). split; [apply (LibRepAP.ztinvA_ext b d EH ET ZTI)| exact BAP].
Qed.

(** the driver view of a listed header filed with the header's own buffers (op_inf_header's ib_put right after hd_new),
    at the library relation: the table by ZtLawsPfA.trepA_ibuf_put_ok; the footprint only shrinks (the fresh view adds
    no range: ZtLawsPfA.flat_viewsA_update_subl); ztinv by LuSyncA.ztinvA_ibuf_putS *)
Lemma lx_ibuf_putA : forall {rc : runConstT} m (d : DS) ps LA LBL HA id g0,
  LXA m d ps LA LBL HA -> 0 < id -> zt_ihdr (d_t d) <> id -> In id (map fst (zt_heads (d_t d))) ->
  (forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id) ->
  hd_lookup (zt_heads (d_t d)) id = g0 ->
  LXA m (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id
           {| ib_extra := gzh_extra g0; ib_name := gzh_name g0; ib_comm := gzh_comment g0 |}))) ps LA LBL HA.
Proof.
  intros rc m d ps LA LBL HA id g0 LX Pid ZI Hin ND HL.
  set (b := {| ib_extra := gzh_extra g0; ib_name := gzh_name g0; ib_comm := gzh_comment g0 |}).
  set (t' := zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b)).
  assert (EH : zt_heads t' = zt_heads (d_t d)) by reflexivity.
  assert (V0 : ZtRepA.view_rangesA HA t' (id, b) = []).
  { unfold ZtRepA.view_rangesA. cbv beta iota zeta. change (zt_heads t') with (zt_heads (d_t d)). rewrite HL.
    subst b. cbn [ib_extra ib_name ib_comm].
    destruct (gzh_extra g0), (gzh_name g0), (gzh_comment g0); reflexivity. }
  assert (TSUB : forall x, ZtRepA.tfpA t' LA HA x -> ZtRepA.tfpA (d_t d) LA HA x).
  { intros x [IH|(r & Hr & Rr)]; [left; exact IH| right; exists r; split; [| exact Rr]].
    unfold ZtRepA.trep_rangesA in *.
    change (zt_ibufs t') with (ib_update (zt_ibufs (d_t d)) id b) in Hr. rewrite EH in Hr.
    apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [apply in_or_app; left; exact Hr|].
    apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [| apply in_or_app; right; apply in_or_app; right; exact Hr].
    apply in_or_app; right; apply in_or_app; left.
    exact (ZtLawsPfA.sublA_incl _ _ _ (ZtLawsPfA.flat_viewsA_update_subl HA (d_t d) t' id b (zt_ibufs (d_t d)) EH V0) Hr). }
  unfold librepAx in *. cbn [d_t d_h d_blocks sd_t].
  destruct LX as (ST & (TRP & SL) & LRL & PRM & SAP & L4 & LH & LP & SWA & ZTI & BAP).
  split; [exact ST|].
  split; [split; [| exact SL]|].
  { apply (ZtLawsPfA.trepA_ibuf_put_ok m (d_t d) LA HA id b TRP Pid ZI). cbv zeta. rewrite HL. subst b.
    cbn [ib_extra ib_name ib_comm].
    split; [intros l E; exact E|]. split; [intros l E; exact E|]. split; [intros l E; exact E|].
    split; [intros E; exact E|]. split; [intros E; exact E| intros E; exact E]. }
  split; [exact LRL|]. split; [exact PRM|].
  split; [intros i a Hi Hl Hf Ht; exact (SAP i a Hi Hl Hf (TSUB a Ht))|].
  split; [exact L4|]. split; [exact LH|]. split; [exact LP|]. split; [exact SWA|].
  split; [exact (LuSyncA.ztinvA_ibuf_putS d id b ZTI Hin ND)|].
  intros i a bs Hi Hb Ha Ht. exact (BAP i a bs Hi Hb Ha (TSUB a Ht)).
Qed.

(** the payload arena of a grown arena keeps the new blocks (pay_arenaA drops the last four) *)
Lemma pay_arenaA_preS : forall (pre LA : list ablk3) b, (4 <= length LA)%nat -> In b pre ->
  In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA (pre ++ LA)).
Proof.
  intros pre LA b L4 Hb. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA.
  rewrite length_app. replace (length pre + length LA - 4)%nat with (length pre + (length LA - 4))%nat by lia.
  rewrite firstn_app_2. apply in_or_app. left. exact Hb.
Qed.

(** the new header map: HA plus the new id and its three buffer keys *)
Definition ha_newS (HA : Z -> option Z) (id q pe pn pc : Z) : Z -> option Z :=
  fun k => if k =? id then Some q else if k =? ZtRepA.hkeyA id 1 then Some pe
           else if k =? ZtRepA.hkeyA id 2 then Some pn else if k =? ZtRepA.hkeyA id 3 then Some pc else HA k.
Lemma ha_newS_id : forall HA id q pe pn pc, ha_newS HA id q pe pn pc id = Some q.
Proof. intros. unfold ha_newS. rewrite Z.eqb_refl. reflexivity. Qed.
Lemma ha_newS_k1 : forall HA id q pe pn pc, 0 < id -> ha_newS HA id q pe pn pc (ZtRepA.hkeyA id 1) = Some pe.
Proof.
  intros HA id q pe pn pc P. unfold ha_newS, ZtRepA.hkeyA.
  rewrite (proj2 (Z.eqb_neq (- (4 * id + 1)) id)) by lia. rewrite Z.eqb_refl. reflexivity.
Qed.
Lemma ha_newS_k2 : forall HA id q pe pn pc, 0 < id -> ha_newS HA id q pe pn pc (ZtRepA.hkeyA id 2) = Some pn.
Proof.
  intros HA id q pe pn pc P. unfold ha_newS, ZtRepA.hkeyA.
  rewrite (proj2 (Z.eqb_neq (- (4 * id + 2)) id)) by lia.
  rewrite (proj2 (Z.eqb_neq (- (4 * id + 2)) (- (4 * id + 1)))) by lia. rewrite Z.eqb_refl. reflexivity.
Qed.
Lemma ha_newS_k3 : forall HA id q pe pn pc, 0 < id -> ha_newS HA id q pe pn pc (ZtRepA.hkeyA id 3) = Some pc.
Proof.
  intros HA id q pe pn pc P. unfold ha_newS, ZtRepA.hkeyA.
  rewrite (proj2 (Z.eqb_neq (- (4 * id + 3)) id)) by lia.
  rewrite (proj2 (Z.eqb_neq (- (4 * id + 3)) (- (4 * id + 1)))) by lia.
  rewrite (proj2 (Z.eqb_neq (- (4 * id + 3)) (- (4 * id + 2)))) by lia. rewrite Z.eqb_refl. reflexivity.
Qed.
Lemma ha_newS_other : forall HA id q pe pn pc k, k <> id -> k <> ZtRepA.hkeyA id 1 -> k <> ZtRepA.hkeyA id 2 ->
  k <> ZtRepA.hkeyA id 3 -> ha_newS HA id q pe pn pc k = HA k.
Proof.
  intros HA id q pe pn pc k K0 K1 K2 K3. unfold ha_newS.
  rewrite (proj2 (Z.eqb_neq k id) K0), (proj2 (Z.eqb_neq k _) K1), (proj2 (Z.eqb_neq k _) K2), (proj2 (Z.eqb_neq k _) K3).
  reflexivity.
Qed.

(** heap blocks: inside [img_hi, ATOP), pairwise apart, the arm's grants none of the pinned arena's *)
Lemma blk_boundsS : forall {rc : runConstT} AI L RNG st F LA LBL m (b : ablk3),
  AMI.AHEAP AI L RNG st (A_minvA.LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
  AddrAU.img_hi <= ab3_addr b /\ 0 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP.
Proof.
  intros rc AI L RNG st F LA LBL m b HP Hb.
  pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP (A_minvA.In_LBa_l _ _ _ _ Hb)) as BB.
  destruct b as [[p A] k]. unfold to_ablock, AB.AIMG_HI in BB. cbn in BB. unfold ab3_addr, ab3_size. cbn. exact BB.
Qed.
Lemma to_ablock_injS : forall b1 b2 : ablk3, to_ablock b1 = to_ablock b2 -> b1 = b2.
Proof. intros [[p1 A1] k1] [[p2 A2] k2] E. unfold to_ablock in E. cbn in E. injection E; intros; subst; reflexivity. Qed.
Lemma blk_disjS : forall {rc : runConstT} AI L RNG st F LA LBL m (b1 b2 : ablk3),
  AMI.AHEAP AI L RNG st (A_minvA.LBa F LA LBL) m -> In b1 (ac_lb F ++ LA ++ LBL) -> In b2 (ac_lb F ++ LA ++ LBL) ->
  to_ablock b1 <> to_ablock b2 ->
  ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
Proof.
  intros rc AI L RNG st F LA LBL m b1 b2 HP H1 H2 NE.
  pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (A_minvA.In_LBa_l _ _ _ _ H1) (A_minvA.In_LBa_l _ _ _ _ H2) NE) as DJ.
  destruct b1 as [[p1 A1] k1], b2 as [[p2 A2] k2]. unfold to_ablock in DJ. cbn in DJ. unfold ab3_addr, ab3_size. cbn. exact DJ.
Qed.
Lemma heap_pre_la_neS : forall F (pre LA LBL : list ablk3) b1 b2,
  List.NoDup (A_minvA.LBa F (pre ++ LA) LBL) -> In b1 pre -> In b2 LA -> to_ablock b1 <> to_ablock b2.
Proof.
  intros F pre LA LBL b1 b2 ND H1 H2 E. unfold A_minvA.LBa in ND.
  apply List.NoDup_app_remove_r in ND. rewrite !map_app in ND. apply List.NoDup_app_remove_l in ND.
  apply List.NoDup_app_remove_r in ND.
  apply (LibRepAP.nodup_app_disjA _ _ (to_ablock b1) ND); [apply in_map; exact H1| rewrite E; apply in_map; exact H2].
Qed.

(** the record's ranges (ZtRepA.head_rangesA) at the new map, and the blocks they lie in *)
Definition orngS (o : option (list Z)) (p : Z) : list (Z * Z) := match o with Some l => [(p, Z.of_nat (length l))] | None => [] end.
Definition obS (o : option (list Z)) (b : ablk3) : list ablk3 := match o with Some _ => [b] | None => [] end.
Definition rinS (r : Z * Z) (b : ablk3) : Prop := ab3_addr b <= fst r /\ fst r + snd r <= ab3_addr b + ab3_size b.
Lemma head_rangesA_newS : forall HA id q pe pn pc (g : gz_header),
  HA id = Some q -> HA (ZtRepA.hkeyA id 1) = Some pe -> HA (ZtRepA.hkeyA id 2) = Some pn -> HA (ZtRepA.hkeyA id 3) = Some pc ->
  ZtRepA.head_rangesA HA (id, g) = (q, 80) :: orngS (gzh_extra g) pe ++ orngS (gzh_name g) pn ++ orngS (gzh_comment g) pc.
Proof.
  intros HA id q pe pn pc g E0 E1 E2 E3. unfold ZtRepA.head_rangesA, ZtRepA.obuf_rangeA. cbv beta iota zeta.
  rewrite E0, E1, E2, E3. destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity.
Qed.
Lemma f2_nthS : forall (R : Z * Z -> ablk3 -> Prop) rs bs i a, Forall2 R rs bs -> nth_error rs i = Some a ->
  exists b, nth_error bs i = Some b /\ R a b.
Proof.
  intros R rs bs i a F. revert i. induction F as [|r b rs bs Hr F IH]; intros i H; [destruct i; discriminate H|].
  destruct i as [|i]; cbn in H |- *; [injection H as <-; exists b; split; [reflexivity| exact Hr]| exact (IH i H)].
Qed.
Lemma apart_heapS : forall {rc : runConstT} AI L RNG st F LA LBL m (rs : list (Z * Z)) (bs : list ablk3),
  AMI.AHEAP AI L RNG st (A_minvA.LBa F LA LBL) m -> (forall b, In b bs -> In b (ac_lb F ++ LA ++ LBL)) ->
  List.NoDup bs -> Forall2 rinS rs bs -> ZtRepA.ranges_apartA rs.
Proof.
  intros rc AI L RNG st F LA LBL m rs bs HP INB ND F2 i j a b NE Hi Hj.
  destruct (f2_nthS _ _ _ _ _ F2 Hi) as (b1 & E1 & R1). destruct (f2_nthS _ _ _ _ _ F2 Hj) as (b2 & E2 & R2).
  assert (NB : b1 <> b2).
  { intros <-. apply NE. apply (proj1 (NoDup_nth_error bs) ND); [apply nth_error_Some; rewrite E1; discriminate| congruence]. }
  pose proof (blk_disjS AI _ _ _ F LA LBL m b1 b2 HP (INB _ (nth_error_In _ _ E1)) (INB _ (nth_error_In _ _ E2))
                (fun E => NB (to_ablock_injS _ _ E))) as DJ.
  unfold rinS in R1, R2. lia.
Qed.
Lemma in_blocks_f2S : forall rs bs pre, Forall2 rinS rs bs -> (forall b, In b bs -> In b pre) -> ZtLawsA.ranges_in_blocksA rs pre.
Proof.
  intros rs bs pre F2. induction F2 as [|r b rs bs Hr F2 IH]; intros INB r0 Hr0; [destruct Hr0|].
  destruct Hr0 as [<-|Hr0]; [exists b; split; [apply INB; left; reflexivity| exact Hr]|].
  apply IH; [intros b0 Hb0; apply INB; right; exact Hb0| exact Hr0].
Qed.
Lemma f2_obufS : forall m pre o b p, hbufA m pre o b p -> Forall2 rinS (orngS o p) (obS o b).
Proof.
  intros m pre [l|] b p H; cbn in H |- *; [| constructor].
  destruct H as (_ & -> & SZ & _). constructor; [| constructor]. unfold rinS; cbn [fst snd]. lia.
Qed.
Lemma inpre_obufS : forall m pre o b p x, hbufA m pre o b p -> In x (obS o b) -> In x pre.
Proof. intros m pre [l|] b p x H Hx; cbn in H, Hx; [destruct Hx as [<-|[]]; exact (proj1 H)| destruct Hx]. Qed.
Lemma nodup_bsS : forall (eo no co : option (list Z)) (hb eb nb cb : ablk3),
  (eo <> None -> eb <> hb) -> (no <> None -> nb <> hb /\ (eo <> None -> nb <> eb)) ->
  (co <> None -> cb <> hb /\ (eo <> None -> cb <> eb) /\ (no <> None -> cb <> nb)) ->
  List.NoDup (hb :: obS eo eb ++ obS no nb ++ obS co cb).
Proof.
  intros [e|] [n|] [c|] hb eb nb cb DE DN DC; cbn [obS app];
    repeat match goal with
           | H : Some _ <> None -> _ |- _ => specialize (H ltac:(discriminate))
           | H : _ /\ _ |- _ => destruct H
           end;
    repeat (apply List.NoDup_cons; [cbn; intuition congruence|]); apply List.NoDup_nil.
Qed.

(** an optional buffer of the site (hbufA) is a represented buffer of the grown arena (ZtRepA.obuf_cellsA) *)
Lemma obuf_ptr_ofS : forall m pre HA key o b p, hbufA m pre o b p -> HA key = Some p -> ZtRepA.obuf_ptrA HA key o p.
Proof. intros m pre HA key [l|] b p H K; cbn in H |- *; [exact K| exact H]. Qed.
Lemma obuf_of_hbufS : forall m (pre LA : list ablk3) HA key o b p,
  (4 <= length LA)%nat -> hbufA m pre o b p -> HA key = Some p ->
  (In b pre -> 0 < ab3_addr b /\ ab3_addr b + ab3_size b < 2^64) ->
  ZtRepA.obuf_cellsA m (pre ++ LA) HA key o.
Proof.
  intros m pre LA HA key [l|] b p L4 HB HK BR; cbn in HB |- *; [| exact I].
  destruct HB as (Hb & -> & SZ & RW & FB & LN). destruct (BR Hb) as (B1 & B2).
  exists (ab3_addr b + 16). split; [exact HK|].
  split; [exists b; split; [exact (pay_arenaA_preS pre LA b L4 Hb)| split; [reflexivity| exact SZ]]|].
  split; [exact RW|]. split; [lia|]. split; [lia|]. split; [exact LN| exact FB].
Qed.

(** the invariant at sd_t d t, with the library relation swapped (my AU_A18 core's minvo_sd_t18,      vm_wf is a record,
    scratch_okA reads the four zt flags, the rest reads d's other fields) *)
Lemma minvo_sd_tS : forall {rc : runConstT} (R0 R1 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) hp AI glob_shzA F RNG
    (d : DS) t s m c LA LBL errv,
  MemInvAo R0 hp AI glob_shzA F RNG d s m c LA LBL errv -> R1 m (sd_t d t) (pws c) LA LBL ->
  DslZlib.zt_in_ok t = DslZlib.zt_in_ok (d_t d) -> DslZlib.zt_out_ok t = DslZlib.zt_out_ok (d_t d) ->
  DslZlib.zt_dict_ok t = DslZlib.zt_dict_ok (d_t d) -> DslZlib.zt_win_ok t = DslZlib.zt_win_ok (d_t d) ->
  MemInvAo R1 hp AI glob_shzA F RNG (sd_t d t) s m c LA LBL errv.
Proof.
  intros rc R0 R1 hp AI glob_shzA F RNG d t s m c LA LBL errv MO LR E1 E2 E3 E4.
  destruct MO as (V & REL & WF & CH & (T1 & T2 & T3 & T4 & SCR) & HP & _ & REST).
  split; [exact V|]. split; [exact REL|]. split; [destruct WF; constructor; assumption|].
  split; [exact CH|]. split; [unfold scratch_okA; cbn [d_t sd_t]; rewrite E1, E2, E3, E4; split; [exact T1|]; split; [exact T2|];
                              split; [exact T3|]; split; [exact T4| exact SCR]|].
  split; [exact HP|]. split; [exact LR| exact REST].
Qed.

(** DU twin                                           l.68-127, 186-191 (   , same names; 11-15                       
    l.117-224): re-filing a listed record with what it holds; a view key after ib_update; the model's call on a record
    whose done field is 0; a present buffer fits its cap *)
Lemma hd_update_lookup_idIH : forall l id, In id (map fst l) -> hd_update l id (hd_lookup l id) = l.
Proof.
  induction l as [|[i x] r IH]; intros id Hin; cbn in Hin |- *; [destruct Hin|].
  destruct (Z.eqb_spec i id) as [E|NE]; [reflexivity|].
  destruct Hin as [E|Hin]; [contradiction|]. f_equal. apply IH. exact Hin.
Qed.
Lemma ib_update_has_keyIH : forall l id b, In id (map fst (ib_update l id b)).
Proof.
  induction l as [|[i x] r IH]; intros id b; cbn; [left; reflexivity|].
  destruct (Z.eqb_spec i id) as [E|NE]; cbn; [left; exact E| right; apply IH].
Qed.
Lemma ib_lookup_update_sameIH : forall l id b, ib_lookup (ib_update l id b) id = b.
Proof.
  induction l as [|[i x] r IH]; intros id b; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec i id) as [E|NE]; cbn.
  - rewrite E, Z.eqb_refl. reflexivity.
  - replace (i =? id) with false by (symmetry; apply Z.eqb_neq; exact NE). apply IH.
Qed.
Lemma zt_set_heads_idIH : forall t, zt_set_heads t (zt_heads t) = t.
Proof. intros []. reflexivity. Qed.
Lemma gethead_factsIH : forall ist hid h ist' rcv h', InflateApi2.inflateGetHeader_m ist hid h = (ist', rcv, h') -> gzh_done h = 0 ->
  h' = h /\ ((ist' = ist /\ rcv = Z_STREAM_ERROR) \/ (ist' = iset_head ist hid /\ rcv = Z_OK)).
Proof.
  intros ist hid h ist' rcv h' E D. unfold InflateApi2.inflateGetHeader_m in E.
  match type of E with (if ?b1 then _ else _) = _ => destruct b1 end; [injection E as <- <- <-; auto|].
  match type of E with (if ?b2 then _ else _) = _ => destruct b2 end; [injection E as <- <- <-; auto|].
  injection E as <- <- <-. split; [destruct h; cbn in D |- *; subst; reflexivity| right; auto].
Qed.
Lemma bfit_ofIH : forall o mx, mx = (match o with Some l => zlength l | None => 0 end) -> (o <> None -> 0 < mx) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.bfit o mx.
Proof.
  intros [l|] mx E P; cbn; [| exact I].
  specialize (P ltac:(discriminate)). subst mx. cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
Qed.

(** my AU_A18 core's au18_dinv_sd_t (   ); the template inflateReset_siteA_r2_proof's hpA_infR (   ) *)
Lemma dinv_sd_tS : forall (d : DS) t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (sd_t d t).
Proof. intros d t [W L A H00 HB HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
Lemma hpA_infS : forall z st z' st' pv, hpA (Some (ZO_inf z st)) pv -> hpA (Some (ZO_inf z' st')) pv.
Proof. intros z st z' st' pv H. exact H. Qed.

(** a slice of a heap block of the context: in the footprint, its shadow too (A_ksiteA.blk_factsK) *)
Lemma blk_rngS : forall {rc : runConstT} AI L RNG st F LA LBL m (b : ablk3) P n,
  AMI.AHEAP AI L RNG st (A_minvA.LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
  ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b -> 0 < n -> 0 <= P ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros rc AI L RNG st F LA LBL m b P n HP Hb H1 H2 H3 H4.
  pose proof (A_minvA.In_LBa_l _ _ _ _ Hb) as HbB.
  destruct b as [[p A] k]. unfold ab3_addr, ab3_size in H1, H2. cbn [fst snd] in H1, H2.
  destruct (A_ksiteA.blk_factsK AI L RNG st _ m p A k P n HP HbB H1 H2 H3) as (_ & _ & R1 & R2).
  split; [exact R1|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in R2.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R2| |];
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
      shadow_of, SHB, nshz;
    rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia);
    rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia.
Qed.
Lemma heap_pre_lbl_neS : forall F (pre LA LBL : list ablk3) b1 b2,
  List.NoDup (A_minvA.LBa F (pre ++ LA) LBL) -> In b1 pre -> In b2 LBL -> to_ablock b1 <> to_ablock b2.
Proof.
  intros F pre LA LBL b1 b2 ND H1 H2 E. unfold A_minvA.LBa in ND.
  apply List.NoDup_app_remove_r in ND. rewrite !map_app in ND. apply List.NoDup_app_remove_l in ND.
  apply (LibRepAP.nodup_app_disjA _ _ (to_ablock b1) ND);
    [apply in_or_app; left; apply in_map; exact H1| rewrite E; apply in_map; exact H2].
Qed.

Section IgethdrSiteAProof.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the laws (                   form, as the template sites/au/inflateSetDictionary_siteA_r2_proof) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  (** the zlib call (    ) *)
  Hypothesis ZI_GH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ighStmt.inflateGetHeader_stmtA AI.

  Theorem igethdr_siteA_r2_proof : igethdr_siteA_r2_stmt LIBA LIBAH hpA AI glob_shzA.
  Proof.
    unfold igethdr_siteA_r2_stmt.
    intros F RNG d b s m c LA0 pre LBL errv eo no co emx nmx cmx hb eb nb cb pe pn pc slot z ist hn
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc.
    intros AOK S1SP FP V REL WF CH SCR HP DAR DH DT DB LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB
           VH PEN DI SLT NTH EMX NMX CMX EP NP CP EZ NZ CZ HBI HBS HC HF BE BN BC DE DN DC Q8 QI U72 AM72 R72 RS72 X1E FRM.
    set (g := igethdr_gA eo emx no nmx co cmx) in *.
    set (q := AS.ab3_addr hb + 16) in *.
    assert (EQq : q = ab3_addr hb + 16) by reflexivity.
    (* ---- the laws, the context ---- *)
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full as RL.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TAR & TCE & TBE & TTT).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & VAB2 & SMF0 & SMF3 & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    fold (A_minvA.LBa F (pre ++ LA0) LBL) in HP.
    (* ---- the pinned relation, at its header map, moved from b to d ---- *)
    destruct LR as (HA0 & LX0).
    pose proof (lx_moveA m b d (pws c) LA0 LBL HA0 LX0 DT DH DB) as LXd.
    pose proof LXd as (_ & _ & _ & _ & _ & L4 & _ & _ & _ & ZTI & _).
    pose proof ZTI as ((HF1 & HF2) & IBI & DGN & IHI & IHV & IHF & DGX & (HR1 & HR2) & ICAR & WINB & DHP).
    set (id := zt_next_hid (d_t d)) in *.
    assert (IDP : 0 < id) by lia.
    assert (IDF : ~ In id (map fst (zt_heads (d_t d)))).
    { intros Hin. apply in_map_iff in Hin. destruct Hin as ([i0 g0] & Ei & Hi). cbn [fst] in Ei.
      rewrite Forall_forall in HF1. pose proof (HF1 _ Hi) as R. cbn [fst] in R. lia. }
    assert (IDV : ~ In id (map fst (zt_ibufs (d_t d)))).
    { intros Hin. apply in_map_iff in Hin. destruct Hin as ([i0 b0] & Ei & Hi). cbn [fst] in Ei. subst i0.
      exact (IDF (IBI _ _ Hi)). }
    (* ---- the heap blocks ---- *)
    assert (BLK : forall b0, In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL) ->
                    AddrAU.img_hi <= ab3_addr b0 /\ 0 <= ab3_size b0 /\ ab3_addr b0 + ab3_size b0 <= ATOP)
      by (intros b0 Hb0; exact (blk_boundsS AI _ _ _ F (pre ++ LA0) LBL m b0 HP Hb0)).
    assert (INP : forall b0, In b0 pre -> In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (intros b0 Hb0; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb0).
    assert (INLA : forall b0, In b0 LA0 -> In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (intros b0 Hb0; apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hb0).
    assert (BR : forall b0, In b0 pre -> 0 < ab3_addr b0 /\ ab3_addr b0 + ab3_size b0 < 2^64).
    { intros b0 Hb0. pose proof (BLK b0 (INP b0 Hb0)) as (X1 & X2 & X3). lia. }
    pose proof (BLK hb (INP hb HBI)) as (HB1 & HB2 & HB3).
    (* ==== hd_new g: the record filed under id at the new map HA1 (NEW_HEAD) ==== *)
    set (HA1 := ha_newS HA0 id q pe pn pc).
    assert (E0 : HA1 id = Some q) by exact (ha_newS_id HA0 id q pe pn pc).
    assert (E1 : HA1 (ZtRepA.hkeyA id 1) = Some pe) by exact (ha_newS_k1 HA0 id q pe pn pc IDP).
    assert (E2 : HA1 (ZtRepA.hkeyA id 2) = Some pn) by exact (ha_newS_k2 HA0 id q pe pn pc IDP).
    assert (E3 : HA1 (ZtRepA.hkeyA id 3) = Some pc) by exact (ha_newS_k3 HA0 id q pe pn pc IDP).
    assert (HREP : ZtRepA.head_repA m (pre ++ LA0) HA1 (id, g)).
    { unfold ZtRepA.head_repA. split; [exact IDP|].
      split; [| split; [| split]].
      - exists q. split; [exact E0|]. split.
        + exists hb. split; [exact (pay_arenaA_preS pre LA0 hb L4 HBI)|].
          split; [exact EQq| rewrite HBS; unfold SIZEOF_gz_header; lia].
        + unfold ZtRepA.gzh_cellsA. split; [lia|]. split; [exact Q8|]. split; [lia|].
          exists pe, pn, pc.
          destruct HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13).
          destruct HF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
          refine (conj (obuf_ptr_ofS m pre HA1 _ eo eb pe BE E1) (conj (obuf_ptr_ofS m pre HA1 _ no nb pn BN E2)
                   (conj (obuf_ptr_ofS m pre HA1 _ co cb pc BC E3) _))).
          refine (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj C10 (conj C11
                   (conj C12 (conj C13 _))))))))))))).
          exact (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 (conj F9 F10))))))))).
      - exact (obuf_of_hbufS m pre LA0 HA1 _ eo eb pe L4 BE E1 (BR eb)).
      - exact (obuf_of_hbufS m pre LA0 HA1 _ no nb pn L4 BN E2 (BR nb)).
      - exact (obuf_of_hbufS m pre LA0 HA1 _ co cb pc L4 BC E3 (BR cb)). }
    pose proof (head_rangesA_newS HA1 id q pe pn pc g E0 E1 E2 E3) as HRG.
    set (bs := hb :: obS eo eb ++ obS no nb ++ obS co cb).
    assert (F2 : Forall2 rinS (ZtRepA.head_rangesA HA1 (id, g)) bs).
    { rewrite HRG. constructor; [unfold rinS; cbn [fst snd]; lia|].
      apply Forall2_app; [exact (f2_obufS m pre eo eb pe BE)|].
      apply Forall2_app; [exact (f2_obufS m pre no nb pn BN)| exact (f2_obufS m pre co cb pc BC)]. }
    assert (INBS : forall b0, In b0 bs -> In b0 pre).
    { intros b0 [<-|Hb0]; [exact HBI|].
      apply in_app_or in Hb0. destruct Hb0 as [Hb0|Hb0]; [exact (inpre_obufS m pre eo eb pe b0 BE Hb0)|].
      apply in_app_or in Hb0. destruct Hb0 as [Hb0|Hb0]; [exact (inpre_obufS m pre no nb pn b0 BN Hb0)|
                                                           exact (inpre_obufS m pre co cb pc b0 BC Hb0)]. }
    assert (APART : ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA1 (id, g)))
      by exact (apart_heapS AI _ _ _ F (pre ++ LA0) LBL m _ bs HP (fun b0 Hb0 => INP b0 (INBS b0 Hb0))
                  (nodup_bsS eo no co hb eb nb cb DE DN DC) F2).
    assert (INBLK : ZtLawsA.ranges_in_blocksA (ZtRepA.head_rangesA HA1 (id, g)) pre)
      by exact (in_blocks_f2S _ bs pre F2 INBS).
    assert (BAP : ZtLawsA.blocks_apartA pre LA0).
    { intros b1 b2 H1 H2. apply (blk_disjS AI _ _ _ F (pre ++ LA0) LBL m b1 b2 HP (INP b1 H1) (INLA b2 H2)).
      exact (heap_pre_la_neS F pre LA0 LBL b1 b2 (AMI.AI_blocks_nodup AI _ _ _ _ _ HP) H1 H2). }
    assert (AGR : forall k, k <> id -> k <> ZtRepA.hkeyA id 1 -> k <> ZtRepA.hkeyA id 2 -> k <> ZtRepA.hkeyA id 3 -> HA1 k = HA0 k)
      by (intros k K0 K1 K2 K3; exact (ha_newS_other HA0 id q pe pn pc k K0 K1 K2 K3)).
    pose proof (LuNewHeadA.lu_new_headA SD SI ZtLawsPfA.trepA_new_head_ok ZdRepLawsA.srep_defA_ha ZiRepLawsA.srep_infA_ha
                  RL m d (pws c) LA0 LBL pre HA0 HA1 g LXd AGR HREP APART INBLK BAP) as LXN.
    (* ==== ib_put id (g's three buffers) (lx_ibuf_putA) ==== *)
    set (tN := snd (zt_new_head (d_t d) g)) in *.
    assert (HN_IN : In id (map fst (zt_heads tN))).
    { change (zt_heads tN) with (hd_update (zt_heads (d_t d)) id g). rewrite (ZtLawsPfA.hd_update_freshA _ _ _ IDF).
      rewrite map_app. apply in_or_app. right. left. reflexivity. }
    assert (HN_LK : hd_lookup (zt_heads tN) id = g) by exact (ZtLawsPfA.hd_lookup_update_sameA _ _ _).
    assert (IHNE : zt_ihdr tN <> id).
    { change (zt_ihdr tN) with (zt_ihdr (d_t d)). intros E.
      destruct (Z.eq_dec (zt_ihdr (d_t d)) 0) as [IZ0|INZ]; [lia|].
      apply IDV. rewrite <- E. exact (IHV INZ). }
    assert (NODEF : forall e z0 ds, In e (d_h (sd_t d tN)) -> h_p e = Some (ZO_def z0 ds) -> ds_gzhead ds <> id).
    { intros e z0 ds He Hp E. cbn [d_h sd_t] in He.
      destruct (DGN e z0 ds He Hp) as [G0|(Gin & _)]; [lia| apply IDF; rewrite <- E; exact Gin]. }
    pose proof (lx_ibuf_putA m (sd_t d tN) (pws c) (pre ++ LA0) LBL HA1 id g LXN IDP IHNE HN_IN NODEF HN_LK) as LX3.
    set (bb := {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}) in *.
    set (t2 := zt_set_ibufs tN (ib_update (zt_ibufs tN) id bb)).
    change (LXA m (sd_t d t2) (pws c) (pre ++ LA0) LBL HA1) in LX3.
    set (d3 := sd_t d t2) in *.
    (* ---- the slot's stream at d3 ---- *)
    pose proof LX3 as (_ & (_ & SL3) & _ & _ & SAP3 & _ & _ & _ & _ & ZTI3 & _).
    pose proof ZTI3 as (_ & _ & _ & _ & _ & IHF3 & _ & (_ & HR3) & _ & _ & _).
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    remember (nthN slot (pws c) 0) as pv eqn:PWS.
    pose proof (SL3 (N.to_nat slot) SLT') as SL.
    change (d_h d3) with (d_h d) in SL. rewrite <- !nthN_nth, <- PWS, NTH in SL.
    unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & PVP & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (INsL : In sblk (ac_lb F ++ (pre ++ LA0) ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
    pose proof (BLK sblk INsL) as (SB1 & SB2 & SB3).
    assert (INE : In {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} (d_h d)).
    { rewrite <- NTH, nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). exact SLT'. }
    assert (CARS0 : LibRepA.CARS ist) by exact (ICAR _ z ist INE eq_refl).
    assert (SPR : 0 <= ac_sp F < 2^64) by (unfold ARM_STACK_A in LOS; lia).
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HC13).
    (* the done field lies in the record's range, which the table's footprint holds; apart from the stream (SAP3) *)
    assert (HIN2 : In (id, g) (zt_heads t2)).
    { change (zt_heads t2) with (hd_update (zt_heads (d_t d)) id g). rewrite (ZtLawsPfA.hd_update_freshA _ _ _ IDF).
      apply in_or_app. right. left. reflexivity. }
    assert (TFQ : forall a, q <= a < q + 80 -> ZtRepA.tfpA t2 (pre ++ LA0) HA1 a).
    { intros a Ha. right. exists (q, 80). split; [| cbn [fst snd]; exact Ha].
      unfold ZtRepA.trep_rangesA. apply in_or_app; right; apply in_or_app; right.
      apply in_flat_map. exists (id, g). split; [exact HIN2| rewrite HRG; left; reflexivity]. }
    (* ==== the model's pure call ==== *)
    unfold igethdr_postA, igethdr_dA, igethdr_rcA, igethdr_resA, igethdr_hidA, igethdr_t2A, igethdr_ibA.
    change (fst (zt_new_head (d_t d) g)) with id. change (snd (zt_new_head (d_t d) g)) with tN. cbv zeta.
    change {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |} with bb.
    change (zt_set_ibufs tN (ib_update (zt_ibufs tN) id bb)) with t2.
    destruct (InflateApi2.inflateGetHeader_m ist id g) as [[ist' rcv] h'] eqn:EGH.
    destruct (gethead_factsIH _ _ _ _ _ _ EGH eq_refl) as [-> EIST].
    (* ==== the machine's call (ZI_GH at sp = ac_sp F, lo = ac_lo F) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (ZI_GH (ac_L F) RNG s (ac_lb F ++ (pre ++ LA0) ++ LBL) (ac_fk F) (bmapA (d_blocks d) LBL) HA1 m
                    x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9
                    x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
                    (ac_lo F) pv q id z ist g (Z_to_bv 64 0));
        try rewrite (MState.unsigned_lit (ac_sp F)) by lia.
      - exact HP.
      - exact MI.
      - exact RTC.
      - exact STK.
      - exact ALO.
      - unfold HIGHMEM_LO; lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ighStmt.IGH_STACK_A, ARM_STACK_A in *; lia.
      - exact STOP.
      - clear - A32; Z.div_mod_to_equations; lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZ0];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ighStmt.IGH_STACK_A, ARM_STACK_A in *; lia.
      - reflexivity.
      - exact X1E.
      - exact FRM.
      - exact SREP.
      - intros b0 blk Hb0. apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ Hb0).
      - exists sblk. split; [exact INsL| rewrite EPV; lia].
      - left. rewrite EPV. lia.
      - exact IDP.
      - exact E0.
      - lia.
      - exact Q8.
      - exact HC13.
      - exact U72.
      - exact AM72.
      - lia.
      - left. lia.
      - exists hb. split; [exact (INP hb HBI)| lia].
      - intros a Ha. split.
        + intros FS. apply (SAP3 (N.to_nat slot) a SLT').
          * change (d_h d3) with (d_h d). rewrite <- nthN_nth, NTH. reflexivity.
          * rewrite <- nthN_nth, <- PWS. exact FS.
          * apply TFQ. lia.
        + intros (b0 & blk & _ & EB & R0).
          pose proof (LibRepAP.bmapA_In _ _ _ _ EB) as HbL.
          assert (HbL' : In blk (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
          pose proof (blk_disjS AI _ _ _ F (pre ++ LA0) LBL m hb blk HP (INP hb HBI) HbL'
                        (heap_pre_lbl_neS F pre LA0 LBL hb blk (AMI.AI_blocks_nodup AI _ _ _ _ _ HP) HBI HbL)) as DJ.
          lia.
      - exact FSTK.
      - exact FSTKS.
      - exact FIMG.
      - exact FIMGS.
      - exact (proj1 (blk_rngS AI _ _ _ F (pre ++ LA0) LBL m sblk pv 112 HP INsL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
      - exact (proj2 (blk_rngS AI _ _ _ F (pre ++ LA0) LBL m sblk pv 112 HP INsL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
      - intros a (b0 & blk & _ & EB & R0).
        pose proof (LibRepAP.bmapA_In _ _ _ _ EB) as HbL.
        assert (HbL' : In blk (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
        pose proof (BLK blk HbL') as (K1 & K2 & K3).
        destruct (blk_rngS AI _ _ _ F (pre ++ LA0) LBL m blk a 1 HP HbL' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R1 & R2).
        split; [exact R1|].
        replace (Z.of_nat (nshz a 1)) with 1 in R2 by (unfold nshz; replace (a + 1 - 1) with a by lia; rewrite Z.sub_diag; reflexivity).
        exact R2.
      - exact R72.
      - exact RS72. }
    intros ms' PO. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ighStmt.igh_postA in PO.
    rewrite EGH in PO. cbv beta iota zeta in PO.
    destruct PO as (u0 & u1 & u2 & aa1 & aa2 & aa3 & aa4 & aa5 & aa6 & aa7 & u3 & u4 & u5 & u6 & FR' & fc' & m'
                    & -> & FRM' & HP' & MI' & RT' & ST' & SZ' & FRK & RCR & SREP' & IBK & DOK & DERR).
    rewrite (MState.unsigned_lit (ac_sp F)) in ST', SZ', FRK by lia.
    assert (DN72' : rw_cells psegs m' (q + 72) [C4 (Z_to_bv 64 0)]).
    { destruct (Z.eq_dec rcv Z_OK) as [R|R]; [exact (DOK R)| exact (proj2 (DERR R))]. }
    (* ==== the model: hd_put id g is the identity (the record it holds) ==== *)
    assert (HPID : zt_set_heads t2 (hd_update (zt_heads t2) id g) = t2).
    { change (zt_heads t2) with (zt_heads tN). rewrite <- HN_LK. rewrite hd_update_lookup_idIH by exact HN_IN.
      change (zt_heads tN) with (zt_heads t2). apply zt_set_heads_idIH. }
    (* ---- the laws ---- *)
    pose proof (AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_ACI.
    pose proof (AsanLawsA_r2.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    pose proof (AsanLawsA_r2.al_aci_errno _ _ LAWS) as ACI_ERRNO.
    pose proof (AsanLawsA_r2.al_aci_auxv _ _ LAWS) as ACI_AUXV.
    pose proof (AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    pose proof (AsanLawsA_r2.al_aci_ssp _ _ LAWS) as ACI_SSP.
    pose proof (AsanLawsA_r2.al_aci_bufh _ _ LAWS) as ACI_BUFH.
    pose proof (AsanLawsA_r2.al_aci_rseg _ _ LAWS) as ACI_RSEG.
    (* ---- what the call kept: dsl.c's statics (the     cells among them) ---- *)
    assert (KIMG : forall x, 0 <= x < 2^64 -> A_DSLC_LO <= x < A_DSLC_HI -> m' (Mem.wa x) = m (Mem.wa x)).
    { intros x Hx Hd. destruct ACI_DSLC as (iv & Hiv & I1 & I2). refine (proj1 (FRK x Hx _ _)).
      - right; left. exists iv. split; [exact Hiv| lia].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ighStmt.ighX, fp_strmA.
        unfold A_DSLC_LO, A_DSLC_HI in Hd.
        intros [X|[(b0 & blk & _ & EB & R0)|X]].
        + rewrite EPV in X. lia.
        + pose proof (LibRepAP.bmapA_In _ _ _ _ EB) as HbL.
          pose proof (BLK blk ltac:(apply in_or_app; right; apply in_or_app; right; exact HbL)) as (K1 & _ & _). lia.
        + lia. }
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d3).
    { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
      split; [| split; [| split]].
      - eapply LibRepAP.rw_cells_keepA; [exact A1|]. intros x Hx0 Hx. apply KIMG; [exact Hx0|].
        cbn in Hx. unfold PAEF_BLOCK, A_DSLC_LO, A_DSLC_HI in *. lia.
      - eapply LibRepAP.rw_cells_keepA; [exact A2|]. intros x Hx0 Hx. apply KIMG; [exact Hx0|].
        cbn in Hx. unfold PAEF_BLOCK, A_DSLC_LO, A_DSLC_HI in *. lia.
      - eapply LibRepAP.rw_cells_keepA; [exact A3|]. intros x Hx0 Hx. apply KIMG; [exact Hx0|].
        cbn in Hx. unfold PAEF_BLOCK, A_DSLC_LO, A_DSLC_HI in *. lia.
      - exists rest. split; [exact LRr|]. eapply LibRepAP.rw_cells_keepA; [exact A4|]. intros x Hx0 Hx.
        apply KIMG; [exact Hx0|]. rewrite A_minvA.cb4096_sizeA in Hx. unfold PAEF_EXT, A_DSLC_LO, A_DSLC_HI in *. lia. }
    (* ---- the invariant at d3 = sd_t d t2 (the PRE's conjuncts; the library at HA1) ---- *)
    assert (MO0 : MemInvAo (fun _ _ _ _ _ => True) hpA AI glob_shzA F RNG d s m c (pre ++ LA0) LBL errv).
    { unfold MemInvAo.
      refine (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj I (conj AEF (conj SO (conj PAY (conj CFG (conj IB1 _)))))))))))).
      exact (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MI (conj STK (conj AUX (conj RTC (conj SZ0 (conj SW (conj SHZV (conj GLOB (conj VH PEN))))))))))))). }
    pose proof (minvo_sd_tS (fun _ _ _ _ _ => True) LIBA hpA AI glob_shzA F RNG d t2 s m c (pre ++ LA0) LBL errv MO0
                  (ex_intro (fun HA => LXA m d3 (pws c) (pre ++ LA0) LBL HA) HA1 LX3) eq_refl eq_refl eq_refl eq_refl) as MO3.
    pose proof (dinv_sd_tS d t2 DI) as DI3.
    assert (FRAME3 : forall a, 0 <= a < 2^64 ->
              AMI.aclient_addr CI (A_minvA.LBa F (pre ++ LA0) LBL) (ac_sp F) a ->
              ~ (A_refileIS.strm_XIA (bmapA (d_blocks d3) LBL) pv ist a \/ A_refileIS.hdone_XA q a) ->
              m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha HC' HN. apply (FRK a Ha HC'). intros X. apply HN.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ighStmt.ighX in X.
      unfold A_refileIS.strm_XIA, A_refileIS.hdone_XA.
      destruct X as [X|[X|X]]; [left; left; exact X| left; right; exact X| right; exact X]. }
    (* ---- the slot condition at the table after the call ---- *)
    assert (HFIT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hfit g)
      by exact (conj (bfit_ofIH eo emx EMX EP) (conj (bfit_ofIH no nmx NMX NP) (bfit_ofIH co cmx CMX CP))).
    assert (ZOK : zt_slot_okA (d_t d3) {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}).
    { unfold zt_slot_okA. cbn [h_p]. split.
      - destruct EIST as [(-> & _)|(-> & _)].
        + destruct (Z.eq_dec (is_head ist) 0) as [H0|H0]; [left; exact H0| right].
          destruct (HR3 _ z ist INE eq_refl) as [H1|H1]; [contradiction| split; [exact H1| exact (IHF3 _ z ist INE eq_refl H0)]].
        + right. change (is_head (iset_head ist id)) with id. split.
          * exact (ib_update_has_keyIH (zt_ibufs tN) id bb).
          * change (zt_heads (d_t d3)) with (zt_heads tN). rewrite HN_LK. exact HFIT.
      - exact (LibRepA.cars_step _ _ (InflateCarrier.car_getheader _ _ _ _ _ _ EGH) (ZtKeepQ.igetheader_carq _ _ _ _ _ _ EGH)
                 (ZtKeepQ.igetheader_carw _ _ _ _ _ _ EGH) CARS0). }
    (* ==== the slot re-filed (Sp/A_refileIH.refile_infHA = the 11-15 REFILE_H, proved) ==== *)
    destruct (A_refileIH.refile_infHA SD SI TR TF AI TFP ACI_DSLC hpA glob_shzA RL hpA_infS GS_ACI ACI_ERRNO ACI_GOTSTD
                ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
                F RNG d3 s m m' c (pre ++ LA0) LBL errv HA1 slot z z ist ist' hn pv (ac_sp F) q (Z_to_bv 64 0)
                (actx_okA_site _ AOK) MO3 LX3 DI3 SLT NTH (eq_sym PWS) ltac:(unfold ARM_STACK_A in LOS; lia) ltac:(lia)
                FRAME3 HC13 DN72' QI HP' AEF' MI' RT' ST' SREP' IBK ZOK)
      as (MOR & PRR & DIR & LXR).
    (* ==== the site's post ==== *)
    rewrite HPID.
    exists u0, u1, u2, aa1, aa2, aa3, aa4, aa5, aa6, aa7, u3, u4, u5, u6, FR', fc', m', HA1.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|].
    split.
    { apply (proj2 (MemInvAc_iff (LIBAH HA1) hpA AI glob_shzA F RNG _ s m' c)). exists (pre ++ LA0), LBL, errv.
      destruct MOR as (V' & REL' & WF' & CH' & SCR' & HP'' & _ & REST).
      exact (conj V' (conj REL' (conj WF' (conj CH' (conj SCR' (conj HP'' (conj LXR REST))))))). }
    split; [exact DIR|]. split; [exact E0|]. split; [| exact PRR].
    assert (HV : ZtRepA.hviewA t2 id = bb).
    { unfold ZtRepA.hviewA. change (zt_ibufs t2) with (ib_update (zt_ibufs tN) id bb). change (zt_heads t2) with (zt_heads tN).
      rewrite ib_lookup_update_sameIH, HN_LK.
      change bb with {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}.
      unfold ib_sync. cbn [ib_extra ib_name ib_comm].
      destruct (gzh_extra g), (gzh_name g), (gzh_comment g); reflexivity. }
    unfold ihdr_okA. cbv zeta. cbn [d_t sd_h sd_t].
    rewrite HV. change (zt_heads t2) with (zt_heads tN). rewrite HN_LK.
    refine (conj IDP (conj HN_IN (conj (ib_update_has_keyIH (zt_ibufs tN) id bb) (conj E0 _)))).
    refine (conj (obuf_ptr_ofS m pre HA1 _ eo eb pe BE E1) (conj (obuf_ptr_ofS m pre HA1 _ no nb pn BN E2)
             (conj (obuf_ptr_ofS m pre HA1 _ co cb pc BC E3) (conj eq_refl (conj eq_refl (conj eq_refl _)))))).
    split; [| split].
    - intros l E. change (ib_extra bb) with eo in E. rewrite E in EMX. change (gzh_extra_max g) with emx. rewrite EMX. reflexivity.
    - intros l E. change (ib_name bb) with no in E. rewrite E in NMX. change (gzh_name_max g) with nmx. rewrite NMX. reflexivity.
    - intros l E. change (ib_comm bb) with co in E. rewrite E in CMX. change (gzh_comm_max g) with cmx. rewrite CMX. reflexivity.
  Qed.
End IgethdrSiteAProof.

(* ===================================================================== *)
(** ** CLOSE_OK at the instance (the row AU_A18's Section hypothesis)      *)
(* ===================================================================== *)
(** DU twin igethdr_siteO_r2_proof.v l.130 (   , under a new name: the DU text's le4_zero has no AU copy): the ihdr
    record's zero pad word as 4 zero bytes *)
Lemma c4zero_cb4S : forall m A (w1 w2 w3 w4 w5 w6 w7 : word),
  rw_cells psegs m A [C8 w1; C8 w2; C8 w3; C8 w4; C4 w5; C4 w6; C4 w7; C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m A [C8 w1; C8 w2; C8 w3; C8 w4; C4 w5; C4 w6; C4 w7; CB 4 (repeat (Z_to_bv 8 0) 4)].
Proof.
  intros m A w1 w2 w3 w4 w5 w6 w7 H. eapply InitMem.rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. repeat split.
  - reflexivity.
Qed.
(** the table invariant after zt_set_ihdr of a header with a driver view (IHDR_VIEW; the rest reads other fields) *)
Lemma ztinv_set_ihdrS : forall (d : DS) id, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d ->
  In id (map fst (zt_ibufs (d_t d))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv (sd_t d (zt_set_ihdr (d_t d) id)).
Proof.
  intros d id (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11) VIN.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [intros _; exact VIN|].
  split; [exact A6|]. split; [exact A7|]. split; [exact A8|]. split; [exact A9|]. split; [exact A10| exact A11].
Qed.

(** CLOSE_OK: dsl.c's 48-byte ihdr record written for a header of the table with a driver view (ihdr_okA), the rest of
    memory kept, the library's blocks above the image: the library relation at the table naming the header. The table
    by ZtLawsPfA.trepA_set_ihdr_ok; the statics, the slots' bytes and streams by their frames (LibRepAP.lrx_frame_genA's
    argument, with the ihdr bytes left out of the kept set: no statics cell, no block byte and no shadow byte of a block
    above the image is an ihdr byte) *)
Theorem igethdr_close_okA_proof {rc : runConstT} : igethdr_close_okA LIBA LIBAH.
Proof.
  intros HA m m' d ps LA LBL id h e n c emax nmax cmax LX IOK IAP ABV REC KP.
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full as (SDF & SIF & SDM & SIM & TRF & TFP & TAR & TCE & TBE & TTT).
  exists HA. unfold librepAH in LX. unfold librepAx in *. cbn [d_t d_h d_blocks sd_t].
  destruct LX as (ST & (TRP & SL) & LRL & PRM & SAP & L4 & LH & LP & SWA & ZTI & BAP).
  destruct IOK as (IDP & HIN & VIN & HAH & OPE & OPN & OPC & EMX & ENX & ECX & LE & LN & LC).
  assert (AGx : forall a, 0 <= a < 2^64 -> ~ ihdr_rangeA a -> m' (Mem.wa a) = m (Mem.wa a))
    by (intros a Ha Hn; exact (proj1 (KP a Ha Hn))).
  assert (NBLK : forall a', in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a' -> AddrAU.img_hi <= a').
  { intros a' [(b0 & Hb & Hr)|(b0 & Hb & Hr)].
    - pose proof (ABV b0 ltac:(apply in_or_app; right; exact Hb)). lia.
    - pose proof (ABV b0 ltac:(apply in_or_app; left; apply In_lib_arenaA; exact Hb)). lia. }
  assert (NAR : forall a', AddrAU.img_hi <= a' -> ~ ihdr_rangeA a') by (intros a' Ha'; unfold ihdr_rangeA; lia).
  assert (NSH : forall a', AddrAU.img_hi <= a' -> ~ ihdr_rangeA (shadow_of a')).
  { intros a' Ha'. unfold ihdr_rangeA, shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    pose proof (Z.div_pos a' 8 ltac:(lia) ltac:(lia)). lia. }
  assert (K : forall X cs, rw_cells psegs m X cs -> (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                rw_cells psegs m' X cs).
  { intros X cs RW IN. eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros a Ha0 Ha1. apply AGx; [exact Ha0|].
    pose proof (IN a Ha1) as Sa. unfold statics_rngA, ihdr_rangeA in *. lia. }
  split.
  { destruct ST as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
    split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
      (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
      unfold statics_rngA; lia. }
  split; [split|].
  { apply (ZtLawsPfA.trepA_set_ihdr_ok m m' (d_t d) LA HA id TRP IAP HIN).
    - exists h, e, n, c, emax, nmax, cmax, (repeat (Z_to_bv 8 0) 4).
      split; [exact (c4zero_cb4S _ _ _ _ _ _ _ _ _ REC)|]. split; [reflexivity|].
      change (zt_ihdr (zt_set_ihdr (d_t d) id)) with id. rewrite (proj2 (Z.eqb_neq id 0)) by lia. cbv beta iota zeta.
      exact (conj HIN (conj HAH (conj OPE (conj OPN (conj OPC (conj EMX (conj ENX (conj ECX (conj LE (conj LN LC)))))))))).
    - intros a Ha (Ht & Hn). exact (KP a Ha Hn). }
  { intros i Hi. specialize (SL i Hi). destruct SL as (Kd & HPp & R). split; [exact Kd|]. split; [exact HPp|].
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try exact I.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
      eapply LibRepAP.bytes_keepA; [exact BY|]. intros a Ha0 Ha. apply AGx; [exact Ha0|]. apply NAR, NBLK. right.
      eapply LibRepAP.in_lib_arenaA_bytes; [exact IA|]. rewrite LibRepAP.length_to_bytesA in Ha. exact Ha.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
      eapply LibRepAP.bytes_keepA; [exact BY|]. intros a Ha0 Ha. apply AGx; [exact Ha0|]. apply NAR, NBLK. right.
      eapply LibRepAP.in_lib_arenaA_bytes; [exact IA|]. rewrite LibRepAP.length_to_bytesA in Ha. exact Ha.
    - destruct R as [IA SRd]. split; [exact IA|]. eapply SDF; [exact SRd|].
      intros a Ha0 Ha. apply KP; [exact Ha0|]. unfold with_shadowA in Ha.
      destruct Ha as [[Hs|Hb]|(a' & [Hs|Hb] & ->)].
      + apply NAR, NBLK. right. eapply LibRepAP.in_lib_arenaA_strm; eassumption.
      + apply NAR, NBLK. left. eapply LibRepAP.fp_blksA_in; exact Hb.
      + apply NSH, NBLK. right. eapply LibRepAP.in_lib_arenaA_strm; eassumption.
      + apply NSH, NBLK. left. eapply LibRepAP.fp_blksA_in; exact Hb.
    - destruct R as [IA SRi]. split; [exact IA|]. eapply SIF; [exact SRi|].
      intros a Ha0 Ha. apply KP; [exact Ha0|]. unfold with_shadowA in Ha.
      destruct Ha as [[Hs|Hb]|(a' & [Hs|Hb] & ->)].
      + apply NAR, NBLK. right. eapply LibRepAP.in_lib_arenaA_strm; eassumption.
      + apply NAR, NBLK. left. eapply LibRepAP.fp_blksA_in; exact Hb.
      + apply NSH, NBLK. right. eapply LibRepAP.in_lib_arenaA_strm; eassumption.
      + apply NSH, NBLK. left. eapply LibRepAP.fp_blksA_in; exact Hb. }
  split; [exact LRL|]. split; [exact PRM|]. split; [exact SAP|].
  split; [exact L4|]. split; [exact LH|]. split; [exact LP|]. split; [exact SWA|].
  split; [exact (ztinv_set_ihdrS d id ZTI VIN)| exact BAP].
Qed.
