(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_infwX6.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6 case R, EXT = A_infwJRx.infw_exitA,           ): EXT's helper facts.
   - The stream's objects lie in blocks of the caller's list (a grant of the block map, or a block of LB ++ LBL).
   - The result state's ranges and placement from the carrier (DU/Zi/ZiInflCarU's isk_ranges_of_car / isk_inv_of_car,
     for ZiRepA's ASan placement).
   - The live blocks' places (A_infwX4.hblA) from AHEAP at m': heap blocks by AI_block, fake frames by FFA in the fake
     region, which the statement places in client memory; apart from the hbuf frame (disjointness) and its slot flag
     (FFA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateInv InflateCarDef.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflCarU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).
Local Notation aptrA := AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** ** the objects' blocks *)
Lemma bmapA_InX : forall bl LBL b (blk : ablk3), LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (b' =? b)%N; [injection H as ->; left; reflexivity| right; eapply IH; exact H].
Qed.

Lemma inblk_of_grant : forall bl (LB LBL : list ablk3) (FK : list ABase.ablock) F hdr b P n,
  ZRepA.grant_atA hdr (LibRepA.bmapA bl LBL) b P n -> 0 <= hdr ->
  A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) P n.
Proof.
  intros bl LB LBL FK F hdr b P n (blk & Eb & EP & EN) H0.
  exists (to_ablock blk). split.
  - right. apply in_or_app. left. apply in_map. apply in_or_app. right. exact (bmapA_InX _ _ _ _ Eb).
  - unfold to_ablock. cbn [ABase.ab_addr ABase.ab_size]. lia.
Qed.

Lemma inblk_of_blocks : forall (LB LBL : list ablk3) (FK : list ABase.ablock) F P n,
  A_infwStmt.in_blocksA (LB ++ LBL) P n -> A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) P n.
Proof.
  intros LB LBL FK F P n (b & Hb & B1 & B2). exists (to_ablock b). split.
  - right. apply in_or_app. left. apply in_map. exact Hb.
  - unfold to_ablock, ab3_addr, ab3_size in *. cbn [ABase.ab_addr ABase.ab_size]. lia.
Qed.

(** ** the result state from the carrier *)
Lemma isk_rangesA_of_car : forall s, InflateCarDef.CAR s -> ZiRepA.isk_rangesA s.
Proof. intros s H. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiInflCarU.isk_ranges_of_car s H). Qed.

Lemma isk_invA_of_car : forall s s0 S W pv, InflateCarDef.CAR s -> ZiRepA.isk_invA s0 S W pv ->
  is_window_blk s = is_window_blk s0 -> arr_len (is_window s) = arr_len (is_window s0) -> ZiRepA.isk_invA s S W pv.
Proof.
  intros s s0 S W pv CR IV EWB EWL.
  pose proof CR as (((SR & _ & WN) & SI & _) & _ & WB15 & _).
  unfold InflateInv.SRNGq in SR. unfold InflateInv.sinv in SI. cbv zeta in SI.
  cbn [iset_head is_mode is_wbits is_wsize is_whave is_wnext is_window is_window_blk] in SR, SI, WN.
  destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & A9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & A34 & _).
  destruct SI as (S1 & S2 & _).
  unfold ZiRepA.isk_invA in *. destruct IV as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & V10 & V11).
  split; [exact V1|]. split; [exact V2|]. split; [exact V3|]. split; [exact V4|]. split; [exact V5|]. split; [exact V6|].
  split; [rewrite EWB; exact V7|].
  split.
  { intros HW. destruct (V8 HW) as (_ & _ & P1 & P2 & P3 & P4).
    assert (NB : is_window_blk s <> None) by (rewrite EWB; intros E; apply HW; apply (proj2 V7); exact E).
    destruct (is_window_blk s) as [b|]; [| exfalso; apply NB; reflexivity]. destruct WN as (WL & _).
    split; [lia|]. split; [exact WL|]. rewrite EWL. split; [exact P1|]. split; [exact P2|]. split; [exact P3 | exact P4]. }
  split.
  { destruct (is_window_blk s) as [b|] eqn:EB.
    - destruct WN as (WL & [WS|WS]); [left; exact WS| right].
      split; [intros W0; apply (proj1 V7) in W0; rewrite <- EWB in W0; discriminate W0| rewrite WL; exact WS].
    - left. exact (proj2 WN). }
  split; [intros _; lia| exact A34].
Qed.

(** ** the live blocks' places *)
Section Hbl.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.

  Lemma x_hbl : forall L RNG st (LBk : list ABase.ablock) (m : word -> option byte) F,
    AMalloc_iface.AHEAP AI L RNG st (FKBo0 F :: LBk) m ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    A_infwX4.hblA LBk F (AFake_iface.fflag L 0 F).
  Proof using FFA.   (*           R-pin (            (b)): the list its proof uses *)
    intros L RNG st LBk m F HP FKB b Hb.
    pose proof (AMalloc_iface.AI_block_bounds AI L RNG st _ m b HP (or_intror Hb)) as (B0 & B1 & B2).
    pose proof (FFA L RNG st (FKBo0 F :: LBk) m 0 F (AFake_iface.fk_fsize 0) HP (or_introl eq_refl))
      as (_ & _ & _ & _ & FAP & _ & _ & _ & _).
    pose proof (AMalloc_iface.AI_layout AI L RNG st _ m HP) as (_ & _ & _ & _ & _ & _ & _ & LF).
    pose proof (AMalloc_iface.AI_blocks_nodup AI L RNG st _ m HP) as ND.
    assert (NE : FKBo0 F <> b) by (intros E; subst b; inversion ND as [|? ? NIN _]; exact (NIN Hb)).
    pose proof (AMalloc_iface.AI_blocks_disjoint AI L RNG st _ m (FKBo0 F) b HP (or_introl eq_refl) (or_intror Hb) NE)
      as DJ.
    cbn [ABase.ab_addr ABase.ab_size] in DJ. unfold AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 0)) with 64 in DJ.
    split; [| split; [exact B1| split; [exact B2| split; [lia | exact (FAP b (or_intror Hb))]]]].
    destruct b as [k A n]. cbn [ABase.ab_addr ABase.ab_size] in *.
    destruct k as [p | c].
    - pose proof (AMalloc_iface.AI_block AI L RNG st _ m p A n HP (or_intror Hb)) as (_ & (BK & _) & _).
      exact BK.
    - pose proof (FFA L RNG st (FKBo0 F :: LBk) m c A n HP (or_intror Hb)) as (_ & _ & _ & _ & _ & _ & _ & P1 & P2).
      unfold ABase.ablk in *. lia.
  Qed.
End Hbl.
