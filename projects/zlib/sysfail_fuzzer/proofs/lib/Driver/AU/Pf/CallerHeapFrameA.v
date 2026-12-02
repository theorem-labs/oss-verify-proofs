(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU ShadowA LayoutA SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ZlibCallerBytesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface.
Import ListNotations. Local Open Scope Z_scope.
Module Alloc := AMalloc_iface.
Module Block := ABase.

#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation footprint := ExecF.footprint.
Section Frame.
Context {rc:runConstT} (F:actxA) (R:footprint) (s:PStateA) (m:mem)
  (LA LBL:list (aptrA*Z*Z)) (sp:Z) (X kept:Z->Prop).
Local Notation CI := (Alloc.aci AI).
Local Notation LB := (LBa F LA LBL).
Hypotheses (site:actx_siteA F) (floor:ac_lo F<=sp)
  (heap:Alloc.AHEAP AI (ac_L F) R (psa_m s) LB m)
  (located:forall x, X x ->
      (exists b, In b LA /\ ab3_addr b+16<=x<ab3_addr b+ab3_size b) \/
      (exists b, In b LBL /\ ab3_addr b<=x<ab3_addr b+ab3_size b))
  (outside:forall x,0<=x<2^64 -> Alloc.aclient_addr CI LB sp x -> ~X x -> kept x).

Local Lemma place x : X x ->
  exists b,In b (LA++LBL) /\ ab3_addr b<=x<ab3_addr b+ab3_size b.
Proof.
  intros hx;destruct (located x hx) as [(b & member & bounds)|(b & member & bounds)];
    exists b;split;[apply in_or_app;now left|lia|apply in_or_app;now right|exact bounds].
Qed.



Local Lemma covered : ZdKillCloseAS.call_X_okLA [] (LA++LBL) X.
Proof. intros x hx;right;right;exact (place x hx). Qed.

Local Lemma allocated b : In b (LA++LBL) -> In (to_ablock b) LB.
Proof. intros hb;apply In_LBa_l,in_or_app;now right. Qed.

Local Lemma live_byte b x : In b LB -> Block.ab_addr b<=x<Block.ab_addr b+Block.ab_size b ->
  ~X x -> kept x.
Proof.
  intros member at_byte no_write.
  destruct (Alloc.AI_block_bounds AI _ _ _ _ _ _ heap member) as (low & _ & top).
  apply outside;[unfold Block.AIMG_HI in low;pose proof (@ATOP_hi rc);lia| |exact no_write].
  right;right;left;now exists b.
Qed.

Local Lemma apart_byte k b x : In k LB -> In b (LA++LBL) -> k<>to_ablock b ->
    Block.ab_addr k<=x<Block.ab_addr k+Block.ab_size k ->
    ~ (ab3_addr b<=x<ab3_addr b+ab3_size b).
Proof.
  intros live member diff inside there.
  pose proof (blkA_disjoint AI _ _ _ F LA LBL m k (to_ablock b) heap live (allocated b member) diff) as sep.
  destruct b as [[p base] size];change (base<=x<base+size) in there.
  change (Block.ab_addr k+Block.ab_size k<=base \/ base+size<=Block.ab_addr k) in sep. lia.
Qed.

Local Lemma private_byte k x : In k LB -> Block.ab_addr k<=x<Block.ab_addr k+Block.ab_size k ->
  (forall b,In b (LA++LBL) -> k<>to_ablock b) -> kept x.
Proof.
  intros live bounds disjoint. apply (live_byte k x live bounds).
  intros hx;destruct (place x hx) as (b & member & inside).
  exact (apart_byte k b x live member (disjoint b member) bounds inside).
Qed.

Lemma image_of x : Block.in_ranges CI x -> kept x.
Proof.
  intros (iv & member & at_byte).
  pose proof (Alloc.AI_aci_img AI iv member) as high.
  pose proof (Alloc.AI_aci_lo AI iv member) as low.
  apply outside;[unfold Block.AIMG_HI in high;lia|right;left;now exists iv|].
  intros hx;destruct (place x hx) as (b & allocated_b & inside).
  pose proof (proj1 (Alloc.AI_block_bounds AI _ _ _ _ _ _ heap (allocated b allocated_b))) as start.
  change (Block.AIMG_HI<=ab3_addr b) in start. lia.
Qed.

Lemma regions_of :
  (forall x,sp<=x<2^47 -> kept x) /\
  (forall x,Block.in_ranges CI x -> ~A_hookStmt.hook_XA x -> ~(RERRNO_A<=x<RERRNO_A+4) -> kept x) /\
  (forall x, ATOP<=x<2^47 \/ Block.in_ranges CI x \/ Block.in_fake LB x -> kept (shadow_of x)) /\
  (forall x,V_A F<=x<V_A F+SAU_V_SIZE -> kept x) /\
  (forall x,ab3_addr (ac_buf F)<=x<ab3_addr (ac_buf F)+ab3_size (ac_buf F) -> kept x) /\
  (forall b x, In b LA -> 16<=ab3_size b -> ab3_addr b<=x<ab3_addr b+16 -> kept x).
Proof.
  pose proof site as (_ & reserved & _ & _ & _ & _ & buf & _ & _ & _ & (cl & vm & extent) & _).
  pose proof (Alloc.AI_blocks_nodup AI _ _ _ _ _ heap) as unique.
  pose proof (@ATOP_lo rc) as atop_low. pose proof (@ATOP_hi rc) as atop_high.
  split.
  - intros x bounds. apply outside;[lia|now left|].
    intros hx;pose proof (ZdKillCloseAS.x_lt_atop AI F R s [] (LA++LBL) m X heap covered x hx);lia.
  - split;[intros x member _ _;now apply image_of|]. split.
    + intros x domain. assert (bounds:0<=x<2^47).
      { destruct domain as [st|[(iv & hi & inside)|(class & base & size & member & inside)]];[lia| |].
        - pose proof (Alloc.AI_aci_img AI iv hi) as top. pose proof (Alloc.AI_aci_lo AI iv hi).
          unfold Block.AIMG_HI in top;lia.
        - destruct (Alloc.AI_block_bounds AI _ _ _ _ _ _ heap member) as (top & _ & endp).
          cbn in top,endp;unfold Block.AIMG_HI in top;lia. }
      apply outside.
      * unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia.
      * right;right;right;exists x;split;[exact domain|symmetry;apply KillKitSA.shad_shadow_of].
      * exact (ZdKillCloseAS.x_not_shadow AI F R s [] (LA++LBL) m X heap covered x bounds).
    + split.
      * intros x bounds. set (k:=Block.mkABlock (Block.ABFake cl) (ac_fr F) (AFake_iface.fk_fsize cl)).
        apply (private_byte k x).
        -- apply in_or_app;now right.
        -- unfold k,V_A,SAU_V_OFF in *;cbn [Block.ab_addr Block.ab_size];lia.
        -- intros [[p base] size] _ diff;discriminate diff.
      * split.
        -- intros x bounds. apply (private_byte (to_ablock (ac_buf F)) x).
           ++ apply In_LBa_l,in_or_app;now left.
           ++ exact bounds.
           ++ intros b member. unfold LBa in unique. rewrite map_app,<-app_assoc in unique.
              eapply nodup_app_neq;[exact unique|now apply in_map|].
              apply in_or_app;left;now apply in_map.
        -- intros b x member enough head.
           assert (live:In (to_ablock b) LB) by (apply allocated,in_or_app;now left).
           assert (inside:Block.ab_addr (to_ablock b)<=x<Block.ab_addr (to_ablock b)+Block.ab_size (to_ablock b))
             by (change (ab3_addr b<=x<ab3_addr b+ab3_size b);lia).
           apply (live_byte _ _ live inside). intros hx;destruct (located x hx) as [(q & qlive & range)|(q & qlive & range)].
           ++ destruct (Z.eq_dec (ab3_addr b) (ab3_addr q)) as [equal|distinct];[lia|].
              apply (apart_byte (to_ablock b) q x live (in_or_app _ _ _ (or_introl qlive))).
              ** intros eq;apply distinct;exact (f_equal Block.ab_addr eq).
              ** exact inside.
              ** lia.
           ++ apply (apart_byte (to_ablock b) q x live (in_or_app _ _ _ (or_intror qlive)));[|exact inside|exact range].
              unfold LBa in unique. apply NoDup_app_remove_r in unique.
              rewrite map_app in unique. apply NoDup_app_remove_l in unique. rewrite map_app in unique.
              eapply nodup_app_neq;[exact unique|now apply in_map|now apply in_map].
Qed.
End Frame.

Definition image {rc:runConstT} F R s m m' LA LBL sp X :=
  image_of F R s m LA LBL sp X (ZlibCallerBytesA.kept m m').

Definition regions {rc:runConstT} F R s m m' LA LBL sp X :=
  regions_of F R s m LA LBL sp X (ZlibCallerBytesA.kept m m').
