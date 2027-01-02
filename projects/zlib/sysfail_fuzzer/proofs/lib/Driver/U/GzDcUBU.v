(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU AddrUS SchedRepSU ArmStmtSU RDriver_iface RMalloc_iface
  RMallocRep RHeapHdr4Proof GzDcTCU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtZcEQWU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ZCPREU rc D T :=
  (@GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
     GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U D T).
#[local] Abbreviation RCLP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
#[local] Abbreviation RCLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range.
#[local] Abbreviation RALS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static.
#[local] Abbreviation RLIBC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC.
#[local] Abbreviation RCTX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX.
#[local] Abbreviation RERRNO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO.
#[local] Abbreviation RSSP_GUARD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD.
#[local] Abbreviation RGOT_SSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP.

 
Lemma range_side : forall b n X Y, 0 < n -> X < Y -> (forall a, b <= a < b + n -> ~ (X <= a < Y)) ->
  b + n <= X \/ Y <= b.
Proof.
  intros b n X Y Hn HXY H. destruct (Z_le_gt_dec (b + n) X) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec Y b) as [L2|L2]; [right; exact L2|].
  exfalso. apply (H (Z.max b X)); lia.
Qed.

 
Lemma blk_argmax_or : forall (LBx : list block) (x : Z),
  (forall k, In k LBx -> ~ (blk_addr k <= x < blk_addr k + blk_size k)) \/
  exists k, In k LBx /\ blk_addr k <= x < blk_addr k + blk_size k
    /\ forall k', In k' LBx -> blk_addr k' <= x < blk_addr k' + blk_size k' ->
         blk_addr k' + blk_size k' <= blk_addr k + blk_size k.
Proof.
  intros LBx x. induction LBx as [|h t IH].
  - left. intros k [].
  - assert (Dh : {blk_addr h <= x < blk_addr h + blk_size h} + {~ (blk_addr h <= x < blk_addr h + blk_size h)}).
    { destruct (Z_le_gt_dec (blk_addr h) x); destruct (Z_lt_ge_dec x (blk_addr h + blk_size h));
        [left; lia| right; lia| right; lia| right; lia]. }
    destruct IH as [N|(k & Hk & Rk & Mk)]; destruct Dh as [Ch|Ch].
    + right. exists h. split; [left; reflexivity|]. split; [exact Ch|].
      intros k' [<-|Hk'] Rk'; [lia| exfalso; exact (N k' Hk' Rk')].
    + left. intros k [<-|Hk']; [exact Ch| exact (N k Hk')].
    + destruct (Z_le_gt_dec (blk_addr h + blk_size h) (blk_addr k + blk_size k)) as [L|L].
      * right. exists k. split; [right; exact Hk|]. split; [exact Rk|].
        intros k' [<-|Hk'] Rk'; [exact L| exact (Mk k' Hk' Rk')].
      * right. exists h. split; [left; reflexivity|]. split; [exact Ch|].
        intros k' [<-|Hk'] Rk'; [lia| pose proof (Mk k' Hk' Rk'); lia].
    + right. exists k. split; [right; exact Hk|]. split; [exact Rk|].
      intros k' [<-|Hk'] Rk'; [exfalso; exact (Ch Rk')| exact (Mk k' Hk' Rk')].
Qed.

 
Lemma user_buf_factsU : forall {rc : runConstT} (Dz T : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
    (ra sp tp : word) (fc : bv 32) (lo B b n : Z),
  ZCPREU rc Dz T m st d LB LBL ra sp tp fc lo B -> 96 <= Dz -> 0 < n ->
  (forall a, GzReadP.in_buf b n a -> (a < bv_unsigned sp - Dz \/ bv_unsigned sp <= a) /\ a < B) ->
  (forall a, GzReadP.in_buf b n a -> RCLP (LB ++ LBL) (bv_unsigned sp) a) ->
  (forall a, GzReadP.in_buf b n a -> ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) ->
  (forall m1 m2 : mem, GzCallConcU.gzc_prelro0U m1 ->
     (forall x : word, ~ GzReadP.in_buf b n (bv_unsigned x) -> m2 x = m1 x) -> GzCallConcU.gzc_prelro0U m2) ->
  0 < b /\ b + n <= B
  /\ ((b + n <= AddrUS.img_lo \/ AddrUS.img_hi <= b) \/ ZiStmtZcEQWU.zi_out_rw_ok b n)
  /\ RCLR (LB ++ LBL) (bv_unsigned sp + -96) b n.
Proof.
  intros rc Dz T m st d LB LBL ra sp tp fc lo B b n PRE HDz Hn HW HC HX HPR.
  pose proof PRE as [DP XP].
  destruct DP as (RHP & _ & _ & _ & HSPB & (_ & _ & Hlo & _) & _ & _ & HAT & _).
  destruct XP as (Etp & _ & _ & _ & B47 & PRL & _).
  pose proof (@ATOP_lo rc) as AL.
  assert (Hb : GzReadP.in_buf b n b) by (unfold GzReadP.in_buf; lia).
  assert (HbE : GzReadP.in_buf b n (b + n - 1)) by (unfold GzReadP.in_buf; lia).
  destruct (HW _ HbE) as (_ & HeB).
  assert (BLK : forall k, In k (LB ++ LBL) -> 0 < blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP
                /\ (blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi + 4 <= blk_addr k)).
  { intros k Hk. pose proof (GzCallConcU.gzc_rheap_posU st _ m k RHP Hk) as P1.
    destruct (GzCallConcU.gzc_rheap_belowU st _ m k RHP Hk) as (B1 & B2 & B3).
    pose proof (GzDcTCU.hhdr_img_cU st _ m k RHP Hk) as IMG.
    split; [exact P1|]. split; [exact B2|]. split; [exact B3| exact IMG]. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr, Malloc_iface.in_block in HC.
  destruct (HC b Hb) as [HS|[((HI1 & HI2) & HI3)|(k0 & Hk0 & Hk1 & Hk2)]].
  -  
    split; [lia|]. split; [lia|]. split; [left; right; lia|]. left. lia.
  -  
    assert (E2 : b + n <= AddrUS.img_hi).
    { destruct (Z_le_gt_dec (b + n) AddrUS.img_hi) as [L|L]; [exact L|]. exfalso.
      assert (Ha0 : GzReadP.in_buf b n AddrUS.img_hi) by (unfold GzReadP.in_buf; lia).
      destruct (HC _ Ha0) as [H|[((H1 & H2) & H3)|(k & Hk & K1 & K2)]]; [lia| lia|].
      destruct (BLK k Hk) as (_ & _ & _ & [I|I]); lia. }
    assert (NR : forall a, b <= a < b + n -> ~ RALS a).
    { intros a Ha. destruct (HC a ltac:(unfold GzReadP.in_buf; lia)) as [H|[((H1 & H2) & H3)|(k & Hk & K1 & K2)]];
        [lia| exact H3|].
      destruct (BLK k Hk) as (_ & _ & _ & [I|I]); lia. }
    assert (S1 : b + n <= RLIBC \/ RCTX + 928 <= b).
    { apply range_side; [lia| unfold RLIBC, RCTX; lia|]. intros a Ha Hin. apply (NR a Ha). unfold RALS. left. exact Hin. }
    assert (S2 : b + n <= RERRNO \/ RERRNO + 4 <= b).
    { apply range_side; [lia| lia|]. intros a Ha Hin. apply (NR a Ha). unfold RALS. right. left. exact Hin. }
    assert (S3 : b + n <= RSSP_GUARD \/ RSSP_GUARD + 8 <= b).
    { apply range_side; [lia| lia|]. intros a Ha Hin. apply (NR a Ha). unfold RALS. right. right. left. exact Hin. }
    assert (S4 : b + n <= RGOT_SSP \/ RGOT_SSP + 8 <= b).
    { apply range_side; [lia| lia|]. intros a Ha Hin. apply (NR a Ha). unfold RALS. right. right. right. exact Hin. }
    assert (S5 : b + n <= AddrUS.d_aef_ext \/ AddrUS.d_aef_ext_len + 8 <= b).
    { apply range_side; [lia| lia|]. intros a Ha Hin. apply (HX a ltac:(unfold GzReadP.in_buf; lia)).
      unfold GzCallP.gz_xsys. right. right. unfold SchedRepSU.sched_fpSU, PAEF_BLOCK, PAEF_EXT. lia. }
     
    assert (NPL : ~ (AddrUS.seg2_lo <= b < AddrUS.a___init_ssp_1)).
    { intros Hin.
      set (m2 := fun x : word => if Z.eq_dec (bv_unsigned x) b then Some (Z_to_bv 8 0) else m x).
      assert (P2 : GzCallConcU.gzc_prelro0U m2).
      { apply (HPR m m2 PRL). intros x Hx. unfold m2. destruct (Z.eq_dec (bv_unsigned x) b) as [E|E]; [|reflexivity].
        exfalso. apply Hx. unfold GzReadP.in_buf. lia. }
      unfold ArmStmtSU.prelro_cells0 in P2.
      specialize (P2 b ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI; lia)).
      unfold m2 in P2. rewrite unsigned_lit in P2 by lia.
      destruct (Z.eq_dec b b) as [_|NE]; [discriminate P2| exact (NE eq_refl)]. }
    pose proof (NR b ltac:(lia)) as NRb. unfold RALS, RGOT_SSP in NRb.
    split; [lia|]. split; [lia|].
    split.
    { right. unfold ZiStmtZcEQWU.zi_out_rw_ok.
      unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in S1, S2, S3, S4. lia. }
    right. left. split; [exact HI1|]. split; [exact E2|]. split; [exact S1|]. split; [exact S2|]. split; [exact S3| exact S4].
  -  
    destruct (blk_argmax_or (LB ++ LBL) b) as [N|(k & Hk & Rk & Mk)]; [exfalso; exact (N k0 Hk0 (conj Hk1 Hk2))|].
    destruct (BLK k Hk) as (KP & KS & KB & KI).
    assert (E3 : b + n <= blk_addr k + blk_size k).
    { destruct (Z_le_gt_dec (b + n) (blk_addr k + blk_size k)) as [L|L]; [exact L|]. exfalso.
      assert (Ha0 : GzReadP.in_buf b n (blk_addr k + blk_size k)) by (unfold GzReadP.in_buf; lia).
      destruct (HC _ Ha0) as [H|[((H1 & H2) & H3)|(k' & Hk' & K1 & K2)]].
      - lia.
      - destruct KI; lia.
      - assert (Nk : k' <> k) by (intros ->; lia).
        destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RHeapHdr4Proof.rheap_hdr4_spec st (LB ++ LBL) m k' RHP Hk') k Hk (fun E => Nk (eq_sym E)))
          as [D|D]; [lia|].
        pose proof (Mk k' Hk' ltac:(lia)). lia. }
    split; [lia|]. split; [lia|]. split; [left; destruct KI; [left| right]; lia|].
    right. right. exists k. split; [exact Hk| lia].
Qed.
