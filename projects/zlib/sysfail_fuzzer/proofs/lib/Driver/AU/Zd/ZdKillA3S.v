(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP KillKitSA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdKillA2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).

Section KeepK.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinvA : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

  Lemma lb_LA_LBLA : forall F (LA LBL : list ablk3) b, In b LA -> In (to_ablock b) (LBa F LA LBL).
  Proof. intros. apply In_LBa_l. apply in_or_app; right; apply in_or_app; left. assumption. Qed.
  Lemma lb_LBL_LBLA : forall F (LA LBL : list ablk3) b, In b LBL -> In (to_ablock b) (LBa F LA LBL).
  Proof. intros. apply In_LBa_l. apply in_or_app; right; apply in_or_app; right. assumption. Qed.
  Lemma pay_LA : forall (LA : list ablk3) b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> In b LA.
  Proof. intros LA b H. apply In_lib_arenaA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub. exact H. Qed.

  Lemma kill_keepsA : forall (F : actxA) RNG RNG' st st' (m m' : mem) (LA LBL LBL' : list ablk3) (sp : Z) (d : DS)
      (ps : list Z) (HA : Z -> option Z) (ni : nat) (F0 : list N) (pv : Z) (bz : ablk3) (X : Z -> Prop),
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> AHEAPa (ac_L F) RNG' st' (LBa F LA LBL') m' -> incl LBL' LBL ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL') sp a -> ~ X a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    (forall a, X a -> pv <= a < pv + 112) ->
    In bz LA -> pv = ab3_addr bz + 16 -> pv + 112 <= ab3_addr bz + ab3_size bz ->
    librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m d ps LA LBL HA ->
    (ni < 16)%nat -> ((exists z ds, h_p (nth ni (d_h d) h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth ni (d_h d) h_empty) = Some (ZO_inf z st))) -> nth ni ps 0 = pv ->
    keepsA m m' (lib_fineA tfpA (sd_blocks (hclr (N.of_nat ni) d) (bremsA F0 (d_blocks d))) (set_nth ni ps 0) LA LBL' HA).
  Proof.
    intros F RNG RNG' st st' m m' LA LBL LBL' sp d ps HA ni F0 pv bz X HP HP' INC ZP XIN INZ EPV ZSZ LX Hni LPi EPi.
    destruct LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (lb_LA_LBLA F LA LBL' bz INZ) as IZ'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' IZ') as (BZ0 & _ & BZT).
    cbn in BZ0, BZT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BZ0.

    assert (APZ : forall blk, In (to_ablock blk) (LBa F LA LBL') -> to_ablock blk <> to_ablock bz ->
                  forall a, ab3_addr blk <= a < ab3_addr blk + ab3_size blk -> ~ (pv <= a < pv + 112)).
    { intros blk IN NE a Ha Hx.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP' IN IZ' NE) as DJ.
      destruct blk as [[p A] n]. destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size, to_ablock in *. cbn in *. lia. }

    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP') as ND.
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL' -> to_ablock b1 <> to_ablock b2).
    { intros b1 b2 H1 H2. pose proof ND as ND2. unfold LBa in ND2. apply NoDup_app_remove_r in ND2.
      rewrite !map_app in ND2. apply NoDup_app_remove_l in ND2.
      intros E. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.nodup_app_disjA _ _ (to_ablock b1) ND2); [apply in_map; exact H1| rewrite E; apply in_map; exact H2]. }

    assert (KCI : forall a, 0 <= a < 2^64 -> A_DSLC_LO <= a < A_DSLC_HI ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)).
    { intros a Ha Hd. destruct ACI_DSLC as (iv & IN & Lv & Hv).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
      apply ZP; [exact Ha| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. pose proof (XIN a Xa) as XR. unfold ab3_addr in EPV. lia. }

    assert (KAR : forall blk a, In blk LA -> to_ablock blk <> to_ablock bz -> 0 <= a < 2^64 ->
                  ab3_addr blk <= a < ab3_addr blk + ab3_size blk ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)).
    { intros blk a INb NE Ha Hr. pose proof (lb_LA_LBLA F LA LBL' blk INb) as INb'.
      apply ZP; [exact Ha| right; right; left; exists (to_ablock blk); split; [exact INb'| destruct blk as [[??]?]; exact Hr]|].
      intros Xa. exact (APZ blk INb' NE a Hr (XIN a Xa)). }

    assert (KLB : forall blk a, In blk LBL' -> 0 <= a < 2^64 -> ab3_addr blk <= a < ab3_addr blk + ab3_size blk ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)).
    { intros blk a INb Ha Hr. pose proof (lb_LBL_LBLA F LA LBL' blk INb) as INb'.
      apply ZP; [exact Ha| right; right; left; exists (to_ablock blk); split; [exact INb'| destruct blk as [[??]?]; exact Hr]|].
      intros Xa. apply (APZ blk INb' (fun E => LALBL bz blk INZ INb (eq_sym E)) a Hr (XIN a Xa)). }

    assert (KSH : forall blk a', In (to_ablock blk) (LBa F LA LBL) -> In (to_ablock blk) (LBa F LA LBL') ->
                  ab3_addr blk <= a' < ab3_addr blk + ab3_size blk ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegsAUS m (Mem.wa (shadow_of a')) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' I1 I2 Hr. unfold to_ablock, ab3_addr, ab3_size in *. cbn [fst snd] in *.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP I1 HP' I2 Hr) as [E W].
      split; [exact E| intros _; exact W]. }

    assert (OTH : forall j blk, (j < 16)%nat -> j <> ni -> h_p (nth j (d_h d) h_empty) <> None ->
                  nth j ps 0 = ab3_addr blk + 16 -> to_ablock blk <> to_ablock bz).
    { intros j blk Hj NE LJ EJ E. apply (DW j ni Hj Hni NE LJ).
      - intros E0. destruct LPi as [(z0 & ds0 & E1)|(z0 & st0 & E1)]; rewrite E0 in E1; discriminate E1.
      - intros [_ (fd0 & E0)]. destruct LPi as [(z0 & ds0 & E1)|(z0 & st0 & E1)]; rewrite E0 in E1; discriminate E1.
      - rewrite EJ, EPi, EPV. destruct blk as [[??]?]. destruct bz as [[??]?]. unfold to_ablock, ab3_addr in *.
        cbn in *. injection E. intros. lia. }
    intros a Ha HF. unfold lib_fineA in HF.
    replace (d_t (sd_blocks (hclr (N.of_nat ni) d) (bremsA F0 (d_blocks d)))) with (d_t d) in HF by (destruct d; reflexivity).
    replace (d_blocks (sd_blocks (hclr (N.of_nat ni) d) (bremsA F0 (d_blocks d)))) with (bremsA F0 (d_blocks d)) in HF
      by (destruct d; reflexivity).
    replace (d_h (sd_blocks (hclr (N.of_nat ni) d) (bremsA F0 (d_blocks d)))) with (set_nth ni (d_h d) h_empty) in HF
      by (destruct d; cbn; rewrite ?set_nthN_set_nth, ?Nat2N.id; reflexivity).
    destruct HF as [HS|[HT|(j & Hj & HSF)]].
    - apply KCI; [exact Ha| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.statics_rngA_dslc a HS)].
    - destruct (TFP _ _ _ _ _ TR HT) as [HI|(b & Hb & Hr)].
      + apply KCI; [exact Ha| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.ihdr_rangeA_dslc a HI)].
      + pose proof (In_lib_arenaA b LA Hb) as HbL.
        apply ZP; [exact Ha| right; right; left; exists (to_ablock b); split; [exact (lb_LA_LBLA F LA LBL' b HbL)| destruct b as [[??]?]; exact Hr]|].
        intros Xa. apply (AP ni a Hni LPi); [rewrite EPi; unfold fp_strmA; exact (XIN a Xa)| exact HT].
    - destruct (Nat.eq_dec j ni) as [->|NE].
      + rewrite !nth_set_nth_same in HSF by lia. cbn in HSF. destruct HSF.
      + rewrite nth_set_nth_other in HSF by exact NE. rewrite nth_set_nth_other in HSF by exact NE.
        specialize (SL j Hj). destruct SL as (Kd & HPj & Rj).
        unfold slot_fpA in HSF.
        destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z1 ds1|z1 st1|g1|fd1]|] eqn:Ej; try (destruct HSF; fail).
        * destruct Rj as (_ & _ & (blk & INB & EPj & SZj)). pose proof (pay_LA LA blk INB) as INB'.
          assert (NEb : to_ablock blk <> to_ablock bz) by (apply (OTH j blk Hj NE); [rewrite Ej; discriminate| exact EPj]).
          apply (KAR blk a INB' NEb Ha). unfold zlength in *. lia.
        * destruct Rj as (_ & _ & (blk & INB & EPj & SZj)). pose proof (pay_LA LA blk INB) as INB'.
          assert (NEb : to_ablock blk <> to_ablock bz) by (apply (OTH j blk Hj NE); [rewrite Ej; discriminate| exact EPj]).
          apply (KAR blk a INB' NEb Ha). unfold zlength in *. lia.
        * destruct Rj as ((blk & INB & EPj & SZj) & _). pose proof (pay_LA LA blk INB) as INB'.
          assert (NEb : to_ablock blk <> to_ablock bz) by (apply (OTH j blk Hj NE); [rewrite Ej; discriminate| exact EPj]).
          unfold with_shadowA in HSF. destruct HSF as [[Hs|Hb]|(a' & [Hs|Hb] & ->)].
          -- apply (KAR blk a INB' NEb Ha). unfold fp_strmA in Hs. lia.
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KLB blk' a INL Ha Hr).
          -- apply (KSH blk a' (lb_LA_LBLA F LA LBL blk INB') (lb_LA_LBLA F LA LBL' blk INB')). unfold fp_strmA in Hs. lia.
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KSH blk' a' (lb_LBL_LBLA F LA LBL blk' (INC _ INL)) (lb_LBL_LBLA F LA LBL' blk' INL) Hr).
        * destruct Rj as ((blk & INB & EPj & SZj) & _). pose proof (pay_LA LA blk INB) as INB'.
          assert (NEb : to_ablock blk <> to_ablock bz) by (apply (OTH j blk Hj NE); [rewrite Ej; discriminate| exact EPj]).
          unfold with_shadowA in HSF. destruct HSF as [[Hs|Hb]|(a' & [Hs|Hb] & ->)].
          -- apply (KAR blk a INB' NEb Ha). unfold fp_strmA in Hs. lia.
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KLB blk' a INL Ha Hr).
          -- apply (KSH blk a' (lb_LA_LBLA F LA LBL blk INB') (lb_LA_LBLA F LA LBL' blk INB')). unfold fp_strmA in Hs. lia.
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KSH blk' a' (lb_LBL_LBLA F LA LBL blk' (INC _ INL)) (lb_LBL_LBLA F LA LBL' blk' INL) Hr).
        * unfold with_shadowA in HSF. destruct HSF as [Hb|(a' & Hb & ->)].
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KLB blk' a INL Ha Hr).
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KSH blk' a' (lb_LBL_LBLA F LA LBL blk' (INC _ INL)) (lb_LBL_LBLA F LA LBL' blk' INL) Hr).
  Qed.
End KeepK.
