(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (ASan deflate, deflateEnd's kill, layer 2 part 3,           ): [kill_keepsA], the fine footprint of the
   representation after the kill (ZdKillA2.lib_fineA at the D-state with slot i cleared and its ids freed) is kept from
   the entry memory to the exit memory of a call that keeps every client address of the heap list after it but a set X
   inside the victim's z_stream:
   - dsl.c's statics and the ihdr are client image data (ACI_DSLC), below the heap;
   - the tables' footprint lies in library arena blocks, apart from every live stream's z_stream (strm_tfp_apartA);
   - another live slot's payload or z_stream sits 16 bytes into its own arena block, which is not the victim's
     (slot_words_apartA: the words differ, so the blocks do), and its state blocks are listed after the call;
   - the shadow of every byte of a block listed before and after the call is pinned by the heap
     (A_sitesA.shadow_pin_hbA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).

Section KeepK.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

  Lemma lb_LA_LBLA : forall F (LA LBL : list ablk3) b, In b LA -> In (to_ablock b) (LBa F LA LBL).
  Proof. intros. apply In_LBa_l. apply in_or_app; right; apply in_or_app; left. assumption. Qed.
  Lemma lb_LBL_LBLA : forall F (LA LBL : list ablk3) b, In b LBL -> In (to_ablock b) (LBa F LA LBL).
  Proof. intros. apply In_LBa_l. apply in_or_app; right; apply in_or_app; right. assumption. Qed.
  Lemma pay_LA : forall (LA : list ablk3) b, In b (A_hsiteS.pay_arenaA LA) -> In b LA.
  Proof. intros LA b H. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact H. Qed.

  Lemma kill_keepsA : forall (F : actxA) RNG RNG' st st' (m m' : mem) (LA LBL LBL' : list ablk3) (sp : Z) (d : DS)
      (ps : list Z) (HA : Z -> option Z) (ni : nat) (F0 : list N) (pv : Z) (bz : ablk3) (X : Z -> Prop),
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> AHEAPa (ac_L F) RNG' st' (LBa F LA LBL') m' -> incl LBL' LBL ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL') sp a -> ~ X a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a, X a -> pv <= a < pv + 112) ->
    In bz LA -> pv = ab3_addr bz + 16 -> pv + 112 <= ab3_addr bz + ab3_size bz ->
    librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
    (ni < 16)%nat -> lib_payload (h_p (nth ni (d_h d) h_empty)) = true -> nth ni ps 0 = pv ->
    keepsA m m' (lib_fineA tfpA (sd_blocks (hclr (N.of_nat ni) d) (bremsA F0 (d_blocks d))) (set_nth ni ps 0) LA LBL' HA).
  Proof.
    intros F RNG RNG' st st' m m' LA LBL LBL' sp d ps HA ni F0 pv bz X HP HP' INC ZP XIN INZ EPV ZSZ LX Hni LPi EPi.
    destruct LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (lb_LA_LBLA F LA LBL' bz INZ) as IZ'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' IZ') as (BZ0 & _ & BZT).
    cbn in BZ0, BZT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BZ0.
    (* a listed block other than the victim's misses the victim's z_stream *)
    assert (APZ : forall blk, In (to_ablock blk) (LBa F LA LBL') -> to_ablock blk <> to_ablock bz ->
                  forall a, ab3_addr blk <= a < ab3_addr blk + ab3_size blk -> ~ (pv <= a < pv + 112)).
    { intros blk IN NE a Ha Hx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP' IN IZ' NE) as DJ.
      destruct blk as [[p A] n]. destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size, to_ablock in *. cbn in *. lia. }
    (* the arena's blocks and LBL''s are distinct entries of the heap list *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP') as ND.
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL' -> to_ablock b1 <> to_ablock b2).
    { intros b1 b2 H1 H2. pose proof ND as ND2. unfold LBa in ND2. apply NoDup_app_remove_r in ND2.
      rewrite !map_app in ND2. apply NoDup_app_remove_l in ND2.
      intros E. apply (LibRepAP.nodup_app_disjA _ _ (to_ablock b1) ND2); [apply in_map; exact H1| rewrite E; apply in_map; exact H2]. }
    (* a CI address: kept *)
    assert (KCI : forall a, 0 <= a < 2^64 -> A_DSLC_LO <= a < A_DSLC_HI ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha Hd. destruct ACI_DSLC as (iv & IN & Lv & Hv).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply ZP; [exact Ha| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. pose proof (XIN a Xa) as XR. unfold ab3_addr in EPV. lia. }
    (* a byte of an arena block other than the victim's: kept *)
    assert (KAR : forall blk a, In blk LA -> to_ablock blk <> to_ablock bz -> 0 <= a < 2^64 ->
                  ab3_addr blk <= a < ab3_addr blk + ab3_size blk ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros blk a INb NE Ha Hr. pose proof (lb_LA_LBLA F LA LBL' blk INb) as INb'.
      apply ZP; [exact Ha| right; right; left; exists (to_ablock blk); split; [exact INb'| destruct blk as [[??]?]; exact Hr]|].
      intros Xa. exact (APZ blk INb' NE a Hr (XIN a Xa)). }
    (* a byte of a library block listed after the call: kept *)
    assert (KLB : forall blk a, In blk LBL' -> 0 <= a < 2^64 -> ab3_addr blk <= a < ab3_addr blk + ab3_size blk ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros blk a INb Ha Hr. pose proof (lb_LBL_LBLA F LA LBL' blk INb) as INb'.
      apply ZP; [exact Ha| right; right; left; exists (to_ablock blk); split; [exact INb'| destruct blk as [[??]?]; exact Hr]|].
      intros Xa. apply (APZ blk INb' (fun E => LALBL bz blk INZ INb (eq_sym E)) a Hr (XIN a Xa)). }
    (* the shadow of a byte of a block listed before and after: pinned *)
    assert (KSH : forall blk a', In (to_ablock blk) (LBa F LA LBL) -> In (to_ablock blk) (LBa F LA LBL') ->
                  ab3_addr blk <= a' < ab3_addr blk + ab3_size blk ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' I1 I2 Hr. unfold to_ablock, ab3_addr, ab3_size in *. cbn [fst snd] in *.
      destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP I1 HP' I2 Hr) as [E W].
      split; [exact E| intros _; exact W]. }
    (* another live slot's own arena block is not the victim's *)
    assert (OTH : forall j blk, (j < 16)%nat -> j <> ni -> h_p (nth j (d_h d) h_empty) <> None ->
                  nth j ps 0 = ab3_addr blk + 16 -> to_ablock blk <> to_ablock bz).
    { intros j blk Hj NE LJ EJ E. apply (DW j ni Hj Hni NE LJ).
      - intros E0. rewrite E0 in LPi. discriminate LPi.
      - rewrite EJ, EPi, EPV. destruct blk as [[??]?]. destruct bz as [[??]?]. unfold to_ablock, ab3_addr in *.
        cbn in *. injection E. intros. lia. }
    intros a Ha HF. unfold lib_fineA in HF.
    replace (d_t (sd_blocks (hclr (N.of_nat ni) d) (bremsA F0 (d_blocks d)))) with (d_t d) in HF by (destruct d; reflexivity).
    replace (d_blocks (sd_blocks (hclr (N.of_nat ni) d) (bremsA F0 (d_blocks d)))) with (bremsA F0 (d_blocks d)) in HF
      by (destruct d; reflexivity).
    replace (d_h (sd_blocks (hclr (N.of_nat ni) d) (bremsA F0 (d_blocks d)))) with (set_nth ni (d_h d) h_empty) in HF
      by (destruct d; cbn; rewrite ?set_nthN_set_nth, ?Nat2N.id; reflexivity).
    destruct HF as [HS|[HT|(j & Hj & HSF)]].
    - apply KCI; [exact Ha| exact (LibRepAP.statics_rngA_dslc a HS)].
    - destruct (TFP _ _ _ _ _ TR HT) as [HI|(b & Hb & Hr)].
      + apply KCI; [exact Ha| exact (LibRepAP.ihdr_rangeA_dslc a HI)].
      + pose proof (In_lib_arenaA b LA Hb) as HbL.
        apply ZP; [exact Ha| right; right; left; exists (to_ablock b); split; [exact (lb_LA_LBLA F LA LBL' b HbL)| destruct b as [[??]?]; exact Hr]|].
        intros Xa. apply (AP ni a Hni LPi); [rewrite EPi; unfold fp_strmA; exact (XIN a Xa)| exact HT].
    - destruct (Nat.eq_dec j ni) as [->|NE].
      + rewrite !nth_set_nth_same in HSF by lia. cbn in HSF. destruct HSF.
      + rewrite nth_set_nth_other in HSF by exact NE. rewrite nth_set_nth_other in HSF by exact NE.
        specialize (SL j Hj). destruct SL as (Kd & HPj & Rj).
        unfold slot_fpA in HSF.
        destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z1 ds1|z1 st1]|] eqn:Ej; try (destruct HSF; fail).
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
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KLB blk' a INL Ha Hr).
          -- apply (KSH blk a' (lb_LA_LBLA F LA LBL blk INB') (lb_LA_LBLA F LA LBL' blk INB')). unfold fp_strmA in Hs. lia.
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KSH blk' a' (lb_LBL_LBLA F LA LBL blk' (INC _ INL)) (lb_LBL_LBLA F LA LBL' blk' INL) Hr).
        * destruct Rj as ((blk & INB & EPj & SZj) & _). pose proof (pay_LA LA blk INB) as INB'.
          assert (NEb : to_ablock blk <> to_ablock bz) by (apply (OTH j blk Hj NE); [rewrite Ej; discriminate| exact EPj]).
          unfold with_shadowA in HSF. destruct HSF as [[Hs|Hb]|(a' & [Hs|Hb] & ->)].
          -- apply (KAR blk a INB' NEb Ha). unfold fp_strmA in Hs. lia.
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KLB blk' a INL Ha Hr).
          -- apply (KSH blk a' (lb_LA_LBLA F LA LBL blk INB') (lb_LA_LBLA F LA LBL' blk INB')). unfold fp_strmA in Hs. lia.
          -- destruct Hb as (b & blk' & _ & EB & Hr). pose proof (LibRepAP.bmapA_In _ _ _ _ EB) as INL.
             exact (KSH blk' a' (lb_LBL_LBLA F LA LBL blk' (INC _ INL)) (lb_LBL_LBLA F LA LBL' blk' INL) Hr).
  Qed.
End KeepK.
