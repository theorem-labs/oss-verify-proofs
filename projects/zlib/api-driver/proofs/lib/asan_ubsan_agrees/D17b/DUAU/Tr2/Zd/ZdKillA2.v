(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/ZdKillA2.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals, return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (ASan deflate, deflateEnd's kill, layer 2 part 2,           ): the library representation across the
   destructor.
   - [lrx_frame_fineA]: LibRepAP.lrx_frame_genA with the FINE footprint (dsl.c's statics, the tables' footprint, each
     slot's own footprint) in place of the whole library arena: after the kill the victim's slot is empty, so the
     z_stream cell deflateEnd writes (strm->state := NULL) is in no slot's footprint (U's lrx_frame_fine);
   - [kill_keepsA]: that footprint is kept from the entry memory to the exit memory of a call that keeps every client
     address of the heap list after it but a set X inside the victim's z_stream: statics and ihdr are client image
     data; the tables' footprint and the other slots' streams lie in library arena blocks apart from the victim's
     (strm_tfp_apartA, slot_words_apartA); the other slots' state blocks are listed after the call; the shadow of every
     block listed before and after is pinned by the heap (A_sitesA.shadow_pin_hbA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).

(* ===================================================================== *)
(** ** The fine frame                                                     *)
(* ===================================================================== *)
Section Fine.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Hypothesis SDF : SREP_DEF_FRAME_A srep_defA.
  Hypothesis SIF : SREP_INF_FRAME_A srep_infA.
  Hypothesis TRF : TREP_FRAME_A trepA tfpA.
  #[local] Notation LX := (librepAx srep_defA srep_infA trepA tfpA).

  (** the representation's own footprint: statics, the tables', each slot's *)
  Definition lib_fineA (d : DS) (ps : list Z) (LA LBL : list ablk3) (HA : Z -> option Z) (a : Z) : Prop :=
    statics_rngA a \/ tfpA (d_t d) LA HA a
    \/ (exists j, (j < 16)%nat /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a).

  Theorem lrx_frame_fineA : forall m m' d ps LA LBL HA,
    LX m d ps LA LBL HA -> keepsA m m' (lib_fineA d ps LA LBL HA) -> LX m' d ps LA LBL HA.
  Proof.
    intros m m' d ps LA LBL HA (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) AG.
    assert (AGs : forall a, 0 <= a < 2^64 -> statics_rngA a -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha R. apply (AG a Ha). left. exact R. }
    assert (K : forall X cs, rw_cells psegs m X cs -> (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                  rw_cells psegs m' X cs).
    { intros X cs RW IN. eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros a Ha0 Ha1. apply AGs; [exact Ha0| apply IN; exact Ha1]. }
    split; [| split; [split| split; [exact LB| split; [exact PM| split; [exact AP|
            exact (conj HL (conj H16 (conj P16 (conj DW (conj ZI BT)))))]]]]].
    - destruct ST as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
      split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
        (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        unfold statics_rngA; lia.
    - eapply TRF; [exact TR|]. intros a Ha Ht. apply (AG a Ha). right. left. exact Ht.
    - intros j Hj. specialize (SL j Hj). destruct SL as (Kd & HP & R). split; [exact Kd|]. split; [exact HP|].
      assert (FPj : forall a, 0 <= a < 2^64 -> slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
                      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
      { intros a Ha Hf. apply (AG a Ha). right. right. exists j. split; [exact Hj| exact Hf]. }
      unfold slot_fpA in FPj.
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try exact I.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply LibRepAP.bytes_keepA; [exact BY|]. intros a Ha0 Ha. apply (FPj a Ha0).
        rewrite LibRepAP.length_to_bytesA in Ha. unfold zlength. exact Ha.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply LibRepAP.bytes_keepA; [exact BY|]. intros a Ha0 Ha. apply (FPj a Ha0).
        rewrite LibRepAP.length_to_bytesA in Ha. unfold zlength. exact Ha.
      + destruct R as [IA SRd]. split; [exact IA|]. eapply SDF; [exact SRd|]. intros a Ha0 Ha. exact (FPj a Ha0 Ha).
      + destruct R as [IA SRi]. split; [exact IA|]. eapply SIF; [exact SRi|]. intros a Ha0 Ha. exact (FPj a Ha0 Ha).
  Qed.
End Fine.
