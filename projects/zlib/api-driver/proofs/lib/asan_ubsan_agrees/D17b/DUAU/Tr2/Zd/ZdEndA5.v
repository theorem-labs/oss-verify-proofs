(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                    , C-ZINST batch 3,          ;            's              ): retarget_r5 FIXED the 11-15 image
   range in ade_geo_fpA (the 11-15 bounds as literals) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). Nothing else
   changed. Comment reworded        (no literal addresses in my notes). *)
(*         both twin of                  (template md5         ); made by                        ; then edited by hand *)
(* reloc14 750e78be2cd7ad291817983a96692c77 *)
(*              (ASan deflate, deflateEnd's kill, part 5,           ): the proof of ZdEndA4.dend_walkA, layer 1 of the
   kill: the model's head (zliftD: deflateEnd_m logs the five frees), the replay split from the tick's write-back
   (implMDA_bindD), the replay walked stage by stage (ZdEndA3.ade_entryA, ZdEndA2.ade_stepA x3, ZdEndA3.ade_stA), then
   the return (A_de2F.adeA_ret: strm->state = NULL, the epilogue). Between stages the cells deflateEnd reads come from
   the entry memory through the frame's munch and the frees' client keeps (both blocks stay listed until the state's
   free), the zero shadow of the z_stream and the state from the heap (AI_block). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_deStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_deF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_de2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(* ===================================================================== *)
(** ** Kit                                                                *)
(* ===================================================================== *)
Lemma lb_lremA_incl : forall (LO : list ablk3) i bl LBL (FK : list ablock) x,
  In x (map to_ablock (LO ++ lremA i bl LBL) ++ FK) -> In x (map to_ablock (LO ++ LBL) ++ FK).
Proof.
  intros LO i bl LBL FK x H. apply in_app_or in H. destruct H as [H|H]; [| apply in_or_app; right; exact H].
  apply in_or_app; left. apply in_map_iff in H. destruct H as (y & <- & Hy). apply in_map.
  apply in_app_or in Hy. destruct Hy as [Hy|Hy]; apply in_or_app; [left; exact Hy| right; exact (lremA_incl _ _ _ _ Hy)].
Qed.

Lemma In_LO_heapA : forall (LO LBL : list ablk3) (FK : list ablock) b, In b LO -> In (to_ablock b) (map to_ablock (LO ++ LBL) ++ FK).
Proof. intros. apply in_or_app; left. apply in_map. apply in_or_app; left. assumption. Qed.
Lemma In_LBL_heapA : forall (LO LBL : list ablk3) (FK : list ablock) b, In b LBL -> In (to_ablock b) (map to_ablock (LO ++ LBL) ++ FK).
Proof. intros. apply in_or_app; left. apply in_map. apply in_or_app; right. assumption. Qed.

Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI).

  (** a later stage's keep composed with the earlier one's, at the smaller list *)
  Lemma apres_stepA : forall (LO : list ablk3) i bl LBL (FK : list ablock) SP (m0 m1 m2 : mem),
    apres (map to_ablock (LO ++ LBL) ++ FK) SP m0 m1 -> apres (map to_ablock (LO ++ lremA i bl LBL) ++ FK) SP m1 m2 ->
    apres (map to_ablock (LO ++ lremA i bl LBL) ++ FK) SP m0 m2.
  Proof.
    intros LO i bl LBL FK SP m0 m1 m2 K1 K2.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres_trans; [| exact K2].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres_weaken; [exact K1| lia|].
    intros b Hb. exact (lb_lremA_incl _ _ _ _ _ _ Hb).
  Qed.

  (** the static geometry and the footprint of the walk, from the heap *)
  Lemma ade_geo_fpA : forall Lay RNG st (LO LBL : list ablk3) (FK : list ablock) (m : mem) (bz kS : ablk3) sp lo pv,
    AHEAPa Lay RNG st (map to_ablock (LO ++ LBL) ++ FK) m -> In bz LO -> In kS LBL ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
    ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS ->
    ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
    rng RNG lo (al_top Lay - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    adeA_geo sp lo pv (ab3_addr kS + 32) /\ adeA_fp RNG sp pv (ab3_addr kS + 32) /\ pv + 112 <= lo
    /\ 0 <= ab3_addr bz /\ ab3_addr bz + ab3_size bz <= 2 ^ 64 /\ 0 <= ab3_addr kS
    /\ ab3_addr kS + ab3_size kS <= 2 ^ 64 /\ ab3_addr kS + 32 + 128 <= sp - 64.
  Proof.
    intros Lay RNG st LO LBL FK m bz kS sp lo pv HA IZ IS Z1 Z2 Z8 S1 LOA LOS SP16 STOP FSTK FIMG.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof (In_LO_heapA LO LBL FK bz IZ) as IZ'. pose proof (In_LBL_heapA LO LBL FK kS IS) as IS'.
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IZ') as (BKz & BNz & BTz & BMz & RZ & RZS & _).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IS') as (BKs & BNs & BTs & BMs & RS & RSS & _).
    (* the two blocks are distinct entries of the heap list, so apart *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    assert (NE : to_ablock bz <> to_ablock kS).
    { intros E. rewrite map_app in ND.
      apply NoDup_app_remove_r in ND. apply (LibRepAP.nodup_app_disjA _ _ (to_ablock bz) ND);
        [apply in_map; exact IZ| rewrite E; apply in_map; exact IS]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA IZ' IS' NE) as DJ.
    destruct bz as [[pz Az] nz]. destruct kS as [[ps As] ns].
    unfold to_ablock, ab3_addr, ab3_size in *. cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKz, BKs.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RZS, RSS.
    rewrite !Z.shiftr_div_pow2 in RZS, RSS by lia. change (2 ^ 3) with 8 in RZS, RSS.
    split.
    { unfold adeA_geo, amem_rng, HIGHMEM_LO, SHB. repeat split; try lia; Z.div_mod_to_equations; lia. }
    split.
    { unfold adeA_fp. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      split; [exact FIMG|]. split; [eapply rng_sub; [exact FSTK| lia| lia]|].
      split; [eapply rng_sub; [exact RZ| lia| lia]|].
      split; [eapply rng_sub; [exact RZS| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia]|].
      split; [eapply rng_sub; [exact RS| lia| lia]|].
      eapply rng_sub; [exact RSS| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia]. }
    repeat split; lia.
  Qed.
End Walk.
