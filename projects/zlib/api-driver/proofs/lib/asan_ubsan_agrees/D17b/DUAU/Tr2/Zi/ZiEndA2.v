(*                      (              writer;                    /        /       ; TOP PATH: I3's FS_KI -> ASpMachI3's KI_I): D17b/DUAU/Tr2/Zi/ZiEndA2.v =
   11-15 BOTH ROUTE (                         ; the relabel of the DUA r2 text wrote the ASan frame form aieA_frame .. x22, against the placed AU              's `CB 8 jk` form): port_r4 +             + retarget_r5 +             (                  bundle) of the unreplayed Both text                                                                  md5                                  (replay guard:   , 5 patterns). PER-FUNCTION DIS COMPARE AU r2 pin twin vs the 11-15 Both asan-ubsan build (                                    ): inflateEnd EQUAL up to addresses (536 bytes, 134 instructions; the 1 differing instruction reads the .got slot of __asan_shadow_memory_dynamic_address on both), fa_zfree_hook EQUAL; fa_zalloc_hook differs but is not walked here. The stream's zalloc / zfree VALUES: the AU new_stream stores fa_zalloc_hook+0 (new_stream+0x48..+0x5c) and fa_zfree_hook+0 (new_stream+0x74..+0x84), each gated by the fa_ready byte, i.e. AddrAU.f_fa_zalloc_hook / AddrAU.f_fa_zfree_hook. Literal scans (                    against the 11-15 Both AddrA): no complement, no LAYOUT literal. retarget_r5: 4 FIXED rows (l.71 / l.119: AddrAU.img_lo, AddrAU.img_hi - AddrAU.img_lo), no REVIEW line. Proof-only     edits (round zk3 at load 101: 3.37 / 2.66 s u): aieA_geo's 16-goal closer as `1-4: try lia.` x 4 (      zkp1: lia closes each goal, 0.05-0.30 s u) with the div_mod fallback kept, and the shz0_of_ablockA side goals one per sentence. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 371604cdb87cd564df268ba2a101c0b2 *)
(* pc-inflate (ASan inflate, inflateEnd's kill, part 2,           ): the walk's kit and its two stages, over my laid
   A_iendStmt / A_iendF pieces and             's generic free through the zfree hook (DUA/Zd/ZdEndA1.ade_hfreeA):
   - aie_geo_fpA / aie_shzA: the pieces' geometry, footprint and zero shadow, from the heap (            's
     ade_geo_fpA / ade_shzA for inflateEnd's 64-byte frame and the state's first 96 bytes);
   - aie_stA: at the zfree hook's entry for the state: the free, back at A_IE_RA_S with the replay done;
   - aie_winA: inflateEnd's entry with a window: the prologue, the window's free, then to the state's hook entry. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iendF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA5.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation wz z := (Z_to_bv 64 z).

Section Kit.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  Lemma aieA_fp_mono : forall RNG RNG' sp pv S, fp_le RNG RNG' -> aieA_fp RNG sp pv S -> aieA_fp RNG' sp pv S.
  Proof.
    intros RNG RNG' sp pv S HL (F1 & F2 & F3 & F4 & F5 & F6).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply rng_fp_le; eassumption.
  Qed.

  (** the static geometry and the footprint of the walk, from the heap *)
  Lemma aie_geo_fpA : forall Lay RNG st (LO LBL : list ablk3) (FK : list ablock) (m : mem) (bz kS : ablk3) sp lo pv,
    AHEAPa Lay RNG st (map to_ablock (LO ++ LBL) ++ FK) m -> In bz LO -> In kS LBL ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
    ab3_addr kS + 32 + 96 <= ab3_addr kS + ab3_size kS ->
    ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
    rng RNG lo (al_top Lay - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    aieA_geo sp lo pv (ab3_addr kS + 32) /\ aieA_fp RNG sp pv (ab3_addr kS + 32) /\ pv + 112 <= lo
    /\ 0 <= ab3_addr bz /\ ab3_addr bz + ab3_size bz <= 2 ^ 64 /\ 0 <= ab3_addr kS
    /\ ab3_addr kS + ab3_size kS <= 2 ^ 64 /\ ab3_addr kS + 32 + 96 <= sp - 64.
  Proof.
    intros Lay RNG st LO LBL FK m bz kS sp lo pv HA IZ IS Z1 Z2 Z8 S1 LOA LOS SP16 STOP FSTK FIMG.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof (In_LO_heapA LO LBL FK bz IZ) as IZ'. pose proof (In_LBL_heapA LO LBL FK kS IS) as IS'.
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IZ') as (BKz & BNz & BTz & BMz & RZ & RZS & _).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IS') as (BKs & BNs & BTs & BMs & RS & RSS & _).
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
    { unfold aieA_geo, amem_rng, HIGHMEM_LO, SHB. repeat split.   (*           (   , proof only): one sentence as three *)
      (* 16 goals, lia closes each (0.05-0.30 s u,       zkp1): four at a time *)
      1-4: try lia.
      1-4: try lia.
      1-4: try lia.
      1-4: try lia.
      all: Z.div_mod_to_equations; lia. }
    split.
    { unfold aieA_fp. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      split; [exact FIMG|]. split; [eapply rng_sub; [exact FSTK| lia| lia]|].
      split; [eapply rng_sub; [exact RZ| lia| lia]|].
      split; [eapply rng_sub; [exact RZS| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia]|].
      split; [eapply rng_sub; [exact RS| lia| lia]|].
      eapply rng_sub; [exact RSS| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia]. }
    repeat split; lia.
  Qed.

  (** release path (              ): aieA_fp across a free (fpk). The image and the frame are zone-apart by numbers;
      the z_stream's fields and the state's first 96 bytes, with their shadows, come back from their blocks in the
      heap at the new footprint (aie_geo_fpA there) *)
  Lemma aieA_fp_fpkA : forall Lay RNG RNG' st (LO LBL : list ablk3) (FK : list ablock) (m : mem) (bz kS : ablk3) sp lo pv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->
    AHEAPa Lay RNG' st (map to_ablock (LO ++ LBL) ++ FK) m -> In bz LO -> In kS LBL ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
    ab3_addr kS + 32 + 96 <= ab3_addr kS + ab3_size kS ->
    ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
    rng RNG lo (al_top Lay - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    aieA_fp RNG' sp pv (ab3_addr kS + 32).
  Proof.
    intros Lay RNG RNG' st LO LBL FK m bz kS sp lo pv K HA IZ IS Z1 Z2 Z8 S1 LOA LOS SP16 STOP FSTK FIMG.
    pose proof (@ATOP_lo rc) as ALO.
    refine (proj1 (proj2 (aie_geo_fpA Lay RNG' st LO LBL FK m bz kS sp lo pv HA IZ IS Z1 Z2 Z8 S1 LOA LOS SP16 STOP _ _))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact FSTK|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact FIMG|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
  Qed.

  (** release path (              ): after the state's free, A_iendStmt.aieA_fpz - the image and the frame by numbers,
      the z_stream's fields and their shadow from its block, still listed at the new footprint *)
  Lemma aieA_fpz_fpkA : forall Lay RNG RNG' st LB (m : mem) (bz : ablk3) sp pv S,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' -> AHEAPa Lay RNG' st LB m -> In (to_ablock bz) LB ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 -> HIGHMEM_LO <= sp - 64 ->
    aieA_fp RNG sp pv S -> aieA_fpz RNG' sp pv.
  Proof.
    intros Lay RNG RNG' st LB m bz sp pv S K HA IZ Z1 Z2 Z8 SPL (F1 & F2 & _).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IZ) as (BK & BN & BTOP & BM16 & RZ & RZS & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RZS.
    rewrite !Z.shiftr_div_pow2 in RZS by lia. change (2 ^ 3) with 8 in RZS.
    unfold aieA_fpz. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|];
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|];
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hm; unfold HIGHMEM_LO in SPL; lia|].
    split; [eapply rng_sub; [exact RZ| lia| lia]|].
    eapply rng_sub; [exact RZS| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia].
  Qed.

  (** the z_stream's read fields and the state's first 96 bytes have zero shadow (both blocks listed) *)
  Lemma aie_shzA : forall L RNG st LB (m : mem) (bz kS : ablk3) (pv : Z),
    AHEAPa L RNG st LB m -> In (to_ablock bz) LB -> In (to_ablock kS) LB ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
    ab3_addr kS + 32 + 96 <= ab3_addr kS + ab3_size kS ->
    shz0 psegs m (pv + 56) 32 /\ shz0 psegs m (ab3_addr kS + 32) 96.
  Proof.
    intros L RNG st LB m bz kS pv HA IZ IS Z1 Z2 Z8 S1.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IZ) as (BKz & BNz & BTz & BMz & _ & _ & SBz).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IS) as (BKs & BNs & BTs & BMs & _ & _ & SBs).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKz, BKs.
    split.
    - eapply (shz0_of_ablockA m (ab3_addr bz) (ab3_size bz)); [exact SBz| lia| lia| Z.div_mod_to_equations; lia
                                                             | lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia].
    - eapply (shz0_of_ablockA m (ab3_addr kS) (ab3_size kS)); [exact SBs| lia| lia| Z.div_mod_to_equations; lia
                                                             | lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia].
  Qed.
End Kit.

Lemma aie_rasA : 4096 <= A_IE_RA_W < 2 ^ 63 /\ A_IE_RA_W mod 2 = 0 /\ A_IE_RA_W <> AFREE_PC
  /\ 4096 <= A_IE_RA_S < 2 ^ 63 /\ A_IE_RA_S mod 2 = 0 /\ A_IE_RA_S <> AFREE_PC.
Proof.
  unfold A_IE_RA_W, A_IE_RA_S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC. vm_compute.
  repeat split; congruence.
Qed.

Section Stages.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).

  (** at the zfree hook's entry for the state: the free, back at A_IE_RA_S *)
  Lemma aie_stA : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : mem) (sp lo pv opq : Z) (b : N) (blk : ablk3)
      (y3 y5 y6 y7 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegs m -> stk psegs m lo (sp - 64) -> ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp mod 16 = 0 ->
    sp <= al_top Lay -> 0 < pv -> pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_IE_RA_S] (al_U Lay) ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : mem)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegs m' -> stk psegs m' lo (sp - 64) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI
         (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) (sp - 64) m m' ->
       implMDA RNG' (replay [] (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) y3 (wz RATP_A) t0' t1' t2' (wz (pv + 56)) (wz (pv + 72))
                  a0' a1' a2' a3' a4' a5' a6' a7'
                  (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) y22 y23 y24 y25 y26 y27
                  t3' t4' t5' t6')
             FR (wz A_IE_RA_S) fc None m' (seg_rom psegs))) ->
    implMDA RNG (replay [ZF b] d) st Q
      (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) y3 (wz RATP_A) y5 y6 y7 (wz (pv + 56)) (wz (pv + 72))
               (wz opq) (wz (ab3_addr blk + 32)) y12 y13 y14 y15 y16 y17
               (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) y22 y23 y24 y25 y26 y27
               y28 y29 y30 y31)
          FR (wz AddrAU.f_fa_zfree_hook) fc None m (seg_rom psegs)).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv opq b blk
      y3 y5 y6 y7 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      HA LR BM MI ST LOA LOS SP16 STOP PV0 PVL FSTK U2 K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (proj1 ST) as LO0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof aie_rasA as (_ & _ & _ & RS1 & RS2 & RS3).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    change (wz (ab3_addr blk + 32)) with (wz (ab3_addr blk + HOOK_HDR_A)).
    change (wz AddrAU.f_fa_zfree_hook) with (wz A_FA_ZFREE).
    eapply (ade_hfreeA AI RESV Lay RNG d st LO LBL FK m);
      [exact HA| exact LR| exact BM| exact MI| exact ST| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite !unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; exact RS3| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
    rewrite ret_pc_even by lia.
    exact (K RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP).
  Qed.

  (** inflateEnd's entry with a window: the prologue and the window's free, to the state's hook entry *)
  Lemma aie_winA : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (sp lo pv opq mode : Z) (b : N) (blk bz kS : ablk3)
      (rest : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zev)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32) (Q : unit * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.aieA_geo sp lo pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.aieA_fp RNG sp pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32) ->
    AHEAPa Lay RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL b = Some blk ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp <= al_top Lay -> pv + 112 <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.A_IE_RA_W] (al_U Lay) ->
    In bz LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz -> pv mod 8 = 0 ->
    (* release path: the state stays listed across the window's free, so its footprint comes back there *)
    In kS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 + 96 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.aie_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zalloc_hook OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zfree_hook opq) ->
    0 <= opq < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pv); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz mode)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + 32))] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32) 96 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.IE_HEAD <= mode <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.IE_SYNC ->
    (forall (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m1 m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (jk : list byte)
            (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 64, sp)] m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.aieA_frame sp m1 jk x1 x8 x9 x18 x19 x20 x21 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 64) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI
         (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 64) m1 m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG' (replay rest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))) st' Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.A_IE_RA_S) (wz (sp - 64)) x3 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0' t1' t2' (wz (pv + 56)) (wz (pv + 72))
                  (wz opq) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zfree_hook) a3' a4' a5' a6' a7'
                  (wz (pv + 80)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 56))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) x22
                  x23 x24 x25 x26 x27 t3' t4' t5' t6')
             FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zfree_hook) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF b :: rest) d) st Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz sp) x3 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.A_IE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv opq mode b blk bz kS rest
      x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc Q
      GEO FP HA LR BM MI ST RT LOA LOS STOP PVL FSTK U2 INZ Z1 Z2 Z8 IKS SSZ ZS OPQ CS0 CW SZP SZS MR K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof GEO as (G1 & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
    unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
    pose proof (proj1 ST) as LO0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof aie_rasA as (RW1 & RW2 & RW3 & _ & _ & _).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BM) as INL.
    assert (INB : In (to_ablock blk) (map to_ablock (LO ++ LBL) ++ FK)) by exact (In_LBL_heapA LO LBL FK blk INL).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA INB) as (BK & BN & BTOP & BM16 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    apply A_zallocA.implMDA_prefix.
    eapply A_iendF.aieA_enterW_ok; [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZS| exact CS0| exact CW
                                   | exact SZP| exact SZS| lia| lia| reflexivity| exact OPQ| exact MR| lia| ].
    intros m1 jk MU1 WM1 MI1 RT1 ST1 FR1 ZS1 CS1 CW1 SZP1 SZS1.
    apply evtF_done.
    (* the heap after the frame's stores (the frame is a client range of the stack) *)
    assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
      constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
    change (wz (ab3_addr blk + 32)) with (wz (ab3_addr blk + HOOK_HDR_A)).
    change (wz AddrAU.f_fa_zfree_hook) with (wz A_FA_ZFREE).
    eapply (ade_hfreeA AI RESV Lay RNG d st LO LBL FK m1);
      [exact HA1| exact LR| exact BM| exact MI1| exact ST1| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite !unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; exact RW3| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
    rewrite ret_pc_even by lia.
    (* back from the window's free: the state's free next *)
    assert (IZ' : In (to_ablock bz) (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK)) by exact (In_LO_heapA _ _ FK bz INZ).
    assert (ZS' : rw_cells psegs m' (pv + 56) (aie_strm (ab3_addr kS + 32) AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook opq)).
    { destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2.
      eapply (rw_cells_pres_blkA AI); [exact KP| exact ZS1| exact IZ'| ..]; cbn; lia. }
    assert (SZP' : shz0 psegs m' (pv + 56) 32).
    { destruct (ablk3_factsA AI _ _ _ _ _ _ HA' IZ') as (BKz & BNz & BTz & BMz & _ & _ & SBz).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKz.
      eapply (shz0_of_ablockA m' (ab3_addr bz) (ab3_size bz)).   (*           (   , proof only): one closer per sentence *)
      1: exact SBz. 1: lia. 1: lia. 1: (Z.div_mod_to_equations; lia).
      1: lia. 1: lia. 1: (Z.div_mod_to_equations; lia). 1: reflexivity. 1: lia. }
    apply A_zallocA.implMDA_prefix.
    assert (FP' : aieA_fp RNG' sp pv (ab3_addr kS + 32))
      by exact (aieA_fp_fpkA AI Lay RNG RNG' (psa_m st') LO (lremA b (d_blocks d) LBL) FK m' bz kS sp lo pv LE HA' INZ IKS
                  Z1 Z2 Z8 SSZ LOA ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia) SP16 STOP
                  FSTK (proj1 FP)).
    eapply A_iendF.aieA_zfw_ok; [exact GEO| exact FP'| exact MI'| exact ZS'| exact SZP'
                                | lia| reflexivity| exact OPQ| ].
    intros a3n. apply evtF_done.
    exact (K RNG' st' m1 m' jk t0' t1' t2' a3n a4' a5' a6' a7' t3' t4' t5' t6' MU1 WM1 FR1 LE HA' SOE MI' ST' KP).
  Qed.
End Stages.
