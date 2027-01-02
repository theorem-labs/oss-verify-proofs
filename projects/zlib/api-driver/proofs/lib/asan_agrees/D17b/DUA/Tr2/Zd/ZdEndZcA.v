(*              (zc item 2, deflateEnd at the zc hooks;          ): deflateEnd(strm = pv) at HKA_ZC (zalloc = zcalloc,
   zfree = zcfree, no block header), the twin of my ZdEndA2 - A7 walk (dend_walkA) over the same machine pieces
   (A_deStmt / A_deF / A_de2F, generic in the hooks' addresses), as        's ZiEndZcA is for inflateEnd:
   - the five frees go through zcfree (       's ZcFreeA.ade_zcfreeA), each pointer the block's own address;
   - the z_stream lies in ANY block of the client list (compress2's is a class-2 fake frame); its zero shadow is a
     premise, kept across the frees by [zshz_keepZ] (       's zshz_keepA: a heap block's shadow is pinned by the
     heap, a fake frame's is a client address);
   - [ade_entryZ] / [ade_stepZ] / [ade_stZ]: ZdEndA3 / ZdEndA2's stages at HKA_ZC; [ade_step2Z]: ZdEndA6's
     bookkeeping; [dend_walkZ] / [dend_walkZ_ok]: ZdEndA4 / ZdEndA7, with the walk's geometry, footprint and the two
     zero shadows as premises (ZcDEndA derives them from the representation). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_deStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_deF A_de2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdEndA1 ZdEndA2 ZdEndA4 ZdEndA5 ZdEndA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdEndA7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcFreeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(* speed (    ):      's disjunction-pruning lia (Lib/RunConst already Requires Lib/LiaTuning) *)
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.dlia.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size.

(** the z_stream's hook words at HKA_ZC *)
Definition ade_strmZ (S opq : Z) : list cell := ade_strm S AddrA.f_zcalloc ZcFreeA.A_ZCFREE opq.

Lemma In_LOFKZ : forall (LO X : list ablk3) (FK : list ablock) b,
  In b (map to_ablock LO ++ FK) -> In b (map to_ablock (LO ++ X) ++ FK).
Proof.
  intros LO X FK b H. apply in_app_or in H as [H|H].
  - apply in_or_app; left. rewrite map_app. apply in_or_app; left. exact H.
  - apply in_or_app; right. exact H.
Qed.

(* ===================================================================== *)
(** ** The stages at HKA_ZC                                               *)
(* ===================================================================== *)
Section Stages.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).

  (** one TRY_FREE of head / prev / window through zcfree: join point L0 -> rr + 4 (ZdEndA2.ade_stepA) *)
  Lemma ade_stepZ : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (sp lo pv S opq stv L0 off rr : Z) (b : N)
      (blk : ablk3) (rest : list zev)
      (y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    In (L0, off, rr) ade_tab -> adeA_geo sp lo pv S -> adeA_fp RNG sp pv S ->
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegs m -> stk psegs m lo (sp - 80) -> ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp <= al_top Lay ->
    pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; rr] (al_U Lay) ->
    rw_cells psegs m (pv + 56) (ade_strmZ S opq) -> 0 <= opq < 2 ^ 64 ->
    rw_cells psegs m (S + off) [C8 (Z_to_bv 64 (ab3_addr blk))] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 128 ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegs m' -> stk psegs m' lo (sp - 80) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI
         (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) (sp - 80) m m' ->
       implMDA RNG' (replay rest (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (ade_jms (rr + 4) sp pv stv (Z_to_bv 64 rr) y3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 y24 y25 y26 y27 z28 z29 z30 z31
                  FR fc m')) ->
    implMDA RNG (replay (ZF b :: rest) d) st Q
      (ade_jms L0 sp pv stv y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 FR fc m).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv S opq stv L0 off rr b blk rest
      y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      IN GEO FP HA LR BM MI ST LOA LOS STOP PVL FSTK U2 ZS OPQ PF SZP SZS K.
    pose proof GEO as (G1 & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
    unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
    pose proof (proj1 ST) as LO0.
    pose proof (LibRepAP.bmapA_In _ _ _ _ BM) as INL.
    assert (INB : In (to_ablock blk) (map to_ablock (LO ++ LBL) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact INL).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA INB) as (BK & BN & BTOP & BM16 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RRS : In rr [AddrA.f_deflateEnd + 0x19c; AddrA.f_deflateEnd + 0x1ec; AddrA.f_deflateEnd + 0x23c])
      by (unfold ade_tab in IN; cbn [In] in IN |- *;
          destruct IN as [E|[E|[E|[]]]]; injection E; intros; subst; repeat (first [left; reflexivity| right])).
    assert (RRV : 4096 <= rr < 2 ^ 63 /\ rr mod 2 = 0 /\ rr <> AFREE_PC)
      by (cbn [In] in RRS; unfold AFREE_PC, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC;
          destruct RRS as [<-|[<-|[<-|[]]]]; vm_compute; repeat split; congruence).
    unfold ade_jms.
    apply A_zallocA.implMDA_prefix.
    eapply A_de2F.adeA_tfW_ok; [exact IN| exact GEO| exact FP| exact MI| exact ZS| exact PF| exact SZP| exact SZS
                                | unfold ZcFreeA.A_ZCFREE; lia| unfold ZcFreeA.A_ZCFREE; reflexivity| exact OPQ
                                | lia| ].
    apply evtF_done.
    eapply (ZcFreeA.ade_zcfreeA AI RESV Lay RNG d st LO LBL FK m);
      [exact HA| exact LR| exact BM| exact MI| exact ST| lia| lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; lia| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
    rewrite ret_pc_even by lia.
    apply A_zallocA.implMDA_prefix.
    eapply A_de2F.adeA_back_ok; [unfold ade_ras; cbn [In] in RRS |- *; clear - RRS; tauto
                                | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact (proj1 FP)|];
                                  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_img;
                                  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; lia
                                | lia| ].
    apply evtF_done.
    exact (K RNG' st' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP).
  Qed.

  (** deflateEnd's entry -> head's join point (pending_buf freed through zcfree; ZdEndA3.ade_entryA) *)
  Lemma ade_entryZ : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (sp lo pv S opq stv : Z) (b : N)
      (blk : ablk3) (rest : list zev)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32) (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S ->
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegs m -> stk psegs m lo sp -> rt_cellsA m ->
    ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp <= al_top Lay -> pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_DE_RA_PB] (al_U Lay) ->
    rw_cells psegs m (pv + 56) (ade_strmZ S opq) -> 0 <= opq < 2 ^ 64 ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 stv)] ->
    rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 (ab3_addr blk))] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 128 -> drk_status_ok stv ->
    (forall (RNG' : footprint) (st' : PStateA) (m1 m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (j : list byte)
            (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(sp - 80, sp)] m m1 -> wmono psegs m m1 -> adeA_frame sp m1 j x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegs m' -> stk psegs m' lo (sp - 80) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI
         (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) (sp - 80) m1 m' ->
       implMDA RNG' (replay rest (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (ade_jms (A_DE_RA_PB + 4) sp pv stv (Z_to_bv 64 A_DE_RA_PB) x3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17
                  x24 x25 x26 x27 z28 z29 z30 z31 FR fc m')) ->
    implMDA RNG (replay (ZF b :: rest) d) st Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 A_DE) fc None m (seg_rom psegs)).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv S opq stv b blk rest
      x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc Q
      GEO FP HA LR BM MI ST RT LOA LOS STOP PVL FSTK U2 ZS OPQ CS0 PF SZP SZS STOK K.
    pose proof GEO as (G1 & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
    unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
    pose proof (proj1 ST) as LO0.
    pose proof (LibRepAP.bmapA_In _ _ _ _ BM) as INL.
    assert (INB : In (to_ablock blk) (map to_ablock (LO ++ LBL) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact INL).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA INB) as (BK & BN & BTOP & BM16 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RRV : 4096 <= A_DE_RA_PB < 2 ^ 63 /\ A_DE_RA_PB mod 2 = 0 /\ A_DE_RA_PB <> AFREE_PC)
      by (unfold A_DE_RA_PB, AFREE_PC, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    apply A_zallocA.implMDA_prefix.
    eapply A_deF.adeA_enterW_ok; [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZS| exact CS0| exact PF
                                 | exact SZP| exact SZS| lia| unfold ZcFreeA.A_ZCFREE; lia
                                 | unfold ZcFreeA.A_ZCFREE; reflexivity| exact OPQ| exact STOK| lia| ].
    intros m1 j a3 a4 MU1 WM1 MI1 RT1 ST1 FR1 ZS1 CS1 PF1 SZP1 SZS1.
    apply evtF_done.
    assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
      constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
    eapply (ZcFreeA.ade_zcfreeA AI RESV Lay RNG d st LO LBL FK m1);
      [exact HA1| exact LR| exact BM| exact MI1| exact ST1| lia| lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; lia| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
    rewrite ret_pc_even by lia.
    apply A_zallocA.implMDA_prefix.
    eapply A_de2F.adeA_back_ok; [unfold ade_ras; left; reflexivity
                                | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact (proj1 FP)|];
                                  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_img;
                                  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; lia
                                | lia| ].
    apply evtF_done.
    exact (K RNG' st' m1 m' j t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU1 WM1 FR1 LE HA' SOE MI' ST' KP).
  Qed.

  (** the last join point -> the return address of zfree(opaque, state) (ZdEndA3.ade_stA through zcfree) *)
  Lemma ade_stZ : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (sp lo pv S opq stv : Z) (b : N)
      (blk : ablk3)
      (y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S ->
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk -> S = ab3_addr blk ->
    mem_inv psegs m -> stk psegs m lo (sp - 80) -> ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp <= al_top Lay ->
    pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_DE_RA_ST] (al_U Lay) ->
    rw_cells psegs m (pv + 56) (ade_strmZ S opq) -> 0 <= opq < 2 ^ 64 -> shz0 psegs m pv 112 ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegs m' -> stk psegs m' lo (sp - 80) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI
         (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) (sp - 80) m m' ->
       implMDA RNG' (replay [] (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR (Z_to_bv 64 A_DE_RA_ST) (Z_to_bv 64 (sp - 80)) y3 (Z_to_bv 64 RATP_A) t0' t1' t2'
                  (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72)) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 stv) (Z_to_bv 64 pv) y24 y25 y26 y27 t3' t4' t5' t6')
             FR (Z_to_bv 64 A_DE_RA_ST) fc None m' (seg_rom psegs))) ->
    implMDA RNG (replay [ZF b] d) st Q
      (ade_jms A_DE_L4 sp pv stv y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 FR fc m).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv S opq stv b blk
      y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      GEO FP HA LR BM ES MI ST LOA LOS STOP PVL FSTK U2 ZS OPQ SZP K.
    pose proof GEO as (G1 & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
    unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
    pose proof (proj1 ST) as LO0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RRV : 4096 <= A_DE_RA_ST < 2 ^ 63 /\ A_DE_RA_ST mod 2 = 0 /\ A_DE_RA_ST <> AFREE_PC)
      by (unfold A_DE_RA_ST, AFREE_PC, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    unfold ade_jms.
    apply A_zallocA.implMDA_prefix.
    eapply A_de2F.adeA_st_ok; [exact GEO| exact FP| exact MI| exact ZS| exact SZP| unfold ZcFreeA.A_ZCFREE; lia
                              | unfold ZcFreeA.A_ZCFREE; reflexivity| exact OPQ| ].
    apply evtF_done.
    subst S.
    eapply (ZcFreeA.ade_zcfreeA AI RESV Lay RNG d st LO LBL FK m);
      [exact HA| exact LR| exact BM| exact MI| exact ST| lia| lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; lia| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
    rewrite ret_pc_even by lia.
    exact (K RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP).
  Qed.
End Stages.

(* ===================================================================== *)
(** ** The walk                                                           *)
(* ===================================================================== *)
Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  (** a zero shadow inside a block listed before and after a call that keeps the client view (       's
      ZiEndZcA.zshz_keepA) *)
  Lemma zshz_keepZ : forall L RNG st L' RNG' st' (LB LB' : list ablock) SP (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (bzb : ablock) P len,
    AHEAPa L RNG st LB m -> AHEAPa L' RNG' st' LB' m' -> In bzb LB -> In bzb LB' -> apres LB' SP m m' ->
    ab_addr bzb <= P -> P + len <= ab_addr bzb + ab_size bzb -> 0 <= P -> 0 < len ->
    shz0 psegs m P len -> shz0 psegs m' P len.
  Proof.
    intros L RNG st L' RNG' st' LB LB' SP m m' bzb P len HA HA' IN IN' KP B1 B2 P0 L0 SZ.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitE0.shz0_keepA m m' P len SZ P0 L0).
    intros a' Ha'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA' IN') as (BB0 & _ & BBT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BB0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct bzb as [[p|cl] A n]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in *.
    - destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HA IN HA' IN' ltac:(lia)) as [E W].
      apply A_zallocA.rd_keep_eq; [exact E| intros _; exact W].
    - destruct (KP (shadow_of a')) as [E W].
      + unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, A, n. split; [exact IN'| lia].
        * symmetry. apply A_sitesA.shad_shadow_of.
      + apply A_zallocA.rd_keep_eq; assumption.
  Qed.

  (** the cells deflateEnd reads at HKA_ZC (ZdEndA4.ade_cellsA with zcalloc / zcfree, the state at its block's start) *)
  Definition ade_cellsZ (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (pv S opq stv P H R W : Z) : Prop :=
    rw_cells psegs m (pv + 56) (ade_strmZ S opq)
    /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 stv)] /\ rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 P)]
    /\ rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 W)] /\ rw_cells psegs m (S + 112) [C8 (Z_to_bv 64 R)]
    /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 H)].

  (** carried by a heap call that keeps both blocks (the z_stream's any listed block) *)
  Lemma ade_cells_presZ : forall LB SP (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (bzb : ablock) (kS : ablk3) pv opq stv P H R W,
    apres LB SP m m' -> In bzb LB -> In (to_ablock kS) LB ->
    0 <= ab_addr bzb -> ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb ->
    0 <= ab3_addr kS -> ab3_addr kS + 128 <= ab3_addr kS + ab3_size kS -> ab3_addr kS + ab3_size kS <= 2 ^ 64 ->
    ab_addr bzb + ab_size bzb <= 2 ^ 64 ->
    ade_cellsZ m pv (ab3_addr kS) opq stv P H R W -> ade_cellsZ m' pv (ab3_addr kS) opq stv P H R W.
  Proof.
    intros LB SP m m' bzb kS pv opq stv Pp Hh Rr Ww KP IZ IS Z0 Z1 Z2 S0 S1 S2 Z3 (C1 & C2 & C3 & C4 & C5 & C6).
    unfold ade_strmZ, ade_strm in *.
    unfold ab3_addr, ab3_size in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C1| exact IZ| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C2| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C3| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C4| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C5| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C6| exact IS| cbn; lia ..].
  Qed.

  (** ... and by the frame's stores below the entry sp *)
  Lemma ade_cells_munchZ : forall (m m1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) sp pv S opq stv P H R W,
    munch [(sp - 80, sp)] m m1 -> wmono psegs m m1 -> 0 <= pv -> 0 <= S ->
    pv + 112 <= sp - 80 -> S + 128 <= sp - 80 ->
    ade_cellsZ m pv S opq stv P H R W -> ade_cellsZ m1 pv S opq stv P H R W.
  Proof.
    intros m m1 sp pv Sx opq stv Pp Hh Rr Ww MU WM P0 S0 PL SL (C1 & C2 & C3 & C4 & C5 & C6).
    unfold ade_strmZ, ade_strm in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply rw_cells_transport; try eassumption;
      cbn; lia.
  Qed.

  (** release path (              ): adeA_fp across a free (fpk) at HKA_ZC. The image and the frame by numbers; the
      z_stream (a heap block or a fake frame, ZdEndA2.blk_rng_fpkA) and the state (ZdEndA2.ablk3_rngA) from the heap at
      the new footprint; SCF is AMalloc_iface.AI_fakez (the fake region clear of the shadow gap) *)
  Lemma adeA_fp_fpkZ : forall Lay RNG RNG' st (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (bzb : ablock)
      (kS : ablk3) sp pv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.sclr (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake Lay) 11571200 ->
    AHEAPa Lay RNG' st (map to_ablock (LO ++ LBL) ++ FK) m -> In bzb (map to_ablock LO ++ FK) -> In kS LBL ->
    ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb ->
    ab3_addr kS + 128 <= ab3_addr kS + ab3_size kS -> HIGHMEM_LO <= sp - 80 ->
    adeA_fp RNG sp pv (ab3_addr kS) -> adeA_fp RNG' sp pv (ab3_addr kS).
  Proof.
    intros Lay RNG RNG' st LO LBL FK m bzb kS sp pv K SCF HA IZ IS Z1 Z2 S1 SPL (F1 & F2 & F3 & F4 & F5 & F6).
    destruct (blk_rng_fpkA AI Lay RNG RNG' st _ m bzb pv 112 14 K SCF HA (In_LOFKZ LO LBL FK bzb IZ)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)
                F3 F4) as (R3 & R4).
    destruct (ablk3_rngA AI Lay RNG' st _ m kS (ab3_addr kS) 128 16 HA (In_LBL_heapA LO LBL FK kS IS)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)) as (R5 & R6).
    refine (conj _ (conj _ (conj R3 (conj R4 (conj R5 R6))))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in SPL. lia.
  Qed.

  (** release path (              ): after the state's free, A_deStmt.adeA_fpz from the z_stream's block alone *)
  Lemma adeA_fpz_fpkZ : forall Lay RNG RNG' st LB (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (bzb : ablock) sp pv S,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.sclr (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake Lay) 11571200 ->
    AHEAPa Lay RNG' st LB m -> In bzb LB ->
    ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> HIGHMEM_LO <= sp - 80 ->
    adeA_fp RNG sp pv S -> adeA_fpz RNG' sp pv.
  Proof.
    intros Lay RNG RNG' st LB m bzb sp pv S K SCF HA IZ Z1 Z2 SPL (F1 & F2 & F3 & F4 & _).
    destruct (blk_rng_fpkA AI Lay RNG RNG' st LB m bzb pv 112 14 K SCF HA IZ
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)
                F3 F4) as (R3 & R4).
    refine (conj _ (conj _ (conj R3 R4))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in SPL. lia.
  Qed.

  (** one TRY_FREE with the walk's bookkeeping (ZdEndA6.ade_step2A at HKA_ZC): the cells from the memory after the
      entry's frame (m1); the z_stream's zero shadow at the current memory a premise; the state's from its block *)
  Lemma ade_step2Z : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG0 RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m1 m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (sp lo pv opq stv L0 off rr : Z) (i iS : N)
      (blk kS : ablk3) (bzb : ablock) (rest : list zev) (Pp Hh Rr Ww : Z)
      (y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    In (L0, off, rr) ade_tab -> adeA_geo sp lo pv (ab3_addr kS) -> adeA_fp RNG0 sp pv (ab3_addr kS) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG0 RNG ->   (* release path: the frees so far *)
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL i = Some blk -> bmapA (d_blocks d) LBL iS = Some kS ->
    mem_inv psegs m -> stk psegs m lo (sp - 80) -> ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp <= al_top Lay ->
    pv + 112 <= lo -> rng RNG0 lo (al_top Lay - lo) -> In [AFREE_PC; rr] (al_U Lay) ->
    In bzb (map to_ablock LO ++ FK) -> ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb ->
    0 <= ab_addr bzb -> ab_addr bzb + ab_size bzb <= 2 ^ 64 ->
    0 <= ab3_addr kS -> ab3_addr kS + 128 <= ab3_addr kS + ab3_size kS -> ab3_addr kS + ab3_size kS <= 2 ^ 64 ->
    0 <= opq < 2 ^ 64 ->
    apres (map to_ablock (LO ++ LBL) ++ FK) (sp - 80) m1 m ->
    ade_cellsZ m1 pv (ab3_addr kS) opq stv Pp Hh Rr Ww ->
    rw_cells psegs m1 (ab3_addr kS + off) [C8 (Z_to_bv 64 (ab3_addr blk))] ->
    shz0 psegs m pv 112 ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG0 RNG' ->
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA i (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegs m' -> stk psegs m' lo (sp - 80) ->
       apres (map to_ablock (LO ++ lremA i (d_blocks d) LBL) ++ FK) (sp - 80) m1 m' ->
       implMDA RNG' (replay rest (sd_blocks d (blk_remove i (d_blocks d)))) st' Q
         (ade_jms (rr + 4) sp pv stv (Z_to_bv 64 rr) y3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 y24 y25 y26 y27 z28 z29 z30 z31
                  FR fc m')) ->
    implMDA RNG (replay (ZF i :: rest) d) st Q
      (ade_jms L0 sp pv stv y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 FR fc m).
  Proof.
    intros Lay RNG0 RNG d st LO LBL FK m1 m sp lo pv opq stv L0 off rr i iS blk kS bzb rest Pp Hh Rr Ww
      y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      IN GEO FP0 LE HA LR BM BS MI ST LOA LOS STOP PVL FSTK U2 INZ Z1 Z2 Z0 Z3 S0 S1 S2 OPQ KP CELLS PF SZP K.
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    pose proof (In_LOFKZ LO LBL FK bzb INZ) as IZ'. pose proof (In_LBL_heapA LO LBL FK kS INS) as IS'.
    pose proof (ade_cells_presZ _ _ _ _ bzb kS _ _ _ _ _ _ _ KP IZ' IS' Z0 Z1 Z2 S0 S1 S2 Z3 CELLS) as CELLS'.
    assert (SZS : shz0 psegs m (ab3_addr kS) 128).
    { destruct (ablk3_factsA AI _ _ _ _ _ _ HA IS') as (BKs & BNs & BTs & BMs & _ & _ & SBs).
      pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKs.
      eapply (shz0_of_ablockA m (ab3_addr kS) (ab3_size kS)); [exact SBs| lia| lia| Z.div_mod_to_equations; lia
                                                             | lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia]. }
    assert (OFF : off = 120 \/ off = 112 \/ off = 96)
      by (unfold ade_tab in IN; cbn [In] in IN; destruct IN as [E|[E|[E|[]]]]; injection E; intros; subst; tauto).
    assert (PF' : rw_cells psegs m (ab3_addr kS + off) [C8 (Z_to_bv 64 (ab3_addr blk))]).
    { eapply (rw_cells_pres_blkA AI); [exact KP| exact PF| exact IS'| ..]; cbn; unfold ab3_addr, ab3_size in *; lia. }
    (* release path: the footprint at RNG from the heap there (the z_stream's block and the state still listed) *)
    pose proof GEO as (_ & _ & _ & SPL & _).
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA) as SCF.
    pose proof (adeA_fp_fpkZ Lay RNG0 RNG (psa_m st) LO LBL FK m bzb kS sp pv LE SCF HA INZ INS Z1 Z2 S1 SPL FP0) as FP.
    assert (FSTK' : rng RNG lo (al_top Lay - lo)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact FSTK|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_atop. lia. }
    eapply (ade_stepZ AI RESV Lay RNG d st LO LBL FK m sp lo pv (ab3_addr kS) opq stv L0 off rr i blk rest);
      [exact IN| exact GEO| exact FP| exact HA| exact LR| exact BM| exact MI| exact ST
      | exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK'| exact U2
      | exact (proj1 CELLS')| exact OPQ| exact PF'| exact SZP| exact SZS| ].
    intros RNG' st' m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 LE' HA' SOE MI' ST' KP'.
    apply K; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE LE')| exact HA'| exact SOE
             | exact MI'| exact ST'|].
    exact (apres_stepA AI LO i (d_blocks d) LBL FK (sp - 80) m1 m m' KP KP').
  Qed.

  (** the walk at HKA_ZC (ZdEndA4.dend_walkA): the z_stream in a library-free block of the list, the walk's geometry,
      footprint and the z_stream's zero shadow as premises, the state and its arrays at their blocks' starts *)
  Definition dend_walkZ : Prop :=
    forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (st : PStateA)
           (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (ds : deflate_state) (z : zstrm) (pv opq : Z)
           (bzb : ablock) (kP kH kR kW kS : ablk3) (iP iH iR iW iS : N),
      AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
      List.NoDup (map fst (d_blocks d)) ->
      mem_inv psegs m -> stk psegs m lo sp -> rt_cellsA m ->
      ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
      rng RNG lo (al_top Lay - lo) ->
      Forall (fun r => In [AFREE_PC; r] (al_U Lay)) (ade_ras ++ [A_DE_RA_ST]) ->
      (* the z_stream, inside a library-free block of the list (LO's or a fake frame) *)
      In bzb (map to_ablock LO ++ FK) -> ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> pv mod 8 = 0 ->
      0 <= opq < 2 ^ 64 ->
      (* the walk's geometry, footprint and the z_stream's zero shadow *)
      adeA_geo sp lo pv (ab3_addr kS) -> adeA_fp RNG sp pv (ab3_addr kS) -> pv + 112 <= lo -> shz0 psegs m pv 112 ->
      (* the state's id and its arrays' ids, their blocks *)
      ds_self_blk ds = iS -> ds_pending_buf_blk ds = Some iP -> ds_head_blk ds = Some iH ->
      ds_prev_blk ds = Some iR -> ds_window_blk ds = Some iW ->
      bmapA (d_blocks d) LBL iS = Some kS -> bmapA (d_blocks d) LBL iP = Some kP -> bmapA (d_blocks d) LBL iH = Some kH ->
      bmapA (d_blocks d) LBL iR = Some kR -> bmapA (d_blocks d) LBL iW = Some kW ->
      List.NoDup [iP; iH; iR; iW; iS] -> ab3_addr kS + 128 <= ab3_addr kS + ab3_size kS ->
      (* the cells deflateEnd reads *)
      ade_cellsZ m pv (ab3_addr kS) opq (ds_status ds) (ab3_addr kP) (ab3_addr kH) (ab3_addr kR) (ab3_addr kW) ->
      Deflate.deflateStateCheck ds = false -> drk_status_ok (ds_status ds) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.deflateEnd_m hk ds (mkZCall [] 0 z)) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\   (* release path *)
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem),
             ms' = MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0' t1' t2' s0 s1 (Z_to_bv 64 (ade_ret (ds_status ds)))
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegs)
             /\ fst r = zret0 z (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
             /\ snd r = sd_blocks d (bremsA [iP; iH; iR; iW; iS] (d_blocks d))
             /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) m'
             /\ psa_so st' = psa_so st
             /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ rt_cellsA m'
             /\ rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 0)]
             /\ (forall a, 0 <= a < 2 ^ 64 ->
                   aclient (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) sp a ->
                   ~ (pv + 56 <= a < pv + 64) ->
                   m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)))
        (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 A_DE) fc None m (seg_rom psegs)).

  Theorem dend_walkZ_ok : dend_walkZ.
  Proof.
    unfold dend_walkZ.
    intros Lay RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo ds z pv opq bzb kP kH kR kW kS iP iH iR iW iS
      HA LR NDB MI ST RT LOA LOS SP16 STOP FSTK TRS INZ Z1 Z2 Z8 OPQ GEO FP PVL SZP0
      ES EP EH ER EW BS BP BH BR BW NDF SSZ CELLS CHK STOK.
    pose proof LOS as LOS0.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in LOS0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (proj1 ST) as LO0.
    pose proof GEO as (G1 & GSP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0g & S8g & SM & SA & PS & SI & PI & LI).
    (* the five free traces *)
    rewrite Forall_forall in TRS.
    assert (T1 : In [AFREE_PC; A_DE_RA_PB] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T2 : In [AFREE_PC; AddrA.f_deflateEnd + 0x19c] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T3 : In [AFREE_PC; AddrA.f_deflateEnd + 0x1ec] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T4 : In [AFREE_PC; AddrA.f_deflateEnd + 0x23c] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T5 : In [AFREE_PC; A_DE_RA_ST] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    clear TRS.
    (* the five ids are distinct *)
    assert (DIST : iH <> iP /\ iR <> iP /\ iR <> iH /\ iW <> iP /\ iW <> iH /\ iW <> iR
                   /\ iS <> iP /\ iS <> iH /\ iS <> iR /\ iS <> iW).
    { pose proof NDF as N0.
      apply NoDup_cons_iff in N0 as [N1 N0]. apply NoDup_cons_iff in N0 as [N2 N0].
      apply NoDup_cons_iff in N0 as [N3 N0]. apply NoDup_cons_iff in N0 as [N4 _].
      cbn [In] in N1, N2, N3, N4.
      repeat split; intros E; subst; clear - N1 N2 N3 N4; tauto. }
    destruct DIST as (DHP & DRP & DRH & DWP & DWH & DWR & DSP & DSH & DSR & DSW).
    (* the two blocks' bounds *)
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    pose proof (In_LOFKZ LO LBL FK bzb INZ) as IZ0.
    pose proof (In_LBL_heapA LO LBL FK kS INS) as IS0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IZ0)
      as (BZa & BZs & BZt).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IS0)
      as (KSa & KSs & KSt).
    unfold to_ablock in KSa, KSs, KSt. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in KSa, KSs, KSt.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BZa, KSa.
    assert (BZ0 : 0 <= ab_addr bzb) by lia.
    assert (BZT : ab_addr bzb + ab_size bzb <= 2 ^ 64) by lia.
    assert (KS0 : 0 <= ab3_addr kS) by (unfold ab3_addr; lia).
    assert (KST : ab3_addr kS + ab3_size kS <= 2 ^ 64) by (unfold ab3_addr, ab3_size; lia).
    assert (KSL : ab3_addr kS + 128 <= sp - 80) by (unfold ab3_addr, ab3_size in *; lia).
    (* the state's zero shadow, from its heap block *)
    assert (SZS0 : shz0 psegs m (ab3_addr kS) 128).
    { destruct (ablk3_factsA AI _ _ _ _ _ _ HA IS0) as (BKs & BNs & BTs & BMs & _ & _ & SBs).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKs.
      eapply (shz0_of_ablockA m (ab3_addr kS) (ab3_size kS)); [exact SBs| lia| lia| Z.div_mod_to_equations; lia
                                                             | lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia]. }
    (* the model's head: the frees logged, the replay, the tick *)
    unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta.
    rewrite (deflateEnd_runA _ _ _ _ _ CHK). cbn [zg_log zg_tick zg_sched32 zg_cfg zc_strm].
    rewrite app_nil_r, rev_dend_freesA. unfold de_freesA. rewrite EP, EH, ER, EW, ES. cbn [oblkA app map].
    eapply (A_hookF.implMDA_bindD RNG (replay [ZF iP; ZF iH; ZF iR; ZF iW; ZF iS]) _ d st
      (fun (pr : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
         snd pr = sd_blocks d (bremsA [iP; iH; iR; iW; iS] (d_blocks d))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\   (* release path *)
         exists (m1 m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (j : list byte) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
           ms' = MS (mkR (Z_to_bv 64 A_DE_RA_ST) (Z_to_bv 64 (sp - 80)) gp (Z_to_bv 64 RATP_A) u5 u6 u7
                         (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72)) u10 u11 u12 u13 u14 u15 u16 u17
                         (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                         (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (ds_status ds)) (Z_to_bv 64 pv)
                         s8 s9 s10 s11 u28 u29 u30 u31)
                    FR (Z_to_bv 64 A_DE_RA_ST) fc None m' (seg_rom psegs)
           /\ munch [(sp - 80, sp)] m m1 /\ wmono psegs m m1 /\ adeA_frame sp m1 j ra s0 s1 s2 s3 s4 s5 s6 s7
           /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) m'
           /\ psa_so st' = psa_so st /\ mem_inv psegs m' /\ stk psegs m' lo (sp - 80) /\ rt_cellsA m'
           /\ apres (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) (sp - 80) m1 m'
           /\ rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 (ab3_addr kS))] /\ shz0 psegs m' pv 112)).
    - (* ===== the replay ===== *)
      eapply (ade_entryZ AI RESV Lay RNG d st LO LBL FK m sp lo pv (ab3_addr kS) opq (ds_status ds) iP kP
                [ZF iH; ZF iR; ZF iW; ZF iS]);
        [exact GEO| exact FP| exact HA| exact LR| exact BP| exact MI| exact ST| exact RT| exact LOA| exact LOS| exact STOP
        | exact PVL| exact FSTK| exact T1| exact (proj1 CELLS)| exact OPQ| exact (proj1 (proj2 CELLS))
        | exact (proj1 (proj2 (proj2 CELLS)))| exact SZP0| exact SZS0| exact STOK| ].
      intros RNG1 st1 m1 m2 j u5 u6 u7 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 MU1 WM1 FR1 LE1 HA2 SO2 MI2 ST2 KP2.
      assert (CELLS1 : ade_cellsZ m1 pv (ab3_addr kS) opq (ds_status ds) (ab3_addr kP) (ab3_addr kH)
                         (ab3_addr kR) (ab3_addr kW))
        by (eapply ade_cells_munchZ; [exact MU1| exact WM1| lia| lia| lia| lia| exact CELLS]).
      (* the heap after the frame's stores, and the z_stream's zero shadow there and along the walk *)
      assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
        constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
      assert (SZP1 : shz0 psegs m1 pv 112).
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitE0.shz0_keepA m m1 pv 112 SZP0 ltac:(lia) ltac:(lia)).
        intros a' Ha'. apply A_zallocA.rd_keep_eq.
        - apply MU1. assert (XB : SHB <= shadow_of a' < HIGHMEM_LO).
          { unfold amem_rng, SHB, HIGHMEM_LO in PVM. unfold shadow_of, SHB, HIGHMEM_LO.
            clear - Ha' PVM.   (* speed (    ): this lia needs only a''s range and pv's placement (26.7 s over the walk context) *)
            rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
          unfold SHB, HIGHMEM_LO in XB. unfold HIGHMEM_LO in SPH.
          rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
        - intros W0. apply WM1. exact W0. }
      assert (SZPk : forall RNG' st' (L' : list ablk3) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem),
                 AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ L') ++ FK) m' ->
                 apres (map to_ablock (LO ++ L') ++ FK) (sp - 80) m1 m' -> shz0 psegs m' pv 112).
      { intros RNG' st' L' m' HAm KPm.
        exact (zshz_keepZ Lay RNG (psa_m st) Lay RNG' (psa_m st') _ _ (sp - 80) m1 m' bzb pv 112 HA1 HAm
                 (In_LOFKZ LO LBL FK bzb INZ) (In_LOFKZ LO L' FK bzb INZ) KPm Z1 Z2 ltac:(lia) ltac:(lia) SZP1). }
      (* -- head *)
      assert (LR1 : lbl_relA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)) by (apply lbl_relA_remove; exact LR).
      assert (ND1 : List.NoDup (map fst (blk_remove iP (d_blocks d)))) by (apply NoDup_blk_remove; exact NDB).
      assert (BH1 : bmapA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL) iH = Some kH)
        by (rewrite LibRepAP.bmapA_rem; [exact BH| exact NDB| exact DHP| exact LR]).
      assert (BR1 : bmapA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL) iR = Some kR)
        by (rewrite LibRepAP.bmapA_rem; [exact BR| exact NDB| exact DRP| exact LR]).
      assert (BW1 : bmapA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL) iW = Some kW)
        by (rewrite LibRepAP.bmapA_rem; [exact BW| exact NDB| exact DWP| exact LR]).
      assert (BS1 : bmapA (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL) iS = Some kS)
        by (rewrite LibRepAP.bmapA_rem; [exact BS| exact NDB| exact DSP| exact LR]).
      replace (A_DE_RA_PB + 4) with (AddrA.f_deflateEnd + 0x150) by (unfold A_DE_RA_PB; lia).
      eapply (ade_step2Z Lay RNG RNG1 _ st1 LO _ FK m1 m2 sp lo pv opq (ds_status ds)
                (AddrA.f_deflateEnd + 0x150) 120 (AddrA.f_deflateEnd + 0x19c) iH iS kH kS bzb
                [ZF iR; ZF iW; ZF iS] (ab3_addr kP) (ab3_addr kH) (ab3_addr kR) (ab3_addr kW));
        [unfold ade_tab; left; reflexivity| exact GEO| exact FP| exact LE1| exact HA2
        | rewrite d_blocks_sdA; exact LR1| rewrite d_blocks_sdA; exact BH1| rewrite d_blocks_sdA; exact BS1
        | exact MI2| exact ST2| exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK| exact T2
        | exact INZ| exact Z1| exact Z2| exact BZ0| exact BZT| exact KS0| exact SSZ| exact KST| exact OPQ
        | exact KP2| exact CELLS1| exact (proj2 (proj2 (proj2 (proj2 (proj2 CELLS1)))))
        | exact (SZPk _ _ _ _ HA2 KP2)| ].
      intros RNG2 st2 m3 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
      rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
      (* -- prev *)
      assert (LR2 : lbl_relA (blk_remove iH (blk_remove iP (d_blocks d)))
                      (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)))
        by (apply lbl_relA_remove; exact LR1).
      assert (ND2 : List.NoDup (map fst (blk_remove iH (blk_remove iP (d_blocks d))))) by (apply NoDup_blk_remove; exact ND1).
      assert (BR2 : bmapA (blk_remove iH (blk_remove iP (d_blocks d)))
                      (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)) iR = Some kR)
        by (rewrite LibRepAP.bmapA_rem; [exact BR1| exact ND1| exact DRH| exact LR1]).
      assert (BW2 : bmapA (blk_remove iH (blk_remove iP (d_blocks d)))
                      (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)) iW = Some kW)
        by (rewrite LibRepAP.bmapA_rem; [exact BW1| exact ND1| exact DWH| exact LR1]).
      assert (BS2 : bmapA (blk_remove iH (blk_remove iP (d_blocks d)))
                      (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)) iS = Some kS)
        by (rewrite LibRepAP.bmapA_rem; [exact BS1| exact ND1| exact DSH| exact LR1]).
      replace (AddrA.f_deflateEnd + 0x19c + 4) with (AddrA.f_deflateEnd + 0x1a0) by lia.
      eapply (ade_step2Z Lay RNG RNG2 _ st2 LO _ FK m1 m3 sp lo pv opq (ds_status ds)
                (AddrA.f_deflateEnd + 0x1a0) 112 (AddrA.f_deflateEnd + 0x1ec) iR iS kR kS bzb
                [ZF iW; ZF iS] (ab3_addr kP) (ab3_addr kH) (ab3_addr kR) (ab3_addr kW));
        [unfold ade_tab; right; left; reflexivity| exact GEO| exact FP| exact LE2| exact HA3
        | rewrite d_blocks_sdA; exact LR2| rewrite d_blocks_sdA; exact BR2| rewrite d_blocks_sdA; exact BS2
        | exact MI3| exact ST3| exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK| exact T3
        | exact INZ| exact Z1| exact Z2| exact BZ0| exact BZT| exact KS0| exact SSZ| exact KST| exact OPQ
        | exact KP3| exact CELLS1| exact (proj1 (proj2 (proj2 (proj2 (proj2 CELLS1)))))
        | exact (SZPk _ _ _ _ HA3 KP3)| ].
      intros RNG3 st3 m4 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 LE3 HA4 SO4 MI4 ST4 KP4.
      rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
      (* -- window *)
      assert (LR3 : lbl_relA (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                      (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                         (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL))))
        by (apply lbl_relA_remove; exact LR2).
      assert (ND3 : List.NoDup (map fst (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))))
        by (apply NoDup_blk_remove; exact ND2).
      assert (BW3 : bmapA (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                      (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                         (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL))) iW = Some kW)
        by (rewrite LibRepAP.bmapA_rem; [exact BW2| exact ND2| exact DWR| exact LR2]).
      assert (BS3 : bmapA (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                      (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                         (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL))) iS = Some kS)
        by (rewrite LibRepAP.bmapA_rem; [exact BS2| exact ND2| exact DSR| exact LR2]).
      replace (AddrA.f_deflateEnd + 0x1ec + 4) with (AddrA.f_deflateEnd + 0x1f0) by lia.
      eapply (ade_step2Z Lay RNG RNG3 _ st3 LO _ FK m1 m4 sp lo pv opq (ds_status ds)
                (AddrA.f_deflateEnd + 0x1f0) 96 (AddrA.f_deflateEnd + 0x23c) iW iS kW kS bzb
                [ZF iS] (ab3_addr kP) (ab3_addr kH) (ab3_addr kR) (ab3_addr kW));
        [unfold ade_tab; right; right; left; reflexivity| exact GEO| exact FP| exact LE3| exact HA4
        | rewrite d_blocks_sdA; exact LR3| rewrite d_blocks_sdA; exact BW3| rewrite d_blocks_sdA; exact BS3
        | exact MI4| exact ST4| exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK| exact T4
        | exact INZ| exact Z1| exact Z2| exact BZ0| exact BZT| exact KS0| exact SSZ| exact KST| exact OPQ
        | exact KP4| exact CELLS1| exact (proj1 (proj2 (proj2 (proj2 CELLS1))))
        | exact (SZPk _ _ _ _ HA4 KP4)| ].
      intros RNG4 st4 m5 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 LE4 HA5 SO5 MI5 ST5 KP5.
      rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
      (* -- the state *)
      assert (LR4 : lbl_relA (blk_remove iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d)))))
                      (lremA iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                         (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                            (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)))))
        by (apply lbl_relA_remove; exact LR3).
      assert (BS4 : bmapA (blk_remove iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d)))))
                      (lremA iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                         (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                            (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL)))) iS = Some kS)
        by (rewrite LibRepAP.bmapA_rem; [exact BS3| exact ND3| exact DSW| exact LR3]).
      pose proof (LibRepAP.bmapA_In _ _ _ _ BS4) as INS4.
      lazymatch type of INS4 with In _ ?L4 => pose proof (In_LOFKZ LO L4 FK bzb INZ) as IZ4 end.
      pose proof (In_LBL_heapA LO _ FK kS INS4) as IS4.
      pose proof (ade_cells_presZ _ _ _ _ bzb kS _ _ _ _ _ _ _ KP5 IZ4 IS4 BZ0 Z1 Z2 KS0 SSZ KST BZT CELLS1) as CELLS5.
      pose proof (SZPk _ _ _ _ HA5 KP5) as SZP5.
      replace (AddrA.f_deflateEnd + 0x23c + 4) with A_DE_L4 by (unfold A_DE_L4; lia).
      (* release path: the footprint at RNG4 from the heap there (the z_stream's block and the state still listed) *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA5) as SCF4.
      pose proof (adeA_fp_fpkZ Lay RNG RNG4 (psa_m st4) LO _ FK m5 bzb kS sp pv LE4 SCF4 HA5 INZ INS4 Z1 Z2 SSZ SPL FP)
        as FP4.
      eapply (ade_stZ AI RESV Lay RNG4 _ st4 LO _ FK m5 sp lo pv (ab3_addr kS) opq (ds_status ds) iS kS);
        [exact GEO| exact FP4| exact HA5| rewrite d_blocks_sdA; exact LR4
        | rewrite d_blocks_sdA; exact BS4| reflexivity| exact MI5| exact ST5| exact LOA| exact LOS| exact STOP| exact PVL
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact LE4| exact FSTK|];
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_atop; lia
        | exact T5| exact (proj1 CELLS5)| exact OPQ| exact SZP5| ].
      intros RNG5 st5 m6 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE5 HA6 SO6 MI6 ST6 KP6.
      rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
      cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
      pose proof (apres_stepA AI LO iS _ _ FK (sp - 80) m1 m5 m6 KP5 KP6) as KPF.
      pose proof (In_LOFKZ LO
                    (lremA iS (blk_remove iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d)))))
                       (lremA iW (blk_remove iR (blk_remove iH (blk_remove iP (d_blocks d))))
                          (lremA iR (blk_remove iH (blk_remove iP (d_blocks d)))
                             (lremA iH (blk_remove iP (d_blocks d)) (lremA iP (d_blocks d) LBL))))) FK bzb INZ) as IZ6.
      cbn [snd]. rewrite bremsA_five, lremsA_five.
      split; [reflexivity|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE4 LE5)|].
      exists m1, m6, j, t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'.
      split; [reflexivity|].
      split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
      split; [exact HA6|].
      split; [rewrite SO6, SO5, SO4, SO3, SO2; reflexivity|].
      split; [exact MI6|]. split; [exact ST6|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA6 RT)|].
      split; [exact KPF|].
      split.
      { apply (rw_cells_hdA _ _ _ _ [C8 (Z_to_bv 64 AddrA.f_zcalloc); C8 (Z_to_bv 64 ZcFreeA.A_ZCFREE); C8 (Z_to_bv 64 opq)]).
        pose proof (proj1 CELLS1) as ZS1. unfold ade_strmZ, ade_strm in ZS1.
        eapply (rw_cells_pres_blkA AI); [exact KPF| exact ZS1| exact IZ6| ..]; cbn; lia. }
      rewrite <- lremsA_five in KPF, HA6.
      exact (SZPk _ _ _ _ HA6 KPF).
    - (* ===== the tick's write-back and the return ===== *)
      intros [] d5 st5 RNG5 ms5 (ED5 & LE5 & m1 & m5 & j & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                  & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & FR1 & HA5 & SO5 & MI5 & ST5 & RT5 & KP5
                                  & ZC5 & SZ5).
      cbn [snd] in ED5. subst d5 ms5.
      apply A_zallocA.implMDA_modify_ret.
      assert (FR5 : adeA_frame sp m5 j ra s0 s1 s2 s3 s4 s5 s6 s7).
      { unfold adeA_frame in *. eapply (rw_cells_pres_stkA AI); [exact KP5| exact FR1| lia| lia| cbn; lia]. }
      pose proof (In_LOFKZ LO (lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) FK bzb INZ) as IZ5.
      (* release path: the state is freed; adeA_fpz from the z_stream's block at RNG5 *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA5) as SCF5.
      eapply A_de2F.adeA_ret_ok; [exact GEO| exact (adeA_fpz_fpkZ Lay RNG RNG5 _ _ m5 bzb sp pv _ LE5 SCF5 HA5 IZ5 Z1 Z2 SPL FP)
                                 | exact ST5| exact MI5| exact RT5| exact FR5| exact ZC5| exact SZ5| exact STOK| ].
      intros m6 b1 MU6 WM6 MI6 RT6 ST6 ZS6 SZ6.
      split; [exact LE5|].
      exists u5, u6, u7, b1, u12, u13, u14, u15, u16, u17, u28, u29, u30, u31, m6.
      split; [reflexivity|].
      split; [reflexivity|].
      split; [cbn [snd]; apply A_hookF.sd_alloc_n_selfA|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA5| exact MU6| exact WM6|].
        constructor; [| constructor]. right; left. exists bzb. split; [exact IZ5|].
        cbn; lia. }
      split; [exact SO5|]. split; [exact MI6|]. split; [exact ST6|]. split; [exact RT6|]. split; [exact ZS6|].
      intros a Ha HC NX.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres_weaken CI _ _ (sp - 80) sp m1 m5 KP5
                    ltac:(lia) (fun b Hb => Hb)) as KP5'.
      destruct (KP5' a Ha HC) as [E5 W5].
      pose proof (ZdEndA7.aclient_lt_atopA AI _ _ _ _ _ _ _ HA5 HC) as AL.
      assert (E1 : m1 (wa a) = m (wa a)).
      { apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [dlia_l| exact I]. }
      assert (E6 : m6 (wa a) = m5 (wa a)).
      { apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      split; [rewrite E6, E5, E1; reflexivity|].
      intros W0. apply WM6. apply W5. apply WM1. exact W0.
  Qed.
End Walk.
