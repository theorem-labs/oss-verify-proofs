(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zd/ZdEndA3.v (       , md5                                 ) by               (no change: no image address or literal in the text) +              (23 From paths, 28 qualified names); claim                   Imports my Zd/A_deF, A_de2F, ZdEndA1, ZdEndA2; all other imports in        *)
(*              (ASan deflate, deflateEnd's kill, part 3,           ): the first and last stages of the deflateEnd walk
   in implMDA form (ZdEndA2.ade_stepA is the middle one):
   - [ade_entryA]: deflateEnd's entry -> head's join point: the frame (A_deF.adeA_enterW), pending_buf's free through
     the hook (ZdEndA1.ade_hfreeA), back (A_de2F.adeA_back);
   - [ade_stA]: the last join point (A_DE_L4) -> the return address of zfree(opaque, state): A_de2F.adeA_st, the
     state's free. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_deStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_deF A_de2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdEndA1 ZdEndA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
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

Section Stages.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).

  (** deflateEnd's entry -> head's join point (pending_buf freed) *)
  Lemma ade_entryA : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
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
    rw_cells psegs m (pv + 56) (ade_strm S A_FA_ZALLOC A_FA_ZFREE opq) -> 0 <= opq < 2 ^ 64 ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 stv)] ->
    rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 (ab3_addr blk + HOOK_HDR_A))] ->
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
                                 | exact SZP| exact SZS| unfold A_FA_ZALLOC; lia| unfold A_FA_ZFREE; lia
                                 | unfold A_FA_ZFREE; reflexivity| exact OPQ| exact STOK| unfold HOOK_HDR_A; lia| ].
    intros m1 j a3 a4 MU1 WM1 MI1 RT1 ST1 FR1 ZS1 CS1 PF1 SZP1 SZS1.
    apply evtF_done.
    (* the heap after the frame's stores (the frame is a client range of the stack) *)
    assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
      constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
    unfold HOOK_HDR_A in *.
    eapply (ade_hfreeA AI RESV Lay RNG d st LO LBL FK m1);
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

  (** the last join point -> the return address of zfree(opaque, state) (the state freed; the replay done) *)
  Lemma ade_stA : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (sp lo pv S opq stv : Z) (b : N)
      (blk : ablk3)
      (y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S ->
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk -> S = ab3_addr blk + HOOK_HDR_A ->
    mem_inv psegs m -> stk psegs m lo (sp - 80) -> ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp <= al_top Lay ->
    pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_DE_RA_ST] (al_U Lay) ->
    rw_cells psegs m (pv + 56) (ade_strm S A_FA_ZALLOC A_FA_ZFREE opq) -> 0 <= opq < 2 ^ 64 -> shz0 psegs m pv 112 ->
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
    eapply A_de2F.adeA_st_ok; [exact GEO| exact FP| exact MI| exact ZS| exact SZP| unfold A_FA_ZFREE; lia
                              | unfold A_FA_ZFREE; reflexivity| exact OPQ| ].
    apply evtF_done.
    subst S. unfold HOOK_HDR_A in *.
    eapply (ade_hfreeA AI RESV Lay RNG d st LO LBL FK m);
      [exact HA| exact LR| exact BM| exact MI| exact ST| lia| lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; lia| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
    rewrite ret_pc_even by lia.
    exact (K RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP).
  Qed.
End Stages.
