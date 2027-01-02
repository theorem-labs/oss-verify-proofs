(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zd/ZdEndA6.v (       , md5                                 ) by               (one statement line, the image footprint premise: the 11-15 hex image base and length -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo), as in my ZdEndA4 and      's Tr2 A_deStmt) +              (28 From paths, 35 qualified names); claim                  (    , the import chain of my      reclaim of ZdEndA7). Imports my Zi/A_hookF and Zd/A_deF, A_de2F, ZdEndA1-A5. *)
(* reloc14 133b15227cee5ffec6dd46c1b4bb3eb6 *)
(*              (ASan deflate, deflateEnd's kill, part 6,           ): the proof of ZdEndA4.dend_walkA (layer 1 of the
   kill). [ade_step2A] wraps ZdEndA2.ade_stepA with the walk's bookkeeping (the cells it reads from the memory after
   the entry's frame through the frees' client keeps, the zero shadow from the heap, the keeps composed); the theorem
   chains ZdEndA3.ade_entryA, three ade_step2A (head, prev, window), ZdEndA3.ade_stA and A_de2F.adeA_ret under the model's
   head (zliftD: deflateEnd_m logs the five frees; the replay split from the tick's write-back by implMDA_bindD). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_deStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_deF A_de2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdEndA1 ZdEndA2 ZdEndA3 ZdEndA4 ZdEndA5.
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

Lemma adeA_fp_mono : forall RNG RNG' sp pv S, fp_le RNG RNG' -> adeA_fp RNG sp pv S -> adeA_fp RNG' sp pv S.
Proof.
  intros RNG RNG' sp pv S LE (F1 & F2 & F3 & F4 & F5 & F6).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply rng_fp_le; eassumption.
Qed.

Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI).

  (** release path (              ): adeA_fp across a free (fpk), the z_stream and the state still listed. The image
      and the frame are zone-apart by numbers; the blocks' ranges and shadows come back from the heap at the new
      footprint (ade_geo_fpA there) *)
  Lemma adeA_fp_fpkA : forall Lay RNG RNG' st (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (bz kS : ablk3) sp lo pv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->
    AHEAPa Lay RNG' st (map to_ablock (LO ++ LBL) ++ FK) m -> In bz LO -> In kS LBL ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
    ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS ->
    ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
    rng RNG lo (al_top Lay - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    adeA_fp RNG' sp pv (ab3_addr kS + 32).
  Proof.
    intros Lay RNG RNG' st LO LBL FK m bz kS sp lo pv K HA IZ IS Z1 Z2 Z8 S1 LOA LOS SP16 STOP FSTK FIMG.
    pose proof (@ATOP_lo rc) as ALO.
    refine (proj1 (proj2 (ade_geo_fpA AI Lay RNG' st LO LBL FK m bz kS sp lo pv HA IZ IS Z1 Z2 Z8 S1 LOA LOS SP16 STOP
                            _ _))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact FSTK|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_atop. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact FIMG|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI. lia.
  Qed.

  (** release path (              ): after the state's free, A_deStmt.adeA_fpz - the image and the frame by numbers,
      the z_stream and its shadow from its block, still listed at the new footprint *)
  Lemma adeA_fpz_fpkA : forall Lay RNG RNG' st LB (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (bz : ablk3) sp pv S,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' -> AHEAPa Lay RNG' st LB m -> In (to_ablock bz) LB ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 -> HIGHMEM_LO <= sp - 80 ->
    adeA_fp RNG sp pv S -> adeA_fpz RNG' sp pv.
  Proof.
    intros Lay RNG RNG' st LB m bz sp pv S K HA IZ Z1 Z2 Z8 SPL (F1 & F2 & _).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IZ) as (BK & BN & BTOP & BM16 & RZ & RZS & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RZS.
    rewrite !Z.shiftr_div_pow2 in RZS by lia. change (2 ^ 3) with 8 in RZS.
    unfold adeA_fpz. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|];
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_img;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|];
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_hm; unfold HIGHMEM_LO in SPL; lia|].
    split; [eapply rng_sub; [exact RZ| lia| lia]|].
    eapply rng_sub; [exact RZS| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia].
  Qed.

  (** one TRY_FREE with the walk's bookkeeping: the cells from the memory after the entry's frame (m1) *)
  Lemma ade_step2A : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG0 RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m1 m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (sp lo pv opq stv L0 off rr : Z) (i iS : N)
      (blk bz kS : ablk3) (rest : list zev) (Pp Hh Rr Ww : Z)
      (y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    In (L0, off, rr) ade_tab -> adeA_geo sp lo pv (ab3_addr kS + 32) -> adeA_fp RNG0 sp pv (ab3_addr kS + 32) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG0 RNG ->   (* release path: the frees so far *)
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL i = Some blk -> bmapA (d_blocks d) LBL iS = Some kS ->
    mem_inv psegs m -> stk psegs m lo (sp - 80) -> ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp <= al_top Lay ->
    pv + 112 <= lo -> rng RNG0 lo (al_top Lay - lo) -> In [AFREE_PC; rr] (al_U Lay) ->
    In bz LO -> ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
    0 <= ab3_addr bz -> ab3_addr bz + ab3_size bz <= 2 ^ 64 ->
    0 <= ab3_addr kS -> ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS -> ab3_addr kS + ab3_size kS <= 2 ^ 64 ->
    0 <= opq < 2 ^ 64 ->
    apres (map to_ablock (LO ++ LBL) ++ FK) (sp - 80) m1 m ->
    ade_cellsA m1 pv (ab3_addr kS + 32) opq stv Pp Hh Rr Ww ->
    rw_cells psegs m1 (ab3_addr kS + 32 + off) [C8 (Z_to_bv 64 (ab3_addr blk + HOOK_HDR_A))] ->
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
    intros Lay RNG0 RNG d st LO LBL FK m1 m sp lo pv opq stv L0 off rr i iS blk bz kS rest Pp Hh Rr Ww
      y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      IN GEO FP0 LE HA LR BM BS MI ST LOA LOS STOP PVL FSTK U2 INZ Z1 Z2 Z8 Z0 Z3 S0 S1 S2 OPQ KP CELLS PF K.
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    pose proof (In_LO_heapA LO LBL FK bz INZ) as IZ'. pose proof (In_LBL_heapA LO LBL FK kS INS) as IS'.
    pose proof (ade_cells_presA AI _ _ _ _ bz kS _ _ _ _ _ _ _ KP IZ' IS' Z0 Z1 Z2 S0 S1 S2 Z3 CELLS) as CELLS'.
    destruct (ade_shzA AI _ _ _ _ _ bz kS pv HA IZ' IS' Z1 Z2 Z8 S1) as [SZP SZS].
    assert (OFF : off = 120 \/ off = 112 \/ off = 96)
      by (unfold ade_tab in IN; cbn [In] in IN; destruct IN as [E|[E|[E|[]]]]; injection E; intros; subst; tauto).
    assert (PF' : rw_cells psegs m (ab3_addr kS + 32 + off) [C8 (Z_to_bv 64 (ab3_addr blk + HOOK_HDR_A))]).
    { eapply (rw_cells_pres_blkA AI); [exact KP| exact PF| exact IS'| ..]; cbn; unfold ab3_addr, ab3_size in *; lia. }
    pose proof GEO as (_ & SP16 & _).
    pose proof (@ATOP_lo rc) as ALO.
    (* release path: the footprint at RNG from the heap there (both blocks still listed) *)
    assert (FSTK' : rng RNG lo (al_top Lay - lo)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact FSTK|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_atop. lia. }
    pose proof (adeA_fp_fpkA Lay RNG0 RNG (psa_m st) LO LBL FK m bz kS sp lo pv LE HA INZ INS Z1 Z2 Z8 S1 LOA LOS SP16 STOP
                  FSTK (proj1 FP0)) as FP.
    eapply (ade_stepA AI RESV Lay RNG d st LO LBL FK m sp lo pv (ab3_addr kS + 32) opq stv L0 off rr i blk rest);
      [exact IN| exact GEO| exact FP| exact HA| exact LR| exact BM| exact MI| exact ST
      | exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK'| exact U2
      | exact (proj1 CELLS')| exact OPQ| exact PF'| exact SZP| exact SZS| ].
    intros RNG' st' m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 LE' HA' SOE MI' ST' KP'.
    apply K; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE LE')| exact HA'| exact SOE
             | exact MI'| exact ST'|].
    exact (apres_stepA AI LO i (d_blocks d) LBL FK (sp - 80) m1 m m' KP KP').
  Qed.
End Walk.
