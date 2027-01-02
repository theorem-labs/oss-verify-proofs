(*              (zc item 3, deflateInit2_ at zlib's own hooks): the zc twin of my ZdInitEndA1 (                 , then
   by hand). deflateEnd's TRY_FREEs with the buffer OPTIONAL, at HKA_ZC: zcfree, no block header, the z_stream in any
   listed block (compress2's is a fake frame). A slot [o : option (N * ablk3)] is the block's id and its heap block, or
   None; its pointer is [oval o] (the block's address, or 0); its frees are [map ZF (oids o)]:
   - [ade_oentryA]: deflateEnd's entry to head's join point: ZdEndZcA.ade_entryZ (pending_buf granted) or
     A_deF.adeA_enter0 (NULL) with the frame's stores;
   - [ade_ostepA]: one TRY_FREE of head / prev / window: ZdEndZcA.ade_step2Z (granted) or A_de2F.adeA_tf0 (NULL,
     nothing written); the z_stream's zero shadow is a premise (ZdEndZcA.zshz_keepZ carries it).
   The table and the library's block list after a slot: bremsA (oids o) / lremsA (oids o). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHookA ZcHkStmtIA ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdEndA1 ZdEndA2 ZdEndA3 ZdEndA4 ZdEndA5 ZdEndA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcFreeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdEndZcA.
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

(** a buffer slot: its block's id and heap block, or NULL *)
Definition oids (o : option (N * ablk3)) : list N := match o with Some (i, _) => [i] | None => [] end.
Definition oval (o : option (N * ablk3)) : Z := match o with Some (_, k) => ab3_addr k | None => 0 end.
Definition oslot (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (o : option (N * ablk3)) : Prop :=
  match o with Some (i, k) => bmapA bl LBL i = Some k | None => True end.

Lemma lremsA_one : forall i bl LBL, lremsA [i] bl LBL = lremA i bl LBL.
Proof. reflexivity. Qed.
Lemma bremsA_one : forall i (bl : list (N * (aptrA * Z))), bremsA [i] bl = blk_remove i bl.
Proof. intros i bl. cbn [bremsA]. apply LibRepAP.bremA_remove. Qed.

Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI).

  Lemma apres_reflA : forall LB SP (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem), apres LB SP m m.
  Proof. intros LB SP m a _ _. split; [reflexivity| intros W; exact W]. Qed.

  (** deflateEnd's entry -> head's join point, pending_buf's slot granted or NULL *)
  Lemma ade_oentryA : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (sp lo pv S opq stv : Z)
      (o : option (N * ablk3)) (rest : list zev)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32) (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S ->
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    oslot (d_blocks d) LBL o ->
    mem_inv psegs m -> stk psegs m lo sp -> rt_cellsA m ->
    ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp <= al_top Lay -> pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_DE_RA_PB] (al_U Lay) ->
    rw_cells psegs m (pv + 56) (ZdEndZcA.ade_strmZ S opq) -> 0 <= opq < 2 ^ 64 ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 stv)] ->
    rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 (oval o))] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 128 -> drk_status_ok stv ->
    (forall (RNG' : footprint) (st' : PStateA) (m1 m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (j : list byte)
            (r1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(sp - 80, sp)] m m1 -> wmono psegs m m1 -> adeA_frame sp m1 j x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (oids o) (d_blocks d) LBL) ++ FK) m' ->
       psa_so st' = psa_so st -> mem_inv psegs m' -> stk psegs m' lo (sp - 80) ->
       apres (map to_ablock (LO ++ lremsA (oids o) (d_blocks d) LBL) ++ FK) (sp - 80) m1 m' ->
       implMDA RNG' (replay rest (sd_blocks d (bremsA (oids o) (d_blocks d)))) st' Q
         (ade_jms (A_DE_RA_PB + 4) sp pv stv r1 x3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 x24 x25 x26 x27 z28 z29 z30 z31
                  FR fc m')) ->
    implMDA RNG (replay (map ZF (oids o) ++ rest) d) st Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 A_DE) fc None m (seg_rom psegs)).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv S opq stv o rest
      x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc Q
      GEO FP HA LR OS MI ST RT LOA LOS STOP PVL FSTK U2 ZS OPQ CS0 PF SZP SZS STOK K.
    destruct o as [[i k]|]; cbn [oids oval oslot map app] in *.
    - eapply (ZdEndZcA.ade_entryZ AI RESV Lay RNG d st LO LBL FK m sp lo pv S opq stv i k rest);
        [exact GEO| exact FP| exact HA| exact LR| exact OS| exact MI| exact ST| exact RT| exact LOA| exact LOS| exact STOP
        | exact PVL| exact FSTK| exact U2| exact ZS| exact OPQ| exact CS0| exact PF| exact SZP| exact SZS| exact STOK| ].
      intros RNG' st' m1 m' j z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 MU1 WM1 FR1 LE HA' SOE MI' ST' KP.
      pose proof (K RNG' st' m1 m' j (Z_to_bv 64 A_DE_RA_PB) z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
                    MU1 WM1 FR1 LE HA' SOE MI' ST' KP) as K1.
      rewrite bremsA_one in K1. exact K1.
    - pose proof GEO as (G1 & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
      pose proof (proj1 ST) as LO0.
      apply A_zallocA.implMDA_prefix.
      eapply A_deF.adeA_enter0_ok; [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZS| exact CS0| exact PF
                                   | exact SZP| exact SZS| unfold ZcFreeA.A_ZCFREE; lia| unfold ZcFreeA.A_ZCFREE; lia
                                   | unfold ZcFreeA.A_ZCFREE; reflexivity| exact OPQ| exact STOK| ].
      intros m1 j a1 a2 a3 a4 MU1 WM1 MI1 RT1 ST1 FR1 ZS1 CS1 PF1 SZP1 SZS1.
      apply evtF_done.
      assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
        constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
      pose proof (K RNG st m1 m1 j x1 x5 x6 x7 a1 a2 a3 a4 x15 x16 x17 x28 x29 x30 x31 MU1 WM1 FR1
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl Lay RNG) HA1
                    eq_refl MI1 ST1 (apres_reflA _ _ m1)) as K1.
      cbn [bremsA] in K1. rewrite A_hookF.sd_blocks_idA in K1.
      replace (A_DE_RA_PB + 4) with (AddrA.f_deflateEnd + 0x150) in K1 by (unfold A_DE_RA_PB; lia).
      exact K1.
  Qed.

  (** one TRY_FREE of head / prev / window, the slot granted or NULL *)
  Lemma ade_ostepA : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG0 RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m1 m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (sp lo pv opq stv L0 off rr : Z)
      (o : option (N * ablk3)) (iS : N) (bz : ablock) (kS : ablk3) (rest : list zev) (Pp Hh Rr Ww : Z)
      (y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    In (L0, off, rr) ade_tab -> adeA_geo sp lo pv (ab3_addr kS) -> adeA_fp RNG0 sp pv (ab3_addr kS) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG0 RNG ->   (* release path: the frees so far *)
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    oslot (d_blocks d) LBL o -> bmapA (d_blocks d) LBL iS = Some kS ->
    mem_inv psegs m -> stk psegs m lo (sp - 80) -> ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp <= al_top Lay ->
    pv + 112 <= lo -> rng RNG0 lo (al_top Lay - lo) -> In [AFREE_PC; rr] (al_U Lay) ->
    In bz (map to_ablock LO ++ FK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz <= pv ->
    pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bz ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bz <= 2 ^ 64 ->
    0 <= ab3_addr kS -> ab3_addr kS + 128 <= ab3_addr kS + ab3_size kS -> ab3_addr kS + ab3_size kS <= 2 ^ 64 ->
    0 <= opq < 2 ^ 64 ->
    apres (map to_ablock (LO ++ LBL) ++ FK) (sp - 80) m1 m ->
    ZdEndZcA.ade_cellsZ m1 pv (ab3_addr kS) opq stv Pp Hh Rr Ww ->
    rw_cells psegs m1 (ab3_addr kS + off) [C8 (Z_to_bv 64 (oval o))] ->
    shz0 psegs m pv 112 ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem)
            (r1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG0 RNG' ->
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (oids o) (d_blocks d) LBL) ++ FK) m' ->
       psa_so st' = psa_so st -> mem_inv psegs m' -> stk psegs m' lo (sp - 80) ->
       apres (map to_ablock (LO ++ lremsA (oids o) (d_blocks d) LBL) ++ FK) (sp - 80) m1 m' ->
       implMDA RNG' (replay rest (sd_blocks d (bremsA (oids o) (d_blocks d)))) st' Q
         (ade_jms (rr + 4) sp pv stv r1 y3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 y24 y25 y26 y27 z28 z29 z30 z31 FR fc m')) ->
    implMDA RNG (replay (map ZF (oids o) ++ rest) d) st Q
      (ade_jms L0 sp pv stv y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 FR fc m).
  Proof.
    intros Lay RNG0 RNG d st LO LBL FK m1 m sp lo pv opq stv L0 off rr o iS bz kS rest Pp Hh Rr Ww
      y1 y3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      IN GEO FP0 LE HA LR OS BS MI ST LOA LOS STOP PVL FSTK U2 INZ Z1 Z2 Z0 Z3 S0 S1 S2 OPQ KP CELLS PF SZP K.
    destruct o as [[i k]|]; cbn [oids oval oslot map app] in *.
    - eapply (ZdEndZcA.ade_step2Z AI RESV Lay RNG0 RNG d st LO LBL FK m1 m sp lo pv opq stv L0 off rr i iS k kS bz rest
                Pp Hh Rr Ww);
        [exact IN| exact GEO| exact FP0| exact LE| exact HA| exact LR| exact OS| exact BS| exact MI| exact ST| exact LOA
        | exact LOS| exact STOP| exact PVL| exact FSTK| exact U2| exact INZ| exact Z1| exact Z2| exact Z0| exact Z3
        | exact S0| exact S1| exact S2| exact OPQ| exact KP| exact CELLS| exact PF| exact SZP| ].
      intros RNG' st' m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 LE' HA' SOE MI' ST' KP'.
      pose proof (K RNG' st' m' (Z_to_bv 64 rr) z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 LE' HA' SOE MI' ST' KP')
        as K1.
      rewrite bremsA_one in K1. exact K1.
    - pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
      pose proof (ZdEndZcA.In_LOFKZ LO LBL FK bz INZ) as IZ'. pose proof (In_LBL_heapA LO LBL FK kS INS) as IS'.
      pose proof (ZdEndZcA.ade_cells_presZ AI _ _ _ _ bz kS _ _ _ _ _ _ _ KP IZ' IS' Z0 Z1 Z2 S0 S1 S2 Z3 CELLS) as CELLS'.
      assert (SZS : shz0 psegs m (ab3_addr kS) 128).
      { destruct (ablk3_factsA AI _ _ _ _ _ _ HA IS') as (BKs & BNs & BTs & BMs & _ & _ & SBs).
        pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKs.
        eapply (shz0_of_ablockA m (ab3_addr kS) (ab3_size kS)); [exact SBs| lia| lia| Z.div_mod_to_equations; lia
                                                               | lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia]. }
      assert (OFF : off = 120 \/ off = 112 \/ off = 96)
        by (unfold ade_tab in IN; cbn [In] in IN; destruct IN as [E|[E|[E|[]]]]; injection E; intros; subst; tauto).
      assert (PF' : rw_cells psegs m (ab3_addr kS + off) [C8 (Z_to_bv 64 0)]).
      { eapply (rw_cells_pres_blkA AI); [exact KP| exact PF| exact IS'| ..]; cbn; unfold ab3_addr, ab3_size in *; lia. }
      (* release path: the footprint at RNG from the heap there (the z_stream's block and the state still listed) *)
      pose proof GEO as (_ & _ & _ & SPL & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA) as SCF.
      pose proof (ZdEndZcA.adeA_fp_fpkZ AI Lay RNG0 RNG (psa_m st) LO LBL FK m bz kS sp pv LE SCF HA INZ INS Z1 Z2 S1 SPL
                    FP0) as FP.
      unfold ade_jms.
      apply A_zallocA.implMDA_prefix.
      eapply A_de2F.adeA_tf0_ok; [exact IN| exact GEO| exact FP| exact MI
                                 | exact (proj1 CELLS')| exact PF'| exact SZP| exact SZS| ].
      intros a1 a2. apply evtF_done.
      pose proof (K RNG st m y1 y5 y6 y7 a1 a2 y13 y14 y15 y16 y17 y28 y29 y30 y31 LE HA eq_refl MI ST KP) as K1.
      cbn [bremsA] in K1. rewrite A_hookF.sd_blocks_idA in K1.
      exact K1.
  Qed.
End Walk.
