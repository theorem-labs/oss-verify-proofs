(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_deStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_deFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_de2FS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA2S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA3S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA4S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA5S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA1WS.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.

Lemma adeA_fp_mono : forall RNG RNG' sp pv S, fp_le RNG RNG' -> adeA_fp RNG sp pv S -> adeA_fp RNG' sp pv S.
Proof.
  intros RNG RNG' sp pv S LE (F1 & F2 & F3 & F4 & F5 & F6).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply rng_fp_le; eassumption.
Qed.

Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis FISHZ : AFreeIshzSAU.AFREE_ISHZ AI.
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI).

  Lemma adeA_fp_fpkA : forall Lay RNG RNG' st (LO LBL : list ablk3) (FK : list ablock) (m : mem) (bz kS : ablk3) sp lo pv,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' ->
    AHEAPa Lay RNG' st (map to_ablock (LO ++ LBL) ++ FK) m -> In bz LO -> In kS LBL ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
    ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS ->
    ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
    rng RNG lo (al_top Lay - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    adeA_fp RNG' sp pv (ab3_addr kS + 32).
  Proof.
    intros Lay RNG RNG' st LO LBL FK m bz kS sp lo pv K HA IZ IS Z1 Z2 Z8 S1 LOA LOS SP16 STOP FSTK FIMG.
    pose proof (@ATOP_lo rc) as ALO.
    refine (proj1 (proj2 (ade_geo_fpA AI Lay RNG' st LO LBL FK m bz kS sp lo pv HA IZ IS Z1 Z2 Z8 S1 LOA LOS SP16 STOP
                            _ _))).
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact FSTK|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact FIMG|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI. lia.
  Qed.

  Lemma adeA_fpz_fpkA : forall Lay RNG RNG' st LB (m : mem) (bz : ablk3) sp pv S,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' -> AHEAPa Lay RNG' st LB m -> In (to_ablock bz) LB ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 -> HIGHMEM_LO <= sp - 64 ->
    adeA_fp RNG sp pv S -> adeA_fpz RNG' sp pv.
  Proof.
    intros Lay RNG RNG' st LB m bz sp pv S K HA IZ Z1 Z2 Z8 SPL (F1 & F2 & _).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IZ) as (BK & BN & BTOP & BM16 & RZ & RZS & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RZS.
    rewrite !Z.shiftr_div_pow2 in RZS by lia. change (2 ^ 3) with 8 in RZS.
    unfold adeA_fpz. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact F1|];
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img;
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI; lia|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact F2|];
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_hm; unfold HIGHMEM_LO in SPL; lia|].
    split; [eapply rng_sub; [exact RZ| lia| lia]|].
    eapply rng_sub; [exact RZS| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia].
  Qed.

  Lemma ade_step2A : forall (Lay : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG0 RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock) (m1 m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (sp lo pv opq stv L0 off rr : Z) (i iS : N)
      (blk bz kS : ablk3) (rest : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zev) (Pp Hh Rr Ww : Z)
      (y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop),
    In (L0, off, rr) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmtS.ade_tab -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmtS.adeA_geo sp lo pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmtS.adeA_fp RNG0 sp pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG0 RNG ->
    AHEAPa Lay RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL i = Some blk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL iS = Some kS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 64) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp <= al_top Lay ->
    pv + 112 <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG0 lo (al_top Lay - lo) -> In [AFREE_PC; rr] (al_U Lay) ->
    In bz LO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz -> pv mod 8 = 0 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz <= 2 ^ 64 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32 + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size kS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size kS <= 2 ^ 64 ->
    0 <= opq < 2 ^ 64 ->
    apres (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ LBL) ++ FK) (sp - 64) m1 m ->
    ishz_keepA m1 m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndStmtAS.ade_cellsA m1 pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32) opq stv Pp Hh Rr Ww ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32 + off) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A))] ->
    (forall (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (st' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG0 RNG' ->
       AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) ++ FK) m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so st ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 64) ->
       apres (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 64) m1 m' ->
       ishz_keepA m1 m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG' (replay rest (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)))) st' Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA2S.ade_jms rr sp pv stv (Z_to_bv 64 rr) y3 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 y23 y24 y25 y26 y27 z28 z29 z30 z31
                  FR fc m')) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (replay (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.ZF i :: rest) d) st Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA2S.ade_jms L0 sp pv stv y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc m).
  Proof.
    intros Lay RNG0 RNG d st LO LBL FK m1 m sp lo pv opq stv L0 off rr i iS blk bz kS rest Pp Hh Rr Ww
      y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      IN GEO FP0 LE HA LR BM BS MI ST LOA LOS STOP PVL FSTK U2 INZ Z1 Z2 Z8 Z0 Z3 S0 S1 S2 OPQ KP IK0 CELLS PF K.
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    pose proof (In_LO_heapA LO LBL FK bz INZ) as IZ'. pose proof (In_LBL_heapA LO LBL FK kS INS) as IS'.
    pose proof (ade_cells_presA AI _ _ _ _ bz kS _ _ _ _ _ _ _ KP IZ' IS' Z0 Z1 Z2 S0 S1 S2 Z3 CELLS) as CELLS'.
    destruct (ade_shzA AI _ _ _ _ _ bz kS pv HA IZ' IS' Z1 Z2 Z8 S1) as [SZP SZS].
    assert (OFF : off = 120 \/ off = 112 \/ off = 96)
      by (unfold ade_tab in IN; cbn [In] in IN; destruct IN as [E|[E|[E|[]]]]; injection E; intros; subst; tauto).
    assert (PF' : rw_cells psegsAUS m (ab3_addr kS + 32 + off) [C8 (Z_to_bv 64 (ab3_addr blk + HOOK_HDR_A))]).
    { eapply (rw_cells_pres_blkA AI); [exact KP| exact PF| exact IS'| ..]; cbn; unfold ab3_addr, ab3_size in *; lia. }
    pose proof GEO as (_ & SP16 & _).
    pose proof (@ATOP_lo rc) as ALO.

    assert (FSTK' : rng RNG lo (al_top Lay - lo)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact LE| exact FSTK|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop. lia. }
    pose proof (adeA_fp_fpkA Lay RNG0 RNG (psa_m st) LO LBL FK m bz kS sp lo pv LE HA INZ INS Z1 Z2 Z8 S1 LOA LOS SP16 STOP
                  FSTK (proj1 FP0)) as FP.
    eapply (ade_stepA AI RESV FISHZ Lay RNG d st LO LBL FK m sp lo pv (ab3_addr kS + 32) opq stv L0 off rr i blk rest);
      [exact IN| exact GEO| exact FP| exact HA| exact LR| exact BM| exact MI| exact ST
      | exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK'| exact U2
      | exact (proj1 CELLS')| exact OPQ| exact PF'| exact SZP| exact SZS| ].
    intros RNG' st' m' z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 LE' HA' SOE MI' ST' KP' IK'.
    apply K; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ LE LE')| exact HA'| exact SOE
             | exact MI'| exact ST'| | exact (ishz_keepA_trans _ _ _ IK0 IK')].
    exact (apres_stepA AI LO i (d_blocks d) LBL FK (sp - 64) m1 m m' KP KP').
  Qed.
End Walk.
