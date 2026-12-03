(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_deStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require A_deF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require A_de2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import ZdEndA1W.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

 
 
 
 
Lemma shz0_of_ablockA : forall (m : word -> option byte) (A n P len : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A n -> 0 <= A -> A + n <= 2^60 -> A mod 8 = 0 ->
  A <= P -> P + len <= A + n -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
  shz0 psegs m P len.
Proof.
  intros m A n P len SB A0 AN AM PA PL PM LM L0.
  pose proof (nshz_pos P len ltac:(lia) L0) as Hn.
  unfold shz0, u8ro, bytes_at, shadow_of. rewrite repeat_length.
  assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi.
  set (g := P / 8 + Z.of_nat i - A / 8).
  assert (G0 : 0 <= g) by (subst g; Z.div_mod_to_equations; lia).
  assert (G8 : 8 * g + 8 <= n) by (subst g; Z.div_mod_to_equations; lia).
  specialize (SB g G0 ltac:(lia)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa in SB.
  rewrite Z.shiftr_div_pow2 in SB by lia. change (2 ^ 3) with 8 in SB.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa.
  replace (P / 8 + 2147450880 + Z.of_nat i) with (2147450880 + A / 8 + g) by (subst g; lia).
  rewrite SB. rewrite nth_error_repeat by exact Hi.
  replace (8 * g + 8 <=? n) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Section Kit.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

   
  Lemma rw_cells_presA : forall LB SP (m m' : mem) A cs,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' -> rw_cells psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) ->
       0 <= x < 2^64 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP x) ->
    rw_cells psegs m' A cs.
  Proof.
    intros LB SP m m' A cs KP RC HX. eapply RtCellsHeapA.rw_cells_keep; [exact RC|].
    intros x Hx. destruct (HX x Hx) as [R C]. destruct (KP x R C) as [E W].
    apply A_zallocA.rd_keep_eq; assumption.
  Qed.

   
  Lemma rw_cells_pres_blkA : forall LB SP (m m' : mem) A cs blk,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' -> rw_cells psegs m A cs ->
    In blk LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk <= A ->
    A + Z.of_nat (cells_size cs) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk
                                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_size blk ->
    0 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    rw_cells psegs m' A cs.
  Proof.
    intros LB SP m m' A cs blk KP RC IN B1 B2 A0 AH. eapply rw_cells_presA; [exact KP| exact RC|].
    intros x Hx. split; [lia|]. right; right; left. exists blk. split; [exact IN| lia].
  Qed.

   
  Lemma rw_cells_pres_stkA : forall LB SP (m m' : mem) A cs,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' -> rw_cells psegs m A cs ->
    0 <= SP -> SP <= A -> A + Z.of_nat (cells_size cs) <= 2^47 ->
    rw_cells psegs m' A cs.
  Proof.
    intros LB SP m m' A cs KP RC B0 B1 B2. eapply rw_cells_presA; [exact KP| exact RC|].
    intros x Hx. split; [lia|]. left. lia.
  Qed.

   
  Lemma ablk3_factsA : forall L RNG st LB (m : mem) (blk : ablk3),
    AHEAPa L RNG st LB m -> In (to_ablock blk) LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr blk) (ab3_addr blk + ab3_size blk)
    /\ 1 <= ab3_size blk /\ ab3_addr blk + ab3_size blk <= ATOP /\ ab3_addr blk mod 16 = 0
    /\ rng RNG (ab3_addr blk) (ab3_size blk)
    /\ rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (ab3_addr blk))
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (ab3_size blk + 7))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m (ab3_addr blk) (ab3_size blk).
  Proof.
    intros L RNG st LB m [[p A] n] HA IN. unfold to_ablock in IN. cbn [fst snd] in IN.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as ((BN & _) & (BK & BN0 & BTOP & BM16) & R1 & R2 & SB & _).
    unfold ab3_addr, ab3_size. cbn [fst snd]. tauto.
  Qed.

   
  Lemma ablk3_rngA : forall L RNG st LB (m : mem) (blk : ablk3) P k j,
    AHEAPa L RNG st LB m -> In (to_ablock blk) LB -> ab3_addr blk <= P -> P + k <= ab3_addr blk + ab3_size blk ->
    0 <= k -> 0 <= j -> shadow_of P + j <= shadow_of (ab3_addr blk + ab3_size blk) ->
    rng RNG P k /\ rng RNG (shadow_of P) j.
  Proof.
    intros L RNG st LB m blk P k j HA IN B1 B2 K0 J0 BS.
    destruct (ablk3_factsA L RNG st LB m blk HA IN) as (BK & BN & BTOP & BM16 & RZ & RZS & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    split; [eapply rng_sub; [exact RZ| lia| lia]|].
    unfold shadow_of, SHB in BS |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RZS.
    rewrite !Z.shiftr_div_pow2 in RZS by lia. rewrite !Z.shiftr_div_pow2 in BS by lia. rewrite !Z.shiftr_div_pow2 by lia.
    change (2 ^ 3) with 8 in RZS, BS |- *.
    eapply rng_sub; [exact RZS| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia].
  Qed.

  

  Lemma ablk3_wsrA : forall L RNG st LB (m : mem) (blk : ablk3) P n,
    AHEAPa L RNG st LB m -> In (to_ablock blk) LB -> ab3_addr blk <= P -> P + n <= ab3_addr blk + ab3_size blk ->
    0 <= n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n.
  Proof.
    intros L RNG st LB m [[p A] k] P n HA IN B1 B2 N0. unfold to_ablock, ab3_addr, ab3_size in *. cbn [fst snd] in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & (BK & _ & _ & B16) & _ & _ & _ & _ & _ & RLO & RHI & RL1 & RH1 & RL2 & RH2 & RW & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RW |- *.
    rewrite !Z.shiftr_div_pow2 in RW by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8 in RW |- *.
    eapply rng_sub; [exact RW| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia].
  Qed.

  

  Lemma blk_rng_fpkA : forall L RNG RNG' st LB (m : mem) (bb : ablock) P k j,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.sclr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) 11571200 ->
    AHEAPa L RNG' st LB m -> In bb LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb <= P ->
    P + k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb
             + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_size bb ->
    0 <= k -> 0 <= j ->
    shadow_of P + j <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb
                                  + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_size bb) ->
    rng RNG P k -> rng RNG (shadow_of P) j -> rng RNG' P k /\ rng RNG' (shadow_of P) j.
  Proof.
    intros L RNG RNG' st LB m [[p|c] A n] P k j K SCF HA IN B1 B2 K0 J0 BS R1 R2;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
        in B1, B2, BS.
    -  
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
        as (_ & (BK & BN0 & BTOP & BM16) & RA & RS & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      split; [eapply rng_sub; [exact RA| lia| lia]|].
      unfold shadow_of, SHB in BS |- *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RS.
      rewrite !Z.shiftr_div_pow2 in RS by lia. rewrite !Z.shiftr_div_pow2 in BS by lia. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8 in RS, BS |- *.
      eapply rng_sub; [exact RS| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia].
    -  
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HA) as (_ & FZ).
      destruct (FZ c A n IN) as (F1 & F2 & _).
      split.
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact R1|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_sub;
          [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_sclr; exact SCF| lia| lia].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact R2|].
        unfold shadow_of, SHB in BS |- *. rewrite !Z.shiftr_div_pow2 in BS by lia. rewrite !Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8 in BS |- *.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_fake;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
          rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.
End Kit.

 
 
 
Section Stages.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).

  

  Definition ade_jms (pc sp pv stv : Z)
      (y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.mem) : machine_state :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 64)) y3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
            y10 y11 y12 y13 y14 y15 y16 y17
            (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 56)))
            (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 stv) y23 y24 y25 y26 y27 y28 y29 y30 y31)
       FR (Z_to_bv 64 pc) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs).

   
  Lemma ade_stepA : forall (Lay : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.mem) (sp lo pv S opq stv L0 off rr : Z) (b : N)
      (blk : ablk3) (rest : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zev)
      (y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word)
      (fc : bv 32) (Q : unit * DS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop),
    In (L0, off, rr) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_deStmt.ade_tab -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_deStmt.adeA_geo sp lo pv S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_deStmt.adeA_fp RNG sp pv S ->
    AHEAPa Lay RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL b = Some blk ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m lo (sp - 64) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp <= al_top Lay ->
    pv + 112 <= lo ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; rr] (al_U Lay) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (pv + 56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_deStmt.ade_strm S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZALLOC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE opq) -> 0 <= opq < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + off) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A))] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m S 128 ->
    (forall (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (st' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.mem)
            (z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->    
       AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) ++ FK) m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so st ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' lo (sp - 64) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI
         (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 64) m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG' (replay rest (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)))) st' Q
         (ade_jms rr sp pv stv (Z_to_bv 64 rr) y3 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 y23 y24 y25 y26 y27
                  z28 z29 z30 z31 FR fc m')) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.ZF b :: rest) d) st Q
      (ade_jms L0 sp pv stv y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc m).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv S opq stv L0 off rr b blk rest
      y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      IN GEO FP HA LR BM MI ST LOA LOS STOP PVL FSTK U2 ZS OPQ PF SZP SZS K.
    pose proof GEO as (G1 & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
    unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
    pose proof (proj1 ST) as LO0.
    pose proof (LibRepAP.bmapA_In _ _ _ _ BM) as INL.
    assert (INB : In (to_ablock blk) (map to_ablock (LO ++ LBL) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact INL).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA INB) as (BK & BN & BTOP & BM16 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RRS : In rr [AddrAU.f_deflateEnd + 0x1b8; AddrAU.f_deflateEnd + 0x210; AddrAU.f_deflateEnd + 0x268])
      by (unfold ade_tab in IN; cbn [In] in IN |- *;
          destruct IN as [E|[E|[E|[]]]]; injection E; intros; subst;
           
          first [ left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | tauto ]).
    assert (RRV : 4096 <= rr < 2 ^ 63 /\ rr mod 2 = 0 /\ rr <> AFREE_PC)
      by (cbn [In] in RRS; unfold AFREE_PC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC;
          destruct RRS as [<-|[<-|[<-|[]]]]; vm_compute; repeat split; congruence).
    unfold ade_jms.
    apply A_zallocA.implMDA_prefix.
    eapply A_de2F.adeA_tfW_ok; [exact IN| exact GEO| exact FP| exact MI| exact ZS| exact PF| exact SZP| exact SZS
                                | unfold A_FA_ZFREE; lia| unfold A_FA_ZFREE; reflexivity| exact OPQ
                                | unfold HOOK_HDR_A; lia| ].
    apply evtF_done.
    unfold HOOK_HDR_A in *.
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
