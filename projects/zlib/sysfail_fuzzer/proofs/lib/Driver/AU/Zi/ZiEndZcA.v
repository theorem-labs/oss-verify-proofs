(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmKeepKitSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitE0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iendFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA2S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA4S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA5S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA7S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import ZiEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import ZiEndA2S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import ZiEndA3S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcFreeAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma In_LOFK : forall (LO X : list ablk3) (FK : list ablock) b,
  In b (map to_ablock LO ++ FK) -> In b (map to_ablock (LO ++ X) ++ FK).
Proof.
  intros LO X FK b H. apply in_app_or in H as [H|H].
  - apply in_or_app; left. rewrite map_app. apply in_or_app; left. exact H.
  - apply in_or_app; right. exact H.
Qed.

 
Lemma lremA_keepA : forall b (bl : list (N * (aptrA * Z))) (LBL : list ablk3) k,
  In k LBL -> bmapA bl LBL b <> Some k -> In k (lremA b bl LBL).
Proof.
  induction bl as [|[i pq] bl IH]; intros [|blk LBL] k Hk Hm; cbn in Hm |- *; try exact Hk.
  destruct (i =? b)%N.
  - destruct Hk as [<-|Hk]; [exfalso; exact (Hm eq_refl)| exact Hk].
  - destruct Hk as [<-|Hk]; [left; reflexivity| right; apply IH; assumption].
Qed.

Lemma bmapA_notinA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) b,
  ~ In b (map fst bl) -> bmapA bl LBL b = None.
Proof.
  induction bl as [|[i pq] bl IH]; intros [|blk LBL] b Hn; cbn in Hn |- *; try reflexivity.
  destruct (N.eqb_spec i b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  apply IH. intros Hin. apply Hn. right. exact Hin.
Qed.

Lemma bmapA_nilA : forall (bl : list (N * (aptrA * Z))) b, bmapA bl ([] : list ablk3) b = None.
Proof. intros [|[? ?] ?] b; reflexivity. Qed.

Lemma bmapA_rem_selfA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) b,
  List.NoDup (map fst bl) -> bmapA (blk_remove b bl) (lremA b bl LBL) b = None.
Proof.
  induction bl as [|[i pq] bl IH]; intros [|blk LBL] b ND.
  - reflexivity.
  - reflexivity.
  - cbn [lremA]. apply bmapA_nilA.
  - inversion ND as [|i0 l0 NI ND']; subst.
    cbn [blk_remove lremA].
    destruct (N.eqb_spec i b) as [->|NE].
    + apply bmapA_notinA. exact NI.
    + cbn [bmapA]. destruct (N.eqb_spec i b) as [E|_]; [exfalso; exact (NE E)| apply IH; exact ND'].
Qed.

Lemma lremsA_keepA : forall F (bl : list (N * (aptrA * Z))) (LBL : list ablk3) k,
  List.NoDup (map fst bl) -> lbl_relA bl LBL -> In k LBL ->
  (forall b, In b F -> bmapA bl LBL b <> Some k) -> In k (lremsA F bl LBL).
Proof.
  induction F as [|b F IH]; intros bl LBL k ND Hr Hk HF; cbn [lremsA]; [exact Hk|].
  apply IH.
  - apply LibRepAP.NoDup_bremA. exact ND.
  - apply LibRepAP.lremA_bremA_rel. exact Hr.
  - apply lremA_keepA; [exact Hk| apply HF; left; reflexivity].
  - intros b' Hb'. rewrite LibRepAP.bremA_remove.
    destruct (N.eq_dec b' b) as [->|NE].
    + rewrite bmapA_rem_selfA by exact ND. discriminate.
    + rewrite LibRepAP.bmapA_rem by assumption. apply HF. right. exact Hb'.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA1WS.
Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis free_shadow : AFreeIshzSAU.AFREE_ISHZ AI.
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI).

   
  Lemma zshz_keepA : forall L RNG st L' RNG' st' (LB LB' : list ablock) SP (m m' : mem) (bzb : ablock) P len,
    AHEAPa L RNG st LB m -> AHEAPa L' RNG' st' LB' m' -> In bzb LB -> In bzb LB' -> apres LB' SP m m' ->
    ab_addr bzb <= P -> P + len <= ab_addr bzb + ab_size bzb -> 0 <= P -> 0 < len ->
    shz0 psegsAUS m P len -> shz0 psegsAUS m' P len.
  Proof.
    intros L RNG st L' RNG' st' LB LB' SP m m' bzb P len HA HA' IN IN' KP B1 B2 P0 L0 SZ.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitE0.shz0_keepA m m' P len SZ P0 L0).
    intros a' Ha'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA' IN') as (BB0 & _ & BBT).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BB0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct bzb as [[p|cl] A n]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in *.
    - destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HA IN HA' IN' ltac:(lia)) as [E W].
      apply A_zallocA.rd_keep_eq; [exact E| intros _; exact W].
    - destruct (KP (shadow_of a')) as [E W].
      + unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, A, n. split; [exact IN'| lia].
        * symmetry. apply ArmKeepKitSAU.shad_shadow_of.
      + apply A_zallocA.rd_keep_eq; assumption.
  Qed.

  

  Lemma aieA_fp_fpkZ : forall Lay RNG RNG' st (LO LBL : list ablk3) (FK : list ablock) (m : mem) (bzb : ablock)
      (kS : ablk3) sp pv,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.sclr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake Lay) 11571200 ->
    AHEAPa Lay RNG' st (map to_ablock (LO ++ LBL) ++ FK) m -> In bzb (map to_ablock (LO ++ LBL) ++ FK) -> In kS LBL ->
    ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb ->
    ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS -> HIGHMEM_LO <= sp - 64 ->
    aieA_fp RNG sp pv (ab3_addr kS) -> aieA_fp RNG' sp pv (ab3_addr kS).
  Proof.
    intros Lay RNG RNG' st LO LBL FK m bzb kS sp pv K SCF HA IZ IS Z1 Z2 S1 SPL (F1 & F2 & F3 & F4 & F5 & F6).
    destruct (blk_rng_fpkA AI Lay RNG RNG' st _ m bzb (pv + 56) 32 4 K SCF HA IZ
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)
                F3 F4) as (R3 & R4).
    destruct (ablk3_rngA AI Lay RNG' st _ m kS (ab3_addr kS) 96 12 HA (In_LBL_heapA LO LBL FK kS IS)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)) as (R5 & R6).
    refine (conj _ (conj _ (conj R3 (conj R4 (conj R5 R6))))).
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact F1|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact F2|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in SPL. lia.
  Qed.

   
  Lemma aieA_fpz_fpkZ : forall Lay RNG RNG' st LB (m : mem) (bzb : ablock) sp pv S,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.sclr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake Lay) 11571200 ->
    AHEAPa Lay RNG' st LB m -> In bzb LB ->
    ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> HIGHMEM_LO <= sp - 64 ->
    aieA_fp RNG sp pv S -> aieA_fpz RNG' sp pv.
  Proof.
    intros Lay RNG RNG' st LB m bzb sp pv S K SCF HA IZ Z1 Z2 SPL (F1 & F2 & F3 & F4 & _).
    destruct (blk_rng_fpkA AI Lay RNG RNG' st LB m bzb (pv + 56) 32 4 K SCF HA IZ
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)
                F3 F4) as (R3 & R4).
    refine (conj _ (conj _ (conj R3 R4))).
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact F1|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact K| exact F2|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in SPL. lia.
  Qed.

   
  Lemma aie_stZ : forall (Lay : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : mem) (sp lo pv opq : Z) (b : N) (blk : ablk3)
      (y3 y5 y6 y7 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (sp - 64) -> ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK <= sp -> sp mod 16 = 0 ->
    sp <= al_top Lay -> 0 < pv -> pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_IE_RA_S] (al_U Lay) ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : mem)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' ->    
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 64) ->
       apres (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) (sp - 64) m m' ->
       implMDA RNG' (replay [] (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) y3 (wz RATP_A) t0' t1' t2' (wz (pv + 56)) (wz (pv + 72))
                  a0' a1' a2' a3' a4' a5' a6' a7'
                  (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) y22 y23 y24 y25 y26 y27
                  t3' t4' t5' t6')
             FR (wz A_IE_RA_S) fc None m' (seg_rom psegsAUS))) ->
    implMDA RNG (replay [ZF b] d) st Q
      (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) y3 (wz RATP_A) y5 y6 y7 (wz (pv + 56)) (wz (pv + 72))
               (wz opq) (wz (ab3_addr blk)) y12 y13 y14 y15 y16 y17
               (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) y22 y23 y24 y25 y26 y27
               y28 y29 y30 y31)
          FR (wz AddrAUS.f_zcfree) fc None m (seg_rom psegsAUS)).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv opq b blk
      y3 y5 y6 y7 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      HA LR BM MI ST LOA LOS SP16 STOP PV0 PVL FSTK U2 K.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (proj1 ST) as LO0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof aie_rasA as (_ & _ & _ & RS1 & RS2 & RS3).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    change (wz AddrAUS.f_zcfree) with (wz ZcFreeAU.A_ZCFREE).
    eapply (ZcFreeAU.ade_zcfreeA AI RESV free_shadow Lay RNG d st LO LBL FK m);
      [exact HA| exact LR| exact BM| exact MI| exact ST| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK; lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite !unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; exact RS3| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP _.
    rewrite ret_pc_even by lia.
    exact (K RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP).
  Qed.

  

  Lemma aie_winZ : forall (Lay : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : mem) (sp lo pv opq mode : Z) (b : N) (blk kS : ablk3)
      (bzb : ablock) (rest : list zev)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32) (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    aieA_geo sp lo pv (ab3_addr kS) -> aieA_fp RNG sp pv (ab3_addr kS) ->
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegsAUS m -> stk psegsAUS m lo sp -> rt_cellsA m ->
    ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK <= sp -> sp <= al_top Lay -> pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_IE_RA_W] (al_U Lay) ->
    In bzb (map to_ablock (LO ++ LBL) ++ FK) -> In bzb (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) ->
    ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> pv mod 8 = 0 ->
     
    In kS (lremA b (d_blocks d) LBL) -> ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS ->
    rw_cells psegsAUS m (pv + 56) (aie_strm (ab3_addr kS) AddrAUS.f_zcalloc AddrAUS.f_zcfree opq) ->
    0 <= opq < 2 ^ 64 ->
    rw_cells psegsAUS m (ab3_addr kS) [C8 (wz pv); C4 (wz mode)] ->
    rw_cells psegsAUS m (ab3_addr kS + 88) [C8 (wz (ab3_addr blk))] ->
    shz0 psegsAUS m (pv + 56) 32 -> shz0 psegsAUS m (ab3_addr kS) 96 -> IE_HEAD <= mode <= IE_SYNC ->
    (forall (RNG' : footprint) (st' : PStateA) (m1 m' : mem) (jk : list byte) (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 64, sp)] m m1 -> wmono psegsAUS m m1 -> aieA_frame sp m1 jk x1 x8 x9 x18 x19 x20 x21 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' ->    
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 64) ->
       apres (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) (sp - 64) m1 m' ->
       shz0 psegsAUS m' (pv + 56) 32 ->
       implMDA RNG' (replay rest (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) x3 (wz RATP_A) t0' t1' t2' (wz (pv + 56)) (wz (pv + 72))
                  (wz opq) (wz (ab3_addr kS)) (wz AddrAUS.f_zcfree) a3' a4' a5' a6' a7'
                  (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) x22
                  x23 x24 x25 x26 x27 t3' t4' t5' t6')
             FR (wz AddrAUS.f_zcfree) fc None m' (seg_rom psegsAUS))) ->
    implMDA RNG (replay (ZF b :: rest) d) st Q
      (MS (mkR x1 (wz sp) x3 (wz RATP_A) x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz A_IE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv opq mode b blk kS bzb rest
      x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc Q
      GEO FP HA LR BM MI ST RT LOA LOS STOP PVL FSTK U2 INZ0 IZ' Z1 Z2 Z8 IKS SSZ ZS OPQ CS0 CW SZP SZS MR K.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS.
    pose proof GEO as (G1 & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
    unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
    pose proof (proj1 ST) as LO0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof aie_rasA as (RW1 & RW2 & RW3 & _ & _ & _).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BM) as INL.
    assert (INB : In (to_ablock blk) (map to_ablock (LO ++ LBL) ++ FK)) by exact (In_LBL_heapA LO LBL FK blk INL).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA INB) as (BK & BN & BTOP & BM16 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INZ0) as (BZ0 & _ & BZT).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BZ0.
    apply A_zallocA.implMDA_prefix.
    eapply A_iendFS.aieA_enterW_ok; [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZS| exact CS0| exact CW
                                   | exact SZP| exact SZS| lia| lia| reflexivity| exact OPQ| exact MR| lia| ].
    intros m1 jk MU1 WM1 MI1 RT1 ST1 FR1 ZS1 CS1 CW1 SZP1 SZS1.
    apply evtF_done.
     
    assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
      constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
    change (wz AddrAUS.f_zcfree) with (wz ZcFreeAU.A_ZCFREE).
    eapply (ZcFreeAU.ade_zcfreeA AI RESV free_shadow Lay RNG d st LO LBL FK m1);
      [exact HA1| exact LR| exact BM| exact MI1| exact ST1| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK; lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite !unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; exact RW3| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP _.
    rewrite ret_pc_even by lia.
     
    assert (ZS' : rw_cells psegsAUS m' (pv + 56) (aie_strm (ab3_addr kS) AddrAUS.f_zcalloc AddrAUS.f_zcfree opq)).
    { eapply (rw_cells_pres_blkA AI); [exact KP| exact ZS1| exact IZ'| ..]; cbn; lia. }
    assert (SZP' : shz0 psegsAUS m' (pv + 56) 32)
      by (eapply (zshz_keepA _ _ _ _ _ _ _ _ _ m1 m' bzb); [exact HA1| exact HA'| exact INZ0| exact IZ'| exact KP| lia| lia
                                                         | lia| lia| exact SZP1]).
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA') as SCF'.
    pose proof (aieA_fp_fpkZ Lay RNG RNG' (psa_m st') LO (lremA b (d_blocks d) LBL) FK m' bzb kS sp pv LE SCF' HA' IZ' IKS
                  Z1 Z2 SSZ SPL FP) as FP'.
    apply A_zallocA.implMDA_prefix.
    eapply A_iendFS.aieA_zfw_ok; [exact GEO| exact FP'| exact MI'| exact ZS'| exact SZP'
                                | lia| reflexivity| exact OPQ| ].
    intros a3n. apply evtF_done.
    exact (K RNG' st' m1 m' jk t0' t1' t2' a3n a4' a5' a6' a7' t3' t4' t5' t6' MU1 WM1 FR1 LE HA' SOE MI' ST' KP SZP').
  Qed.

  

  Definition iend_walkZA : Prop :=
    forall (Lay : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (st : PStateA)
           (LO LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (ist : inflate_state) (z : zstrm) (pv opq mode W : Z)
           (bzb : ablock) (kS : ablk3),
      AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
      List.NoDup (map fst (d_blocks d)) ->
      mem_inv psegsAUS m -> stk psegsAUS m lo sp -> rt_cellsA m ->
      ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
      rng RNG lo (al_top Lay - lo) ->
      In [AFREE_PC; A_IE_RA_W] (al_U Lay) -> In [AFREE_PC; A_IE_RA_S] (al_U Lay) ->
       
      In bzb (map to_ablock LO ++ FK) -> ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> pv mod 8 = 0 ->
      0 <= opq < 2 ^ 64 ->
       
      aieA_geo sp lo pv (ab3_addr kS) -> aieA_fp RNG sp pv (ab3_addr kS) ->
      shz0 psegsAUS m (pv + 56) 32 -> shz0 psegsAUS m (ab3_addr kS) 96 -> pv + 112 <= lo ->
       
      bmapA (d_blocks d) LBL (is_self_blk ist) = Some kS ->
      ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS ->    
      match is_window_blk ist with
      | Some iW => exists kW, bmapA (d_blocks d) LBL iW = Some kW /\ W = ab3_addr kW /\ iW <> is_self_blk ist
      | None => W = 0
      end ->
       
      rw_cells psegsAUS m (pv + 56) (aie_strm (ab3_addr kS) AddrAUS.f_zcalloc AddrAUS.f_zcfree opq) ->
      rw_cells psegsAUS m (ab3_addr kS) [C8 (wz pv); C4 (wz mode)] ->
      rw_cells psegsAUS m (ab3_addr kS + 88) [C8 (wz W)] ->
      IE_HEAD <= mode <= IE_SYNC -> Inflate.inflateStateCheck ist = false ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Inflate.inflateEnd_m hk ist (mkZCall [] 0 z)) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' /\    
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
             ms' = MS (mkR ra (wz sp) gp (wz RATP_A) t0' t1' t2' s0 s1 (wz Z_OK)
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegsAUS)
             /\ fst r = zret0 z Z_OK
             /\ snd r = sd_blocks d (bremsA (ie_freesA ist) (d_blocks d))
             /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m'
             /\ psa_so st' = psa_so st
             /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo sp /\ rt_cellsA m'
             /\ rw_cells psegsAUS m' (pv + 56) [C8 (wz 0)]
             /\ (forall a, 0 <= a < 2 ^ 64 ->
                   aclient (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) sp a ->
                   ~ (pv + 56 <= a < pv + 64) ->
                   m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)))
        (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_IE) fc None m (seg_rom psegsAUS)).

  

  Definition iend_walkZLA : Prop :=
    forall (Lay : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (st : PStateA)
           (LO LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (ist : inflate_state) (z : zstrm) (pv opq mode W : Z)
           (bzb : ablock) (kS : ablk3),
      AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
      List.NoDup (map fst (d_blocks d)) ->
      mem_inv psegsAUS m -> stk psegsAUS m lo sp -> rt_cellsA m ->
      ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
      rng RNG lo (al_top Lay - lo) ->
      In [AFREE_PC; A_IE_RA_W] (al_U Lay) -> In [AFREE_PC; A_IE_RA_S] (al_U Lay) ->
       
      (In bzb (map to_ablock LO ++ FK)
       \/ exists k, bzb = to_ablock k /\ In k LBL /\ forall b, In b (ie_freesA ist) -> bmapA (d_blocks d) LBL b <> Some k) ->
      ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> pv mod 8 = 0 ->
      0 <= opq < 2 ^ 64 ->
       
      aieA_geo sp lo pv (ab3_addr kS) -> aieA_fp RNG sp pv (ab3_addr kS) ->
      shz0 psegsAUS m (pv + 56) 32 -> shz0 psegsAUS m (ab3_addr kS) 96 -> pv + 112 <= lo ->
       
      bmapA (d_blocks d) LBL (is_self_blk ist) = Some kS ->
      ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS ->    
      match is_window_blk ist with
      | Some iW => exists kW, bmapA (d_blocks d) LBL iW = Some kW /\ W = ab3_addr kW /\ iW <> is_self_blk ist
      | None => W = 0
      end ->
       
      rw_cells psegsAUS m (pv + 56) (aie_strm (ab3_addr kS) AddrAUS.f_zcalloc AddrAUS.f_zcfree opq) ->
      rw_cells psegsAUS m (ab3_addr kS) [C8 (wz pv); C4 (wz mode)] ->
      rw_cells psegsAUS m (ab3_addr kS + 88) [C8 (wz W)] ->
      IE_HEAD <= mode <= IE_SYNC -> Inflate.inflateStateCheck ist = false ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Inflate.inflateEnd_m hk ist (mkZCall [] 0 z)) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' /\    
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
             ms' = MS (mkR ra (wz sp) gp (wz RATP_A) t0' t1' t2' s0 s1 (wz Z_OK)
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegsAUS)
             /\ fst r = zret0 z Z_OK
             /\ snd r = sd_blocks d (bremsA (ie_freesA ist) (d_blocks d))
             /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m'
             /\ psa_so st' = psa_so st
             /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo sp /\ rt_cellsA m'
             /\ rw_cells psegsAUS m' (pv + 56) [C8 (wz 0)]
             /\ (forall a, 0 <= a < 2 ^ 64 ->
                   aclient (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) sp a ->
                   ~ (pv + 56 <= a < pv + 64) ->
                   m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)))
        (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_IE) fc None m (seg_rom psegsAUS)).

  Theorem iend_walkZLA_ok : iend_walkZLA.
  Proof.
    unfold iend_walkZLA.
    intros Lay RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo ist z pv opq mode W bzb kS
      HA LR NDB MI ST RT LOA LOS SP16 STOP FSTK TW TS INZ Z1 Z2 Z8 OPQ GEO FP SZP0 SZS0 PVL BS SSZ WIN ZS CS0 CW MR CHK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (proj1 ST) as LO0.
    pose proof GEO as (_ & _ & SPH & _ & PV0 & _).
    assert (KEEP : forall X : list ablk3,
              (forall k, In k LBL -> (forall b, In b (ie_freesA ist) -> bmapA (d_blocks d) LBL b <> Some k) -> In k X) ->
              In bzb (map to_ablock (LO ++ X) ++ FK)).
    { intros X HX. destruct INZ as [I0|(k & -> & K1 & K2)]; [exact (In_LOFK LO X FK bzb I0)|].
      apply in_or_app; left. rewrite map_app. apply in_or_app; right. apply in_map. exact (HX k K1 K2). }
    assert (HiS : In (is_self_blk ist) (ie_freesA ist)) by (unfold ie_freesA; apply in_or_app; right; apply in_eq).
    pose proof (KEEP LBL (fun k K1 _ => K1)) as INZ0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INZ0) as (BZ0 & _ & BZT).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BZ0.
     
    assert (ZPRES : forall (LB' : list ablock) SP (m0 m' : mem) A cs, apres LB' SP m0 m' -> rw_cells psegsAUS m0 A cs ->
              In bzb LB' -> pv + 56 <= A -> A + Z.of_nat (cells_size cs) <= pv + 88 -> rw_cells psegsAUS m' A cs).
    { intros LB' SP m0 m' A cs KP RC IN B1 B2.
      eapply (rw_cells_pres_blkA AI); [exact KP| exact RC| exact IN| ..]; lia. }
     
    unfold zliftD. apply implMDA_getDS. cbv beta.
    rewrite (inflateEnd_runA _ _ _ _ _ CHK). cbn [zg_log zg_tick zg_sched32 zg_cfg zc_strm].
    rewrite app_nil_r, rev_iend_freesA.
    eapply (KillKeepSA.implMDA_bindDS RNG (replay (map ZF (ie_freesA ist))) _ d st
      (fun (pr : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
         snd pr = sd_blocks d (bremsA (ie_freesA ist) (d_blocks d))
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' /\    
         exists (m1 m' : mem) (jk : list byte) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
           ms' = MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) gp (wz RATP_A) u5 u6 u7 (wz (pv + 56)) (wz (pv + 72))
                         u10 u11 u12 u13 u14 u15 u16 u17
                         (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) s6
                         s7 s8 s9 s10 s11 u28 u29 u30 u31)
                    FR (wz A_IE_RA_S) fc None m' (seg_rom psegsAUS)
           /\ munch [(sp - 64, sp)] m m1 /\ wmono psegsAUS m m1 /\ aieA_frame sp m1 jk ra s0 s1 s2 s3 s4 s5
           /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m'
           /\ psa_so st' = psa_so st /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (sp - 64) /\ rt_cellsA m'
           /\ apres (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) (sp - 64) m1 m'
           /\ rw_cells psegsAUS m' (pv + 56) [C8 (wz (ab3_addr kS))] /\ shz0 psegsAUS m' (pv + 56) 32)).
    -  
      unfold ie_freesA. destruct (is_window_blk ist) as [iW|] eqn:EW; cbn [oblkA app map].
      +  
        destruct WIN as (kW & BW & EWa & DWS). subst W.
        assert (BS1 : bmapA (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL) (is_self_blk ist) = Some kS)
          by (rewrite LibRepAP.bmapA_rem; [exact BS| exact NDB| intros E; apply DWS; symmetry; exact E| exact LR]).
        assert (HiW : In iW (ie_freesA ist)) by (unfold ie_freesA; rewrite EW; cbn; auto).
        assert (IZ2 : In bzb (map to_ablock (LO ++ lremA iW (d_blocks d) LBL) ++ FK)).
        { apply KEEP. intros k K1 K2. exact (lremA_keepA iW (d_blocks d) LBL k K1 (K2 iW HiW)). }
        eapply (aie_winZ Lay RNG d st LO LBL FK m sp lo pv opq mode iW kW kS bzb [ZF (is_self_blk ist)]);
          [exact GEO| exact FP| exact HA| exact LR| exact BW| exact MI| exact ST| exact RT| exact LOA| exact LOS
          | exact STOP| exact PVL| exact FSTK| exact TW| exact INZ0| exact IZ2| exact Z1| exact Z2| exact Z8
          | exact (LibRepAP.bmapA_In _ _ _ _ BS1)| exact SSZ| exact ZS| exact OPQ
          | exact CS0| exact CW| exact SZP0| exact SZS0| exact MR| ].
        intros RNG1 st1 m1 m2 jk u5 u6 u7 u13 u14 u15 u16 u17 u28 u29 u30 u31 MU1 WM1 FR1 LE1 HA2 SO2 MI2 ST2 KP2 SZP2.
        assert (LR1 : lbl_relA (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL)) by (apply lbl_relA_remove; exact LR).
        eapply (aie_stZ Lay RNG1 (sd_blocks d (blk_remove iW (d_blocks d))) st1 LO (lremA iW (d_blocks d) LBL) FK
                  m2 sp lo pv opq (is_self_blk ist) kS);
          [exact HA2| rewrite d_blocks_sdA; exact LR1| rewrite d_blocks_sdA; exact BS1| exact MI2| exact ST2| exact LOA
          | exact LOS| exact SP16| exact STOP| exact PV0| exact PVL
          | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact LE1| exact FSTK|];
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop; lia
          | exact TS| ].
        intros RNG2 st2 m3 v5 v6 v7 b0 b1 b2 b3 b4 b5 b6 b7 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
        rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
        cbn [ZHooksD.replayD]. apply KillKeepSA.implMDA_retDS. apply evtF_done.
        assert (ZS1 : rw_cells psegsAUS m1 (pv + 56) (aie_strm (ab3_addr kS) AddrAUS.f_zcalloc AddrAUS.f_zcfree opq)).
        { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1|]. cbn [disjoint_from fst snd cells_size csize aie_strm].
          repeat split; try exact I; lia. }
        pose proof (apres_stepA AI LO (is_self_blk ist) (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL) FK (sp - 64)
                      m1 m2 m3 KP2 KP3) as KPF.
        assert (IZ3 : In bzb (map to_ablock (LO ++ lremA (is_self_blk ist) (blk_remove iW (d_blocks d))
                                                   (lremA iW (d_blocks d) LBL)) ++ FK)).
        { apply KEEP. intros k K1 K2. apply lremA_keepA; [apply lremA_keepA; [exact K1| exact (K2 iW HiW)]|].
          rewrite LibRepAP.bmapA_rem; [exact (K2 _ HiS)| exact NDB| intros E; apply DWS; symmetry; exact E| exact LR]. }
        cbn [snd]. rewrite bremsA_two, lremsA_two.
        split; [reflexivity|].
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ LE1 LE2)|].
        exists m1, m3, jk, v5, v6, v7, b0, b1, b2, b3, b4, b5, b6, b7, v28, v29, v30, v31.
        split; [reflexivity|].
        split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
        split; [exact HA3|].
        split; [rewrite SO3, SO2; reflexivity|].
        split; [exact MI3|]. split; [exact ST3|].
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA3 RT)|].
        split; [exact KPF|].
        split.
        { apply (rw_cells_hdA _ _ _ _ [C8 (wz AddrAUS.f_zcalloc); C8 (wz AddrAUS.f_zcfree); C8 (wz opq)]).
          eapply ZPRES; [exact KPF| exact ZS1| exact IZ3| lia| cbn; lia]. }
        eapply (zshz_keepA _ _ _ _ _ _ _ _ _ m2 m3 bzb); [exact HA2| exact HA3| exact IZ2| exact IZ3| exact KP3| lia| lia
                                                       | lia| lia| exact SZP2].
      +  
        subst W.
        apply A_zallocA.implMDA_prefix.
        eapply A_iendFS.aieA_enter0_ok; [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZS| exact CS0| exact CW
                                       | exact SZP0| exact SZS0| lia| lia| reflexivity| exact OPQ| exact MR| ].
        intros m1 jk a3n MU1 WM1 MI1 RT1 ST1 FR1 ZS1 CS1 CW1 SZP1 SZS1.
        apply evtF_done.
        assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
        { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
          constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
        eapply (aie_stZ Lay RNG d st LO LBL FK m1 sp lo pv opq (is_self_blk ist) kS);
          [exact HA1| exact LR| exact BS| exact MI1| exact ST1| exact LOA| exact LOS| exact SP16| exact STOP| exact PV0
          | exact PVL| exact FSTK| exact TS| ].
        intros RNG2 st2 m3 v5 v6 v7 b0 b1 b2 b3 b4 b5 b6 b7 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
        cbn [ZHooksD.replayD]. apply KillKeepSA.implMDA_retDS. apply evtF_done.
        assert (IZ3 : In bzb (map to_ablock (LO ++ lremA (is_self_blk ist) (d_blocks d) LBL) ++ FK)).
        { apply KEEP. intros k K1 K2. exact (lremA_keepA (is_self_blk ist) (d_blocks d) LBL k K1 (K2 _ HiS)). }
        cbn [snd]. rewrite bremsA_one, lremsA_one.
        split; [reflexivity|].
        split; [exact LE2|].
        exists m1, m3, jk, v5, v6, v7, b0, b1, b2, b3, b4, b5, b6, b7, v28, v29, v30, v31.
        split; [reflexivity|].
        split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
        split; [exact HA3|].
        split; [exact SO3|].
        split; [exact MI3|]. split; [exact ST3|].
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA3 RT)|].
        split; [exact KP3|].
        split.
        { apply (rw_cells_hdA _ _ _ _ [C8 (wz AddrAUS.f_zcalloc); C8 (wz AddrAUS.f_zcfree); C8 (wz opq)]).
          eapply ZPRES; [exact KP3| exact ZS1| exact IZ3| lia| cbn; lia]. }
        eapply (zshz_keepA _ _ _ _ _ _ _ _ _ m1 m3 bzb); [exact HA1| exact HA3| exact INZ0| exact IZ3| exact KP3| lia| lia
                                                       | lia| lia| exact SZP1].
    -  
      intros [] d5 st5 RNG5 ms5 (ED5 & LE5 & m1 & m5 & jk & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                  & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & FR1 & HA5 & SO5 & MI5 & ST5 & RT5 & KP5
                                  & ZC5 & SZ5).
      cbn [snd] in ED5. subst d5 ms5.
      apply implMDA_modify_retS.
      assert (FR5 : aieA_frame sp m5 jk ra s0 s1 s2 s3 s4 s5).
      { unfold aieA_frame in *. eapply (rw_cells_pres_stkA AI); [exact KP5| exact FR1| lia| lia| cbn; lia]. }
      assert (IZ5 : In bzb (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK)).
      { apply KEEP. intros k K1 K2. exact (lremsA_keepA (ie_freesA ist) (d_blocks d) LBL k NDB LR K1 K2). }
      pose proof GEO as (_ & _ & _ & SPL & _).
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA5) as SCF5.
      eapply A_iendFS.aieA_zfs_ok; [exact GEO| exact (aieA_fpz_fpkZ Lay RNG RNG5 _ _ m5 bzb sp pv _ LE5 SCF5 HA5 IZ5 Z1 Z2 SPL FP)
                                  | exact ST5| exact MI5| exact FR5| exact ZC5| exact SZ5| ].
      intros m6 b1 MU6 WM6 MI6 ST6 ZS6 SZ6.
      split; [exact LE5|].
      exists u5, u6, u7, b1, u12, u13, u14, u15, u16, u17, u28, u29, u30, u31, m6.
      split; [reflexivity|].
      split; [reflexivity|].
      split; [cbn [snd]; apply sd_alloc_n_selfAS|].
      assert (HA6 : AHEAPa Lay RNG5 (psa_m st5) (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m6).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HA5| exact MU6| exact WM6|].
        constructor; [| constructor]. right; left. exists bzb. split; [exact IZ5|]. cbn [fst snd]. lia. }
      split; [exact HA6|].
      split; [exact SO5|]. split; [exact MI6|]. split; [exact ST6|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA5 HA6 RT5)|].
      split; [exact ZS6|].
      intros a Ha HC NX.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres_weaken CI _ _ (sp - 64) sp m1 m5 KP5
                    ltac:(lia) (fun b Hb => Hb)) as KP5'.
      destruct (KP5' a Ha HC) as [E5 W5].
      pose proof (ZdEndA7S.aclient_lt_atopA AI _ _ _ _ _ _ _ HA5 HC) as AL.
      assert (E1 : m1 (wa a) = m (wa a)).
      { apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      assert (E6 : m6 (wa a) = m5 (wa a)).
      { apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      split; [rewrite E6, E5, E1; reflexivity|].
      intros W0. apply WM6. apply W5. apply WM1. exact W0.
  Qed.

   
  Theorem iend_walkZA_ok : iend_walkZA.
  Proof.
    unfold iend_walkZA.
    intros Lay RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo ist z pv opq mode W bzb kS HA LR NDB MI ST RT LOA LOS SP16 STOP FSTK TW TS INZ.
    exact (iend_walkZLA_ok Lay RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc sp lo ist z pv opq mode W bzb kS HA LR NDB MI ST RT LOA LOS SP16 STOP FSTK TW TS (or_introl INZ)).
  Qed.
End Walk.
