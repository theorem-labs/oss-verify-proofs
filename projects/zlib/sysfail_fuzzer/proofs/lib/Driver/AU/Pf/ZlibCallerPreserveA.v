(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Bytes Arr InitMem SysStep MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE.
Import ListNotations.
Local Open Scope Z_scope.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation mem := (word -> option byte).
Module Keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.
Section Preserve.
  Context {rc : runConstT}.
  #[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
  #[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
  #[local] Abbreviation AHEAPa := (Alloc.AHEAP AI).
  #[local] Abbreviation CI := (Alloc.aci AI).
  Lemma driver : forall (F : actxA) fb RNG RNG' (s s' : PStateA) (m m' : mem) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen dlc slc : Z),
    Block.ablk fb (fb+1024) -> actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa (arm_ctxA F fb) LA LBL) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa (arm_ctxA F fb) LA LBL) m' ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (fb+32 <= dlc /\ dlc+8 <= fb+864) -> ((fb+32 <= slc /\ slc+8 <= fb+864) \/ slc = 0) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa (arm_ctxA F fb) LA LBL) (ac_s1 F) a ->
       ~ C.zcXA (A2 + 16) dlen dlc slc a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview segs m (Mem.wa a) <> None -> wview segs m' (Mem.wa a) <> None)) ->
    presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m'.
  Proof.
    intros F fb RNG RNG' s s' m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen dlc slc fake AOK ESP HP HP' ELA DLR DLCZ SLCZ ZP a Ha HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_range rc) as atop. unfold ATOP_MIN, ATOP_MAX in atop.
    unfold SAU_DS_FRAME in ESP.
    assert (INF : In (ds_fkblkA fb) (ac_fk (arm_ctxA F fb))) by (left; reflexivity).
    assert (fake_blocks : forall b, In b (ac_fk (arm_ctxA F fb)) -> Block.ablk (Block.ab_addr b) (Block.ab_addr b + Block.ab_size b)).
    { intros b [<-|old]; [exact fake|exact (FKA b old)]. }
    pose proof fake as FKF. unfold Block.ablk, Block.KLS, Block.AIMG_HI in FKF.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ (arm_ctxA F fb) LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B2K.
    pose proof (In_LBa_l (arm_ctxA F fb) LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    assert (TL2 : In (p2, A2, 16400) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. cbn. tauto. }
     
    assert (XH : forall x, C.zcXA (A2 + 16) dlen dlc slc x ->
              (A2 <= x < A2 + 16400) \/ (fb + 32 <= x < fb + 864)
              \/ (A_DSLC_LO <= x < A_DSLC_HI) \/ (RERRNO_A <= x < RERRNO_A + 4)).
    { intros x [Hx|[Hx|[[NZ Hx]|[Hx|Hx]]]];
        [ left; lia | right; left; lia | right; left; clear - SLCZ NZ Hx; lia
        | right; right; left | right; right; right; exact Hx ].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx. unfold A_DSLC_LO, A_DSLC_HI. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ C.zcXA (A2 + 16) dlen dlc slc (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold SHB, HIGHMEM_LO, A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia. }
    

    assert (APX : forall b, In b (LBa (arm_ctxA F fb) LA LBL) -> b <> to_ablock (p2, A2, 16400) ->
                  forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= x
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b ->
                  ~ winArmSAU F fb x ->
                  ~ C.zcXA (A2 + 16) dlen dlc slc x).
    { intros b Hb N2 x Hx NWx Xx.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Hb IN2B N2) as D2.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D2.
      unfold winArmSAU, winVA, SAU_DS_LOC, SAU_DS_FKN in NWx.
      destruct (XH x Xx) as [Hr|[Hr|[Hr|Hr]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia. }
     
    assert (NB2 : forall b, In b (ac_lb F) -> to_ablock b <> to_ablock (p2, A2, 16400)).
    { intros b Hb E. apply (scr_neqA AI _ _ _ (arm_ctxA F fb) LA LBL m (p2, A2, 16400) (to_ablock b) HP TL2).
      - apply in_or_app; left. apply in_map. apply in_or_app; left. exact Hb.
      - symmetry. exact E. }
    assert (NF2 : forall b, In b (ac_fk (arm_ctxA F fb)) -> b <> to_ablock (p2, A2, 16400)).
    { intros b Hb E. unfold LBa in ND.
      apply (nodup_app_neq _ _ _ _ ND (in_map to_ablock _ _ IN2L) Hb). symmetry. exact E. }
    unfold aclientA in HC. cbn [arm_ctxA push_fkA ac_sp ac_lb] in HC.
    destruct HC as [[Hs NW]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[(Hci & NA)|(a' & Ha' & NW & ->)]]]].
    -  
      apply ZP; [exact Ha| left; lia|]. intros Xa.
      unfold winArmSAU, winVA, SAU_DS_LOC, SAU_DS_FKN in NW.
      destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A, ARM_STACK_A in *; lia.
    -  
      assert (INb : In (to_ablock b) (LBa (arm_ctxA F fb) LA LBL)) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; cbn; unfold ab3_addr, ab3_size in Hr; cbn in Hr; lia]|].
      intros Xa.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb IN2B (NB2 b Hb)) as D2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb
                    (In_LBa_fk (arm_ctxA F fb) LA LBL _ INF) ltac:(destruct b as [[??]?]; discriminate)) as DF.
      destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in Hr.
      cbn [ds_fkblkA to_ablock fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in Hr, D2, DF, B0. change (Ab+nb<=fb \/ fb+1024<=Ab) in DF.
      destruct (XH a Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia.
    -  
      assert (INb : In b (LBa (arm_ctxA F fb) LA LBL)) by (apply In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists b; split; [exact INb| exact Hr]|].
      exact (APX b INb (NF2 b Hb) a Hr NW).
    -  
      apply ZP; [exact Ha| right; left; exact Hci|]. intros Xa.
      destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]].
      + destruct Hci as (iv & IN & Hr').
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI. lia.
      + destruct Hci as (iv & IN & Hr').
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI. lia.
      + apply NA. left. exact Hr.
      + apply NA. right; right; right; exact Hr.
    -  
      assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [Ha'|(b & Hb & Hr)]; [unfold ARM_STACK_A in *; lia|].
        pose proof (fake_blocks b Hb) as BK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK. lia. }
      destruct Ha' as [Y|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
        split; [left; unfold ARM_STACK_A in *; lia| symmetry; apply Keep.shad_shadow_of].
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (Keep.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (In_LBa_fk (arm_ctxA F fb) LA LBL _ Hb) HP'
                      (In_LBa_fk (arm_ctxA F fb) LA LBL _ Hb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
          split; [right; right; exists cl, bA, bn; split; [apply In_LBa_fk; exact Hb| exact Hr]|].
          symmetry; apply Keep.shad_shadow_of.
  Qed.

End Preserve.
