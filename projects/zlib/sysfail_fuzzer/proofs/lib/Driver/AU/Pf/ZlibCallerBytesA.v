(* SPDX-License-Identifier: MIT *)
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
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
  Definition kept (m m' : mem) (x : Z) : Prop :=
    m' (Mem.wa x) = m (Mem.wa x) /\ (wview segs m (Mem.wa x) <> None -> wview segs m' (Mem.wa x) <> None).

  Lemma read : forall (m m' : mem) x, kept m m' x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep segs m m' x.
  Proof. intros m m' x [E W]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. Qed.

  Lemma cells : forall (m m' : mem) A cs, rw_cells segs m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) -> kept m m' x) -> rw_cells segs m' A cs.
  Proof.
    intros m m' A cs C K. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact C|].
    intros x Hx. apply read, K, Hx.
  Qed.

  Lemma regions : forall (F : actxA) fb RNG (s : PStateA) (m m' : mem) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen dlc slc : Z),
    Block.ablk fb (fb+1024) -> actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa (arm_ctxA F fb) LA LBL) m ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (fb+32 <= dlc /\ dlc+8 <= fb+864) -> ((fb+32 <= slc /\ slc+8 <= fb+864) \/ slc = 0) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa (arm_ctxA F fb) LA LBL) (ac_s1 F) a ->
       ~ C.zcXA (A2 + 16) dlen dlc slc a -> kept m m' a) ->
    (forall x, ac_s1 F <= x < 2^47 -> kept m m' x)
    /\ (forall cl bA bn x, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cl) bA bn) (ac_fk (arm_ctxA F fb)) ->
          bA <= x < bA + bn -> ~ (dlc <= x < dlc + 8) -> ~ (slc <> 0 /\ slc <= x < slc + 8) -> kept m m' x)
    /\ (forall cl bA bn a', In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cl) bA bn) (ac_fk (arm_ctxA F fb)) ->
          bA <= a' < bA + bn -> kept m m' (shadow_of a'))
    /\ (forall x, A_DSLC_LO <= x < A_DSLC_HI -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA x ->
          kept m m' x)
    /\ (forall b x, In b (ac_lb F ++ LA ++ LBL) -> to_ablock b <> to_ablock (p2, A2, 16400) ->
          ab3_addr b <= x < ab3_addr b + ab3_size b -> kept m m' x)
    /\ (forall x, A2 <= x < A2 + 16400 -> ~ (A2 + 16 <= x < A2 + 16 + dlen) -> kept m m' x).
  Proof.
    intros F fb RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen dlc slc fake AOK ESP HP ELA DLR DLCZ SLCZ ZP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_range rc) as [AL AH]. unfold ATOP_MIN, ATOP_MAX in AL,AH.
    unfold SAU_DS_FRAME in ESP.
    assert (INF : In (ds_fkblkA fb) (ac_fk (arm_ctxA F fb))) by (left; reflexivity).
    assert (fake_blocks : forall b, In b (ac_fk (arm_ctxA F fb)) -> Block.ablk (Block.ab_addr b) (Block.ab_addr b + Block.ab_size b)).
    { intros b [<-|old]; [exact fake|exact (FKA b old)]. }
    pose proof fake as FKF. unfold Block.ablk, Block.KLS, Block.AIMG_HI in FKF.
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ (arm_ctxA F fb) LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B2K.
    pose proof (In_LBa_l (arm_ctxA F fb) LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    assert (INFB : In (ds_fkblkA fb) (LBa (arm_ctxA F fb) LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INFB
                  ltac:(discriminate)) as D2F.
    change (A2+16400<=fb \/ fb+1024<=A2) in D2F.
     
    assert (XH : forall x, C.zcXA (A2 + 16) dlen dlc slc x ->
              (A2 + 16 <= x < A2 + 16 + dlen) \/ (dlc <= x < dlc + 8)
              \/ (slc <> 0 /\ slc <= x < slc+8)
              \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA x \/ (RERRNO_A <= x < RERRNO_A + 4))).
    { intros x [Hx|[Hx|[[NZ Hx]|[Hx|Hx]]]];
        [ left; lia | right; left; lia | right; right; left; split; [exact NZ| clear - SLCZ NZ Hx; lia]
        | right; right; right; left; exact Hx | right; right; right; right; exact Hx ]. }
    assert (HKI : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA x \/ (RERRNO_A <= x < RERRNO_A + 4) ->
                  AddrAUS.d_fa_n <= x < (AddrAUS.d_builtin_tls + 0x28)).
    { intros x [Hx|Hx]; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx| unfold RERRNO_A in Hx];
        lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ C.zcXA (A2 + 16) dlen dlc slc (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [Hx|[Hx|[[_ Hx]|Hx]]]; [| | | pose proof (HKI _ Hx)]; unfold SHB, HIGHMEM_LO in *; lia. }
    split; [| split; [| split; [| split; [| split]]]].
    -  
      intros x Hx. unfold ARM_STACK_A in *. apply ZP; [lia| left; lia|]. intros Xa.
      destruct (XH x Xa) as [Hr|[Hr|[[_ Hr]|Hr]]]; [| | | pose proof (HKI x Hr)]; lia.
    -  
      intros cl bA bn x Hb Hx NL1 NL2.
      pose proof (fake_blocks _ Hb) as BK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
      assert (INb : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cl) bA bn) (LBa (arm_ctxA F fb) LA LBL))
        by (apply In_LBa_fk; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INb
                    ltac:(discriminate)) as D2b.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D2b.
      apply ZP; [lia| right; right; left; eexists; split; [exact INb| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[[NZ Hr]|Hr]]];
        [ lia | exact (NL1 Hr) | apply NL2; split; [exact NZ| clear - SLCZ NZ Hr; lia] | pose proof (HKI x Hr); lia ].
    -  
      intros cl bA bn a' Hb Hx.
      pose proof (fake_blocks _ Hb) as BK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
      apply ZP.
      + rewrite shadow_of_div. unfold SHB. clear - Hx BK AH. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, bA, bn. split; [apply In_LBa_fk; exact Hb| exact Hx].
        * symmetry. apply Keep.shad_shadow_of.
      + apply XNS. lia.
    -  
      intros x Hx NH. assert (cov : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv).
      { rewrite AInstanceFSAU.AI_SA_aci. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.covb_ok; vm_compute; reflexivity. }
      destruct cov as (iv & IN & L1 & H1).
      apply ZP; [unfold A_DSLC_LO, A_DSLC_HI in *; lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[[_ Hr]|[Hr|Hr]]]]; [| | | exact (NH Hr)| ];
        unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia.
    -  
      intros [[p A] k] x Hb NE Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa (arm_ctxA F fb) LA LBL)) by (apply In_LBa_l; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN2B NE) as DJ1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INFB
                    ltac:(discriminate)) as DJ2.
      change (A+k<=A2 \/ A2+16400<=A) in DJ1. change (A+k<=fb \/ fb+1024<=A) in DJ2.
      apply ZP; [lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[[_ Hr]|Hr]]]; [lia| lia| lia| pose proof (HKI x Hr); lia].
    -  
      intros x Hx ND.
      apply ZP; [lia| right; right; left; exists (to_ablock (p2, A2, 16400)); split; [exact IN2B| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[[_ Hr]|Hr]]]; [exact (ND Hr)| lia| lia| pose proof (HKI x Hr); lia].
  Qed.

End Preserve.
