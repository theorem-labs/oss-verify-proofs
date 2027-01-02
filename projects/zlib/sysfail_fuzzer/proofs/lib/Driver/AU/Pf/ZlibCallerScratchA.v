(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ZlibCallerBytesA UncompressBuffersA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts DslZlibS.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Bytes Arr InitMem SysStep MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad.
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
Module Bytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerBytesA.
Section Preserve.
  Context {rc : runConstT}.
  #[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
  #[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
  #[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation AHEAPa := (Alloc.AHEAP AI).
  #[local] Abbreviation CI := (Alloc.aci AI).
  Lemma same_buffers : forall (l l' : list ablk3) (q1 q2 q3 q4 q1' q2' q3' q4' : aptrA) (B1 B2 B3 B4 B1' B2' B3' B4' : Z),
    l ++ [(q4, B4, 32784); (q3, B3, 32784); (q2, B2, 16400); (q1, B1, 8208)]
    = l' ++ [(q4', B4', 32784); (q3', B3', 32784); (q2', B2', 16400); (q1', B1', 8208)] ->
    q1 = q1' /\ B1 = B1' /\ q2 = q2' /\ B2 = B2'.
  Proof.
    intros l l' q1 q2 q3 q4 q1' q2' q3' q4' B1 B2 B3 B4 B1' B2' B3' B4' E.
    apply (f_equal (@rev ablk3)) in E. rewrite !rev_app_distr in E. cbn [rev app] in E.
    inversion E; subst; repeat split; auto.
  Qed.

  Lemma buffer_size : Z.of_nat 16384 = 16384.
  Proof. reflexivity. Qed.
  Lemma dlbuffer_size : forall dlen, 0 <= dlen <= 16384 -> (Z.to_nat dlen <= 16384)%nat.
  Proof. intros dlen H. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. rewrite buffer_size. lia. Qed.
  Lemma buffer_parts : forall (lo : nat) (dlen : Z), 0 <= Z.of_nat lo <= dlen -> dlen <= 16384 ->
    (lo + (Z.to_nat (dlen - Z.of_nat lo) + (16384 - Z.to_nat dlen)))%nat = 16384%nat.
  Proof.
    intros lo dlen H1 H2. pose proof (dlbuffer_size dlen ltac:(lia)) as DLn.
    apply Nat2Z.inj. rewrite !Nat2Z.inj_add, (Nat2Z.inj_sub _ _ DLn), !Z2Nat.id by lia. rewrite buffer_size. lia.
  Qed.

  

  Lemma scratch : forall (F : actxA) fb RNG (s : PStateA) (m m' : mem) (d d' : DS) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen dlc slc : Z) (out : list Z) (junk' : list byte),
    Block.ablk fb (fb+1024) -> actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa (arm_ctxA F fb) LA LBL) m ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (fb+32 <= dlc /\ dlc+8 <= fb+864) -> ((fb+32 <= slc /\ slc+8 <= fb+864) \/ slc = 0) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa (arm_ctxA F fb) LA LBL) (ac_s1 F) a ->
       ~ C.zcXA (A2 + 16) dlen dlc slc a -> Bytes.kept m m' a) ->
    scratch_okA m d LA -> d_t d' = d_t d -> zlength out <= dlen ->
    rw_cells segs m' (A2 + 16) [CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk'] ->
    scratch_okA m' d' LA.
  Proof.
    intros F fb RNG s m m' d d' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen dlc slc out junk' fake AOK ESP HP ELA DLR DLCZ SLCZ ZP SCR Et OL DST.
    destruct (Bytes.regions F fb RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen dlc slc fake AOK ESP HP ELA DLR DLCZ SLCZ ZP)
      as (_ & _ & _ & KI & KB & K2).
    destruct SCR as (Z1 & Z2 & Z3 & Z4 & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & CIN & COUT
                     & CDICT & CWIN & J1 & J2 & J3).
    pose proof ELA' as E'. rewrite ELA in E'.
    destruct (same_buffers _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E') as (_ & _ & <- & <-).
    assert (IN1 : In (q1, B1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
    assert (IN3 : In (q3, B3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
     
    pose proof (dlbuffer_size dlen DLR) as DLn.
    destruct (UncompressBuffersA.split_bytes m (A2 + 16) 16384 (Z.to_nat dlen) j2 DLn J2)
      as [_ JR].
    assert (JR' : rw_cells segs m' (A2 + 16 + Z.of_nat (Z.to_nat dlen))
                    [CB (16384 - Z.to_nat dlen) (skipn (Z.to_nat dlen) j2)]).
    { apply (Bytes.cells m m' _ _ JR). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r, (Nat2Z.inj_sub _ _ DLn), buffer_size, Z2Nat.id in Hx by lia. apply K2; lia. }
    assert (CS1 : Z.of_nat (cells_size [CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk'])
                  = Z.of_nat (Z.to_nat dlen)) by (cbn [cells_size csize]; unfold zlength in *; lia).
    assert (DST' : rw_cells segs m' (A2 + 16)
                     ([CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk']
                      ++ [CB (16384 - Z.to_nat dlen) (skipn (Z.to_nat dlen) j2)])).
    { apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app segs m' (A2 + 16) _ _)).
      split; [exact DST| rewrite CS1; exact JR']. }
    pose proof DST' as [[W _] _]. cbn [cells_wf cell_wf app] in W. destruct W as (W1 & W2 & W3 & _).
    assert (NE1 : to_ablock (q1, B1, 8208) <> to_ablock (p2, A2, 16400)).
    { intros E. apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size) in E. cbn in E. lia. }
    assert (NE3 : to_ablock (q3, B3, 32784) <> to_ablock (p2, A2, 16400)).
    { intros E. apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size) in E. cbn in E. lia. }
    unfold scratch_okA. rewrite Et. split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
    exists LA0', q1, p2, q3, q4, B1, A2, B3, B4, j1, (to_bytes out ++ junk' ++ skipn (Z.to_nat dlen) j2), j3.
    split; [exact ELA'|].
    split.
    { apply (Bytes.cells m m' _ _ CIN). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (Bytes.cells m m' _ _ COUT). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (Bytes.cells m m' _ _ CDICT). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (Bytes.cells m m' _ _ CWIN). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (Bytes.cells m m' _ _ J1). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r in Hx. change (Z.of_nat 8192) with 8192 in Hx.
      apply (KB (q1, B1, 8208) x IN1 NE1). unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact DST'| | |].
      - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite !length_app, W1, W2, W3. unfold zlength in *. apply buffer_parts; lia.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
      - cbn [cells_size csize app]. rewrite !Nat.add_0_r. unfold zlength in *. symmetry. apply buffer_parts; lia. }
    { apply (Bytes.cells m m' _ _ J3). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r in Hx. change (Z.of_nat 32768) with 32768 in Hx.
      apply (KB (q3, B3, 32784) x IN3 NE3). unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
  Qed.

   
  Lemma pointers : forall (m : mem) (d : DS) LA (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
    scratch_okA m d LA -> LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    rw_cells segs m AddrAUS.d_sc_out [C8 (wz (A2 + 16))] /\ rw_cells segs m AddrAUS.d_sc_in [C8 (wz (A1 + 16))]
    /\ exists j2, rw_cells segs m (A2 + 16) [CB 16384 j2].
  Proof.
    intros m d LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 SCR ELA.
    destruct SCR as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & CIN & COUT
                     & _ & _ & _ & J2 & _).
    rewrite ELA in ELA'. destruct (same_buffers _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ELA') as (<- & <- & <- & <-).
    split; [exact COUT|]. split; [exact CIN| exists j2; exact J2].
  Qed.


  Lemma model_errno (m : mem) (d ticked : DS) log la :
    scratch_okA m d la -> ticked = sd_alloc_n d (d_alloc_n ticked) ->
    scratch_okA m (ZHooksSFacts.zc_errno_fix log ticked) la.
  Proof.
    intros (I & O & D & W & buffers) shape. rewrite shape.
    unfold ZHooksSFacts.zc_errno_fix. destruct (ZHooksS.has_deny log);
      repeat (split; [assumption|]); exact buffers.
  Qed.
End Preserve.
