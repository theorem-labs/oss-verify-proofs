(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzWriteRun GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafKeepAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section FwPf3U.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable aclientS : list ablock -> Z -> Z -> Prop.

  #[local] Abbreviation whinvA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA psegsAUS).

  

  Hypothesis C_APRES : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_HEAP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis A_OFFX :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.

   
  Lemma gzf3_heap_keepA : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem)
      (sp : Z) (tp : word) (X : Z -> Prop) (k : ablk3) (a : Z),
    tp = Z_to_bv 64 RATPA ->
    AHEAPS L RNG s LBs m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.to_ablockS k) LBs ->
    apresS LBs sp
      (fun x => X x \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp x) m m' ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> 0 <= a < 2 ^ 64 -> ~ X a ->
    m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None).
  Proof.
    intros L RNG s LBs m m' sp tp X k a Etp HA IN AP RA RG NX. subst tp.
    apply (C_APRES LBs sp _ m m' a AP RG (C_HEAP LBs sp a k IN RA)).
    intros [XA | XS]; [exact (NX XA) |].
    refine (A_OFFX L RNG s LBs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.to_ablockS k) a HA IN _ XS).
    destruct k as [[pid A] n]. cbn in RA |- *. lia.
  Qed.

   
  Lemma gzf3_whinv_errA : forall (m m' : mem) (Lm Lm' : N -> option ablk3) (p : Z) (g : gzst) (err : Z)
      (msg : option (list Z)) (alloc : option N),
    whinvA m Lm p g ->
    (forall b s k, gz_in g = Some (b, s) -> Lm b = Some k -> Lm' b = Some k) ->
    GzLeafKeepAU.gz_wkeepA (fun a => p + 136 <= a < p + 144) m m' ->
    (forall a, p + 136 <= a < p + 144 -> m' (Mem.wa a) = m (Mem.wa a)) ->
    whinvA m' Lm' p (gz_error_m g err msg alloc).
  Proof.
    intros m m' Lm Lm' p g err msg alloc (W & HS) LK WK CK.
    destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & mg & E & _ & _).
    assert (Es : gz_size (gz_error_m g err msg alloc) = gz_size g) by (rewrite E; reflexivity).
    assert (Ei : gz_in (gz_error_m g err msg alloc) = gz_in g) by (rewrite E; reflexivity).
    assert (En : gz_next_in (gz_error_m g err msg alloc) = gz_next_in g) by (rewrite E; reflexivity).
    split; [exact (GzErrorRun.gz_error_m_wokw g err msg alloc W) |].
    rewrite Es, Ei, En. intros SZ.
    destruct (HS SZ) as (b & s & k & Hin & Hk & HC).
    exists b, s, k. split; [exact Hin |]. split; [exact (LK b s k Hin Hk) |].
    apply (GzLeafKeepAU.rw_cells_agree_wkA m m' (p + 136) _ HC).
    - intros a Ha HWv. apply (WK a); [cbn in Ha |- *; lia | exact HWv].
    - intros a Ha. apply CK. cbn in Ha. lia.
  Qed.
End FwPf3U.
