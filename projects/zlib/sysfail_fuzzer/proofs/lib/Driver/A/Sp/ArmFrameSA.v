(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA ArmKeepKitSA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsHeapA.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation FKBa c F' := (ABase.mkABlock (ABase.ABFake c) F' (AFake_iface.fk_fsize c)).
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).

Section ArmFrameSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (AMalloc_iface.aci AI).
  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS).

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Definition keepA (F : actxA) (LA LBL : list ablk3) (x : Z) : Prop :=
    x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI
    \/ (ac_sp F <= x < 2^47)
    \/ in_ablk3 (ac_lb F ++ LA ++ LBL) x
    \/ (ac_fr F <= x < ac_fr F + 1024)
    \/ (exists a', ((0 <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) \/ ac_fr F <= a' < ac_fr F + 1024)
                   /\ x = shadow_of a').

  Definition rawkeepA (m m' : mem) (x : Z) : Prop :=
    m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegsAS m (Mem.wa x) <> None -> wview psegsAS m' (Mem.wa x) <> None).

  Definition fk_onlyA (F F2 : actxA) : Prop :=
    ac_sp F2 = ac_sp F /\ ac_fr F2 = ac_fr F /\ ac_buf F2 = ac_buf F /\ ac_lb F2 = ac_lb F /\ ac_pay F2 = ac_pay F
    /\ ac_cfg F2 = ac_cfg F /\ ac_lo F2 = ac_lo F /\ ac_ab F2 = ac_ab F /\ ac_L F2 = ac_L F.

  Lemma stk_keepA : forall (m m' : mem) lo hi, stk psegsAS m lo hi -> (forall a, lo <= a < hi -> rd_keep m m' a) -> stk psegsAS m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & SS) K. split; [exact S0|]. split; [exact S1|]. intros a Ha.
    destruct (SS a Ha) as [W1 (b0 & R1)]. destruct (K a Ha) as [RD WV].
    split; [apply WV; exact W1| exists b0; rewrite RD; exact R1].
  Qed.

  #[local] Ltac csz Hx := match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
    let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in Hx end.
  #[local] Ltac imgk KIMG := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; csz Hx; apply KIMG;
    match type of Hx with ?A <= _ < ?A + ?n =>
      let B1 := fresh "B" in let B2 := fresh "B" in
      assert (B1 : 0 <= A) by (let X := fresh "X" in intro X; vm_compute in X; discriminate X);
      assert (B2 : A + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (let X := fresh "X" in intro X; vm_compute in X; discriminate X);
      lia end.

  Lemma sys_cells_keepSA : forall (m m1 : mem) s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m s ->
    (forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI -> rd_keep m m1 x) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m1 s.
  Proof.
    intros m m1 s SC KP.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_cells in *.
    destruct SC as (H1 & H2 & H3 & H4 & (j & H5) & WF).
    pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
    assert (LO : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) by (intro X; vm_compute in X; discriminate X).
    assert (HI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X).
    assert (K : forall A cs, rw_cells psegsAS m A cs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= A ->
                  A + Z.of_nat (cells_size cs) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent -> rw_cells psegsAS m1 A cs).
    { intros A cs H LA HA. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact H|]. intros x Hx. apply KP. lia. }
    clear LO HI.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.FBYTES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - apply K; [exact H1| lia|]. cbn [cells_size csize]. lia.
    - apply K; [exact H2| lia|]. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app. cbn [cells_size csize].
      rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.cells_size_mapC4A, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.cells_size_descA, ?L4, ?L5, ?L6, ?L2.
      unfold SysState.NFD. cbn. lia.
    - apply K; [exact H3| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - apply K; [exact H4| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exists j. apply K; [exact H5| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exact WF.
  Qed.

  Lemma sbufs_cellsA_keepSA : forall (m m1 : mem),
    sbufs_cellsA m ->
    (forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI -> rd_keep m m1 x) ->
    sbufs_cellsA m1.
  Proof.
    intros m m1 ((b0 & H0) & (b1 & H1) & (b2 & H2) & (b3 & H3)) KP.
    assert (K : forall A n bs, rw_cells psegsAS m A [CB n bs] -> 0 <= A ->
                  A + Z.of_nat n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI -> rw_cells psegsAS m1 A [CB n bs]).
    { intros A n bs H LA HA. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact H|]. intros x Hx.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.cells_size_CB1A in Hx. apply KP. lia. }
    split; [| split; [| split]].
    - exists b0. apply K; [exact H0| intro X; vm_compute in X; discriminate X| intro X; vm_compute in X; discriminate X].
    - exists b1. apply K; [exact H1| intro X; vm_compute in X; discriminate X| intro X; vm_compute in X; discriminate X].
    - exists b2. apply K; [exact H2| intro X; vm_compute in X; discriminate X| intro X; vm_compute in X; discriminate X].
    - exists b3. apply K; [exact H3| intro X; vm_compute in X; discriminate X| intro X; vm_compute in X; discriminate X].
  Qed.

   
  Lemma astr_okSA_keepSA : forall (m m1 : mem),
    astr_okSA m ->
    (forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI -> rd_keep m m1 x) ->
    astr_okSA m1.
  Proof.
    intros m m1 (saK & CK & AOKK) KP. exists saK. split; [| exact AOKK].
    assert (B1 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_astr) by (intro X; vm_compute in X; discriminate X).
    assert (B2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_astr + Z.of_nat 40001
                 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact CK|]. intros x Hx.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.cells_size_CB1A in Hx. apply KP. lia.
  Qed.

  Lemma minv_keepA : forall F F2 RNG (d : DS) s m c LA LBL errv (m1 : mem),
    fk_onlyA F F2 -> actx_siteA F ->
    MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    (forall x, 0 <= x < 2^64 -> keepA F LA LBL x -> rawkeepA m m1 x) ->
    mem_inv psegsAS m1 -> stk psegsAS m1 (ac_lo F) (ac_sp F) ->
    stk_shz0 psegsAS m1 (ac_sp F) ARM_STACK_A -> stk_shw psegsAS m1 (ac_sp F) ARM_STACK_A ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F2 LA LBL) m1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m1 ->
    MemInvAo librep hp AI F2 RNG d s m1 c LA LBL errv.
  Proof.
    intros F F2 RNG d s m c LA LBL errv m1 FO AOK MO KR MI1 ST1 SZ1 SW1 HA1 PEN1.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SB & GZ & ASTR).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_1024; unfold SA_V_OFF, SA_V_SIZE in VSZ; lia).
    assert (INFL : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFL) as (VB0 & _ & VBB).
    cbn in VB0, VBB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in VB0.
    pose proof (vhullA_in_frame1 (ac_fr F) 1024 FR32 ltac:(lia) ltac:(lia)) as (HL1 & HL64 & HH64 & HLH & HH1).

    assert (KE : forall x, 0 <= x < 2^64 -> keepA F LA LBL x -> rd_keep m m1 x).
    { intros x Hx K. destruct (KR x Hx K) as [E W].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.rd_keep_eq; [exact E| exact W]. }
    assert (KIMG : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI -> rd_keep m m1 x).
    { intros x Hx. apply KE; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in Hx; lia| left; lia]. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia|]. right; left. lia. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> rd_keep m m1 x).
    { intros iv x IN Hx.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI.
      apply KE; [lia|]. left. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI. lia. }
    assert (BBd : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> 0 <= x < 2^64).
    { intros [[p A] k] x Hb Hx.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb))
        as (B0 & _ & BB).
      cbn in B0, BB. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m1 x).
    { intros b x Hb Hx. apply KE; [exact (BBd b x Hb Hx)|]. right; right; left. exists b. split; [exact Hb| exact Hx]. }
    assert (KV : forall x, ac_fr F <= x < ac_fr F + 1024 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia|]. right; right; right; left. exact Hx. }
    assert (KVS : forall a', ac_fr F <= a' < ac_fr F + 1024 -> rd_keep m m1 (shadow_of a')).
    { intros a' Ha'. apply KE.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right; right. exists a'. split; [right; exact Ha'| reflexivity]. }

    assert (V1 : VAT psegsAS m1 (V_A F) c).
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact V|].
      intros x Hx. rewrite vcells_size in Hx. unfold VSIZE, V_A, SA_V_OFF in *. apply KV. lia. }
    assert (SZV1 : shz0 psegsAS m1 (V_A F) SA_V_SIZE).
    { unfold shz0, u8ro, V_A, SA_V_OFF, SA_V_SIZE in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact SZV|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (ac_fr F + 32) 648)) by lia. rewrite nshz_val in Hi' by lia.
      assert (EA : shadow_of (ac_fr F + 32) + Z.of_nat i = shadow_of (ac_fr F + 32 + 8 * Z.of_nat i)).
      { unfold shadow_of. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shr3_add by (Z.div_mod_to_equations; lia). ring. }
      rewrite EA. refine (proj1 (KVS (ac_fr F + 32 + 8 * Z.of_nat i) _)). Z.div_mod_to_equations. lia. }
    assert (VH1 : vhull_okA RNG m1 (V_A F)).
    { unfold V_A in *. destruct VH as (VHW & VHR). split; [| exact VHR].
      unfold shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte (vhullA_lo (ac_fr F + SA_V_OFF)) (vhullA_hi (ac_fr F + SA_V_OFF)) x ltac:(lia) HL64 HH64 HLH Hx)
        as (RA & EX).
      rewrite <- EX. apply KVS. lia. }
    assert (GS1 : glob_shzSA m1).
    { apply (GS_FRAME m m1 GS). intros a Ha. pose proof Ha as (iv & IN & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      apply KR.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right; right. exists a. split; [left; lia| reflexivity]. }
    assert (LR1 : librep m1 d (pws c) LA LBL).
    { apply (LR_FRAME m m1 d (pws c) LA LBL LR); [| eapply arena_chain_blocks_ofA; exact CH].
      intros a Ha HA.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - apply KR; [exact Ha|]. right; right; left. exists b.
        split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr].
      - apply KR; [exact Ha|]. right; right; left. exists b.
        split; [apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb| exact Hr].
      - apply KR; [exact Ha|]. left.
        assert (BD : A_DSLC_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X). lia.
      - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr.
          - apply in_or_app; right; apply in_or_app; right; exact Hb.
          - apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA; exact Hb. }
        destruct HB as ([[p A] k] & Hb & Hr). unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
        assert (IN2 : In (to_ablock (p, A, k)) (LBa F2 LA LBL)).
        { unfold LBa. destruct FO as (_ & _ & _ & E4 & _). rewrite E4. apply in_or_app. left. apply in_map. exact Hb. }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HA1
                    IN2 Hr) as [E W].
        split; [exact E| intros _; exact W]. }
    assert (TB : forall A0 bs, bytes_at psegsAS m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegsAS m1 A0 bs).
    { intros A0 bs H B1 B2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KB (ac_buf F) (A0 + Z.of_nat i) (in_or_app _ _ _ (or_introl INB)) ltac:(lia))). }

    destruct FO as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
    assert (EV : V_A F2 = V_A F) by (unfold V_A; rewrite E2; reflexivity).
    assert (HA2 : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F2) m1)
      by (unfold LBa in HA1; rewrite E4 in HA1; exact HA1).
    unfold MemInvAo. rewrite EV, E1, E3, E4, E5, E6, E7, E8, E9.
    split; [exact V1|]. split; [exact REL|]. split; [exact WF|].
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.arena_chain_keepA; [| exact CH]. intros bq A0 cs Hb B1 B2 RC.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (KB bq x); [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
    split.
    { pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                         & S1 & S2 & S3 & S4 & J1 & J2 & J3).
      assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                    In b (ac_lb F ++ LA ++ LBL)).
      { intros bq Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right; exact Hb. }
      assert (KG : forall A0 cs, rw_cells psegsAS m A0 cs -> A_DSLC_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI ->
                   rw_cells psegsAS m1 A0 cs).
      { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
        intros x Hx. apply KIMG. assert (BL : 0 <= A_DSLC_LO) by (intro X; vm_compute in X; discriminate X).
        assert (BD : A_DSLC_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X). lia. }
      unfold A_DSLC_LO, A_DSLC_HI in KG.
      assert (Q1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
      assert (Q2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
      assert (Q3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
      unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split; [apply KG; [exact S1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact S3| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S4| cbn; lia| cbn; lia]|].
      split.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.cb_keepA m m1); [exact J1|]. intros x Hx. rewrite Q1 in Hx.
        apply (KB (p1, A1, 8208) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      split.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.cb_keepA m m1); [exact J2|]. intros x Hx. rewrite Q2 in Hx.
        apply (KB (p2, A2, 16400) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.cb_keepA m m1); [exact J3|]. intros x Hx. rewrite Q3 in Hx.
        apply (KB (p3, A3, 32784) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. } }
    split; [exact HA2|].
    split; [exact LR1|].
    split.
    { destruct AEF as (A1 & A2 & A3 & rest & LRr & A4).
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A1| imgk KIMG]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A2| imgk KIMG]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A3| imgk KIMG]|].
      exists rest. split; [exact LRr|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A4|].

      imgk KIMG. }
    split.
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2' & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
      { imgk KIMG. }
      split; [exact F2'|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
      { imgk KIMG. }
      split; [exact F4|]. split; [exact F5| exact F6]. }
    split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|]. imgk KIMG. }
    split.
    { destruct SPC as [P1 P2]. split.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact P1|]. intros x Hx. csz Hx. apply KIMG.
        assert (B1 : 0 <= A_GOT_STDOUT) by (intro X; vm_compute in X; discriminate X).
        assert (B2 : A_GOT_STDOUT + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X). lia.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact P2|]. intros x Hx. csz Hx. apply KIMG.
        assert (B1 : 0 <= A_STDOUT_CONST) by (intro X; vm_compute in X; discriminate X).
        assert (B2 : A_STDOUT_CONST + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X). lia. }
    split; [exact MI1|]. split; [exact ST1|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        imgk KIMG.
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA1 RT)|].
    split; [exact SZ1|]. split; [exact SW1|]. split; [exact SZV1|]. split; [exact GS1|]. split; [exact VH1|].
    split; [split; [exact PEN1| exact (proj2 PEN)]|].
    split; [exact ERRV|].
    split; [exact (sys_cells_keepSA m m1 _ SYS KIMG)|].
    split; [exact (sbufs_cellsA_keepSA m m1 SB KIMG)|]. split; [exact GZ| exact (astr_okSA_keepSA m m1 ASTR KIMG)].
  Qed.

  #[local] Ltac abnums := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *.

  Lemma shadow_band : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= a -> a < ATOP ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS < shadow_of a /\ shadow_of a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO.
  Proof.
    intros a H1 H2. pose proof (@ATOP_hi rc). rewrite shadow_of_div. abnums. unfold SHB. Z.div_mod_to_equations. lia.
  Qed.

  Lemma minv_exitA : forall F RNG (d : DS) s m c LA LBL errv (m1 : mem) F' FL,
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk F' (F' + 1024) -> F' mod 64 = 0 ->
    MemInvAo librep hp AI (push_fkA F (FKBa 4 F')) RNG d s m c LA LBL errv ->
    munch [(F', F' + 8); (shadow_of F', shadow_of F' + 128); (FL, FL + 1)] m m1 ->
    mem_inv psegsAS m1 ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m1 ->

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FL (FL + 1) ->
    (forall b, In b (LBa F LA LBL) ->
       ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= FL
          < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m1 ->
    MemInvAo librep hp AI F RNG d s m1 c LA LBL errv.
  Proof.
    intros F RNG d s m c LA LBL errv m1 F' FL AOK FBK F64 MO MU MI1 HA1 FLR FLB PEN1.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK & _ & _ & SZS0 & SW0 & _).
    fold (LBa (push_fkA F (FKBa 4 F')) LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_1024; unfold SA_V_OFF, SA_V_SIZE in VSZ; lia).

    assert (INF' : In (FKBa 4 F') (LBa (push_fkA F (FKBa 4 F')) LA LBL)).
    { unfold LBa, push_fkA. cbn [ac_lb ac_fk]. apply in_or_app. right. left. reflexivity. }
    assert (INV2 : In (FKBa cf (ac_fr F)) (LBa (push_fkA F (FKBa 4 F')) LA LBL)).
    { unfold LBa, push_fkA. cbn [ac_lb ac_fk]. apply in_or_app. right. right. exact INF. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INF') as (FB0 & _ & FBB).
    cbn in FB0, FBB. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 4) with 1024 in FBB.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FK1 & FK2).
    unfold push_fkA in FK1, FK2. cbn [ac_L] in FK1, FK2.
    assert (NEV : FKBa cf (ac_fr F) <> FKBa 4 F').
    { intros E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      unfold LBa, push_fkA in ND. cbn [ac_lb ac_fk] in ND. apply NoDup_app_remove_l in ND.
      apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. rewrite <- E. exact INF. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INV2 INF' NEV) as DV.
    cbn in DV. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 4) with 1024 in DV.
    pose proof (FKA _ INF) as VBK. cbn in VBK.
    pose proof (shadow_band F' ltac:(lia) ltac:(lia)) as (SB1 & SB2). rewrite shadow_of_div in SB1, SB2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in SB2.
    assert (SB3 : F' / 8 + SHB + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO) by (unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO; Z.div_mod_to_equations; lia). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in SB3.
    assert (FLA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= FL < ATOP) by (abnums; lia).
    assert (FLK : FL < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO <= FL)
      by (abnums; lia). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in FLK.
    assert (F'K : F' + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO <= F') by (abnums; lia). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in F'K.

    assert (OW : forall x, 0 <= x < 2^64 -> keepA (push_fkA F (FKBa 4 F')) LA LBL x ->
                 outside [(F', F' + 8); (shadow_of F', shadow_of F' + 128); (FL, FL + 1)] x).
    { intros x Hx K. unfold keepA, push_fkA in K. cbn [ac_sp ac_fr ac_lb] in K. cbn [outside].
      rewrite !shadow_of_div in *.
      destruct K as [K|[K|[(b & Hb & Hr)|[K|(a' & [Ha'|Ha'] & ->)]]]].
      - abnums. unfold SHB in *. repeat split; lia.
      - unfold SHB in *. repeat split; lia.
      - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        assert (INB2 : In (to_ablock (p, A, k)) (LBa (push_fkA F (FKBa 4 F')) LA LBL)).
        { unfold LBa, push_fkA. cbn [ac_lb ac_fk]. apply in_or_app. left. apply in_map. exact Hb. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INB2 INF'
                      ltac:(discriminate)) as DB.
        cbn in DB. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 4) with 1024 in DB.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP INB2)
          as (_ & (ABK & _) & _).
        pose proof (FLB _ (In_LBa_l _ _ _ _ Hb)) as NFL. cbn in NFL.
        abnums. unfold SHB in *. repeat split.
        + lia.
        + lia.
        + lia.
      - pose proof (FLB _ (In_LBa_fk _ _ _ _ INF)) as NFL. cbn in NFL.
        abnums. unfold SHB in *. repeat split; lia.
      - assert (AR : 0 <= a' < AddrAS.img_hi) by (abnums; lia).
        rewrite shadow_of_div. unfold SHB in *. clear - AR F64 F'K FLK FB0 AH AL. abnums.
        Z.div_mod_to_equations. repeat split; lia.
      - assert (AR : AddrAS.img_hi <= a' /\ a' + 1 <= ATOP) by (abnums; lia).
        assert (DA : a' < F' \/ F' + 1024 <= a') by lia.
        rewrite shadow_of_div. unfold SHB in *. clear - AR DA F64 F'K FLK AH AL. abnums. Z.div_mod_to_equations.
        repeat split; lia. }
    assert (KO : forall x, 0 <= x < 2^64 -> outside [(F', F' + 8); (shadow_of F', shadow_of F' + 128); (FL, FL + 1)] x ->
                 rawkeepA m m1 x).
    { intros x Hx O. assert (E : m1 (Mem.wa x) = m (Mem.wa x)) by (apply MU; rewrite Mem.wa_unsigned by lia; exact O).
      split; [exact E| intros W; unfold wview in *; rewrite E; exact W]. }
    assert (KOr : forall x, 0 <= x < 2^64 -> outside [(F', F' + 8); (shadow_of F', shadow_of F' + 128); (FL, FL + 1)] x ->
                  rd_keep m m1 x).
    { intros x Hx O. destruct (KO x Hx O) as [E W]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.rd_keep_eq; assumption. }

    assert (KST : forall x, ac_lo F <= x < 2^47 -> rd_keep m m1 x).
    { intros x Hx. apply KOr; [lia|]. cbn [outside]. rewrite !shadow_of_div. unfold SHB in *. repeat split; lia. }
    assert (KSH : forall x, shadow_of (ac_sp F - ARM_STACK_A) <= x < shadow_of (ac_sp F) -> rd_keep m m1 x).
    { intros x Hx. rewrite !shadow_of_div in Hx. unfold ARM_STACK_A, SHB in *.
      assert (XR : 0 <= x < 2^64) by (clear - Hx LOS ALO AL AB47 SPAB; Z.div_mod_to_equations; lia).
      apply KOr; [exact XR|]. cbn [outside]. rewrite !shadow_of_div. unfold SHB.
      clear - Hx LOS ALO AL AH FBB F'K FLK FLA AB47 SPAB. abnums. Z.div_mod_to_equations. repeat split; lia. }
    apply (minv_keepA (push_fkA F (FKBa 4 F')) F RNG d s m c LA LBL errv m1).
    - unfold fk_onlyA, push_fkA. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
      repeat split; reflexivity.
    - apply actx_site_pushA; [exact AOK|]. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 4) with 1024. exact FBK.
    - exact MO.
    - intros x Hx K. apply KO; [exact Hx|]. apply OW; assumption.
    - exact MI1.
    - unfold push_fkA in STK |- *. cbn [ac_lo ac_sp] in STK |- *.
      apply (stk_keepA m m1 _ _ STK). intros a Ha. apply KST. lia.
    - unfold push_fkA in SZS0 |- *. cbn [ac_sp] in SZS0 |- *. unfold stk_shz0, shz0, u8ro in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact SZS0|].
      intros i Hi. rewrite repeat_length in Hi. refine (proj1 (KSH _ _)).
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A)) by lia.
      rewrite nshz_val in Hi' by (unfold ARM_STACK_A; lia). rewrite !shadow_of_div. unfold ARM_STACK_A in *.
      clear - Hi' A32 LOS ALO AL. Z.div_mod_to_equations. lia.
    - unfold push_fkA in SW0 |- *. cbn [ac_sp] in SW0 |- *. unfold stk_shw, shw in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.wr_at_keepA; [exact SW0|].
      intros x Hx. apply KSH. rewrite nshz_val in Hx by (unfold ARM_STACK_A; lia). rewrite !shadow_of_div in Hx.
      rewrite !shadow_of_div. unfold ARM_STACK_A in *. clear - Hx A32 LOS ALO AL. Z.div_mod_to_equations. lia.
    - exact HA1.
    - exact PEN1.
  Qed.

  Lemma presFA_exitA : forall F RNG st LA LBL (m m1 : mem) F' FL,
    actx_okA F -> AHEAPa (ac_L F) RNG st (LBa (push_fkA F (FKBa 4 F')) LA LBL) m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk F' (F' + 1024) -> F' mod 64 = 0 ->
    munch [(F', F' + 8); (shadow_of F', shadow_of F' + 128); (FL, FL + 1)] m m1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FL (FL + 1) ->
    (forall b, In b (LBa F LA LBL) ->
       ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= FL
          < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)) ->
    presFA AI F (fun _ => False) m m1.
  Proof.
    intros F RNG st LA LBL m m1 F' FL AOK HP FBK F64 MU FLR FLB.
    fold (LBa (push_fkA F (FKBa 4 F')) LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    assert (INF' : In (FKBa 4 F') (LBa (push_fkA F (FKBa 4 F')) LA LBL)).
    { unfold LBa, push_fkA. cbn [ac_lb ac_fk]. apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INF') as (FB0 & _ & FBB).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FB0, FBB.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 4) with 1024 in FBB.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FK1 & FK2).
    unfold push_fkA in FK1, FK2. cbn [ac_L] in FK1, FK2.
    assert (ND : ~ In (FKBa 4 F') (ac_fk F)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as N.
      unfold LBa, push_fkA in N. cbn [ac_lb ac_fk] in N. apply NoDup_app_remove_l in N.
      apply NoDup_cons_iff in N. destruct N as [NI _]. exact NI. }
    assert (DJ : forall b, In b (LBa F LA LBL) -> b <> FKBa 4 F' ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b <= F'
                 \/ F' + 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b).
    { intros b Hb NE.
      assert (Hb2 : In b (LBa (push_fkA F (FKBa 4 F')) LA LBL)).
      { unfold LBa, push_fkA in Hb |- *. cbn [ac_lb ac_fk]. apply in_app_or in Hb. apply in_or_app.
        destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb]. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Hb2 INF' NE) as D.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in D.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 4) with 1024 in D. exact D. }
    pose proof (shadow_band F' ltac:(lia) ltac:(lia)) as (SB1 & SB2). rewrite shadow_of_div in SB1, SB2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in SB2.
    assert (SB3 : F' / 8 + SHB + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO) by (unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO; Z.div_mod_to_equations; lia). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in SB3.
    assert (FLK : FL < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO <= FL)
      by (abnums; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in *; lia). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in FLK.
    assert (F'K : F' + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO <= F') by (abnums; lia). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in F'K.
    assert (FLA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= FL < ATOP) by (abnums; lia).
    intros a Ha C.
    assert (OW : outside [(F', F' + 8); (shadow_of F', shadow_of F' + 128); (FL, FL + 1)] a).
    { cbn [outside]. rewrite !shadow_of_div. unfold aclientA in C.
      destruct C as [[C _]|[(b & Hb & C)|[(b & Hb & C & _)|[(C & _)|(a' & [C|(b & Hb & C)] & _ & ->)]]]].
      - unfold SHB in *. repeat split; lia.
      - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in C. cbn [fst snd] in C.
        assert (Hb' : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
        pose proof (DJ _ Hb' ltac:(discriminate)) as D. cbn in D.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP
                      (In_LBa_l (push_fkA F (FKBa 4 F')) LA LBL (p, A, k) (in_or_app _ _ _ (or_introl Hb))))
          as (_ & (ABK & _) & _).
        pose proof (FLB _ Hb') as NFL. cbn in NFL.
        abnums. unfold SHB in *. repeat split; lia.
      - assert (NE : b <> FKBa 4 F') by (intros ->; exact (ND Hb)).
        pose proof (DJ _ (In_LBa_fk _ _ _ _ Hb) NE) as D. pose proof (FKA _ Hb) as BK. pose proof (FLB _ (In_LBa_fk _ _ _ _ Hb)) as NFL.
        abnums. unfold SHB in *. repeat split; lia.
      - destruct C as (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        abnums. unfold SHB in *. repeat split; lia.
      - rewrite shadow_of_div. unfold SHB in *. clear - C SB3 LOS ALO AL AH F'K FLK FBB. abnums.
        repeat split; Z.div_mod_to_equations; lia.
      - assert (NE : b <> FKBa 4 F') by (intros ->; exact (ND Hb)).
        pose proof (DJ _ (In_LBa_fk _ _ _ _ Hb) NE) as D. pose proof (FKA _ Hb) as BK.
        assert (AR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= a' /\ a' + 1 <= ATOP) by (abnums; lia).
        assert (DA : a' < F' \/ F' + 1024 <= a') by lia.
        rewrite shadow_of_div. unfold SHB in *. clear - AR DA F64 F'K FLK AH AL. abnums. Z.div_mod_to_equations.
        repeat split; lia. }
    assert (E : m1 (Mem.wa a) = m (Mem.wa a)) by (apply MU; rewrite Mem.wa_unsigned by lia; exact OW).
    split; [exact E| intros W; unfold wview in *; rewrite E; exact W].
  Qed.
End ArmFrameSA.
