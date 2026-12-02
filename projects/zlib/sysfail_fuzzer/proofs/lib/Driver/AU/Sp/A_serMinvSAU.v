(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ArmKeepKitSAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmFrameSAU.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation FKBa c F' := (ABase.mkABlock (ABase.ABFake c) F' (AFake_iface.fk_fsize c)).
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).

Section MinvKeepSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (AMalloc_iface.aci AI).
  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS).

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  #[local] Ltac csz Hx := match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
    let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in Hx end.
  #[local] Ltac imgk KIMG := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; csz Hx; apply KIMG;
    match type of Hx with ?A <= _ < ?A + ?n =>
      let B1 := fresh "B" in let B2 := fresh "B" in
      assert (B1 : 0 <= A) by (let X := fresh "X" in intro X; vm_compute in X; discriminate X);
      assert (B2 : A + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by (let X := fresh "X" in intro X; vm_compute in X; discriminate X);
      lia end.

  Definition keepSA (F : actxA) (LA LBL : list ablk3) (x : Z) : Prop :=
    x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
    \/ (ac_ab F <= x < 2^47)
    \/ in_ablk3 (ac_lb F ++ LA ++ LBL) x
    \/ (ac_fr F <= x < ac_fr F + 1024)
    \/ (exists a', ((0 <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) \/ ac_fr F <= a' < ac_fr F + 1024)
                   /\ x = shadow_of a').

  Lemma minv_keepSA : forall F F2 RNG (d : DS) s m c LA LBL errv (m1 : mem),
    fk_onlyA F F2 -> actx_siteA F ->
    MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    (forall x, 0 <= x < 2^64 -> keepSA F LA LBL x -> rawkeepA m m1 x) ->
    mem_inv psegsAUS m1 -> stk psegsAUS m1 (ac_lo F) (ac_sp F) ->
    stk_shz0 psegsAUS m1 (ac_sp F) ARM_STACK_A -> stk_shw psegsAUS m1 (ac_sp F) ARM_STACK_A ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F2 LA LBL) m1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m1 ->
    MemInvAo librep hp AI F2 RNG d s m1 c LA LBL errv.
  Proof.
    intros F F2 RNG d s m c LA LBL errv m1 FO AOK MO KR MI1 ST1 SZ1 SW1 HA1 PEN1.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SB & GZ).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_1024; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
    assert (INFL : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFL) as (VB0 & _ & VBB).
    cbn in VB0, VBB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in VB0.
    pose proof (vhullA_in_frame1 (ac_fr F) 1024 FR32 ltac:(lia) ltac:(lia)) as (HL1 & HL64 & HH64 & HLH & HH1).

    assert (KE : forall x, 0 <= x < 2^64 -> keepSA F LA LBL x -> rd_keep m m1 x).
    { intros x Hx K. destruct (KR x Hx K) as [E W].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; [exact E| exact W]. }
    assert (KIMG : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI -> rd_keep m m1 x).
    { intros x Hx. apply KE; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Hx; lia| left; lia]. }
    assert (KS : forall x, ac_ab F <= x < 2^47 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia|]. right; left. lia. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> rd_keep m m1 x).
    { intros iv x IN Hx.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
      apply KE; [lia|]. left. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI. lia. }
    assert (BBd : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> 0 <= x < 2^64).
    { intros [[p A] k] x Hb Hx.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb))
        as (B0 & _ & BB).
      cbn in B0, BB. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m1 x).
    { intros b x Hb Hx. apply KE; [exact (BBd b x Hb Hx)|]. right; right; left. exists b. split; [exact Hb| exact Hx]. }
    assert (KV : forall x, ac_fr F <= x < ac_fr F + 1024 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia|]. right; right; right; left. exact Hx. }
    assert (KVS : forall a', ac_fr F <= a' < ac_fr F + 1024 -> rd_keep m m1 (shadow_of a')).
    { intros a' Ha'. apply KE.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right; right. exists a'. split; [right; exact Ha'| reflexivity]. }

    assert (V1 : VAT psegsAUS m1 (V_A F) c).
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact V|].
      intros x Hx. rewrite vcells_size in Hx. unfold VSIZE, V_A, SAU_V_OFF in *. apply KV. lia. }
    assert (SZV1 : shz0 psegsAUS m1 (V_A F) SAU_V_SIZE).
    { unfold shz0, u8ro, V_A, SAU_V_OFF, SAU_V_SIZE in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact SZV|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (ac_fr F + 32) 648)) by lia. rewrite nshz_val in Hi' by lia.
      assert (EA : shadow_of (ac_fr F + 32) + Z.of_nat i = shadow_of (ac_fr F + 32 + 8 * Z.of_nat i)).
      { unfold shadow_of. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shr3_add by (Z.div_mod_to_equations; lia). ring. }
      rewrite EA. refine (proj1 (KVS (ac_fr F + 32 + 8 * Z.of_nat i) _)). Z.div_mod_to_equations. lia. }
    assert (VH1 : vhull_okA RNG m1 (V_A F)).
    { unfold V_A in *. destruct VH as (VHW & VHR). split; [| exact VHR].
      unfold shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte (vhullA_lo (ac_fr F + SAU_V_OFF)) (vhullA_hi (ac_fr F + SAU_V_OFF)) x ltac:(lia) HL64 HH64 HLH Hx)
        as (RA & EX).
      rewrite <- EX. apply KVS. lia. }
    assert (GS1 : glob_shzSAU m1).
    { apply (GS_FRAME m m1 GS). intros a Ha. pose proof Ha as (iv & IN & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      apply KR.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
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
        assert (BD : A_DSLC_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X). lia.
      - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr.
          - apply in_or_app; right; apply in_or_app; right; exact Hb.
          - apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA; exact Hb. }
        destruct HB as ([[p A] k] & Hb & Hr). unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
        assert (IN2 : In (to_ablock (p, A, k)) (LBa F2 LA LBL)).
        { unfold LBa. destruct FO as (_ & _ & _ & E4 & _). rewrite E4. apply in_or_app. left. apply in_map. exact Hb. }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HA1
                    IN2 Hr) as [E W].
        split; [exact E| intros _; exact W]. }
    assert (TB : forall A0 bs, bytes_at psegsAUS m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegsAUS m1 A0 bs).
    { intros A0 bs H B1 B2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KB (ac_buf F) (A0 + Z.of_nat i) (in_or_app _ _ _ (or_introl INB)) ltac:(lia))). }

    destruct FO as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
    assert (EV : V_A F2 = V_A F) by (unfold V_A; rewrite E2; reflexivity).
    assert (HA2 : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F2) m1)
      by (unfold LBa in HA1; rewrite E4 in HA1; exact HA1).
    unfold MemInvAo. rewrite EV, E1, E3, E4, E5, E6, E7, E8, E9.
    split; [exact V1|]. split; [exact REL|]. split; [exact WF|].
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.arena_chain_keepA; [| exact CH]. intros bq A0 cs Hb B1 B2 RC.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (KB bq x); [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
    split.
    { pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                         & S1 & S2 & S3 & S4 & J1 & J2 & J3).
      assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                    In b (ac_lb F ++ LA ++ LBL)).
      { intros bq Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right; exact Hb. }
      assert (KG : forall A0 cs, rw_cells psegsAUS m A0 cs -> A_DSLC_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI ->
                   rw_cells psegsAUS m1 A0 cs).
      { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
        intros x Hx. apply KIMG. assert (BL : 0 <= A_DSLC_LO) by (intro X; vm_compute in X; discriminate X).
        assert (BD : A_DSLC_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X). lia. }
      unfold A_DSLC_LO, A_DSLC_HI in KG.
      assert (Q1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
      assert (Q2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
      assert (Q3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
      unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split; [apply KG; [exact S1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact S3| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S4| cbn; lia| cbn; lia]|].
      split.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.cb_keepA m m1); [exact J1|]. intros x Hx. rewrite Q1 in Hx.
        apply (KB (p1, A1, 8208) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      split.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.cb_keepA m m1); [exact J2|]. intros x Hx. rewrite Q2 in Hx.
        apply (KB (p2, A2, 16400) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.cb_keepA m m1); [exact J3|]. intros x Hx. rewrite Q3 in Hx.
        apply (KB (p3, A3, 32784) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. } }
    split; [exact HA2|].
    split; [exact LR1|].
    split.
    { destruct AEF as (A1 & A2 & A3 & rest & LRr & A4).
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A1| imgk KIMG]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A2| imgk KIMG]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A3| imgk KIMG]|].
      exists rest. split; [exact LRr|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A4|].

      imgk KIMG. }
    split.
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2' & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
      { imgk KIMG. }
      split; [exact F2'|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
      { imgk KIMG. }
      split; [exact F4|]. split; [exact F5| exact F6]. }
    split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|]. imgk KIMG. }
    split.
    { destruct SPC as [P1 P2]. split.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact P1|]. intros x Hx. csz Hx. apply KIMG.
        assert (B1 : 0 <= A_GOT_STDOUT) by (intro X; vm_compute in X; discriminate X).
        assert (B2 : A_GOT_STDOUT + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X). lia.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact P2|]. intros x Hx. csz Hx. apply KIMG.
        assert (B1 : 0 <= A_STDOUT_CONST) by (intro X; vm_compute in X; discriminate X).
        assert (B2 : A_STDOUT_CONST + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X). lia. }
    split; [exact MI1|]. split; [exact ST1|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        imgk KIMG.
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA1 RT)|].
    split; [exact SZ1|]. split; [exact SW1|]. split; [exact SZV1|]. split; [exact GS1|]. split; [exact VH1|].
    split; [split; [exact PEN1| exact (proj2 PEN)]|].
    split; [exact ERRV|].
    split; [exact (sys_cells_keepSAU m m1 _ SYS KIMG)|].
    split; [exact (sbufs_cellsA_keepSAU m m1 SB KIMG)| exact GZ].
  Qed.
End MinvKeepSA.
