(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hgetAW.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA ArmReadLemA LawsGlueA A_hsiteSA A_hgetA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import hgetN_siteSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

 
 
 
Lemma hscan_hget_scanAN : forall (hp : option zobj -> Z -> Prop) k i b kind (dh : list (handle zobj)) mh,
  hs_rel hp dh mh -> length dh = 16%nat -> 0 <= b < 256 -> 0 <= i ->
  match hscan Lz k (Z.to_N i) (Z.to_N b mod 16)%N kind dh with
  | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_scan mh (b + i) k kind = None
  | Some s => (s < 16)%N
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_scan mh (b + i) k kind = Some (nth (N.to_nat s) mh hzero)
              /\ h_kind (nthN s dh h_empty) = kind
  end.
Proof.
  intros hp. induction k as [|k IH]; intros i b kind dh mh R L B I0;
    cbn [hscan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_scan]; [reflexivity|].
  change (DSL_HANDLES Lz) with 16%N.
  assert (ES : ((Z.to_N b mod 16 + Z.to_N i) mod 16)%N = Z.to_N ((b + i) mod 16)).
  { pose proof (Z.mod_pos_bound b 16 ltac:(lia)). pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)).
    apply N2Z.inj. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, !Z2N.id by lia. change (Z.of_N 16) with 16.
    rewrite Z.add_mod_idemp_l by lia. reflexivity. }
  rewrite ES.
  pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)) as MB.
  pose proof (hs_rel_length hp dh mh R) as LM.
  set (j := Z.to_nat ((b + i) mod 16)).
  assert (JL : (j < 16)%nat) by (unfold j; lia).
  assert (JN : N.to_nat (Z.to_N ((b + i) mod 16)) = j) by (unfold j; lia).
  rewrite (nth_error_nth' mh hzero) by (rewrite <- LM, L; exact JL).
  pose proof (hs_rel_nth hp dh mh j h_empty hzero R ltac:(rewrite L; exact JL)) as HR.
  rewrite nthN_nth, JN.
  destruct (nth j mh hzero) as [[k0 p0] n0] eqn:EJ. cbn in HR. destruct HR as (HK & _ & _ & _).
  rewrite <- HK.
  destruct (Z.eqb_spec k0 kind) as [E|NE].
  - cbv iota. split; [lia|]. split.
    + rewrite JN, EJ. reflexivity.
    + rewrite nthN_nth, JN, <- HK. exact E.
  - replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia. replace (b + i + 1) with (b + (i + 1)) by lia.
    apply IH; [exact R| exact L| exact B| lia].
Qed.

Lemma pws_nthN_hppAN : forall c (s : N), (N.to_nat s < length (mv_h c))%nat ->
  nthN s (pws c) 0 = snd (fst (nth (N.to_nat s) (mv_h c) hzero)).
Proof.
  intros c s HL. rewrite nthN_nth. unfold pws.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) hzero (N.to_nat s)).
  apply nth_indep. rewrite length_map. exact HL.
Qed.

Lemma u8_pairAN : forall d : DS,
  (if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)))
  = ((if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)), sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)).
Proof.
  intros d. destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia;
    first [reflexivity | (destruct d; reflexivity)].
Qed.

Lemma sd_pc_keepsAN : forall (d : DS) x,
  d_arena (sd_pc d x) = d_arena d /\ d_h (sd_pc d x) = d_h d /\ d_t (sd_pc d x) = d_t d /\ d_blocks (sd_pc d x) = d_blocks d
  /\ d_prog (sd_pc d x) = d_prog d /\ d_cfg (sd_pc d x) = d_cfg d /\ d_sched32 (sd_pc d x) = d_sched32 d
  /\ d_alloc_n (sd_pc d x) = d_alloc_n d /\ d_steps (sd_pc d x) = d_steps d.
Proof. intros d x. destruct d. repeat split; reflexivity. Qed.
Lemma set_pc_keepsAN : forall c x, mv_arena (set_pc c x) = mv_arena c /\ mv_h (set_pc c x) = mv_h c.
Proof. intros c x. destruct c. split; reflexivity. Qed.
Lemma vm_rel_sd_pcAN : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pcAN : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.

 
Lemma shz_shz0_cellA : forall segs m P, 0 <= P -> P mod 8 = 0 -> shz segs m P 8 -> shz0 segs m P 8.
Proof.
  intros segs m P HP HM (r & LAST & H).
  assert (R0 : r = 0).
  { destruct LAST as [R0|(R1 & R2)]; [exact R0|].
    exfalso. assert (E7 : (P + 8 - 1) mod 8 = 7) by (clear - HM HP; Z.div_mod_to_equations; lia). lia. }
  subst r. unfold shz0. rewrite <- (shz_bytes_zero P 8 HP ltac:(lia)). exact H.
Qed.

Section HgetNPfSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis LR_KINDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueA.LR_KINDS_lawA librep hp.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.

  Theorem hgetN_siteSA_proof : hgetN_siteSA_stmt librep hp AI.
  Proof.
    unfold hgetN_siteSA_stmt.
    intros F RNG d s m c kind sp sA sold x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK FP MO LP KIN SPL SPH CELL.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & M_ERRV & M_SYS & M_SBUF & M_GZ).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & ATR).
    pose proof FP as (RSTK & RSTKS & RIMG & RIMGS & RFK & RVV & RVS & RFR & RFRS).
    pose proof RT as (SHB0 & UAR0 & UGOT & _ & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                       & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof CELL as (CRW & CA8 & CELLW & CSZ & CRNG & CRSH).
    pose proof (vw_cur _ WF) as WCUR. pose proof (vw_prog _ WF) as WP. pose proof (vw_h_len _ WF) as WHL.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in LOS, SPL. unfold HGETN_DEPTH_SA in SPL. unfold SAU_DS_FRAME in SPH.
    assert (KR : 0 <= kind < 2^31).
    { clear - KIN. cbn [In] in KIN.
      destruct KIN as [X|[X|[X|[X|[X|[X|[]]]]]]]; subst kind; vm_compute; split; congruence. }
    assert (PC0 : 0 <= d_pc d) by (clear - WCUR; lia).
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
     
    assert (WFC : vmc_wf c).
    { assert (AR : 0 <= mv_arena c < 2^64).
      { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
        destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
        destruct CH as (_ & _ & -> & A0P & _ & _).
        assert (INA : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap b') A0 sz)
                         (LBa F ((b', A0, sz) :: LA') LBL)).
        { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB).
        cbn in BS, BB. lia. }
      assert (SL : length (mv_scratch c) = 64%nat)
        by exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadLemA.VAT_lengthsA _ _ _ V)).
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP HbL) as (BK & B1 & B2).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadLemA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try exact AR; try exact SL; unfold Prelim.zlength in *; lia. }
     
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VK0.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VK0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ VK0) as (VL1 & VL2 & VL3 & VL4).
    unfold SAU_V_OFF, SAU_V_SIZE in VSZ.
    assert (VOFF : V_A F = ac_fr F + 32) by reflexivity.
    assert (VLO : V_A F + 648 <= ac_lo F) by (clear - VOFF VSZ VL3 ALO; lia).
    assert (V0 : 0 < V_A F) by (clear - VOFF VL2; lia).
    assert (VHI : V_A F + 648 + 8 <= 2^47) by (clear - VOFF VSZ VL4; lia).
     
    pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK (ac_buf F) HbL) as VBUF.
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb)
                       (LBa F LA LBL)).
      { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG & ASH).
    rewrite EAb in IB1, IB3, VBUF. rewrite Enb in IB3, VBUF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
    unfold SAU_V_SIZE in VBUF.
    unfold Prelim.zlength in LP, IB2, IB3, E2, WCUR.
    assert (LO64 : ac_lo F + 64 <= sp) by (clear - SPL LOS; lia).
    assert (HL1 : ac_lo F + 4096 <= sp - 64) by (clear - SPL LOS; lia).
    assert (FRH : HIGHMEM_LO <= sp - 64) by (unfold HIGHMEM_LO; clear - HL1 ALO AL; lia).
     
    assert (CFACTS : sA + 8 <= ac_sp F /\ AddrAUS.img_hi <= sA /\ amem_rng sA 8 /\ (sA + 8 <= V_A F \/ V_A F + 648 <= sA)
                     /\ (sA + 8 <= sp - 64 \/ sp <= sA)
                     /\ (forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= sA \/ sA + 8 <= ab3_addr b)).
    { destruct CELLW as [(FB & FBI & FB32 & FBNE & FL1 & FL2)|(S1 & S2)].
      - pose proof (FKA _ FBI) as FKF. unfold ds_fkblkA in FKF.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in FKF.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ FKF) as (FB1 & FB2 & FB3 & FB4).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FB1.
        unfold SAU_DS_LOC, SAU_DS_FKN in FL1, FL2.
        assert (NEV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cf)
                        (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf) <> ds_fkblkA FB).
        { unfold ds_fkblkA. intros E. apply FBNE.
          change FB with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_DS_FKC) FB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC))).
          rewrite <- E. reflexivity. }
        pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF) (In_LBa_fk _ _ _ _ FBI) NEV) as DV.
        unfold ds_fkblkA in DV. cbn in DV.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in DV.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
        split; [clear - FB3 FL1 FL2 ALO LOS; lia|].
        split; [clear - FB1 FL1 FL2; lia|].
        split; [unfold amem_rng, SHB, HIGHMEM_LO; clear - FKF FL1 FL2 AH; lia|].
        split; [clear - DV VOFF VSZ FL1 FL2; lia|].
        split; [left; clear - FB3 FL1 FL2 ALO LO64; lia|].
        intros b Hb.
        assert (NE : to_ablock b <> ds_fkblkA FB) by (unfold ds_fkblkA; destruct b as [[p A] n]; discriminate).
        pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ FBI) NE) as D.
        destruct b as [[p A] n]. unfold ab3_addr, ab3_size, ds_fkblkA in *. cbn in D |- *.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in D.
        clear - D FL1 FL2. lia.
      - split; [exact S2|].
        split; [clear - VIM VLO LO64 S1; lia|].
        split; [unfold amem_rng; right; split; [clear - FRH S1; lia| clear - S2 SPAB AB47; lia]|].
        split; [right; clear - VLO LO64 S1; lia|].
        split; [right; exact S1|].
        intros b Hb. pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP Hb) as (_ & _ & BR).
        left. clear - BR ALO LO64 S1. lia. }
    destruct CFACTS as (CSP & CIM & CAM & CVS & CFR & CB).
    assert (SA0 : 0 <= sA) by (clear - CIM; lia).
    assert (SZO0 : shz0 psegsAUS m sA 8) by exact (shz_shz0_cellA psegsAUS m sA SA0 CA8 CSZ).
     
    set (pl := to_bytes (d_prog d)).
    assert (U8RO : u8ro psegsAUS m (mv_prog c) pl) by (unfold u8ro, pl; rewrite E1; exact PAY).
    assert (PLL : Z.of_nat (length pl) = mv_prog_len c) by (unfold pl; rewrite E2; unfold to_bytes; rewrite length_map; reflexivity).
    assert (U8P : u8_pre (V_A F) c pl).
    { unfold u8_pre. rewrite PLL, E1, E2, E3, E5. unfold VSIZE.
      split; [exact WFC|].
      split; [rewrite VOFF; clear - FR32; Z.div_mod_to_equations; lia|].
      split; [exact V0|].
      split; [clear - VHI; lia|].
      split; [reflexivity|].
      split; [clear - WCUR; lia|].
      split; [clear - WCUR; lia|].
      split; [clear - ABK IB1 IB2; lia|].
      clear - VBUF IB1 IB2 IB3; lia. }
    assert (ALO' : ATOP <= ac_lo F) by (clear - ALO; lia).
    assert (SEPV : sp <= V_A F \/ V_A F + VSIZE <= sp - 64) by (right; unfold VSIZE; clear - VLO LO64; lia).
    assert (SEPP : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; clear - IB3 ATP ALO; lia).
    assert (PLP : 0 < mv_prog_len c) by (rewrite E2; exact LP).
    assert (CV : sA + 8 <= V_A F \/ V_A F + VSIZE <= sA) by (unfold VSIZE; exact CVS).
    assert (CP : sA + 8 <= mv_prog c \/ mv_prog c + mv_prog_len c <= sA).
    { rewrite E1, E2. pose proof (CB (ac_buf F) HbL) as CBB. rewrite EAb, Enb in CBB. clear - CBB IB1 IB2 IB3. lia. }
    assert (SZP : shz psegsAUS m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any psegsAUS m Ab nb);
        [exact ASH| clear - ABK; lia| clear - ATP AH; lia| clear - AL16; Z.div_mod_to_equations; lia| clear - IB1 IB2; lia
        | clear - IB3; lia| clear - LP; lia]. }
    assert (AMP : amem_rng (mv_prog c) (mv_prog_len c)).
    { unfold amem_rng, SHB, HIGHMEM_LO. rewrite E1, E2. clear - ABK IB1 IB2 IB3 AH. lia. }
    assert (RSP : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)).
    { eapply ExecF.rng_sub'; [exact RSTK| clear - STOP SPH LO64; lia]. }
    assert (RPP : ExecF.rng RNG (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia]. }
    assert (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by (clear - ABK IB1 IB2 IB3 LP; lia).
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - ABK IB1 IB2 IB3 LP AL16. Z.div_mod_to_equations. lia. }
    destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK ltac:(clear - LO64 SPH; lia)) as [STL STH].
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run RNG _
             (fun d0 : DS =>
                let p := (if d_fe d0 <=? d_pc d0 then (0, d0) else (znth (d_prog d0) (d_pc d0), sd_pc d0 (d_pc d0 + 1))) in
                match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N (fst p) mod 16)%N kind (d_h (snd p)) with
                | None => (None, snd p)
                | Some slot => (Some (slot, nthN slot (d_h (snd p)) h_empty), snd p)
                end)).
    { intros s0. reflexivity. }
    cbv beta zeta.
    rewrite (u8_pairAN d). cbn [fst snd].
    set (b0 := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
    set (pc' := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d).
    pose proof (sd_pc_keepsAN d pc') as (DKA & DKH & DKT & DKB & DKP & DKC & DKS32 & DKAN & DKST).
    rewrite DKH.
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe d <=? d_pc d); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    assert (U8V : u8_val c pl = b0).
    { unfold u8_val, b0, pl. rewrite E3, E5.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); destruct (Z.leb_spec (d_fe d) (d_pc d)); try lia; try reflexivity.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.zbyte_at_to_bytesA; [exact WP| exact PC0]. }
    assert (U8PC : u8_pc c = pc') by (unfold u8_pc, pc'; rewrite E3, E5; reflexivity).
    assert (BRG : match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N kind (d_h d) with
                  | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_scan (mv_h c) b0 16 kind = None
                  | Some s0 => (s0 < 16)%N
                               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_scan (mv_h c) b0 16 kind
                                  = Some (nth (N.to_nat s0) (mv_h c) hzero)
                               /\ h_kind (nthN s0 (d_h d) h_empty) = kind
                  end).
    { change (N.to_nat (DSL_HANDLES Lz)) with 16%nat. change 0%N with (Z.to_N 0).
      pose proof (hscan_hget_scanAN hp 16 0 b0 kind (d_h d) (mv_h c) HSR WHL B0R ltac:(lia)) as X.
      rewrite Z.add_0_r in X. exact X. }
     
    eapply ExecF.evtF_mono.
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hgetAW.dsl_hget_specA RNG sp (V_A F) sA sold c pl kind (ac_lo F) m FR fc
               x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
               V U8RO MI U8P KR CRW CA8 CV CFR CP STL LO64 ALO' SEPV SEPP PLP SHB0 SZV SZP SZO0 VR AMP CAM VIM CIM
               RSP RIMG RVV RVS RPP RPS CRNG CRSH). }
    intros ms' (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & -> & MU & WM & MI' & V' & PB' & STK' & OC' & SHB' & SZV'
                & SZP' & SZO').
    cbv beta.
    rewrite U8PC in V'.
     
    assert (STH' : stk psegsAUS m' sp (ac_sp F)).
    { pose proof CSP as S2. destruct CFR as [CFL|S1].
      - eapply (stk_transport_disjoint psegsAUS); [exact STH| exact MU| exact WM|].
        cbn [disjoint_from]. clear - VLO LO64 SPH CFL. split; [lia| split; [lia| split; [lia| exact I]]].
      - destruct (stk_split psegsAUS m sp sA (ac_sp F) STH ltac:(clear - S1 S2; lia)) as [T1 T2].
        destruct (stk_split psegsAUS m sA (sA + 8) (ac_sp F) T2 ltac:(clear - S2; lia)) as [_ T3].
        assert (T1' : stk psegsAUS m' sp sA).
        { eapply (stk_transport_disjoint psegsAUS); [exact T1| exact MU| exact WM|].
          cbn [disjoint_from]. clear - VLO LO64 S1. split; [lia| split; [lia| split; [lia| exact I]]]. }
        assert (T3' : stk psegsAUS m' (sA + 8) (ac_sp F)).
        { eapply (stk_transport_disjoint psegsAUS); [exact T3| exact MU| exact WM|].
          cbn [disjoint_from]. clear - VLO LO64 S1. split; [lia| split; [lia| split; [lia| exact I]]]. }
        assert (T2' : stk psegsAUS m' sA (sA + 8)).
        { pose proof (stk_of_rw_cells psegsAUS m' sA _ OC') as X. cbn [cells_size csize] in X.
          replace (sA + 8) with (sA + Z.of_nat 8) by lia. exact X. }
        apply (stk_merge psegsAUS m' sp sA (ac_sp F) T1'); [| clear - S1 S2; lia].
        apply (stk_merge psegsAUS m' sA (sA + 8) (ac_sp F) T2' T3'). clear - S2; lia. }
    assert (ST' : stk psegsAUS m' (ac_lo F) (ac_sp F))
      by exact (stk_merge psegsAUS m' (ac_lo F) sp (ac_sp F) STK' STH' ltac:(clear - LO64 SPH; lia)).
     
    assert (HA : win_amem [(V_A F + 16, V_A F + 24); (sA, sA + 8); (sp - 64, sp)]).
    { unfold win_amem. apply Forall_cons; [cbn [fst snd]; clear - VR; unfold amem_rng, SAU_V_SIZE in *; lia|].
      apply Forall_cons; [cbn [fst snd]; clear - CAM; unfold amem_rng in *; lia|].
      apply Forall_cons; [cbn [fst snd]; clear - FRH SPH SPAB AB47; unfold amem_rng; lia|]. apply Forall_nil. }
    assert (DJI : forall a n, a + n <= AddrAUS.img_hi -> disjoint_from [(V_A F + 16, V_A F + 24); (sA, sA + 8); (sp - 64, sp)] a n).
    { intros a n H1. cbn [disjoint_from]. clear - H1 VIM CIM VLO LO64. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (DJB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                  disjoint_from [(V_A F + 16, V_A F + 24); (sA, sA + 8); (sp - 64, sp)] (ab3_addr b) (ab3_size b)).
    { intros b HbL'. pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL') as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL') as (_ & _ & BR).
      pose proof (CB b HbL') as CBb. unfold SAU_V_SIZE in VB.
      cbn [disjoint_from]. clear - VB BR CBb ALO LO64. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply ASpPresSAU.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; apply Z.leb_le; vm_compute; reflexivity. }
    assert (SZS0' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZS0| exact MU| exact HA| | |];
        unfold ARM_STACK_A; clear - LOS ALO AL SPAB AB47; lia. }
    assert (SCR' : scratch_okA m' (sd_pc d pc') LA).
    { eapply scratch_okA_munchD; [exact SCR| exact DKT| exact MU| apply DJI; apply Z.leb_le; vm_compute; reflexivity ..|].
      intros b Hb. apply DJB. apply in_or_app; right; apply in_or_app; left; exact Hb. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t (sd_pc d pc')))).
    { rewrite DKT. eapply sys_cells_imgSAU; [exact M_SYS| exact MU|]. apply DJI. lia. }
    assert (SB' : sbufs_cellsA m').
    { eapply sbufs_cellsA_img; [exact M_SBUF| exact MU|]. apply DJI. lia. }
    assert (GZ' : forall i g, (i < 16)%N -> h_p (nthN i (d_h (sd_pc d pc')) h_empty) = Some (ZO_gz g) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps (sd_pc d pc')) g).
    { intros i g Hi Hg. rewrite DKH in Hg. rewrite DKST. exact (M_GZ i g Hi Hg). }
    pose proof (set_pc_keepsAN c pc') as (CKA & CKH).
    pose proof (vm_rel_sd_pcAN hp (ac_pay F) (ac_cfg F) d c pc' REL) as REL'.
    assert (PCB : d_op_off d <= pc' <= d_fe d).
    { unfold pc'. clear - WCUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    pose proof (vm_wf_sd_pcAN d pc' WF PCB) as WF'.
    assert (SI : scr_ivsA LA []) by (intros iv []).
     
    assert (MINV : MemInvAc librep hp AI F RNG (sd_pc d pc') s m' (set_pc c pc')).
    { destruct CELLW as [(FB & FBI & FB32 & FBNE & FL1 & FL2)|(S1 & S2)].
      - assert (WAL : warmLA F FB [(V_A F + 16, V_A F + 24); (sA, sA + 8); (sp - 64, sp)] []).
        { apply warmLA_cons_V; [clear - VOFF; lia| unfold SAU_V_SIZE; clear - VOFF; lia|].
          apply warmLA_cons_loc; [exact FL1| exact FL2|].
          apply warmLA_cons_stk; [exact HL1| clear - SPH; lia|]. apply warmLA_nil. }
        exact (minvc_close_armLA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d (sd_pc d pc') s s m m' _ [] c
                 (set_pc c pc') LA LBL errv MO AOK FBI FB32 FBNE MU WM WAL SI MI' ST' SO' eq_refl SZS0' SCR' V' REL' WF' CKA CKH
                 DKA DKH DKT DKB DKP DKC DKS32 DKAN SYS' SB' GZ').
      - assert (WA : warmA F [(V_A F + 16, V_A F + 24); (sA, sA + 8); (sp - 64, sp)] []).
        { apply warmA_cons_V; [clear - VOFF; lia| unfold SAU_V_SIZE; clear - VOFF; lia|].
          apply warmA_cons_stk; [clear - HL1 S1; lia| exact S2|].
          apply warmA_cons_stk; [exact HL1| clear - SPH; lia|]. apply warmA_nil. }
        exact (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d (sd_pc d pc') s s m m' _ [] c
                 (set_pc c pc') LA LBL errv MO AOK MU WM WA SI MI' ST' SO' eq_refl SZS0' SCR' V' REL' WF' CKA CKH DKA DKH DKT DKB
                 DKP DKC DKS32 DKAN SYS' SB' GZ'). }
     
    assert (PRES : presFA AI F (fun a => winVA F a \/ sA <= a < sA + 8) m m').
    { intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
      unfold aclientA, winVA in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NV)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - cbn [outside]. clear - H1 VLO LOS CSP SPH. repeat split; try exact I; lia.
      - assert (HbL' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
        pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL') as VB.
        pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL') as (_ & _ & BR).
        pose proof (CB b HbL') as CBb. unfold SAU_V_SIZE in VB.
        cbn [outside]. clear - Hr VB BR CBb ALO LO64. repeat split; try exact I; lia.
      - pose proof (FKA _ Hb) as FKb.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ FKb) as (_ & _ & FK3 & _).
        unfold SAU_V_SIZE in NV.
        cbn [outside]. clear - Hr NV FK3 ALO LO64. repeat split; try exact I; lia.
      - destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI1.
        cbn [outside]. clear - Hr HI1 VIM CIM VLO LO64. repeat split; try exact I; lia.
      - assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [H1|(b & Hb & Hr)]; [clear - H1 V0 VLO LOS; lia|].
          pose proof (FKA _ Hb) as FKb.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ FKb) as (_ & FK2 & _ & FK4).
          clear - Hr FK2 FK4. lia. }
        pose proof (shadow_band a' A47) as (SB1 & SB2).
        cbn [outside]. clear - SB1 SB2 VR CAM FRH SPH SPAB AB47. unfold amem_rng, SAU_V_SIZE in *.
        repeat split; try exact I; lia. }
     
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    revert BRG.
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N kind (d_h d)) as [slot|] eqn:HS; intros BRG.
    -  
      destruct BRG as (SL & SC & HKE0).
      assert (SLL : (N.to_nat slot < length (mv_h c))%nat)
        by (rewrite <- (hs_rel_length hp (d_h d) (mv_h c) HSR), WHL; clear - SL; lia).
      assert (A0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_p
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_res c pl kind) = nthN slot (pws c) 0).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_res. rewrite U8V, SC.
        rewrite (pws_nthN_hppAN c slot SLL).
        destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n]. reflexivity. }
      unfold hgetN_postSA. cbn [fst snd].
      exists x1, y11, y12, y13, y14, y15, y16, y17, m'.
      rewrite A0.
      pose proof (hs_rel_nth hp (d_h d) (mv_h c) (N.to_nat slot) h_empty hzero HSR ltac:(rewrite WHL; clear - SL; lia)) as HR.
      rewrite (pws_nthN_hppAN c slot SLL).
      destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (HK & HPP & PR & HN).
      assert (NOUT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_n
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_res c pl kind) sold = Z_to_bv 64 n).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_res. rewrite U8V, SC. try rewrite EC. reflexivity. }
      rewrite NOUT in OC'.
      cbn [fst snd].
      set (e := nthN slot (d_h d) h_empty) in *.
      assert (EE : e = nth (N.to_nat slot) (d_h d) h_empty) by (unfold e; apply nthN_nth).
      assert (EIN : In e (d_h d)) by (rewrite EE; apply nth_In; rewrite WHL; clear - SL; lia).
      assert (HPE : h_p e <> None).
      { pose proof (LR_KINDS m d (pws c) LA LBL e LR EIN) as (KD & KI & K0 & KHP & KRW & KZB & KGZ & KFD).
        cbn [In] in KIN. destruct KIN as [X|[X|[X|[X|[X|[X|[]]]]]]]; rewrite <- X in HKE0.
        + destruct (proj1 KRW HKE0) as (bs & ->). discriminate.
        + destruct (proj1 KZB HKE0) as (bs & ->). discriminate.
        + destruct (proj1 KD HKE0) as (z & ds & ->). discriminate.
        + destruct (proj1 KI HKE0) as (z & st & ->). discriminate.
        + destruct (proj1 KGZ HKE0) as (g & ->). discriminate.
        + destruct (proj1 KFD HKE0) as (fd & ->). discriminate. }
      rewrite <- EE in HPP, HN.
      assert (P0 : 0 < p).
      { destruct (h_p e) as [o|] eqn:HPO; [| contradiction]. apply (LR_HP_NZ o p). exact HPP. }
      assert (OUT : rw_cells psegsAUS m' sA [C8 (wz (h_n e))]) by (rewrite <- HN; exact OC').
      split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|].
      split; [exact MINV|].
      split; [clear - PR; lia|].
      split; [split; [exact SL| split; [reflexivity| split; [exact HKE0| split; [exact HPE| split; [exact HPP
              | split; [exact P0| exact OUT]]]]]]|].
      split; [exact MU|]. split; [exact WM|]. exact PRES.
    -  
      assert (A0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_p
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_res c pl kind) = 0)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_res; rewrite U8V, BRG; reflexivity).
      assert (NOUT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_n
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_res c pl kind) sold = sold)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_hget.hget_res; rewrite U8V, BRG; reflexivity).
      rewrite NOUT in OC'.
      unfold hgetN_postSA. cbn [fst snd].
      exists x1, y11, y12, y13, y14, y15, y16, y17, m'.
      rewrite A0.
      split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|].
      split; [exact MINV|].
      split; [clear - A0; lia|].
      split; [exact OC'|].
      split; [exact MU|]. split; [exact WM|]. exact PRES.
  Qed.
End HgetNPfSA.
