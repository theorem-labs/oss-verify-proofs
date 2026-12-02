(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA ArmStmtSAx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA TrampSysStmtSA PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_syscalls Stdio_kit AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit AsanCalleeF6a CalleeF6a Callee6a RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_cstrWA A_take A_zsiteSA A_hsiteSA ArmKitM1SA ArmKit25SA ZGrantKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA A_keepWA ArmKeepKitSA BlkFactsKA A_mnPenvA A_nsiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require CatExec SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_stage H_stageSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require Import CurrentStringSiteA.
#[local] Ltac zdecSA := first [ apply Z.leb_le; vm_compute; reflexivity | apply Z.ltb_lt; vm_compute; reflexivity
                              | (split; zdecSA) | (left; zdecSA) | (right; zdecSA) ].
Lemma prstep_keepsSA : forall (d d1 : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep d d1 ->
  d_steps d1 = d_steps d /\ d_h d1 = d_h d /\ d_t d1 = d_t d.
Proof. intros d d1 (pc & r & -> & _ & _). destruct d; cbn; repeat split; reflexivity. Qed.
Lemma zgrant_stepsSA : forall (d : DS) p t,
  d_steps (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA d p t) = d_steps d.
Proof. intros d p t. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA. destruct d; reflexivity. Qed.
Lemma dslc_in_imgSA : 0 <= A_DSLC_LO /\ A_DSLC_HI <= AddrAS.img_hi.
Proof. split; zdecSA. Qed.
Lemma sys_in_dslcSA : A_DSLC_LO <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent <= A_DSLC_HI.
Proof. split; zdecSA. Qed.
#[local] Ltac in_dslcSA H :=
  lazymatch type of H with ?lo <= _ < ?hi =>
    let B1 := fresh "B" in let B2 := fresh "B" in
    assert (B1 : A_DSLC_LO <= lo) by zdecSA; assert (B2 : hi <= A_DSLC_HI) by zdecSA; lia
  end.
Lemma below_disjSA : forall lo hi A n, A + n <= lo -> disjoint_from [(lo, hi)] A n.
Proof. intros lo hi A n H. cbn [disjoint_from]. split; [lia| exact I]. Qed.
Lemma disj_imgSA : forall (W : list (Z * Z)) X n, Forall (fun iv => AddrAS.img_hi <= fst iv) W -> X + n <= AddrAS.img_hi ->
  disjoint_from W X n.
Proof.
  induction W as [|[lo hi] W IH]; intros X n FW H; cbn [disjoint_from]; [exact I|].
  inversion FW as [|? ? F0 FW']; subst. cbn [fst] in F0. split; [lia| exact (IH X n FW' H)].
Qed.
Section CstrKitSA.
  Context {rc : runConstT}.
  Lemma stk_sh_belowSA : forall spT lo', spT <= 2 ^ 47 -> ARM_STACK_A <= spT -> ATOP <= lo' ->
    shadow_of (spT - ARM_STACK_A) + Z.of_nat (nshz (spT - ARM_STACK_A) ARM_STACK_A) <= lo'.
  Proof.
    intros spT lo' H1 H2 H3. pose proof (@ATOP_lo rc) as AL.
    rewrite shadow_of_div, nshz_val by (unfold ARM_STACK_A in *; lia).
    unfold SHB, ARM_STACK_A in *. Z.div_mod_to_equations. lia.
  Qed.
  Lemma bytes_at_of_rdnSA : forall (M : mem) n a bs,
    rdn psegsAS M (Mem.wa a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegsAS M a bs.
  Proof.
    intros M n. induction n as [|n IH]; intros a bs H Ha Hn.
    - cbn in H. injection H as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
    - rewrite Mem.rdn_unfold in H.
      destruct (Mem.mrd psegsAS M (Mem.wa a)) as [b|] eqn:E; [|discriminate].
      rewrite Mem.wa_succ in H.
      destruct (rdn psegsAS M (Mem.wa (a + 1)) n) as [r|] eqn:E2; [|discriminate]. injection H as <-.
      pose proof (IH (a + 1) r E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
      split; [lia|]. split; [cbn [length]; lia|].
      intros [|i] Hi; cbn [nth_error].
      + rewrite Z.add_0_r. exact E.
      + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
  Qed.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Lemma blk_belowSA : forall F RNG m s LA LBL b,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= ATOP.
  Proof.
    intros F RNG m s LA LBL b HP Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & R2 & R3). exact R3.
  Qed.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAS.d___stack_chk_guard /\ AddrAS.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= (addr! (AddrAS.d_ofl_lock / 64 * 64)) /\ (addr! ((AddrAS.d_stdout__buf + 0x428 + 63) / 64 * 64)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAS.img_lo /\ (AddrAS.seg1_lo + 0x1000) <= snd iv.
  Lemma penvA_m_zkeepSA : forall F RNG s LA LBL sp (m m' : mem) L' RNG' st' LB',
    actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zpresSA AI (LBa F LA LBL) sp (V_A F) m m' ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ATOP + 4096 <= ac_lo F -> ac_lo F <= sp ->
    AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m'.
  Proof.
    intros F RNG s LA LBL sp m m' L' RNG' st' LB' AOK ZP HP LO4 SPL HP' PM.
    assert (KR : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                   m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegsAS m (Mem.wa x) <> None -> wview psegsAS m' (Mem.wa x) <> None))
      by (intros iv x IN Hx; eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zraw_aciSA AI); eassumption).
    assert (KS : forall a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a' ->
                   m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                   /\ (wview psegsAS m (Mem.wa (shadow_of a')) <> None -> wview psegsAS m' (Mem.wa (shadow_of a')) <> None)).
    { intros a' Ha'. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VR & VIM & _).
      pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
      assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as (iv & Hin & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI. lia. }
      apply ZP.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a'.
        split; [right; left; exact Ha'| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.shad_shadow_of].
      - unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, SA_V_SIZE, VSIZE in *. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnPenvA.penvA_m_keepR AI m m' _ _ _ _ L' RNG' st' LB');
      [| | exact HP| exact HP'| exact PM].
    - intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnPenvA.pv_bytes in Ha.
      destruct Ha as [Ha|Ha].
      + destruct ACI_SSP as (iv & IN & L1 & L2). apply (KR iv a IN).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.ssp_guard in Ha. lia.
      + destruct ACI_RSEG as (iv & IN & L1 & L2). apply (KR iv a IN). lia.
    - intros a' Ha'. apply KS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_mnPenvA.pv_shad in Ha'.
      destruct Ha' as [Ha'|Ha'].
      + destruct ACI_BUFH as (iv & IN & L1 & L2). exists iv. split; [exact IN|].
        assert (B1 : (addr! (AddrAS.d_ofl_lock / 64 * 64))
                     <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout)
          by zdecSA.
        assert (B2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout
                     <= (addr! ((AddrAS.d_stdout__buf + 0x428 + 63) / 64 * 64)))
          by zdecSA.
        lia.
      + destruct ACI_RSEG as (iv & IN & L1 & L2). exists iv. split; [exact IN| lia].
  Qed.
End CstrKitSA.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Lemma frame_csSA : forall (d d1 : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep d d1 -> d_pc d <= d_fe d ->
  mfSA 0 d d1 /\ (forall p t, mfSA 0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA d1 p t)).
Proof.
  intros d d1 (pc & r & -> & B & R) LE.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA.
  destruct d; cbn in *. split; [| intros p t]; constructor; cbn; try reflexivity; try lia.
  all: try first [ exists []; reflexivity | exists [(p, t)]; reflexivity ].
Qed.
Lemma to_bytes_byte_ofSA : forall xs, to_bytes (map byte_of xs) = to_bytes xs.
Proof.
  intros xs. unfold to_bytes. rewrite map_map. apply map_ext. intros x. unfold byte_of.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia.
Qed.
Lemma cstr_factsSA : forall (cap : N) lit, (length lit <= N.to_nat cap)%nat ->
  Forall (fun v => 0 <= v < 256) (map byte_of lit ++ repeatN 1 0) /\ In 0 (map byte_of lit ++ repeatN 1 0)
  /\ 1 <= zlength (map byte_of lit ++ repeatN 1 0) <= Z.of_N cap + 1.
Proof.
  intros cap lit HL. split; [| split].
  - apply Forall_app. split; [apply map_byte_of_bytes|]. rewrite repeatN_repeat. cbn. constructor; [lia| constructor].
  - apply in_or_app. right. rewrite repeatN_repeat. cbn. left. reflexivity.
  - unfold zlength. rewrite length_app, length_map, repeatN_repeat, repeat_length. cbn [N.to_nat Pos.to_nat].
    apply Nat2Z.inj_le in HL. rewrite N_nat_Z in HL. lia.
Qed.
Section CstrSiteProofSA.
  Context {rc : runConstT}.
  Lemma rw_cells_CB_setSA : forall (m m' : mem) A n (junk bs : list byte), rw_cells psegsAS m A [CB n junk] ->
    length bs = n -> wmono psegsAS m m' -> bytes_at psegsAS m' A bs -> rw_cells psegsAS m' A [CB n bs].
  Proof.
    intros m m' A n junk bs [[Hwf (H0 & H1 & HB)] (W0 & W1 & WW)] Hl WM (B0 & B1 & BB).
    split; [split; [cbn; split; [exact Hl| exact I]|]|].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact B0|]. split; [exact B1| exact BB].
    - split; [exact W0|]. split; [exact W1|]. intros i Hi. apply WM. apply WW. exact Hi.
  Qed.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Let MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.asan_memset_run6aF :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeF6a.asan_memset_run6aF_ok.
  Let AMC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.asan_memcpy_run6aF :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeF6a.asan_memcpy_run6aF_ok.
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_ACI : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAS.d___stack_chk_guard /\ AddrAS.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= (addr! (AddrAS.d_ofl_lock / 64 * 64)) /\ (addr! ((AddrAS.d_stdout__buf + 0x428 + 63) / 64 * 64)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAS.img_lo /\ (AddrAS.seg1_lo + 0x1000) <= snd iv.
  Theorem cstr_siteSA: cstr_siteSA_stmt RESV librep hp AI.
  Proof.
    unfold cstr_siteSA_stmt.
    intros F RNG cap d s m c LA LBL errv sp frame
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           CAP AOK FP MO DI PLP PCFE RSV FRM FSZ SPT SP16 SPLO RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN & ERRV & SYS & SBUF & GZ & ASTR).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, CSTR_STACK_SA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.ZALLOC_STACK_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FK.
      unfold V_A, SA_V_OFF, SA_V_SIZE, VSIZE in *. lia. }
    destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (FSTKk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    assert (MC0 : MemInvAc librep hp AI F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI F RNG d s m c)); exists LA, LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    assert (INBL : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    unfold cstrSA, DslPrimD.dsl_cstr.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG (DslPrimD.dsl_take DslZlib.Lz cap)
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.takeDA cap));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.dsl_take_runA|].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.take_sim hp (ac_pay F) (ac_cfg F) cap d c REL WF ltac:(lia))
      as (TB & REL1 & WF1 & K1).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.takeD_prstep cap d) as PS1.
    set (P := to_bytes (d_prog d)) in *.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.takeDA cap d) as [lit d1] eqn:ETK.
    cbn [fst snd] in TB, REL1, WF1, K1, PS1 |- *.
    unfold take_src in TB, REL1. cbn [fst snd] in TB, REL1.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_cstrWA.csA_enter RNG x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) (ac_lo F));
      try (unfold zu64; lia); try lia; try exact FSTKk; [exact STL| exact MI|].
    intros m1 j jl MU1 WM1 MI1 ST1 CF1.
    assert (BLW : forall A0 n0, A0 + n0 <= sp - 48 -> disjoint_from [(sp - 48, sp)] A0 n0)
      by (intros A0 n0 H; apply below_disjSA; lia).
    assert (SHL : forall a n0, 0 <= a -> a + n0 <= 2 ^ 47 -> 0 <= n0 ->
                  shadow_of a + Z.of_nat (nshz a n0) + 1 <= sp - 48).
    { intros a n0 H1 H2 H3. rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
    assert (V1 : VAT psegsAS m1 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply BLW.
      unfold VSIZE in *. lia. }
    assert (PB1 : u8ro psegsAS m1 (mv_prog c) P).
    { unfold u8ro in *. eapply bytes_at_transport; [exact PB| exact MU1|]. apply BLW. subst P. unfold to_bytes.
      rewrite length_map. rewrite E1. lia. }
    assert (SHB1 : shbase_ok psegsAS m1).
    { destruct SHB0 as [S1 S2]. split; (eapply rw_cells_transport; [eassumption| exact MU1| exact WM1|]); apply BLW;
        cbn [cells_size csize]; unfold A_SHGOT, A_SHVAR in *; lia. }
    assert (SZV1 : shz0 psegsAS m1 (V_A F) VSIZE).
    { unfold shz0, u8ro in *. eapply bytes_at_transport; [exact SZV0| exact MU1|]. rewrite repeat_length. apply BLW.
      pose proof (SHL (V_A F) VSIZE ltac:(unfold V_A, SA_V_OFF, VSIZE in *; lia) ltac:(unfold V_A, SA_V_OFF, VSIZE in *; lia)
                    ltac:(unfold VSIZE; lia)). lia. }
    assert (SZP1 : shz psegsAS m1 (mv_prog c) (mv_prog_len c)).
    { destruct SZP0 as (r & RL & U). exists r. split; [exact RL|]. unfold u8ro in *.
      eapply bytes_at_transport; [exact U| exact MU1|]. unfold shz_bytes. rewrite length_app, repeat_length.
      cbn [length]. apply BLW. rewrite E1, E2 in *. pose proof (SHL (ac_pay F) (Z.of_nat (length (d_prog d))) ltac:(lia) ltac:(lia) ltac:(lia)).
      unfold zlength in *. lia. }
    assert (SZS1 : stk_shz0 psegsAS m1 (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU1|]. rewrite repeat_length.
      apply BLW. pose proof (@stk_sh_belowSA rc (ac_sp F) (ac_lo F)
                               ltac:(lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia)). unfold ARM_STACK_A in *. eapply Z.le_trans; [exact H|lia]. }
    assert (SZO1 : shz0 psegsAS m1 (sp + -40) 8).
    { unfold stk_shz0 in SZS1.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m1 (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS1]. }
    assert (OA1 : rw_cells psegsAS m1 (sp + -40) [C8 jl]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_cstrWA.csA_frame in CF1.
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m1 (sp + -48) [CB 8 j] _)) in CF1.
      destruct CF1 as [_ CF1]. cbn [cells_size csize] in CF1.
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m1 _ [C8 jl] _)) in CF1.
      destruct CF1 as [CF1 _]. replace (sp + -48 + Z.of_nat 8) with (sp + -40) in CF1 by lia. exact CF1. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.dsl_take_specA RNG (sp + -48) (V_A F) (sp + -40) c P (Z.of_N cap)
                (ac_lo F) jl m1 FR fc);
        [ exact V1 | exact PB1 | exact MI1 | exact PRE | lia | exact OA1 | clear - SP16; Z.div_mod_to_equations; lia
        | right; unfold VSIZE in *; lia | right; lia | right; rewrite E1, E2; lia | exact ST1 | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB1 | exact SZV1 | exact SZP1 | exact SZO1
        | exact RV0 | exact RP0 | unfold amem_rng, HIGHMEM_LO; right; lia | exact VIM0 | lia
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub;
            [exact FSTKS| rewrite !shadow_of_div; unfold SHB; clear - ALS SPLO; Z.div_mod_to_equations; lia
            | rewrite !shadow_of_div; unfold SHB; clear - TOP FRB FSZ; Z.div_mod_to_equations; lia] ]. }
    intros ms' POST.
    destruct POST as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2
                      & SHB2 & SZV2 & SZP2 & SZO2).
    pose proof (take_w_range c P (Z.of_N cap) ltac:(lia) ltac:(rewrite E3, E5; exact PCFE)) as (LW0 & LW1 & LW2).
    set (len := take_w c P (Z.of_N cap)) in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_cstrWA.csA_frame in CF1.
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m1 (sp + -48) [CB 8 j] _)) in CF1.
    destruct CF1 as [CFa CF1]. cbn [cells_size csize] in CF1.
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m1 _ [C8 jl] _)) in CF1.
    destruct CF1 as [_ CFc]. cbn [cells_size csize] in CFc.
    replace (sp + -48 + Z.of_nat 8 + Z.of_nat 8) with (sp + -32) in CFc by lia.
    assert (CF2 : rw_cells psegsAS m2 (sp + -48) [CB 8 j; C8 (wz len); C8 x18; C8 x9; C8 x8; C8 x1]).
    { apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m2 (sp + -48) [CB 8 j] _)).
      split; [eapply rw_cells_transport; [exact CFa| exact MU2| exact WM2|
              cbn [disjoint_from cells_size csize Nat.add]; unfold VSIZE in *; repeat split; lia]|].
      cbn [cells_size csize]. replace (sp + -48 + Z.of_nat 8) with (sp + -40) by lia.
      apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m2 (sp + -40) [C8 _] _)).
      split; [exact OC2|]. cbn [cells_size csize]. replace (sp + -40 + Z.of_nat 8) with (sp + -32) by lia.
      eapply rw_cells_transport; [exact CFc| exact MU2| exact WM2|
        cbn [disjoint_from cells_size csize Nat.add]; unfold VSIZE in *; repeat split; lia]. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_cstrWA.csA_mid
      with (sp := sp) (vA := V_A F) (lo := ac_lo F) (j := j) (len := len);
      try (unfold zu64; lia); try lia; try exact FSTKk; try exact CF2.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    set (c1 := take_vmc c P (Z.of_N cap)) in *.
    set (W := [(sp + -112, sp); (V_A F + 16, V_A F + 24)]).
    assert (MU : munch W m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        intros x Hx; subst W; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & _); repeat split; try exact I; lia. }
    assert (WM : wmono psegsAS m m2) by (eapply wmono_trans; eassumption).
    assert (WA : warmA F W []).
    { subst W. apply warmA_cons_stk; [lia| lia|]. apply warmA_cons_V; [lia| unfold SA_V_SIZE; lia|]. apply warmA_nil. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (VBLK : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= V_A F \/ V_A F + SA_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ).
      destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, SA_V_OFF, SA_V_SIZE in *. lia. }
    assert (FRM2 : rw_cells psegsAS m2 sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. subst W. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    assert (STF2 : stk psegsAS m2 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegsAS m2 (ac_lo F) (sp + -48) _ ST2 CF2 ltac:(lia)) as X.
      cbn [cells_size csize Nat.add] in X. replace (sp + -48 + Z.of_nat 48) with sp in X by lia.
      pose proof (stk_release psegsAS m2 (ac_lo F) sp frame X FRM2 ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
    assert (SO2 : stdout_file m2 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        subst W; cbn [disjoint_from]; repeat split; lia. }
    assert (SZS2 : stk_shz0 psegsAS m2 (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZS1| exact MU2|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. cbn [disjoint_from].
      unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *. clear - RV0 ALO ALS AL AH AB47 AAB SPLO. Z.div_mod_to_equations.
      repeat split; lia. }
    destruct K1 as (KP & KC & KF & KH & KT & KA & KB & KS & KN & _).
    assert (SCR2 : scratch_okA m2 d1 LA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU| exact WM| | | | |]; try (subst W; cbn [disjoint_from]; repeat split; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blk_belowSA AI F RNG m s LA LBL b HP Hb') as BB.
      subst W. cbn [disjoint_from]. unfold SA_V_SIZE in *. repeat split; lia. }
    pose proof dslc_in_imgSA as (DSL0 & DSLI).
    assert (KW2 : forall x, A_DSLC_LO <= x < A_DSLC_HI -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m2 x).
    { intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.rd_keep_eq; [| apply WM].
      apply MU. rewrite Mem.wa_unsigned by lia. subst W. cbn [outside]. repeat split; try exact I; lia. }
    destruct (prstep_keepsSA d d1 PS1) as (EST1 & EHH1 & ETT1).
    assert (SYS2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m2 (zt_sys (d_t d1))).
    { rewrite ETT1. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteA.sys_cells_keep_regionA m m2 _ SYS).
      intros x Hx. apply KW2. pose proof sys_in_dslcSA. lia. }
    assert (SBUF2 : sbufs_cellsA m2).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteA.sbufs_cellsA_keep_regionA m m2 SBUF).
      intros x Hx. apply KW2. destruct Hx as [Hx|[Hx|[Hx|Hx]]]; in_dslcSA Hx. }
    assert (GZ2 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d1) h_empty) = Some (ZO_gz g) ->
                    GzBoundS.gz_runU (d_steps d1) g).
    { intros i g Hi Hg. rewrite EST1. rewrite EHH1 in Hg. exact (GZ i g Hi Hg). }
    assert (MO2 : MemInvAo librep hp AI F RNG d1 s m2 c1 LA LBL errv).
    { eapply (minvo_close_armA librep hp AI); try eassumption; try reflexivity; try assumption. }
    assert (PR02 : presFA AI F (winVA F) m m2) by (eapply presF_armA; eassumption).
    pose proof (vw_cur _ WF) as (CU1 & CU2 & CU3).
    assert (PC1 : mv_pc c <= u16_pc c P <= mv_frame_end c).
    { unfold u16_pc. pose proof (u16_bounds (mv_frame_end c) P (mv_pc c) ltac:(rewrite E3, E5; lia)) as [_ UB]. exact UB. }
    assert (LL : length lit = Z.to_nat len).
    { assert (LP : length P = length (d_prog d)) by (subst P; unfold to_bytes; apply length_map).
      assert (LT : length (to_bytes lit) = length lit) by (unfold to_bytes; apply length_map).
      pose proof (f_equal (@length _) TB) as TL. rewrite LT, length_firstn, length_skipn, LP in TL. rewrite TL.
      cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia. }
    assert (LENF : lengthN lit = Z.to_N len) by (rewrite lengthN_length, LL; lia).
    unfold DslPrimD.dsl_dup. change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
    rewrite LENF.
    replace (65536 <? Z.to_N len)%N with false by (symmetry; apply N.ltb_ge; lia).
    replace (65536 <? Z.to_N len + 1)%N with false by (symmetry; apply N.ltb_ge; lia).
    change (65536 <? 1)%N with false. cbn [orb].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_bindD_cps.
    replace (Z.to_N len + 1)%N with (Z.to_N (len + 1)) by lia.
    change (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_cstrWA.A_CS_ZALLOC')
      with (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.A_DSL_ZALLOC).
    pose proof MO2 as (_ & _ & _ & _ & _ & HP2e & _).
    assert (SPL48 : ac_lo F <= sp + -48) by lia.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    {
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zalloc_siteSA RESV librep hp AI);
        try eassumption;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.ZALLOC_STACK_A,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK in *;
        try lia; try (clear - SP16; Z.div_mod_to_equations; lia).
      unfold stk_shz0 in SZS2 |- *.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m2 (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS2]. }
    cbv beta. intros [ok d2] s2 RNG2 ms2 [FPLE2 PO].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m3 & -> & ZC & VH3 & CASE).
    pose proof ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & RT3 & SZ3 & SW3 & SZV3 & GS3
                      & FRK3 & PR23 & ZP23).
    rewrite (ret_pc_even OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_cstrWA.A_CS_RET_ZALLOC)
      by first [reflexivity | zdecSA | split; zdecSA].
    pose proof MO2 as (V2' & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & IB21 & IB22 & IB23 & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & (PEN2m & PEN2r) & ERRV2 & SYS2' & SBUF2' & GZ2' & ASTR2).
    assert (ZRB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
                    m3 (Mem.wa x) = m2 (Mem.wa x) /\ (wview psegsAS m2 (Mem.wa x) <> None -> wview psegsAS m3 (Mem.wa x) <> None))
      by (intros b0 x0 Hb0 Hx0; eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zraw_blkSA AI);
          eassumption).
    assert (KZ3 : forall x, A_DSLC_LO <= x < A_DSLC_HI -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m2 m3 x).
    { intros x Hx. destruct ACI_DSLC as (iv & IN & L0 & H0).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zkeep_aciSA AI);
        first [ eassumption | exact IN | lia ]. }
    assert (SYS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m3 (zt_sys (d_t d1))).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteA.sys_cells_keep_regionA m2 m3 _ SYS2').
      intros x Hx. apply KZ3. pose proof sys_in_dslcSA. lia. }
    assert (SBUF3 : sbufs_cellsA m3).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteA.sbufs_cellsA_keep_regionA m2 m3 SBUF2').
      intros x Hx. apply KZ3. destruct Hx as [Hx|[Hx|[Hx|Hx]]]; in_dslcSA Hx. }
    assert (ASTR3 : astr_okSA m3).
    { destruct ASTR2 as (sa & SA1 & SA2). exists sa. split; [| exact SA2].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.cb_keepA; [exact SA1|].
      intros x Hx. apply KZ3. in_dslcSA Hx. }
    assert (FRM3 : rw_cells psegsAS m3 sp frame) by (apply (FRK3 _ _ FRM2); lia).
    assert (CF3 : rw_cells psegsAS m3 (sp + -48) [CB 8 j; C8 (wz len); C8 x18; C8 x9; C8 x8; C8 x1])
      by (apply (FRK3 _ _ CF2); cbn [cells_size csize Nat.add]; lia).
    destruct (stk_split psegsAS m3 (ac_lo F) (sp + -48) (ac_sp F) ST3 ltac:(lia)) as [ST3lo _].
    assert (FSTK2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG2 (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact FPLE2| exact FSTKk]).
    assert (PR03 : presFA AI F (winVA F) m m3)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.presFA_transA; [exact PR02| exact PR23]).
    set (LFP := fun a => in_ablk3 (ac_lb F ++ LA ++ LBL) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
                         \/ (exists a', in_ablk3 (ac_lb F ++ LA ++ LBL) a' /\ a = shadow_of a')).
    assert (KB02 : forall a, 0 <= a < 2^64 -> LFP a ->
                   m2 (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m2 (wa a) <> None)).
    { intros a Ha LF. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. subst W. cbn [outside].
      destruct LF as [(b & Hb & Hr)|[HD|(a' & (b & Hb & Hr) & ->)]].
      - pose proof (VBLK b Hb) as VB.
        pose proof (blk_belowSA AI F RNG m s LA LBL b HP Hb) as BB.
        unfold SA_V_SIZE in *. repeat split; try exact I; lia.
      - unfold A_DSLC_LO, A_DSLC_HI in *. unfold VSIZE in *. repeat split; try exact I; lia.
      - pose proof (blk_belowSA AI F RNG m s LA LBL b HP Hb) as BB.
        pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & R2 & R3).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1.
        rewrite shadow_of_div. unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *.
        clear - Hr R1 R3 BB RV0 ALO ALS SPLO AL AH. Z.div_mod_to_equations. repeat split; try exact I; lia. }
    assert (HPM : exists LB', AHEAPa (ac_L F) RNG2 (psa_m s2) LB' m3 /\ incl (LBa F LA LBL) LB').
    { destruct ok.
      - destruct CASE as (p0 & A0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP' & _).
        exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p0) A0 (16 + (len + 1)) :: LBa F LA LBL).
        split; [| intros x Hx; right; exact Hx].
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_perm AI); [| exact HEAP'].
        unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc.
        apply Permutation_sym. apply Permutation_middle.
      - destruct CASE as (_ & _ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; exact Hx]. }
    assert (KB03 : forall a, 0 <= a < 2^64 -> LFP a ->
                   m3 (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m3 (wa a) <> None)).
    { intros a Ha LF. destruct (KB02 a Ha LF) as [E1' W1'].
      assert (K23 : m3 (wa a) = m2 (wa a) /\ (wview psegsAS m2 (wa a) <> None -> wview psegsAS m3 (wa a) <> None)).
      { destruct LF as [(b & Hb & Hr)|[HD|(a' & (b & Hb & Hr) & ->)]].
        - exact (ZRB b a Hb Hr).
        - destruct ACI_DSLC as (iv & IN & L0 & H0).
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zraw_aciSA with (m := m2) (m' := m3) (sp := sp + -48);
            try eassumption; lia.
        - destruct HPM as (LB' & HP3' & INC). destruct b as [[p0 A0] k0]. unfold ab3_addr, ab3_size in Hr.
          cbn [fst snd] in Hr.
          assert (IN : In (to_ablock (p0, A0, k0)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 k0 a'
                      HP2 IN HP3' (INC _ IN) Hr) as [E W'].
          split; [exact E| intros _; exact W']. }
      destruct K23 as [E2' W2']. split; [congruence| auto]. }
    pose proof (frame_csSA d d1 PS1 PCFE) as (MF1 & MFG).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d d1 PS1 PCFE DI) as DI1.
    destruct ok; cbn [fst snd].
    2: {
      destruct CASE as (-> & -> & V3 & CH3 & SCR3 & HP3 & LR3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_retD'.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_cstrWA.csA_null
        with (sp := sp) (vA := V_A F) (lo := ac_lo F) (j := j) (len := len);
        try (unfold zu64; clear - SPLO ALS SPT AAB AB47 FRB VIM VT AH; lia); try exact FSTK2; try exact ST3lo; try exact CF3;
        try exact MI3.
      intros m' -> _. cbv beta. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le _ _ _ FPLE2)|].
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m3, c1, LA.
      split; [reflexivity|]. split; [exact FRM0|].
      split.
      { refine (conj V3 (conj REL1 (conj WF1 (conj CH3 (conj SCR3 (conj HP3 (conj LR3 (conj AEF3 (conj SO3
                 (conj PAY3 (conj CFG3 (conj IB21 (conj IB22 (conj IB23 (conj ERR3 (conj UP3 (conj MI3 (conj ST3
                 (conj AUX3 (conj RT3 (conj SZ3 (conj SW3 (conj SZV3 (conj GS3 (conj VH3 _))))))))))))))))))))))))).
        split; [split; [eapply penvA_m_zkeepSA; eassumption| eapply penvA_rng_mono; [exact FPLE2| exact PEN2r]]|].
        exact (conj ERRV2 (conj SYS3 (conj SBUF3 (conj GZ2' ASTR3)))). }
      split; [exact FRM3|]. split; [exact PR03|]. split; [exact DI1|]. split; [exact MF1|].
      split; [exact KH|]. split; [exact KT|]. split; [exact KB|]. split; [reflexivity|].
      split; [exact KB03|]. split; [reflexivity| split; [reflexivity| exact KA]]. }
    destruct CASE as (pq & A & -> & -> & BR & LOK & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BP3 & RA1 & RSA1).
    pose proof BR as (BA1 & BA2 & BA3 & BA4).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BA1.
    set (t := 16 + (len + 1)) in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA_fields d1 pq t) as (EA & EH & ET & EB & EP & EC & EL).
    assert (DI2 : dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA d1 pq t))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA_dinv; [exact DI1| lia| exact LOK]).
    set (l := map byte_of lit ++ repeatN 1 0) in *.
    assert (Ll : length l = Z.to_nat (len + 1)).
    { subst l. rewrite length_app, length_map, repeatN_repeat. change (N.to_nat 1) with 1%nat. cbn [repeat length].
      rewrite LL. lia. }
    assert (ZLl : t = 16 + zlength l) by (unfold zlength; rewrite Ll; subst t; lia).
    assert (HP3h : AHEAPa (ac_L F) RNG2 (psa_m s2)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pq) A t :: LBa F LA LBL) m3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_perm AI); [| exact HP3].
      unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc.
      apply Permutation_sym. apply Permutation_middle. }
    assert (FRA : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= A \/ A + t <= ab3_addr b).
    { intros b Hb.
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pq) A t <> to_ablock b).
      { intros E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP3h) as ND.
        inversion ND as [|x l0 NI ND']; subst. apply NI. rewrite E. apply in_or_app; left. apply in_map. exact Hb. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3h
                    (or_introl eq_refl) (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb)))) NE) as D.
      destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    assert (VLO : V_A F + SA_V_SIZE <= A \/ A + t <= V_A F).
    { destruct VFK as (cf & INF & VSZ).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3h
                    (or_introl eq_refl) (or_intror (In_LBa_fk _ _ _ _ INF)) ltac:(discriminate)) as D.
      cbn in D. unfold V_A, SA_V_OFF, SA_V_SIZE in *. lia. }
    assert (INBL3 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pq) A t :: LBa F LA LBL))
      by (right; exact INBL).
    pose proof (FRA (pb, Ab, nb) (in_or_app _ _ _ (or_introl INB))) as APART. unfold ab3_addr, ab3_size in APART.
    cbn [fst snd] in APART.
    assert (LP : length P = length (d_prog d)) by (subst P; unfold to_bytes; apply length_map).
    assert (PB3 : bytes_at psegsAS m3 (ac_pay F) P).
    { unfold u8ro in PB2. rewrite E1 in PB2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact PB2|].
      intros i Hi. rewrite LP in Hi.
      destruct (ZRB (pb, Ab, nb) (ac_pay F + Z.of_nat i) (in_or_app _ _ _ (or_introl INB))
                  ltac:(unfold ab3_addr, ab3_size; cbn [fst snd];
                        first [ clear - IB1 IB2 IB3 Hi; lia | cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia ]))
        as [E _].
      unfold Mem.mrd. rewrite E. reflexivity. }
    assert (FIMG2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG2 AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo))
      by (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ FPLE2 FIMG)).
    assert (SZW3 : stk_shz0 psegsAS m3 (sp + -48) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK).
    { unfold stk_shz0, ARM_STACK_A in SZ3 |- *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m3 (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZ3]. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_retD'.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_cstrWA.csA_copy
      with (sp := sp) (vA := V_A F) (lo := ac_lo F) (j := j) (len := len) (q := A + 16)
           (p := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.take_ptrA c P) (bs := to_bytes lit);
      try (unfold zu64; clear - SPLO ALS SPT AAB AB47 FRB VIM VT AH; lia); try exact FSTK2; try exact AMC; try exact ST3lo;
      try exact CF3; try exact MI3; try (subst t; clear - LW0 LW2 BA1 BA3 AL AH; lia); try lia.
    -
      intros L0 m' -> _. cbv beta. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le _ _ _ FPLE2)|].
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m3,
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrowSA_c c1 A t), ((pq, A, t) :: LA).
      split; [reflexivity|]. split; [exact FRM0|].
      split.
      { refine (conj V3 (conj REL3 (conj WF3 (conj CH3 (conj SCR3 (conj HP3 (conj _ (conj AEF3 (conj SO3
                 (conj _ (conj _ (conj IB21 (conj _ (conj _ (conj ERR3 (conj UP3 (conj MI3 (conj ST3
                 (conj AUX3 (conj RT3 (conj SZ3 (conj SW3 (conj SZV3 (conj GS3 (conj VH3 _))))))))))))))))))))))))).
        - exact (LR_ARENA m3 _ (pws c1) LA LBL d1 pq A t EA EH ET EB LR3).
        - rewrite EP. exact PAY3.
        - rewrite EC. exact CFG3.
        - rewrite EC. exact IB22.
        - rewrite EP. exact IB23.
        - split; [split; [eapply penvA_m_zkeepSA; eassumption| eapply penvA_rng_mono; [exact FPLE2| exact PEN2r]]|].
          split; [rewrite ET; exact ERRV2|]. split; [rewrite ET; exact SYS3|]. split; [exact SBUF3|].
          split; [intros i g Hi Hg; rewrite zgrant_stepsSA; rewrite EH in Hg; exact (GZ2' i g Hi Hg)|].
          exact ASTR3. }
      split; [exact FRM3|]. split; [exact PR03|]. split; [exact DI2|]. split; [exact (MFG pq t)|].
      split; [rewrite EH; exact KH|]. split; [rewrite ET; exact KT|]. split; [rewrite EB; exact KB|].
      split; [reflexivity|].
      split; [exact KB03|].
      exists pq, A. split; [rewrite <- ZLl; reflexivity|]. split; [reflexivity|].
      split; [rewrite EA, KA, <- ZLl; reflexivity|].
      split; [| apply cstr_factsSA; lia].
      assert (Elit : lit = []) by (destruct lit; [reflexivity| cbn in LL; lia]).
      subst l. rewrite Elit. rewrite L0 in BP3. exact BP3.
    -
      intros L1.
      assert (TPC : u16_pc c P < mv_frame_end c).
      { destruct (Z.ltb_spec (u16_pc c P) (mv_frame_end c)) as [H|H]; [exact H|]. exfalso.
        assert (TW : len = take_w c P (Z.of_N cap)) by reflexivity. unfold take_w in TW. cbv zeta in TW.
        rewrite (proj2 (Z.ltb_ge _ _) H) in TW. lia. }
      assert (TP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.take_ptrA c P = ac_pay F + u16_pc c P).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.take_ptrA. cbv zeta.
        rewrite (proj2 (Z.ltb_lt _ _) TPC). rewrite E1. reflexivity. }
      rewrite TP.
      pose proof (Mem.bytes_at_rdn psegsAS m3 (ac_pay F) P (Z.to_nat (u16_pc c P)) (Z.to_nat len) PB3
                    ltac:(rewrite LP; first [ clear - PC1 E3 CU1 LW0 LW1 E5 CU3; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia
                                            | cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia ])) as RD.
      rewrite Z2Nat.id in RD by lia. rewrite <- TB in RD.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ _ pb Ab nb (ac_pay F + u16_pc c P) len
                  HP3h INBL3 ltac:(lia) ltac:(rewrite E5 in TPC, LW1; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)
                  ltac:(lia))
        as (SHP & AWP & RP & WSP).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ _ pq A t (A + 16) len
                  HP3h (or_introl eq_refl) ltac:(lia) ltac:(subst t; lia) ltac:(lia))
        as (SHQ & AWQ & RQ & WSQ).
      assert (MAPQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m3 (A + 16) len).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.cells_mapped m3 (A + 16) _ BP3 ltac:(lia)) as X.
        cbn [cells_size csize] in X. rewrite Nat.add_0_r, Z2Nat.id in X by lia. intros x Hx. apply X. lia. }
      refine (conj RD (conj _ (conj _ (conj _ (conj MAPQ (conj SHP (conj SHQ (conj AWP (conj AWQ (conj RT3 (conj _
              (conj _ (conj _ (conj SZW3 (conj _ (conj _ (conj FIMG2 (conj RP (conj RQ (conj WSP WSQ)))))))))))))))))))).
      all: first [ subst t; clear - BK IB1 IB2 IB3 BT PC1 E3 CU1 LW0 LW1 E5 CU3 APART BA3 AL AH ALO ALS SPLO SPT AAB AB47;
                   rewrite ?E5 in *; cbv beta delta [ZIface.zlength Prelim.zlength] in *; unfold HIGHMEM_LO in *; lia
                 | rewrite ?E5 in *; cbv beta delta [ZIface.zlength Prelim.zlength] in *; unfold HIGHMEM_LO in *; try lia ].
    -
      intros L1 m4 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 AG4 SZ4 GR4 MI4 ST4.
      cbv beta. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le _ _ _ FPLE2)|].
      assert (LTB : length (to_bytes lit) = Z.to_nat len) by (unfold to_bytes; rewrite length_map; exact LL).
      assert (WB4 : forall x : word, ~ (A + 16 <= bv_unsigned x < A + 16 + len) ->
                ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                    (stk_out (sp + -48) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK) (bv_unsigned x) ->
                m4 x = m3 x).
      { intros x H1 H2. rewrite (AG4 x H2).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.wbytes_inside;
          [lia| rewrite LTB, Z2Nat.id by lia; lia| rewrite LTB, Z2Nat.id by lia; exact H1]. }
      assert (OUTS : forall a, ~ (sp - 4144 <= a < sp - 48) ->
                ~ (shadow_of (sp - 4144) <= a < shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096)) ->
                ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                    (stk_out (sp + -48) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK) a).
      { intros a H1 H2. unfold stk_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.
        replace (sp + -48 - 4096) with (sp - 4144) by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        intros [HH|[HH|[]]]; lia. }
      pose proof SZW3 as SZW3u. pose proof SZ4 as SZ4u.
      unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in SZW3u, SZ4u.
      replace (sp + -48 - 4096) with (sp - 4144) in SZW3u, SZ4u by lia.
      assert (SHL4 : AddrAS.img_hi <= shadow_of (sp - 4144)).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      assert (E34 : forall a, 0 <= a < 2^64 -> ~ (A + 16 <= a < A + 16 + len) -> ~ (sp - 4144 <= a < sp - 48) ->
                m4 (wa a) = m3 (wa a)).
      { intros a Ha NQ NS.
        destruct (Z_lt_le_dec a (shadow_of (sp - 4144))) as [L2|L2];
          [| destruct (Z_lt_le_dec a (shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096))) as [L3|L3]].
        - apply WB4; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.zero_window_eq; [exact SZW3u| exact SZ4u| lia| exact SHL4| lia].
        - apply WB4; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia]. }
      assert (ZP34 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.zpresA AI (LBa F LA LBL) (sp + -48) (V_A F) m3 m4).
      { intros a Ha HC NV. split; [| intros WV; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.wmono_grow psegsAS _ _ GR4); exact WV].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.client_lo AI _ _ _ _ _ (sp + -48) a HP2 HC) as CL.
        apply E34; [exact Ha| |lia].
        intros HB'. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.blk_not_client AI _ _ _ _ _ pq A t
                              (sp + -48) a HP3h); [subst t; lia| lia| exact HC]. }
      assert (ZP24 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.zpresA AI (LBa F LA LBL) (sp + -48) (V_A F) m2 m4).
      { intros a Ha HC NV. destruct (ZP23 a Ha HC NV) as [E1' W1']. destruct (ZP34 a Ha HC NV) as [E2' W2'].
        split; [congruence| auto]. }
      set (W4 := [(A + 16, A + 16 + len); (sp - 4144, sp - 48);
                  (shadow_of (sp - 4144), shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096))]).
      assert (MU34 : munch W4 m3 m4).
      { intros x Hx. unfold W4 in Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
        apply WB4; [lia| apply OUTS; lia]. }
      assert (HP4 : AHEAPa (ac_L F) RNG2 (psa_m s2)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pq) A t :: LBa F LA LBL) m4).
      { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 W4 HP3h MU34
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.wmono_grow psegsAS _ _ GR4) _).
        unfold W4. constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_range,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_app_range.
        - right; left. eexists. split; [left; reflexivity| cbn; subst t; lia].
        - left; left. lia.
        - right; right; left.
          unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
            rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
            rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      assert (SZV4 : shz0 psegsAS m4 (V_A F) VSIZE).
      { pose proof SZV3 as X. unfold SA_V_SIZE in X. unfold shz0, u8ro in X |- *.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact X|]. intros i Hi.
        rewrite repeat_length in Hi.
        pose proof (nshz_val (V_A F) VSIZE ltac:(unfold V_A, SA_V_OFF in *; lia) ltac:(unfold VSIZE; lia)) as NV.
        unfold Mem.mrd. rewrite E34; [reflexivity| | |];
          first [ subst t; clear - Hi NV VIM VT AL AH BA1 ALO ALS SPLO LW0 LW2;
                  unfold shadow_of, SHB in *; rewrite Z.shiftr_div_pow2 in * by (unfold V_A, SA_V_OFF in *; lia);
                  change (2 ^ 3) with 8 in *; unfold VSIZE in *; Z.div_mod_to_equations; lia
                | unfold shadow_of, SHB in *; rewrite Z.shiftr_div_pow2 in * by (unfold V_A, SA_V_OFF in *; lia);
                  change (2 ^ 3) with 8 in *; unfold VSIZE in *; Z.div_mod_to_equations; lia ]. }
      assert (ST4s : stk psegsAS m4 (ac_lo F) (sp + -48))
        by (exact (proj1 (stk_split psegsAS m4 (ac_lo F) (sp + -48) sp ST4 ltac:(lia)))).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP3 HP4 RT3) as RT4.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zkeep_minvSA librep hp AI LR_FRAMEc GS_ACI
                  ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  F RNG RNG2 d1 s s2 m2 m4 c1 LA LBL errv (sp + -48) _ AOK MO2 ltac:(lia) ltac:(lia) FPLE2 MI4 ST4s SOE3 RT4
                  SZV4 ZP24 HP4 (fun x Hx => or_intror Hx))
        as (COM4 & VH4 & CH4o & SCR4o & LR4o).
      pose proof COM4 as (MI4' & STK4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & RT4' & SZ04 & SW4 & SZV4'
                          & GS4 & FRK4 & PR24 & ZP24').
      set (c3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrowSA_c c1 A t) in *.
      assert (EAR3 : mv_arena c3 = A) by reflexivity.
      assert (PWS3 : pws c3 = pws c1) by reflexivity.
      assert (V4 : VAT psegsAS m4 (V_A F) c3).
      { unfold VAT in V3 |- *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_keepWA.rw_cells_agreeK; [exact V3|].
        intros a Ha. rewrite vcells_size in Ha. apply E34; unfold VSIZE, SA_V_SIZE, V_A, SA_V_OFF in *; lia. }
      assert (CH4 : arena_chain psegsAS m4 (mv_arena c3) (d_arena (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA d1 pq t))
                      ((pq, A, t) :: LA)).
      { rewrite EAR3. rewrite EA in CH3 |- *. cbn [arena_chain] in CH3 |- *.
        destruct CH3 as (Q1 & Q2 & Q3 & AP & TR & next & RC & CHt).
        repeat (split; [first [reflexivity| assumption]|]). exists next. split.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_keepWA.rw_cells_agreeK; [exact RC|]. intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. apply E34; first [ clear - Ha AP BA1 BA3 TR AL AH ALO ALS SPLO; lia | lia ].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.arena_chain_keepA; [| exact CHt].
          intros b A0 cs Hb B1 B2 RCb. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_keepWA.rw_cells_agreeK; [exact RCb|].
          intros a Ha. assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (FRA b Hb') as Fb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb') as (R1 & R2 & R3).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1.
          apply E34; subst t; first [ clear - Ha B1 B2 Fb R1 R2 R3 AL AH ALO ALS SPLO; lia | lia ]. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.scratch_okSA_grow m4 d1
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA d1 pq t) LA (pq, A, t) SCR4o ET) as SCR4.
      assert (HP4g : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((pq, A, t) :: LA) LBL) m4).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_perm AI); [| exact HP4].
        unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc. apply Permutation_middle. }
      assert (LR4 : librep m4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZGrantKitSA.zgrantSA d1 pq t) (pws c3) ((pq, A, t) :: LA) LBL).
      { rewrite PWS3. exact (LR_ARENA m4 _ (pws c1) LA LBL d1 pq A t EA EH ET EB LR4o). }
      assert (BW4 : bytes_at psegsAS m4 (A + 16) (to_bytes lit)).
      { assert (BW : bytes_at psegsAS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m3 (wz (A + 16)) (to_bytes lit))
                       (A + 16) (to_bytes lit)).
        { apply (bytes_at_of_rdnSA _ (length (to_bytes lit)));
            [| lia| rewrite LTB, Z2Nat.id by lia; lia].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.SeqExec.rdn_wbytes_hit.
          change (wz (A + 16)) with (Mem.wa (A + 16)). rewrite Mem.wa_unsigned by lia. rewrite LTB, Z2Nat.id by lia. lia. }
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_agree; [exact BW| exact AG4|].
        intros i Hi. rewrite LTB in Hi. apply OUTS; [lia|].
        unfold shadow_of, SHB, nshz, HIGHMEM_LO in *. rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      assert (BQ4 : rw_cells psegsAS m4 (A + 16) [CB (length l) (to_bytes l)]).
      { replace (Z.to_nat (len + 1)) with (Z.to_nat len + 1)%nat in BP3 by (first [ clear - LW0; lia | lia ]).
        rewrite repeat_app in BP3.
        assert (BP3' : rw_cells psegsAS m3 (A + 16) ([CB (Z.to_nat len) (repeat (Z_to_bv 8 0) (Z.to_nat len))]
                                                  ++ [CB 1 (repeat (Z_to_bv 8 0) 1)])).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact BP3| | |].
          - cbn. split; [apply repeat_length| split; [reflexivity| exact I]].
          - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
          - cbn [app cells_size csize]. lia. }
        apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m3 (A + 16) _ _)) in BP3'.
        destruct BP3' as [BPa BPb]. cbn [cells_size csize] in BPb. rewrite Nat.add_0_r in BPb.
        assert (BPa4 : rw_cells psegsAS m4 (A + 16) [CB (Z.to_nat len) (to_bytes lit)])
          by (eapply rw_cells_CB_setSA; [exact BPa| exact LTB|
                apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.wmono_grow psegsAS _ _ GR4)| exact BW4]).
        assert (BPb4 : rw_cells psegsAS m4 (A + 16 + Z.of_nat (Z.to_nat len)) [CB 1 (repeat (Z_to_bv 8 0) 1)]).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_keepWA.rw_cells_agreeK; [exact BPb|]. intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. apply E34; first [ subst t; clear - Ha LW0 BA1 BA3 AL AH ALO ALS SPLO; lia | lia ]. }
        assert (BC : rw_cells psegsAS m4 (A + 16) ([CB (Z.to_nat len) (to_bytes lit)] ++ [CB 1 (repeat (Z_to_bv 8 0) 1)])).
        { apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m4 (A + 16) _ _)).
          split; [exact BPa4|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact BPb4. }
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact BC| | |].
        - cbn. split; [unfold to_bytes; rewrite length_map; reflexivity| exact I].
        - subst l. cbn [app cells_bytes cbytes]. rewrite !app_nil_r. unfold to_bytes at 1. rewrite map_app.
          fold (to_bytes (map byte_of lit)). rewrite to_bytes_byte_ofSA. rewrite repeatN_repeat. reflexivity.
        - cbn [app cells_size csize]. rewrite Ll. first [ clear - LW0 LW2; lia | lia ]. }
      assert (KZ4 : forall x, A_DSLC_LO <= x < A_DSLC_HI -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m2 m4 x).
      { intros x Hx. destruct ACI_DSLC as (iv & IN & L0' & H0').
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zkeep_aciSA AI);
          first [ eassumption | exact IN | lia ]. }
      assert (SYS4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m4 (zt_sys (d_t d1))).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteA.sys_cells_keep_regionA m2 m4 _ SYS2').
        intros x Hx. apply KZ4. pose proof sys_in_dslcSA. lia. }
      assert (SBUF4 : sbufs_cellsA m4).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteA.sbufs_cellsA_keep_regionA m2 m4 SBUF2').
        intros x Hx. apply KZ4. destruct Hx as [Hx|[Hx|[Hx|Hx]]]; in_dslcSA Hx. }
      assert (ASTR4 : astr_okSA m4).
      { destruct ASTR2 as (sa & SA1 & SA2). exists sa. split; [| exact SA2].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.cb_keepA; [exact SA1|].
        intros x Hx. apply KZ4. in_dslcSA Hx. }
      assert (WM34 : wmono psegsAS m3 m4) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.wmono_grow psegsAS _ _ GR4).
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m4, c3, ((pq, A, t) :: LA).
      split; [reflexivity|]. split; [exact FRM0|].
      split.
      { refine (conj V4 (conj REL3 (conj WF3 (conj CH4 (conj SCR4 (conj HP4g (conj LR4 (conj AEF4 (conj SO4
                 (conj _ (conj _ (conj IB21 (conj _ (conj _ (conj ERR4 (conj UP4 (conj MI4 (conj STK4
                 (conj AUX4 (conj RT4' (conj SZ04 (conj SW4 (conj SZV4' (conj GS4 (conj VH4 _))))))))))))))))))))))))).
        - rewrite EP. exact PAY4.
        - rewrite EC. exact CFG4.
        - rewrite EC. exact IB22.
        - rewrite EP. exact IB23.
        - split; [split; [eapply penvA_m_zkeepSA with (m := m2) (m' := m4); eassumption
                          | eapply penvA_rng_mono; [exact FPLE2| exact PEN2r]]|].
          split; [rewrite ET; exact ERRV2|]. split; [rewrite ET; exact SYS4|]. split; [exact SBUF4|].
          split; [intros i g Hi Hg; rewrite zgrant_stepsSA; rewrite EH in Hg; exact (GZ2' i g Hi Hg)|].
          exact ASTR4. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_keepWA.rw_cells_agreeK; [exact FRM3|]. intros a Ha. apply E34; lia. }
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.presFA_transA; [exact PR02| exact PR24]|].
      split; [exact DI2|]. split; [exact (MFG pq t)|].
      split; [rewrite EH; exact KH|]. split; [rewrite ET; exact KT|]. split; [rewrite EB; exact KB|].
      split; [reflexivity|].
      split.
      { intros a Ha LF. destruct (KB03 a Ha LF) as [E1' W1'].
        split; [| intros WV; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.wmono_grow psegsAS _ _ GR4);
                  exact (W1' WV)].
        assert (LFO : ~ (A + 16 <= a < A + 16 + len) /\ ~ (sp - 4144 <= a < sp - 48)).
        { subst t. destruct LF as [(b & Hb & Hr)|[HD|(a' & (b & Hb & Hr) & ->)]].
          - pose proof (FRA b Hb) as Fb.
            pose proof (blk_belowSA AI F RNG m s LA LBL b HP Hb) as BB.
            clear - Hr Fb BB ALO ALS SPLO. split; lia.
          - unfold A_DSLC_LO, A_DSLC_HI in HD. clear - HD BA1 ALO ALS SPLO AL. split; lia.
          - pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & R2 & R3).
            pose proof (blk_belowSA AI F RNG m s LA LBL b HP Hb) as BB.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1.
            rewrite shadow_of_div. unfold SHB, HIGHMEM_LO in *.
            clear - Hr R1 BB BA1 ALO ALS SPLO AL AH. Z.div_mod_to_equations. split; lia. }
        destruct LFO as [LF1 LF2]. rewrite E34; [exact E1'| exact Ha| exact LF1| exact LF2]. }
      exists pq, A. split; [rewrite <- ZLl; reflexivity|]. split; [reflexivity|].
      split; [rewrite EA, KA, <- ZLl; reflexivity|]. split; [exact BQ4|].
      apply cstr_factsSA. lia.
  Qed.
End CstrSiteProofSA.
