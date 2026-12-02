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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA A_nsiteA RelroLawsAS ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A27_fw_stmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Lemma fw_out27 : forall (W : list (Z * Z)) lo hi x,
  Forall (fun iv : Z * Z => lo <= fst iv /\ fst iv <= snd iv /\ snd iv <= hi) W -> ~ (lo <= x < hi) -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros lo hi x HW Hx; cbn [outside]; [exact I|].
  inversion HW as [|? ? H0 H1]; subst. cbn [fst snd] in H0. split; [lia| exact (IH lo hi x H1 Hx)].
Qed.

 
Lemma head_lib_arena27 : forall (b : ablk3) (L : list ablk3), (4 <= length (b :: L))%nat ->
  In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA (b :: L)).
Proof.
  intros b L H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA. cbn [length] in *.
  replace (S (length L) - 3)%nat with (S (length L - 3)) by lia. cbn [firstn]. left. reflexivity.
Qed.

 
Lemma head_neq27 : forall (l0 l1 l2 : list ablk3) (fk : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (h b : ablk3),
  List.NoDup (map to_ablock (l0 ++ h :: l1 ++ l2) ++ fk) -> In b (l1 ++ l2) -> to_ablock b <> to_ablock h.
Proof.
  intros l0 l1 l2 fk h b ND IB E.
  first [ solve [
    rewrite map_app in ND; cbn [map] in ND; rewrite <- app_assoc in ND; cbn [app] in ND;
    apply List.NoDup_remove_2 in ND; apply ND;
    apply in_or_app; right; apply in_or_app; left; rewrite <- E; apply in_map; exact IB ] ].
Qed.

Section FwPf27.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).

   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL (b : DS) (p : aptrA) A n,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena b ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h b ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t b ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks b ->
      librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
   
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
  Hypothesis ACI_SYS : exists iv, In iv CI
                                  /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent
                                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent <= snd iv.

  Lemma fw27A : SA_A27_fw_stmt.FW27_stmt librep hp AI.
  Proof.
    unfold SA_A27_fw_stmt.FW27_stmt.
    intros F RNG d d0 s m m' c LA0 LBL errv p A k W MO AOK LRo EA EH ET EB WIN MU WM MI'.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN & ERRV & SYS & SB & GZ & ASTR).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
     
    assert (INH : In (to_ablock (p, A, k)) (map to_ablock (ac_lb F ++ ((p, A, k) :: LA0) ++ LBL) ++ ac_fk F)).
    { apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP INH)
      as (NR & (BK & B0 & BT & BM) & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    assert (OUT : forall x, ~ (A + 16 <= x < A + k) -> outside W x) by (intros x; exact (fw_out27 W (A + 16) (A + k) x WIN)).
     
    assert (KLOW : forall x, 0 <= x < A + 16 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' x).
    { intros x Hx.
      assert (Ex : m' (Mem.wa x) = m (Mem.wa x)) by (apply MU; rewrite Mem.wa_unsigned by lia; apply OUT; lia).
      split; [unfold Mem.mrd; rewrite Ex; reflexivity| intros Y; apply WM; exact Y]. }
    assert (DJLOW : forall a n, 0 <= a -> 0 <= n -> a + n <= A + 16 -> disjoint_from W a n).
    { intros a n H1 H2 H3. clear - WIN H1 H2 H3. induction W as [|[l h] W IH]; cbn [disjoint_from]; [exact I|].
      inversion WIN as [|? ? X0 X1]; subst. cbn [fst snd] in X0. split; [left; lia| exact (IH X1)]. }
     
    assert (HP' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s)
                    (map to_ablock (ac_lb F ++ ((p, A, k) :: LA0) ++ LBL) ++ ac_fk F) m').
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP | exact MU | exact WM |].
      eapply Forall_impl; [| exact WIN]. intros [l h] (H1 & H2 & H3). cbn [fst snd] in *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_range. right. left.
      exists (to_ablock (p, A, k)). split; [exact INH| cbn; lia]. }
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (ABO0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_blocks_ofA d0 LA0).
    { first [ solve [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_chain_blocks_ofA _ _ _ _ CH) as X;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_blocks_ofA in X |- *; rewrite EA in X;
                      cbn [map fst] in X; injection X as E; exact E ] ]. }
    assert (OTHER : forall b a, In b (LA0 ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b -> ~ (A + 16 <= a < A + k)).
    { intros b a IB Ha Hin.
      first [ solve [ pose proof (head_neq27 (ac_lb F) LA0 LBL (ac_fk F) (p, A, k) b ND IB) as NE;
                      assert (INB' : In (to_ablock b) (map to_ablock (ac_lb F ++ ((p, A, k) :: LA0) ++ LBL) ++ ac_fk F))
                        by (apply in_or_app; left; apply in_map; apply in_or_app; right; right; exact IB);
                      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INB' INH NE) as DJ;
                      destruct b as [[pb Ab] nb]; cbn in DJ, Ha; unfold ab3_addr, ab3_size in Ha; cbn in Ha; lia ] ]. }
    assert (LRo' : librep m' d0 (pws c) LA0 LBL).
    { apply (LR_FRAME m m' d0 (pws c) LA0 LBL LRo); [| exact ABO0]. intros a Ha HAD.
      split; [| intros Y; apply WM; exact Y]. apply MU. rewrite Mem.wa_unsigned by lia. apply OUT.
      destruct HAD as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - exact (OTHER b a ltac:(apply in_or_app; right; exact Hb) Hr).
      - exact (OTHER b a ltac:(apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_lib_arenaA; exact Hb) Hr).
      - first [ solve [ unfold A_DSLC_LO, A_DSLC_HI in Hd; lia ] ].
      - first [ solve [
          assert (HB : exists b, In b (LA0 ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
            by (destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply in_or_app;
                [right; exact Hb| left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_lib_arenaA; exact Hb]);
          destruct HB as (b & Hb & Hr);
          assert (INB'' : In (to_ablock b) (map to_ablock (ac_lb F ++ ((p, A, k) :: LA0) ++ LBL) ++ ac_fk F))
            by (apply in_or_app; left; apply in_map; apply in_or_app; right; right; exact Hb);
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INB'') as (BB0 & BB1 & BB2);
          destruct b as [[pb Ab] nb]; cbn in BB0, BB1, BB2; unfold ab3_addr, ab3_size in Hr; cbn in Hr;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BB0;
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div by lia; unfold SHB;
          Z.div_mod_to_equations; lia ] ]. }
    assert (LR' : librep m' d (pws c) ((p, A, k) :: LA0) LBL) by exact (LR_ARENA m' d (pws c) LA0 LBL d0 p A k EA EH ET EB LRo').
    split; [| exact LRo'].
     
    assert (MCK : ZdKillCloseAS.minvc_close_killA_stmt librep hp AI).
    { eapply ZdKillCloseAS.minvc_close_killA; eassumption. }
    unfold ZdKillCloseAS.minvc_close_killA_stmt in MCK.
    first [ (eapply (MCK librep F RNG RNG d d s s m m' c ((p, A, k) :: LA0) LBL LBL errv (ac_sp F) (fun a => A + 16 <= a < A + k))) ].
    - exact AOK.
    - exact MO.
    - first [ solve [ unfold ARM_STACK_A in *; lia ] ].
    - first [ lia ].
    - first [ solve [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le;
                      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl ] ].
    - intros a Ha _ NX. cbv beta in NX.
      assert (Ex : m' (Mem.wa a) = m (Mem.wa a)) by (apply MU; rewrite Mem.wa_unsigned by lia; apply OUT; exact NX).
      split; [exact Ex| intros Y; apply WM; exact Y].
    - intros a Ha. cbv beta in Ha. left. exists (p, A, k). split.
      + first [ solve [ apply head_lib_arena27;
                        destruct SCR as (_ & _ & _ & _ & LAx & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _);
                        rewrite ELA, length_app; cbn [length]; lia ] ].
      + first [ solve [ unfold ab3_addr, ab3_size; cbn; lia ] ].
    - exact HP'.
    - reflexivity.
    - first [ solve [ destruct AEF as (Q1 & Q2 & Q3 & (rest & LRr & Q4)); unfold PAEF_BLOCK, PAEF_EXT in *;
                      split; [| split; [| split]];
                      [ eapply rw_cells_transport; [exact Q1| exact MU| exact WM| apply DJLOW; cbn; lia]
                      | eapply rw_cells_transport; [exact Q2| exact MU| exact WM| apply DJLOW; cbn; lia]
                      | eapply rw_cells_transport; [exact Q3| exact MU| exact WM| apply DJLOW; cbn; lia]
                      | exists rest; split; [exact LRr|]; eapply rw_cells_transport; [exact Q4| exact MU| exact WM|];
                        match goal with |- disjoint_from _ _ ?n => replace n with 4096 by reflexivity end;
                        apply DJLOW; lia ] ] ].
    - exact MI'.
    - first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP' RTC) ].
    - first [ solve [ eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|];
                      clear - WIN BK AOK ATL ATH ALO ALS TOP;
                      induction W as [|[l h] W IH]; cbn [disjoint_from]; [exact I|];
                      inversion WIN as [|? ? X0 X1]; subst; cbn [fst snd] in X0; split; [right; unfold ARM_STACK_A in *; lia| exact (IH X1)] ] ].
    - exact REL.
    - exact WF.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact LR'.
    - first [ solve [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteA.sys_cells_keep_regionA; [exact SYS|];
                      intros x Hx; apply KLOW; destruct ACI_SYS as (iv & IN & L & H);
                      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI;
                      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI; lia ] ].
    - first [ solve [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteA.sbufs_cellsA_keep_regionA; [exact SB|];
                      intros x Hx; apply KLOW; destruct ACI_DSLC as (iv & IN & L & H);
                      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI;
                      assert (DIO1 : A_DSLC_LO <= AddrAS.d_sc_io) by (unfold A_DSLC_LO; intro X; vm_compute in X; discriminate X);
                      assert (DIO2 : AddrAS.d_sc_io + 32769 <= A_DSLC_HI) by (unfold A_DSLC_HI; intro X; vm_compute in X; discriminate X);
                      assert (DFI1 : A_DSLC_LO <= AddrAS.d_sc_file) by (unfold A_DSLC_LO; intro X; vm_compute in X; discriminate X);
                      assert (DFI2 : AddrAS.d_sc_file + 65536 <= A_DSLC_HI) by (unfold A_DSLC_HI; intro X; vm_compute in X; discriminate X);
                      assert (DAS1 : A_DSLC_LO <= AddrAS.d_sc_astr) by (unfold A_DSLC_LO; intro X; vm_compute in X; discriminate X);
                      assert (DAS2 : AddrAS.d_sc_astr + 40001 <= A_DSLC_HI) by (unfold A_DSLC_HI; intro X; vm_compute in X; discriminate X);
                      assert (DSW1 : A_DSLC_LO <= AddrAS.d_ser_win) by (unfold A_DSLC_LO; intro X; vm_compute in X; discriminate X);
                      assert (DSW2 : AddrAS.d_ser_win + 32768 <= A_DSLC_HI) by (unfold A_DSLC_HI; intro X; vm_compute in X; discriminate X);
                      lia ] ].
    - exact GZ.
  Qed.
End FwPf27.
