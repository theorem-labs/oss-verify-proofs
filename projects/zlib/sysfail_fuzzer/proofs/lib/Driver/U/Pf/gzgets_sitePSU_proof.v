(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc EquivShared.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP SchedRepSU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzInHeapS GzLocaleP GzCallP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadFuel GzGetsM GzReadM GzReadRun GzRdSFuel SysState LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import gzgets_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_walk.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.



Local Ltac gzk_is_ar T :=
  lazymatch T with
  | @eq Z _ _ => idtac
  | @eq nat _ _ => idtac
  | @eq N _ _ => idtac
  | @eq bool _ _ => idtac
  | ?A <-> ?B => gzk_is_ar A; gzk_is_ar B
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  | le _ _ => idtac
  | lt _ _ => idtac
  | ge _ _ => idtac
  | gt _ _ => idtac
  | N.le _ _ => idtac
  | N.lt _ _ => idtac
  | False => idtac
  | not ?A => gzk_is_ar A
  | ?A /\ ?B => gzk_is_ar A; gzk_is_ar B
  | ?A \/ ?B => gzk_is_ar A; gzk_is_ar B
  end.
Local Ltac gzk_arith :=
  repeat match goal with
  | H : ?T |- _ => lazymatch type of T with Prop => tryif gzk_is_ar T then fail else clear H end
  end.
Local Ltac gzk_ar_goal G :=
  lazymatch G with
  | ?A -> ?B => gzk_is_ar A; gzk_ar_goal B
  | _ => gzk_is_ar G
  end.
Local Ltac klia := lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith; lia.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 


 
Section CallPre.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Lemma gzs_call_pre_lbl : forall (F : actxSU) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (sp D TICKS : Z) (ra : word) (fc : bv 32),
    suactx_ok F -> MemInvSUcNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> dinv d -> d_alloc_n d + TICKS < 2^31 ->
    0 <= D -> ac_lo F + D <= sp -> sp <= GzArmCallSU.gzarm_spU F -> sp mod 16 = 0 -> 0 <= TICKS <= ARM_TICKS_MAX ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP LibBlkMap.lbl_rel (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj)
      rauxv_ok RATP prelro_cells0 D TICKS m s d (ac_lb F ++ LA) LBL ra (Z_to_bv 64 sp) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F).
  Proof using Type.
    intros F d s m c LA LBL sp D TICKS ra fc AOK MI LBR DI RMT D0 DLO DHI SP16 TR RA FC LOC.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & RU).
    destruct AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (di_ids _ DI) as IDS.
    pose proof (vw_sched32 _ WF) as WS. pose proof (vw_alloc_n _ WF) as WA. pose proof (vw_cfg _ WF) as WC.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold GzArmCallSU.gzarm_spU, ARM_STACK_SU, ARM_TICKS_MAX, SU_DS_FRAME, SU_TR_FRAME in *.
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL _].
    assert (RT : 0 <= RATP < 2^64) by (unfold RATP; lia).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre,
      TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
    rewrite !(unsigned_lit sp) by lia. rewrite !(unsigned_lit RATP) by exact RT.
    replace (RATP + -164) with RERRNO by (unfold RATP, RERRNO; lia).
    split.
    - split; [rewrite <- app_assoc; exact HP|].
      split; [exact LBR|].
      split; [exact (proj2 IDS)|].
      split; [exact AUX|].
      split; [lia|].
      split; [split; [exact SYSC| split; [exact STL| split; [lia| split; [exact MEMI| split; [left; lia| unfold RATP; lia]]]]]|].
      split; [split; [exact ERR| split; unfold RERRNO; lia]|].
      split; [unfold SchedRepSU.sched_repSU; exact AEF|].
      split; [exact ALO| exact BRK].
    - split; [reflexivity|].
      split; [exact SP16|].
      split; [exact RA|].
      split; [exact FC|].
      split; [exact AB47|].
      split; [exact PRE|].
      split; [exact LOC|].
      split; [exact WS|].
      split; [lia|].
      split; [lia|].
      split; [exact WC|].
      exact IDS.
  Qed.
End CallPre.


 
 
 
Lemma gzs_disjoint : forall (W : list (Z * Z)) A n, Forall (fun iv => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
Proof. induction W as [|[l h] W IH]; cbn; intros A n HF; [exact I|]. inversion HF; subst. split; [assumption| apply IH; assumption]. Qed.

 
Lemma gzs_set_nthN_self : forall {A : Type} (l : list A) (n : N) (x0 : A), set_nthN n l (nthN n l x0) = l.
Proof.
  intros A l. induction l as [|x t IH]; intros n x0; cbn; [reflexivity|].
  destruct (n =? 0)%N; [reflexivity| rewrite IH; reflexivity].
Qed.
 
Lemma gzs_sd_h_self : forall d : DS, sd_h d (d_h d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

Section GzSiteProof.
  Context {rc : runConstT}.
  #[local] Abbreviation gz_defrep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
  #[local] Abbreviation gz_infrep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  #[local] Abbreviation gz_rhinv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  #[local] Abbreviation gz_whinv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LRF : LR_FRAME_lawSU librep.    
  #[local] Abbreviation MINVC := (MemInvSUc librep hp).

  

  Lemma gzs_p_range : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp -> LR_BLKS_lawSU librep ->
    forall F (d : DS) st m c (slot : N) (g : gzst) (hnv : Z),
      MINVC F d st m c -> dinv d -> (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := DslZlibS.K_GZ; h_p := Some (DslZlibS.ZO_gz g); h_n := hnv |} ->
      0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 248 <= ATOP.
  Proof.
    intros LRK LRB F d st m c slot g hnv MC DI HS HN.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & _).
    assert (HP0 : h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)) by (rewrite HN; reflexivity).
    destruct (LRK _ _ _ _ _ LR) as (_ & HI & _).
    destruct (HI slot g HS HP0) as (REP & _ & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (k & Lk & Ak & Sk) & _).
    destruct (LRB _ _ _ _ _ LR) as [PERM LREL].
    pose proof (di_ids _ DI) as [_ NDI].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND0.
    rewrite !map_app in ND0.
    apply GzInHeapS.nodup_app_split in ND0 as [_ ND1]. apply GzInHeapS.nodup_app_split in ND1 as [_ NDB].
    destruct (GzInHeapS.gz_in_heap_slotS d (ac_lb F ++ LA) LBL slot g HP0 NDI PERM LREL NDB) as (_ & INH & _).
    assert (IS : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
    destruct (INH _ IS) as (k' & Lk' & Ink').
    rewrite Lk in Lk'. injection Lk' as <-.
    rewrite <- app_assoc in Ink'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ink') as (Q1 & _ & _ & Q4 & _).
    lia.
  Qed.

   
  Lemma gzs_presS_stk : forall F (W : Z -> Prop) st LA LBL m m' lo hi,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
    ac_lo F <= lo -> hi <= ac_sp F - SU_DS_FRAME -> presSU F W m m'.
  Proof.
    intros F W st LA LBL m m' lo hi HP AOK MU WM LO HI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclientSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, SU_V_OFF, SU_DS_FRAME in *.
    cbn [outside]. split; [| exact I].
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5). lia.
    - lia.
  Qed.

  

  Lemma gzs_minvc_stk : forall F (d : DS) st m m' c lo hi,
    suactx_ok F -> MINVC F d st m c ->
    munch [(lo, hi)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> ac_lo F <= lo -> hi <= ac_sp F - SU_DS_FRAME ->
    stk psegsUS m' (ac_lo F) (ac_sp F) ->
    MINVC F d st m' c.
  Proof.
    intros F d st m m' c lo hi AOK MC MU WM MI' LO HI ST'.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & RU).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_blocks_of _ _ _ _ CH) as ABO.
    assert (WB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow [(lo, hi)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME in *; lia| apply Forall_nil]. }
    assert (CEND : ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (unfold zlength in *; lia).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply gzs_disjoint.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME in *; lia| apply Forall_nil]. }
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    exists LA, LBL.
    split; [exact V'|]. split; [exact REL|]. split; [exact WF|].
    split. { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| reflexivity| exact HP| | exact MU| exact WM| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split; [exact CB|].
    split. { apply (LRF m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena in Hb.
                 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_outside; [exact WB| lia]. }
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite EquivShared.to_bytes_length. lia. }
    split. { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite EquivShared.to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]. }
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.sbufs_cellsSU_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [| split; [exact (proj1 RU)|]].
    2: { destruct (proj2 RU) as (sa & SA1 & SA2). exists sa. split; [| exact SA2].
         assert (CSA : Z.of_nat (cells_size [Cells.CB 40001 sa]) = 40001) by (vm_compute; reflexivity).
         unfold SU_SC_ASTR in SA1 |- *. eapply rw_cells_transport; [exact SA1| exact MU| exact WM|].
         eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint; [exact WB|].
         rewrite CSA. lia. }
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

   
  Lemma gzs_stk_back : forall F m m1 sp (cs : list cell),
    stk psegsUS m (ac_lo F) (sp + -96) -> stk psegsUS m sp (ac_sp F) -> ac_lo F <= sp + -96 -> sp <= ac_sp F ->
    munch [(sp + -96, sp)] m m1 -> wmono psegsUS m m1 -> rw_cells psegsUS m1 (sp + -96) cs -> Z.of_nat (cells_size cs) = 96 ->
    stk psegsUS m1 (ac_lo F) (ac_sp F).
  Proof.
    intros F m m1 sp cs S96 SHI L1 L2 MU WM FR SZ.
    assert (S0 : stk psegsUS m1 (ac_lo F) (sp + -96)) by (eapply stk_transport_disjoint; [exact S96| exact MU| exact WM| cbn; lia]).
    pose proof (stk_release psegsUS m1 (ac_lo F) (sp + -96) _ S0 FR ltac:(lia)) as X. rewrite SZ in X.
    replace (sp + -96 + 96) with sp in X by lia.
    assert (S1 : stk psegsUS m1 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SHI| exact MU| exact WM| cbn; lia]).
    exact (stk_merge _ _ _ _ _ X S1 ltac:(lia)).
  Qed.


   
  Definition gzs_go_case : Prop :=
    forall (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (hnv : Z) (g : gzst)
           (len : Z) (io : list byte)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      let SPD := ac_sp F - SU_DS_FRAME in
      suactx_ok F -> MemInvSUc librep hp F d st m c -> dinv d -> arm_room d ->
      (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := DslZlibS.K_GZ; h_p := Some (DslZlibS.ZO_gz g); h_n := hnv |} ->
      GzHandleSU.gz_ptrU (nthN slot (pws c) 0) -> GzBoundS.gz_bndU g ->
      GzBoundS.gz_runU (DState.d_steps d - 1) g ->
      (GzStateS.gz_mode g = GzStateS.GZ_READ -> GzStateS.gz_size g = 0 ->
         GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0) ->
      (GzStateS.gz_mode g = GzStateS.GZ_READ ->
         GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
         /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
         /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 ->
             GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)) ->
      errno_addr (Z_to_bv 64 RATP) mod 4 = 0 ->
      rw_cells psegsUS m SU_SC_IO [CB 32769 io] ->
      0 <= len <= 32769 ->
      ac_lo F + GZGETS_STACK_SU <= SPD -> frm0 fc ->
      GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
      (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d)) (gz_fd g) <> None ->
         SysState.s_size (DslZlibS.zt_sys (DState.d_t d)) <= GzReadM.GZ_RD_FILE_MAX) ->
      - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d) < 2 ^ 31 ->
      SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
      0 < len -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
      (gz_err g = 0 \/ gz_err g = -5 \/ gz_again g <> 0 \/ gz_have g <> 0) ->
      forall f sf : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      implM psegsUS
        (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
           (fun hk => GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h)
                        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
                        hk sf f len g) d) st
        (fun r st' ms' => let '(res, d') := r in let '(out, g') := res in
           exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (io' : list byte),
             ms' = MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
             /\ a0 = (match out with None => wz 0 | Some _ => wz SU_SC_IO end)
             /\ MemInvSUc librep hp F
                  (sd_h d' (set_nthN slot (d_h d') {| h_kind := DslZlibS.K_GZ; h_p := Some (DslZlibS.ZO_gz g');
                                                     h_n := hnv |})) st' m' c
             /\ presSU F (winArmSU F) m m'
             /\ rw_cells psegsUS m' SU_SC_IO [CB 32769 io']
             /\ (match out with
                 | None => forall a, SU_SC_IO <= a < SU_SC_IO + Z.max len 1 -> m' (wz a) = m (wz a)
                 | Some l => bytes_at psegsUS m' SU_SC_IO (to_bytes l)
                 end))
        (MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz SU_SC_IO)
                 (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz AddrUS.f_gzgets) fc None m (seg_rom psegsUS)).

  Hypothesis LRK : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LRR : LR_REFILE_GZ_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep.
  Hypothesis LRZ : LR_ZTINV_lawSU librep.
  Hypothesis LRB : LR_BLKS_lawSU librep.
  Local Ltac wzU := unfold MallocRep.wz, KLink.wz in *.

  Lemma gzs_body_of_go : gzs_go_case -> gzgets_sitePSU_body librep hp.
  Proof using LRF LRK LRB.
    intros GO. unfold gzs_go_case in GO.
    unfold gzgets_sitePSU_body.
    intros F d st m c slot hnv g len io x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
           x30 x31 FR fc.
    cbv zeta. intros AOK MC DI ROOM HS HN PTR BU RU SZ0 RDG ERRA IO LEN STK FC LOC F2 ERRR SWF f sf Hf Hsf.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    pose proof (gzs_p_range LRK LRB F d st m c slot g hnv MC DI HS HN) as [P0 PA].
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MC as (LA & LBL & _ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & ST & _).
    assert (SPR : 2^40 <= SPD < 2^47) by (unfold SPD, SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *; lia).
    assert (SP16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
     
    destruct (stk_split psegsUS m (ac_lo F) SPD (ac_sp F) ST ltac:(unfold SPD, SU_DS_FRAME, GZGETS_STACK_SU in *; lia)) as [STL STH].
    unfold GZGETS_STACK_SU in STK.
    carve_frame 96%nat STL.
    wzU.
    match goal with |- implM _ _ _ ?Q _ => set (POST := Q) end.
     
    assert (KN : forall (m' : mem) (a1' a2' : word) (cs : list cell),
               munch [(SPD + -96, SPD)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
               rw_cells psegsUS m' (SPD + -96) cs -> Z.of_nat (cells_size cs) = 96 ->
               POST ((None, g), d) st (MS (mkR x1 (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
                                              (Z_to_bv 64 0) a1' a2' x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                                              x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsUS))).
    { intros m' a1' a2' cs MU WM MI' FRC SZ. unfold POST. cbv beta iota.
      exists x5, x6, x7, (Z_to_bv 64 0), a1', a2', x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m', io.
      split; [reflexivity|]. split; [exact FC|]. split; [reflexivity|].
      assert (STK' : stk psegsUS m' (ac_lo F) (ac_sp F)).
      { eapply (gzs_stk_back F m m' SPD cs); [exact STL| exact STH| unfold SPD, SU_DS_FRAME in *; lia| unfold SPD, SU_DS_FRAME; lia
                                             | exact MU| exact WM| exact FRC| exact SZ]. }
      split.
      { rewrite <- HN, gzs_set_nthN_self, gzs_sd_h_self.
        eapply (gzs_minvc_stk F d st m m' c (SPD + -96) SPD AOK MC MU WM MI'); [lia| unfold SPD; lia| exact STK']. }
      split.
      { eapply (gzs_presS_stk F (winArmSU F) st LA LBL m m' (SPD + -96) SPD HP AOK MU WM); [lia| unfold SPD; lia]. }
      split.
      { eapply rw_cells_transport; [exact IO| exact MU| exact WM|]. apply gzs_disjoint.
         
        assert (CS : Z.of_nat (cells_size [CB 32769 io]) = 32769) by (vm_compute; reflexivity).
        apply Forall_cons; [cbn [fst snd]; left; unfold SU_SC_IO; unfold SPD, SU_DS_FRAME in *; lia| apply Forall_nil]. }
      intros a Ha. apply MU. rewrite unsigned_lit by (unfold SU_SC_IO in Ha; lia).
      cbn [outside]. split; [| exact I]. unfold SU_SC_IO in Ha. unfold SPD, SU_DS_FRAME in *. lia. }
    assert (IO0 : bv_unsigned (Z_to_bv 64 SU_SC_IO) <> 0) by (rewrite unsigned_lit by (unfold SU_SC_IO; lia); unfold SU_SC_IO; lia).
    destruct (Z.eq_dec len 0) as [L0|L0].
    -  
      subst len.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (@None (list Z), g) d st _ _)).
      unfold retD. apply Monad.implM_ret.
      eapply (gzgets_sitePSU_walk.gzw1_len0 _ SPD (nthN slot (pws c) 0) junk m FR fc x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                x5 x6 x7 x8 x9 (Z_to_bv 64 SU_SC_IO) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [ exact SP16 | exact SPR | exact MEMI | first [solve [clear - P0 PA AH; lia] | lia] | exact IO0 | exact FR0 | ].
      intros m' MU WM MI' FRC.
      apply evt_done. exact (KN m' (Z_to_bv 64 SU_SC_IO) (Z_to_bv 64 0) _ MU WM MI' FRC eq_refl).
    -  
      assert (LP : 0 < len < 2^31) by lia.
      pose proof MC as (LA' & LBL' & _ & _ & _ & _ & _ & _ & _ & LR & _).
      assert (HP0 : h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)) by (rewrite HN; reflexivity).
      destruct (LRK _ _ _ _ _ LR) as (_ & HI & _).
      destruct (HI slot g HS HP0) as (REP & RINV & WINV).
      destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & Lp1 & Lp2 & Lp3 & Lp4 & RG & _ & _ & HMODE & _).
      pose proof RG as (RHv & _ & _ & _ & _ & _ & _ & _ & _ & RAg & _ & _ & _ & _ & _ & _ & _ & _ & REr & _ & _).
      unfold gz_u32, gz_s32 in RHv, RAg, REr.
      assert (CSG : Z.of_nat (cells_size (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 248)
        by (vm_compute; reflexivity).
       
      assert (HcT : forall m', munch [(SPD + -96, SPD)] m m' -> wmono psegsUS m m' ->
                    rw_cells psegsUS m' (nthN slot (pws c) 0)
                      (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
      { intros m' MU WM. eapply rw_cells_transport; [exact Hc| exact MU| exact WM|]. apply gzs_disjoint.
        apply Forall_cons; [cbn [fst snd]; left; gzk_arith; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| apply Forall_nil]. }
      destruct HMODE as [HMR | HMW].
      +  
        destruct (Z.eq_dec (gz_err g) 0) as [E0|E0]; [(apply (GO F d st m c slot hnv g len io x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc); try assumption; try exact (proj1 LP); first [left; assumption | right; left; assumption | right; right; left; assumption | right; right; right; assumption])|].
        destruct (Z.eq_dec (gz_err g) (-5)) as [E5|E5]; [(apply (GO F d st m c slot hnv g len io x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc); try assumption; try exact (proj1 LP); first [left; assumption | right; left; assumption | right; right; left; assumption | right; right; right; assumption])|].
        destruct (Z.eq_dec (gz_again g) 0) as [EAg|EAg]; [|(apply (GO F d st m c slot hnv g len io x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc); try assumption; try exact (proj1 LP); first [left; assumption | right; left; assumption | right; right; left; assumption | right; right; right; assumption])].
        destruct (Z.eq_dec (gz_have g) 0) as [EH|EH]; [|(apply (GO F d st m c slot hnv g len io x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc); try assumption; try exact (proj1 LP); first [left; assumption | right; left; assumption | right; right; left; assumption | right; right; right; assumption])].
         
        unfold GzGetsM.gzgets_m.
        replace (len <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (gz_mode g =? GZ_READ) with true by (rewrite HMR; symmetry; apply Z.eqb_refl).
        replace (gz_err g =? ZIface.Z_OK) with false by (symmetry; apply Z.eqb_neq; unfold ZIface.Z_OK; exact E0).
        replace (gz_err g =? ZIface.Z_BUF_ERROR) with false by (symmetry; apply Z.eqb_neq; unfold ZIface.Z_BUF_ERROR; exact E5).
        replace (gz_again g =? 0) with true by (rewrite EAg; reflexivity).
        replace (gz_have g =? 0) with true by (rewrite EH; reflexivity).
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (@None (list Z), g) d st _ _)).
        unfold retD. apply Monad.implM_ret.
        eapply (gzgets_sitePSU_walk.gzw1_go _ SPD (nthN slot (pws c) 0) len junk m FR fc x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                  x5 x6 x7 x8 x9 (Z_to_bv 64 SU_SC_IO) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
          [ exact SP16 | exact SPR | exact MEMI | first [solve [clear - P0 PA AH; lia] | lia] | exact (proj2 PTR) | exact IO0
          | exact LP | exact FR0 | ].
        intros m' MU WM MI' FRC a0'.
        eapply (gzgets_sitePSU_walk.gzw2_serr _ SPD (nthN slot (pws c) 0) m' FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                  pad1 pad2 zr1 zr2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26);
          [ exact SPR | exact MI' | first [solve [clear - P0; lia] | lia] | first [solve [clear - PA AH; lia] | lia] | exact FRC | exact (HcT m' MU WM) | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4
          | exact HMR | exact REr | exact RAg | exact E5 | exact E0 | exact EAg | exact EH | ].
        intros a1'. apply evt_done. exact (KN m' a1' (Z_to_bv 64 len) _ MU WM MI' FRC eq_refl).
      +  
        unfold GzGetsM.gzgets_m.
        replace (len <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (gz_mode g =? GZ_READ) with false by (rewrite HMW; reflexivity).
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (@None (list Z), g) d st _ _)).
        unfold retD. apply Monad.implM_ret.
        eapply (gzgets_sitePSU_walk.gzw1_go _ SPD (nthN slot (pws c) 0) len junk m FR fc x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                  x5 x6 x7 x8 x9 (Z_to_bv 64 SU_SC_IO) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
          [ exact SP16 | exact SPR | exact MEMI | first [solve [clear - P0 PA AH; lia] | lia] | exact (proj2 PTR) | exact IO0
          | exact LP | exact FR0 | ].
        intros m' MU WM MI' FRC a0'.
        eapply (gzgets_sitePSU_walk.gzw2_wr _ SPD (nthN slot (pws c) 0) m' FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                  pad1 pad2 zr1 zr2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26);
          [ exact SPR | exact MI' | first [solve [clear - P0; lia] | lia] | first [solve [clear - PA AH; lia] | lia] | exact FRC | exact (HcT m' MU WM) | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4
          | exact HMW | ].
        intros a1'. apply evt_done. exact (KN m' a1' (Z_to_bv 64 len) _ MU WM MI' FRC eq_refl).
  Qed.
End GzSiteProof.
