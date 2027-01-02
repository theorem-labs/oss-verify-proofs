(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Definition SAU_K_NOTE_FAIL : Z := (addr! (AddrAUS.f_target_run + 0x7d0)).    
Definition SAU_K_R_SHORT : Z := (addr! (AddrAUS.f_target_run + 0x7d8)).      
Definition SAU_K_TDA : Z := (addr! (AddrAUS.f_target_run + 0xad8)).          
Definition SAU_K_R_TDA : Z := (addr! (AddrAUS.f_target_run + 0xae8)).        
Definition SAU_K_TCL : Z := (addr! (AddrAUS.f_target_run + 0xb3c)).          
Definition SAU_K_R_TCL : Z := (addr! (AddrAUS.f_target_run + 0xb50)).        
Definition SAU_K_TV1 : Z := (addr! (AddrAUS.f_target_run + 0xb8c)).          
Definition SAU_K_NOTE_CALL : Z := (addr! (AddrAUS.f_target_run + 0xb94)).    

Section VkitSAU.
  Context {rc : runConstT}.

   
  Lemma trSAU_Nfail : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_K_R_SHORT) x5 x6 x7 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x20 x22 x24
                               x28 x29 x30 x31)
                   FR (wz SAU_DSL_VNOTE) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                   FR (wz SAU_K_NOTE_FAIL) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold lregsSAU in *. unfold SAU_K_NOTE_FAIL, SAU_K_R_SHORT, SAU_DSL_VNOTE in *.
    zstep. zstep. exact K.
  Qed.

   
  Lemma trSAU_Rshort : forall (RNG : footprint) (Q : machine_state -> Prop) (R FR : bvmap 5 word) (fc : bv 32)
      (m : word -> option byte),
    evtF psegsAUS RNG Q (MS R FR (wz SAU_FAIL_TAIL) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS R FR (wz SAU_K_R_SHORT) fc None m (seg_rom psegsAUS)).
  Proof. intros RNG Q R FR fc m K. unfold SAU_K_R_SHORT, SAU_FAIL_TAIL in *. zstep. exact K. Qed.

   
  Lemma trSAU_TDA : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_K_R_TDA) x5 x6 x7 (wz (V_A F)) x11 x22 x20 x14 x15 x16 x17 x20 x22 x24
                               x28 x29 x30 x31)
                   FR (wz SAU_DSL_VNOTE) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                   FR (wz SAU_K_TDA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold lregsSAU in *. unfold SAU_K_TDA, SAU_K_R_TDA, SAU_DSL_VNOTE in *.
    zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma trSAU_Rtda : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE want got : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x28 x29 x30 x31 : word),
    0 <= want < 2^64 -> 0 <= got < 2^64 ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz want) (wz got) x24 x28 x29 x30 x31)
                   FR (wz (if got =? want then SAU_JOIN else SAU_FAIL_TAIL)) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz want) (wz got) x24 x28 x29 x30 x31)
                   FR (wz SAU_K_R_TDA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros WR GR K. unfold lregsSAU in *. unfold SAU_K_R_TDA, SAU_JOIN, SAU_FAIL_TAIL in *.
    zstep. destruct (Z.eqb_spec got want) as [E|NE].
    - brF_t Br. clear Br. exact K.
    - brF_f Br. clear Br. zstep. exact K.
  Qed.

   
  Lemma trSAU_TCL : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_K_R_TCL) x5 x6 x7 (wz (V_A F)) x11 x22 x20 x24 x15 x16 x17 x20 x22 x24
                               x28 x29 x30 x31)
                   FR (wz SAU_DSL_VNOTE) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                   FR (wz SAU_K_TCL) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold lregsSAU in *. unfold SAU_K_TCL, SAU_K_R_TCL, SAU_DSL_VNOTE in *.
    zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma trSAU_Rtcl : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE a b : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31 : word),
    0 <= a < 2^64 -> 0 <= b < 2^64 ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz a) x22 (wz b) x28 x29 x30 x31)
                   FR (wz (if a =? b then SAU_JOIN else SAU_FAIL_TAIL)) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz a) x22 (wz b) x28 x29 x30 x31)
                   FR (wz SAU_K_R_TCL) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros AR BR K. unfold lregsSAU in *. unfold SAU_K_R_TCL, SAU_JOIN, SAU_FAIL_TAIL in *.
    zstep. destruct (Z.eqb_spec a b) as [E|NE].
    - brF_t Br. clear Br. exact K.
    - brF_f Br. clear Br. zstep. exact K.
  Qed.

   
  Lemma trSAU_TV1 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_FAIL_TAIL) x5 x6 x7 (wz (V_A F)) x11 x22 x13 x14 x15 x16 x17 x20 x22 x24
                               x28 x29 x30 x31)
                   FR (wz SAU_DSL_VNOTE) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                   FR (wz SAU_K_TV1) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold lregsSAU in *. unfold SAU_K_TV1, SAU_FAIL_TAIL, SAU_DSL_VNOTE in *.
    zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma trSAU_Ncall : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_FAIL_TAIL) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24
                               x28 x29 x30 x31)
                   FR (wz SAU_DSL_VNOTE) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                   FR (wz SAU_K_NOTE_CALL) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold lregsSAU in *. unfold SAU_K_NOTE_CALL, SAU_FAIL_TAIL, SAU_DSL_VNOTE in *.
    zstep. exact K.
  Qed.
End VkitSAU.

Section MadvSAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  

  Lemma minv_advanceSAU : forall F K SPE RNG (d : DS) st m m' s sv (c : vmc) pc' W LOW,
    spctx_okSAU F K SPE -> sprivSAU F SPE s sv m -> dconstSAU K d -> MemInvAc librep hp AI F RNG d st m c ->
    d_pc d <= pc' <= d_fe d ->
    VAT psegsAUS m' (V_A F) (set_pc c pc') -> munch W m m' -> wmono psegsAUS m m' ->
    win_vs F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_sp F ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) ->
    MemInvA librep hp AI F RNG (sd_pc d pc') st m' /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m'
    /\ dconstSAU K (sd_pc d pc') /\ vm_wf (sd_pc d pc').
  Proof.
    intros F K SPE RNG d st m m' s sv c pc' W LOW SP SPR DC MC PCR V' MU WM HW HL1 HL2 MI' ST'.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _).
    assert (GZ : forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g).
    { clear - MO. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d pc') (set_pc c pc')) by vm_rel_fromA REL.
    assert (WF2 : vm_wf (sd_pc d pc')) by (destruct WF; constructor; dvcbnA; try assumption; lia).
    destruct (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d (sd_pc d pc') st m m' s sv
                c (set_pc c pc') LA LBL errv W LOW SP MO SPR MU WM MI' ST' HW HL1 HL2 V' REL2 WF2
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl GZ) as (M1 & M2 & M3).
    split; [exact M1| split; [exact M2| split; [exact M3| split; [exact DC| exact WF2]]]].
  Qed.
End MadvSAU.

 
Lemma amem_shadow_apartSAU : forall a n b k, amem_rng a n -> amem_rng b k -> 0 < n ->
  shadow_of a + Z.of_nat (nshz a n) <= b \/ b + k <= shadow_of a.
Proof.
  intros a n b k HA HB HN.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by (unfold amem_rng, HIGHMEM_LO in HA; lia).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
  unfold amem_rng, SHB, HIGHMEM_LO in *. change (2 ^ 47) with 140737488355328 in *.
  destruct HA as [HA|HA]; destruct HB as [HB|HB]; Z.div_mod_to_equations; lia.
Qed.

Section VopCtxSAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Definition vop_ctxSAU (F : actxA) (RNG : footprint) (v : vmc) (payload : list byte) (m : word -> option byte)
      : Prop :=
    AddrAUS.img_hi <= V_A F /\ V_A F + VSIZE <= 2^64 /\ V_A F mod 8 = 0
    /\ VAT psegsAUS m (V_A F) v /\ vmc_wf v /\ mem_inv psegsAUS m /\ rng RNG (V_A F) VSIZE
    /\ u8ro psegsAUS m (mv_prog v) payload /\ Z.of_nat (length payload) = mv_prog_len v
    /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
    /\ shz0 psegsAUS m (mv_prog v) (mv_prog_len v) /\ amem_rng (mv_prog v) (mv_prog_len v)
    /\ rng RNG (mv_prog v) (mv_prog_len v)
    /\ rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v)))
    /\ (mv_prog v + mv_prog_len v <= V_A F \/ V_A F + VSIZE <= mv_prog v)
    /\ (shadow_of (mv_prog v) + Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) <= V_A F
        \/ V_A F + VSIZE <= shadow_of (mv_prog v))
    /\ shz0 psegsAUS m (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ (shadow_of (V_A F) + Z.of_nat (nshz (V_A F) VSIZE) <= V_A F \/ V_A F + VSIZE <= shadow_of (V_A F))
    /\ shbase_ok psegsAUS m
    /\ 0 < mv_prog v /\ mv_prog v + mv_prog_len v <= ac_lo F
    /\ rng RNG (ac_lo F) (ac_sp F - ac_lo F).

  

  Lemma vop_ctx_ofSAU : forall F K SPE RNG (d : DS) st m c,
    spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c -> 0 < zlength (d_prog d) ->
    vop_ctxSAU F RNG c (to_bytes (d_prog d)) m /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d.
  Proof.
    intros F K SPE RNG d st m c SP FP MC LP.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSAU F K SPE SP.
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof SP as (_ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & PBY & CBY & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (V_apart_blk AI F 0 RNG st LA LBL m HP (actx_okA_site F AOK) (ac_buf F) HbL) as VBUF.
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH) as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG & ASH).
    rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, LP, BUF2, BUF3, IB2, IB3, E2.
    assert (PB : u8ro psegsAUS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (SZP : shz0 psegsAUS m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply (shz0_of_ablock_full psegsAUS m Ab nb).
      1: exact ASH. 1: lia. 1: lia. 1: Z.div_mod_to_equations; lia. 1: exact BM8. 1: lia. 1: lia. 1: lia. }
    assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (AMP : amem_rng (mv_prog c) (mv_prog_len c)).
    { unfold amem_rng, SHB, HIGHMEM_LO. rewrite E1, E2. clear - ABK IB1 IB2 IB3 AH. lia. }
    assert (RP : ExecF.rng RNG (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia]. }
    assert (LP' : 0 < mv_prog_len c) by (rewrite E2; exact LP).
    split; [| split; [exact REL| exact WF]].
    unfold vop_ctxSAU.
    split; [exact VIM|]. split; [unfold VSIZE, SAU_V_SIZE in *; lia|].
    split; [unfold V_A, SAU_V_OFF; Z.div_mod_to_equations; lia|].
    split; [exact V|]. split; [exact WFC|]. split; [exact MEMI|]. split; [exact FP6|].
    split; [exact PB|]. split; [rewrite E2; unfold to_bytes; rewrite length_map; reflexivity|].
    split; [rewrite E3, E5; lia|]. split; [rewrite E5, E2; lia|].
    split; [exact SZP|]. split; [exact AMP|]. split; [exact RP|]. split; [exact BSR|].
    split; [rewrite E1, E2; unfold VSIZE, SAU_V_SIZE in *; lia|].
    split; [apply amem_shadow_apartSAU; [exact AMP| exact RV| exact LP']|].
    split; [exact SHZV|]. split; [exact FP7|].
    split; [apply amem_shadow_apartSAU; [exact RV| exact RV| unfold VSIZE; lia]|].
    split; [exact (proj1 RTC)|].
    split; [rewrite E1; clear - ABK IB1 IB2; lia|].
    split; [rewrite E1, E2; clear - IB3 ATP ALO; lia|].
    pose proof (al_top_speSAU F K SPE SP) as ATS.
    eapply ExecF.rng_sub'; [exact FP1| unfold ARM_STACK_A in *; lia].
  Qed.
End VopCtxSAU.
