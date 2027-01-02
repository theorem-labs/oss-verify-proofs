(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA A_minvA ASpKitSA ASpKitFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpCloseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Definition SA_K_NOTE_FAIL : Z := (addr! (AddrAS.f_target_run + 0xa30)).    
Definition SA_K_R_SHORT : Z := (addr! (AddrAS.f_target_run + 0xa38)).      
Definition SA_K_LINE : Z := (addr! (AddrAS.f_target_run + 0xfdc)).         
Definition SA_K_R_LINE : Z := (addr! (AddrAS.f_target_run + 0xfec)).       
Definition SA_K_NOTE_FAIL2 : Z := (addr! (AddrAS.f_target_run + 0x11f0)).  
Definition SA_K_NOTE_CALL2 : Z := (addr! (AddrAS.f_target_run + 0x11f4)).  
Definition SA_K_LINE2 : Z := (addr! (AddrAS.f_target_run + 0x1184)).      
Definition SA_K_R_LINE2 : Z := (addr! (AddrAS.f_target_run + 0x1194)).    

Section VkitSA.
  Context {rc : runConstT}.

   
  Lemma trSA_Nfail : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (lregsSA F SPE (wz SA_K_R_SHORT) x5 x6 x7 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x19 x20 x21
                              x28 x29 x30 x31)
                  FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                  FR (wz SA_K_NOTE_FAIL) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold lregsSA in *. unfold SA_K_NOTE_FAIL, SA_K_R_SHORT, SA_DSL_VNOTE in *.
    zstep. zstep. exact K.
  Qed.

   
  Lemma trSA_Rshort : forall (RNG : footprint) (Q : machine_state -> Prop) (R FR : bvmap 5 word) (fc : bv 32)
      (m : word -> option byte),
    evtF psegsAS RNG Q (MS R FR (wz SA_FAIL_TAIL) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS R FR (wz SA_K_R_SHORT) fc None m (seg_rom psegsAS)).
  Proof. intros RNG Q R FR fc m K. unfold SA_K_R_SHORT, SA_FAIL_TAIL in *. zstep. exact K. Qed.

   
  Lemma trSA_Lfdc : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (lregsSA F SPE (wz SA_K_R_LINE) x5 x6 x7 (wz (V_A F)) x11 x20 x19 x14 x15 x16 x17 x19 x20 x21
                              x28 x29 x30 x31)
                  FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                  FR (wz SA_K_LINE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold lregsSA in *. unfold SA_K_LINE, SA_K_R_LINE, SA_DSL_VNOTE in *.
    zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma trSA_Rfec : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE want got : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word),
    0 <= want < 2^64 -> 0 <= got < 2^64 ->
    evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz got) (wz want) x21 x28 x29 x30 x31)
                  FR (wz (if want =? got then SA_JOIN else SA_FAIL_TAIL)) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz got) (wz want) x21 x28 x29 x30 x31)
                  FR (wz SA_K_R_LINE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros WR GR K. unfold lregsSA in *. unfold SA_K_R_LINE, SA_JOIN, SA_FAIL_TAIL in *.
    zstep. destruct (Z.eqb_spec want got) as [E|NE].
    - brF_t Br. clear Br. exact K.
    - brF_f Br. clear Br. zstep. exact K.
  Qed.

   
  Lemma trSA_Nfail2 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (lregsSA F SPE (wz SA_FAIL_TAIL) x5 x6 x7 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x19 x20 x21
                              x28 x29 x30 x31)
                  FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                  FR (wz SA_K_NOTE_FAIL2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold lregsSA in *. unfold SA_K_NOTE_FAIL2, SA_FAIL_TAIL, SA_DSL_VNOTE in *.
    zstep. zstep. exact K.
  Qed.

   
  Lemma trSA_Ncall2 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (lregsSA F SPE (wz SA_FAIL_TAIL) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21
                              x28 x29 x30 x31)
                  FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                  FR (wz SA_K_NOTE_CALL2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold lregsSA in *. unfold SA_K_NOTE_CALL2, SA_FAIL_TAIL, SA_DSL_VNOTE in *.
    zstep. exact K.
  Qed.

   
  Lemma trSA_L1184 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (lregsSA F SPE (wz SA_K_R_LINE2) x5 x6 x7 (wz (V_A F)) x11 x12 x19 x20 x15 x16 x17 x19 x20 x21
                              x28 x29 x30 x31)
                  FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                  FR (wz SA_K_LINE2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold lregsSA in *. unfold SA_K_LINE2, SA_K_R_LINE2, SA_DSL_VNOTE in *.
    zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma trSA_R1194 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE a b : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word),
    0 <= a < 2^64 -> 0 <= b < 2^64 ->
    evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz a) (wz b) x21 x28 x29 x30 x31)
                  FR (wz (if a =? b then SA_JOIN else SA_FAIL_TAIL)) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz a) (wz b) x21 x28 x29 x30 x31)
                  FR (wz SA_K_R_LINE2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros AR BR K. unfold lregsSA in *. unfold SA_K_R_LINE2, SA_JOIN, SA_FAIL_TAIL in *.
    zstep. destruct (Z.eqb_spec a b) as [E|NE].
    - brF_t Br. clear Br. exact K.
    - brF_f Br. clear Br. zstep. exact K.
  Qed.
End VkitSA.

Section MadvSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  

  Lemma minv_advanceSA : forall F K SPE RNG (d : DS) st m m' k s sv (c : vmc) pc' W LOW,
    spctx_okSA F K SPE -> sprivSA F SPE k s sv m -> dconstSA K d -> MemInvAc librep hp AI F RNG d st m c ->
    d_pc d <= pc' <= d_fe d ->
    VAT psegsAS m' (V_A F) (set_pc c pc') -> munch W m m' -> wmono psegsAS m m' ->
    win_vs F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_sp F ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) ->
    MemInvA librep hp AI F RNG (sd_pc d pc') st m' /\ sprivSA F SPE k s sv m' /\ presFA AI F (winFSA F SPE) m m'
    /\ dconstSA K (sd_pc d pc') /\ vm_wf (sd_pc d pc').
  Proof.
    intros F K SPE RNG d st m m' k s sv c pc' W LOW SP SPR DC MC PCR V' MU WM HW HL1 HL2 MI' ST'.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _).
    assert (GZ : forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g).
    { clear - MO. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d pc') (set_pc c pc')) by vm_rel_fromA REL.
    assert (WF2 : vm_wf (sd_pc d pc')) by (destruct WF; constructor; dvcbnA; try assumption; lia).
    destruct (frag_closeSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d (sd_pc d pc') st m m' k s sv
                c (set_pc c pc') LA LBL errv W LOW SP MO SPR MU WM MI' ST' HW HL1 HL2 V' REL2 WF2
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl GZ) as (M1 & M2 & M3).
    split; [exact M1| split; [exact M2| split; [exact M3| split; [exact DC| exact WF2]]]].
  Qed.
End MadvSA.

 
Lemma amem_shadow_apartSA : forall a n b k, amem_rng a n -> amem_rng b k -> 0 < n ->
  shadow_of a + Z.of_nat (nshz a n) <= b \/ b + k <= shadow_of a.
Proof.
  intros a n b k HA HB HN.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by (unfold amem_rng, HIGHMEM_LO in HA; lia).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
  unfold amem_rng, SHB, HIGHMEM_LO in *. change (2 ^ 47) with 140737488355328 in *.
  destruct HA as [HA|HA]; destruct HB as [HB|HB]; Z.div_mod_to_equations; lia.
Qed.

Section VopCtxSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  

  Definition vop_ctxSA (F : actxA) (RNG : footprint) (v : vmc) (payload : list byte) (m : word -> option byte)
      : Prop :=
    AddrAS.img_hi <= V_A F /\ V_A F + VSIZE <= 2^64 /\ V_A F mod 8 = 0
    /\ VAT psegsAS m (V_A F) v /\ vmc_wf v /\ mem_inv psegsAS m /\ rng RNG (V_A F) VSIZE
    /\ u8ro psegsAS m (mv_prog v) payload /\ Z.of_nat (length payload) = mv_prog_len v
    /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
    /\ shz0 psegsAS m (mv_prog v) (mv_prog_len v) /\ amem_rng (mv_prog v) (mv_prog_len v)
    /\ rng RNG (mv_prog v) (mv_prog_len v)
    /\ rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v)))
    /\ (mv_prog v + mv_prog_len v <= V_A F \/ V_A F + VSIZE <= mv_prog v)
    /\ (shadow_of (mv_prog v) + Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) <= V_A F
        \/ V_A F + VSIZE <= shadow_of (mv_prog v))
    /\ shz0 psegsAS m (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ (shadow_of (V_A F) + Z.of_nat (nshz (V_A F) VSIZE) <= V_A F \/ V_A F + VSIZE <= shadow_of (V_A F))
    /\ shbase_ok psegsAS m
    /\ 0 < mv_prog v /\ mv_prog v + mv_prog_len v <= ac_lo F
    /\ rng RNG (ac_lo F) (ac_sp F - ac_lo F).

  

  Lemma vop_ctx_ofSA : forall F K SPE RNG (d : DS) st m c,
    spctx_okSA F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c -> 0 < zlength (d_prog d) ->
    vop_ctxSA F RNG c (to_bytes (d_prog d)) m /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d.
  Proof.
    intros F K SPE RNG d st m c SP FP MC LP.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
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
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH) as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG & ASH).
    rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, LP, BUF2, BUF3, IB2, IB3, E2.
    assert (PB : u8ro psegsAS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (SZP : shz0 psegsAS m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply (shz0_of_ablock_full psegsAS m Ab nb).
      1: exact ASH. 1: lia. 1: lia. 1: Z.div_mod_to_equations; lia. 1: exact BM8. 1: lia. 1: lia. 1: lia. }
    assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (AMP : amem_rng (mv_prog c) (mv_prog_len c)).
    { unfold amem_rng, SHB, HIGHMEM_LO. rewrite E1, E2. clear - ABK IB1 IB2 IB3 AH. lia. }
    assert (RP : ExecF.rng RNG (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia]. }
    assert (LP' : 0 < mv_prog_len c) by (rewrite E2; exact LP).
    split; [| split; [exact REL| exact WF]].
    unfold vop_ctxSA.
    split; [exact VIM|]. split; [unfold VSIZE, SA_V_SIZE in *; lia|].
    split; [unfold V_A, SA_V_OFF; Z.div_mod_to_equations; lia|].
    split; [exact V|]. split; [exact WFC|]. split; [exact MEMI|]. split; [exact FP6|].
    split; [exact PB|]. split; [rewrite E2; unfold to_bytes; rewrite length_map; reflexivity|].
    split; [rewrite E3, E5; lia|]. split; [rewrite E5, E2; lia|].
    split; [exact SZP|]. split; [exact AMP|]. split; [exact RP|]. split; [exact BSR|].
    split; [rewrite E1, E2; unfold VSIZE, SA_V_SIZE in *; lia|].
    split; [apply amem_shadow_apartSA; [exact AMP| exact RV| exact LP']|].
    split; [exact SHZV|]. split; [exact FP7|].
    split; [apply amem_shadow_apartSA; [exact RV| exact RV| unfold VSIZE; lia]|].
    split; [exact (proj1 RTC)|].
    split; [rewrite E1; clear - ABK IB1 IB2; lia|].
    split; [rewrite E1, E2; clear - IB3 ATP ALO; lia|].
    pose proof (al_top_speSA F K SPE SP) as ATS.
    eapply ExecF.rng_sub'; [exact FP1| unfold ARM_STACK_A in *; lia].
  Qed.
End VopCtxSA.
