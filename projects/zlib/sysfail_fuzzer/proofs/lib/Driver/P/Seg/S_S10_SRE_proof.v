(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Frame Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib SFModel Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_fmts Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_kit RDriver_iface RDriver_ctx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg F_snfile F_vsnprintf F_snprintf Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import F_fwrite_so F_fwrite_so_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DriverD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib P_fr_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S10_SRE.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma swrap32_idS : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Definition flag_or (f x : Z) : Z := if f =? 0 then x else 1.

Local Ltac unband H := unfold SCONSTS, const_cellsS, S_BAND_OFF in H.
Local Ltac reband := unfold SCONSTS, const_cellsS, S_BAND_OFF.

 
 
 
Lemma tr_RES : forall (Q : machine_state -> Prop) (SPF af rep : Z) (k : sconst) (v : vmc) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> 0 <= rep <= 3 -> 0 <= pk_c0 k < 256 ->
  VAT psegsS m (SPF + S_V_OFF) v -> vmc_wf v -> SCONSTS m SPF k af rep -> mem_inv psegsS m -> 0 <= af <= 1 ->
  (forall (m' : word -> option byte), rep <> Z.land (pk_c0 k) 3 ->
     SCONSTS m' SPF k (flag_or (mv_failed v) af) rep ->
     munch [(SPF + 72, SPF + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 (Z.land (pk_c0 k) 3)) (Z_to_bv 64 rep)
                         x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_REPEAT_HEAD) fc None m' (seg_rom psegsS))) ->
  (forall (m' : word -> option byte), rep = Z.land (pk_c0 k) 3 ->
     SCONSTS m' SPF k (flag_or (mv_failed v) af) rep ->
     munch [(SPF + 72, SPF + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 (Z.land (pk_c0 k) 3)) (Z_to_bv 64 rep)
                         x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_X) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_RE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB RR C0 V WF BD MI AFR K1 K2.
  unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_VH_OFF, S_VH_END, S_RE, S_X, S_REPEAT_HEAD, S_TR_FRAME, S_V_OFF in *.
  pose proof (munch_refl [(SPF + 72, SPF + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_failed v WF) as R1. unfold zi31 in R1.
  assert (C3 : 0 <= Z.land (pk_c0 k) 3 <= 3) by (pose proof (cfg_repeats_range (pk_c0 k) C0); unfold cfg_repeats in *; lia).
  vat_open V. unband BD.
  destruct (Z.eq_dec (mv_failed v) 0) as [F0|F1].
  -  
    zstep. rewrite (sx32_small (mv_failed v)) by lia. zstep. br_t Br. clear Br.
     
    zstep. zstep. try (match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_idS e) by lia end).
    zstep. zstep.
    destruct (Z.eq_dec rep (Z.land (pk_c0 k) 3)) as [ER|NR].
    + br_f Br. clear Br. eapply (K2 _ ER); [| exact MU| exact WM| exact MI].
      unfold flag_or. rewrite (proj2 (Z.eqb_eq _ _) F0). reband. exact BD.
    + br_t Br. clear Br. eapply (K1 _ NR); [| exact MU| exact WM| exact MI].
      unfold flag_or. rewrite (proj2 (Z.eqb_eq _ _) F0). reband. exact BD.
  -  
    zstep. rewrite (sx32_small (mv_failed v)) by lia. zstep. br_f Br. clear Br.
    zstep. zstep.
    zstep. zstep. try (match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_idS e) by lia end).
    zstep. zstep.
    destruct (Z.eq_dec rep (Z.land (pk_c0 k) 3)) as [ER|NR].
    + br_f Br. clear Br. eapply (K2 _ ER); [| exact MU| exact WM| exact MI].
      unfold flag_or. rewrite (proj2 (Z.eqb_neq _ _) F1). reband. exact BD.
    + br_t Br. clear Br. eapply (K1 _ NR); [| exact MU| exact WM| exact MI].
      unfold flag_or. rewrite (proj2 (Z.eqb_neq _ _) F1). reband. exact BD.
Qed.

 
 
 


Lemma wnote_s0S : forall lo sp hi, lo <= sp -> sp + 672 <= hi ->
  wnote [(lo, sp); (sp, sp + 40); (sp + 240, sp + 480); (sp + 656, sp + 672); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] lo hi.
Proof.
  intros lo sp hi H1 H2. unfold wnote.
  constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|].
  constructor; [right; left; split; reflexivity|]. constructor; [right; right; split; reflexivity|]. constructor.
Qed.

 
Lemma s0_boundsS : forall (d : DS), vm_wf d ->
  0 <= d_steps d < 2^64 /\ 0 <= d_n_ok d < 2^64 /\ 0 <= d_n_liberr d < 2^64 /\ 0 <= d_n_skip d < 2^64 /\
  0 <= d_n_chk d < 2^64 /\ 0 <= d_n_fail d < 2^64 /\ 0 <= d_out_bytes d < 2^64 /\ 0 <= d_digest d < 2^64.
Proof.
  intros d WF. pose proof (vw_steps _ WF) as A1. pose proof (vw_budget _ WF) as A2. pose proof (vw_step_max _ WF) as A3.
  pose proof (vw_n_ok _ WF) as A4. pose proof (vw_n_liberr _ WF) as A5. pose proof (vw_n_skip _ WF) as A6. pose proof (vw_n_chk _ WF) as A7.
  pose proof (vw_n_fail _ WF) as A8. pose proof (vw_out_bytes _ WF) as A9. pose proof (vw_digest _ WF) as A10. clear WF.
  repeat split; lia.
Qed.



Definition s0_vmc (v : vmc) : vmc := set_arena v 0 0.

Definition s0_argsS (rep : Z) (v : vmc) : list parg :=
  [PA_s (DslBytes.s "zlib-sysfail"%string); PA_u rep; PA_lu (mv_steps v); PA_lu (mv_n_ok v); PA_lu (mv_n_liberr v); PA_lu (mv_n_skip v);
   PA_lu (mv_n_chk v); PA_lu (mv_n_fail v); PA_lu (mv_out_bytes v); PA_lu (mv_digest v)].

Lemma scr_recast5S : forall m A (scr : list byte), rw_cells psegsS m A [CB 72 scr] ->
  exists (z0 z1 z2 z3 z4 : Z) (rest : list byte),
    rw_cells psegsS m A [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z1); C8 (Z_to_bv 64 z2); C8 (Z_to_bv 64 z3); C8 (Z_to_bv 64 z4); CB 32 rest].
Proof.
  intros m A scr H.
  assert (L : length scr = 72%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegsS m A ([] ++ CB (8 * 5) (firstn 40 scr) :: [CB 32 (skipn 40 scr)])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_wordsS in R. cbn [app] in R.
  pose proof (zjunks_length 5 (firstn 40 scr)) as LZ.
  destruct (zjunks 5 (firstn 40 scr)) as [|z0 [|z1 [|z2 [|z3 [|z4 [|z5 l]]]]]]; cbn in LZ; try lia.
  exists z0, z1, z2, z3, z4, (skipn 40 scr). exact R.
Qed.

Lemma scr_merge5S : forall m A (w0 w1 w2 w3 w4 : word) (rest : list byte),
  rw_cells psegsS m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 32 rest] -> exists scr : list byte, rw_cells psegsS m A [CB 72 scr].
Proof.
  intros m A w0 w1 w2 w3 w4 rest H.
  assert (L : length rest = 32%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eexists. apply (rw_cells_merge psegsS m A [] [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 32 rest] []). rewrite app_nil_r. exact H.
Qed.

Lemma rw5_bytes_atS : forall m A (w0 w1 w2 w3 w4 : word) (rest : list byte),
  rw_cells psegsS m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 32 rest] -> bytes_at psegsS m A (u64s [w0; w1; w2; w3; w4]).
Proof.
  intros m A w0 w1 w2 w3 w4 rest H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegsS m A (u64s [w0; w1; w2; w3; w4]) (rest ++ [])) ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

 
 
 
Section S0.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.

  Definition S0_postS (SPF : Z) (x3 x4 x25 x26 : word) (k : sconst) (af rep : Z) (v : vmc) (lo : Z) (canary : word)
      (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
                            (scr' line' : list byte) (m' : word -> option byte),
      ms' = MS (slregs SPF y1 x3 x4 t0 t1 t2 (Z_to_bv 64 0x4010) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (pk_cfg_len k)) x25 x26 t3 t4 t5 t6)
               F' (Z_to_bv 64 S_RE) fc' None m' (seg_rom psegsS)
      /\ frm0 fc'
      /\ munch [(lo, SPF); (SPF, SPF + 40); (SPF + 240, SPF + 480); (SPF + 656, SPF + 672); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
      /\ wmono psegsS m m' /\ mem_inv psegsS m'
      /\ stk psegsS m' lo SPF
      /\ VAT psegsS m' (SPF + 480) (s0_vmc v)
      /\ rw_cells psegsS m' SPF [CB 72 scr']
      /\ SCONSTS m' SPF k af rep
      /\ rw_cells psegsS m' (SPF + 240) [CB 240 line']
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary /\ stdout_ptr_cells m'.

  Lemma tr_S0S : forall (SPF lo af rep : Z) (k : sconst) (v : vmc) (st : St) (canary : word) (scr line : list byte)
      (ps : list (list Z)) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
    AddrPS.img_hi <= lo -> lo + 6192 <= SPF -> SPF + S_TR_FRAME <= 2^47 -> SPF mod 16 = 0 ->
    VAT psegsS m (SPF + 480) v -> vmc_wf v -> 0 <= rep < 2^32 ->
    rw_cells psegsS m SPF [CB 72 scr] -> SCONSTS m SPF k af rep ->
    rw_cells psegsS m (SPF + 240) [CB 240 line] ->
    printf_pieces FMT_summary (s0_argsS rep v) = Some (ps, r) -> 1 <= zlength (concat ps) < 2^31 -> Forall (fun c => 0 <= c < 256) (concat ps) ->
    stk psegsS m lo SPF -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegsS m -> frm0 fc ->
    implM psegsS (stdout_fwritex get_so set_so (firstn 239 (concat ps))) st
          (S0_postS SPF x3 x4 x25 x26 k af rep v lo canary m)
          (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
              F (Z_to_bv 64 S_S0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros LO0 LO SPB SP16 V WF RR SCR BD LN PP LR BYc ST SOF SSP SPC MI FRM.
    pose proof snprintf_c_proof as SNP. unfold snprintf_c_stmt in SNP.
    pose proof (fwrite_stdout_proof get_so set_so) as FWS. unfold fwrite_stdout_stmt in FWS.
    pose proof towrite_proof_r2 as TW. unfold towrite_proof_r2_stmt in TW.
    unfold S_TR_FRAME in SPB.
    unfold slregs, S_S0, S_RE, S_VH_OFF, S_VH_END, S_FNV_PRIME, S_FNV_BASIS in *.
    pose proof (printf_pieces_length _ _ _ _ PP) as ER.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST in GOTC, CONC.
    pose proof (wf_steps v WF) as R1. pose proof (wf_n_ok v WF) as R2. pose proof (wf_n_liberr v WF) as R3. pose proof (wf_n_skip v WF) as R4.
    pose proof (wf_n_chk v WF) as R5. pose proof (wf_n_fail v WF) as R6. pose proof (wf_out_bytes v WF) as R7. pose proof (wf_digest v WF) as R8.
    pose proof (wf_arena v WF) as R9. pose proof (wf_live v WF) as R10.
    unfold zu64, zu32, zi31 in R1, R2, R3, R4, R5, R6, R7, R8, R9, R10.
    destruct (scr_recast5S m SPF scr SCR) as (z0 & z1 & z2 & z3 & z4 & rest & SC5). clear SCR.
    pose proof (munch_refl [(lo, SPF); (SPF, SPF + 40); (SPF + 240, SPF + 480); (SPF + 656, SPF + 672); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU0.
    pose proof (wmono_refl psegsS m) as WM0.
    pose proof (munch_refl [(lo, SPF); (SPF, SPF + 40); (SPF + 240, SPF + 480); (SPF + 656, SPF + 672)] m) as MUs.
    vat_open V. unband BD.
    eapply (implM_evt psegsS). 2:{ intros ms' H; exact H. } cbv beta.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    eapply evt_cut.
    { eapply SNP with (D := SPF + 240) (A := AddrPS.a_target_run_38) (fmt := FMT_summary) (args := s0_argsS rep v) (ps := ps) (r := r)
        (lo := lo) (canary := canary)
        (stw := [Z_to_bv 64 (mv_n_skip v); Z_to_bv 64 (mv_n_chk v); Z_to_bv 64 (mv_n_fail v); Z_to_bv 64 (mv_out_bytes v); Z_to_bv 64 (mv_digest v)]);
        [ reflexivity | reflexivity | reflexivity | exact LN | vm_compute; reflexivity
        | rewrite unsigned_lit by lia; eapply rw5_bytes_atS; exact SC5
        | cbn [args_static arg_static app s0_argsS]; rewrite !unsigned_lit by lia; repeat split; try lia; vm_compute; try reflexivity; try lia
        | exact PP | vm_compute; reflexivity
        | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; unfold SNP_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT| exact GUARD] | exact MI | exact FRM
        | rewrite unsigned_lit by lia; unfold zlength; cbn [length Z.of_nat]; lia | unfold VSN_N; lia ]. }
    cbv beta. intros ms1 PO1.
    destruct PO1 as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ft & fc1 & junk1 & m1 & -> & MU1 & WM1 & MI1 & FRM1 & FEQ & ST1 & SSP1 & LINE1).
    rewrite unsigned_lit in MU1, ST1 by lia. unfold VSN_N in LINE1, MU1.
    rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0xe34))) by (cbn; lia).
     
    lazymatch type of MU1 with munch _ ?mq ?mx =>
      assert (TR : forall A cs, rw_cells psegsS mq A cs -> (SPF + 480 <= A \/ A + Z.of_nat (cells_size cs) <= SPF + 240) -> SPF <= A ->
                                A + Z.of_nat (cells_size cs) <= 2^64 -> rw_cells psegsS mx A cs)
        by (intros A0 cs H HA HB HC; eapply (rw_cells_transport psegsS _ mq mx); [exact H| exact MU1| exact WM1| cbn; lia]);
      assert (TRlo : forall A (w : word), rw_cells psegsS mq A [C8 w] -> A + 8 <= RSTDOUT -> rw_cells psegsS mx A [C8 w])
        by (intros A0 w H HA; eapply (rw_cells_transport psegsS _ mq mx); [exact H| exact MU1| exact WM1| cbn; lia])
    end.
    apply TR in SC5; [| cbn; lia| lia| cbn; lia]. apply TR in BD; [| cbn; lia| lia| cbn; lia].
    apply TR in V; [| cbn; lia| lia| cbn; lia].
    apply TRlo in GOTC; [| lia]. apply TRlo in CONC; [| lia].
    pose proof SSP1 as SSP1'. destruct SSP1 as [GOT1 GUARD1]. unfold got_ssp, ssp_guard in GOT1, GUARD1.
    clear TR TRlo GOT GUARD.
     
    zstep. zstep.
     
    set (o := concat ps) in *. set (n := Z.min r 239).
    assert (LOR : zlength o = r) by (rewrite ER; reflexivity).
    assert (FK : firstn (Z.to_nat (Z.min (zlength o) (240 - 1))) o = firstn 239 o).
    { rewrite LOR. destruct (Z.le_gt_cases r 239) as [LE|GT].
      - rewrite Z.min_l by lia. rewrite (firstn_all2 o) by (unfold zlength in LOR; lia). symmetry. apply firstn_all2. unfold zlength in LOR; lia.
      - rewrite Z.min_r by lia. reflexivity. }
    rewrite FK in LINE1. replace (Z.min (zlength o) (240 - 1)) with n in LINE1 by (rewrite LOR; reflexivity).
    assert (NB : 1 <= n <= 239 /\ n <= r) by (subst n; lia).
    assert (LL : zlength (firstn 239 o) = n) by (subst n; unfold zlength in *; rewrite length_firstn; lia).
    assert (SRC : bytes_at psegsS m1 (SPF + 240) (F_fmt_fp_lib.zb (firstn 239 o)))
      by (pose proof (rw_cells_bytes_at _ _ _ _ LINE1) as B; cbn [cells_bytes cbytes] in B; exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B))).
    assert (BYl : Forall (fun c => 0 <= c < 256) (firstn 239 o)) by (rewrite <- (firstn_skipn 239 o) in BYc; exact (proj1 (proj1 (Forall_app _ _ _) BYc))).
     
    zstep. br_f Bf. zstep. zstep. zstep.
     
    lazymatch goal with |- evt _ ?Q (MS ?R ?FF _ ?fcc None ?mm ?rom) =>
      lazymatch R with context C [Some (Z_to_bv 64 r)] => let R' := context C [Some (Z_to_bv 64 n)] in
        assert (K38 : evt psegsS Q (MS R' FF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xe50))) fcc None mm rom))
      end end.
    2:{ destruct (Z.lt_ge_cases r 239) as [LT|GE].
        - br_t Bc. clear Bc. assert (En : n = r) by (subst n; lia). rewrite En in K38. exact K38.
        - br_f Bc. clear Bc. zstep. assert (En : n = 239) by (subst n; lia). rewrite En in K38. exact K38. }
     
    zstep. zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mx _) =>
      pose proof (stdout_file_munch _ m mx _ ltac:(eapply munch_trans; [exact MUs| eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; intros; lia])
                    ltac:(eapply wmono_trans; [exact WM0| exact WM1]) ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF) as SOF2
    end.
    eapply implM_post_evt_sp.
    { eapply FWS with (lo := lo) (canary := canary);
        [ exact GS | exact SS | exact TW | exact SOF2
        | rewrite unsigned_lit by lia; exact SRC | exact BYl | rewrite LL; lia
        | reflexivity | rewrite LL; reflexivity | unfold S_RSTDOUT; reflexivity
        | rewrite unsigned_lit by lia; exact ST1 | rewrite unsigned_lit by lia; unfold FWRITE_SO_DEPTH, OUT_DEPTH; lia | unfold GLOBALS_TOP; lia
        | rewrite unsigned_lit by lia; lia | rewrite unsigned_lit by lia; rewrite LL; lia
        | rewrite !unsigned_lit by lia; right; lia
        | rewrite unsigned_lit by lia; rewrite LL; right; lia
        | rewrite unsigned_lit by lia; rewrite LL; right; lia
        | exact SSP1' | exact MI1 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MU3 & WM3 & MI3 & ST3 & SOF3 & SSP3).
    rewrite unsigned_lit in MU3, ST3 by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0xe60))) by (cbn; lia).
     
    assert (TR3 : forall A cs, rw_cells psegsS m1 A cs -> SPF <= A -> A + Z.of_nat (cells_size cs) <= 2^47 -> rw_cells psegsS m3 A cs)
      by (intros A0 cs H HA HB; eapply (rw_cells_transport psegsS _ m1 m3); [exact H| exact MU3| exact WM3| cbn; lia]).
    assert (TR3lo : forall A (w : word), rw_cells psegsS m1 A [C8 w] -> A + 8 <= RSTDOUT -> rw_cells psegsS m3 A [C8 w])
      by (intros A0 w H HA; eapply (rw_cells_transport psegsS _ m1 m3); [exact H| exact MU3| exact WM3| cbn; lia]).
    apply TR3 in SC5; [| lia| cbn; lia]. apply TR3 in BD; [| lia| cbn; lia]. apply TR3 in V; [| lia| cbn; lia].
    apply TR3 in LINE1; [| lia| cbn; lia].
    apply TR3lo in GOTC; [| lia]. apply TR3lo in CONC; [| lia].
    apply evt_done. unfold S0_postS.
    destruct (scr_merge5S _ _ _ _ _ _ _ _ SC5) as [scr' SCR'].
     
    lazymatch type of LINE1 with rw_cells _ _ _ ?lc =>
      assert (LNm : rw_cells psegsS m3 (SPF + 240) ([] ++ CB (cells_size lc) (cells_bytes lc) :: [])) by (apply rw_cells_merge; cbn [app]; rewrite ?app_nil_r; exact LINE1);
      replace (cells_size lc) with 240%nat in LNm by (cbn -[Z.to_nat Z.sub]; lia)
    end.
    cbn [app] in LNm.
    do 18 eexists. eexists scr', _, m3.
    split; [reflexivity|]. split; [exact FRM1|].
    split. { eapply munch_trans; [exact MU0|]. eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM0| eapply wmono_trans; [exact WM1| exact WM3]]|].
    split; [exact MI3|]. split; [exact ST3|].
    split; [unfold s0_vmc; vat_close; exact V|].
    split; [exact SCR'|]. split; [reband; exact BD|]. split; [exact LNm|].
    split; [exact SOF3|]. split; [exact SSP3| unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST; split; [exact GOTC| exact CONC]].
  Qed.
End S0.

Section FragsSProof.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
   
   
   
  Lemma freed_reframe_noteS : forall F (d d' : DS) st st' m m' W (c c' : vmc),
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    RHEAP st (ac_lb F) m -> statics0S m -> BasePS F d st m -> sactx_ok F ->
    munch W m m' -> wmono psegsS m m' -> wnote W (ac_lo F) (ac_sp F + 1128) ->
    mem_inv psegsS m' -> stk psegsS m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') -> ps_heap st' = ps_heap st ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> 0 <= mv_arena c' < 2^64 ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_t d' = d_t d ->
    FreedPS hp F d' st' m'.
  Proof.
    intros F d d' st st' m m' W c c' V REL WF HP S0 BASE AOK MU WM WN MI' ST' SO' HEQ V' REL' WF' AR' EP EC ES EN ET.
    destruct BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    assert (WN' : wnote W (ac_lo F) (ac_sp F + 1232)).
    { eapply Forall_impl; [| exact WN]. intros [l h] Hx. cbn in *. lia. }
    assert (PM : ps_m st' = ps_m st) by (unfold ps_heap in HEQ; congruence).
    exists c'. split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact AR'|].
    split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
             eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WN]. intros [l h] Hx. cbn in Hx.
             unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
    split. { destruct S0 as (armed & far & pad1 & pad2 & R1 & R2 & L1 & L2 & STC). exists armed, far, pad1, pad2.
             repeat (split; [assumption|]). unfold PDSL_STATICS in *.
             eapply rw_cells_transport; [exact STC| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    unfold BasePS.
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame_note; [exact AEF| exact MU| exact WM| exact WN| lia]. }
    split; [exact SO'|].
    split. { rewrite EP. eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC, ET.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame_note; [exact UP| exact MU| exact WM| exact WN| lia]|].
    split; [eapply prelro_cells0_frame_note; [exact UR| exact MU| exact WN| lia]|].
    split; [eapply sys_cells_frame_note; [exact SYS| exact MU| exact WM| exact WN| lia]|].
    split; [eapply sbufs_cellsS_frame_note; [exact SB| exact MU| exact WM| exact WN| lia]|].
    split; [rewrite PM; exact BRK|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WN]. intros [l h] Hx. cbn in Hx. unfold RAUXV_CELL. cbn. lia.
  Qed.

  Theorem frag_S0_proofS : frag_S0_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp.
  Proof.
    unfold frag_S0_stmtS. intros F K d st m s sv rep x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x26 x28 x29 x30 x31 FR fc
      SP FP SPR SL PSR DC DI RR FRM.
    subst rep.
    destruct FP as (c & V & REL & WF & ARR & HP & S0 & BASE).
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in AAB, ALO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & Erest).
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    unfold S_S_OFF, S_SAVES_OFF in SAV, LINE.
    unfold lregsS.
     
    unfold summaryD. apply implMD_modify_bind. apply implM_getD. unfold emit_raw. apply implMD_modify_bind. unfold emitD.
    set (d2 := sd_live (sd_arena d []) 0).
     
    pose proof (s0_boundsS d WF) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
    assert (B0 : 0 <= ps_rep s < 2^32) by (clear - RR KR; lia).
    pose proof (line_summary (DslBytes.s "zlib-sysfail"%string) (ps_rep s) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_n_chk d) (d_n_fail d) (d_out_bytes d) (d_digest d)
                  ltac:(cbn; discriminate) B0 B1 B2 B3 B4 B5 B6 B7 B8) as [ps [PP CAT]].
    assert (SLD : summary_lineD TGT (ps_rep s) d2 = firstn 239 (concat ps)).
    { unfold summary_lineD. subst d2. dvcbn. rewrite KitFacts.ltakeN_firstn. rewrite CAT. reflexivity. }
    rewrite SLD.
    pose proof (printf_pieces_length _ _ _ _ PP) as ER. rewrite CAT in ER.
    assert (LNZ : 1 <= zlength (concat ps) < 2^31).
    { rewrite CAT. pose proof (udecZ_length (ps_rep s)). pose proof (udecZ_length (d_steps d)). pose proof (udecZ_length (d_n_ok d)). pose proof (udecZ_length (d_n_liberr d)).
      pose proof (udecZ_length (d_n_skip d)). pose proof (udecZ_length (d_n_chk d)). pose proof (udecZ_length (d_n_fail d)). pose proof (udecZ_length (d_out_bytes d)).
      pose proof (hex16_length (d_digest d)). unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia. }
    assert (BYc : Forall (fun c => 0 <= c < 256) (concat ps)).
    { rewrite CAT. repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]. }
    eapply implMD_liftP.
    { eapply implM_keeps with (f := ps_heap); [| apply stdout_fwritex_k; intros; reflexivity].
      eapply (tr_S0S ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) (ac_sp F) (ac_lo F) (ps_af s) (ps_rep s) (ac_k F) c st CAN scr line ps _ m FR fc);
        [ lia | lia | unfold S_TR_FRAME; lia | exact A16 | exact V | exact WFC | lia
        | exact SCR | exact BD | exact LINE
        | unfold s0_argsS; rewrite E12, E13, E14, E15, E18, E19, E22, E24; exact PP
        | exact LNZ | exact BYc | exact ST | exact SO | exact SSP | exact UP | exact MEMI | exact FRM ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (y1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & scr' & line' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SCR' & BD' & LINE' & SO' & SSP' & UP').
    apply evt_done.
    exists y1, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|].
    assert (WN : wnote [(ac_lo F, ac_sp F); (ac_sp F, ac_sp F + 40); (ac_sp F + 240, ac_sp F + 480); (ac_sp F + 656, ac_sp F + 672); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]
                        (ac_lo F) (ac_sp F + 1128)) by (apply wnote_s0S; clear - ALO; lia).
    split; [| split].
    -  
      split; [| subst d2; dvcbn; split; reflexivity].
      eapply (freed_reframe_noteS F d _ st st2 m m' _ c (s0_vmc c));
        try first [exact V| exact REL| exact WF| exact HP| exact S0| exact BASE| exact AOK| exact MU| exact WM| exact WN| exact MI'| exact ST'| exact SO'| exact HEQ| exact V'].
      + subst d2. pose proof REL as RL. unfold vm_rel, s0_vmc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity.
      + subst d2. destruct WF; constructor; dvcbn; try assumption; try lia.
      + unfold s0_vmc. dvcbn. lia.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
    -  
      unfold sprivS, S_S_OFF, S_SAVES_OFF.
      split; [exists scr'; exact SCR'|].
      split; [exact BD'|].
      split; [exists line'; exact LINE'|].
      eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
    - refine (presS_of_munch_note F st [] m m' _ _ CE _ MU WM _); [rewrite app_nil_r; exact HP| clear - ALO; lia|].
      apply wnote_s0S; unfold S_TR_FRAME; clear - ALO; lia.
  Qed.

   
   
   
  Theorem frag_RE_proofS : frag_RE_stmtS hp.
  Proof.
    unfold frag_RE_stmtS. intros F K d st m s sv rep any_failed x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR fc
      SP SU SPR SL FL PSR DC RR.
    subst rep.
    destruct SU as ((c & V & REL & WF & ARR & HP & S0 &
                     (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX)) & DA & DL).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9). pose proof FL as AF0. unfold flags_slotsS in AF0.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & Erest).
    unfold S_V_OFF, S_S_OFF, S_SAVES_OFF in *.
    assert (AFR : 0 <= ps_af s <= 1) by (rewrite AF0; destruct any_failed; cbn; lia).
    lazymatch goal with |- evt _ ?Q _ =>
    assert (KK : forall (m' : mem) (pcx : Z),
      SCONSTS m' (ac_sp F) (ac_k F) (flag_or (mv_failed c) (ps_af s)) (ps_rep s) ->
      munch [(ac_sp F + 72, ac_sp F + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
      pcx = (if ps_rep s + 1 =? k_repeats K then S_X else S_REPEAT_HEAD) ->
      Q (MS (hregsS F (ps_rep s + 1) x1 x5 x6 x7 (Z_to_bv 64 (k_repeats K - 1)) (Z_to_bv 64 (ps_rep s)) x13 x14 x15 x16 x17 x26
                    x28 x29 x30 x31)
            FR (Z_to_bv 64 pcx) fc None m' (seg_rom psegsS)))
    end.
    { intros m' pcx BD' MU WM MI' EP. cbv beta.
      exists m', (PSLS (flag_or (mv_failed c) (ps_af s)) (ps_rep s)).
      split; [rewrite EP; reflexivity|].
      unfold RepHeadPS, BasePS, sprivS, S_V_OFF, S_S_OFF, S_SAVES_OFF.
      assert (WB : wbelow [(ac_sp F + 72, ac_sp F + 80)] (ac_lo F) (ac_sp F + 1232)) by (unfold wbelow; repeat constructor; cbn; lia).
      split; [| split; [| split; [| split; [| split]]]].
      - split; [| split; [| split]].
        + exists (vcells c). split; [| apply Nat2Z.inj; rewrite vcells_size; reflexivity].
          unfold VAT in V. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold VSIZE; cbn; lia].
        + destruct S0 as (armed & far & pad1 & pad2 & AR & FAR & L1 & L2 & STC). exists armed, far, pad1, pad2.
          repeat (split; [assumption|]). unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact STC| exact MU| exact WM| cbn; lia].
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [left; cbn; lia| constructor].
        + split; [eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]|].
          split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
          split; [eapply (bytes_at_block_frame st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| exact INB| rewrite DP; unfold zlength in *; rewrite to_bytes_length; lia| exact MU| exact WB| exact CE]|].
          split; [eapply (bytes_at_block_frame st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| lia| exact INB| rewrite DCF; unfold zlength in *; rewrite to_bytes_length; lia| exact MU| exact WB| exact CE]|].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [unfold RERRNO in *; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn; lia]|].
          split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
          split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
          split; [eapply sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]|].
          split; [eapply sbufs_cellsS_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
          split; [exact BRK|].
          split; [exact MI'|]. split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]|].
          eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
      - split; [| split; [| split]].
        + exists scr. eapply rw_cells_transport; [exact SCR| exact MU| exact WM| cbn; lia].
        + cbn [ps_af ps_rep]. exact BD'.
        + exists line. eapply rw_cells_transport; [exact LINE| exact MU| exact WM| cbn; lia].
        + eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
      - exact SL.
      - reflexivity.
      - unfold flags_slotsS, flag_or in *. cbn [ps_af]. rewrite E20, AF0.
        destruct (d_failed d); destruct any_failed; reflexivity.
      - eapply (presS_of_munch F st []); [rewrite app_nil_r; exact HP| lia| exact MU| exact WM| unfold wbelow, S_TR_FRAME; repeat constructor; cbn; lia]. }
    unfold lregsS.
    eapply (tr_RES _ (ac_sp F) (ps_af s) (ps_rep s) (ac_k F) c m FR fc); [lia| unfold S_TR_FRAME; lia| lia| exact N1| exact V| exact WFC| exact BD| exact MEMI| exact AFR| |].
    - intros m' NE BD' MU WM MI'. apply evt_done.
      replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by (rewrite <- N6; unfold cfg_repeats; lia).
      eapply (KK m' S_REPEAT_HEAD BD' MU WM MI').
      rewrite <- N6. unfold cfg_repeats. destruct (Z.eqb_spec (ps_rep s + 1) (Z.land (pk_c0 (ac_k F)) 3 + 1)); [lia| reflexivity].
    - intros m' EQ BD' MU WM MI'. apply evt_done.
      replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by (rewrite <- N6; unfold cfg_repeats; lia).
      eapply (KK m' S_X BD' MU WM MI').
      rewrite <- N6. unfold cfg_repeats. destruct (Z.eqb_spec (ps_rep s + 1) (Z.land (pk_c0 (ac_k F)) 3 + 1)); [reflexivity| lia].
  Qed.
End FragsSProof.
