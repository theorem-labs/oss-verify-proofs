(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_kit RDriver_iface RDriver_ctx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg F_snfile F_vsnprintf F_snprintf Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_fwrite_so F_fwrite_so_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DriverD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib P_fr_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S10_SRE.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Local Ltac unbandSU H := unfold SUCONSTS, const_cellsSU, SU_BAND_OFF in H.
Local Ltac rebandSU := unfold SUCONSTS, const_cellsSU, SU_BAND_OFF.

 
 
 


Lemma wnote_s0SU : forall lo sp hi, lo <= sp -> sp + 624 <= hi ->
  wnote [(lo, sp); (sp, sp + 40); (sp + 192, sp + 432); (sp + 608, sp + 624); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] lo hi.
Proof.
  intros lo sp hi H1 H2. unfold wnote.
  constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|].
  constructor; [right; left; split; reflexivity|]. constructor; [right; right; split; reflexivity|]. constructor.
Qed.

 
Lemma s0_boundsSU : forall (d : DS), vm_wf d ->
  0 <= d_steps d < 2^64 /\ 0 <= d_n_ok d < 2^64 /\ 0 <= d_n_liberr d < 2^64 /\ 0 <= d_n_skip d < 2^64 /\
  0 <= d_n_chk d < 2^64 /\ 0 <= d_n_fail d < 2^64 /\ 0 <= d_out_bytes d < 2^64 /\ 0 <= d_digest d < 2^64.
Proof.
  intros d WF. pose proof (vw_steps _ WF) as A1. pose proof (vw_budget _ WF) as A2. pose proof (vw_step_max _ WF) as A3.
  pose proof (vw_n_ok _ WF) as A4. pose proof (vw_n_liberr _ WF) as A5. pose proof (vw_n_skip _ WF) as A6. pose proof (vw_n_chk _ WF) as A7.
  pose proof (vw_n_fail _ WF) as A8. pose proof (vw_out_bytes _ WF) as A9. pose proof (vw_digest _ WF) as A10. clear WF.
  repeat split; lia.
Qed.



Definition s0_vmcSU (v : vmc) : vmc := set_arena v 0 0.

Definition s0_argsSU (rep : Z) (v : vmc) : list parg :=
  [PA_s (DslBytes.s "zlib-sysfail"%string); PA_u rep; PA_lu (mv_steps v); PA_lu (mv_n_ok v); PA_lu (mv_n_liberr v); PA_lu (mv_n_skip v);
   PA_lu (mv_n_chk v); PA_lu (mv_n_fail v); PA_lu (mv_out_bytes v); PA_lu (mv_digest v)].

Definition s0_rangesSU (v : vmc) : Prop :=
  0 <= mv_steps v < 2^64 /\ 0 <= mv_n_ok v < 2^64 /\ 0 <= mv_n_liberr v < 2^64 /\ 0 <= mv_n_skip v < 2^64 /\
  0 <= mv_n_chk v < 2^64 /\ 0 <= mv_n_fail v < 2^64 /\ 0 <= mv_out_bytes v < 2^64 /\ 0 <= mv_digest v < 2^64.

 
Lemma scr_recast5SU : forall m A (scr : list byte), rw_cells psegsUS m A [CB 64 scr] ->
  exists (z0 z1 z2 z3 z4 : Z) (rest : list byte),
    rw_cells psegsUS m A [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z1); C8 (Z_to_bv 64 z2); C8 (Z_to_bv 64 z3); C8 (Z_to_bv 64 z4); CB 24 rest].
Proof.
  intros m A scr H.
  assert (L : length scr = 64%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegsUS m A ([] ++ CB (8 * 5) (firstn 40 scr) :: [CB 24 (skipn 40 scr)])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_wordsSU in R. cbn [app] in R.
  pose proof (zjunks_length 5 (firstn 40 scr)) as LZ.
  destruct (zjunks 5 (firstn 40 scr)) as [|z0 [|z1 [|z2 [|z3 [|z4 [|z5 l]]]]]]; cbn in LZ; try lia.
  exists z0, z1, z2, z3, z4, (skipn 40 scr). exact R.
Qed.

Lemma scr_merge5SU : forall m A (w0 w1 w2 w3 w4 : word) (rest : list byte),
  rw_cells psegsUS m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 24 rest] -> exists scr : list byte, rw_cells psegsUS m A [CB 64 scr].
Proof.
  intros m A w0 w1 w2 w3 w4 rest H.
  assert (L : length rest = 24%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eexists. apply (rw_cells_merge psegsUS m A [] [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 24 rest] []). rewrite app_nil_r. exact H.
Qed.

Lemma rw5_bytes_atSU : forall m A (w0 w1 w2 w3 w4 : word) (rest : list byte),
  rw_cells psegsUS m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; CB 24 rest] -> bytes_at psegsUS m A (u64s [w0; w1; w2; w3; w4]).
Proof.
  intros m A w0 w1 w2 w3 w4 rest H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegsUS m A (u64s [w0; w1; w2; w3; w4]) (rest ++ [])) ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

 
 
 
Definition S0_postSU (SPF rep : Z) (x3 x4 x25 x27 : word) (k : suconst) (af : Z) (v : vmc) (lo : Z) (canary : word)
    (m : word -> option byte) : unit -> PState -> machine_state -> Prop :=
  fun _ st' ms' => exists (y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
                          (scr' line' : list byte) (m' : word -> option byte),
    ms' = MS (slregsSU SPF rep y1 x3 x4 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (pk_cfg k)) x25 x27 t3 t4 t5 t6)
             F' (Z_to_bv 64 SU_RE) fc' None m' (seg_rom psegsUS)
    /\ frm0 fc'
    /\ munch [(lo, SPF); (SPF, SPF + 40); (SPF + 192, SPF + 432); (SPF + 608, SPF + 624); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
    /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ stk psegsUS m' lo SPF
    /\ VAT psegsUS m' (SPF + 432) (s0_vmcSU v)
    /\ rw_cells psegsUS m' SPF [CB 64 scr']
    /\ SUCONSTS m' SPF k af
    /\ rw_cells psegsUS m' (SPF + 192) [CB 240 line']
    /\ stdout_file m' (ps_so st')
    /\ ssp_cells m' canary /\ stdout_ptr_cells m'.

Lemma tr_S0SU : forall (SPF lo af rep : Z) (k : suconst) (v : vmc) (st : PState) (canary : word) (scr line : list byte)
    (ps : list (list Z)) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= lo -> lo + 6192 <= SPF -> SPF + SU_TR_FRAME <= 2^47 -> SPF mod 16 = 0 ->
  VAT psegsUS m (SPF + 432) v -> s0_rangesSU v -> 0 <= rep < 2^32 ->
  rw_cells psegsUS m SPF [CB 64 scr] -> SUCONSTS m SPF k af ->
  rw_cells psegsUS m (SPF + 192) [CB 240 line] ->
  printf_pieces FMT_summary (s0_argsSU rep v) = Some (ps, r) -> 1 <= zlength (concat ps) < 2^31 -> Forall (fun c => 0 <= c < 256) (concat ps) ->
  stk psegsUS m lo SPF -> stdout_file m (ps_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegsUS m -> frm0 fc ->
  implM psegsUS (stdout_fwritex ps_so set_so_ps (firstn 239 (concat ps))) st
        (S0_postSU SPF rep x3 x4 x25 x27 k af v lo canary m)
        (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 SU_S0) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LO0 LO SPB SP16 V WF RR SCR BD LN PP LR BYc ST SOF SSP SPC MI FRM.
  pose proof snprintf_c_proof as SNP. unfold snprintf_c_stmt in SNP.
  pose proof (fwrite_stdout_proof ps_so set_so_ps) as FWS. unfold fwrite_stdout_stmt in FWS.
  pose proof towrite_proof_r2 as TW. unfold towrite_proof_r2_stmt in TW.
  unfold SU_TR_FRAME in SPB.
  unfold slregsSU, SU_S0, SU_RE, SU_VH_OFF, SU_VH_END, SU_FNV_PRIME, SU_FNV_BASIS in *.
  pose proof (printf_pieces_length _ _ _ _ PP) as ER.
  pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
  pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST in GOTC, CONC.
  destruct WF as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
  pose proof LO0 as LO0c. cbn in LO0c.
  destruct (scr_recast5SU m SPF scr SCR) as (z0 & z1 & z2 & z3 & z4 & rest & SC5). clear SCR.
  pose proof (munch_refl [(lo, SPF); (SPF, SPF + 40); (SPF + 192, SPF + 432); (SPF + 608, SPF + 624); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU0.
  pose proof (wmono_refl psegsUS m) as WM0.
  pose proof (munch_refl [(lo, SPF); (SPF, SPF + 40); (SPF + 192, SPF + 432); (SPF + 608, SPF + 624)] m) as MUs.
  vat_open V. unbandSU BD.
  eapply (implM_evt psegsUS). 2:{ intros ms' H; exact H. } cbv beta.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  eapply evt_cut.
  { eapply SNP with (D := SPF + 192) (fmt := FMT_summary) (args := s0_argsSU rep v) (ps := ps) (r := r)
      (lo := lo) (canary := canary)
      (stw := [Z_to_bv 64 (mv_n_skip v); Z_to_bv 64 (mv_n_chk v); Z_to_bv 64 (mv_n_fail v); Z_to_bv 64 (mv_out_bytes v); Z_to_bv 64 (mv_digest v)]);
      [ reflexivity | reflexivity | reflexivity | exact LN | vm_compute; reflexivity
      | rewrite unsigned_lit by lia; eapply rw5_bytes_atSU; exact SC5
      | cbn [args_static arg_static app s0_argsSU]; rewrite !unsigned_lit by lia; repeat split; try lia; vm_compute; try reflexivity; try lia
      | exact PP | vm_compute; reflexivity
      | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; unfold SNP_DEPTH; lia | unfold GLOBALS_TOP; lia
      | split; [exact GOT| exact GUARD] | exact MI | exact FRM
      | rewrite unsigned_lit by lia; unfold zlength; cbn [length Z.of_nat]; lia | unfold VSN_N; lia ]. }
  cbv beta. intros ms1 PO1.
  destruct PO1 as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ft & fc1 & junk1 & m1 & -> & MU1 & WM1 & MI1 & FRM1 & FEQ & ST1 & SSP1 & LINE1).
  rewrite unsigned_lit in MU1, ST1 by lia. unfold VSN_N in LINE1, MU1.
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0xb34))) by (cbn; lia).
   
  lazymatch type of MU1 with munch _ ?mq ?mx =>
    assert (TR : forall A cs, rw_cells psegsUS mq A cs -> (SPF + 432 <= A \/ A + Z.of_nat (cells_size cs) <= SPF + 192) -> SPF <= A ->
                              A + Z.of_nat (cells_size cs) <= 2^64 -> rw_cells psegsUS mx A cs)
      by (intros A0 cs H HA HB HC; eapply (rw_cells_transport psegsUS _ mq mx); [exact H| exact MU1| exact WM1| cbn; lia]);
    assert (TRlo : forall A (w : word), rw_cells psegsUS mq A [C8 w] -> A + 8 <= lo -> rw_cells psegsUS mx A [C8 w])
      by (intros A0 w H HA; eapply (rw_cells_transport psegsUS _ mq mx); [exact H| exact MU1| exact WM1| cbn; lia])
  end.
  apply TR in SC5; [| cbn; lia| lia| cbn; lia]. apply TR in BD; [| cbn; lia| lia| cbn; lia].
  apply TR in V; [| cbn; lia| lia| cbn; lia].
  apply TRlo in GOTC; [| cbn; lia]. apply TRlo in CONC; [| cbn; lia].
  pose proof SSP1 as SSP1'. destruct SSP1 as [GOT1 GUARD1]. unfold got_ssp, ssp_guard in GOT1, GUARD1.
  clear TR TRlo GOT GUARD.
   
  zstep.
   
  set (o := concat ps) in *. set (n := Z.min r 239).
  assert (LOR : zlength o = r) by (rewrite ER; reflexivity).
  assert (FK : firstn (Z.to_nat (Z.min (zlength o) (240 - 1))) o = firstn 239 o).
  { rewrite LOR. destruct (Z.le_gt_cases r 239) as [LE|GT].
    - rewrite Z.min_l by lia. rewrite (firstn_all2 o) by (unfold zlength in LOR; lia). symmetry. apply firstn_all2. unfold zlength in LOR; lia.
    - rewrite Z.min_r by lia. reflexivity. }
  rewrite FK in LINE1. replace (Z.min (zlength o) (240 - 1)) with n in LINE1 by (rewrite LOR; reflexivity).
  assert (NB : 1 <= n <= 239 /\ n <= r) by (subst n; lia).
  assert (LL : zlength (firstn 239 o) = n) by (subst n; unfold zlength in *; rewrite length_firstn; lia).
  assert (SRC : bytes_at psegsUS m1 (SPF + 192) (F_fmt_fp_lib.zb (firstn 239 o)))
    by (pose proof (rw_cells_bytes_at _ _ _ _ LINE1) as B; cbn [cells_bytes cbytes] in B; exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B))).
  assert (BYl : Forall (fun c => 0 <= c < 256) (firstn 239 o)) by (rewrite <- (firstn_skipn 239 o) in BYc; exact (proj1 (proj1 (Forall_app _ _ _) BYc))).
   
  zstep. br_f Bf. zstep. zstep. zstep.
   
  lazymatch goal with |- evt _ ?Q (MS ?R ?FF _ ?fcc None ?mm ?rom) =>
    lazymatch R with context C [Some (Z_to_bv 64 r)] => let R' := context C [Some (Z_to_bv 64 n)] in
      assert (K38 : evt psegsUS Q (MS R' FF (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0xb4c))) fcc None mm rom))
    end end.
  2:{ destruct (Z.lt_ge_cases r 239) as [LT|GE].
      - br_t Bc. clear Bc. assert (En : n = r) by (subst n; lia). rewrite En in K38. exact K38.
      - br_f Bc. clear Bc. zstep. assert (En : n = 239) by (subst n; lia). rewrite En in K38. exact K38. }
   
  zstep. zstep. zstep. zstep.
  apply evt_done.
  lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mx _) =>
    pose proof (stdout_file_munch _ m mx _ ltac:(eapply munch_trans; [exact MUs| eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; intros; lia])
                  ltac:(eapply wmono_trans; [exact WM0| exact WM1]) ltac:(intros a Ha; unfold stdout_addr in Ha; cbn in Ha |- *; lia) SOF) as SOF2
  end.
  eapply implM_post_evt_sp.
  { eapply FWS with (lo := lo) (canary := canary);
      [ intros; reflexivity | intros; reflexivity | exact TW | exact SOF2
      | rewrite unsigned_lit by lia; exact SRC | exact BYl | rewrite LL; lia
      | reflexivity | rewrite LL; reflexivity | unfold SU_RSTDOUT; reflexivity
      | rewrite unsigned_lit by lia; exact ST1 | rewrite unsigned_lit by lia; unfold FWRITE_SO_DEPTH, OUT_DEPTH; lia | unfold GLOBALS_TOP; lia
      | rewrite unsigned_lit by lia; lia | rewrite unsigned_lit by lia; rewrite LL; lia
      | rewrite !unsigned_lit by lia; right; lia
      | rewrite unsigned_lit by lia; rewrite LL; right; cbn; lia
      | rewrite unsigned_lit by lia; rewrite LL; right; cbn; lia
      | exact SSP1' | exact MI1 ]. }
  cbv beta. intros [] st2 ms2 PO2.
  destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MU3 & WM3 & MI3 & ST3 & SOF3 & SSP3).
  rewrite unsigned_lit in MU3, ST3 by lia.
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0xb5c))) by (cbn; lia).
   
  assert (TR3 : forall A cs, rw_cells psegsUS m1 A cs -> SPF <= A -> A + Z.of_nat (cells_size cs) <= 2^47 -> rw_cells psegsUS m3 A cs)
    by (intros A0 cs H HA HB; eapply (rw_cells_transport psegsUS _ m1 m3); [exact H| exact MU3| exact WM3| cbn; lia]).
  assert (TR3lo : forall A (w : word), rw_cells psegsUS m1 A [C8 w] -> A + 8 <= lo -> (A + 8 <= RSTDOUT \/ RSTDOUT + 232 <= A) ->
                    (A + 8 <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> rw_cells psegsUS m3 A [C8 w])
    by (intros A0 w H HA HB HC; eapply (rw_cells_transport psegsUS _ m1 m3); [exact H| exact MU3| exact WM3| cbn; lia]).
  apply TR3 in SC5; [| lia| cbn; lia]. apply TR3 in BD; [| lia| cbn; lia]. apply TR3 in V; [| lia| cbn; lia].
  apply TR3 in LINE1; [| lia| cbn; lia].
  apply TR3lo in GOTC; [| cbn; lia| cbn; lia| cbn; lia]. apply TR3lo in CONC; [| cbn; lia| cbn; lia| cbn; lia].
  apply evt_done. unfold S0_postSU.
  destruct (scr_merge5SU _ _ _ _ _ _ _ _ SC5) as [scr' SCR'].
   
  lazymatch type of LINE1 with rw_cells _ _ _ ?lc =>
    assert (LNm : rw_cells psegsUS m3 (SPF + 192) ([] ++ CB (cells_size lc) (cells_bytes lc) :: [])) by (apply rw_cells_merge; cbn [app]; rewrite ?app_nil_r; exact LINE1);
    replace (cells_size lc) with 240%nat in LNm by (cbn -[Z.to_nat Z.sub]; lia)
  end.
  cbn [app] in LNm.
  do 18 eexists. eexists scr', _, m3.
  split; [reflexivity|]. split; [exact FRM1|].
  split. { eapply munch_trans; [exact MU0|]. eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; intros; lia. }
  split; [eapply wmono_trans; [exact WM0| eapply wmono_trans; [exact WM1| exact WM3]]|].
  split; [exact MI3|]. split; [exact ST3|].
  split; [unfold s0_vmcSU; vat_close; exact V|].
  split; [exact SCR'|]. split; [rebandSU; exact BD|]. split; [exact LNm|].
  split; [exact SOF3|]. split; [exact SSP3| unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST; split; [exact GOTC| exact CONC]].
Qed.

Section FragsSUproof.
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
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Lemma freed_reframe_noteSU : forall F (d d' : DS) st st' m m' W (c c' : vmc),
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    RHEAP st (ac_lb F) m -> statics0SU m -> BasePSU F d st m -> suactx_ok F ->
    munch W m m' -> wmono psegsUS m m' -> wnote W (ac_lo F) (ac_sp F + 1184) ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') -> ps_heap st' = ps_heap st ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> 0 <= mv_arena c' < 2^64 ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_t d' = d_t d ->
    FreedPSU hp F d' st' m'.
  Proof using hp.
    intros F d d' st st' m m' W c c' V REL WF HP S0 BASE AOK MU WM WN MI' ST' SO' HEQ V' REL' WF' AR' EP EC ES EN ET.
    destruct BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    assert (GT : AddrUS.img_hi <= ac_lo F) by (clear - AL CE; cbn in *; lia).
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in ALO, AAB.
    assert (PM : ps_m st' = ps_m st) by (unfold ps_heap in HEQ; congruence).
    exists c'. split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact AR'|].
    split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
             eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WN]. clear - CE AL ALO. intros [l h] Hx. cbn in Hx.
             unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
    split. { destruct S0 as (armed & far & pad1 & pad2 & R1 & R2 & L1 & L2 & STC). exists armed, far, pad1, pad2.
             repeat (split; [assumption|]). unfold PDSL_STATICS in *.
             eapply rw_cells_transport; [exact STC| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    unfold BasePSU.
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame_note; [exact AEF| exact MU| exact WM| exact WN| exact GT]. }
    split; [exact SO'|].
    split. { rewrite EP. eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC, ET.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame_note; [exact UP| exact MU| exact WM| exact WN| exact GT]|].
    split; [eapply prelro_cells0_frame_note; [exact UR| exact MU| exact WN| exact GT]|].
    split; [eapply sys_cells_frame_note; [exact SYS| exact MU| exact WM| exact WN| exact GT]|].
    split; [eapply sbufs_cellsSU_frame_note; [exact SB| exact MU| exact WM| exact WN| exact GT]|].
    split; [rewrite PM; exact BRK|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WN]. clear - AAB AB47 ALO AL GT. intros [l h] Hx. cbn in Hx. unfold RAUXV_CELL. cbn. lia.
  Qed.

  Theorem frag_S0_proofSU : frag_S0_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp.
  Proof using zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp.
    unfold frag_S0_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP FP SPR SL DC DI RR FRM.
    destruct FP as (c & V & REL & WF & ARR & HP & S0 & BASE).
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    assert (GT : AddrUS.img_hi <= ac_lo F) by (clear - AL CE; cbn in *; lia).
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in AAB, ALO.
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    unfold SU_S_OFF, SU_SAVES_OFF in SAV, LINE.
    unfold lregsSU.
     
    unfold summaryD. apply implMD_modify_bind. apply implM_getD. unfold emit_raw. apply implMD_modify_bind. unfold emitD.
    set (d2 := sd_live (sd_arena d []) 0).
     
    pose proof (s0_boundsSU d WF) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
    assert (B0 : 0 <= rep < 2^32) by (clear - RR KR; lia).
    assert (VR : s0_rangesSU c) by (unfold s0_rangesSU; rewrite E12, E13, E14, E15, E18, E19, E22, E24; repeat split; lia).
    pose proof (line_summary (DslBytes.s "zlib-sysfail"%string) rep (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_n_chk d) (d_n_fail d) (d_out_bytes d) (d_digest d)
                  ltac:(cbn; discriminate) B0 B1 B2 B3 B4 B5 B6 B7 B8) as [ps [PP CAT]].
    assert (SLD : summary_lineD TGT rep d2 = firstn 239 (concat ps)).
    { unfold summary_lineD. subst d2. dvcbn. rewrite KitFacts.ltakeN_firstn. rewrite CAT. reflexivity. }
    rewrite SLD.
    pose proof (printf_pieces_length _ _ _ _ PP) as ER. rewrite CAT in ER.
    assert (LNZ : 1 <= zlength (concat ps) < 2^31).
    { rewrite CAT. pose proof (udecZ_length rep). pose proof (udecZ_length (d_steps d)). pose proof (udecZ_length (d_n_ok d)). pose proof (udecZ_length (d_n_liberr d)).
      pose proof (udecZ_length (d_n_skip d)). pose proof (udecZ_length (d_n_chk d)). pose proof (udecZ_length (d_n_fail d)). pose proof (udecZ_length (d_out_bytes d)).
      pose proof (hex16_length (d_digest d)). unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia. }
    assert (BYc : Forall (fun c => 0 <= c < 256) (concat ps)).
    { rewrite CAT. repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]. }
    eapply implMD_liftP.
    { eapply implM_keeps with (f := ps_heap); [| apply stdout_fwritex_k; intros; reflexivity].
      eapply (tr_S0SU (ac_sp F) (ac_lo F) (ps_af s) rep (ac_k F) c st CAN scr line ps _ m FR fc);
        [ exact GT | lia | unfold SU_TR_FRAME; lia | exact A16 | exact V | exact VR | exact B0
        | exact SCR | exact BD | exact LINE
        | unfold s0_argsSU; rewrite E12, E13, E14, E15, E18, E19, E22, E24; exact PP
        | exact LNZ | exact BYc | exact ST | exact SO | exact SSP | exact UP | exact MEMI | exact FRM ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (y1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & scr' & line' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SCR' & BD' & LINE' & SO' & SSP' & UP').
    apply evt_done.
    exists y1, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [rewrite N2; reflexivity|]. split; [exact FRM'|].
    assert (WN : wnote [(ac_lo F, ac_sp F); (ac_sp F, ac_sp F + 40); (ac_sp F + 192, ac_sp F + 432); (ac_sp F + 608, ac_sp F + 624); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]
                        (ac_lo F) (ac_sp F + 1184)) by (apply wnote_s0SU; clear - ALO; lia).
    split; [| split].
    -  
      split; [| subst d2; dvcbn; split; reflexivity].
      eapply (freed_reframe_noteSU F d _ st st2 m m' _ c (s0_vmcSU c));
        try first [exact V| exact REL| exact WF| exact HP| exact S0| exact BASE| exact AOK| exact MU| exact WM| exact WN| exact MI'| exact ST'| exact SO'| exact HEQ| exact V'].
      + subst d2. pose proof REL as RL. unfold vm_rel, s0_vmcSU in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity.
      + subst d2. destruct WF; constructor; dvcbn; try assumption; try lia.
      + unfold s0_vmcSU. dvcbn. lia.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
    -  
      unfold sprivSU, SU_S_OFF, SU_SAVES_OFF.
      split; [exists scr'; exact SCR'|].
      split; [exact BD'|].
      split; [exists line'; exact LINE'|].
      eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
    - refine (presSU_of_munch_note F st [] m m' _ _ CE _ MU WM _); [rewrite app_nil_r; exact HP| clear - ALO; lia|].
      apply wnote_s0SU; unfold SU_TR_FRAME; clear - ALO; lia.
  Qed.
End FragsSUproof.
