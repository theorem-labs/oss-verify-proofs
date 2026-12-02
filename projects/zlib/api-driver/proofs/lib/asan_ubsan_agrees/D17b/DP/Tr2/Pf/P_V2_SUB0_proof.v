(*                          (api r2          PLAIN, pin            , lps         ): the proof of segment P_V2_SUB0,
   statement D17b/DP/Tr2/Seg/P_V_stmts.V_check_stmt 1 (the VM check "expect digest", entry target_run+0x61c; it ends at the
   join target_run+0x3b30, through the fail tail target_run+0x3414 when the check fails).
                   11-15 proofs                        (V_digest_proof, l.85-172) and                      (the machine walk
   tr_V1), the same steps. The helpers every check arm shares (chk_finish, minv_machine, the readers' evaluation, tr_Twg_ret,
   pf_str, hex16_length, ...) are in D17b/DP/Tr2/Pf/P_Vchk_lib.v (one copy,                     ; it superseded this file's
   first version d3ae1caa2bdc, which carried them inline).
   r2 changes: V at SPF+520 (11-15: +536); frame 1328 (11-15: 1344); the r2 loop register file (Tr2/PSpFrame.plregs, no x26);
   the r2 labels: the arm target_run+0x61c; the short line target_run+0x62c, its note block target_run+0x1f48 (ra
   target_run+0x1f50, a `j T_fail` stub, P_tr_V.tr_F_stub); the u64 call target_run+0x2854 (ra target_run+0x2860); the
   pass / FAIL strings target_run+0x2fe4 / target_run+0x2868; the want/got note target_run+0x2fec, target_run+0x319c (ra
   target_run+0x31ac, P_Vchk_lib.tr_Twg_ret); the r2 rodata names AddrP.a_target_run_13 (short format), _73 (want/got
   format); the callee dsl_vop_u64 (the r2 name of the 11-15 dsl_u64, the same code shape), through       's
   D17b/DP/Tr2/Sp/P_u16_u64.P_dsl_u64_spec (built library module, RULING        ).
   Section hypotheses (        R1,    , R3,    ;                         section 2): LR_FRAME, LR_VM (Tr2/ArmStmtP.arm_machP
   fields lr_frame, lr_vm; 11-15 AMP, P_fr_vchk.v:47); TW (11-15 P_fr_vchk.v:48); note_siteP_r2 (11-15 note_siteP,
   P_fr_note.v:423, used at P_fr_vchk.v:53, :114, :154; site D17b/DP/Tr2/Sites/note_siteP_r2). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_tr_V.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_Vchk_lib.   (* LAST: the shared check-arm helpers *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* =================================================================== *)
(** ** The r2 rodata of the digest arm (r2 names of the 11-15 P_tr_Vc.v:22 constants; pass / FAIL: P_Vchk_lib.pf_str) *)
(* =================================================================== *)
Definition P_FMT_DIGEST_SHORT : Z := AddrP.a_target_run_13.  Definition P_FMT_DIGEST : Z := AddrP.a_target_run_73.

(* =================================================================== *)
(** ** The machine walk of the digest arm on r2 (11-15 P_tr_Vc.v:73-107, r2 offsets / frame / registers) *)
(* =================================================================== *)
Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_JOIN, P_DSL_VNOTE, P_DSL_U64, P_V_DIGEST,
                         P_T_FAIL, P_FMT_DIGEST_SHORT, P_FMT_DIGEST, P_STR_PASS, P_STR_FAIL in *.

(** ** V_digest, target_run+0x61c: "if (avail < 8) FAIL-line else { want = dsl_vop_u64(V); ok = want == digest; line(want, digest, ok) }" *)
Lemma tr_V1 : forall (Q : machine_state -> Prop) (SPF cfg cfgl lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x12 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= lo -> lo + 32 <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> opnd_pre (SPF + 520) v payload -> mv_prog v + mv_prog_len v <= lo -> stk psegs m lo SPF ->
  (* exit 1: fewer than 8 operand bytes: dsl_vnote(V, short format), ra target_run+0x1f50 *)
  (mv_frame_end v - mv_pc v < 8 ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1f50))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_DIGEST_SHORT) x12 (Z_to_bv 64 (mv_pc v)) x14 x15 x16 x17 x18 x19
                          (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: at the want/got note with want = the u64 operand, got = digest, ra target_run+0x31ac *)
  (forall (m' : word -> option byte), 8 <= mv_frame_end v - mv_pc v ->
     let want := fst (u64_fun (mv_frame_end v) payload (mv_pc v)) in
     VAT psegs m' (SPF + 520) (set_pc v (snd (u64_fun (mv_frame_end v) payload (mv_pc v)))) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + 520 + 16, SPF + 520 + 24); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SPF ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x31ac))) x3 x4 x5 x6 x7 (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 want)
                          (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_DIGEST) (Z_to_bv 64 want) (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 (pf_str (want =? mv_digest v)))
                          x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v)) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_DIGEST) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros LO0 LO SPB V WF MI PB PRE PLO ST K1 K2. cbv zeta in K2.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_digest v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof PRE as (_ & _ & _ & PL & LE & FE & _).
  pose proof (u64_bounds (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [WR WP].
  set (want := fst (u64_fun (mv_frame_end v) payload (mv_pc v))) in *.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 8) as [LT|GE].
  { clear K2. unf.
    (* sub avail ; li 7 ; bgeu 7,avail -> short *)
    zstep. zstep. zstep. br_t Br. clear Br.
    (* auipc ; addi fmt ; j +0x1f48 ; addi a0 ; jal dsl_vnote *)
    zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  clear K1.
  destruct (Z.eqb_spec want (mv_digest v)) as [E|NE].
  - assert (OK : (want =? mv_digest v) = true) by (apply Z.eqb_eq; exact E). rewrite ?OK in K2. cbn [pf_str] in K2. unf.
    zstep. zstep. zstep. br_f Br. clear Br.
    (* j +0x2854 ; ld digest ; addi a0 ; jal dsl_vop_u64 *)
    zstep. vat_open V. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SPF + 520) v) by (vat_close; exact V) end. clear V.
    eapply evt_cut; [eapply (P_dsl_u64_spec SPF (SPF + 520) v payload lo); [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]|].
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & y14 & m' & -> & MU & WM & MI' & V' & PB' & ST').
    rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x2860))) by (cbn; lia). fold want.
    (* mv s1,a0 ; beq want,digest (taken) *)
    zstep. zstep. br_t Br. clear Br.
    (* auipc ; addi pass ; auipc ; addi fmt ; j +0x319c ; addi a0 ; mv a2,s1 ; mv a3,s0 ; jal dsl_vnote *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (K2 m'); [exact GE| exact V'| exact PB'| exact MU| exact WM| exact MI'| exact ST'].
  - assert (OK : (want =? mv_digest v) = false) by (apply Z.eqb_neq; exact NE). rewrite ?OK in K2. cbn [pf_str] in K2. unf.
    zstep. zstep. zstep. br_f Br. clear Br.
    zstep. vat_open V. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SPF + 520) v) by (vat_close; exact V) end. clear V.
    eapply evt_cut; [eapply (P_dsl_u64_spec SPF (SPF + 520) v payload lo); [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]|].
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & y14 & m' & -> & MU & WM & MI' & V' & PB' & ST').
    rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x2860))) by (cbn; lia). fold want.
    (* mv s1,a0 ; beq want,digest (not taken) *)
    zstep. zstep. br_f Br. clear Br.
    (* auipc ; addi FAIL ; j +0x2fec ; auipc ; addi fmt ; j +0x319c ; addi a0 ; mv a2,s1 ; mv a3,s0 ; jal dsl_vnote *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (K2 m'); [exact GE| exact V'| exact PB'| exact MU| exact WM| exact MI'| exact ST'].
Qed.

(* =================================================================== *)
(** ** The segment *)
(* =================================================================== *)
Section FrVchk.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (** the 11-15 AMP (P_fr_vchk.v:47, arm_machP) carried as the two fields this proof uses (RULING    ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** 11-15 P_fr_vchk.v:48 *)
  Hypothesis TW : towrite_stmt.
  (** the callee dsl_vnote at target_run+0x1f4c and target_run+0x31a8 (11-15 P_fr_note.v:423 note_siteP; site
      D17b/DP/Tr2/Sites/note_siteP_r2) *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  (* ------------------------------------------------------------------ *)
  (** ** sub 1: digest (11-15 P_fr_vchk.v:85) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_digest_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_digest _ WF) as RDG. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PLO : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; unfold zlength in *; lia).
    unfold lregsP, plregs, wz, P_V_OFF in *.
    assert (OPRE : opnd_pre (ac_sp F + 520) c (to_bytes (d_prog d))).
    { unfold opnd_pre, VSIZE. rewrite to_bytes_length, E1, E2, E3, E5. unfold zlength in *. split; [exact WFC| repeat split; lia]. }
    (* the model up to the midpoint *)
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => chk_mid librep hp F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LR_FRAME LR_VM F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd]. unfold DSL_VOP_DIGEST. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 1) with P_V_DIGEST.
    replace (Z_to_bv 64 (d_fe d)) with (Z_to_bv 64 (mv_frame_end c) : word) by (rewrite E5; reflexivity).
    replace (Z_to_bv 64 (d_pc d)) with (Z_to_bv 64 (mv_pc c) : word) by (rewrite E3; reflexivity).
    eapply (tr_V1 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| lia| exact V| exact WFC| exact MEMI| exact PB| exact OPRE| exact PLO| exact ST| |].
    - (* fewer than 8 bytes: the short FAIL line, ret false *)
      intros LT. rewrite E5, E3 in LT.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (note_siteP_r2 librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl
                  F K d st m s sv FMT_expect_digest_short _ [] P_FMT_DIGEST_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_side line_expect_digest_short .. | exact OB | exact FRM ]. }
      cbv beta. intros [] d3 st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x1f50))) by (cbn; lia).
      apply implMD_ret. eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x1f50))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1f50))), t0, t1, t2, x8, x9, a0, a1, a2, a3, a4, a5, a6, a7, x18, x19, t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact PR3|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_fail. lia.
    - (* want = dsl_vop_u64; the want/got line; ret (want =? digest) *)
      intros m' GE. rewrite E5, E3 in GE. cbv zeta. rewrite E5, E3. intros V' PB' MU' WM' MI' ST'.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      set (uf := u64_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)) in *.
      pose proof (u64_bounds (d_fe d) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as [WR WP]. fold uf in WR, WP.
      set (d2 := sd_pc d (snd uf)).
      eapply (implMD_bind_eval _ _ d (fst uf) d2 st).
      { rewrite dsl_u64_eval, (u64D_fun d (vw_prog _ WF)) by lia. subst uf d2. reflexivity. }
      apply implM_getD. cbv beta.
      (* MemInvP of d2 at m' *)
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (set_pc c (snd uf))).
      { subst d2. pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF2 : vm_wf d2) by (subst d2; destruct WF; constructor; dvcbn; try assumption; lia).
      assert (SPR2 : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU'| exact WM'| cbn; lia| cbn; lia]).
      assert (MINV2 : MINV F d2 st m').
      { eapply (minv_reframe librep hp LR_FRAME LR_VM F d d2 st m m' _ c (set_pc c (snd uf)) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU'| exact WM'| exact MI'| exact V'| exact ST'| exact REL2| exact WF2].
        all: try (subst d2; dvcbn; reflexivity). all: reframe_sides. eapply spriv_band. exact SPR2. }
      assert (DC2 : dconst K d2) by (subst d2; exact DC).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; lia).
      assert (DG2 : d_digest d2 = mv_digest c) by (subst d2; dvcbn; symmetry; exact E24).
      rewrite DG2.
      set (ok := fst uf =? mv_digest c).
      pose proof (hex16_length (fst uf)) as LN1. pose proof (hex16_length (mv_digest c)) as LN2.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      rewrite <- E24 in RDG.
      eapply implMD_bind.
      { eapply (note_siteP_r2 librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl
                  F K d2 st m' s sv FMT_expect_digest _ [PA_lu (fst uf); PA_lu (mv_digest c); PA_s (pass_fail ok)] P_FMT_DIGEST []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite (unsigned_lit (fst uf)) by lia; rewrite (unsigned_lit (mv_digest c)) by lia;
            split; [lia| split; [lia| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]
          | unfold pass_fail; apply line_expect_digest; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LN1, LN2, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      cbv beta. intros [] d3 st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x31ac))) by (cbn; lia).
      apply implMD_ret. eapply (tr_Twg_ret _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (fst uf) (mv_digest c)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x31ac))), t0, t1, t2, (Z_to_bv 64 (mv_digest c)), (Z_to_bv 64 (fst uf)), a0, a1, a2, a3, a4, a5, a6, a7, x18, x19, t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
      split; [eapply presP_trans; [| exact PR3]; eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU'| exact WM'| unfold wbelow; repeat constructor; cbn; lia]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_fail. subst d2. dvcbn. lia.
  Qed.
End FrVchk.
