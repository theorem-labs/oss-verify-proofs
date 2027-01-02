(*                          PROOF of the fixed statement U_S07_U0.frag_U0_stmtP (api r2          UBSAN, pin                     ,
   lps         ): target_run+0x2a6c (dsl_unreached inlined, the loop left by the budget) .. target_run+0x2afc.
   Route: the 11-15 D17b/DP/Sp/P_fr_u0.v (frag_U0_proof) with the r2 UBSan frame, register roles and offsets (        UBSan
   section: the r2 UBSan walk has the plain shape). The machine walk of the segment's own 38 instructions is in this file
   (tr_U0_entry .. uloopv_facts, from 11-15 P_tr_U0.v); r2 UBSan changes: no flag test at the entry ([li s0,0] only),
   the UBSan dsl_frame_hdr with its 32-byte frame (site below), clang's pointer guard on the prog[pc] read (the paths to
   target_run+0x2c80 are shown not taken). Only modules of       are imported (   ).
   Section hypotheses (R1, R3,    ,    ; every statement from a published file,                 section 1):
     AMP                   : arm_machP .. librep hp   (11-15 P_fr_u0.v l.60; only the fields lr_frame, lr_vm are used)
     TW                    : towrite_stmt             (11-15 P_fr_u0.v l.61;    , discharged by towrite_proof_r2)
     dsl_frame_hdr_spec_r2 : sites/du/dsl_frame_hdr_spec_r2.v (           , md5         ) for the 11-15 PROVED
                             P_dsl_frame_hdr_spec (P_frame_hdr.v l.102) the 11-15 walk calls at P_tr_U0.v l.159
     note_siteP_r2         : sites/du/note_siteP_r2.v (             , md5         ) for the 11-15 PROVED note_siteP
                             (P_fr_note.v l.423) the 11-15 proof calls at P_fr_u0.v l.227
   The 11-15 PROVED minv_reframe (P_fr_lib.v l.444, called at P_fr_u0.v l.188, l.213) is the BUILT DU P_fr_lib's (   ,    ;
   v1 43a251b5 took it as the site minv_reframe_r2).
   Small pure lemmas of the 11-15 P_fr_loop.v / P_fr_u0.v with no built DU twin are proved here under their own names (   );
   P_fr_lib.v's come from its built DU twin, PA_model.v's udecZ_length from DU PA_model. Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.   (* qualified: they shadow DslState names *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S07_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.   (*       's DU twin of the 11-15 P_fr_lib,          *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.         (* udecZ_length, qualified; 363bff19 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_frame_hdr_spec_r2 note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes.   (* qualified: the walk's Bytes.lor_lt_pow2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the 11-15 names of the header functions, read as the dsl_frame_hdr site's [_r2] constants (parsing only) *)
#[local] Abbreviation hbyte := hbyte_r2 (only parsing).
#[local] Abbreviation frame_hdr_fun := frame_hdr_fun_r2 (only parsing).
#[local] Abbreviation hdr_raw := hdr_raw_r2 (only parsing).
#[local] Abbreviation hdr_pc := hdr_pc_r2 (only parsing).
#[local] Abbreviation hdr_fe := hdr_fe_r2 (only parsing).
#[local] Abbreviation hdr_post_vmc := hdr_post_vmc_r2 (only parsing).
#[local] Abbreviation hdr_pre := fetch_pre_r2 (only parsing).

(* ===================================================================== *)
(** ** The r2 UBSan machine walk of target_run+0x2a6c .. target_run+0x2afc (this seat's; 11-15 D17b/DP/Sp/P_tr_U0.v) *)
(* ===================================================================== *)
(** the FAIL line's format string in the r2 UBSan image (the plain twin is                              = AddrP.a_target_run_92) *)
Definition P_FMT_UNREACHED : Z := AddrU.a_target_run_89.   (* .rodata "expect unreached n=%lu budget=%lu FAIL." *)

Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_BASIS, P_U0_BODY, P_U0_T98, P_U0_TAIL, P_TD_HEAD, P_UNREACHED,
  P_DSL_VNOTE, P_FMT_UNREACHED in *.

(** ** tr_U0_entry: target_run+0x2a6c [li s0,0], then the loop body target_run+0x2a70 *)
Lemma tr_U0_entry : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_U0_BODY) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs)).
Proof. intros until x31. intros K. unf. zstep. exact K. Qed.

(** ** tr_U0_t98: target_run+0x2ab8 — pc := frame_end (a1); loop while frame_end < prog_len *)
Lemma tr_U0_t98 : forall (Q : machine_state -> Prop) (SPF cfg cfgl lo n : Z) (v1 : vmc) (payload : list byte) (m0 m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> VAT psegs m (SPF + 504) v1 -> vmc_wf v1 -> mem_inv psegs m ->
  munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m0 m -> wmono psegs m0 m -> stk psegs m lo SPF -> lo <= SPF ->
  u8ro psegs m (mv_prog v1) payload -> Z.of_nat (length payload) = mv_prog_len v1 ->
  (mv_prog v1 + mv_prog_len v1 <= SPF + 504 \/ SPF + 504 + VSIZE <= mv_prog v1) ->
  (forall (m' : word -> option byte), mv_frame_end v1 < mv_prog_len v1 ->
     VAT psegs m' (SPF + 504) (set_pc v1 (mv_frame_end v1)) -> u8ro psegs m' (mv_prog v1) payload -> stk psegs m' lo SPF ->
     munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m0 m' -> wmono psegs m0 m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U0_BODY) fc None m' (seg_rom psegs))) ->
  (forall (m' : word -> option byte), mv_prog_len v1 <= mv_frame_end v1 ->
     VAT psegs m' (SPF + 504) (set_pc v1 (mv_frame_end v1)) -> u8ro psegs m' (mv_prog v1) payload -> stk psegs m' lo SPF ->
     munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m0 m' -> wmono psegs m0 m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U0_TAIL) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_U0_T98) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI MU WM ST LOS PB PL SEP K1 K2. unf. unfold VSIZE in SEP.
  pose proof (wf_prog_len v1 WF) as R1. pose proof (wf_frame_end v1 WF) as R2. pose proof (wf_prog v1 WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  vat_open V.
  (* ld a0 = prog_len ; sd a1 -> pc ; bltu a1,a0 *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v1) (mv_prog_len v1)) as [LT|GE].
  - br_t Br. clear Br. eapply K1; [exact LT| vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. eapply K2; [exact GE| vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
Qed.

(** ** tr_U0_tail: target_run+0x2ac4 — n = 0: straight to the teardown; n <> 0: counters, failed := 1, the FAIL line's
    dsl_vnote call (target_run+0x2af8, return to target_run+0x2afc) *)
Definition utail_vmc (v : vmc) (n : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + n) (mv_n_fail v + n)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma tr_U0_tail : forall (Q : machine_state -> Prop) (SPF cfg cfgl n : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> 0 <= n -> mv_n_chk v + n < 2^64 -> mv_n_fail v + n < 2^64 ->
  VAT psegs m (SPF + 504) v -> vmc_wf v -> mem_inv psegs m ->
  (n = 0 -> evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                               F (Z_to_bv 64 P_TD_HEAD) fc None m (seg_rom psegs))) ->
  (forall (m' : word -> option byte), n <> 0 ->
     VAT psegs m' (SPF + 504) (utail_vmc v n) -> munch [(SPF + 624, SPF + 644)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_TD_HEAD) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 P_FMT_UNREACHED) (Z_to_bv 64 n)
                          (Z_to_bv 64 (mv_step_max v)) x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_U0_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB N0 B1 B2 V WF MI K0 K1. unf.
  pose proof (munch_refl [(SPF + 624, SPF + 644)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_n_chk v WF) as R1. pose proof (wf_n_fail v WF) as R2. pose proof (wf_step_max v WF) as R3. unfold zu64 in R1, R2, R3.
  (* beqz s0 -> teardown *)
  zstep. destruct (Z.eq_dec n 0) as [E0|NE0].
  { br_t Br. clear Br. apply (K0 E0). }
  br_f Br. clear Br.
  vat_open V.
  (* ld n_chk ; ld n_fail ; ld step_max ; add ; add ; sd ; sd ; sw failed ; auipc ; addi a1 ; addi a0 ; mv a2 ; jal vnote *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (K1 _ NE0); [unfold utail_vmc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------ *)
(** ** pure facts of the header function (11-15 D17b/DP/Sp/P_frame_hdr.v l.42-76, over the site's definitions) *)
(* ------------------------------------------------------------------ *)
Lemma hbyte_range : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte pl payload pc) < 256 /\ pc <= snd (hbyte pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold hbyte. destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

Lemma frame_hdr_fun_bounds : forall pl payload pc0, 0 <= pc0 <= pl ->
  0 <= hdr_raw pl payload pc0 < 256 /\ pc0 <= hdr_pc pl payload pc0 <= hdr_fe pl payload pc0 /\ hdr_fe pl payload pc0 <= pl.
Proof.
  intros pl payload pc0 H0. unfold hdr_raw, hdr_pc, hdr_fe, frame_hdr_fun.
  pose proof (hbyte_range pl payload pc0 H0) as [R1 P1].
  destruct (hbyte pl payload pc0) as [raw pc1]; cbn [fst snd] in R1, P1.
  pose proof (hbyte_range pl payload pc1 ltac:(lia)) as [R2 P2].
  destruct (hbyte pl payload pc1) as [lenb pc2]; cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3].
    destruct (hbyte pl payload pc2) as [lo pc3]; cbn [fst snd] in R3, P3.
    pose proof (hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4].
    destruct (hbyte pl payload pc3) as [hi pc4]; cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo + 256 * hi) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

Lemma hdr_post_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> vmc_wf (hdr_post_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (wf_pc v WF) as R1. pose proof (wf_prog_len v WF) as R2. unfold zu64 in R1, R2.
  pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (A & B & C).
  destruct WF; split; cbn; try assumption; unfold zu64; lia.
Qed.

(* ------------------------------------------------------------------ *)
(** ** the loop's counting function (11-15 D17b/DP/Sp/P_tr_U0.v l.20-77) *)
(* ------------------------------------------------------------------ *)
(** one iteration: the count increment *)
Definition ucnt (pl : Z) (payload : list byte) (pc : Z) : Z :=
  let '(raw, pc', fe) := frame_hdr_fun pl payload pc in
  if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0.

Lemma ucnt_range : forall pl payload pc, 0 <= ucnt pl payload pc <= 1.
Proof.
  intros. unfold ucnt. destruct (frame_hdr_fun pl payload pc) as [[raw pc'] fe].
  destruct (raw =? 255); [| lia]. destruct (fe =? pc'); [lia|]. destruct (Z.lor (zbyte_at payload pc') 8 =? 8); lia.
Qed.

(** strict progress of a header read inside the program *)
Lemma hdr_fe_gt : forall pl payload pc, 0 <= pc < pl -> pc < hdr_fe pl payload pc.
Proof.
  intros pl payload pc H. unfold hdr_fe, frame_hdr_fun.
  unfold hbyte at 1. replace (pc <? pl) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof (hbyte_range pl payload (pc + 1) ltac:(lia)) as [R2 P2]. destruct (hbyte pl payload (pc + 1)) as [lenb pc2]. cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3]. destruct (hbyte pl payload pc2) as [lo8 pc3]. cbn [fst snd] in R3, P3.
    pose proof (hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4]. destruct (hbyte pl payload pc3) as [hi8 pc4]. cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo8 + 256 * hi8) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

(** V after one iteration: the header decode, then pc := frame_end *)
Definition ubody_vmc (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in set_pc v1 (mv_frame_end v1).

Lemma ubody_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> vmc_wf (ubody_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (hdr_post_wf v payload WF LE) as W1. unfold ubody_vmc.
  pose proof (wf_frame_end _ W1) as R. destruct W1; split; cbn in *; try assumption.
Qed.

Local Ltac fix_ret :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?q)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 q)) with (Z_to_bv 64 q) by (symmetry; apply ret_pc_even; [lia| reflexivity])
  end.

Section Body.
  Hypothesis dsl_frame_hdr_spec_r2 : dsl_frame_hdr_spec_r2_stmt.

  (** ** tr_U0_body: target_run+0x2a70 .. +0x2ab4: [jal dsl_frame_hdr], the count test, into the common end +0x2ab8 *)
  Lemma tr_U0_body : forall (Q : machine_state -> Prop) (SPF cfg cfgl lo n : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> 0 <= n -> n + 1 < 2^64 ->
    stk psegs m lo SPF -> lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
    VAT psegs m (SPF + 504) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> hdr_pre (SPF + 504) v payload ->
    mv_pc v < mv_prog_len v ->
    (* exit 1: another header to walk *)
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 : word), hdr_fe (mv_prog_len v) payload (mv_pc v) < mv_prog_len v ->
       VAT psegs m' (SPF + 504) (ubody_vmc v payload) -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl y1 x3 x4 x5 x6 x7 (Z_to_bv 64 (n + ucnt (mv_prog_len v) payload (mv_pc v))) x9 y10 y11 y12 y13 y14
                    x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_U0_BODY) fc None m' (seg_rom psegs))) ->
    (* exit 2: the walk reached prog_len *)
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 : word), mv_prog_len v <= hdr_fe (mv_prog_len v) payload (mv_pc v) ->
       VAT psegs m' (SPF + 504) (ubody_vmc v payload) -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl y1 x3 x4 x5 x6 x7 (Z_to_bv 64 (n + ucnt (mv_prog_len v) payload (mv_pc v))) x9 y10 y11 y12 y13 y14
                    x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_U0_TAIL) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_U0_BODY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB N0 N1 ST LO SEPP V PB MI PRE PCLT K1 K2.
    pose proof PRE as (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4. pose proof (wf_prog v WF) as R5. unfold zu64 in R3, R4, R5.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    pose proof (hdr_fe_gt (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as HG.
    (* the common end target_run+0x2ab8, reached with the count register = n + ucnt on every path *)
    assert (T98 : forall (c : Z) (mq : word -> option byte) (z1 w10 w12 w13 w14 : word), c = n + ucnt (mv_prog_len v) payload (mv_pc v) ->
      VAT psegs mq (SPF + 504) (hdr_post_vmc v payload) -> mem_inv psegs mq ->
      munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m mq -> wmono psegs m mq ->
      u8ro psegs mq (mv_prog v) payload -> stk psegs mq lo SPF ->
      evt psegs Q (MS (plregs SPF cfg cfgl z1 x3 x4 x5 x6 x7 (Z_to_bv 64 c) x9 w10 (Z_to_bv 64 (hdr_fe (mv_prog_len v) payload (mv_pc v)))
                           w12 w13 w14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_U0_T98) fc None mq (seg_rom psegs))).
    { intros c mq z1 w10 w12 w13 w14 -> Vq MIq MUq WMq PBq STq.
      eapply (tr_U0_t98 Q SPF cfg cfgl lo (n + ucnt (mv_prog_len v) payload (mv_pc v)) (hdr_post_vmc v payload) payload m mq F fc);
        [lia| lia| exact Vq| apply (hdr_post_wf v payload WF); lia| exact MIq| exact MUq| exact WMq| exact STq| lia| exact PBq| exact PL| exact SEP| |].
      - intros m' LT V' PB' ST' MU' WM' MI'. eapply K1; [exact LT| exact V'| exact PB'| exact ST'| exact MU'| exact WM'| exact MI'].
      - intros m' GE V' PB' ST' MU' WM' MI'. eapply K2; [exact GE| exact V'| exact PB'| exact ST'| exact MU'| exact WM'| exact MI']. }
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_BASIS, P_U0_BODY in K1, K2, T98 |- *.
    (* add a0,sp,504 ; jal dsl_frame_hdr *)
    zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_frame_hdr_spec_r2 SPF (SPF + 504) v payload lo m F fc); [exact V| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]. }
    intros ms' (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
    fix_ret.
    vat_open V1. unfold hdr_post_vmc in V1. vmcbn_in V1.
    set (raw := hdr_raw (mv_prog_len v) payload (mv_pc v)) in *.
    set (pc' := hdr_pc (mv_prog_len v) payload (mv_pc v)) in *.
    set (fe := hdr_fe (mv_prog_len v) payload (mv_pc v)) in *.
    assert (UC : ucnt (mv_prog_len v) payload (mv_pc v) =
                 (if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0)).
    { unfold ucnt. subst raw pc' fe. unfold hdr_raw, hdr_pc, hdr_fe. destruct (frame_hdr_fun (mv_prog_len v) payload (mv_pc v)) as [[a b] c]. reflexivity. }
    (* ld a1 = frame_end ; bne raw,s7(255) -> +0x2ab8 *)
    zstep. zstep.
    destruct (Z.eqb_spec raw 255) as [E255|N255].
    2:{ (* not a VM frame: no count *)
        br_t Br. clear Br.
        apply (T98 n); [rewrite UC; replace (raw =? 255) with false by (symmetry; apply Z.eqb_neq; exact N255); lia
                       | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1]. }
    br_f Br. clear Br.
    (* ld a0 = pc ; beq fe,pc' -> +0x2ab4 count *)
    zstep. zstep.
    destruct (Z.eqb_spec fe pc') as [EQ|NE].
    { br_t Br. clear Br. (* +0x2ab4: addi s0,s0,1 *) zstep.
      apply (T98 (n + 1)); [rewrite UC; replace (raw =? 255) with true by (symmetry; apply Z.eqb_eq; exact E255);
                             replace (fe =? pc') with true by (symmetry; apply Z.eqb_eq; exact EQ); lia
                           | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1]. }
    br_f Br. clear Br.
    assert (PCLT' : pc' < mv_prog_len v) by lia.
    (* ld a2 = prog ; add a0 = prog + pc' ; bltu a0,a2 -> UBSan handler (not taken) *)
    zstep. zstep. zstep. br_f K2b. clear K2b.
    (* snez ; seqz ; xor ; beqz -> handler (not taken) ; beqz prog -> handler (not taken) *)
    zstep. zstep. zstep. rewrite (ptr_guard_xor (mv_prog v) (mv_prog v + pc')) by lia.
    zstep. br_f K3. clear K3.
    zstep. br_f K4. clear K4.
    (* lbu a0 = prog[pc'] ; ori ; beq (b|8),s4(8) -> +0x2ab8 no count *)
    destruct (nth_error_in payload pc' ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegs _ (mv_prog v) payload pc' b (wa (mv_prog v + pc')) PB1 NB ltac:(lia) eq_refl) as RD.
    pose proof (zbyte_at_range payload pc') as BR.
    pose proof (Bytes.lor_lt_pow2 (zbyte_at payload pc') 8 8 ltac:(change (2^8) with 256; lia) ltac:(cbn; lia)) as LR. change (2^8) with 256 in LR.
    zstep. zstep. zstep. rewrite <- ZB.
    destruct (Z.eqb_spec (Z.lor (zbyte_at payload pc') 8) 8) as [B8|NB8].
    - br_t Br. clear Br.
      apply (T98 n); [rewrite UC; replace (raw =? 255) with true by (symmetry; apply Z.eqb_eq; exact E255);
                      replace (fe =? pc') with false by (symmetry; apply Z.eqb_neq; exact NE);
                      replace (Z.lor (zbyte_at payload pc') 8 =? 8) with true by (symmetry; apply Z.eqb_eq; exact B8); lia
                     | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1].
    - br_f Br. clear Br. (* +0x2ab4: addi s0,s0,1 *) zstep.
      apply (T98 (n + 1)); [rewrite UC; replace (raw =? 255) with true by (symmetry; apply Z.eqb_eq; exact E255);
                            replace (fe =? pc') with false by (symmetry; apply Z.eqb_neq; exact NE);
                            replace (Z.lor (zbyte_at payload pc') 8 =? 8) with false by (symmetry; apply Z.eqb_neq; exact NB8); lia
                           | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1].
  Qed.

  (** ** the whole do-while: iterate [tr_U0_body] (fuel = any bound on prog_len - pc) — 11-15 P_tr_U0.v l.215-273 *)
  Fixpoint uloopv (fuel : nat) (v : vmc) (payload : list byte) (n : Z) : Z * vmc :=
    match fuel with
    | O => (n, v)
    | S f => let n' := n + ucnt (mv_prog_len v) payload (mv_pc v) in
             let v' := ubody_vmc v payload in
             if hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v then uloopv f v' payload n' else (n', v')
    end.

  Lemma ubody_facts : forall v payload, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v ->
    mv_prog (ubody_vmc v payload) = mv_prog v /\ mv_prog_len (ubody_vmc v payload) = mv_prog_len v
    /\ mv_pc (ubody_vmc v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
    /\ mv_frame_end (ubody_vmc v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
    /\ mv_pc v < mv_pc (ubody_vmc v payload) <= mv_prog_len v.
  Proof.
    intros v payload WF PC. unfold ubody_vmc, hdr_post_vmc. cbn.
    pose proof (hdr_fe_gt (mv_prog_len v) payload (mv_pc v) PC). pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)).
    repeat split; try reflexivity; lia.
  Qed.

  Lemma tr_U0_loop : forall (fuel : nat) (Q : machine_state -> Prop) (SPF cfg cfgl lo n : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> 0 <= n -> n + Z.of_nat fuel < 2^63 ->
    mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
    stk psegs m lo SPF -> lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
    VAT psegs m (SPF + 504) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> hdr_pre (SPF + 504) v payload ->
    mv_pc v < mv_prog_len v ->
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 : word),
       let '(n', v') := uloopv fuel v payload n in
       VAT psegs m' (SPF + 504) v' -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl y1 x3 x4 x5 x6 x7 (Z_to_bv 64 n') x9 y10 y11 y12 y13 y14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_U0_TAIL) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_U0_BODY) fc None m (seg_rom psegs)).
  Proof.
    induction fuel as [|f IH]; intros until x31; intros SP0 SPB N0 NF FU ST LO SEPP V PB MI PRE PCLT K; [exfalso; cbn in FU; lia|].
    pose proof PRE as (WF & _ & _ & _ & PL & PCPL & PP & SEP).
    pose proof (wf_pc v WF) as R3. unfold zu64 in R3.
    pose proof (ucnt_range (mv_prog_len v) payload (mv_pc v)) as C.
    pose proof (ubody_facts v payload WF ltac:(lia)) as (E1 & E2 & E3 & E4 & E5).
    eapply (tr_U0_body Q SPF cfg cfgl lo n v payload m F fc); try assumption; try lia.
    - (* iterate *)
      intros m' y1 y10 y11 y12 y13 y14 LT V' PB' ST' MU' WM' MI'.
      cbn [uloopv] in K. replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with true in K by (symmetry; apply Z.ltb_lt; exact LT).
      eapply (IH Q SPF cfg cfgl lo (n + ucnt (mv_prog_len v) payload (mv_pc v)) (ubody_vmc v payload) payload m' F fc);
        [exact SP0| exact SPB| lia| rewrite Nat2Z.inj_succ in NF; lia| rewrite E2, E3; cbn in FU; lia
        | exact ST'| exact LO| rewrite E1, E2; exact SEPP
        | exact V'| rewrite E1; exact PB'| exact MI'| | rewrite E3, E2; exact LT|].
      + destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). split; [apply ubody_wf; [exact A1| lia]|].
        rewrite E1, E2, E3.
        pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)). repeat split; try assumption; lia.
      + intros m'' z1 z10 z11 z12 z13 z14.
        destruct (uloopv f (ubody_vmc v payload) payload (n + ucnt (mv_prog_len v) payload (mv_pc v))) as [n' v'] eqn:EU.
        intros V'' PB'' ST'' MU'' WM'' MI''. rewrite E1 in PB''.
        eapply K; [exact V''| exact PB''| exact ST''| | eapply wmono_trans; [exact WM'| exact WM'']| exact MI''].
        eapply munch_trans; [exact MU'| exact MU''].
    - (* done *)
      intros m' y1 y10 y11 y12 y13 y14 GE V' PB' ST' MU' WM' MI'.
      cbn [uloopv] in K. replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with false in K by (symmetry; apply Z.ltb_ge; exact GE).
      eapply K; [exact V'| exact PB'| exact ST'| exact MU'| exact WM'| exact MI'].
  Qed.
End Body.

(** what the composition needs about the walk's result — 11-15 P_tr_U0.v l.310-336 *)
Lemma uloopv_facts : forall fuel v payload n, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v -> 0 <= n ->
  mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
  n <= fst (uloopv fuel v payload n) <= n + Z.of_nat fuel
  /\ vmc_wf (snd (uloopv fuel v payload n))
  /\ mv_prog (snd (uloopv fuel v payload n)) = mv_prog v /\ mv_prog_len (snd (uloopv fuel v payload n)) = mv_prog_len v
  /\ mv_pc (snd (uloopv fuel v payload n)) = mv_prog_len v
  /\ mv_h (snd (uloopv fuel v payload n)) = mv_h v /\ mv_n_chk (snd (uloopv fuel v payload n)) = mv_n_chk v
  /\ mv_n_fail (snd (uloopv fuel v payload n)) = mv_n_fail v /\ mv_step_max (snd (uloopv fuel v payload n)) = mv_step_max v
  /\ mv_arena (snd (uloopv fuel v payload n)) = mv_arena v /\ mv_budget (snd (uloopv fuel v payload n)) = mv_budget v.
Proof.
  induction fuel as [|f IH]; intros v payload n WF PC N FU; [cbn in FU; lia|].
  pose proof (ubody_facts v payload WF PC) as (E1 & E2 & E3 & E4 & E5).
  pose proof (ucnt_range (mv_prog_len v) payload (mv_pc v)) as C.
  pose proof (ubody_wf v payload WF ltac:(lia)) as WF'.
  assert (EH : mv_h (ubody_vmc v payload) = mv_h v /\ mv_n_chk (ubody_vmc v payload) = mv_n_chk v /\ mv_n_fail (ubody_vmc v payload) = mv_n_fail v
               /\ mv_step_max (ubody_vmc v payload) = mv_step_max v /\ mv_arena (ubody_vmc v payload) = mv_arena v /\ mv_budget (ubody_vmc v payload) = mv_budget v)
    by (unfold ubody_vmc, hdr_post_vmc; cbn; repeat split; reflexivity).
  destruct EH as (H1 & H2 & H3 & H4 & H5 & H6).
  cbn [uloopv]. destruct (Z.ltb_spec (hdr_fe (mv_prog_len v) payload (mv_pc v)) (mv_prog_len v)) as [LT|GE].
  - specialize (IH (ubody_vmc v payload) payload (n + ucnt (mv_prog_len v) payload (mv_pc v)) WF' ltac:(lia) ltac:(lia) ltac:(rewrite E2, E3; rewrite Nat2Z.inj_succ in FU; lia)).
    rewrite E1, E2, H1, H2, H3, H4, H5, H6 in IH. rewrite Nat2Z.inj_succ.
    destruct IH as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
    split; [lia|]. split; [exact I2|]. repeat (split; [assumption|]). assumption.
  - cbn [fst snd]. rewrite Nat2Z.inj_succ. rewrite H1, H2, H3, H4, H5, H6, E1, E2, E3.
    split; [lia|]. split; [exact WF'|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    repeat (split; [reflexivity|]). reflexivity.
Qed.


(* The 11-15 P_fr_lib.v lemmas (wbelow .. spriv_frame, minv_reframe) come from the BUILT DU twin
   D17b/DU/Tr2/Sp/P_fr_lib (      ,         ); udecZ_length from the BUILT DU PA_model (        ). *)

(* ===================================================================== *)
(** ** 11-15 D17b/DP/Sp/P_fr_u0.v l.37-49 (pure) *)
(* ===================================================================== *)
(** "(prog[pc] | 8) != 8" is "prog[pc] is neither      (0) nor ALLOCS (8)" *)
Lemma lor8_cases : forall b, 0 <= b < 256 -> (Z.lor b 8 =? 8) = ((b =? 0) || (b =? 8))%bool.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun c => Bool.eqb (Z.lor c 8 =? 8) ((c =? 0) || (c =? 8))%bool) ltac:(vm_compute; reflexivity) b Hb) as E.
  cbn beta in E. apply Bool.eqb_prop in E. exact E.
Qed.

(** a pure MD step evaluated: continue with its value *)
Lemma implMD_bind_eval : forall {rc : runConstT} {A B} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (d : DS) (a : A) (d' : DS) st Q ms,
  m0 d st = Monad.mret (a, d') st -> implM psegs (k a d') st Q ms -> implM psegs (bindD m0 k d) st Q ms.
Proof. intros rc A B m0 k d a d' st Q ms E H. unfold implM, bindD, Monad.mbind in *. rewrite E. cbn [Monad.mret ebind fst snd]. exact H. Qed.

(** the FAIL branch's D-state update keeps [vm_wf] (11-15 P_fr_u0.v l.209-210, as a lemma over a small context:    ) *)
Lemma vm_wf_fail : forall (d : DS) (n : Z), vm_wf d -> 0 <= n -> d_n_chk d + n < 2^63 -> d_n_fail d + n < 2^63 ->
  vm_wf (sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true).
Proof. intros d n WF N0 B1 B2. destruct WF; constructor; dvcbn; try assumption; try lia. Qed.

Section FrU0.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis dsl_frame_hdr_spec_r2 : dsl_frame_hdr_spec_r2_stmt.
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (* ------------------------------------------------------------------ *)
  (** ** 11-15 D17b/DP/Sp/P_fr_loop.v l.51-72: everything the walk wants, out of the opened invariant + the context (r2 UBSan:
      frame 1312, AddrU) *)
  (* ------------------------------------------------------------------ *)
  Lemma minv_machine : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrU.img_hi + 65536 <= ac_sp F /\ ac_sp F + 1312 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof.
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  (** the header decoder in the two vocabularies — P_fr_loop.v l.140-160 *)
  Lemma hbyte_fetchZ : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
    hbyte (zlength prog) (to_bytes prog) p = fetchZ prog p.
  Proof.
    intros prog p FB Hp. unfold hbyte, fetchZ. destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
    rewrite zbyte_at_to_bytes by assumption. reflexivity.
  Qed.

  Lemma fetchZ_snd : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
  Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

  Lemma frame_hdr_fun_hdrZ : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
    frame_hdr_fun (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
  Proof.
    intros prog pc FB Hpc. unfold frame_hdr_fun, hdrZ.
    rewrite (hbyte_fetchZ prog pc) by assumption. pose proof (fetchZ_snd prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
    rewrite (hbyte_fetchZ prog p1) by (try assumption; lia). pose proof (fetchZ_snd prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
    destruct (lenb =? 255).
    - rewrite (hbyte_fetchZ prog p2) by (try assumption; lia). pose proof (fetchZ_snd prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
      rewrite (hbyte_fetchZ prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
    - reflexivity.
  Qed.

  (** what the walk wants besides the V chunk — P_fr_loop.v l.166 (r2 UBSan: V at SPF+504, the dsl_fetch guards) *)
  Lemma l0_pre : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ hdr_pre (ac_sp F + 504) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    unfold P_V_OFF in *. split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold hdr_pre, fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.

  (** the side goals [minv_reframe] leaves, by shape (11-15 P_fr_loop.v l.78) *)
  Ltac reframe_sides :=
    lazymatch goal with
    | |- pactx_ok _ => assumption
    | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
    | |- Forall _ _ => repeat constructor; cbn; lia
    | |- wbelow _ _ _ => unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia
    | |- PCONSTS_any _ _ => idtac
    | |- vm_rel _ _ _ _ _ => idtac
    | |- vm_wf _ => idtac
    | |- _ <= _ => unfold zlength in *; lia
    | |- _ => idtac
    end.

  (* ------------------------------------------------------------------ *)
  (** ** one header step, machine (ubody_vmc / ucnt) vs model (ustep_fun) — 11-15 P_fr_u0.v l.84-119 *)
  (* ------------------------------------------------------------------ *)
  Lemma ustep_sim : forall PAY CFG (d : DS) (c : vmc),
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) ->
    let '(hit, d1) := ustep_fun d in
    let c1 := ubody_vmc c (to_bytes (d_prog d)) in
    vm_rel hp PAY CFG d1 c1 /\ vm_wf d1
    /\ ucnt (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = (if hit then 1 else 0)
    /\ hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = d_pc d1
    /\ mv_pc c1 = d_pc d1 /\ mv_prog_len c1 = zlength (d_prog d1) /\ d_prog d1 = d_prog d /\ mv_prog_len c = zlength (d_prog d).
  Proof.
    intros PAY CFG d c REL WF PC.
    pose proof REL as (E1 & E2 & E3 & Erest).
    pose proof (vw_prog _ WF) as FB.
    pose proof (frame_hdr_fun_hdrZ (d_prog d) (d_pc d) FB ltac:(lia)) as HF.
    pose proof (hdrZ_pc (d_prog d) (d_pc d) PC FB) as HPc.
    unfold ustep_fun. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    destruct HPc as (HP1 & HP2 & HP3).
    assert (EFE : hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe') by (unfold hdr_fe_r2; rewrite E2, E3, HF; reflexivity).
    assert (EPC : hdr_pc (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc') by (unfold hdr_pc_r2; rewrite E2, E3, HF; reflexivity).
    assert (ERAW : hdr_raw (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (unfold hdr_raw_r2; rewrite E2, E3, HF; reflexivity).
    dvcbn. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - unfold ubody_vmc, hdr_post_vmc_r2. rewrite EPC, EFE. vm_rel_from REL.
    - destruct WF; constructor; dvcbn; try assumption; try lia.
    - unfold ucnt. unfold hdr_raw_r2, hdr_pc_r2, hdr_fe_r2 in ERAW, EPC, EFE.
      destruct (frame_hdr_fun_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c)) as [[raw0 pc0] fe0]. subst raw0 pc0 fe0.
      unfold DSL_OP_VM, DSL_VOP_SNAP, DSL_VOP_ALLOCS.
      destruct (raw =? 255); [| reflexivity]. cbn [andb].
      destruct (Z.eqb_spec fe' pc') as [->|NE]; [reflexivity|]. cbn [orb].
      rewrite (zbyte_at_to_bytes (d_prog d) pc') by (try exact FB; lia).
      rewrite lor8_cases by (apply znth_range; exact FB).
      destruct ((znth (d_prog d) pc' =? 0) || (znth (d_prog d) pc' =? 8))%bool; reflexivity.
    - exact EFE.
    - unfold ubody_vmc, hdr_post_vmc_r2. dvcbn. exact EFE.
    - unfold ubody_vmc, hdr_post_vmc_r2. dvcbn. exact E2.
    - reflexivity.
    - exact E2.
  Qed.

  (** the whole walk: the closed form [uloop_fun] against the machine's [uloopv] — 11-15 P_fr_u0.v l.122-141 *)
  Lemma uloop_sim : forall fuel n (d : DS) (c : vmc) PAY CFG n' d',
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) -> 0 <= n ->
    uloop_fun fuel n d = Some (n', d') ->
    exists c', uloopv fuel c (to_bytes (d_prog d)) n = (n', c') /\ vm_rel hp PAY CFG d' c' /\ vm_wf d'.
  Proof.
    induction fuel as [|f IH]; intros n d c PAY CFG n' d' REL WF PC N0 E; cbn [uloop_fun] in E.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia). discriminate.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia).
      pose proof (ustep_sim PAY CFG d c REL WF PC) as S. pose proof (ustep_fun_pc d PC (vw_prog _ WF)) as SP.
      destruct (ustep_fun d) as [hit d1]. destruct S as (REL1 & WF1 & UC & HFE & MPC & MPL & PRG & PL0). destruct SP as (SP1 & SP2 & SP3).
      cbn [uloopv]. rewrite UC, HFE, PL0.
      replace (n + (if hit then 1 else 0)) with (if hit then n + 1 else n) by (destruct hit; lia).
      destruct (Z.ltb_spec (d_pc d1) (zlength (d_prog d))) as [LT|GE].
      + edestruct (IH (if hit then n + 1 else n) d1 (ubody_vmc c (to_bytes (d_prog d))) PAY CFG n' d' REL1 WF1) as (c' & UV & R' & W');
          [rewrite PRG; clear -SP1 LT PC; lia| clear -N0; destruct hit; lia| exact E|].
        rewrite PRG in UV. exists c'. split; [exact UV|]. split; [exact R'| exact W'].
      + assert (E' : Some ((if hit then n + 1 else n), d1) = Some (n', d')).
        { rewrite <- E. destruct f; cbn [uloop_fun]; rewrite PRG; replace (d_pc d1 <? zlength (d_prog d)) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity. }
        inversion E'; subst. exists (ubody_vmc c (to_bytes (d_prog d))). split; [reflexivity|]. split; [exact REL1| exact WF1].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** frag_U0 — 11-15 P_fr_u0.v l.146-244 on the r2 UBSan frame *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_U0_proof : frag_U0_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    pose proof (minv_reframe librep hp) as MR.   (* DU P_fr_lib, 11-15 P_fr_lib.v l.444 *)
    pose proof note_siteP_r2 as NSP. unfold note_siteP_r2_stmt, note_siteP_r2_body in NSP.
    unfold frag_U0_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC PCLT ROOM FRM.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. pose proof SP as (_ & _ & _ & _ & _ & FB1 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL.
    pose proof (vw_step_max _ WF) as RSM. pose proof (vw_out_bytes _ WF) as ROB.
    unfold vroom in ROOM. destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    (* the model: the walk is pure and total *)
    unfold dsl_unreachedD. apply implM_getD.
    replace (zlength (d_prog d) <=? d_pc d) with false by (symmetry; apply Z.leb_gt; exact PCLT).
    destruct (uloop_fun_total (length (d_prog d)) 0 d (vw_prog _ WF) ltac:(lia) ltac:(unfold zlength; lia)) as [[n' d'] UL].
    destruct (uloop_fun_frame _ _ _ _ _ (vw_prog _ WF) ltac:(lia) UL) as ([UE UPC UCR] & NB & PCE).
    destruct (uloop_sim (length (d_prog d)) 0 d c (ac_pay F) (ac_cfg F) n' d' REL WF ltac:(lia) ltac:(lia) UL) as (c' & UV & REL' & WF').
    pose proof (uloopv_facts (length (d_prog d)) c (to_bytes (d_prog d)) 0 WFC ltac:(rewrite E2, E3; lia) ltac:(lia) ltac:(rewrite E2, E3; unfold zlength; lia)) as UF.
    rewrite UV in UF. cbn [fst snd] in UF. destruct UF as (UF1 & WFC' & UF3 & UF4 & UF5 & UF6 & UF7 & UF8 & UF9 & UF10 & UF11).
    eapply (implMD_bind_eval _ _ d n' d' st); [rewrite unreached_loopD_eq, UL; reflexivity|].
    (* the machine: target_run+0x2a6c [li s0,0] ; the walk ; the tail *)
    apply implM_prefix. unfold lregsP, wz, P_V_OFF in *.
    apply (tr_U0_entry _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F))).
    eapply (tr_U0_loop dsl_frame_hdr_spec_r2 (length (d_prog d)) _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) 0 c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| lia| unfold zlength in *; lia| rewrite E2, E3; unfold zlength; lia| exact ST| lia| exact PLO| exact V| exact PB| exact MEMI| exact PRE
      | rewrite E2, E3; exact PCLT|].
    intros m' y1 y10 y11 y12 y13 y14. rewrite UV. intros V' PB' ST' MU' WM' MI'.
    (* facts of the walk's end states *)
    assert (EQS : d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_step_max d' = d_step_max d /\ d_out_bytes d' = d_out_bytes d
                  /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
                  /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_repeats d' = d_repeats d /\ d_terse d' = d_terse d).
    { rewrite UE. dvcbn. repeat split; reflexivity. }
    destruct EQS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14).
    pose proof REL' as (E1' & E2' & E3' & E4' & E5' & E6' & E7' & E8' & E9' & E10' & E11' & E12' & E13' & E14' & E15' & E16' & E17' & E18' & E19' & E20' & E21' & E22' & E23' & E24' & Erest').
    eapply (tr_U0_tail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) n' c' m' FR fc);
      [lia| lia| lia| rewrite E18', Q1; unfold zlength in *; lia| rewrite E19', Q2; unfold zlength in *; lia| exact V'| exact WFC'| exact MI'| |].
    - (* n' = 0: nothing to report, straight to target_run+0x2afc *)
      intros N0. apply evt_done. rewrite N0. cbn [Z.eqb]. apply implMD_ret. apply evt_done.
      exists y1, x5, x6, x7, (Z_to_bv 64 n'), x9, y10, y11, y12, y13, y14, x15, x16, x17, x18, x28, x29, x30, x31, FR, fc, m'.
      rewrite N0. split; [reflexivity|]. split; [exact FRM|].
      split. { eapply (MR (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d' st m m' _ c c' LA LBL errv);
                 try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                           | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU'| exact WM'| exact MI'| exact ST'| exact V'| exact REL'| exact WF'
                           | exact Q5| exact Q6| exact Q7| exact Q8| exact Q9| exact Q10| exact Q11| exact Q12| exact UF10| exact UF6].
               all: reframe_sides.
               eapply spriv_band. eapply spriv_frame; [exact SPR| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia| unfold P_LOCALS_OFF, P_TR_FRAME; cbn; lia]. }
      split; [eapply spriv_frame; [exact SPR| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia| unfold P_LOCALS_OFF, P_TR_FRAME; cbn; lia]|].
      eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU'| exact WM'| unfold wbelow, P_TR_FRAME; repeat constructor; cbn; lia].
    - (* n' <> 0: counters, failed, the FAIL line *)
      intros m'' NZ V'' MU'' WM'' MI''. apply evt_done.
      replace (n' =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ).
      apply implMD_modify_bind. apply implM_getD.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d' (d_n_chk d' + n')) (d_n_fail d' + n')) true).
      try change ((fun dd : DS => sd_failed (sd_n_fail (sd_n_chk dd (d_n_chk dd + n')) (d_n_fail dd + n')) true) d') with d2.
      assert (MUall : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 40); (ac_sp F - 32, ac_sp F); (ac_sp F + 624, ac_sp F + 644)] m m'').
      { eapply munch_trans; [eapply munch_weaken; [| exact MU']| eapply munch_weaken; [| exact MU'']]; unfold sub_fp; cbn [outside]; intros; lia. }
      assert (WMall : wmono psegs m m'') by (eapply wmono_trans; [exact WM'| exact WM'']).
      assert (ST'' : stk psegs m'' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST'| exact MU''| exact WM''| cbn; lia]).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (utail_vmc c' n')).
      { subst d2. pose proof REL' as RR. unfold vm_rel, utail_vmc in RR |- *. dvcbn_in RR. dvcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF2 : vm_wf d2).
      { subst d2. apply vm_wf_fail; [exact WF'| lia| rewrite Q1; unfold zlength in *; lia| rewrite Q2; unfold zlength in *; lia]. }
      assert (SPR2 : spriv F s sv m'') by (eapply spriv_frame; [exact SPR| exact MUall| exact WMall| unfold P_V_OFF; cbn; lia| unfold P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
      assert (MINV2 : MINV F d2 st m'').
      { eapply (MR (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d2 st m m'' _ c (utail_vmc c' n') LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MUall| exact WMall| exact MI''| exact V''| exact ST''| exact REL2| exact WF2].
        all: try (subst d2; dvcbn; first [exact Q5| exact Q6| exact Q7| exact Q8| exact Q9| exact Q10| exact Q11| exact Q12]).
        all: reframe_sides.
        + eapply spriv_band. exact SPR2.
        + unfold utail_vmc. dvcbn. exact UF10.
        + unfold utail_vmc. dvcbn. exact UF6. }
      assert (DC2 : dconst K d2) by (subst d2; unfold dconst; dvcbn; rewrite Q9, Q10, Q13, Q14, Q3; exact DC).
      assert (SMX : d_step_max d2 = d_step_max d) by (subst d2; dvcbn; exact Q3).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; rewrite Q4; lia).
      pose proof (PA_model.udecZ_length n') as LN1. pose proof (PA_model.udecZ_length (d_step_max d2)) as LN2.
      eapply implMD_mono.
      { eapply (NSP librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) TW (dtD_limits TGT) eq_refl eq_refl
                  F K d2 st m'' s sv Printf_fmts.FMT_expect_unreached _ [Printf_model.PA_lu n'; Printf_model.PA_lu (d_step_max d2)] P_FMT_UNREACHED []).
        (* the side conditions of the 11-15 call (P_fr_u0.v l.229-236), one sentence each (    speed gate) *)
        - exact SP.
        - exact MINV2.
        - exact SPR2.
        - exact DC2.
        - (* the format string at AddrU.a_target_run_89 in the r2 UBSan image *) vm_compute. reflexivity.
        - cbn [args_static_r2 arg_static_r2 app]. rewrite !unsigned_lit by (rewrite ?UF9, ?E10, ?SMX; unfold zlength in *; lia).
          rewrite UF9, E10, SMX. unfold zlength in *. repeat split; lia.
        - apply Printf_lines.line_expect_unreached; [unfold zlength in *; lia| rewrite SMX; lia].
        - vm_compute. reflexivity.
        - unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia.
        - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
        - apply bytes_at_nil. lia.
        - unfold zlength, P_BANDC_OFF. cbn [length Z.of_nat]. lia.
        - exact OB2.
        - exact FRM. }
      cbv beta. intros [[] d3] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. unfold P_TD_HEAD. rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x2afc))) by (cbn; lia).
      exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2afc))), t0, t1, t2, (Z_to_bv 64 n'), x9, a0, a1, a2, a3, a4, a5, a6, a7, x18, t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
      eapply presP_trans; [| exact PR3].
      eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MUall| exact WMall| unfold wbelow, P_TR_FRAME; repeat constructor; cbn; lia].
  Qed.
End FrU0.
