(*                          (api r2          PLAIN, pin            , lps         ): the proof of segment P_V6_SUB6,
   statement D17b/DP/Tr2/Seg/P_V_stmts.V_check_stmt 7 (the VM sub-op table entry 6 = CHECK sub 7 "alloc", entry
   target_run+0x1f28, exit the join target_run+0x3b30 or the fail tail target_run+0x3414 through chk_fail).
   Edition B: the shared VM check-arm helpers come from              's ONE module D17b/DP/Tr2/Pf/P_Vchk_lib (lead's order
         ): minv_machine, minv_advance, chk_finish, tr_Twg_ret (the +0x31ac return), pf_str / P_STR_PASS / P_STR_FAIL, u32_at,
   u32_funP_in, the readers dsl_u8_eval .. dsl_u64_eval and u32D_fun, implMD_bind_eval, dconst_vnote_d, vnote_d_n_fail,
   udecZ_length, close_mid. This file keeps only what is the alloc arm's own: its walk tr_V7 and the bit idioms of its
   inlined dsl_u32, the two format names, and V_alloc_proof.
                   11-15 proofs                        (V_alloc_proof l.330) and                      (tr_V7 l.224, the bit
   idioms l.185-209), the same steps.
   r2 changes (read off the r2 plain pin, symbol + offset): V at SPF+520 (11-15: +536), frame 1328 (11-15: 1344), the r2 loop
   register file (Tr2/PSpFrame.plregs); the arm: target_run+0x1f28 jal tramp_alloc_count, +0x1f2c..+0x1f3c the avail test;
   the short note at +0x1f40..+0x1f4c (ra +0x1f50, a `j T_fail` stub, Tr2/Pf/P_tr_V.tr_F_stub); the four operand bytes at
   +0x2900..+0x2918 and +0x3110..+0x3158 (dsl_u32 inlined, all four inside the frame), +0x315c..+0x317c want/got,
   +0x3180..+0x31a8 the want/got note (ra +0x31ac), +0x31ac "bne s1,s0 -> T_fail; j join" (P_Vchk_lib.tr_Twg_ret).
   Format strings by their r2 AddrP names a_target_run_42 / _76 (read off the auipc pairs at +0x1f40, +0x3194; the pass/FAIL
   words _72 / _60 at +0x318c / +0x3180 are P_Vchk_lib's P_STR_PASS / P_STR_FAIL).
   Imports (built r2 modules, RULING    ): D17b/DP/Tr2/Pf/P_fr_lib and D17b/DP/Tr2/Pf/P_tr_V (          ), D17b/DP/Tr2/Pf/P_Vchk_lib
   (             , published         ), the statement D17b/DP/Tr2/Seg/P_V_stmts; the site statements
   D17b/DP/Tr2/Sites/note_siteG_r2 (        helper definitions) and note_siteP_r2 (            ,    ).
   Section hypotheses (        R1,    , R3;              section 2):
     LR_FRAME, LR_VM  = the 11-15 AMP (P_fr_vchk.v:47, arm_machP) carried as the two fields this proof uses (lr_frame, lr_vm);
     TW               = P_fr_vchk.v:48;
     note_siteP_r2    = the 11-15 note_siteP (P_fr_note.v:423), used at P_fr_vchk.v:53 (NOTE). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_allocinj RMallocRep RMallocTree RMalloc_iface StdioFiles.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_tr_V.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_Vchk_lib.   (* the shared VM check-arm helpers *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).

(* =================================================================== *)
(** ** the r2 format strings of the alloc arm (11-15 P_tr_Vc.v:183, r2 AddrP names) *)
(* =================================================================== *)
Definition P_FMT_ALLOC_SHORT : Z := AddrP.a_target_run_42.   Definition P_FMT_ALLOC : Z := AddrP.a_target_run_76.

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_JOIN, P_DSL_VNOTE, P_V_ALLOC, P_T_FAIL, P_VH_OFF, P_VH_END,
                         P_FMT_ALLOC_SHORT, P_FMT_ALLOC, P_STR_PASS, P_STR_FAIL in *.

(* =================================================================== *)
(** ** the bit idioms (11-15 P_tr_Vc.v:185-220, pure;    ) *)
(* =================================================================== *)
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma land_ones32 : forall x, Z.land x 4294967295 = x mod 2^32.
Proof. intros x. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.
Lemma lor_shl8 : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 -> Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64, Z.shiftl_mul_pow2 by lia. change (2^8) with 256. rewrite Z.mod_small by lia.
  replace (hi * 256) with (hi * 2^8) by reflexivity. rewrite (lor_pow2 8 lo hi) by (cbn; lia). cbn. lia.
Qed.
Lemma lor_shl16 : forall lo hi, 0 <= lo < 65536 -> 0 <= hi < 65536 -> Z.lor lo (Z.land (Z.shiftl hi 16) 18446744073709551615) = lo + 65536 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64, Z.shiftl_mul_pow2 by lia. change (2^16) with 65536. rewrite Z.mod_small by lia.
  rewrite Z.lor_comm. replace (hi * 65536) with (hi * 2^16) by reflexivity. rewrite (lor_pow2 16 lo hi) by (cbn; lia). cbn. lia.
Qed.
Lemma subw_land32 : forall n ab, Z.land (Z.land (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab)))) 18446744073709551615) 4294967295 = (n - ab) mod 2^32.
Proof.
  intros n ab. rewrite land_ones32, land_ones64. rewrite <- (unsigned_lit_wrap (bv_swrap 32 _)). apply subw_mod32.
Qed.

(* =================================================================== *)
(** ** The machine walk of the alloc arm on r2 (11-15 P_tr_Vc.v:224 tr_V7; r2 offsets / frame / registers) *)
(* =================================================================== *)

(** V_alloc, target_run+0x1f28: "got = tramp_alloc_count() - alloc_base; if (avail < 4) short-line else { want = dsl_u32(V);
    line(want, got, want == got) }" (the four operand bytes are all inside the frame here: the inlined dsl_u8 guards fall through) *)
Lemma tr_V7 : forall (Q : machine_state -> Prop) (SPF cfg cfgl n : Z) (v : vmc) (payload : list byte) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  let got := (n - mv_alloc_base v) mod 2^32 in
  let want := u32_at payload (mv_pc v) in
  (* exit 1: fewer than 4 operand bytes (ra target_run+0x1f50) *)
  (mv_frame_end v - mv_pc v < 4 ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1f50))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_ALLOC_SHORT)
                          (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 3) x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                     F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: the want/got line (ra target_run+0x31ac): s1 = want, s0 = got *)
  (forall (m' : word -> option byte) (y15 y16 : word), 4 <= mv_frame_end v - mv_pc v ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 4)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x31ac))) x3 x4 x5 x6 x7 (Z_to_bv 64 got) (Z_to_bv 64 want) (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_ALLOC)
                          (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_str (want =? got))) y15 y16 x17 x18 x19
                          (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_ALLOC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL AEF NB. cbv zeta. intros K1 K2. unf.
  pose proof (munch_refl [(SPF + 536, SPF + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_alloc_base v WF) as R3. pose proof (wf_prog v WF) as R5.
  unfold zu64, zu32 in R1, R2, R3, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  (* +0x1f28 jal tramp_alloc_count *)
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec); [exact AEF| exact NB]|]. cbv beta. intros ms1 ->.
  rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x1f2c))) by (cbn; lia).
  vat_open V.
  (* +0x1f2c ld pc ; ld fe ; sub ; li 3 ; bltu 3,avail *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 4) as [LT|GE].
  { br_f Br. clear Br. (* +0x1f40 auipc ; add a1 ; add a0 ; jal dsl_vnote *) zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
  (* byte 0, +0x2900: bgeu pc,fe (no) ; ld prog ; add ; addi pc+1 ; sd ; lbu b0 ; bltu pc+1,fe (yes) *)
  zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
  zstep. zstep. br_t Br. clear Br.
  (* byte 1, +0x3110: ld prog ; add ; addi pc+2 ; sd ; lbu b1 ; slli 8 ; bgeu pc+2,fe (no) *)
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
  zstep. zstep. zstep. br_f Br. clear Br.
  (* byte 2, +0x312c: ld prog ; add ; addi pc+3 ; sd ; lbu b2 ; bgeu pc+3,fe (no) *)
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
  pose proof (zbyte_at_range payload (mv_pc v + 2)) as BR2.
  zstep. zstep. br_f Br. clear Br.
  (* byte 3, +0x3144: ld prog ; addi pc+4 ; sd ; add ; lbu b3 ; slli 8 *)
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RD3.
  pose proof (zbyte_at_range payload (mv_pc v + 3)) as BR3.
  zstep. zstep.
  (* +0x315c lw alloc_base ; or lo ; or hi ; slli 16 ; subw ; slli 32 ; srli 32 ; or want ; beq want,got *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite !lor_shl8 by lia. rewrite lor_shl16 by lia. rewrite subw_land32.
  cbn beta. rewrite <- ZB0, <- ZB1, <- ZB2, <- ZB3.
  change (zbyte_at payload (mv_pc v) + 256 * zbyte_at payload (mv_pc v + 1) + 65536 * (zbyte_at payload (mv_pc v + 2) + 256 * zbyte_at payload (mv_pc v + 3)))
    with (u32_at payload (mv_pc v)).
  pose proof (u32_at_range payload (mv_pc v)) as WR. pose proof (Z.mod_pos_bound (n - mv_alloc_base v) (2^32) ltac:(lia)) as GR.
  replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in V |- * by lia.
  zstep.
  revert K2.
  destruct (Z.eqb_spec (u32_at payload (mv_pc v)) ((n - mv_alloc_base v) mod 2^32)) as [E|NE]; intros K2.
  - (* +0x318c auipc ; add a4 (pass) ; +0x3194 auipc ; add a1 ; add a0 ; mv a2 ; mv a3 ; jal dsl_vnote *)
    br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K2; [exact GE| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
  - (* +0x3180 auipc ; add a4 (FAIL) ; j ; +0x3194 auipc ; add a1 ; add a0 ; mv a2 ; mv a3 ; jal dsl_vnote *)
    br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K2; [exact GE| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(* =================================================================== *)
(** ** The segment *)
(* =================================================================== *)
Section FrValloc.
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
  (** the callee dsl_vnote at target_run+0x1f4c and target_run+0x31a8 (11-15 P_fr_note.v:423 note_siteP, used at
      P_fr_vchk.v:53; site D17b/DP/Tr2/Sites/note_siteP_r2) *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_mid librep hp).

  (* ------------------------------------------------------------------ *)
  (** ** sub 7: alloc (11-15 P_fr_vchk.v:330) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_alloc_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 7.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_alloc_n _ WF) as RAN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsP, wz, P_V_OFF in *.
    pose proof AEF as (_ & AEFN & _).
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LR_FRAME LR_VM F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC. cbn [Z.eqb Pos.eqb].
    apply implM_getD.
    assert (GOT : alloc_this_repeat d = (d_alloc_n d - mv_alloc_base c) mod 2^32) by (unfold alloc_this_repeat; rewrite E21, DslBytes.m32_mod; reflexivity).
    pose proof (m32_range (d_alloc_n d - d_alloc_base d)) as GOTR. change (m32 _) with (alloc_this_repeat d) in GOTR.
    apply implM_prefix. change (P_V_ENTRY 7) with P_V_ALLOC.
    eapply (tr_V7 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (d_alloc_n d) c (to_bytes (d_prog d)) (Z_to_bv 64 (d_sched32 d)) m FR fc);
      [lia| lia| exact V| exact WFC| exact MEMI| exact PB| rewrite to_bytes_length, E2; reflexivity| rewrite E1, E2; unfold zlength in *; lia| rewrite E3, E5; lia| rewrite E5, E2; lia
      | exact AEFN| lia| |]; rewrite <- ?GOT.
    - (* fewer than 4 bytes *)
      intros LT. rewrite E5, E3 in LT.
      replace (4 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_alloc_short _ [] P_FMT_ALLOC_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC
          | vm_compute; reflexivity
          | exact I
          | apply line_expect_alloc_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x1f50)) ED3.
      eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x1f50))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. rewrite ED3, vnote_d_n_fail. lia.
    - (* want = dsl_u32; the want/got line *)
      intros m' y15' y16' GE V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E5, ?E3, ?E21.
      replace (4 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      set (want := u32_at (to_bytes (d_prog d)) (d_pc d)) in *.
      pose proof (u32_at_range (to_bytes (d_prog d)) (d_pc d)) as WR. fold want in WR.
      eapply (implMD_bind_eval _ _ d want (sd_pc d (d_pc d + 4)) st).
      { rewrite dsl_u32_eval, (u32D_fun d (vw_prog _ WF)) by lia. rewrite u32_funP_in by lia. reflexivity. }
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (minv_advance librep hp LR_FRAME LR_VM F K d st m m' s sv c LA LBL errv (d_pc d + 4) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 4)) + 239 < 2^63) by (dvcbn; lia).
      set (ok := want =? alloc_this_repeat d).
      pose proof (udecZ_length want) as LN1. pose proof (udecZ_length (alloc_this_repeat d)) as LN2.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 4)) st m' s sv FMT_expect_alloc _ [PA_lu want; PA_lu (alloc_this_repeat d); PA_s (pass_fail ok)] P_FMT_ALLOC []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [lia| split; [lia| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]
          | unfold pass_fail; apply line_expect_alloc; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x31ac)) ED3.
      eapply (tr_Twg_ret _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want (alloc_this_repeat d)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.
End FrValloc.
