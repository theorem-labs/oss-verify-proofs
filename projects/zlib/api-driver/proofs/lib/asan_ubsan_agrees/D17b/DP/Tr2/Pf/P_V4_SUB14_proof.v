(*                           (api r2          PLAIN, pin            , lps         ): PROOF of segment P_V4_SUB14 =
   V_check_stmt 2 (count, entry P_V_COUNT = target_run+0x1ef8) and V_check_stmt 5 (slot, entry P_V_SLOT = target_run+0x1eb4)
   of D17b/DP/Tr2/Seg/P_V_stmts.v (        , not edited).
   Route: the 11-15 D17b/DP/Sp/P_fr_vchk.v (V_count_proof l.523, V_slot_proof l.406) over the 11-15 walks D17b/DP/Sp/P_tr_Vc.v
   (tr_V2 l.429, tr_V5 l.318, tr_Twg_retA8 l.404, tr_Twg_ret80 l.303), ported to r2 by symbol plus offset.
   Section hypotheses (        R1,    , R3,    ;                         section 2), the 11-15 Section FrVchk's carried to r2:
     LR_FRAME, LR_VM : the arm_machP fields lr_frame, lr_vm (the 11-15 AMP, P_fr_vchk.v l.47,    );
     TW : towrite_stmt (P_fr_vchk.v l.48);
     note_siteP_r2 : note_siteP_r2_stmt (the 11-15 note_siteP, P_fr_note.v l.423, used as NOTE at P_fr_vchk.v l.53; site
                                     7ac12b6a).
   Shared helpers: D17b/DP/Tr2/Pf/P_Vchk_lib (             ,         ;     's order         minv_machine, minv_advance,
   chk_finish, dconst_vnote_d, vnote_d_n_fail, the readers, u32_at, pf_str, note_side, close_mid).
   r2 code (read off the r2 plain pin; every address an AddrP name or target_run + offset):
   - count: avail test +0x1ef8..+0x1f00; short line +0x1f04 -> the shared FAIL note +0x1f48 (ra +0x1f50); the inlined
     dsl_u8 / dsl_u32 +0x2874..+0x28a0 and +0x336c..+0x33a8; sel > 3 -> +0x33b4 -> the shared FAIL note +0x33bc (ra
     +0x33c4); want +0x33c8..+0x33d4; the selector dispatch +0x33d8..+0x33f0 / +0x3b48 / +0x3b54 / +0x3000; the counter
     load and compare +0x3004..+0x3014 / +0x3254..+0x3264; the line +0x334c..+0x3358 (ra +0x335c); the tail +0x335c.
   - slot: avail test +0x1eb4..+0x1eb8 (s5 = 1); short line +0x1ebc -> +0x1f48 (ra +0x1f50); the two dsl_u8
     +0x27e4..+0x27fc / +0x2f0c..+0x2f20; slot >= 16 -> +0x2f54 -> +0x33bc (ra +0x33c4); the kind load +0x2f28..+0x2f38
     (s4 + 24 slot); the compare +0x2f3c / +0x2f40..+0x2f48 / +0x3314; the line +0x331c..+0x3330 (ra +0x3334); the
     tail +0x3334. The T_fail block +0x3414 and the join +0x3b30 through P_Vchk_lib.chk_finish (Tr2/Pf/P_tr_V.tr_Tfail).
   r2 changes against 11-15: V at SPF+520 (cursor cell SPF+536), frame 1328, the r2 loop register file (Tr2/PSpFrame.plregs:
   s4 = &V.h[0] = SPF+712, s5 = 1; no x26), the block layout above, chk_mid with 20 register binders, the band bound 80. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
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
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ================================================================================================================== *)
(** * Part 1: the r2 machine walks of the two arms (11-15 P_tr_Vc.v) *)
(* ================================================================================================================== *)
(** ** r2 format strings the two arms load (AddrP names of the auipc pairs); PASS / FAIL and pf_str: P_Vchk_lib *)
Definition P_FMT_COUNT_SHORT : Z := AddrP.a_target_run_40.   (** +0x1f04 *)
Definition P_FMT_COUNT_UNKNOWN : Z := AddrP.a_target_run_81. (** +0x33b4 *)
Definition P_FMT_COUNT : Z := AddrP.a_target_run_78.         (** +0x325c *)
Definition P_FMT_SLOT_SHORT : Z := AddrP.a_target_run_36.    (** +0x1ebc *)
Definition P_FMT_SLOT_RANGE : Z := AddrP.a_target_run_70.    (** +0x2f54 *)
Definition P_FMT_SLOT : Z := AddrP.a_target_run_79.          (** +0x331c *)

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_JOIN, P_DSL_VNOTE, P_V_COUNT, P_V_SLOT, P_VH_OFF, P_VH_END,
                         P_T_FAIL, P_STR_PASS, P_STR_FAIL, P_FMT_COUNT_SHORT, P_FMT_COUNT_UNKNOWN, P_FMT_COUNT,
                         P_FMT_SLOT_SHORT, P_FMT_SLOT_RANGE, P_FMT_SLOT in *.

(** ** the bit idioms of the inlined dsl_u32 as zstep leaves them (11-15 P_tr_Vc.v l.192-205) *)
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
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


(** u32_at, u32_at_range: P_Vchk_lib (11-15 P_tr_Vc.v l.212-220) *)
Lemma u32_at_succ : forall payload pc,
  zbyte_at payload (pc + 1) + 256 * zbyte_at payload (pc + 2) + 65536 * (zbyte_at payload (pc + 3) + 256 * zbyte_at payload (pc + 4)) = u32_at payload (pc + 1).
Proof.
  intros payload pc. unfold u32_at.
  replace (pc + 1 + 1) with (pc + 2) by lia. replace (pc + 1 + 2) with (pc + 3) by lia. replace (pc + 1 + 3) with (pc + 4) by lia. reflexivity.
Qed.

(** the counter "expect count" compares against (11-15 P_tr_Vc.v l.425) *)
Definition count_got (v : vmc) (sel : Z) : Z :=
  if sel =? 0 then mv_steps v else if sel =? 1 then mv_n_ok v else if sel =? 2 then mv_n_liberr v else mv_n_skip v.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the tails after the two lines: "if (want != got) goto T_fail; goto join" *)
(* ------------------------------------------------------------------------------------------------------------------ *)
(** count, ra +0x335c: [bne s0,s1,T_fail ; j join] (s0 = want, s1 = got) *)
Lemma tr_ret_count : forall (Q : machine_state -> Prop) (SPF cfg cfgl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if want =? got then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x335c))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(** slot, ra +0x3334: [bne s1,s0,T_fail ; j join] (s0 = want, s1 = h[slot].kind) *)
Lemma tr_ret_slot : forall (Q : machine_state -> Prop) (SPF cfg cfgl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if got =? want then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3334))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec got want) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** V_count, +0x1ef8: "if (avail < 5) short-line else { sel = u8; want = u32; if (sel > 3) unknown-line
       else line(sel, want, counter[sel], want == got) }" *)
(* ------------------------------------------------------------------------------------------------------------------ *)
Lemma tr_V2 : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  let sel := zbyte_at payload (mv_pc v) in let want := u32_at payload (mv_pc v + 1) in let got := count_got v sel in
  (* exit 1: fewer than 5 operand bytes: the short FAIL line (ra +0x1f50) *)
  (mv_frame_end v - mv_pc v < 5 ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1f50))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_COUNT_SHORT)
                          (Z_to_bv 64 (mv_frame_end v - mv_pc v)) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 4) x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: sel > 3: the unknown FAIL line (ra +0x33c4), a2 = sel *)
  (forall (m' : word -> option byte) (y13 y14 y15 y16 : word), 5 <= mv_frame_end v - mv_pc v -> 4 <= sel ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 5)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x33c4))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_COUNT_UNKNOWN)
                          (Z_to_bv 64 sel) y13 y14 y15 y16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 3: the line (ra +0x335c): s0 = want, s1 = got, a2 = sel, a3 = want, a4 = got, a5 = pass/FAIL *)
  (forall (m' : word -> option byte) (y16 : word), 5 <= mv_frame_end v - mv_pc v -> sel <= 3 ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 5)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x335c))) x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (SPF + 520))
                          (Z_to_bv 64 P_FMT_COUNT) (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_str (want =? got))) y16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1))
                       x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_COUNT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL. cbv zeta. intros K1 K2 K3. unf.
  pose proof (munch_refl [(SPF + 536, SPF + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5.
  pose proof (wf_steps v WF) as C0. pose proof (wf_n_ok v WF) as C1. pose proof (wf_n_liberr v WF) as C2. pose proof (wf_n_skip v WF) as C3.
  unfold zu64 in R1, R2, R5, C0, C1, C2, C3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  (* +0x1ef8: sub avail ; li a5,4 ; bltu 4,avail *)
  zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 5) as [LT|GE].
  { br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
  vat_open V.
  (* +0x2874: bgeu pc,fe (no) ; addi pc+1 ; sd ; add ; lbu sel *)
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bs & NBs & ZBs).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) bs (wa (mv_prog v + mv_pc v)) PB NBs ltac:(lia) eq_refl) as RDs.
  pose proof (zbyte_at_range payload (mv_pc v)) as BRs.
  zstep. cbn beta. rewrite <- ZBs. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V |- * by lia.
  (* +0x2888: bgeu pc+1,fe (no) ; add ; addi pc+2 ; sd ; lbu b0 ; mv ; bltu pc+2,fe (yes) *)
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) b0 (wa (mv_prog v + (mv_pc v + 1))) PB NB0 ltac:(lia) eq_refl) as RD0.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR0.
  zstep. cbn beta. rewrite <- ZB0. replace (mv_pc v - 1 + 3) with (mv_pc v + 2) in V |- * by lia. zstep. zstep. br_t Br. clear Br.
  (* +0x336c: add ; addi pc+3 ; sd ; lbu b1 ; slli 8 ; bgeu pc+3,fe (no) *)
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 2) b1 (wa (mv_prog v + (mv_pc v + 2))) PB NB1 ltac:(lia) eq_refl) as RD1.
  pose proof (zbyte_at_range payload (mv_pc v + 2)) as BR1.
  zstep. cbn beta. rewrite <- ZB1. replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in V |- * by lia. zstep. zstep. br_f Br. clear Br.
  (* +0x3384: add ; addi pc+4 ; sd ; lbu b2 ; bgeu pc+4,fe (no) *)
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 3) b2 (wa (mv_prog v + (mv_pc v + 3))) PB NB2 ltac:(lia) eq_refl) as RD2.
  pose proof (zbyte_at_range payload (mv_pc v + 3)) as BR2.
  zstep. cbn beta. rewrite <- ZB2. replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in V |- * by lia. zstep. br_f Br. clear Br.
  (* +0x3398: addi pc+5 ; sd ; add ; lbu b3 ; slli 8 *)
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 4) b3 (wa (mv_prog v + (mv_pc v + 4))) PB NB3 ltac:(lia) eq_refl) as RD3.
  pose proof (zbyte_at_range payload (mv_pc v + 4)) as BR3.
  zstep. cbn beta. rewrite <- ZB3. replace (mv_pc v + 4 + 1) with (mv_pc v + 5) in V |- * by lia. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V2 : VAT psegs mx (SPF + 520) (set_pc v (mv_pc v + 5))) by (unfold set_pc; vat_close; exact V) end.
  (* +0x33ac: li 4 ; bltu sel,4 *)
  zstep. zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [SL|SG].
  2:{ br_f Br. clear Br. zstep. zstep. zstep. zstep.
      eapply K2; [lia| lia| exact V2| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
  (* +0x33c8: or ; or ; slli 16 ; or want *)
  zstep. zstep. zstep. zstep.
  rewrite !lor_shl8 by lia. rewrite lor_shl16 by lia.
  rewrite u32_at_succ. pose proof (u32_at_range payload (mv_pc v + 1)) as WR.
  set (want := u32_at payload (mv_pc v + 1)) in *.
  pose proof (fun m' => K3 m') as K3'. clear K3.
  (* the common tail +0x3004: ld got ; beq want,got ; (str ; fmt ; +0x334c: a0 ; a3 ; a4 ; jal) *)
  Local Ltac count_tail K3' w g :=
    let Br := fresh "Br" in
    zstep; zstep; destruct (Z.eqb_spec w g) as [EQ|NEQ];
    [ br_t Br; clear Br; do 9 zstep; try rewrite (proj2 (Z.eqb_eq _ _) EQ) in K3'; cbv beta iota delta [pf_str P_STR_PASS P_STR_FAIL] in K3'
    | br_f Br; clear Br; do 10 zstep; try rewrite (proj2 (Z.eqb_neq _ _) NEQ) in K3'; cbv beta iota delta [pf_str P_STR_PASS P_STR_FAIL] in K3' ].
  (* +0x33d8: beqz sel -> +0x3000 (a0 = &V.steps) *)
  zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 0) as [S0|N0].
  { br_t Br. clear Br. rewrite S0 in K3' |- *. cbn [count_got Z.eqb] in K3'. zstep.
    count_tail K3' want (mv_steps v); (eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI]). }
  br_f Br. clear Br.
  (* +0x33dc: li 2 ; beq sel,2 -> +0x3b48 (li a2,2 ; a0 = &V.n_liberr ; j +0x3004) *)
  zstep. zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 2) as [S2|N2].
  { br_t Br. clear Br. rewrite S2 in K3' |- *. cbn [count_got Z.eqb Pos.eqb] in K3'. zstep. zstep. zstep.
    count_tail K3' want (mv_n_liberr v); (eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI]). }
  br_f Br. clear Br.
  (* +0x33e4: bne sel,s5(=1) -> +0x3b54 (sel = 3: li a2,3 ; a0 = &V.n_skip ; j +0x3004) *)
  zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 1) as [S1|N1].
  { br_f Br. clear Br. rewrite S1 in K3' |- *. cbn [count_got Z.eqb Pos.eqb] in K3'. zstep. zstep. zstep.
    count_tail K3' want (mv_n_ok v); (eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI]). }
  br_t Br. clear Br.
  assert (S3 : zbyte_at payload (mv_pc v) = 3) by lia. rewrite S3 in K3' |- *. cbn [count_got Z.eqb Pos.eqb] in K3'. zstep. zstep. zstep.
  count_tail K3' want (mv_n_skip v); (eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI]).
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** V_slot, +0x1eb4: "if (avail < 2) short-line else { slot = u8; kind = u8; if (slot >= 16) range-line
       else line(slot, kind, h[slot].kind, (unsigned)h[slot].kind == kind) }" *)
(* ------------------------------------------------------------------------------------------------------------------ *)
Lemma tr_V5 : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  let slot := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in
  (* exit 1: fewer than 2 operand bytes: the short FAIL line (ra +0x1f50) *)
  (mv_frame_end v - mv_pc v < 2 ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1f50))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_SLOT_SHORT)
                          (Z_to_bv 64 (mv_frame_end v - mv_pc v)) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1)) x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: slot out of range: the range FAIL line (ra +0x33c4), a2 = slot *)
  (forall (m' : word -> option byte) (y13 y14 : word), 2 <= mv_frame_end v - mv_pc v -> 16 <= slot ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 2)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x33c4))) x3 x4 x5 x6 x7 (Z_to_bv 64 want) x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_SLOT_RANGE)
                          (Z_to_bv 64 slot) y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 3: the line (ra +0x3334): s0 = want, s1 = h[slot].kind, a2 = slot, a3 = want, a4 = kind, a5 = pass/FAIL *)
  (forall (m' : word -> option byte) (kd p n : Z), 2 <= mv_frame_end v - mv_pc v -> slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 2)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3334))) x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 kd) (Z_to_bv 64 (SPF + 520))
                          (Z_to_bv 64 P_FMT_SLOT) (Z_to_bv 64 slot) (Z_to_bv 64 want) (Z_to_bv 64 kd) (Z_to_bv 64 (pf_str (kd =? want))) x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1))
                       x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_SLOT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL. cbv zeta. intros K1 K2 K3. unf.
  pose proof (munch_refl [(SPF + 536, SPF + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HL.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  (* +0x1eb4: sub avail ; bltu s5(=1),avail *)
  zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 2) as [LT|GE].
  { br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
  vat_open V.
  (* +0x27e4: bgeu pc,fe (no) ; add ; addi pc-1+2 ; sd ; lbu slot ; mv a3 ; j +0x2f0c *)
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
  zstep. cbn beta. rewrite <- ZB0. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V |- * by lia. zstep. zstep.
  (* +0x2f0c: li 16 ; bgeu pc+1,fe (no) ; addi pc+2 ; sd ; add ; lbu want *)
  zstep. zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
  zstep. cbn beta. rewrite <- ZB1. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in V |- * by lia.
  (* +0x2f24: bgeu slot,16 -> range *)
  zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 16) as [SL|SG].
  2:{ br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep.
      eapply K2; [lia| lia| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_f Br. clear Br.
  (* +0x2f28: slli 3 ; slli 5 ; sub ; add s4 ; lw kind(slot) *)
  destruct (nth_error (mv_h v) (Z.to_nat (zbyte_at payload (mv_pc v)))) as [[[kd p] n]|] eqn:NTH.
  2:{ exfalso. apply nth_error_None in NTH. lia. }
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SPF + 520) (set_pc v (mv_pc v + 2))) by (unfold set_pc; vat_close; exact V) end.
  pose proof V1 as V2.
  apply (proj1 (VAT_hsplit psegs _ (SPF + 520) (set_pc v (mv_pc v + 2)) HL)) in V1. destruct V1 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegs _ (SPF + 520 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear V.
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (SPF + 712 + ?e)] =>
    replace (SPF + 712 + e) with (SPF + 712 + 24 * zbyte_at payload (mv_pc v))
      by (rewrite ?land_ones64, !Z.shiftl_mul_pow2, ?Z.mod_small by lia; change (2^5) with 32; change (2^3) with 8; rewrite ?Z.mod_small by lia; lia) end.
  replace (SPF + 520 + 192 + 24 * zbyte_at payload (mv_pc v)) with (SPF + 712 + 24 * zbyte_at payload (mv_pc v)) in VE by lia.
  remember (SPF + 712 + 24 * zbyte_at payload (mv_pc v)) as hA eqn:EhA.
  zstep. rewrite (sx32_small kd) by lia. subst hA.
  (* +0x2f3c: beq kind,want *)
  zstep.
  pose proof (fun m' => K3 m' kd p n) as K3'. cbv beta in K3'. clear K3.
  destruct (Z.eqb_spec kd (zbyte_at payload (mv_pc v + 1))) as [E|NE].
  - br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K3'. cbv beta iota delta [pf_str P_STR_PASS P_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| reflexivity| exact V2| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_neq _ _) NE) in K3'. cbv beta iota delta [pf_str P_STR_PASS P_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| reflexivity| exact V2| exact MU| exact WM| exact MI].
Qed.

(* ================================================================================================================== *)
(** * Part 2: the frame proofs (11-15 P_fr_vchk.v) *)
(* ================================================================================================================== *)
Open Scope dmd_scope.

(** slot [i] of V against the model's slot: the two conjuncts of 11-15 D17b/DP/Sp/P_fr_td.v l.242 (slot_facts) the slot arm
    uses; pure (hs_rel and vm_wf only), so proved here by     *)
Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

Lemma slot_kind : forall (hp : option DslZlib.zobj -> Z -> Prop) (d : DS) c i kd p n,
  hs_rel hp (d_h d) (mv_h c) -> vm_wf d -> 0 <= i < 16 -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) ->
  kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ 0 <= kd <= 64.
Proof.
  intros hp d c i kd p n HS WF IR NTH.
  pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
  assert (Hi : (Z.to_nat i < length (mv_h c))%nat) by (apply nth_error_Some; congruence).
  pose proof (hs_rel_nth hp _ _ (Z.to_nat i) h_empty (0, 0, 0) HS ltac:(lia)) as HR.
  rewrite (nth_error_nth _ _ (0, 0, 0) NTH) in HR. cbn [h_rel] in HR. destruct HR as (E1 & _).
  rewrite nthN_nth, Z_nat_N by lia.
  assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
  pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
  split; [exact E1| lia].
Qed.

Section SegV4.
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

  (** the 11-15 AMP (P_fr_vchk.v l.47) as the two arm_machP fields the proof uses (RULING    ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** 11-15 P_fr_vchk.v l.48 *)
  Hypothesis TW : towrite_stmt.
  (** the callee dsl_vnote at target_run+0x1f4c, +0x33c0, +0x3330, +0x3358 (11-15 P_fr_note.v l.423 note_siteP, used as NOTE at
      P_fr_vchk.v l.53; site D17b/DP/Tr2/Sites/note_siteP_r2) *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_mid librep hp).
  #[local] Abbreviation ADV := (minv_advance librep hp LR_FRAME LR_VM).
  #[local] Abbreviation FIN := (chk_finish librep hp LR_FRAME LR_VM).

  (* ------------------------------------------------------------------ *)
  (** ** sub 5: slot (11-15 P_fr_vchk.v l.406) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_slot_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 5.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HS & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PLO : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; unfold zlength in *; lia).
    unfold lregsP, plregs, wz, P_V_OFF in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 5) with P_V_SLOT.
    replace (Z_to_bv 64 (d_fe d)) with (Z_to_bv 64 (mv_frame_end c) : word) by (rewrite E5; reflexivity).
    replace (Z_to_bv 64 (d_pc d)) with (Z_to_bv 64 (mv_pc c) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (d_pc d - 1)) with (Z_to_bv 64 (mv_pc c - 1) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (ac_pay F)) with (Z_to_bv 64 (mv_prog c) : word) by (rewrite E1; reflexivity).
    set (slot := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (SLOT : znth (d_prog d) (d_pc d) = slot) by (subst slot; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (WANT : znth (d_prog d) (d_pc d + 1) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold slot in SR.
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    eapply (tr_V5 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| exact V| exact WFC| exact MEMI| exact PB| rewrite to_bytes_length, E2; reflexivity
      | rewrite E1, E2; unfold zlength in *; lia| rewrite E3, E5; lia| rewrite E5, E2; lia| | |]; fold slot want.
    - (* short *)
      intros LT. rewrite E5, E3 in LT |- *.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_slot_short _ [] P_FMT_SLOT_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_side line_expect_slot_short .. | exact OB | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x1f50)) ED3.
      eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x1f50))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_fail. lia.
    - (* slot out of range *)
      intros m' y13 y14 GE SG V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; lia).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (ADV F K d st m m' s sv c LA LBL errv (d_pc d + 2) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length slot) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_slot_range _ [PA_u slot] P_FMT_SLOT_RANGE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_slot_range; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x33c4)) ED3.
      eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x33c4))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. cbn [fst snd]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
    - (* the line *)
      intros m' kd p n GE SL NTH V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
      unfold handle_at. apply implMD_pure_bind. cbn [fst snd].
      destruct (slot_kind hp d c slot kd p n HS WF ltac:(lia) NTH) as (EKD & KDR).
      assert (EH : d_h (sd_pc d (d_pc d + 2)) = d_h d) by (dvcbn; reflexivity). rewrite EH, <- EKD.
      unfold kind_matches_u. rewrite (DslBytes.m32_mod kd). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kd (2^32)) by lia.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (ADV F K d st m m' s sv c LA LBL errv (d_pc d + 2) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      set (ok := kd =? want).
      pose proof (udecZ_length slot) as LN1. pose proof (udecZ_length want) as LN2. pose proof (sdecZ_length kd) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_slot _ [PA_u slot; PA_u want; PA_i kd; PA_s (pass_fail ok)] P_FMT_SLOT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_slot; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x3334)) ED3.
      eapply (tr_ret_slot _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want kd); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. cbn [fst snd]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** sub 2: count (11-15 P_fr_vchk.v l.523) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_count_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    pose proof (vw_steps _ WF) as C0. pose proof (vw_n_ok _ WF) as C1'. pose proof (vw_n_liberr _ WF) as C2'. pose proof (vw_n_skip _ WF) as C3'.
    pose proof (vw_budget _ WF) as CB. pose proof (vw_step_max _ WF) as CSM.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PLO : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; unfold zlength in *; lia).
    unfold lregsP, plregs, wz, P_V_OFF in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 2) with P_V_COUNT.
    replace (Z_to_bv 64 (d_fe d)) with (Z_to_bv 64 (mv_frame_end c) : word) by (rewrite E5; reflexivity).
    replace (Z_to_bv 64 (d_pc d)) with (Z_to_bv 64 (mv_pc c) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (d_pc d - 1)) with (Z_to_bv 64 (mv_pc c - 1) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (ac_pay F)) with (Z_to_bv 64 (mv_prog c) : word) by (rewrite E1; reflexivity).
    set (sel := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := u32_at (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (SEL : znth (d_prog d) (d_pc d) = sel) by (subst sel; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold sel in SR.
    pose proof (u32_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    assert (GOT : count_got c sel = (if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d else if sel =? 2 then d_n_liberr d else d_n_skip d))
      by (unfold count_got; rewrite E12, E13, E14, E15; reflexivity).
    assert (GR : 0 <= count_got c sel < 2^64) by (rewrite GOT; destruct (sel =? 0); [lia|]; destruct (sel =? 1); [lia|]; destruct (sel =? 2); lia).
    (* dsl_u32 at pc+1 with the four bytes inside the frame (11-15 P_fr_vchk.v l.575-577) *)
    assert (U32 : forall st0, 5 <= d_fe d - d_pc d ->
              @dsl_u32 PState bptr DslZlib.zt DslZlib.zobj (sd_pc d (d_pc d + 1)) st0 = Monad.mret (want, sd_pc d (d_pc d + 5)) st0).
    { intros st0 GE5. rewrite dsl_u32_eval, (u32D_fun (sd_pc d (d_pc d + 1))) by (first [exact (vw_prog _ WF)| cbn; lia]).
      rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u32_funP_in by lia.
      replace (d_pc d + 1 + 4) with (d_pc d + 5) by lia. subst want. rewrite E3. reflexivity. }
    eapply (tr_V2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| exact V| exact WFC| exact MEMI| exact PB| rewrite to_bytes_length, E2; reflexivity
      | rewrite E1, E2; unfold zlength in *; lia| rewrite E3, E5; lia| rewrite E5, E2; lia| | |]; fold sel want.
    - (* short *)
      intros LT. rewrite E5, E3 in LT |- *.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_count_short _ [] P_FMT_COUNT_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_side line_expect_count_short .. | exact OB | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x1f50)) ED3.
      eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x1f50))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_fail. lia.
    - (* sel > 3 *)
      intros m' y13 y14 y15' y16' GE SG V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d sel (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SEL. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 5)) st); [exact (U32 st GE)|].
      apply implM_getD. replace (3 <? sel) with true by (symmetry; apply Z.ltb_lt; lia).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (ADV F K d st m m' s sv c LA LBL errv (d_pc d + 5) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 5)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length sel) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 5)) st m' s sv FMT_expect_count_unknown _ [PA_u sel] P_FMT_COUNT_UNKNOWN []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_count_unknown; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x33c4)) ED3.
      eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x33c4))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. cbn [fst snd]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
    - (* the line *)
      intros m' y16' GE SL V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d sel (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SEL. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 5)) st); [exact (U32 st GE)|].
      apply implM_getD. replace (3 <? sel) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (GOT2 : (if sel =? 0 then d_steps (sd_pc d (d_pc d + 5)) else if sel =? 1 then d_n_ok (sd_pc d (d_pc d + 5)) else if sel =? 2 then d_n_liberr (sd_pc d (d_pc d + 5)) else d_n_skip (sd_pc d (d_pc d + 5)))
                     = count_got c sel) by (rewrite GOT; dvcbn; reflexivity).
      rewrite ?GOT2.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (ADV F K d st m m' s sv c LA LBL errv (d_pc d + 5) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 5)) + 239 < 2^63) by (dvcbn; lia).
      set (got := count_got c sel) in *. set (ok := want =? got).
      pose proof (udecZ_length sel) as LN1. pose proof (udecZ_length want) as LN2. pose proof (udecZ_length got) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 5)) st m' s sv FMT_expect_count _ [PA_u sel; PA_lu want; PA_lu got; PA_s (pass_fail ok)] P_FMT_COUNT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [lia| split; [lia| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_count; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x335c)) ED3.
      eapply (tr_ret_count _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want got); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. cbn [fst snd]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.

  (** THE SEGMENT: V_check_stmt 2 and 5 *)
  Theorem P_V4_SUB14_proof :
    V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2 /\ V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 5.
  Proof. split; [exact V_count_proof| exact V_slot_proof]. Qed.
End SegV4.
