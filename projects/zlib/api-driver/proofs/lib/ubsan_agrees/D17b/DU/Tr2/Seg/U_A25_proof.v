(*                       PROOF of target_run segment U_A25 = ARM 25 (end) of the api driver on the r2 UBSAN pin (api r2         ,
               ubsan         , lps         ). Closing theorem [U_A25_proof] : D17b/DU/Tr2/Seg/U_A25.U_A25_stmt (the row's fixed
   statement, arm_stmtPxB 25 over D17b/DU/Tr2/ArmStmtP), over the free zstepD, zkill_def, zkill_inf, zser_def, zser_inf, librep, hp.
   Built against                         (RULING    ). Symbol + offset only.
   Route (        UBSan section: r2 UBSan inlines dsl_step, so the arm has the plain shape): the 11-15 plain proof
   w2 D17b/DP/Sp/P_end.v (end_P) and its walk P_tr_N.v (tr_N_loop, tr_N1, tr_N4, tr_N5, tr_N2x), with the r2 UBSan offsets, frame
   (D17b/DU/Tr2/PSpFrame: V = SPF+504, &V.h[0] = SPF+696 in s6) and register roles; r2 UBSan calls dsl_flag and dsl_u8 out of
   line (the plain walk inlined both). R4: op end is unchanged in dsl.c          (l.1491-1497; dsl.h l.1044-1056, 1114-1122)
   against ZArmsGen.op_end (l.821-825): Z25 kept.
   Section Hypotheses (R1: the 11-15 proof's, with the same names; 11-15 source w2                   ; UBSan twin pkg
   D17b/DU/Sp/U_end.v:77-108): LR_FRAME (P_end.v:99), LR_VM (:102), LR_KINDS (:104), LR_HP_NONE (:108), TW (:109),
   KILL_DEF (:111, as sites/du/KILL_DEF_r2), KILL_INF (:113, as sites/du/KILL_INF_r2), Z25 (:116);      BK25, BKK25;
   R3 sites (                 ): dsl_flag_spec_r2 (11-15 pkg D17b/DU/Sp/H_flag.v:65), P_dsl_hclear_seg_r2 (11-15 w2
   D17b/DU/Sp/U_hclear.v:48; P_end.v used P_hclear.P_dsl_hclear_seg), anote_siteL_r2 (11-15 P_arm_lib.v:272, P_end.v:237/363),
   acct_post_generic_r2 (11-15 P_infO_lib.acct_from_tailK + P_tails.tail_generic: P_end.v:125-147 acct_from_tail, tr_N2x/tr_N5).
   Built r2 modules used (   ): D17b/DU/Sp/U_u8 (dsl_u8_spec), D17b/DU/Sp/U_u32 (obyte), D17b/DU/Tr2/Sp/P_fr_core
   (aminv_machine, presP_arm_of_note, pscratch_frame, pscratch_presP_none, hs_rel_nth_error, minvK_reframeL),
   D17b/DU/Tr2/Sp/PA_fr_lib (minvc_reframe, presP_trans, zbyte_at_to_bytes, arena_chain_blocks_of, dvcbn, vm_rel_from),
   DslSpec/ArmKitP (mf, mf_arm_frame), sites/du/ArmBud_r2 (arm_stmtPxB_of0, PROVED).
   Also built: D17b/DU/Tr2/Sp/P_mut_lib (hkd, mscan, mscan_range, land15_mod), P_mut_model (hscan_mscan), P_fr_lib (presP_mono).
   Small pure lemmas proved here (RULING    , 11-15 names and sources in place; their DU twins in D17b/DU/Tr2/Sp/PA_sites and
   P_fr_td are not built yet): implMD_bind_cps, zline_end, end_line*, land_ones64', hs_rel_clearL, set_nth_split, pws_hclear
   (hclear_list inlined), Z_nat_N, pws_nthN, dinv_note / mf_note (over the site's vnote_d_r2), b2z_odd_mod2; and this file's own
   helpers sd_pc_same, u8_model, flag_pre_ok, vnote_d_r2_same, presP_arm_fp, pconsts_any_frame. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD ZArmsD ZArmsGen SpinePure ArmKitP BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_core.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_mut_lib P_mut_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_lib PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2 P_dsl_hclear_seg_r2 KILL_DEF_r2 KILL_INF_r2 acct_tailK_r2 acct_post_r2 note_siteG_r2 anote_siteL_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A25.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ====================================================================== *)
(** * PART 1: the machine walk of arm 25 (r2 UBSan) *)
(* ====================================================================== *)

(** ** the arm's labels (symbol + offset) and its callees *)
Definition UA25_ENTRY : Z := (addr! (AddrU.f_target_run + 0xabc)).
Definition UA25_RET_FLAG : Z := (addr! (AddrU.f_target_run + 0xac4)).     (** ra of [jal dsl_flag] (+0xac0) *)
Definition UA25_RET_U8 : Z := (addr! (AddrU.f_target_run + 0xad8)).       (** ra of [jal dsl_u8] (+0xad4) *)
Definition UA25_LOOP : Z := (addr! (AddrU.f_target_run + 0xadc)).         (** the scan's       *)
Definition UA25_NOTFOUND : Z := (addr! (AddrU.f_target_run + 0xb08)).     (** the scan's fall-through *)
Definition UA25_RET_HCLEAR : Z := (addr! (AddrU.f_target_run + 0x1d1c)).  (** ra of [jal dsl_hclear] (+0x1d18) *)
Definition UA25_RET_NOTE1 : Z := (addr! (AddrU.f_target_run + 0x1fe0)).   (** ra of the dropped = 1 [jal dsl_note] (+0x1fdc) *)
Definition UA25_RET_NOTE0 : Z := (addr! (AddrU.f_target_run + 0x20ac)).   (** ra of the dropped = 0 [jal dsl_note] (+0x20a8) *)
(* the callees' entries are the sites' names: U_DSL_FLAG (sites/du/dsl_flag_spec_r2), P_DSL_NOTE_r2 (sites/du/note_siteG_r2) *)
Definition UA25_FMT : Z := AddrU.a_target_run_64.       (** "end kind=%s dropped=%d\n" *)
Definition UA25_STR_DEF : Z := AddrU.a_target_run_23.   (** "def" *)
Definition UA25_STR_INF : Z := AddrU.a_target_run_63.   (** "inf" *)
Definition ua25_str (fv : Z) : Z := if fv =? 0 then UA25_STR_INF else UA25_STR_DEF.

Lemma UA25_ENTRY_arm : P_ARM_ENTRY 25 = UA25_ENTRY.
Proof. vm_compute. reflexivity. Qed.
Lemma UA25_ACCT : P_ACCT = (addr! (AddrU.f_target_run + 0x2944)).
Proof. reflexivity. Qed.

(** ** pure helpers: hkd, mscan, mscan_range, land15_mod are the built DU twin                         's (11-15 P_mut_lib.v:44-69);
    land_ones64' (11-15 P_mut_lib.v:60) has no DU twin: proved here (          ) *)
Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma nth_error_nth_lt {A} : forall (l : list A) i d, (i < length l)%nat -> nth_error l i = Some (nth i l d).
Proof. intros l i d H. rewrite (List.nth_error_nth' l d H). reflexivity. Qed.

(* ====================================================================== *)
(** ** ua25_head: +0xabc addi a0,sp,504 ; jal dsl_flag *)
(* ====================================================================== *)
Lemma ua25_head : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 UA25_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + P_V_OFF)) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 U_DSL_FLAG) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 UA25_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K.
  unfold UA25_ENTRY, UA25_RET_FLAG, U_DSL_FLAG, P_TR_FRAME, P_V_OFF in *.
  zstep. zstep. exact K.
Qed.

(* ====================================================================== *)
(** ** ua25_loop: the scan +0xadc..+0xb04: a0 = start + i (unreduced), a2 = 16 - i, s1 = kind, s6 = &V.h[0] *)
(* ====================================================================== *)
Lemma ua25_loop : forall (k : nat) (Q : machine_state -> Prop) (SP b i kind : Z) (hs : list (Z * Z * Z))
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  rw_cells psegs m (SP + P_VH_OFF) (hcells hs) -> length hs = 16%nat -> Forall h_wf hs ->
  0 <= b < 256 -> 0 <= i -> i + Z.of_nat k = 16 -> (0 < k)%nat -> 0 <= kind < 2^31 ->
  (* not found: falls through to +0xb08 *)
  (mscan k i b kind hs = None -> forall (y10 y11 y13 y14 : word),
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 kind) y10 y11 (Z_to_bv 64 0) y13 y14 x15 x16 x17
                          x18 x19 x20 x21 (Z_to_bv 64 (SP + P_VH_OFF)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 UA25_NOTFOUND) fc None m (seg_rom psegs))) ->
  (* found: +0xaf8 j +0x1d14 ; addi a0,sp,504 ; jal dsl_hclear with a1 = slot *)
  (forall (slot : Z) (y12 y13 y14 : word), mscan k i b kind hs = Some slot ->
     evt psegs Q (MS (mkR (Z_to_bv 64 UA25_RET_HCLEAR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 kind) (Z_to_bv 64 (SP + P_V_OFF))
                          (Z_to_bv 64 slot) y12 y13 y14 x15 x16 x17
                          x18 x19 x20 x21 (Z_to_bv 64 (SP + P_VH_OFF)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_DSL_HCLEAR) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 kind) (Z_to_bv 64 (b + i)) x11 (Z_to_bv 64 (Z.of_nat k)) x13 x14 x15 x16 x17
                       x18 x19 x20 x21 (Z_to_bv 64 (SP + P_VH_OFF)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 UA25_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros until x31; intros SP0 SPB RW HL HWF BR I0 IK KP KI KN KF; [lia|].
  unfold UA25_LOOP, UA25_NOTFOUND, UA25_RET_HCLEAR, P_DSL_HCLEAR, P_TR_FRAME, P_VH_OFF, P_V_OFF in *.
  set (slot := (b + i) mod 16).
  assert (SR : 0 <= slot < 16) by (subst slot; apply Z.mod_pos_bound; lia).
  destruct (nth_error_split hs (Z.to_nat slot) (nth (Z.to_nat slot) hs hzero) ltac:(apply nth_error_nth_lt; lia)) as (pre & post & EHS & LPRE).
  assert (KEEP : True /\ rw_cells psegs m (SP + 696) (hcells hs)) by (split; [exact I| exact RW]).
  rewrite EHS in RW. apply (proj1 (hcells_split3 psegs m (SP + 696) pre _ post)) in RW. destruct RW as (_ & VE & _).
  rewrite LPRE, Z2Nat.id in VE by lia.
  destruct (nth (Z.to_nat slot) hs hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
  assert (EWF : 0 <= kd < 2^31 /\ 0 <= p < 2^64 /\ 0 <= n < 2^64).
  { pose proof (proj1 (Forall_forall _ _) HWF (kd, p, n) ltac:(rewrite <- EE; apply nth_In; lia)) as W. cbn in W. unfold zi31, zu64 in W. exact W. }
  (* andi a1,a0,15 ; slli a3,a1,3 ; slli a4,a1,5 ; sub a4,a4,a3 ; add a4,s6,a4 ; lw a3,0(a4) *)
  zstep. rewrite land15_mod by lia. fold slot.
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (SP + 696 + ?e)] =>
    replace (SP + 696 + e) with (SP + 696 + 24 * slot) by (rewrite !Z.shiftl_mul_pow2 by lia; rewrite ?land_ones64'; rewrite ?(Z.mod_small (slot * 2 ^ 3)), ?(Z.mod_small (slot * 2 ^ 5)) by lia; lia) end.
  remember (SP + 696 + 24 * slot) as eA eqn:EeA.
  zstep. rewrite (sx32_small kd) by lia.
  (* bne a3,s1 -> +0xafc ; else j +0x1d14 *)
  zstep. destruct (Z.eq_dec kd kind) as [EQ|NE].
  - br_f Br. clear Br. subst kd.
    (* j +0x1d14 ; addi a0,sp,504 ; jal dsl_hclear *)
    zstep. zstep. zstep.
    eapply (KF slot). cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite Z.eqb_refl. reflexivity.
  - br_t Br. clear Br. destruct KEEP as [_ RW]. clear VE.
    (* addiw a2,a2,-1 ; addi a0,a0,1 ; bnez a2 *)
    zstep. rewrite (swrap32_id (Z.of_nat (S k) - 1)) by lia. zstep. zstep.
    destruct k as [|k'].
    + (* last        not found, fall through *)
      br_f Br. clear Br.
      replace (Z_to_bv 64 (Z.of_nat 1 - 1) : word) with (Z_to_bv 64 0 : word) by reflexivity.
      eapply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). reflexivity.
    + br_t Br. clear Br.
      replace (Z.of_nat (S (S k')) - 1) with (Z.of_nat (S k')) by lia. replace (b + i + 1) with (b + (i + 1)) by lia.
      eapply (IH Q SP b (i + 1) kind hs m F fc); unfold P_TR_FRAME, P_VH_OFF, P_V_OFF; try first [exact RW| exact HL| exact HWF| lia].
      * intros NF y10 y11 y13 y14. apply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact NF.
      * intros slot' y12 y13 y14 FD. apply KF. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact FD.
Qed.

(* ====================================================================== *)
(** ** ua25_scan: back from dsl_flag (+0xac4, a0 = the flag) .. dsl_u8 .. the scan .. dsl_note (not found) | dsl_hclear (found) *)
(* ====================================================================== *)
Lemma ua25_scan : forall (Q : machine_state -> Prop) (SP fv : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> (fv = 0 \/ fv = 1) ->
  VAT psegs m (SP + P_V_OFF) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre (SP + P_V_OFF) v payload ->
  let b := u8_val v payload in let kind := 4 - fv in let v1 := set_pc v (u8_pc v) in
  (* exit A: no live handle of the kind: at dsl_note with (V, fmt, kind string, 0), ra = +0x20ac *)
  (forall (m' : word -> option byte) (y14 : word),
     mscan 16 0 b kind (mv_h v) = None ->
     VAT psegs m' (SP + P_V_OFF) v1 -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SP + P_V_OFF + 16, SP + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 UA25_RET_NOTE0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 fv) (Z_to_bv 64 kind)
                          (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 UA25_FMT) (Z_to_bv 64 (ua25_str fv)) (Z_to_bv 64 0) y14 x15 x16 x17
                          x18 x19 x20 x21 (Z_to_bv 64 (SP + P_VH_OFF)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_DSL_NOTE_r2) fc None m' (seg_rom psegs))) ->
  (* exit B: a handle of the kind at [slot]: at dsl_hclear with (V, slot), ra = +0x1d1c *)
  (forall (m' : word -> option byte) (slot : Z) (y12 y13 y14 : word),
     mscan 16 0 b kind (mv_h v) = Some slot ->
     VAT psegs m' (SP + P_V_OFF) v1 -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SP + P_V_OFF + 16, SP + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 UA25_RET_HCLEAR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 fv) (Z_to_bv 64 kind)
                          (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 slot) y12 y13 y14 x15 x16 x17
                          x18 x19 x20 x21 (Z_to_bv 64 (SP + P_VH_OFF)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_DSL_HCLEAR) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 (Z_to_bv 64 (SP + P_VH_OFF)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 UA25_RET_FLAG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB FV V PB MI PRE. cbv zeta. intros KA KB.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
  unfold UA25_RET_FLAG, UA25_RET_U8, P_TR_FRAME, P_VH_OFF, P_V_OFF in *.
  (* mv s0,a0 ; seqz s1,a0 ; addi s1,s1,3 ; addi a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  replace (Z.b2z (fv <? 1) + 3) with (4 - fv) by (destruct FV as [-> | ->]; reflexivity).
  zstep. zstep.
  (* the call, by hand (Tac.call's post would drop the munch / wmono facts the exits hand on) *)
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) v payload); [exact V| exact PB| exact MI| exact PRE]|].
  intros ms' PO. unfold dsl_u8_post in PO.
  destruct PO as (z11 & z12 & z13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0xad8)))) with (Z_to_bv 64 (addr! (AddrU.f_target_run + 0xad8)))
    by (apply bv_eq; vm_compute; reflexivity).
  set (v1 := set_pc v (u8_pc v)) in *.
  set (b := u8_val v payload) in *.
  pose proof (u8_val_range v payload) as BR. fold b in BR.
  (* li a2,16 ; then the scan *)
  zstep.
  pose proof V1 as V0. apply (proj1 (VAT_hsplit psegs _ (SP + 504) v1 ltac:(subst v1; cbn; exact HL))) in V0. destruct V0 as (VLO & VH & VHI).
  replace (SP + 504 + 192) with (SP + 696) in VH by lia. replace (mv_h v1) with (mv_h v) in VH by (subst v1; reflexivity).
  replace (Z_to_bv 64 b : word) with (Z_to_bv 64 (b + 0) : word) by (f_equal; lia).
  replace (Z_to_bv 64 16 : word) with (Z_to_bv 64 (Z.of_nat 16) : word) by reflexivity.
  eapply (ua25_loop 16 _ SP b 0 (4 - fv) (mv_h v)); unfold P_TR_FRAME, P_VH_OFF, P_V_OFF;
    try first [exact VH| exact HL| exact (wf_h v WF)| lia].
  - (* not found: +0xb08 bnez s0 -> +0xb10 "def" ; else j +0x2090 "inf" ; +0x2098 fmt ; a0 = V ; a3 = 0 ; jal dsl_note *)
    intros NF y10 y11 y13 y14. unfold UA25_NOTFOUND, UA25_RET_NOTE0, P_DSL_NOTE_r2, UA25_FMT, ua25_str, UA25_STR_DEF, UA25_STR_INF in *.
    zstep. destruct FV as [-> | ->].
    + br_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply KA; eassumption.
    + br_t Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply KA; eassumption.
  - intros slot y12 y13 y14 FD. eapply KB; eassumption.
Qed.

(* ====================================================================== *)
(** ** ua25_found_note: back from dsl_hclear / the destructor (+0x1d1c): the dropped = 1 note's arguments *)
(* ====================================================================== *)
Lemma ua25_found_note : forall (Q : machine_state -> Prop) (SP fv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> (fv = 0 \/ fv = 1) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 UA25_RET_NOTE1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 fv) x9
                       (Z_to_bv 64 (SP + P_V_OFF)) (Z_to_bv 64 UA25_FMT) (Z_to_bv 64 (ua25_str fv)) (Z_to_bv 64 1) x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_NOTE_r2) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 fv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 UA25_RET_HCLEAR) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB FV K.
  unfold UA25_RET_HCLEAR, UA25_RET_NOTE1, P_DSL_NOTE_r2, UA25_FMT, ua25_str, UA25_STR_DEF, UA25_STR_INF, P_TR_FRAME, P_V_OFF in *.
  zstep. destruct FV as [-> | ->].
  - br_t Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  - br_f Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(* ====================================================================== *)
(** ** the two rc exits into the shared accounting tail P_ACCT (target_run+0x2944) *)
(* ====================================================================== *)
Lemma ua25_tail2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 UA25_RET_NOTE0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold UA25_RET_NOTE0, P_ACCT in *.
  zstep. zstep. zstep. exact K.
Qed.

Lemma ua25_tail0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 UA25_RET_NOTE1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold UA25_RET_NOTE1, P_ACCT in *.
  zstep. zstep. zstep. exact K.
Qed.

(* ====================================================================== *)
(** * PART 2: the arm statement *)
(* ====================================================================== *)

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ====================================================================== *)
(** ** small pure lemmas (RULING      same names as their 11-15 sources, modules not built for r2 UBSan) *)
(* ====================================================================== *)
(** 11-15 w2 D17b/DP/Sp/P_arm_lib.v:76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** the note's line (11-15 w2 D17b/DP/Sp/P_end.v:56-75; dsl.c fa6ddf48 l.1496 "end kind=%s dropped=%d\n") *)
Lemma zline_end : forall (kind : list Z) (dropped : Z),
  zlength kind <= 16 -> -2^31 <= dropped < 2^31 ->
  renders ZF_end_kind [PA_s kind; PA_i dropped] (s"end kind=" ++ kind ++ s" dropped=" ++ sdecZ dropped ++ [10]).
Proof. intros. pose proof (zlength_nonneg' kind). pp_zline. Qed.

Definition end_line (kf dropped : bool) : list Z :=
  s"end kind=" ++ (if kf then s"def" else s"inf") ++ s" dropped=" ++ sdecZ (if dropped then 1 else 0) ++ nl.
Lemma end_line_len : forall kf dr, 1 <= zlength (end_line kf dr) <= 239.
Proof.
  intros kf dr. destruct kf, dr;
    lazymatch goal with |- _ <= ?x <= _ => let v := eval vm_compute in x in change x with v end; lia.
Qed.
Lemma end_line_bytes : forall kf dr, Forall (fun ch => 0 <= ch < 256) (end_line kf dr).
Proof.
  intros kf dr. apply Forall_forall. intros x Hx.
  destruct kf, dr; vm_compute in Hx; repeat (destruct Hx as [<-|Hx]; [lia|]); contradiction.
Qed.
Lemma end_line_firstn : forall kf dr, firstn 239 (end_line kf dr) = end_line kf dr.
Proof. intros kf dr. apply firstn_all2. pose proof (end_line_len kf dr). unfold zlength in *. lia. Qed.

(** the u8 read of the model (DslPrimD.dsl_u8) in the machine's index form (11-15 P_mut_model.v u8D_fun, inlined) *)
Lemma sd_pc_same : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma u8_model : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  (if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)))
  = (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold obyte. destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT].
  - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn. rewrite sd_pc_same. reflexivity.
  - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn. rewrite PA_fr_lib.zbyte_at_to_bytes by assumption. reflexivity.
Qed.

(** 11-15 w2 D17b/DP/Sp/P_fr_mut4.v b2z_odd_mod2 *)
Lemma b2z_odd_mod2 : forall b, Z.b2z (Z.odd b) = b mod 2.
Proof. intros b. rewrite Zmod_odd. destruct (Z.odd b); reflexivity. Qed.

(** this file's helper: the record dsl_flag leaves is a fine operand-read pre again and keeps the reservoir bound (the
    conjunction of the 11-15 pkg D17b/DU/Sp/H_flag.v flag_pre_next and flag_ok_next, statements read through the replay filter;
    proof written here; named apart from the built DU P_aflag.flag_pre_next, whose statement is the first half) *)
Lemma flag_pre_ok : forall vA v payload, u8_pre vA v payload -> flag_ok v -> u8_pre vA (flag_vmc v payload) payload /\ flag_ok (flag_vmc v payload).
Proof.
  intros vA v payload (WF & AL & VP & VB & PL & LE & FE & PP & SEP) (BR & NR).
  assert (R : 0 <= flag_bits v payload < 256 /\ 1 <= flag_nbits v <= 8 /\ mv_pc v <= flag_pc v payload <= mv_frame_end v).
  { unfold flag_bits, flag_nbits, flag_pc. destruct (Z.eqb_spec (mv_nbits v) 0);
      [pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) LE); lia| lia]. }
  assert (SH : 0 <= Z.shiftr (flag_bits v payload) 1 < 256).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  unfold u8_pre, flag_ok, flag_vmc. unfold set_bits, set_pc. vmcbn.
  split; [| lia].
  split. { destruct WF; constructor; vmcbn; try assumption; unfold zu64, zu32, zi31 in *; lia. }
  repeat split; try assumption; lia.
Qed.

(** the circular scan's model link hscan_mscan is the built DU twin                           's (11-15 P_mut_model.v:66-89) *)
Section Scan.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** 11-15 P_arm_lib.v:127 (hclear_list inlined, as the published site P_dsl_hclear_seg_r2 does) *)
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Lemma hs_rel_clearL : forall hs cs i, hs_rel hp hs cs -> (i < length cs)%nat ->
    hs_rel hp (set_nth i hs h_empty) (firstn i cs ++ hzero :: skipn (S i) cs).
  Proof.
    pose proof (proj2 (LR_HP_NONE 0) eq_refl) as H0.
    induction hs as [|e hs IH]; intros [|c cs] [|i] R Hi; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [_ R']. cbn. split; [| exact R']. unfold h_rel, hzero. cbn. repeat split; try lia. exact H0.
    - destruct R as [R1 R']. cbn. split; [exact R1|]. apply (IH cs i R'). lia.
  Qed.
End Scan.

(** 11-15 w2 D17b/DP/Sp/P_fr_td.v:117-125, 230-239 *)
Lemma set_nth_split {A} : forall (l : list A) i v, (i < length l)%nat -> set_nth i l v = firstn i l ++ v :: skipn (S i) l.
Proof. induction l as [|x l IH]; intros [|i] v H; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. Qed.
Lemma pws_hclear : forall c i, (i < length (mv_h c))%nat -> pws (set_h c (firstn i (mv_h c) ++ hzero :: skipn (S i) (mv_h c))) = set_nth i (pws c) 0.
Proof.
  intros c i H. unfold pws. cbn [mv_h set_h]. rewrite (set_nth_split (map _ (mv_h c)) i 0) by (rewrite length_map; exact H).
  rewrite map_app, firstn_map. cbn [map app]. rewrite skipn_map. reflexivity.
Qed.
Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.
Lemma pws_nthN : forall c i kd p n, 0 <= i -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> nthN (Z.to_N i) (pws c) 0 = p.
Proof.
  intros c i kd p n Hi NTH. rewrite nthN_nth, Z_nat_N by lia. unfold pws. apply nth_error_nth. rewrite nth_error_map, NTH. reflexivity.
Qed.

(** the note's D-state (sites/du/note_siteG_r2.vnote_d_r2) keeps the invariant and the graded frame
    (11-15 w2 D17b/DP/Sp/P_fr_mut3.v:50 dinv_note, P_fr_mut2.v:459 mf_note, over the site's vnote_d_r2) *)
Lemma vnote_d_r2_same : forall b l (d : DS),
  d_arena (vnote_d_r2 b l d) = d_arena d /\ d_h (vnote_d_r2 b l d) = d_h d /\ d_t (vnote_d_r2 b l d) = d_t d
  /\ d_blocks (vnote_d_r2 b l d) = d_blocks d /\ d_prog (vnote_d_r2 b l d) = d_prog d /\ d_cfg (vnote_d_r2 b l d) = d_cfg d
  /\ d_sched32 (vnote_d_r2 b l d) = d_sched32 d /\ d_alloc_n (vnote_d_r2 b l d) = d_alloc_n d /\ d_pc (vnote_d_r2 b l d) = d_pc d
  /\ d_fe (vnote_d_r2 b l d) = d_fe d /\ d_live (vnote_d_r2 b l d) = d_live d.
Proof. intros b l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split. Qed.
Lemma dinv_note : forall (d : DS) b l, dinv d -> vm_wf (vnote_d_r2 b l d) -> dinv (vnote_d_r2 b l d).
Proof.
  intros d b l DI WF.
  pose proof (vnote_d_r2_same b l d) as (EA & EH & ET & EB & EP & EC & ES & EN & EPC & EFE & EL).
  destruct DI as [W L A H0 HB HID]. constructor; [exact WF| rewrite EL, EA; exact L| rewrite EA; exact A| rewrite EH; exact H0| rewrite EH; exact HB| rewrite EB, EN; exact HID].
Qed.
Lemma mf_note : forall k (d d1 : DS) (fold : bool) l,
  mf k d d1 -> 0 <= k -> 0 <= zlength l <= 239 -> mf (k + 1) d (vnote_d_r2 fold l d1).
Proof.
  intros k d d1 fold l MF K0 LL.
  destruct MF as [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 [nw Q24] [na Q25] Q26].
  unfold vnote_d_r2 in *. destruct (d_terse d1) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d1 + zlength l))];
    constructor; dvcbn; rewrite ?TE; try assumption; try lia.
  all: first [ (exists na; exact Q25) | (exists nw; exact Q24) | (exists (l :: nw); rewrite Q24; reflexivity) ].
Qed.

(** ** two frame helpers of this file (new; the frame library's own lemmas are P_fr_core's) *)
(** [presP] for the arm window out of a footprint in the stack below SPF, V's cells, or the stdout FILE / buffer *)
Lemma presP_arm_fp {rc : runConstT} : forall F st L (W : list (Z * Z)) m m',
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF)
                            \/ (RSTDOUT <= fst iv /\ snd iv <= RSTDOUT + 232) \/ (RSTDOUT_BUF <= fst iv /\ snd iv <= RSTDOUT_BUF + 1024)) W ->
  presP F (winArmP F) m m'.
Proof.
  intros F st L W m m' HP AOK MU WM FW a Ha HC. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB).
  pose proof ATOP_lo as AL. unfold ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (NS : ~ (RSTDOUT <= a < RSTDOUT + 232) /\ ~ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024) \/ ~ (PRELRO_LO <= a < GLOBALS_TOP)).
  { destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - right. unfold PRELRO_LO, GLOBALS_TOP. lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      left. lia.
    - left. unfold plib_w in NU. split; intros X; apply NU; [right; right; left| right; right; right]; exact X. }
  clear MU. induction FW as [|[l h] W F1 F2 IH]; cbn; [exact I|]. split; [| exact IH]. cbn [fst snd] in F1.
  unfold pclient, PRELRO_LO, winArmP, GLOBALS_TOP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF, P_V_OFF, P_LOCALS_OFF in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - lia.
  - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5). lia.
  - lia.
Qed.

(** the constant bands [SPF+48, SPF+264) across a footprint below SPF + 48 or above SPF + 264 *)
Lemma pconsts_any_frame {rc : runConstT} : forall F m m' W,
  PCONSTS_any F m -> munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => snd iv <= ac_sp F + 48 \/ ac_sp F + 264 <= fst iv) W ->
  PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & BC & BA & BB) MU WM FW. exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
  assert (DJ : forall A n, ac_sp F + 48 <= A -> A + n <= ac_sp F + 264 -> disjoint_from W A n).
  { intros A n H1 H2. clear MU. induction FW as [|[l h] W F1 F2 IH]; cbn; [exact I|]. cbn [fst snd] in F1. split; [lia| exact IH]. }
  split; [| split]; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); apply DJ.
  all: try rewrite const_cellsB_size; cbn [const_cellsC const_cells cells_size csize Nat.add]; lia.
Qed.

Section Arm25U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the 11-15 Hypotheses (w2                          ; UBSan twin pkg                          ), carried to r2 UBSan *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis TW : towrite_stmt.
  Hypothesis KILL_DEF : KILL_DEF_r2_stmt librep hp.
  Hypothesis KILL_INF : KILL_INF_r2_stmt librep hp.
  Hypothesis Z25 : zstepD 25%N = ZArmsGen.op_end raw_malloc raw_free ps_so set_so_ps.
  (**      the budget lift's two model facts *)
  Hypothesis BK25 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.
  Hypothesis BKK25 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.
  (** R3: the shared sites (                 ) *)
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis P_dsl_hclear_seg_r2 : P_dsl_hclear_seg_r2_stmt.
  Hypothesis anote_siteL_r2 : anote_siteL_r2_stmt.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation mem := (word -> option byte).

  Theorem end_U : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 25%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m AOK MI PSCR DINV ROOM NOK NLE NSK NB0 -> -> -> FRM.
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (aminv_machine hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4).
    unfold P_TR_FRAME in S3.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & EB1 & EB2).
    pose proof (vw_cur _ WF) as (VC1 & VC2 & VC3). pose proof (vw_prog _ WF) as VPR. pose proof (vw_h_len _ WF) as DHL. pose proof (vw_prog_len _ WF) as VPL.
    pose proof (vw_bits _ WF) as VBI. pose proof (vw_nbits _ WF) as VNB.
    pose proof (hs_rel_length _ _ _ HSR) as HL. rewrite DHL in HL.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite E1; exact PAY).
    assert (PL : Z.of_nat (length P) = mv_prog_len c) by (subst P; rewrite to_bytes_length, E2; reflexivity).
    (* ---- split off the accounting; the model's head: the flag (nbits = 0: one u8), the choice byte, the scan ---- *)
    apply implMD_bind_cps.
    change (dtD_step TGT 25%N d) with (zstepD 25%N d). rewrite Z25. unfold ZArmsGen.op_end.
    pose proof (obyte_range (d_fe d) P (d_pc d) VC2) as [B0R P1R].
    set (b0 := fst (obyte (d_fe d) P (d_pc d))) in *. set (pc1 := snd (obyte (d_fe d) P (d_pc d))) in *.
    (* the model's dsl_flag at nbits = 0: getD ; one u8 ; bits := b0, nbits := 8 ; the bit, bits >>= 1, nbits = 7 *)
    apply implMD_bind_cps. unfold DslPrimD.dsl_flag. apply implM_getD. cbv beta. rewrite NB0. cbn [Z.eqb].
    apply implMD_bind_cps. unfold DslPrimD.dsl_u8. apply implMD_pure_bind. cbv beta.
    rewrite (u8_model d VPR ltac:(lia)). fold P. fold b0 pc1. cbn [fst snd].
    apply implMD_modify. apply evt_done. cbn [fst snd]. apply implMD_pure. apply evt_done. cbv beta. cbn [fst snd].
    dvcbn. set (kfb := Z.odd b0) in *.
    match goal with |- implM _ (bindD _ _ ?dd) _ _ _ => set (d2 := dd) in * end.
    assert (ED2 : d2 = sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) by (subst d2; dvcbn; reflexivity).
    (* the model's dsl_hdrop: the choice byte (one u8), getD, the scan *)
    apply implMD_bind_cps. unfold DslPrimD.dsl_hdrop. change (DSL_HANDLES DslZlib.Lz) with 16%N. change (N.to_nat 16) with 16%nat.
    apply implMD_bind_cps. unfold DslPrimD.dsl_choice, DslPrimD.dsl_u8. apply implMD_pure_bind. cbv beta.
    rewrite (u8_model d2 ltac:(rewrite ED2; dvcbn; exact VPR) ltac:(rewrite ED2; dvcbn; lia)).
    rewrite ED2. dvcbn. fold P. cbn [fst snd].
    pose proof (obyte_range (d_fe d) P pc1 ltac:(lia)) as [B1R P2R].
    set (b1 := fst (obyte (d_fe d) P pc1)) in *. set (pc2 := snd (obyte (d_fe d) P pc1)) in *.
    apply implMD_ret. apply evt_done. cbv beta. cbn [fst snd N.eqb].
    apply implM_getD. cbv beta. dvcbn.
    set (kind := if kfb then K_DEF else K_INF) in *.
    assert (KFR : 0 <= Z.b2z kfb < 2) by (subst kfb; destruct (Z.odd b0); cbn; lia).
    assert (EKF : Z.b2z kfb = b0 mod 2) by (subst kfb; apply b2z_odd_mod2).
    assert (EKD : kind = 4 - b0 mod 2) by (subst kind; rewrite <- EKF; destruct kfb; reflexivity).
    assert (KR : 0 <= kind < 2^31) by (rewrite EKD; lia).
    pose proof (hscan_mscan hp 16 0 b1 kind (d_h d) (mv_h c) HSR DHL B1R ltac:(lia)) as HSC. cbn [Z.to_N] in HSC. rewrite HSC.
    (* ==== the machine: the head, dsl_flag, the scan ==== *)
    apply implM_prefix.
    unfold arm_regsP, wz. rewrite UA25_ENTRY_arm.
    eapply ua25_head; [unfold P_TR_FRAME in *; lia| unfold P_TR_FRAME in *; lia|].
    assert (PRE0 : u8_pre (ac_sp F + P_V_OFF) c P).
    { unfold u8_pre, VSIZE, P_V_OFF. split; [exact WFC|].
      assert (M8 : (ac_sp F + 504) mod 8 = 0).
      { destruct (proj1 (Z.mod_divide (ac_sp F) 16 ltac:(lia)) S4) as [q Hq]. rewrite Hq.
        replace (q * 16 + 504) with ((2 * q + 63) * 8) by lia. apply Z.mod_mul. lia. }
      split; [exact M8|]. split; [lia|]. split; [lia|]. split; [exact PL|].
      split; [rewrite E3, E5; lia|]. split; [rewrite E5, E2; unfold zlength in *; lia|].
      split; [rewrite E1; unfold zlength in *; lia|]. left. rewrite E1, E2. unfold zlength in *. lia. }
    assert (FOK : flag_ok c) by (unfold flag_ok; rewrite EB1, EB2; lia).
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2 (ac_sp F) (ac_sp F + P_V_OFF) c P (ac_lo F) m FR fc);
        [exact V| exact PB| exact MEMI| exact PRE0| exact FOK| exact ST| lia| unfold P_V_OFF; lia| rewrite E1, E2; unfold zlength in *; lia]. }
    intros ms' PO. unfold dsl_flag_post in PO. destruct PO as (x1' & z11 & z12 & z13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
    replace (ret_pc (Z_to_bv 64 UA25_RET_FLAG)) with (Z_to_bv 64 UA25_RET_FLAG) by (apply bv_eq; vm_compute; reflexivity).
    assert (EFV : flag_val c P = b0 mod 2).
    { unfold flag_val, flag_bits. rewrite EB2, NB0. cbn [Z.eqb]. rewrite E5, E3. fold b0.
      change (Z.land b0 1) with (Z.land b0 (Z.ones 1)). rewrite Z.land_ones by lia. reflexivity. }
    set (c2 := set_bits (set_pc c pc1) (Z.shiftr b0 1) 7) in *.
    assert (EFC : flag_vmc c P = c2).
    { unfold flag_vmc, flag_bits, flag_pc, flag_nbits. rewrite EB2, NB0. cbn [Z.eqb]. rewrite E5, E3. reflexivity. }
    destruct (flag_pre_ok _ _ _ PRE0 FOK) as [PRE1 FOK1]. rewrite EFC in PRE1, FOK1, V1.
    (* the choice byte on the machine side, the records after the head *)
    assert (EU8 : u8_val c2 P = b1).
    { subst b1 c2. unfold u8_val, obyte, set_bits, set_pc. vmcbn. rewrite E5. destruct (pc1 <? d_fe d); reflexivity. }
    assert (EUP : u8_pc c2 = pc2).
    { subst pc2 c2. unfold u8_pc, obyte, set_bits, set_pc. vmcbn. rewrite E5. destruct (pc1 <? d_fe d); reflexivity. }
    set (c3 := set_pc c2 pc2).
    set (d3 := sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc2).
    assert (SHR : 0 <= Z.shiftr b0 1 < 256).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
    assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3) by (subst d3 c3 c2; vm_rel_from REL).
    assert (WF3 : vm_wf d3) by (subst d3; destruct WF; constructor; dvcbn; try assumption; try lia).
    assert (DINV3 : dinv d3) by (destruct DINV as [W0 L0 A0 H0 HB HID]; constructor; [exact WF3| exact L0| exact A0| exact H0| exact HB| exact HID]).
    assert (MF3 : mf 0 d d3) by (subst d3; constructor; dvcbn; try reflexivity; try lia; eexists []; reflexivity).
    (* the head's footprint (dsl_flag: V.pc, V.bits/nbits, 16 stack bytes; dsl_u8: V.pc) and the re-packaged invariant *)
    set (WH := [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 576, ac_sp F + P_V_OFF + 584); (ac_sp F - 16, ac_sp F)]).
    assert (REFR : forall m2, VAT psegs m2 (ac_sp F + P_V_OFF) c3 -> munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24)] m1 m2 ->
        wmono psegs m1 m2 -> mem_inv psegs m2 ->
        munch WH m m2 /\ wmono psegs m m2 /\ PCONSTS_any F m2 /\ stk psegs m2 (ac_lo F) (ac_sp F) /\ MemInvPc librep hp F d3 st m2 c3).
    { intros m2 V2 MU2 WM2 MI2.
      assert (MUW : munch WH m m2).
      { eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2]. intros x Hx. cbn in Hx |- *. tauto. }
      assert (WMW : wmono psegs m m2) by (eapply wmono_trans; eassumption).
      assert (BAND2 : PCONSTS_any F m2).
      { eapply pconsts_any_frame; [exact BAND| exact MUW| exact WMW|]. unfold WH, P_V_OFF. repeat constructor; cbn; lia. }
      assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| unfold P_V_OFF; cbn; lia]).
      split; [exact MUW|]. split; [exact WMW|]. split; [exact BAND2|]. split; [exact ST2|].
      eapply (PA_fr_lib.minvc_reframe librep hp LR_FRAME LR_VM F d d3 st m m2 WH c c3 LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND2| exact MUW| exact WMW| exact MI2| exact ST2| exact V2| exact REL3| exact WF3].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold WH, P_V_OFF, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: try (subst c3 c2; reflexivity).
      all: try (subst d3; reflexivity).
      all: unfold zlength in *; lia. }
    (* the footprints' side conditions, each interval's disjunct chosen by hand (     no slow lia search) *)
    assert (PSF_WH : Forall (fun iv : Z * Z => (ac_sp F + P_BANDC_OFF <= fst iv /\ snd iv <= ac_sp F + 64) \/ (ac_sp F + P_BAND_OFF <= fst iv /\ snd iv <= ac_sp F + 144)
                              \/ (ac_sp F + P_BANDB_OFF <= fst iv /\ snd iv <= ac_sp F + P_S_OFF)
                              \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF)
                              \/ snd iv <= ac_sp F \/ ac_sp F + P_SAVES_OFF <= fst iv) WH).
    { unfold WH, P_V_OFF, P_LOCALS_OFF. constructor; [right; right; right; left; cbn [fst snd]; lia|].
      constructor; [right; right; right; left; cbn [fst snd]; lia|]. constructor; [right; right; right; right; left; cbn [fst snd]; lia| constructor]. }
    assert (PSF_NOTE : Forall (fun iv : Z * Z => (ac_sp F + P_BANDC_OFF <= fst iv /\ snd iv <= ac_sp F + 64) \/ (ac_sp F + P_BAND_OFF <= fst iv /\ snd iv <= ac_sp F + 144)
                              \/ (ac_sp F + P_BANDB_OFF <= fst iv /\ snd iv <= ac_sp F + P_S_OFF)
                              \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF)
                              \/ snd iv <= ac_sp F \/ ac_sp F + P_SAVES_OFF <= fst iv) (noteW_r2 F)).
    { unfold noteW_r2, P_V_OFF, P_LOCALS_OFF. constructor; [right; right; right; right; left; cbn [fst snd]; lia|].
      constructor; [right; right; right; left; cbn [fst snd]; lia|].
      constructor; [right; right; right; right; left; cbn [fst snd]; lia|]. constructor; [right; right; right; right; left; cbn [fst snd]; lia| constructor]. }
    assert (PRF_WH : Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF)
                            \/ (RSTDOUT <= fst iv /\ snd iv <= RSTDOUT + 232) \/ (RSTDOUT_BUF <= fst iv /\ snd iv <= RSTDOUT_BUF + 1024)) WH).
    { unfold WH, P_V_OFF, P_LOCALS_OFF. constructor; [right; left; cbn [fst snd]; lia|].
      constructor; [right; left; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
    rewrite EFV.
    eapply (ua25_scan _ (ac_sp F) (b0 mod 2) c2 P m1 FR fc); [unfold P_TR_FRAME in *; lia| unfold P_TR_FRAME in *; lia| | exact V1| exact PB1| exact MI1| exact PRE1| |].
    { pose proof (Z.mod_pos_bound b0 2 ltac:(lia)). lia. }
    - (* ===== not found: the dropped = 0 note, DSL_SKIP ===== *)
      intros m2 y14 NONE V2 PB2 MU2 WM2 MI2. apply evt_done.
      rewrite EU8 in NONE. change (mv_h c2) with (mv_h c) in NONE. rewrite <- EKD in NONE. rewrite NONE.
      rewrite EUP in V2. fold c3 in V2.
      apply implMD_ret. apply evt_done. cbv beta. cbn [fst snd]. fold d3.
      destruct (REFR m2 V2 MU2 WM2 MI2) as (MUW & WMW & BAND2 & ST2 & MIc3).
      (* the note: "end kind=.. dropped=0" *)
      unfold znote, DslPrimD.dsl_note.
      apply implMD_bind_cps.
      eapply implM_post_evt.
      { eapply (anote_siteL_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM TW true F d3 st m2 ZF_end_kind (end_line kfb false)
                  [PA_s (if kfb then s"def" else s"inf"); PA_i 0] UA25_FMT []);
          [ exact AOK | exists c3; exact MIc3 | vm_compute; reflexivity | | | vm_compute; reflexivity | pose proof (end_line_len kfb false); lia | apply end_line_bytes
          | cbn [u64s map app]; apply bytes_at_nil; lia | unfold zlength; cbn; lia | subst d3; dvcbn; lia | exact FRM ].
        - cbn [args_static_r2 arg_static_r2 app]. unfold ua25_str, UA25_STR_INF, UA25_STR_DEF. rewrite <- EKF.
          destruct kfb; cbn [Z.b2z Z.eqb]; rewrite !unsigned_lit by lia; (split; [vm_compute; reflexivity|]); (split; [split; [lia| reflexivity]| exact I]).
        - unfold end_line, nl. apply zline_end; [destruct kfb; unfold zlength; cbn [length DslBytes.s]; lia| lia]. }
      cbv beta. intros [[] d5] st5 ms5 PO.
      destruct PO as (u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & -> & FRM5 & MI5 & MU5 & WM5 & HEQ5 & ED5).
      cbn [snd] in MI5, ED5. rewrite end_line_firstn in ED5.
      apply evt_done. cbn [fst snd]. apply implMD_ret. apply evt_done. cbn [fst snd].
      destruct MI5 as [c5 MIc5].
      assert (DINV5 : dinv d5) by (rewrite ED5; apply dinv_note; [exact DINV3| rewrite <- ED5; destruct MIc5 as (? & ? & ? & ? & ? & X & ?); exact X]).
      assert (MF5 : mf 1 d d5) by (rewrite ED5; apply (mf_note 0); [exact MF3| lia| pose proof (end_line_len kfb false); lia]).
      pose proof (mf_arm_frame 1 d d5 MF5 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia)) as AF5.
      destruct MIc3 as (LA3 & LBL3 & errv3 & V3 & REL3' & WF3' & BAND3 & CH3 & SC3 & HP3 & _).
      assert (PSCR5 : pscratch F m5).
      { eapply pscratch_frame; [| exact MU5| exact WM5|].
        - eapply pscratch_frame; [exact PSCR| exact MUW| exact WMW|]. exact PSF_WH.
        - exact PSF_NOTE. }
      assert (PR5 : presP F (winArmP F) m m5).
      { eapply presP_trans.
        - eapply (presP_arm_fp F st (LA ++ LBL)); [exact HP| exact AOK| exact MUW| exact WMW|]. exact PRF_WH.
        - eapply (presP_arm_of_note F st (LA3 ++ LBL3)); [exact HP3| exact AOK| exact MU5| exact WM5]. }
      (* the accounting: DSL_SKIP *)
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      replace (ret_pc (Z_to_bv 64 UA25_RET_NOTE0)) with (Z_to_bv 64 UA25_RET_NOTE0) by (apply bv_eq; vm_compute; reflexivity).
      eapply ua25_tail2.
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 25%N d d5 m m5 st5 c5 DSL_SKIP).
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MIc5 (conj PSCR5 (conj PR5 (conj DINV5 (conj AF5 FRM5))))))))))); unfold DSL_SKIP; lia.
    - (* ===== found: dsl_hclear + the destructor, the dropped = 1 note, DSL_OK ===== *)
      intros m2 slot y12 y13 y14 SOME V2 PB2 MU2 WM2 MI2. apply evt_done.
      rewrite EU8 in SOME. change (mv_h c2) with (mv_h c) in SOME. rewrite <- EKD in SOME. rewrite SOME. cbv beta iota.
      rewrite EUP in V2. fold c3 in V2. fold d3.
      destruct (REFR m2 V2 MU2 WM2 MI2) as (MUW & WMW & BAND2 & ST2 & MIc3).
      pose proof (mscan_range _ _ _ _ _ _ SOME) as [SR SK].
      destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd pp] nn]|] eqn:NTH; [| exfalso; apply nth_error_None in NTH; lia].
      pose proof (hs_rel_nth_error hp _ _ _ _ _ _ HSR NTH) as (HK & HPP & PPR & HNN).
      rewrite (nth_error_nth _ _ hzero NTH) in SK. unfold hkd in SK. cbn [fst snd] in SK.
      set (eD := nth (Z.to_nat slot) (d_h d) h_empty) in *.
      assert (EeD : nthN (Z.to_N slot) (d_h d) h_empty = eD) by (rewrite nthN_nth, Z_nat_N by lia; reflexivity).
      assert (IN : In eD (d_h d)) by (subst eD; apply nth_In; lia).
      pose proof (LR_KINDS m d (pws c) LA LBL eD LR IN) as (KDF & KIF & K0F & _).
      assert (SLN : N.to_nat (Z.to_N slot) = Z.to_nat slot) by lia.
      pose proof (u8_pre_next _ _ _ PRE1) as PRE2. rewrite EUP in PRE2. fold c3 in PRE2.
      pose proof PRE2 as (WFC3 & AL3 & VP3 & VB3 & _).
      destruct MIc3 as (LA3 & LBL3 & errv3 & V3 & REL3' & WF3' & BAND3 & CH3 & SC3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                        & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      assert (PSCR2 : pscratch F m2) by (eapply pscratch_frame; [exact PSCR| exact MUW| exact WMW| exact PSF_WH]).
      assert (PR2 : presP F (winArmP F) m m2) by (eapply (presP_arm_fp F st (LA ++ LBL)); [exact HP| exact AOK| exact MUW| exact WMW| exact PRF_WH]).
      (* the model: dsl_hclear slot = clear the slot, then the destructor by payload *)
      apply implMD_bind_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at. apply implMD_pure_bind. cbn [fst snd].
      replace (nthN (Z.to_N slot) (d_h d3) h_empty) with eD by (subst d3; dvcbn; exact (eq_sym EeD)).
      rewrite <- HK, SK. replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      apply implMD_modify_bind.
      change (sd_h d3 (set_nthN (Z.to_N slot) (d_h d3) h_empty)) with (hclr (Z.to_N slot) d3).
      (* ---- the two destructor exits, generically ---- *)
      lazymatch goal with |- implM _ _ _ ?Kp _ =>
      assert (KC : forall (o : DslZlib.zobj) (entry : Z) (act : MD PState bptr DslZlib.zt DslZlib.zobj unit) (m3 : mem) (z11 z12 z13 : word),
        h_p eD = Some o ->
        kill_stmtP librep hp entry act pp F (Z.to_N slot) d3 ->
        VAT psegs m3 (ac_sp F + P_V_OFF) (set_h c3 (firstn (Z.to_nat slot) (mv_h c3) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h c3))) ->
        munch [(ac_sp F + P_V_OFF + VH_OFF + 24 * slot, ac_sp F + P_V_OFF + VH_OFF + 24 * slot + 24)] m2 m3 -> wmono psegs m2 m3 -> mem_inv psegs m3 ->
        implM psegs (act (hclr (Z.to_N slot) d3)) st Kp
          (MS (mkR (Z_to_bv 64 UA25_RET_HCLEAR) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (b0 mod 2)) (Z_to_bv 64 (4 - b0 mod 2))
                   (Z_to_bv 64 pp) z11 z12 z13 y14 a5 a6 a7 s2 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 25)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                   (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 (Z_to_bv 64 1) t3 t4 t5 t6)
              FR (Z_to_bv 64 entry) fc None m3 (seg_rom psegs)))
      end.
      { intros o entry act m3 w11 w12 w13 EP KST VX MU3 WM3 MI3.
        unfold VH_OFF in MU3. set (hA := ac_sp F + P_V_OFF + 192 + 24 * slot) in MU3.
        assert (HAR : ac_sp F + 696 <= hA /\ hA + 24 <= ac_sp F + 1080) by (subst hA; unfold P_V_OFF; lia).
        set (cX := set_h c3 (firstn (Z.to_nat slot) (mv_h c3) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h c3))) in VX.
        assert (ST4 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU3| exact WM3| cbn; lia]).
        assert (HC3 : mv_h c3 = mv_h c) by reflexivity.
        assert (RELX : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slot) d3) cX).
        { subst cX. unfold hclr. pose proof REL3 as RR. unfold vm_rel in RR |- *. cbn [mv_h set_h d_h sd_h] in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption.
          rewrite set_nthN_set_nth, SLN. apply (hs_rel_clearL hp LR_HP_NONE); [assumption| rewrite HC3, <- HL; lia]. }
        assert (PWX : pws cX = set_nthN (Z.to_N slot) (pws c3) 0) by (subst cX; rewrite set_nthN_set_nth, SLN; apply pws_hclear; rewrite HC3, <- HL; lia).
        assert (BAND4 : PCONSTS_any F m3).
        { eapply pconsts_any_frame; [exact BAND3| exact MU3| exact WM3|]. constructor; [right; cbn [fst]; lia| constructor]. }
        assert (PPE : nthN (Z.to_N slot) (pws c3) 0 = pp) by (apply (pws_nthN c3 slot kd pp nn); [lia| rewrite HC3; exact NTH]).
        (* the destructor's PRE *)
        assert (MK : MemInvPKc librep hp F (Z.to_N slot) pp d3 st m3 cX LA3 LBL3).
        { rewrite <- PPE.
          eapply (minvK_reframeL librep hp LR_FRAME F d3 (Z.to_N slot) st m2 m3 _ c3 cX LA3 LBL3 errv3);
            try first [exact V3| exact REL3'| exact WF3'| exact CH3| exact SC3| exact HP3| exact LR3| exact AEF3| exact SO3| exact PAY3| exact CFG3| exact IB13| exact IB23| exact IB33
                      | exact ERR3| exact UP3| exact UR3| exact AUX3| exact BAND4| exact AOK| exact MU3| exact WM3| exact MI3| exact ST4| exact VX
                      | exact RELX| exact PWX].
          all: try (eapply arena_chain_blocks_of; exact CH3).
          all: try (subst cX c3 c2; reflexivity).
          all: try (rewrite HC3, <- HL; lia).
          all: try (unfold wbelow; constructor; [cbn [fst snd]; unfold P_V_OFF, P_LOCALS_OFF in *; lia| constructor]).
          all: subst d3; dvcbn; unfold zlength in *; lia. }
        (* the destructor *)
        unfold kill_stmtP in KST.
        eapply implMD_mono.
        { eapply (KST st); [exact AOK| exact MK| exact DINV3| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact S4
                           | reflexivity| reflexivity| vm_compute; reflexivity| reflexivity| exact FRM]. }
        cbv beta. intros [[] dk] st4 ms4 PO. unfold kill_postP in PO. cbn [snd] in PO.
        destruct PO as (u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & -> & FRM4 & MIc4 & PR4 & PA4 & STK4 & DINV4 & KF4).
        replace (ret_pc (Z_to_bv 64 UA25_RET_HCLEAR)) with (Z_to_bv 64 UA25_RET_HCLEAR) by (apply bv_eq; vm_compute; reflexivity).
        (* the destructor's frame, by the built DU PA_model's lemmas (     no record-sized kernel conversion here) *)
        pose proof (PA_model.mf_pcfe _ _ _ MF3) as PC3.
        pose proof (PA_model.sd_h_mf d3 (set_nthN (Z.to_N slot) (d_h d3) h_empty) PC3) as MFH.
        pose proof (PA_model.kill_frame_mf _ _ (proj1 KF4) (PA_model.mf_pcfe _ _ _ MFH)) as MFK.
        assert (MF4 : mf 0 d dk) by exact (mf_trans 0 0 d d3 dk MF3 (mf_trans 0 0 d3 _ dk MFH MFK ltac:(lia) ltac:(lia)) ltac:(lia) ltac:(lia)).
        pose proof (PA_model.kill_frame_pcfe _ _ (proj1 KF4)) as (_ & _ & KOB & _).
        assert (OB4 : d_out_bytes dk + 239 < 2^63).
        { rewrite KOB. unfold hclr. rewrite (proj2 (proj2 (PA_model.sd_h_pcfe d3 _))). change (d_out_bytes d3) with (d_out_bytes d). lia. }
        assert (PSCR4 : pscratch F m4).
        { eapply pscratch_presP_none; [| exact PR4]. eapply pscratch_frame; [exact PSCR2| exact MU3| exact WM3|].
          constructor; [right; right; right; left; cbn [fst snd]; unfold P_V_OFF, P_LOCALS_OFF; lia| constructor]. }
        assert (PR14 : presP F (winArmP F) m m4).
        { eapply presP_trans; [exact PR2|]. eapply presP_trans.
          - eapply (presP_arm_fp F st (LA3 ++ LBL3)); [exact HP3| exact AOK| exact MU3| exact WM3|].
            constructor; [right; left; cbn [fst snd]; unfold P_V_OFF, P_LOCALS_OFF; lia| constructor].
          - eapply P_fr_lib.presP_mono; [| exact PR4]. intros a' X; exact (False_ind _ X). }
        (* ret true ; the note with dropped = 1 *)
        cbv beta. cbn [fst snd]. apply implMD_ret. apply evt_done. cbv beta. cbn [fst snd].
        apply implM_prefix. eapply (ua25_found_note _ (ac_sp F) (b0 mod 2) m4 FR4 fc4); [unfold P_TR_FRAME in *; lia| unfold P_TR_FRAME in *; lia| |].
        { pose proof (Z.mod_pos_bound b0 2 ltac:(lia)). lia. }
        apply evt_done.
        unfold znote, DslPrimD.dsl_note.
        apply implMD_bind_cps.
        eapply implM_post_evt.
        { eapply (anote_siteL_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM TW true F dk st4 m4 ZF_end_kind (end_line kfb true)
                    [PA_s (if kfb then s"def" else s"inf"); PA_i 1] UA25_FMT []);
            [ exact AOK | exists cX; exact MIc4 | vm_compute; reflexivity | | | vm_compute; reflexivity | pose proof (end_line_len kfb true); lia | apply end_line_bytes
            | cbn [u64s map app]; apply bytes_at_nil; lia | unfold zlength; cbn; lia | exact OB4 | exact FRM4 ].
          - cbn [args_static_r2 arg_static_r2 app]. unfold ua25_str, UA25_STR_INF, UA25_STR_DEF. rewrite <- EKF.
            destruct kfb; cbn [Z.b2z Z.eqb]; rewrite !unsigned_lit by lia; (split; [vm_compute; reflexivity|]); (split; [split; [lia| reflexivity]| exact I]).
          - unfold end_line, nl. apply zline_end; [destruct kfb; unfold zlength; cbn [length DslBytes.s]; lia| lia]. }
        cbv beta. intros [[] d5] st5 ms5 PO.
        destruct PO as (o0 & o1 & o2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & o3 & o4 & o5 & o6 & FR5 & fc5 & m5 & -> & FRM5 & MI5 & MU5 & WM5 & HEQ5 & ED5).
        cbn [snd] in MI5, ED5. rewrite end_line_firstn in ED5.
        apply evt_done. cbn [fst snd]. apply implMD_ret. apply evt_done. cbn [fst snd].
        destruct MI5 as [c5 MIc5].
        assert (DINV5 : dinv d5) by (rewrite ED5; apply dinv_note; [exact DINV4| rewrite <- ED5; destruct MIc5 as (? & ? & ? & ? & ? & X & ?); exact X]).
        assert (MF5 : mf 1 d d5) by (rewrite ED5; apply (mf_note 0); [exact MF4| lia| pose proof (end_line_len kfb true); lia]).
        pose proof (mf_arm_frame 1 d d5 MF5 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia)) as AF5.
        destruct MIc4 as (LA4 & LBL4 & errv4 & _ & _ & _ & _ & _ & _ & HP4 & _).
        assert (PSCR5 : pscratch F m5) by (eapply pscratch_frame; [exact PSCR4| exact MU5| exact WM5| exact PSF_NOTE]).
        assert (PR5 : presP F (winArmP F) m m5).
        { eapply presP_trans; [exact PR14|]. eapply (presP_arm_of_note F st4 (LA4 ++ LBL4)); [exact HP4| exact AOK| exact MU5| exact WM5]. }
        (* the accounting: DSL_OK *)
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        replace (ret_pc (Z_to_bv 64 UA25_RET_NOTE1)) with (Z_to_bv 64 UA25_RET_NOTE1) by (apply bv_eq; vm_compute; reflexivity).
        eapply ua25_tail0.
        eapply (acct_post_generic_r2 LR_FRAME LR_VM F 25%N d d5 m m5 st5 c5 DSL_OK).
        refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MIc5 (conj PSCR5 (conj PR5 (conj DINV5 (conj AF5 FRM5))))))))))); unfold DSL_OK; lia. }
      (* dsl_hclear's segment with its four exits *)
      apply implM_prefix.
      assert (NTH3 : nth_error (mv_h c3) (Z.to_nat slot) = Some (kd, pp, nn)) by exact NTH.
      eapply (P_dsl_hclear_seg_r2 _ (ac_sp F + P_V_OFF) slot c3 kd pp nn m2 FR fc); [exact V2| exact WFC3| exact AL3| exact VP3| exact VB3| exact MI2| exact SR| exact NTH3| | | |].
      + (* exit 1: an empty slot: not here, the scan matched kind <> 0 *)
        intros EK0. exfalso. clear - EK0 SK KR EKD. lia.
      + (* exit 2: a kind without destructor: not here *)
        intros _ N3 N4. exfalso. clear - N3 N4 SK EKD KFR EKF. rewrite SK, EKD in N3, N4. lia.
      + (* exit 3: the victim is a deflate stream *)
        intros EK m3 w11 w12 w13 VX MU3 WM3 MI3. apply evt_done.
        assert (EK3 : h_kind eD = K_DEF) by (rewrite <- HK, EK; reflexivity).
        destruct (proj1 KDF EK3) as (z & ds & EP). rewrite EP. cbn [z_killD].
        eapply (KC (ZO_def z ds) _ (zkillD_defP z ds) m3); [exact EP| | exact VX| exact MU3| exact WM3| exact MI3].
        unfold P_HCLR_DEFLATE_END_r2. apply KILL_DEF. subst d3. dvcbn. rewrite EeD. exact EP.
      + (* exit 4: the victim is an inflate stream *)
        intros EK m3 w11 w12 w13 VX MU3 WM3 MI3. apply evt_done.
        assert (EK4 : h_kind eD = K_INF) by (rewrite <- HK, EK; reflexivity).
        destruct (proj1 KIF EK4) as (z & ist & EP). rewrite EP. cbn [z_killD].
        eapply (KC (ZO_inf z ist) _ (zkillD_infP z ist) m3); [exact EP| | exact VX| exact MU3| exact WM3| exact MI3].
        unfold P_HCLR_INFLATE_END_r2. apply KILL_INF. subst d3. dvcbn. rewrite EeD. exact EP.
  Qed.

  (** the x form (the libc exit cells are not used) and the xB form by the shared budget lift (RULING    , sites/du/ArmBud_r2) *)
  Theorem end_U_x : arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp 25%N.
  Proof. apply arm_stmtPx_of. exact end_U. Qed.

  (** THE SEGMENT: D17b/DU/Tr2/Seg/U_A25.U_A25_stmt *)
  Theorem U_A25_proof : U_A25.U_A25_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof. unfold U_A25.U_A25_stmt. exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 25%N end_U_x BK25 BKK25). Qed.
End Arm25U.
