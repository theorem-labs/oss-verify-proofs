(*                      P_A25_proof.v, target_run segment P_A25 = ARM 25 (end) on the frozen r2 build          (PLAIN pin
                       , lps         ). Statement:                 (P_A25_stmt = Tr2/ArmStmtP.arm_stmtPxB 25), not edited.
   ROUTE: the 11-15 proof D17b/DP/Sp/P_tr_N.v (the walk) + P_end.v (end_P) + P_endO.v, read from the plain-tactic sources in
   w2; the same steps at the r2 offsets, frame (Tr2/PSpFrame: V at SPF+520, op spill slot @264, prime @272) and registers.
   PART 1: the arm's OWN machine walk (symbol plus offset only), r2 code:
     entry target_run+0x8d0: inlined dsl_flag (+0x8d0..+0x8f0 / +0x15cc), start byte (+0x15d0..+0x15fc), kind = 4 - kf,
     the          scan (+0x1610..+0x1634, base s4 = SPF+712: the 11-15 base was s5 = SPF+728);
     not found: k spilled to SPF+264, string by kf, dsl_note (+0x246c, ra target_run+0x2470);
     found: dsl_hclear (+0x1650, ra target_run+0x1654), then dsl_note (+0x1f6c, ra target_run+0x1f70).
     From the note returns (+0x2470, +0x1f70) on, the code is the shared accounting tail (      's sites, R3.5).
   The small pure definitions the 11-15 walk took from P_u16_u64 / P_mut_lib / P_tr_M (obyte, mscan, flag_b, mode_b,
   mode_vmc, ...) were image-dependent modules (11-15 frame) when this was written, so they are restated here (R8,    ),
   text identical, same names.
   PART 2: end_P (11-15 P_end.v l.149) over the r2 sites, then P_A25_proof_lemma : P_A25_stmt by the     budget lift.
   Section Hypotheses (R1 /     / R3 /     /     /    ): LR_FRAME, LR_VM, LR_KINDS, LR_HP_NONE (11-15 P_end.v l.99-108, the
   arm_machP field texts), TW (l.109), KILL_DEF : KILL_DEF_r2_stmt (l.111), KILL_INF : KILL_INF_r2_stmt (l.113),
   Z25 : zstepD 25 = ZArmsGen.op_end .. (l.116; op END unchanged in         , dsl.c l.1491-1498), BK25, BKK25 (   ),
   anote_siteL_r2 (P_arm_lib.v l.272), P_dsl_hclear_seg_r2 (P_hclear.v l.44), acct_from_tailK_r2 (P_end.v l.125 /
   P_infO_lib), tail_rc0_s3_r2 (P_tr_N.v tr_N5 + P_tails tail_rc0), og_t26c0_r2 + tail_rc2_r2 (P_tr_N.v tr_N2x + P_tails
   tail_rc2). Library:       Tr2/Sp/P_fr_core (         /       ), Tr2/Pf/P_fr_lib, ArmD A12D / A26D.
        the two branches and the destructor continuation are split into abstracted pieces (no sentence over 2 s). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D A12D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_fr_core.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 anote_siteL_r2 acct_tailK_r2 KILL_DEF_r2 KILL_INF_r2 P_dsl_hclear_seg_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_A25.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ====================================================================== *)
(** ** local copies of the 11-15 pure pieces (text identical; sources named) *)
(* ====================================================================== *)
(** P_u16_u64.v l.23 *)
Definition obyte (fe : Z) (payload : list byte) (pc : Z) : Z * Z :=
  if pc <? fe then (zbyte_at payload pc, pc + 1) else (0, pc).
(** P_u16_u64.v l.38 *)
Lemma obyte_range : forall fe payload pc, pc <= fe ->
  0 <= fst (obyte fe payload pc) < 256 /\ pc <= snd (obyte fe payload pc) <= fe.
Proof.
  intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.
(** P_mut_lib.v l.44-63 *)
Definition hkd (e : Z * Z * Z) : Z := fst (fst e).
Fixpoint mscan (k : nat) (i start kind : Z) (hs : list (Z * Z * Z)) : option Z :=
  match k with
  | O => None
  | S k' => let slot := (start + i) mod 16 in
            if hkd (nth (Z.to_nat slot) hs hzero) =? kind then Some slot else mscan k' (i + 1) start kind hs
  end.
Lemma mscan_range : forall k i start kind hs slot, mscan k i start kind hs = Some slot -> 0 <= slot < 16 /\ hkd (nth (Z.to_nat slot) hs hzero) = kind.
Proof.
  induction k as [|k IH]; intros i start kind hs slot H; cbn [mscan] in H; [discriminate|].
  destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((start + i) mod 16)) hs hzero)) kind) as [E|NE].
  - injection H as <-. split; [apply Z.mod_pos_bound; lia| exact E].
  - eapply IH. exact H.
Qed.
(** P_mut_lib.v l.66-70 *)
Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma land15_mod : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x Hx. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.
(** P_tr_M.v l.54-61, 85-88 *)
Definition flag_vmc (v : vmc) (payload : list byte) : vmc :=
  let '(b, pc1) := obyte (mv_frame_end v) payload (mv_pc v) in set_bits (set_pc v pc1) (b / 2) 7.
Definition flag_b (v : vmc) (payload : list byte) : Z := fst (obyte (mv_frame_end v) payload (mv_pc v)).
Definition mode_b (v : vmc) (payload : list byte) : Z := fst (obyte (mv_frame_end v) payload (mv_pc (flag_vmc v payload))).
Definition mode_vmc (v : vmc) (payload : list byte) : vmc :=
  set_pc (flag_vmc v payload) (snd (obyte (mv_frame_end v) payload (mv_pc (flag_vmc v payload)))).
Lemma set_bits_wf : forall v b nb, vmc_wf v -> 0 <= b < 2^32 -> 0 <= nb < 2^32 -> vmc_wf (set_bits v b nb).
Proof. intros v b nb WF HB HN. destruct WF; split; cbn; try assumption. Qed.
Lemma set_pc_wf : forall v x, vmc_wf v -> 0 <= x < 2^64 -> vmc_wf (set_pc v x).
Proof. intros v x WF HX. destruct WF; split; cbn; try assumption. Qed.

(* ====================================================================== *)
(** ** r2 cut points and literals of arm 25 (symbol plus offset; rodata by the r2 AddrP names, mapped by content) *)
(* ====================================================================== *)
Definition P25_LOOP : Z := (addr! (AddrP.f_target_run + 0x1610)).        (** the scan's       *)
Definition P25_NOTFOUND : Z := (addr! (AddrP.f_target_run + 0x1638)).    Definition P25_FOUND : Z := (addr! (AddrP.f_target_run + 0x164c)).
Definition P25_RET_HCLEAR : Z := (addr! (AddrP.f_target_run + 0x1654)).  (** ra of [jal dsl_hclear] *)
Definition P25_RET_NOTE1 : Z := (addr! (AddrP.f_target_run + 0x1f70)).   (** ra of the dropped = 1 [jal dsl_note] *)
Definition P25_RET_NOTE0 : Z := (addr! (AddrP.f_target_run + 0x2470)).   (** ra of the dropped = 0 [jal dsl_note] *)
Definition P25_TAIL_RC0 : Z := (addr! (AddrP.f_target_run + 0x3af8)).    (** P_H1_ACCT's rc = 0 entry (n_ok++) *)
Definition P25_TAIL_RC2 : Z := (addr! (AddrP.f_target_run + 0x3b08)).    (** P_H1_ACCT's rc = 2 entry (n_skip++) *)
Definition P25_DSL_NOTE : Z := AddrP.f_dsl_note.
Definition P25_FMT_END : Z := AddrP.a_target_run_44.   (** "end kind=%s dropped=%d\n" *)
Definition P25_STR_DEF : Z := AddrP.a_target_run_26.   (** "def" (the 11-15 table had it as a_target_run_25) *)
Definition P25_STR_INF : Z := AddrP.a_fmt_fp_4.        (** "inf" *)
Definition str25 (kf : Z) : Z := if kf =? 0 then P25_STR_INF else P25_STR_DEF.

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P25_LOOP, P25_NOTFOUND, P25_FOUND, P25_RET_HCLEAR, P25_RET_NOTE1, P25_RET_NOTE0,
                         P25_TAIL_RC0, P25_TAIL_RC2, P25_DSL_NOTE, P25_FMT_END, P25_STR_DEF, P25_STR_INF, P_DSL_HCLEAR, P_VH_OFF, P_VH_END in *.

(* ====================================================================== *)
(** ** the inlined scan target_run+0x1610..+0x1634: a0 = start + i (unreduced), a2 = kind, a3 = 16 - i, s4 = &V.h[0] *)
(* ====================================================================== *)
Lemma tr25_loop : forall (k : nat) (Q : machine_state -> Prop) (SPF cfg cfg_len b i kind : Z) (hs : list (Z * Z * Z))
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 ->
  rw_cells psegs m (SPF + 712) (hcells hs) -> length hs = 16%nat -> Forall h_wf hs ->
  0 <= b < 256 -> 0 <= i -> i + Z.of_nat k = 16 -> (0 < k)%nat -> 0 <= kind < 2^31 ->
  (* not found: falls through to target_run+0x1638 *)
  (mscan k i b kind hs = None -> forall (y10 y11 y14 y15 : word),
     evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 y10 y11 (Z_to_bv 64 kind) (Z_to_bv 64 0) y14 y15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P25_NOTFOUND) fc None m (seg_rom psegs))) ->
  (* found: at target_run+0x164c with a1 = slot *)
  (forall (slot : Z) (y10 y13 y14 y15 : word), mscan k i b kind hs = Some slot ->
     evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 slot) (Z_to_bv 64 kind) y13 y14 y15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P25_FOUND) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (b + i)) x11 (Z_to_bv 64 kind) (Z_to_bv 64 (Z.of_nat k)) x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P25_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros until x31; intros SP0 SPB RW HL HWF BR I0 IK KP KI KN KF; [lia|].
  unf. unfold plregs in *.
  set (slot := (b + i) mod 16).
  assert (SR : 0 <= slot < 16) by (subst slot; apply Z.mod_pos_bound; lia).
  destruct (nth_error_split hs (Z.to_nat slot) (nth (Z.to_nat slot) hs hzero) ltac:(apply nth_error_nth'; lia)) as (pre & post & EHS & LPRE).
  assert (KEEP : True /\ rw_cells psegs m (SPF + 712) (hcells hs)) by (split; [exact I| exact RW]).
  rewrite EHS in RW. apply (proj1 (hcells_split3 psegs m (SPF + 712) pre _ post)) in RW. destruct RW as (_ & VE & _).
  rewrite LPRE, Z2Nat.id in VE by lia.
  destruct (nth (Z.to_nat slot) hs hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
  assert (EWF : 0 <= kd < 2^31 /\ 0 <= p < 2^64 /\ 0 <= n < 2^64).
  { pose proof (proj1 (Forall_forall _ _) HWF (kd, p, n) ltac:(rewrite <- EE; apply nth_In; lia)) as W. cbn in W. unfold zi31, zu64 in W. exact W. }
  (* and slot ; sll 3 ; sll 5 ; sub ; add s4 ; lw kind *)
  zstep. rewrite land15_mod by lia. fold slot.
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (SPF + 712 + ?e)] =>
    replace (SPF + 712 + e) with (SPF + 712 + 24 * slot) by (rewrite !Z.shiftl_mul_pow2 by lia; rewrite ?land_ones64'; rewrite ?(Z.mod_small (slot * 2 ^ 3)), ?(Z.mod_small (slot * 2 ^ 5)) by lia; lia) end.
  remember (SPF + 712 + 24 * slot) as eA eqn:EeA.
  zstep. rewrite (sx32_small kd) by lia.
  (* beq kd,kind -> found *)
  zstep. destruct (Z.eq_dec kd kind) as [EQ|NE].
  - br_t Br. clear Br. subst kd.
    eapply (KF slot). cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite Z.eqb_refl. reflexivity.
  - br_f Br. clear Br. destruct KEEP as [_ RW]. clear VE.
    (* addw k-1 ; add a0+1 ; bnez k' *)
    zstep. rewrite (swrap32_id (Z.of_nat (S k) - 1)) by lia. zstep. zstep.
    destruct k as [|k'].
    + (* last        not found, fall through *)
      br_f Br. clear Br.
      replace (Z_to_bv 64 (Z.of_nat 1 - 1) : word) with (Z_to_bv 64 0 : word) by reflexivity.
      eapply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). reflexivity.
    + br_t Br. clear Br.
      replace (Z.of_nat (S (S k')) - 1) with (Z.of_nat (S k')) by lia. replace (b + i + 1) with (b + (i + 1)) by lia.
      eapply (IH Q SPF cfg cfg_len b (i + 1) kind hs m F fc); try first [exact RW| exact HL| exact HWF| lia].
      * intros NF y10 y11 y14 y15. apply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact NF.
      * intros slot' y10 y13 y14 y15 FD. apply KF. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact FD.
Qed.

(* ====================================================================== *)
(** ** N1: target_run+0x8d0 -> flag ; start byte ; kind ; the scan -> the dropped = 0 note's arguments | dsl_hclear's entry
       (11-15 P_tr_N.tr_N1, r2 offsets: V at SPF+520, the op spill word at SPF+264) *)
(* ====================================================================== *)
Lemma tr25_N1 : forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (payload : list byte) (kw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  rw_cells psegs m (SPF + 264) [C8 kw] ->
  let kf := flag_b v payload mod 2 in let kind := 4 - kf in let b := mode_b v payload in
  let v2 := mode_vmc v payload in
  let W := [(SPF + 536, SPF + 544); (SPF + 1096, SPF + 1104); (SPF + 264, SPF + 272)] in
  (* exit A: no live handle of the kind: k saved, at dsl_note with (V, fmt, kind string, 0), ra = target_run+0x2470 *)
  (forall (m' : word -> option byte) (y14 y15 : word),
     mscan 16 0 b kind (mv_h v) = None ->
     VAT psegs m' (SPF + 520) v2 -> rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 25)] ->
     munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfg_len (Z_to_bv 64 P25_RET_NOTE0) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P25_FMT_END)
                             (Z_to_bv 64 (str25 kf)) (Z_to_bv 64 0) y14 y15 x16 x17 x18 (Z_to_bv 64 25) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P25_DSL_NOTE) fc None m' (seg_rom psegs))) ->
  (* exit B: a handle of the kind at [slot]: at dsl_hclear's entry with a0 = V, a1 = slot, ra = target_run+0x1654 *)
  (forall (m' : word -> option byte) (slot : Z) (y13 y14 y15 : word),
     mscan 16 0 b kind (mv_h v) = Some slot ->
     VAT psegs m' (SPF + 520) v2 -> rw_cells psegs m' (SPF + 264) [C8 kw] ->
     munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfg_len (Z_to_bv 64 P25_RET_HCLEAR) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 slot)
                             (Z_to_bv 64 kind) y13 y14 y15 x16 x17 x18 (Z_to_bv 64 25) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_DSL_HCLEAR) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 25) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (P_ARM_ENTRY 25)) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL KS. cbv zeta. intros KA KB. unf.
  change (P_ARM_ENTRY 25) with (addr! (AddrP.f_target_run + 0x8d0)).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HL.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HL.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SPF + 536, SPF + 544); (SPF + 1096, SPF + 1104); (SPF + 264, SPF + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold plregs in *. vat_open V.
  (* ld pc ; ld fe ; bgeu pc,fe *)
  zstep. zstep. zstep.
  assert (J1 : forall m1 (y12 : word),
    let '(b0, pc1) := obyte (mv_frame_end v) payload (mv_pc v) in
    VAT psegs m1 (SPF + 520) (set_pc v pc1) -> rw_cells psegs m1 (SPF + 264) [C8 kw] -> u8ro psegs m1 (mv_prog v) payload ->
    munch [(SPF + 536, SPF + 544); (SPF + 1096, SPF + 1104); (SPF + 264, SPF + 272)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 b0) x9 (Z_to_bv 64 pc1) (Z_to_bv 64 (mv_frame_end v)) y12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 25)
                          (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                          (Z_to_bv 64 cfg_len) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x15d0))) fc None m1 (seg_rom psegs))).
  2:{ unfold obyte in J1. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
      - br_f Br. clear Br. (* ld prog ; add ; add ; sd pc ; lbu ; j *)
        zstep. zstep. zstep. zstep.
        destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
        pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
        zstep. cbn beta. rewrite <- ZB. zstep.
        eapply J1; [unfold set_pc; vat_close; exact V| exact KS| exact PB| exact MU| exact WM| exact MI].
      - br_t Br. clear Br. (* li s0,0 *) zstep.
        eapply J1; [| exact KS| exact PB| exact MU| exact WM| exact MI].
        replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V. }
  clear V MU WM MI PB KS. intros m1 y12.
  pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) PCFE) as [B0R P1R].
  destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [b0 pc1] eqn:OB1. cbn [fst snd] in B0R, P1R.
  intros V KS PB MU WM MI. unf. unfold PDSL_STATICS in *. vat_open V.
  (* li a2,7 ; srl ; sw bits ; sw nbits ; bgeu pc1,fe *)
  zstep. zstep. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. zstep. zstep.
  zstep.
  assert (J2 : forall m2 (y11 y12' : word),
    let '(b1, pc2) := obyte (mv_frame_end v) payload pc1 in
    VAT psegs m2 (SPF + 520) (set_pc (set_bits (set_pc v pc1) (b0 / 2) 7) pc2) -> rw_cells psegs m2 (SPF + 264) [C8 kw] -> u8ro psegs m2 (mv_prog v) payload ->
    munch [(SPF + 536, SPF + 544); (SPF + 1096, SPF + 1104); (SPF + 264, SPF + 272)] m m2 -> wmono psegs m m2 -> mem_inv psegs m2 ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 b0) x9 (Z_to_bv 64 b1) y11 y12' (Z_to_bv 64 (b0 / 2)) x14 x15 x16 x17 x18 (Z_to_bv 64 25)
                          (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                          (Z_to_bv 64 cfg_len) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1600))) fc None m2 (seg_rom psegs))).
  2:{ unfold obyte in J2. destruct (Z.ltb_spec pc1 (mv_frame_end v)) as [LT|GE].
      - br_f Br. clear Br. (* ld prog ; add ; sd pc ; add ; lbu ; j *)
        zstep. zstep. zstep. zstep.
        destruct (nth_error_in payload pc1 ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
        pose proof (u8ro_read psegs _ (mv_prog v) payload pc1 bb (wa (mv_prog v + pc1)) PB NB ltac:(lia) eq_refl) as RD.
        pose proof (zbyte_at_range payload pc1) as BR.
        zstep. cbn beta. rewrite <- ZB. zstep.
        eapply J2; [vat_close; exact V| exact KS| exact PB| exact MU| exact WM| exact MI].
      - br_t Br. clear Br. (* li a0,0 *) zstep.
        eapply J2; [| exact KS| exact PB| exact MU| exact WM| exact MI].
        vat_close. exact V. }
  clear V MU WM MI PB KS. intros m2 y11 y12'.
  pose proof (obyte_range (mv_frame_end v) payload pc1 ltac:(lia)) as [B1R P2R].
  destruct (obyte (mv_frame_end v) payload pc1) as [b1 pc2] eqn:OB2. cbn [fst snd] in B1R, P2R.
  intros V KS PB MU WM MI. unf.
  (* and s0,1 ; li a2,4 ; sub kind ; li a3,16 *)
  zstep.
  match goal with |- context [Z.land b0 1] =>
    replace (Z.land b0 1) with (b0 mod 2) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; reflexivity) end.
  pose proof (Z.mod_pos_bound b0 2 ltac:(lia)) as KFR.
  zstep. zstep. zstep.
  set (v2 := set_pc (set_bits (set_pc v pc1) (b0 / 2) 7) pc2) in *.
  assert (WF2 : vmc_wf v2) by (subst v2; apply set_pc_wf; [apply set_bits_wf; [apply set_pc_wf; [exact WF| lia]| lia| lia]| lia]).
  assert (EV2 : mode_vmc v payload = v2) by (unfold mode_vmc, flag_vmc; rewrite OB1; cbn [mv_pc set_bits set_pc]; vmcbn; rewrite OB2; reflexivity).
  assert (EFB : flag_b v payload = b0) by (unfold flag_b; rewrite OB1; reflexivity).
  assert (EMB : mode_b v payload = b1) by (unfold mode_b, flag_vmc; rewrite OB1; cbn [mv_pc set_bits set_pc]; vmcbn; rewrite OB2; reflexivity).
  rewrite EV2, EFB, EMB in KA, KB.
  (* the handle array out of V for the scan *)
  pose proof V as V0. apply (proj1 (VAT_hsplit psegs m2 (SPF + 520) v2 ltac:(subst v2; cbn; exact HL))) in V0. destruct V0 as (VLO & VH & VHI).
  replace (SPF + 520 + 192) with (SPF + 712) in VH by lia. replace (mv_h v2) with (mv_h v) in VH by (subst v2; reflexivity).
  replace (Z_to_bv 64 b1 : word) with (Z_to_bv 64 (b1 + 0) : word) by (f_equal; lia).
  replace (Z_to_bv 64 16 : word) with (Z_to_bv 64 (Z.of_nat 16) : word) by reflexivity.
  eapply (tr25_loop 16 _ SPF cfg cfg_len b1 0 (4 - b0 mod 2) (mv_h v) m2 F fc); try first [exact VH| exact HL| exact (wf_h v WF)| lia].
  - (* not found: sd s3,264 ; beqz kf ; the string ; fmt ; a0 = V ; a3 = 0 ; jal dsl_note *)
    intros NF y10 y11' y14 y15. unfold plregs. unf.
    vat_open V. zstep. zstep. destruct (Z.eq_dec (b0 mod 2) 0) as [K0|K1].
    + br_t Br. clear Br. (* target_run+0x2454: auipc ; add "inf" ; auipc ; add fmt ; add a0 ; li a3,0 ; jal *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold str25 in KA. rewrite K0 in *. cbn [Z.eqb] in KA.
      eapply KA; [exact NF| vat_close; exact V| exact KS| exact MU| exact WM| exact MI].
    + br_f Br. clear Br. (* auipc ; add "def" ; j target_run+0x245c ; auipc ; add fmt ; add a0 ; li a3,0 ; jal *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold str25 in KA. rewrite (proj2 (Z.eqb_neq (b0 mod 2) 0) K1) in KA.
      eapply KA; [exact NF| vat_close; exact V| exact KS| exact MU| exact WM| exact MI].
  - (* found: add a0 = V ; jal dsl_hclear *)
    intros slot y10 y13 y14 y15 FD. unfold plregs. unf.
    zstep. zstep.
    eapply (KB m2 slot); [exact FD| exact V| exact KS| exact MU| exact WM| exact MI].
Qed.

(* ====================================================================== *)
(** ** N4: back from dsl_hclear / the destructor (target_run+0x1654): the dropped = 1 note's arguments (11-15 tr_N4) *)
(* ====================================================================== *)
Lemma tr25_N4 : forall (Q : machine_state -> Prop) (SPF kf : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= kf < 2 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P25_RET_NOTE1) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P25_FMT_END) (Z_to_bv 64 (str25 kf)) (Z_to_bv 64 1)
                       x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P25_DSL_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P25_RET_HCLEAR) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros KFR K. unf. unfold str25, P25_STR_INF, P25_STR_DEF in K.
  zstep. destruct (Z.eq_dec kf 0) as [K0|K1].
  - br_t Br. clear Br. subst kf. cbn [Z.eqb] in K. (* auipc ; add "inf" ; auipc ; add a0 ; add fmt ; li a3,1 ; jal *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply K.
  - br_f Br. clear Br. rewrite (proj2 (Z.eqb_neq kf 0) K1) in K. (* auipc ; add "def" ; j ; auipc ; add a0 ; add fmt ; li a3,1 ; jal *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply K.
Qed.

(* ====================================================================== *)
(** ** PART 2: the arm contract (11-15 P_end.end_P + P_endO), over the r2 sites                                         *)
(* ====================================================================== *)
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** P_end.v l.56-75: the note's line (pure) *)
Lemma zline_end : forall (kind : list Z) (dropped : Z),
  zlength kind <= 16 -> -2^31 <= dropped < 2^31 ->
  renders ZF_end_kind [PA_s kind; PA_i dropped] (s"end kind=" ++ kind ++ s" dropped=" ++ sdecZ dropped ++ [10]).
Proof. intros. pose proof (zlength_nonneg' kind). pp_zline. Qed.

Definition end_line (kf dropped : bool) : list Z :=
  s"end kind=" ++ (if kf then s"def" else s"inf") ++ s" dropped=" ++ sdecZ (if dropped then 1 else 0) ++ nl.
Lemma end_line_len : forall kf dr, 1 <= zlength (end_line kf dr) <= 239.
Proof. intros kf dr. destruct kf, dr; unfold end_line; split; vm_compute; discriminate. Qed.   (* four closed lines *)
Lemma end_line_bytes : forall kf dr, Forall (fun ch => 0 <= ch < 256) (end_line kf dr).
Proof.
  intros kf dr. unfold end_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]| (destruct kf; apply bytes_ok_s)].
Qed.
Lemma end_line_firstn : forall kf dr, firstn 239 (end_line kf dr) = end_line kf dr.
Proof. intros kf dr. apply firstn_all2. pose proof (end_line_len kf dr). unfold zlength in *. lia. Qed.

(** P_end.v l.78 pscratch_of_parts, over the four r2 pscratch bands (the op spill word as one C8 cell) *)
Lemma pscratch_of_parts_r2 : forall F m (scr : list byte) (w : word) (hl loc : list byte),
  rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + 264) [C8 w] -> rw_cells psegs m (ac_sp F + 280) [CB 240 hl] ->
  rw_cells psegs m (ac_sp F + 1168) [CB 56 loc] -> pscratch F m.
Proof.
  intros F m scr w hl loc S1 K S3 S4. unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF.
  split; [exists scr; exact S1|]. split; [| split; [exists hl; exact S3| exists loc; exact S4]].
  exists (le8 w). eapply rw_cells_recast; [exact K| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite length_le8. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

(** small pure lemmas of the 11-15 kit (RULING    , same names, sources named) *)
(** P_arm_lib.v l.76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
(** PA_lib.v l.49 *)
Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
    (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.
(** P_vop_lib.v l.80 *)
Lemma sd_pc_sd_pc : forall (d : DS) a b, sd_pc (sd_pc d a) b = sd_pc d b.
Proof. intros d a b. destruct d; reflexivity. Qed.
(** P_fr_mut4.v l.117-129 (+ the three sd_pc twins the tactic names) *)
Lemma d_fe_sd_nbits : forall (d : DS) x, d_fe (sd_nbits d x) = d_fe d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_fe_sd_bits : forall (d : DS) x, d_fe (sd_bits d x) = d_fe d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_fe_sd_pc : forall (d : DS) x, d_fe (sd_pc d x) = d_fe d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_prog_sd_nbits : forall (d : DS) x, d_prog (sd_nbits d x) = d_prog d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_prog_sd_bits : forall (d : DS) x, d_prog (sd_bits d x) = d_prog d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_prog_sd_pc : forall (d : DS) x, d_prog (sd_pc d x) = d_prog d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_pc_sd_nbits : forall (d : DS) x, d_pc (sd_nbits d x) = d_pc d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_pc_sd_bits : forall (d : DS) x, d_pc (sd_bits d x) = d_pc d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_pc_sd_pc : forall (d : DS) x, d_pc (sd_pc d x) = x. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_h_sd_pc : forall (d : DS) x, d_h (sd_pc d x) = d_h d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_h_sd_nbits : forall (d : DS) x, d_h (sd_nbits d x) = d_h d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_h_sd_bits : forall (d : DS) x, d_h (sd_bits d x) = d_h d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_live_sd_pc : forall (d : DS) x, d_live (sd_pc d x) = d_live d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_live_sd_nbits : forall (d : DS) x, d_live (sd_nbits d x) = d_live d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_live_sd_bits : forall (d : DS) x, d_live (sd_bits d x) = d_live d. Proof. intros d x; destruct d; reflexivity. Qed.
(** P_fr_mut4.v l.130 *)
Ltac dproj := repeat progress (rewrite ?d_fe_sd_nbits, ?d_fe_sd_bits, ?d_fe_sd_pc, ?d_prog_sd_nbits, ?d_prog_sd_bits, ?d_prog_sd_pc, ?d_pc_sd_nbits, ?d_pc_sd_bits, ?d_pc_sd_pc,
                                     ?d_h_sd_nbits, ?d_h_sd_bits, ?d_h_sd_pc, ?d_live_sd_nbits, ?d_live_sd_bits, ?d_live_sd_pc, ?sd_pc_sd_pc).
(** P_fr_mut4.v l.166 *)
Lemma b2z_odd_mod2 : forall b, Z.b2z (Z.odd b) = b mod 2.
Proof. intros b. rewrite Zmod_odd. destruct (Z.odd b); reflexivity. Qed.
(** P_vop_lib.v l.71, over the image-free ArmD/A26D.u8D *)
Lemma u8D_fun : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  u8D d = (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof.
  intros d FB PC. unfold u8D, obyte.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|GT].
  - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd]. f_equal. destruct d; reflexivity.
  - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd]. rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.
(** P_mut_model.v l.60 flagD_fun, for the image-free ArmD/A12D.flagD at nbits = 0 (11-15 used a copy specialised to nbits = 0) *)
Lemma flagD_fun0 : forall (d : DS), d_nbits d = 0 -> Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  flagD d = (Z.odd (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))),
             sd_nbits (sd_bits (sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))) (Z.shiftr (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))) 1)) 7).
Proof.
  intros d NB FB PC. unfold flagD, flag_fill. rewrite NB. cbn [Z.eqb]. rewrite (u8D_fun d FB PC). cbn [fst snd].
  destruct d; reflexivity.
Qed.
(** P_mut_model.v l.55, over ArmD/A26D.choiceD *)
Lemma choiceD_fun : forall n (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  choiceD n d = ((if (n =? 0)%N then 0%N else (Z.to_N (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))) mod n)%N),
                 sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof. intros n d FB PC. unfold choiceD. rewrite (u8D_fun d FB PC). reflexivity. Qed.
(** P_fr_td.v l.236 *)
Lemma pws_nthN : forall c i kd p n, 0 <= i -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> nthN (Z.to_N i) (pws c) 0 = p.
Proof.
  intros c i kd p n Hi NTH. rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
  unfold pws. apply nth_error_nth. rewrite nth_error_map, NTH. reflexivity.
Qed.
(** P_fr_mut4.v l.134 m1_views, the three conjuncts end_P uses *)
Lemma m1_views3 : forall v payload,
  flag_b v payload = fst (obyte (mv_frame_end v) payload (mv_pc v))
  /\ mode_b v payload = fst (obyte (mv_frame_end v) payload (snd (obyte (mv_frame_end v) payload (mv_pc v))))
  /\ mode_vmc v payload = set_pc (set_bits (set_pc v (snd (obyte (mv_frame_end v) payload (mv_pc v)))) (fst (obyte (mv_frame_end v) payload (mv_pc v)) / 2) 7)
                              (snd (obyte (mv_frame_end v) payload (snd (obyte (mv_frame_end v) payload (mv_pc v))))).
Proof.
  intros v payload. unfold flag_b, mode_b, mode_vmc, flag_vmc. destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [b p]. cbn [fst snd].
  destruct v; cbn; repeat split; reflexivity.
Qed.
(** P_hclear.v l.30 hclear_list is inlined in the r2 site P_dsl_hclear_seg_r2: PA_model.v l.335-343 over the inlined form *)
Lemma map_hclear_inline : forall (hs : list (Z * Z * Z)) i, (i < length hs)%nat ->
  map (fun x : Z * Z * Z => snd (fst x)) (firstn i hs ++ hzero :: skipn (S i) hs) = set_nth i (map (fun x : Z * Z * Z => snd (fst x)) hs) 0.
Proof. induction hs as [|e hs IH]; intros [|i] Hi; cbn in Hi |- *; try lia; [reflexivity|]. f_equal. apply IH. lia. Qed.
Lemma pws_hclear_r2 : forall c i, (i < length (mv_h c))%nat ->
  pws (set_h c (firstn i (mv_h c) ++ hzero :: skipn (S i) (mv_h c))) = set_nth i (pws c) 0.
Proof. intros c i Hi. unfold pws. cbn [mv_h set_h]. apply map_hclear_inline. exact Hi. Qed.
(** PA_model.v l.93 vnote_d_same, P_fr_mut2.v l.459 mf_note, P_fr_mut3.v l.50 dinv_note: over       's vnote_d_r2 (the r2 site's
    text of PA_model.vnote_d) *)
Lemma vnote_d_r2_same : forall fold l (d : DS),
  d_arena (vnote_d_r2 fold l d) = d_arena d /\ d_h (vnote_d_r2 fold l d) = d_h d /\ d_t (vnote_d_r2 fold l d) = d_t d
  /\ d_blocks (vnote_d_r2 fold l d) = d_blocks d /\ d_prog (vnote_d_r2 fold l d) = d_prog d /\ d_cfg (vnote_d_r2 fold l d) = d_cfg d
  /\ d_sched32 (vnote_d_r2 fold l d) = d_sched32 d /\ d_alloc_n (vnote_d_r2 fold l d) = d_alloc_n d
  /\ d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d /\ d_live (vnote_d_r2 fold l d) = d_live d.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
Lemma mf_note_r2 : forall k (d d1 : DS) (fold : bool) l,
  mf k d d1 -> 0 <= k -> 0 <= zlength l <= 239 -> mf (k + 1) d (vnote_d_r2 fold l d1).
Proof.
  intros k d d1 fold l MF K0 LL.
  pose proof (vnote_d_r2_same fold l d1) as (EA & EH & ET & EB & EP & EC & ES & EN & EPC & EFE & EL).
  destruct MF as [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 [nw Q24] [na Q25] Q26].
  unfold vnote_d_r2 in *. destruct (d_terse d1) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d1 + zlength l))];
    constructor; dvcbn; rewrite ?TE; try assumption; try lia.
  all: first [ (exists na; exact Q25) | (exists nw; exact Q24) | (exists (l :: nw); rewrite Q24; reflexivity) ].
Qed.
(** the frame record through a slot clear and the destructor's block list (proved once, generically:     gate; end_P's 11-15 text
    rebuilt the 26 fields at the concrete state) *)
Lemma mf_blocks_hclr : forall k (d d' : DS) i X, mf k d d' -> mf k d (sd_blocks (hclr i d') X).
Proof. intros k d d' i X MF. destruct MF; unfold hclr; destruct d'; constructor; cbn in *; assumption. Qed.
Lemma dinv_note_r2 : forall (d : DS) b l, dinv d -> vm_wf (vnote_d_r2 b l d) -> dinv (vnote_d_r2 b l d).
Proof.
  intros d b l DI WF.
  pose proof (vnote_d_r2_same b l d) as (EA & EH & ET & EB & EP & EC & ES & EN & EPC & EFE & EL).
  destruct DI as [W L A H0 HB HID]. constructor; [exact WF| rewrite EL, EA; exact L| rewrite EA; exact A| rewrite EH; exact H0| rewrite EH; exact HB| rewrite EB, EN; exact HID].
Qed.

(** P_mut_model.v l.71-90 (Section Scan over hp), over the local [mscan] / [hkd] (P_mut_lib's text) *)
Section Scan.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Lemma hs_rel_kind : forall dh mh i, hs_rel hp dh mh -> (i < length dh)%nat -> hkd (nth i mh hzero) = h_kind (nth i dh h_empty).
  Proof.
    intros dh mh i R L. pose proof (hs_rel_nth hp dh mh i h_empty hzero R L) as HR.
    destruct (nth i mh hzero) as [[k p] n]. cbn in HR |- *. unfold hkd. cbn. destruct HR as (E & _). exact E.
  Qed.
  Lemma hscan_mscan : forall k i b kind dh mh,
    hs_rel hp dh mh -> length dh = 16%nat -> 0 <= b < 256 -> 0 <= i ->
    hscan DslZlib.Lz k (Z.to_N i) (Z.to_N b mod 16)%N kind dh
    = match mscan k i b kind mh with None => None | Some s => Some (Z.to_N s) end.
  Proof.
    induction k as [|k IH]; intros i b kind dh mh R L B I0; cbn [hscan mscan]; [reflexivity|].
    change (DSL_HANDLES DslZlib.Lz) with 16%N.
    assert (ES : ((Z.to_N b mod 16 + Z.to_N i) mod 16)%N = Z.to_N ((b + i) mod 16)).
    { pose proof (Z.mod_pos_bound b 16 ltac:(lia)). pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)).
      apply N2Z.inj. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, !Z2N.id by lia. change (Z.of_N 16) with 16.
      rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    rewrite ES. rewrite nthN_nth. replace (N.to_nat (Z.to_N ((b + i) mod 16))) with (Z.to_nat ((b + i) mod 16)) by lia.
    rewrite <- (hs_rel_kind dh mh) by (try exact R; rewrite L; pose proof (Z.mod_pos_bound (b + i) 16); lia).
    destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((b + i) mod 16)) mh hzero)) kind) as [E|NE]; [reflexivity|].
    replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia. apply IH; auto. lia.
  Qed.
  (** P_arm_lib.v l.127 hs_rel_clearL, over the inlined clear of the r2 site *)
  Hypothesis LR_HP_NONE0 : forall pv, hp None pv <-> pv = 0.
  Lemma hs_rel_clear_r2 : forall hs cs i, hs_rel hp hs cs -> (i < length cs)%nat ->
    hs_rel hp (set_nth i hs h_empty) (firstn i cs ++ hzero :: skipn (S i) cs).
  Proof.
    pose proof (proj2 (LR_HP_NONE0 0) eq_refl) as H0.
    induction hs as [|e hs IH]; intros [|c cs] [|i] R Hi; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [_ R']. split; [| exact R']. unfold h_rel, hzero. cbn. repeat split; try lia. exact H0.
    - destruct R as [R1 R']. split; [exact R1|]. apply (IH cs i R'). lia.
  Qed.
End Scan.

(* ====================================================================== *)
(** ** the arm: 11-15 P_end.end_P carried to r2, then the     budget lift (ArmBud_r2) *)
(* ====================================================================== *)
Section Arm25.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the 11-15 Hypotheses of P_end.end_P (w2 D17b/DP/Sp/P_end.v l.99-116), same names (R1,      arm_machP field texts) *)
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
  (** RULING      the budget lift's two model facts at k = 25 *)
  Hypothesis BK25 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.
  Hypothesis BKK25 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.
  (** RULING R3: the shared sites (             ) *)
  Hypothesis anote_siteL_r2 : anote_siteL_r2_stmt.
  Hypothesis P_dsl_hclear_seg_r2 : P_dsl_hclear_seg_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis tail_rc0_s3_r2 : tail_rc0_s3_r2_stmt.
  Hypothesis og_t26c0_r2 : og_t26c0_r2_stmt.
  Hypothesis tail_rc2_r2 : tail_rc2_r2_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation AINVx := (AINV librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (** P_end.v l.149 end_P *)
  Theorem end_P : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 25%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m AOK MI PSCR DINV ROOM NOK NLE NSK NB0 -> -> -> FRM.
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (AI : AINVx F d st m c LA LBL errv) by (repeat (split; [assumption|]); assumption).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (aminv_machine hp F d st m c _ LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & EB1 & EB2).
    pose proof (vw_cur _ WF) as (VC1 & VC2 & VC3). pose proof (vw_prog _ WF) as VPR. pose proof (vw_h_len _ WF) as DHL. pose proof (vw_prog_len _ WF) as VPL.
    pose proof (hs_rel_length _ _ _ HSR) as HL. rewrite DHL in HL.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    pose proof PSCR as ((scr & SCR) & (hn & HN0) & (hl & HL0) & (loc & LC)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in HN0, HL0, LC.
    assert (KS : rw_cells psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 (zjunk (firstn 8 hn)))]).
    { pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 hn [] HN0) as X. cbn [app zjunks zcells] in X. exact X. }
    set (k0 := zjunk (firstn 8 hn)) in *. clear HN0.
    unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite E1; exact PAY).
    assert (PL : Z.of_nat (length P) = mv_prog_len c) by (subst P; rewrite to_bytes_length, E2; reflexivity).
    (* ---- split off the accounting; the model's head: flag, the scan's start byte ---- *)
    apply implMD_bind_cps.
    change (dtD_step TGT 25%N d) with (zstepD 25%N d). rewrite Z25. unfold ZArmsGen.op_end.
    eapply (implMD_run_bind _ flagD); [intros st0; apply dsl_flag_run|].
    rewrite (flagD_fun0 d NB0 VPR ltac:(lia)). cbn [fst snd]. fold P.
    pose proof (obyte_range (d_fe d) P (d_pc d) VC2) as [B0R P1R].
    set (b0 := fst (obyte (d_fe d) P (d_pc d))) in *. set (pc1 := snd (obyte (d_fe d) P (d_pc d))) in *.
    set (kfb := Z.odd b0) in *.
    apply implMD_bind_cps. unfold DslPrimD.dsl_hdrop. change (DSL_HANDLES DslZlib.Lz) with 16%N. change (N.to_nat 16) with 16%nat.
    eapply (implMD_run_bind _ (choiceD 16)); [intros st0; apply dsl_choice_run|].
    rewrite (choiceD_fun 16 (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) ltac:(dproj; exact VPR) ltac:(dproj; lia)). cbn [fst snd N.eqb]. dproj. fold P.
    pose proof (obyte_range (d_fe d) P pc1 ltac:(lia)) as [B1R P2R].
    set (b1 := fst (obyte (d_fe d) P pc1)) in *. set (pc2 := snd (obyte (d_fe d) P pc1)) in *.
    apply implM_getD. cbv beta.
    rewrite ?sd_pc_sd_pc.
    set (d2 := sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc2) in *.
    assert (ED2h : d_h d2 = d_h d) by (subst d2; reflexivity). rewrite ED2h.
    set (kind := if kfb then K_DEF else K_INF) in *.
    assert (KFR : 0 <= Z.b2z kfb < 2) by (subst kfb; destruct (Z.odd b0); cbn; lia).
    assert (EKF : Z.b2z kfb = b0 mod 2) by (subst kfb; apply b2z_odd_mod2).
    assert (EKD : kind = 4 - b0 mod 2) by (subst kind; rewrite <- EKF; destruct kfb; reflexivity).
    assert (KR : 0 <= kind < 2^31) by (rewrite EKD; lia).
    pose proof (hscan_mscan hp 16 0 b1 kind (d_h d) (mv_h c) HSR DHL B1R ltac:(lia)) as HSC. cbn [Z.to_N] in HSC. rewrite HSC.
    (* the machine's view of the two reads *)
    pose proof (m1_views3 c P) as (EFB & EMB & EMV). rewrite E5, E3 in EFB, EMB, EMV.
    fold b0 pc1 in EFB, EMB, EMV. fold pc1 in EMB, EMV. fold b1 pc2 in EMB, EMV. fold pc2 in EMV.
    set (c2 := set_pc (set_bits (set_pc c pc1) (b0 / 2) 7) pc2) in *.
    assert (ESH : Z.shiftr b0 1 = b0 / 2) by (rewrite (Z.shiftr_div_pow2 b0 1) by lia; reflexivity).
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2) by (subst d2 c2; rewrite ESH; vm_rel_from REL).
    assert (WF2 : vm_wf d2) by (subst d2; rewrite ESH; destruct WF; constructor; dvcbn; try assumption; try lia).
    assert (MF2 : mf 0 d d2) by (subst d2; constructor; dvcbn; try reflexivity; try lia; eexists []; reflexivity).
    assert (DINV2 : dinv d2) by (subst d2; destruct DINV as [W0 L0 A0 H0 HB HID]; constructor; [exact WF2| exact L0| exact A0| exact H0| exact HB| exact HID]).
    assert (C2F : mv_h c2 = mv_h c /\ mv_arena c2 = mv_arena c) by (subst c2; destruct c; cbn; split; reflexivity).
    destruct C2F as [C2H C2A].
    assert (WFC2 : vmc_wf c2) by (subst c2; apply set_pc_wf; [apply set_bits_wf; [apply set_pc_wf; [exact WFC| lia]| lia| lia]| lia]).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; lia).
    (* ==== N1 on the machine: flag, start byte, kind, the scan (tr25_N1, r2) ==== *)
    apply implM_prefix.
    change (arm_regsP F ra (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (Z.of_N 25)) s11 t3 t4 t5 t6)
      with (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) ra (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 25) s11 t3 t4 t5 t6).
    eapply (tr25_N1 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c P (Z_to_bv 64 k0) m FR fc);
      [lia| lia| exact V| exact WFC| exact MEMI| exact PB| exact PL| lia| rewrite E3, E5; exact VC2| rewrite E5, E2; exact VC3| exact KS| |].
    - (* ===== not found: the dropped = 0 note, DSL_SKIP ===== *)
      cbv zeta; intros m1 y14 y15 NONE V1 KS1 MU1 WM1 MI1; apply evt_done;
      rewrite EFB, EMB, EMV in *; rewrite <- EKD in NONE; rewrite NONE;
      apply implMD_ret; apply evt_done; cbn [fst snd];
      assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]);
      assert (BAND1 : PCONSTS_any F m1) by (destruct BAND as (af & rp & BD1 & BD2); exists af, rp; split;
          [ eapply rw_cells_transport; [exact BD1| exact MU1| exact WM1| rewrite const_cells_size; cbn; unfold P_BAND_OFF; lia]
          | eapply rw_cells_transport; [exact BD2| exact MU1| exact WM1| cbn; unfold P_PRIME_OFF; lia] ]);
      assert (AI1 : AINVx F d2 st m1 c2 LA LBL errv) by (
        eapply (ainv_reframeL librep hp LR_FRAME LR_VM F d d2 st m m1 _ c c2 LA LBL errv);
          try first [exact AI| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL2| exact WF2| exact C2A| exact C2H];
          first [ (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia) | (subst d2; reflexivity) ]);
      assert (HL1 : rw_cells psegs m1 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact HL0| exact MU1| exact WM1| cbn; lia]);
      assert (SCR1 : rw_cells psegs m1 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact SCR| exact MU1| exact WM1| cbn; lia]);
      assert (LC1 : rw_cells psegs m1 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact LC| exact MU1| exact WM1| cbn; lia]);
      pose proof (pscratch_of_parts_r2 F m1 scr _ hl loc SCR1 KS1 HL1 LC1) as PSCR1;
      assert (PR1 : presP F (winArmP F) m m1) by (
        eapply (presP_of_munch_in F st (LA ++ LBL)); [exact HP| lia| exact MU1| exact WM1|];
        unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF;
        constructor; [cbn; intros; lia| constructor; [cbn; intros; lia| constructor; [cbn; intros; lia| constructor]]]);
      (* the note: "end kind=.. dropped=0" (site anote_siteL_r2) *)
      idtac.
      unfold znote, DslPrimD.dsl_note.
      apply implMD_bind_cps.
      eapply implM_post_evt;
      [ eapply (anote_siteL_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM TW true F d2 st m1 ZF_end_kind (end_line kfb false)
                  [PA_s (if kfb then s"def" else s"inf"); PA_i 0] P25_FMT_END []);
          [ exact AOK | eapply AINV_minv; exact AI1 | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; unfold str25, P25_STR_INF, P25_STR_DEF; rewrite <- EKF;
            destruct kfb; cbn [Z.b2z Z.eqb]; rewrite !unsigned_lit by lia; (split; [vm_compute; reflexivity|]); (split; [split; [lia| reflexivity]| exact I])
          | unfold end_line, nl; apply zline_end; [destruct kfb; unfold zlength; cbn [length DslBytes.s]; lia| lia]
          | vm_compute; reflexivity | pose proof (end_line_len kfb false); lia | apply end_line_bytes
          | cbn [u64s map app]; apply bytes_at_nil; lia | unfold zlength; cbn; lia | exact OB2 | exact FRM ] |].
      abstract (cbv beta; intros [[] d5] st5 ms5 PO;
        destruct PO as (u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & -> & FRM5 & MI5 & MU5 & WM5 & HEQ5 & ED5);
        cbn [snd] in MI5, ED5; rewrite end_line_firstn in ED5;
        apply evt_done; cbn [fst snd]; apply implMD_ret; apply evt_done; cbn [fst snd];
        destruct MI5 as [c5 MIc5];
        assert (DINV5 : dinv d5) by (rewrite ED5; apply dinv_note_r2; [exact DINV2| rewrite <- ED5; destruct MIc5 as (? & ? & ? & ? & ? & X & ?); exact X]);
        assert (MF5 : mf 1 d d5) by (rewrite ED5; apply (mf_note_r2 0); [exact MF2| lia| pose proof (end_line_len kfb false); lia]);
        pose proof (mf_arm_frame 1 d d5 MF5 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia)) as AF5;
        unfold noteW_r2 in MU5;
        assert (PSCR5 : pscratch F m5) by (
          eapply pscratch_frame; [exact PSCR1| exact MU5| exact WM5|]; unfold P_BAND_OFF, P_HN_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF;
          constructor; [cbn; right; right; left; lia| constructor; [cbn; right; left; lia| constructor; [cbn; right; right; left; lia|
          constructor; [cbn; right; right; left; lia| constructor]]]]);
        assert (KS5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 25)]) by (eapply rw_cells_transport; [exact KS1| exact MU5| exact WM5| cbn; lia]);
        assert (PR5 : presP F (winArmP F) m m5) by (
          eapply presP_trans; [exact PR1|]; destruct AI1 as (? & ? & ? & ? & ? & ? & HP1 & ?);
          eapply (presP_arm_of_note F st (LA ++ LBL)); [exact HP1| exact AOK| exact MU5| exact WM5]);
        (* the accounting: DSL_SKIP (sites acct_from_tailK_r2, og_t26c0_r2 at target_run+0x2470, tail_rc2_r2) *)
        rewrite accountD_eq; unfold DslPrimD.modify; apply implMD_modify;
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 25%N d d5 m m5 st5 c5 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MIc5 PSCR5 PR5 DINV5 AF5)
          as (WFC5 & V5 & MEMI5 & SP0 & SPB & PRIME5 & TK);
        assert (BAND5 : PCONSTS_any F m5) by (destruct MIc5 as (? & ? & ? & ? & ? & ? & X & ?); exact X);
        destruct BAND5 as (af5 & rp5 & PC5);
        rewrite (ret_pc_even P25_RET_NOTE0) by (unfold P25_RET_NOTE0; cbn; lia);
        eapply (og_t26c0_r2 _ (ac_sp F) c5 25 m5 FR5 fc5); [exact SP0| exact SPB| lia| exact MEMI5| exact WFC5| exact V5| exact KS5|];
        eapply (tail_rc2_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c5 FR5 fc5 WFC5 m5 25 (ac_k F) af5 rp5); [lia| exact V5| exact PC5| exact MEMI5|];
        unfold DSL_SKIP; apply TK; exact FRM5).
    - (* ===== found: dsl_hclear + the destructor, the dropped = 1 note, DSL_OK (one abstract:    ) ===== *)
      cbv zeta; intros m1 slot y13 y14 y15 SOME V1 KS1 MU1 WM1 MI1; apply evt_done;
      rewrite EFB, EMB, EMV in *; rewrite <- EKD in SOME; rewrite SOME; cbv beta iota;
      pose proof (mscan_range _ _ _ _ _ _ SOME) as [SR SK];
      destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd pp] nn]|] eqn:NTH; [| exfalso; apply nth_error_None in NTH; lia];
      pose proof (hs_rel_nth_error hp _ _ _ _ _ _ HSR NTH) as (HK & HPP & PPR & HNN);
      rewrite (nth_error_nth _ _ hzero NTH) in SK; unfold hkd in SK; cbn [fst snd] in SK;
      set (eD := nth (Z.to_nat slot) (d_h d) h_empty) in *;
      assert (EeD : nthN (Z.to_N slot) (d_h d) h_empty = eD) by (rewrite nthN_nth; replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) by lia; reflexivity);
      assert (IN : In eD (d_h d)) by (subst eD; apply nth_In; lia);
      pose proof (LR_KINDS m d (pws c) LA LBL eD LR IN) as (KDF & KIF & K0F & _);
      assert (SLN : N.to_nat (Z.to_N slot) = Z.to_nat slot) by lia;
      assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]);
      assert (BAND1 : PCONSTS_any F m1) by (destruct BAND as (af & rp & BD1 & BD2); exists af, rp; split;
          [ eapply rw_cells_transport; [exact BD1| exact MU1| exact WM1| rewrite const_cells_size; cbn; unfold P_BAND_OFF; lia]
          | eapply rw_cells_transport; [exact BD2| exact MU1| exact WM1| cbn; unfold P_PRIME_OFF; lia] ]);
      assert (AI1 : AINVx F d2 st m1 c2 LA LBL errv) by (
        eapply (ainv_reframeL librep hp LR_FRAME LR_VM F d d2 st m m1 _ c c2 LA LBL errv);
          try first [exact AI| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL2| exact WF2| exact C2A| exact C2H];
          first [ (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia) | (subst d2; reflexivity) ]);
      assert (HL1 : rw_cells psegs m1 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact HL0| exact MU1| exact WM1| cbn; lia]);
      assert (SCR1 : rw_cells psegs m1 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact SCR| exact MU1| exact WM1| cbn; lia]);
      assert (LC1 : rw_cells psegs m1 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact LC| exact MU1| exact WM1| cbn; lia]);
      pose proof (pscratch_of_parts_r2 F m1 scr _ hl loc SCR1 KS1 HL1 LC1) as PSCR1;
      assert (PR1 : presP F (winArmP F) m m1) by (
        eapply (presP_of_munch_in F st (LA ++ LBL)); [exact HP| lia| exact MU1| exact WM1|];
        unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF;
        constructor; [cbn; intros; lia| constructor; [cbn; intros; lia| constructor; [cbn; intros; lia| constructor]]]);
      pose proof AI1 as (V1' & _ & _ & BAND1' & CH1 & SC1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & _ & _ & AUX1);
      (* the model: dsl_hclear slot = clear the slot, then the destructor by payload *)
      apply implMD_bind_cps; unfold DslPrimD.dsl_hclear, DslPrimD.handle_at; apply implMD_pure_bind; cbn [fst snd];
      rewrite ED2h, EeD; rewrite <- HK, SK; replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
      apply implMD_modify_bind;
      change (sd_h d2 (set_nthN (Z.to_N slot) (d_h d2) h_empty)) with (hclr (Z.to_N slot) d2);
      (* ---- the two destructor exits, generically ---- *)
      lazymatch goal with |- implM _ _ _ ?Kp _ =>
      assert (KC : forall (o : DslZlib.zobj) (entry : Z) (act : MD PState bptr DslZlib.zt DslZlib.zobj unit) (m2 : mem) (y11 y12 y13 : word),
        h_p eD = Some o ->
        kill_stmtP librep hp entry act pp F (Z.to_N slot) d2 ->
        VAT psegs m2 (ac_sp F + 520) (set_h c2 (firstn (Z.to_nat slot) (mv_h c2) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h c2))) ->
        munch [(ac_sp F + 520 + VH_OFF + 24 * slot, ac_sp F + 520 + VH_OFF + 24 * slot + 24)] m1 m2 -> wmono psegs m1 m2 -> mem_inv psegs m2 ->
        implM psegs (act (hclr (Z.to_N slot) d2)) st Kp
          (MS (mkR (Z_to_bv 64 P25_RET_HCLEAR) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (b0 mod 2)) s1
                   (Z_to_bv 64 pp) y11 y12 y13 y14 y15 a6 a7 s2 (Z_to_bv 64 25) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F))
                   (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) s11 t3 t4 t5 t6)
              FR (Z_to_bv 64 entry) fc None m2 (seg_rom psegs)))
      end.
      { (* KC *)
        intros o entry act m2 y11 y12 z13 EP KST V2 MU2 WM2 MI2.
        unfold VH_OFF in MU2. set (hA := ac_sp F + 520 + 192 + 24 * slot) in MU2. assert (HAR : ac_sp F + 712 <= hA /\ hA + 24 <= ac_sp F + 1096) by (subst hA; lia).
        set (cX := set_h c2 (firstn (Z.to_nat slot) (mv_h c2) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h c2))) in V2.
        assert (WB2 : wbelow [(hA, hA + 24)] (ac_lo F) (ac_sp F + P_LOCALS_OFF)) by (unfold wbelow, P_LOCALS_OFF; constructor; [cbn; lia| constructor]).
        assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)) by abstract (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
        assert (RELX : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slot) d2) cX) by abstract (
          subst cX; unfold hclr; pose proof REL2 as RR; unfold vm_rel in RR |- *; cbn [mv_h set_h d_h sd_h] in RR |- *; dvcbn_in RR; dvcbn;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption;
          rewrite set_nthN_set_nth, SLN; apply (hs_rel_clear_r2 hp LR_HP_NONE); [assumption| rewrite ?C2H, <- HL; lia]).
        assert (PWX : pws cX = set_nthN (Z.to_N slot) (pws c2) 0) by abstract (subst cX; rewrite set_nthN_set_nth, SLN; apply pws_hclear_r2; rewrite ?C2H, <- HL; lia).
        assert (BAND2 : PCONSTS_any F m2) by abstract (destruct BAND1' as (af & rp & BD1 & BD2); exists af, rp; split;
          [ eapply rw_cells_transport; [exact BD1| exact MU2| exact WM2| rewrite const_cells_size; cbn; unfold P_BAND_OFF; lia]
          | eapply rw_cells_transport; [exact BD2| exact MU2| exact WM2| cbn; unfold P_PRIME_OFF; lia] ]).
        assert (PPE : nthN (Z.to_N slot) (pws c2) 0 = pp) by (apply (pws_nthN c2 slot kd pp nn); [lia| rewrite C2H; exact NTH]).
        (* the destructor's PRE *)
        assert (MK : MemInvPKc librep hp F (Z.to_N slot) pp d2 st m2 cX LA LBL) by abstract (
          rewrite <- PPE;
          eapply (minvK_reframeL librep hp LR_FRAME F d2 (Z.to_N slot) st m1 m2 _ c2 cX LA LBL errv);
            try first [exact V1'| exact REL2| exact WF2| exact CH1| exact SC1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1| exact IB11| exact IB21| exact IB31
                      | exact ERR1| exact UP1| exact UR1| exact AUX1| exact BAND2| exact AOK| exact MU2| exact WM2| exact WB2| exact MI2| exact ST2| exact V2
                      | exact RELX| exact PWX];
          first [ (eapply arena_chain_blocks_of; exact CH1)
                | (subst cX c2; cbn [mv_arena set_h set_pc set_bits]; reflexivity)
                | (rewrite ?C2H, <- HL; lia)
                | (subst d2; dvcbn; unfold zlength in *; lia) ]).
        (* the destructor *)
        unfold kill_stmtP in KST.
        eapply implMD_mono;
        [ eapply (KST st); [exact AOK| exact MK| exact DINV2| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact A16
                           | reflexivity| reflexivity| unfold P25_RET_HCLEAR; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM] |].
        cbv beta. intros [[] dk] st4 ms4 PO. unfold kill_postP in PO. cbn [snd] in PO.
        destruct PO as (u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & -> & FRM4 & MIc4 & PR4 & PA4 & STK4 & DINV4 & KF4).
        rewrite (unsigned_lit (ac_sp F)) in STK4 by lia.
        rewrite (ret_pc_even P25_RET_HCLEAR) by (unfold P25_RET_HCLEAR; cbn; lia).
        pose proof (kf_eq _ _ (proj1 KF4)) as EDK.
        assert (OB4 : d_out_bytes dk + 239 < 2^63) by abstract (rewrite EDK; subst d2; dvcbn; lia).
        assert (MF4 : mf 0 d dk) by (rewrite EDK; apply mf_blocks_hclr; exact MF2).
        assert (PSCR4 : pscratch F m4) by abstract (
          eapply pscratch_presP_none; [| exact PR4]; eapply pscratch_frame; [exact PSCR1| exact MU2| exact WM2|];
          unfold P_BAND_OFF, P_HN_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF; constructor; [cbn; right; left; lia| constructor]).
        assert (PR14 : presP F (winArmP F) m m4) by abstract (
          eapply presP_trans; [exact PR1|]; eapply presP_trans;
          [ eapply (presP_of_munch_in F st (LA ++ LBL)); [exact HP1| lia| exact MU2| exact WM2|];
            constructor; [cbn; unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF; intros; lia| constructor]
          | eapply presP_mono; [| exact PR4]; intros a' X; exact (False_ind _ X) ]).
        (* ret true ; the note with dropped = 1 *)
        cbv beta. cbn [fst snd]. apply implMD_ret. apply evt_done. cbv beta. cbn [fst snd].
        apply implM_prefix. eapply (tr25_N4 _ (ac_sp F) (b0 mod 2) m4 FR4 fc4); [lia|]. apply evt_done.
        unfold znote, DslPrimD.dsl_note.
          apply implMD_bind_cps.
          eapply implM_post_evt;
          [ eapply (anote_siteL_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM TW true F dk st4 m4 ZF_end_kind (end_line kfb true)
                      [PA_s (if kfb then s"def" else s"inf"); PA_i 1] P25_FMT_END []);
              [ exact AOK | exists cX; exact MIc4 | vm_compute; reflexivity
              | cbn [args_static_r2 arg_static_r2 app]; unfold str25, P25_STR_INF, P25_STR_DEF; rewrite <- EKF;
                destruct kfb; cbn [Z.b2z Z.eqb]; rewrite !unsigned_lit by lia; (split; [vm_compute; reflexivity|]); (split; [split; [lia| reflexivity]| exact I])
              | unfold end_line, nl; apply zline_end; [destruct kfb; unfold zlength; cbn [length DslBytes.s]; lia| lia]
              | vm_compute; reflexivity | pose proof (end_line_len kfb true); lia | apply end_line_bytes
              | cbn [u64s map app]; apply bytes_at_nil; lia | unfold zlength; cbn; lia | exact OB4 | exact FRM4 ] |].
          cbv beta; intros [[] d5] st5 ms5 PO;
            destruct PO as (o0 & o1 & o2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & o3 & o4 & o5 & o6 & FR5 & fc5 & m5 & -> & FRM5 & MI5 & MU5 & WM5 & HEQ5 & ED5);
            cbn [snd] in MI5, ED5; rewrite end_line_firstn in ED5;
            apply evt_done; cbn [fst snd]; apply implMD_ret; apply evt_done; cbn [fst snd];
            destruct MI5 as [c5 MIc5];
            assert (DINV5 : dinv d5) by (rewrite ED5; apply dinv_note_r2; [exact DINV4| rewrite <- ED5; destruct MIc5 as (? & ? & ? & ? & ? & X & ?); exact X]);
            assert (MF5 : mf 1 d d5) by (rewrite ED5; apply (mf_note_r2 0); [exact MF4| lia| pose proof (end_line_len kfb true); lia]);
            pose proof (mf_arm_frame 1 d d5 MF5 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia)) as AF5;
            unfold noteW_r2 in MU5.
            assert (PSCR5 : pscratch F m5) by abstract (
              eapply pscratch_frame; [exact PSCR4| exact MU5| exact WM5|]; unfold P_BAND_OFF, P_HN_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF;
              constructor; [cbn; right; right; left; lia| constructor; [cbn; right; left; lia| constructor; [cbn; right; right; left; lia|
              constructor; [cbn; right; right; left; lia| constructor]]]]).
            assert (PR5 : presP F (winArmP F) m m5) by abstract (
              eapply presP_trans; [exact PR14|]; destruct MIc4 as (? & ? & ? & ? & ? & ? & ? & ? & ? & HP4 & ?);
              eapply (presP_arm_of_note F st4 (_ ++ _)); [exact HP4| exact AOK| exact MU5| exact WM5]).
            (* the accounting: DSL_OK (sites acct_from_tailK_r2, tail_rc0_s3_r2 at target_run+0x1f70) *)
            abstract (rewrite accountD_eq; unfold DslPrimD.modify; apply implMD_modify;
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 25%N d d5 m m5 st5 c5 DSL_OK AOK NOK NLE NSK ltac:(unfold DSL_OK; lia) MIc5 PSCR5 PR5 DINV5 AF5)
              as (WFC5 & V5 & MEMI5 & SP0 & SPB & PRIME5 & TK);
            rewrite (ret_pc_even P25_RET_NOTE1) by (unfold P25_RET_NOTE1; cbn; lia);
            eapply (tail_rc0_s3_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c5 FR5 fc5 WFC5 m5 25); [lia| exact V5| exact MEMI5|];
            unfold DSL_OK; apply TK; exact FRM5). }
      (* dsl_hclear's segment with its four exits (site P_dsl_hclear_seg_r2) *) abstract (
        apply implM_prefix;
        eapply (P_dsl_hclear_seg_r2 _ (ac_sp F + 520) slot c2 kd pp nn m1 FR fc);
        [ exact V1| exact WFC2| lia| unfold VSIZE; lia| exact MI1| exact SR| rewrite C2H; exact NTH
        | (* exit 1: an empty slot: not here, the scan matched kind <> 0 *)
          intros EK0; exfalso; clear - EK0 SK KR EKD; lia
        | (* exit 2: a kind without destructor: not here *)
          intros _ N3 N4; exfalso; clear - N3 N4 SK EKD KFR EKF; rewrite SK, EKD in N3, N4; lia
        | (* exit 3: the victim is a deflate stream *)
          intros EK m2 z11 z12 z13 V2 MU2 WM2 MI2; apply evt_done;
          assert (EK3 : h_kind eD = K_DEF) by (rewrite <- HK, EK; reflexivity);
          destruct (proj1 KDF EK3) as (z & ds & EP); rewrite EP; cbn [z_killD];
          unfold P_HCLR_DEFLATE_END_r2;
          eapply (KC (ZO_def z ds) _ (zkillD_defP z ds) m2); [exact EP| apply KILL_DEF; rewrite ED2h, EeD; exact EP| exact V2| exact MU2| exact WM2| exact MI2]
        | (* exit 4: the victim is an inflate stream *)
          intros EK m2 z11 z12 z13 V2 MU2 WM2 MI2; apply evt_done;
          assert (EK4 : h_kind eD = K_INF) by (rewrite <- HK, EK; reflexivity);
          destruct (proj1 KIF EK4) as (z & ist & EP); rewrite EP; cbn [z_killD];
          unfold P_HCLR_INFLATE_END_r2;
          eapply (KC (ZO_inf z ist) _ (zkillD_infP z ist) m2); [exact EP| apply KILL_INF; rewrite ED2h, EeD; exact EP| exact V2| exact MU2| exact WM2| exact MI2] ]).
  Qed.

  (** the r2 row statement: the xB form by the shared budget lift (RULING    , sites/ArmBud_r2) *)
  Theorem P_A25_proof_lemma : P_A25_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A25_stmt.
    eapply arm_stmtPxB_of0; [apply arm_stmtPx_of; exact end_P| exact BK25| exact BKK25].
  Qed.
End Arm25.

