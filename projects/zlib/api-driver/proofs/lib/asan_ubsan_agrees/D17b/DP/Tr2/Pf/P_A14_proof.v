(*                       target_run segment P_A14 = ARM 14 (OP_INF_NEW) on the r2 PLAIN pin (                    , api         ,
   lps         ), proved: Theorem P_A14_proof : P_A14_stmt (Tr2/Seg/P_A14, = arm_stmtPxB 14), entry target_run+0x6dc, exit
   target_run+0x3b2c. Ported by symbol plus offset from the 11-15 texts (w2 plain-tactic sources) D17b/DP/Sp/P_infnewO_head.v
   (the machine pieces) and D17b/DP/Sp/P_infnewO.v (inf_new_O), with the r2 frame (Tr2/PSpFrame: frame 1328, V at SPF+520,
   op spill word @264, line band @280, band A @80 with ZCAP_80 @200 and the statics pointer @256, prime @272) and the r2
   register roles (s3 carries 128 over the allocator, rc in s2, s8 = statics reloaded, s4 / s5 re-set after the note).
   r2 code changes (code only, no statement change): note_msg is a call (11-15: rows shared with arm 3); the allocator's NULL
   return branches to the SKIP rows (not walked: the alloc contract has no NULL outcome, as in 11-15); the rc folds before the
   accounting tail are the        sites' entries (acct_post_t26c0_r2 +0x2470, acct_post_rc0_r2 +0x1f70, acct_post_rc1hn_r2
   +0x2a60). Model (R4): dsl.c fa6ddf48 l.1199-1221 + new_stream l.603-610 = the 11-15 text, so Z14 = ZArmsGen.op_inf_new.
   SECTION HYPOTHESES (R1,    , R3,    ,    ; 11-15 source w2 D17b/DP/Sp/P_infnewO.v Section Arm14O):
     LR_FRAME : LR_FRAME_law librep, LR_VM : LR_VM_law librep        (   ; 11-15 srep_def_frame l.279, srep_inf_frame l.281,
                                                                        trep_frame l.283, trep_fp l.285)
     LR_FA_READY (lr_fa_ready), LR_ARENA (lr_arena)                   (   ; 11-15 LibRepP.lux_fa_ready, trep_arena l.286)
     Z14 (l.296), MALLOC : rmalloc_stmt (l.291), TW : towrite_stmt (l.292)
     zinl_mallocO_r2, zinl_grantO_r2, zinl_close2O_r2                 (11-15 P_zinlO.v l.95 / l.222 / zinl_close2O, imported)
     inflateInit2_siteO_r2, inflateInit__siteO_r2                     (   ; 11-15 ZI l.293, ZI_INIT_ l.294 + A_pendCP)
     note_siteG_r2, note_msg_siteO_r2                                 (11-15 A_noteGO.note_siteG, PA_notemsg.note_msg_siteO)
     hput_siteL_r2 : hput_siteL_stmt_r2                               (   ; 11-15 HPUT l.295)
     acct_post_t26c0_r2, acct_post_rc0_r2, acct_post_rc1hn_r2          (R3.5 row P_H1_ACCT; 11-15 acct_from_tailK + P_tails)
     BK14, BKK14                                                      (   ; the 11-15 ArmBudP lift outside the arm)
   Local pure lemmas (   ), each named after its 11-15                          (cap80_ltu, land7_mod8, bv_lts_small14,
   u8_at14, u8_end14, wbP_k8, rw_cells_c4c4_cb8, flag1_zero14, bn_merge / bn_split, ...), P_infnewO.v (n14_create_k,
   op_inf_new14_unfold, n14_init_eq, in_line14*, mf0_hput_shape14, nodup_app3_14, presP_W17V14 as presP_armA14 over r2's
   winArmP, presP_fresh14), H_wantinfP.v:45 wi_wbP, P_tr_M.v (zero_block_split', rdbyte), P_libwrap.v:28 memset_specZ (over
   the BUILT r2 F_memset), A_wantdefO.v (upd_pr_*W, prstep_transW, zgrant_mfW, fresh_apartW), A_wantinfO.v:59 choices2_simO
   (over the free hp), P_zinlO.v:157 zinl_refusedO, PA_zsite.v:68-85 (zgrow_wf, zgrant_fields, zgrant_dinv),
   P_arm_lib.v:76 implMD_bind_cps; new small facts: rw_cells_c8_cb8, pscratch_presV, presP_winVP_arm, mf_init_shape,
   dinv_init_shape, n14_init_r2 (the two init sites as one entry, 11-15 n14_init l.168). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 note_msg_siteO_r2 acct_tailK_r2 acct_post_r2 zinl_mallocO_r2 zinl_grantO_r2
     zinl_close2O_r2 LibRepGrant_r2 PendRep_r2 inflateInit2_siteO_r2 inflateInit__siteO_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A14.   (* LAST: P_A14_stmt *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).


Definition P_N14_ENTRY : Z := (addr! (AddrP.f_target_run + 0x6dc)).        (** = P_ARM_ENTRY 14 *)
Definition P_N14_NOB2 : Z := (addr! (AddrP.f_target_run + 0x12b8)).        (** no second byte: li s1,0 ; the 8-byte store *)
Definition P_N14_MODE : Z := (addr! (AddrP.f_target_run + 0x2028)).        (** bits / nbits ; the mode switch *)
Definition P_N14_CAP : Z := (addr! (AddrP.f_target_run + 0x12cc)).         (** the inlined dsl_zalloc's first row *)
Definition P_N14_RET_MALLOC : Z := (addr! (AddrP.f_target_run + 0x12f4)).  (** ra of the jal tramp_alloc_raw_malloc *)
Definition P_N14_RET_I1 : Z := (addr! (AddrP.f_target_run + 0x1374)).      (** ra of the jal inflateInit_ *)
Definition P_N14_RET_I2 : Z := (addr! (AddrP.f_target_run + 0x2a28)).      (** ra of the jal inflateInit2_ *)
Definition P_N14_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x2a48)).    (** ra of the jal dsl_note *)
Definition P_N14_RET_HPUT : Z := (addr! (AddrP.f_target_run + 0x2aa0)).    (** ra of the jal dsl_hput *)
Definition P_N14_RET_MSG : Z := (addr! (AddrP.f_target_run + 0x2a60)).     (** ra of the jal note_msg *)
Definition P_N14_SKIP : Z := (addr! (AddrP.f_target_run + 0x2470)).        (** the rc 2 fold (shared SKIP rows) *)
Definition P_N14_CNT_OK : Z := (addr! (AddrP.f_target_run + 0x3af8)).      (** P_H1_ACCT's rc 0 entry *)
Definition P_N14_CNT_SKIP : Z := (addr! (AddrP.f_target_run + 0x3b08)).    (** P_H1_ACCT's rc 2 entry *)
Definition P_N14_CNT_LIBERR : Z := (addr! (AddrP.f_target_run + 0x3b18)).  (** P_H1_ACCT's rc 1 entry *)
Definition P_N14_FMT : Z := AddrP.a_target_run_61.                         (** "inf_new wb=%d plain=%d rc=%d\n" *)

Lemma P_N14_ENTRY_arm : P_N14_ENTRY = P_ARM_ENTRY 14.
Proof. vm_compute. reflexivity. Qed.

Local Ltac unf := unfold P_N14_ENTRY, P_N14_NOB2, P_N14_MODE, P_N14_CAP, P_N14_RET_MALLOC, P_N14_RET_I1, P_N14_RET_I2, P_N14_RET_NOTE,
                         P_N14_RET_HPUT, P_N14_RET_MSG, P_N14_SKIP, P_N14_CNT_OK, P_N14_CNT_SKIP, P_N14_CNT_LIBERR, P_N14_FMT in *.

(* ===================================================================== *)
(** ** the operand model (11-15 P_aflag.v:26-46, bodies verbatim;    )    *)
(* ===================================================================== *)
(* RULING      the operand and flag model (obyte; u8_val, u8_pc, u8_pre; flag_bits .. flag_vmc) comes from       's BUILT r2
   twins D17b/DP/Tr2/Sp/P_u16_u64 and P_aflag (imported above). wi_wbP and flag1_zero14 below are restated under their 11-15
   names (   ): H_wantinfP and P_infnewO_head have no built r2 twin. *)
(** (11-15 H_wantinfP.v:45) want_inf's create-path windowBits from the two choice bytes *)
Definition wi_wbP (v : vmc) (P : list byte) : Z :=
  ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).
(** (11-15 P_infnewO_head.v:91) one flag read from an EMPTY reservoir, as the model reads it *)
Lemma flag1_zero14 : forall v P, mv_nbits v = 0 ->
  flag_val v P = Z.land (u8_val v P) 1 /\ flag_vmc v P = set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7.
Proof.
  intros v P N0. rewrite (u8_val_obyte v P), (u8_pc_obyte v P).
  unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite N0. cbn [Z.eqb]. split; reflexivity.
Qed.

(* ===================================================================== *)
(** ** small pure facts                                                   *)
(* ===================================================================== *)
(** the copy's cap compare as the stepper renders it: a0 = live + ZCAP_80, a1 = -4194305 (lui         ; addw -1) *)
Lemma cap80_ltu : forall live, 0 <= live <= 4194304 ->
  bv_ltu (Z_to_bv 64 (live + ZCAP_80)) (Z_to_bv 64 (-4194305)) = (4194304 <? live + 128).
Proof.
  intros live L. rewrite bv_ltu_Z, !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus, ZCAP_80.
  change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (-4194305 mod 18446744073709551616) with 18446744073705357311.
  destruct (Z.ltb_spec 4194304 (live + 128)) as [C|C].
  - replace (live + 18446744073705357439) with (live - 4194177 + 1 * 18446744073709551616) by lia.
    rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. apply Z.ltb_lt. lia.
  - rewrite Z.mod_small by lia. apply Z.ltb_ge. lia.
Qed.

Lemma land7_mod8 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

(** a signed compare of two small values *)
Lemma bv_lts_small14 : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit by lia.
  destruct (Z.ltb_spec0 a (2^63)); destruct (Z.ltb_spec0 b (2^63)); lia.
Qed.

(** an operand read at a known pc: inside the frame, at its end *)
Lemma u8_at14 : forall v P p, mv_pc v = p -> p < mv_frame_end v -> u8_val v P = zbyte_at P p /\ u8_pc v = p + 1.
Proof. intros v P p E L. unfold u8_val, u8_pc. rewrite E. rewrite (proj2 (Z.ltb_lt _ _) L). split; reflexivity. Qed.
Lemma u8_end14 : forall v P p, mv_pc v = p -> mv_frame_end v <= p -> u8_val v P = 0 /\ u8_pc v = p.
Proof. intros v P p E L. unfold u8_val, u8_pc. rewrite E. rewrite (proj2 (Z.ltb_ge _ _) L). split; reflexivity. Qed.

Lemma wbP_k8 : forall k, 0 <= k < 8 -> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7.
Proof. intros k Hk. lia. Qed.

(** two 4-byte cells as one 8-byte chunk (for the ONE 8-byte store over V's bits and nbits words) *)
Lemma rw_cells_c4c4_cb8 : forall m A pre (a b : word) post,
  rw_cells psegs m A (pre ++ C4 a :: C4 b :: post) ->
  rw_cells psegs m A (pre ++ CB 8 (le4 a ++ le4 b) :: post).
Proof.
  intros m A pre a b post H.
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 W2].
    apply cells_wf_app. split; [exact W1|]. cbn [cells_wf cell_wf] in W2 |- *. rewrite length_app, !length_le4.
    split; [reflexivity| tauto].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite <- app_assoc. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.

(** (11-15 P_infO_lib.v:55-82) a C8 cell read as two C4 cells *)

(** (11-15 P_tr_M.v:462) the fresh zeroed block as header cells + payload chunk *)
Lemma zero_block_split' : forall m A n, 0 <= n ->
  rw_cells psegs m A [CB (Z.to_nat (n + 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (n + 16)))] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
Proof.
  intros m A n N0 H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
  { eapply rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; try reflexivity. apply repeat_length.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite <- !repeat_app. f_equal. lia.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

(** (11-15 P_libwrap.v:20-41) memset over Z arguments, from the BUILT r2 F_memset.memset_spec *)
Definition P_MEMSET : Z := AddrP.f_memset.
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].
Lemma memset_specZ : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegs m dst [CB (Z.to_nat len) junk] -> mem_inv psegs m ->
  evt psegs (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 P_MEMSET) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(** (11-15 P_tr_M.v:267) a byte read at [pc]: run the address steps first, then this *)
Ltac rdbyte payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegs _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

(** V's bits and nbits words (cells 28 and 29 of the opened V) as one chunk, and back after the 8-byte store of 7 << 32 *)
Ltac bn_merge V :=
  lazymatch type of V with
  | rw_cells _ ?m ?A ?cs =>
      let pre := eval cbv [firstn] in (firstn 28%nat cs) in
      let post := eval cbv [skipn] in (skipn 30%nat cs) in
      lazymatch cs with
      | context [C4 ?a :: C4 ?b :: post] => apply (rw_cells_c4c4_cb8 m A pre a b post) in V; cbn [app] in V
      end
  end.
Ltac bn_split V :=
  lazymatch type of V with
  | rw_cells _ ?m ?A ?cs =>
      let pre := eval cbv [firstn] in (firstn 28%nat cs) in
      let post := eval cbv [skipn] in (skipn 29%nat cs) in
      lazymatch cs with
      | context [C8 ?w :: post] =>
          apply (rw_cells_c8_c4O m A pre w post) in V; cbn [app] in V;
          replace (Z_to_bv 64 (zjunk (firstn 4 (le8 w))) : word) with (Z_to_bv 64 0 : word) in V by (apply bv_eq; vm_compute; reflexivity);
          replace (Z_to_bv 64 (zjunk (skipn 4 (le8 w))) : word) with (Z_to_bv 64 7 : word) in V by (apply bv_eq; vm_compute; reflexivity)
      end
  end.

(** the pc word the machine left in the opened V (its third cell); the memory the machine stands at *)
Ltac vpcx V k := lazymatch type of V with rw_cells _ _ _ (_ :: _ :: C8 (Z_to_bv 64 ?pcx) :: _) => k pcx end.
Ltac at_mem k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => k mx end.
Ltac vat_pc_exact V' :=
  first [ exact V'
        | lazymatch type of V' with VAT _ _ _ (set_bits (set_pc _ ?pcx) _ _) =>
            lazymatch goal with |- VAT _ _ _ (set_bits (set_pc _ ?p3) _ _) => replace p3 with pcx by lia; exact V' end end ].
Ltac munch_join MU MU' := eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU']]; unfold sub_fp; cbn [outside]; intros; lia.
Ltac opc_to MU' WM' :=
  lazymatch goal with H : rw_cells psegs _ (_ + 264) [C8 _] |- _ => eapply rw_cells_transport; [exact H| exact MU'| exact WM'| cbn; lia] end.

(** clang's "b % 5" for a byte (li 205 ; mul ; srl 10 ; sub ; sll 2 ; sub ; zext.b), any rendering *)
Ltac mode5_byte b :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    let Fb := (eval pattern b in (Z.land e 255)) in
    lazymatch Fb with (fun _ => ?c) _ => fail | _ => idtac end;
    lazymatch Fb with ?f _ =>
      let E := fresh "E5" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 5)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

(** a windowBits register against the model's value, base k in [0, 8), the mode known *)
Ltac wbfix k K8 E :=
  rewrite E; destruct (wbP_k8 k K8) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.

(* ===================================================================== *)
(** ** + 0x12b8: no second byte: s1 = 0 ; bits = 0, nbits = 7 by ONE 8-byte store ; s0 = k + 8 -> + 0x12cc *)
(* ===================================================================== *)
Lemma n14_nob2 : forall (Q : machine_state -> Prop) (SP k : Z) (vv : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) vv -> mem_inv psegs m -> 0 <= k < 8 ->
  (forall (m' : word -> option byte) (z11 : word),
     VAT psegs m' (SP + 520) (set_bits vv 0 7) -> mem_inv psegs m' ->
     munch [(SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) 0%N)) (Z_to_bv 64 0) (Z_to_bv 64 k) z11
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_N14_CAP) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_NOB2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V MI K8 K. unf.
  pose proof (munch_refl [(SP + 520 + 576, SP + 520 + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V. bn_merge V.
  (* li s1,0 ; li a1,7 ; sll a1,a1,32 ; sd a1,1096(sp) *)
  zstep. zstep. zstep. zstep.
  bn_split V.
  (* add s0,a0,8 (falls into + 0x12cc) *)
  zstep.
  at_mem ltac:(fun mx =>
    assert (KK : forall (w8 z11 : word), w8 = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) 0%N) ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 w8 (Z_to_bv 64 0) (Z_to_bv 64 k) z11
                       x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x12cc))) fc None mx (seg_rom psegs))));
  [ intros w8 z11 ->; eapply K; [unfold set_bits; vat_close; exact V| eassumption| exact MU| exact WM] |].
  eapply KK. clear KK K V MU WM.
  destruct (wbP_k8 k K8) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
Qed.

(* ===================================================================== *)
(** ** + 0x2028: bits = b3 >> 1, nbits = 7, s1 = b3 & 1 ; the mode switch on b2 mod 5 -> + 0x12cc *)
(* ===================================================================== *)
Lemma n14_modeC : forall (Q : machine_state -> Prop) (SP k b2 b3 : Z) (vv : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) vv -> mem_inv psegs m ->
  0 <= k < 8 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  (forall (m' : word -> option byte) (z10 z11 z12 z13 : word),
     VAT psegs m' (SP + 520) (set_bits vv (Z.shiftr b3 1) 7) -> mem_inv psegs m' ->
     munch [(SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) (Z.to_N (b2 mod 5)))) (Z_to_bv 64 (Z.land b3 1))
                      z10 z11 z12 z13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_N14_CAP) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 b3) (Z_to_bv 64 k) (Z_to_bv 64 b2) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_MODE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V MI K8 B2 B3 K. unf.
  pose proof (munch_refl [(SP + 520 + 576, SP + 520 + 584)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* li s0,0 ; li a2,7 ; srl a3,s1,1 ; sw a3,1096(sp) ; sw a2,1100(sp) *)
  zstep. zstep. zstep. zstep. zstep.
  (* li a2,205 ; mul ; srl 10 ; sub ; sll 2 ; sub ; zext.b ; li a2,1 ; and s1,s1,1 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. mode5_byte b2. zstep. zstep.
  pose proof (Z.mod_pos_bound b2 5 ltac:(lia)) as M5. set (md := b2 mod 5) in *.
  at_mem ltac:(fun mx =>
    assert (KK : forall (w8 z10 z11 z12 z13 : word), w8 = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) (Z.to_N md)) ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 w8 (Z_to_bv 64 (Z.land b3 1))
                       z10 z11 z12 z13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x12cc))) fc None mx (seg_rom psegs))));
  [ intros w8 z10 z11 z12 z13 ->; eapply K; [unfold set_bits; vat_close; exact V| eassumption| exact MU| exact WM] |].
  clear K V MU WM.
  (* blt a2,a1 (1 < mode) *)
  zstep. rewrite (bv_lts_small14 1 md) by lia.
  destruct (Z.lt_ge_cases 1 md) as [GT|LE].
  - br_t B3'. try clear B3'.
    (* + 0x207c: li a2,2 ; beq a1,a2 *)
    zstep. zstep.
    destruct (Z.eq_dec md 2) as [E2|N2].
    + br_t B4. try clear B4.
      (* + 0x2abc: add s0,a0,24 ; j *)
      zstep. zstep.
      eapply KK. clear KK. wbfix k K8 E2.
    + br_f B4. try clear B4.
      (* li a2,3 ; bne a1,a2 *)
      zstep. zstep.
      destruct (Z.eq_dec md 3) as [E3|N3].
      * br_f B5. try clear B5.
        (* add s0,a0,40 ; j *)
        zstep. zstep.
        eapply KK. clear KK. wbfix k K8 E3.
      * br_t B5. try clear B5.
        assert (E4 : md = 4) by lia.
        eapply KK. clear KK. wbfix k K8 E4.
  - br_f B3'. try clear B3'.
    (* beqz a1 *)
    zstep.
    destruct (Z.eq_dec md 0) as [E0|N0].
    + br_t B4. try clear B4.
      (* + 0x12c8: add s0,a0,8 (falls into + 0x12cc) *)
      zstep.
      eapply KK. clear KK. wbfix k K8 E0.
    + br_f B4. try clear B4.
      assert (E1 : md = 1) by lia.
      (* li a2,1 ; bne a1,a2 (not taken) ; li s0,-8 ; sub s0,s0,a0 ; j *)
      zstep. zstep. br_f B5. try clear B5. zstep. zstep. zstep.
      eapply KK. clear KK. wbfix k K8 E1.
Qed.

(* ===================================================================== *)
(** ** + 0x6dc -> + 0x12cc: the two choice bytes, the op word saved, the flag from the empty reservoir, the mode switch *)
(* ===================================================================== *)
Lemma n14_s0 : forall (Q : machine_state -> Prop) (SP op : Z) (v : vmc) (P : list byte) (w0 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  mv_nbits v = 0 ->
  rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte) (z10 z11 z12 z13 z14 z15 : word),
     let v2 := set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))) in
     VAT psegs m' (SP + 520) (flag_vmc v2 P) -> mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 op)] ->
     munch [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 264, SP + 272)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (wi_wbP v P)) (Z_to_bv 64 (flag_val v2 P))
                      z10 z11 z12 z13 z14 z15 x16 x17 x18 (Z_to_bv 64 op) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_N14_CAP) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR V PB MI PRE PLO N0 OPC K. cbv zeta in K.
  pose proof (flag1_zero14 (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) P N0) as (FV & FC).
  rewrite FV, FC in K. clear FV FC. unfold wi_wbP in K.
  unfold P_N14_ENTRY.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (SP + 264, SP + 272)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* + 0x6dc: ld a3,536(sp) ; ld a2,552(sp) ; bgeu a3,a2 *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== no byte at all: k = 0, mode 0, flag 0 ===== *)
    br_t B1. try clear B1.
    destruct (u8_end14 v P (mv_pc v) eq_refl GE1) as [E0 P1].
    destruct (u8_end14 (set_pc v (u8_pc v)) P (mv_pc v) P1 GE1) as [E1 P2].
    destruct (u8_end14 (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) P (mv_pc v) P2 GE1) as [E2 P3].
    rewrite E2, P3, E1, E0 in K.
    (* + 0x1280: li a0,0 ; + 0x1284: sd s3,264(sp) ; bgeu a3,a2 (taken) *)
    zstep. zstep. zstep. br_t B2. try clear B2.
    vpcx V ltac:(fun pcx => eapply (n14_nob2 Q SP _ (set_pc v pcx)));
      [exact SP0| exact SPB| unfold set_pc; vat_close; exact V| eassumption| lia|].
    intros m' z11 V' MI' MU' WM'.
    eapply K; [vat_pc_exact V'| exact MI'| opc_to MU' WM'| munch_join MU MU'| eapply wmono_trans; [exact WM| exact WM']]. }
  br_f B1. try clear B1.
  destruct (u8_at14 v P (mv_pc v) eq_refl LT1) as [E0 P1].
  (* ld a0,520(sp) ; add a0,a0,a3 ; add a3,a3,1 ; sd a3,536(sp) ; lbu a0,0(a0) ; and a0,a0,7 ; j + 0x1284 *)
  zstep. zstep. zstep. zstep. rdbyte P (mv_prog v) (mv_pc v) PB. zstep. zstep.
  rewrite (land7_mod8 (zbyte_at P (mv_pc v))) by lia.
  pose proof (Z.mod_pos_bound (zbyte_at P (mv_pc v)) 8 ltac:(lia)) as K8.
  (* + 0x1284: sd s3,264(sp) ; bgeu a3,a2 *)
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: { (* ===== one byte: mode 0, flag 0 ===== *)
    br_t B2. try clear B2.
    destruct (u8_end14 (set_pc v (u8_pc v)) P (mv_pc v + 1) P1 GE2) as [E1 P2].
    destruct (u8_end14 (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) P (mv_pc v + 1) P2 GE2) as [E2 P3].
    rewrite E2, P3, E1, E0 in K.
    vpcx V ltac:(fun pcx => eapply (n14_nob2 Q SP _ (set_pc v pcx)));
      [exact SP0| exact SPB| unfold set_pc; vat_close; exact V| eassumption| exact K8|].
    intros m' z11 V' MI' MU' WM'.
    eapply K; [vat_pc_exact V'| exact MI'| opc_to MU' WM'| munch_join MU MU'| eapply wmono_trans; [exact WM| exact WM']]. }
  br_f B2. try clear B2.
  destruct (u8_at14 (set_pc v (u8_pc v)) P (mv_pc v + 1) P1 LT2) as [E1 P2].
  (* ld a4,520(sp) ; add a5,a3,1 ; sd a5,536(sp) ; add a1,a4,a3 ; lbu a1,0(a1) ; bgeu a5,a2 *)
  zstep. zstep. zstep. zstep. rdbyte P (mv_prog v) (mv_pc v + 1) PB. zstep.
  destruct (Z.ltb_spec (mv_pc v + 1 + 1) (mv_frame_end v)) as [LT3|GE3].
  2: { (* ===== two bytes: flag 0 ===== *)
    br_t B3. try clear B3.
    destruct (u8_end14 (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) P (mv_pc v + 1 + 1) P2 GE3) as [E2 P3].
    rewrite E2, P3, E1, E0 in K.
    (* + 0x2024: li s1,0 (falls into + 0x2028) *)
    zstep.
    vpcx V ltac:(fun pcx => eapply (n14_modeC Q SP _ _ _ (set_pc v pcx)));
      [exact SP0| exact SPB| unfold set_pc; vat_close; exact V| eassumption| exact K8| apply zbyte_at_range| lia|].
    intros m' z10 z11 z12 z13 V' MI' MU' WM'.
    eapply K; [vat_pc_exact V'| exact MI'| opc_to MU' WM'| munch_join MU MU'| eapply wmono_trans; [exact WM| exact WM']]. }
  br_f B3. try clear B3.
  destruct (u8_at14 (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) P (mv_pc v + 1 + 1) P2 LT3) as [E2 P3].
  rewrite E2, P3, E1, E0 in K.
  (* add a3,a3,2 ; sd a3,536(sp) ; add a4,a4,a5 ; lbu s1,0(a4) ; j + 0x2028 *)
  zstep. zstep. zstep. rdbyte P (mv_prog v) (mv_pc v + 1 + 1) PB. zstep.
  vpcx V ltac:(fun pcx => eapply (n14_modeC Q SP _ _ _ (set_pc v pcx)));
    [exact SP0| exact SPB| unfold set_pc; vat_close; exact V| eassumption| exact K8| apply zbyte_at_range| apply zbyte_at_range|].
  intros m' z10 z11 z12 z13 V' MI' MU' WM'.
  replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in K by lia.
  eapply K; [vat_pc_exact V'| exact MI'| opc_to MU' WM'| munch_join MU MU'| eapply wmono_trans; [exact WM| exact WM']].
Qed.


Local Ltac unf2 := unfold P_N14_ENTRY, P_N14_NOB2, P_N14_MODE, P_N14_CAP, P_N14_RET_MALLOC, P_N14_RET_I1, P_N14_RET_I2, P_N14_RET_NOTE,
                         P_N14_RET_HPUT, P_N14_RET_MSG, P_N14_SKIP, P_N14_CNT_OK, P_N14_CNT_SKIP, P_N14_CNT_LIBERR, P_N14_FMT in *.

(* ===================================================================== *)
(** ** + 0x12cc: the inlined dsl_zalloc's cap rows -> + 0x2470 (SKIP) | tramp_alloc_raw_malloc's entry, a0 = 128 *)
(* ===================================================================== *)
Lemma n14_cap : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> mv_live v <= 4194304 ->
  (* the cap refuses: the SKIP rows *)
  (4194304 < mv_live v + 128 -> forall (z10 z11 z12 : word),
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_N14_SKIP) fc None m (seg_rom psegs))) ->
  (* the cap passes: at the allocator's entry *)
  (mv_live v + 128 <= 4194304 -> forall (z11 z12 : word),
     evt psegs Q (MS (mkR (Z_to_bv 64 P_N14_RET_MALLOC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 128) z11 z12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 128) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_CAP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PC LIVE KR KA. unf2.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in PC. destruct PC as [PC PCB].
  pose proof (wf_live v WF) as RL. unfold zu64 in RL.
  vat_open V.
  (* ld a0,704(sp) ; lui a1,        ; ld a2,200(sp) ; add a0,a0,a2 ; addw a1,a1,-1 ; bgeu a0,a1 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite cap80_ltu by lia.
  destruct (Z.ltb_spec 4194304 (mv_live v + 128)) as [BIG|OK]; cbn [negb]; cbv iota.
  - (* j + 0x2470 *)
    zstep. eapply (KR BIG).
  - (* li a0,128 ; li s3,128 ; jal tramp_alloc_raw_malloc *)
    zstep. zstep. zstep. eapply (KA OK).
Qed.

(* ===================================================================== *)
(** ** + 0x12f4: back from the allocator: memset, the link, the hook cells, the init's entry *)
(* ===================================================================== *)
(** what the rows leave: [m1] = LINKED (+ 0x1334: the memset and its four link stores done), [m2] = the two hook cells
    stored too (the z_stream at A + 16, written out) *)
Definition n14_filled (SP A : Z) (v : vmc) (m m1 m2 : word -> option byte) : Prop :=
  munch [(A, A + 128); (SP + 520 + 176, SP + 520 + 192)] m m1 /\ wmono psegs m m1 /\ mem_inv psegs m1
  /\ rw_cells psegs m1 A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 128); CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))]
  /\ VAT psegs m1 (SP + 520) (set_arena v A (mv_live v + 128))
  /\ munch [(A + 16 + 64, A + 16 + 80)] m1 m2 /\ wmono psegs m1 m2 /\ mem_inv psegs m2
  /\ rw_cells psegs m2 (A + 16) [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook);
                                 C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)]
  /\ VAT psegs m2 (SP + 520) (set_arena v A (mv_live v + 128)).

(** a fact kept out of the stepper's sight while later rows run *)
Definition hid14 (X : Prop) : Prop := X.

Lemma n14_fill : forall (Q : machine_state -> Prop) (SP A wb pl : Z) (v : vmc) (k : pconst) (af rp : Z) (junk : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->
  rw_cells psegs m A [CB (Z.to_nat 128) junk] -> 0 < A -> A + 128 <= SP ->
  (A + 128 <= PDSL_STATICS \/ PDSL_STATICS + 88 <= A) ->
  (pl = 0 \/ pl = 1) ->
  (* plain: at inflateInit_'s entry *)
  (pl = 1 -> forall (m1 m2 : word -> option byte) (z5 z6 z7 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
     n14_filled SP A v m m1 m2 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_N14_RET_I1) (Z_to_bv 64 SP) x3 x4 z5 z6 z7 (Z_to_bv 64 wb) (Z_to_bv 64 pl)
                      (Z_to_bv 64 (A + 16)) (Z_to_bv 64 AddrP.d_lit_zlib_version) (Z_to_bv 64 112) z13 z14 z15 z16 z17
                      (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 z28 z29 z30 z31)
           F (Z_to_bv 64 AddrP.f_inflateInit_) fc None m2 (seg_rom psegs))) ->
  (* not plain: at inflateInit2_'s entry *)
  (pl = 0 -> forall (m1 m2 : word -> option byte) (z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 : word),
     n14_filled SP A v m m1 m2 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_N14_RET_I2) (Z_to_bv 64 SP) x3 x4 z5 z6 z7 (Z_to_bv 64 wb) (Z_to_bv 64 pl)
                      (Z_to_bv 64 (A + 16)) (Z_to_bv 64 wb) (Z_to_bv 64 AddrP.d_lit_zlib_version) (Z_to_bv 64 112) z14 z15 z16 z17
                      (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 z28 z29 z30 z31)
           F (Z_to_bv 64 AddrP.f_inflateInit2_) fc None m2 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) (Z_to_bv 64 pl) (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 128) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_RET_MALLOC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PC FAR BLK A0 AR SEPF PL KP KN. unf2.
  change (PDSL_STATICS + 4) with AddrP.d_fa_ready in FAR.   (* one numeral base: the byte's load finds its cell *)
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in PC. destruct PC as [PC PCB]. unfold PDSL_STATICS in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  pose proof (munch_refl [(A, A + 128); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* bnez a0 (taken) ; mv s2,a0 ; li a2,128 ; li a1,0 ; jal memset *)
  zstep. br_t Br. try clear Br. zstep. zstep. zstep. zstep.
  vat_open V.
  call (memset_specZ A 0 128); [lia| lia| lia| lia| exact BLK| exact MI|].
  rename MI0 into MI.
  change (0 mod 256) with 0 in POST.
  pose proof (zero_block_split' _ A 112 ltac:(lia) POST) as [BH BP]. clear POST.
  (* ld a0,696(sp) ; sd s3,8(s2) ; sd a0,0(s2) ; ld a0,704(sp) ; auipc a1 ; ld s8,256(sp) ; lbu a2,4(s8) ; add a0,a0,128 ;
     sd s2,696(sp) ; sd a0,704(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* LINKED (+ 0x1334): keep its facts out of the stepper's sight *)
  at_mem ltac:(fun m1 =>
    assert (HL : hid14 (munch [(A, A + 128); (SP + 520 + 176, SP + 520 + 192)] m m1 /\ wmono psegs m m1 /\ mem_inv psegs m1
                        /\ rw_cells psegs m1 A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 128); CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))]
                        /\ VAT psegs m1 (SP + 520) (set_arena v A (mv_live v + 128))));
    [ unfold hid14; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split;
      [ apply (proj2 (rw_cells_app psegs m1 A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 128)] [CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))]));
        split; [exact BH| cbn [cells_size csize Nat.add]; replace (A + Z.of_nat 16) with (A + 16) by lia; exact BP]
      | unfold set_arena; vat_close; exact V ]
    | pose proof (munch_refl [(A + 16 + 64, A + 16 + 80)] m1) as MUh; pose proof (wmono_refl psegs m1) as WMh ]).
  clear MU WM BH.
  (* the new z_stream's 112 bytes as five cells: [0,64) | zalloc | zfree | opaque | [88,112) *)
  assert (E112 : sum_nat [64; 8; 8; 8; 24]%nat = Z.to_nat 112) by (vm_compute; reflexivity).
  pose proof (rw_cells_split_CB psegs _ (A + 16) [] (Z.to_nat 112) _ [] [64; 8; 8; 8; 24]%nat BP E112) as QC5. cbn [mk_CB_cells app] in QC5. clear BP.
  replace (firstn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112))) with (repeat (Z_to_bv 8 0) 64) in QC5 by (vm_compute; reflexivity).
  replace (firstn 8 (skipn 8 (skipn 8 (skipn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112)))))) with (repeat (Z_to_bv 8 0) 8) in QC5 by (vm_compute; reflexivity).
  replace (firstn 24 (skipn 8 (skipn 8 (skipn 8 (skipn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112))))))) with (repeat (Z_to_bv 8 0) 24) in QC5 by (vm_compute; reflexivity).
  (* auipc a0 ; add a1,a1,-400 ; add a0,a0,-316 ; neg a2,a2 ; and a1,a2,a1 ; and a0,a2,a0 ; add s3,s2,16 ; sd a1,80(s2) ;
     sd a0,88(s2) ; bnez s1 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* the opaque cell (never stored: memset's zeros) as a word *)
  apply (rw_cells_cb_words _ (A + 16) [CB 64 (repeat (Z_to_bv 8 0) 64); C8 _; C8 _] 1 (repeat (Z_to_bv 8 0) 8) [CB 24 (repeat (Z_to_bv 8 0) 24)]) in QC5.
  cbn [zcells zjunks app] in QC5.
  lazymatch type of QC5 with context [C8 (Z_to_bv 64 (zjunk ?X))] =>
    replace (Z_to_bv 64 (zjunk X) : word) with (Z_to_bv 64 0 : word) in QC5 by (apply bv_eq; vm_compute; reflexivity) end.
  destruct PL as [P0|P1]; subst pl.
  - br_f Br. try clear Br.
    (* j + 0x2a10 ; auipc a0 ; add a2,a0,-1034 ; li a3,112 ; mv a0,s3 ; mv a1,s0 ; jal inflateInit2_ *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply KN; [reflexivity|].
    unfold n14_filled. unfold hid14 in HL. destruct HL as (h1 & h2 & h3 & h4 & h5).
    split; [exact h1|]. split; [exact h2|]. split; [exact h3|]. split; [exact h4|]. split; [exact h5|].
    split; [exact MUh|]. split; [exact WMh|]. split; [eassumption|]. split; [exact QC5| unfold set_arena; vat_close; exact V].
  - br_t Br. try clear Br.
    (* auipc a0 ; add a1,a0,678 ; li a2,112 ; mv a0,s3 ; jal inflateInit_ *)
    zstep. zstep. zstep. zstep. zstep.
    eapply KP; [reflexivity|].
    unfold n14_filled. unfold hid14 in HL. destruct HL as (h1 & h2 & h3 & h4 & h5).
    split; [exact h1|]. split; [exact h2|]. split; [exact h3|]. split; [exact h4|]. split; [exact h5|].
    split; [exact MUh|]. split; [exact WMh|]. split; [eassumption|]. split; [exact QC5| unfold set_arena; vat_close; exact V].
Qed.

(* ===================================================================== *)
(** ** back from the init: the note's arguments *)
(* ===================================================================== *)
(** + 0x1374 (plain): mv s2,a0 ; li s0,15 ; j + 0x2a2c ; the arguments ; jal dsl_note *)
Lemma n14_note1 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_N14_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 15) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_N14_FMT)
                   (Z_to_bv 64 15) x9 x10 x15 x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_RET_I1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unf2.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** + 0x2a28 (not plain): mv s2,a0 ; (+ 0x2a2c) the arguments ; jal dsl_note *)
Lemma n14_note2 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_N14_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_N14_FMT)
                   x8 x9 x10 x15 x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_RET_I2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unf2.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** back from inflateInit_ (plain) or inflateInit2_: the note's arguments, one statement for both returns (11-15
    P_infnewO.v:142 n14_note_any) *)
Lemma n14_note_any : forall (F : bvmap 5 word) (fc : bv 32) (SP : Z) (plain : bool) (wb0 : Z) (Q : machine_state -> Prop) (m : word -> option byte)
    (rcw : word) (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q
    (MS (mkR (Z_to_bv 64 P_N14_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (if plain then 15 else wb0)) (Z_to_bv 64 (if plain then 1 else 0))
             (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_N14_FMT) (Z_to_bv 64 (if plain then 15 else wb0)) (Z_to_bv 64 (if plain then 1 else 0)) rcw
             x15 x16 x17 rcw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR (Z_to_bv 64 (if plain then P_N14_RET_I1 else P_N14_RET_I2)) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb0) (Z_to_bv 64 (if plain then 1 else 0))
             rcw x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (if plain then P_N14_RET_I1 else P_N14_RET_I2)) fc None m (seg_rom psegs)).
Proof.
  intros F fc SP [|] wb0 Q m rcw x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 SP0 SPB K.
  - eapply (n14_note1 Q SP m F fc); [exact SP0| exact SPB| exact K].
  - eapply (n14_note2 Q SP m F fc); [exact SP0| exact SPB| exact K].
Qed.

(* ===================================================================== *)
(** ** + 0x2a48: back from the note: s5, s4 as every tail wants them ; the rc test *)
(* ===================================================================== *)
(** rc = 0: dsl_hput(V, 4, s3, wb + 64) *)
Lemma n14_noted_ok : forall (Q : machine_state -> Prop) (SP wb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_N14_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 4)
                   x19 (Z_to_bv 64 (wb + 64)) x14 x15 x16 x17 (Z_to_bv 64 0) x19 (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 x24
                   x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_hput) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unf2.
  (* li s5,1 ; add s4,sp,712 ; beqz s2 (taken) *)
  zstep. zstep. zstep. try (br_t Br; try clear Br).
  (* + 0x2a8c: add a3,s0,64 ; add a0,sp,520 ; li a1,4 ; mv a2,s3 ; jal dsl_hput *)
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** rc <> 0: note_msg(V, s3) *)
Lemma n14_noted_err : forall (Q : machine_state -> Prop) (SP rc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  -2^31 <= rc < 2^31 -> rc <> 0 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_N14_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) x19 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rc) x19 (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_note_msg) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rc) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RCR RN K. unf2.
  (* li s5,1 ; add s4,sp,712 ; beqz s2 (not taken) *)
  zstep. zstep. zstep.
  if_cases Br.
  { (* taken would mean rc mod 2^64 = 0 *)
    exfalso. zify_cond Br.
    rewrite ?Z_to_bv_unsigned in Br. unfold bv_wrap, bv_modulus in Br. change (2 ^ Z.of_N 64) with 18446744073709551616 in Br.
    try (change 18446744073709551615 with (Z.ones 64) in Br; rewrite Z.land_ones in Br by lia; change (2 ^ 64) with 18446744073709551616 in Br).
    revert Br. clear - RCR RN. intros Br. Z.div_mod_to_equations. lia. }
  (* add a0,sp,520 ; mv a1,s3 ; jal note_msg *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2aa0 (back from dsl_hput): j + 0x1eac ; ld s3,264(sp) ; j + 0x1f70 = acct_tailK_r2's P_TAIL_RC0_S3 *)
(* ===================================================================== *)
Definition P_N14_RC0_S3 : Z := (addr! (AddrP.f_target_run + 0x1f70)).
Lemma n14_hput_ret : forall (Q : machine_state -> Prop) (SP op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 op)
                   x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_RC0_S3) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR OPC K. unf2. unfold P_N14_RC0_S3.
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** the three rc folds, up to the accounting tail's rc entries (row P_H1_ACCT owns the rest) *)
(* ===================================================================== *)
(** the V bytes a fold writes: last_rc [V+116, V+120) and digest [V+160, V+168) *)
Definition fold_fp14 (SP : Z) : list (Z * Z) := [(SP + 520 + 116, SP + 520 + 120); (SP + 520 + 160, SP + 520 + 168)].

(** the rc 0 fold multiplies by P^2 mod 2^64 in one [mul] (clang folded [xor 0]) *)
Lemma acct0_P2 : forall d op, Z_to_bv 64 (Z.lxor d op * 956575116354345) = Z_to_bv 64 (acct_digest d op 0).
Proof.
  intros d op. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  unfold acct_digest, P_FNV_PRIME. rewrite Z.lxor_0_r. rewrite Z.mod_mod by lia.
  rewrite Z.mul_mod_idemp_l by lia. rewrite <- Z.mul_assoc.
  rewrite <- (Z.mul_mod_idemp_r _ (1099511628211 * 1099511628211)) by lia.
  reflexivity.
Qed.

(** + 0x2aa0 (back from dsl_hput): j + 0x1eac ; ld s3,264(sp) ; j + 0x1f70 ; digest := (digest ^ op) * P^2 ; last_rc := 0 ;
    j + 0x3af8 *)
Lemma n14_put_back : forall (Q : machine_state -> Prop) (SP op : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  0 <= op < 2^64 -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] ->
  (forall (m' : word -> option byte) (y10 y11 : word),
     VAT psegs m' (SP + 520) (set_digest_rc v (acct_digest (mv_digest v) op 0) 0) ->
     munch (fold_fp14 SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 op)
                      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_N14_CNT_OK) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI OPR OPC K. unf2.
  pose proof (munch_refl (fold_fp14 SP) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold fold_fp14 in MU.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  vat_open V.
  (* j + 0x1eac ; ld s3,264(sp) ; j + 0x1f70 *)
  zstep. zstep. zstep.
  (* ld a0,680(sp) ; xor a0,a0,s3 ; li a1,435 ; sll 28 ; add 23 ; sll 13 ; add 809 ; mul ; sw zero,636(sp) ; sd a0,680(sp) ; j *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| unfold fold_fp14; exact MU| exact WM| eassumption].
  unfold set_digest_rc. vat_close. rewrite <- acct0_P2. rewrite ?Z_to_bv_mod64'. exact V.
Qed.

(** + 0x2a60 (back from note_msg): digest := ((digest ^ op) * P ^ 1) * P ; last_rc := 1 ; j + 0x3b18 *)
Lemma n14_msg_back : forall (Q : machine_state -> Prop) (SP op : Z) (v : vmc) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m -> PCONSTS m SP k af rp ->
  0 <= op < 2^64 -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' (SP + 520) (set_digest_rc v (acct_digest (mv_digest v) op 1) 1) ->
     munch (fold_fp14 SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19
                      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_N14_CNT_LIBERR) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PC OPR OPC K. unf2.
  pose proof (munch_refl (fold_fp14 SP) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold fold_fp14 in MU.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME in PC. destruct PC as [PC PCB].
  vat_open V.
  (* ld a0,680(sp) ; ld a1,264(sp) ; xor ; li a1,1 ; ld a2,272(sp) ; mul ; xor 1 ; mul ; sw a1,636(sp) ; sd a0,680(sp) ; j *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| unfold fold_fp14; exact MU| exact WM| eassumption].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  try (change 18446744073709551615 with (Z.ones 64) in V; rewrite !Z.land_ones in V by lia;
       change (2 ^ 64) with 18446744073709551616 in V).
  exact V.
Qed.

(** + 0x2470 (SKIP): digest := ((digest ^ op) * P ^ 2) * P ; last_rc := 2 ; s8, s5, s4 again ; j + 0x3b08 *)
Lemma n14_skip : forall (Q : machine_state -> Prop) (SP op : Z) (v : vmc) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m -> PCONSTS m SP k af rp ->
  0 <= op < 2^64 -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' (SP + 520) (set_digest_rc v (acct_digest (mv_digest v) op 2) 2) ->
     munch (fold_fp14 SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19
                      (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_N14_CNT_SKIP) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_N14_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PC OPR OPC K. unf2.
  pose proof (munch_refl (fold_fp14 SP) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold fold_fp14 in MU.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME in PC. destruct PC as [PC PCB]. unfold PDSL_STATICS in *.
  vat_open V.
  (* ld a0,680(sp) ; ld a1,264(sp) ; xor ; li a1,2 ; ld a2,272(sp) ; mul ; xor 2 ; mul ; sw a1,636(sp) ; sd a0,680(sp) ;
     ld s8,256(sp) ; li s5,1 ; add s4,sp,712 ; j *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| unfold fold_fp14; exact MU| exact WM| eassumption].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  try (change 18446744073709551615 with (Z.ones 64) in V; rewrite !Z.land_ones in V by lia;
       change (2 ^ 64) with 18446744073709551616 in V).
  exact V.
Qed.



(* ===================================================================== *)
(** ** the model (P_infnewO.v l.77-104)                                    *)
(* ===================================================================== *)
Definition n14_create_k (plain : bool) (wb0 : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj Z :=
  let wb := if plain then 15 else wb0 in
  r <- ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else wb)) ;;
  let '(os, zr) := r in
  znote ps_so set_so_ps (s"inf_new wb=" ++ sdecZ wb ++ s" plain=" ++ sdecZ (if plain then 1 else 0) ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
  match os with
  | Some ist =>
      if zr_rc zr =? Z_OK then
        _ <- DslPrimD.dsl_hput DslZlib.Lz (z_killD (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free)) K_INF (Some (ZO_inf (zr_strm zr) ist)) (wb + WB_BIAS) ;; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_OK
      else (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr) ;;; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_LIBERR)
  | None => ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr) ;;; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_LIBERR
  end.

Lemma op_inf_new14_unfold : ZArmsGen.op_inf_new raw_malloc raw_free ps_so set_so_ps =
  (bs <- DslPrimD.dsl_choice 8 ;; md <- DslPrimD.dsl_choice 5 ;;
   plain <- DslPrimD.dsl_flag ;;
   ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
   if negb ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP
   else n14_create_k plain (ZArmsGen.iwb_of (8 + Z.of_N bs) md)).
Proof. reflexivity. Qed.

Lemma n14_init_eq : forall (plain : bool) wb0,
  ZHooksD.zliftD raw_malloc raw_free (T:=DslZlib.zt) (H:=DslZlib.zobj) req_fa G0
    (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else (if plain then 15 else wb0)))
  = ZHooksD.zliftD raw_malloc raw_free (T:=DslZlib.zt) (H:=DslZlib.zobj) req_fa G0
    (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else wb0)).
Proof. intros [|] wb0; reflexivity. Qed.

(** the note's line (P_infnewO.v l.107-120) *)
Definition in_line14 (wb pl rc : Z) : list Z := s"inf_new wb=" ++ sdecZ wb ++ s" plain=" ++ sdecZ pl ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma in_line14_len : forall a b e, 1 <= zlength (in_line14 a b e) <= 239.
Proof.
  intros a b e. unfold in_line14, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length a) as L1. pose proof (sdecZ_length b) as L2. pose proof (sdecZ_length e) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma in_line14_bytes : forall a b e, Forall (fun ch => 0 <= ch < 256) (in_line14 a b e).
Proof.
  intros a b e. unfold in_line14, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** dsl_hput's D-state step, seen through mf (P_infnewO.v l.123) *)
Lemma mf0_hput_shape14 : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8D dA))) dk -> d_pc dA <= d_fe dA -> mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (prstep_mf _ _ (u8D_prstep dA) PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma nodup_app3_14 {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.

(* ===================================================================== *)
(** ** two program choices (A_wantdefO.v l.67-77, A_wantinfO.v l.59 over the free hp) *)
(* ===================================================================== *)
Lemma upd_pr_updW : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pcW : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rngW : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_feW : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_transW : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_updW.
  rewrite upd_pr_pcW, upd_pr_feW in B2. rewrite upd_pr_rngW in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma choices2_simO : forall (hp : option DslZlib.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  vm_rel hp PAY CFG (snd (choiceD 5 (snd (choiceD 8 d)))) (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
  /\ vm_wf (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ dkeep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ prstep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ ZArmsGen.iwb_of (8 + Z.of_N (fst (choiceD 8 d))) (fst (choiceD 5 (snd (choiceD 8 d)))) = wi_wbP c P
  /\ -15 <= wi_wbP c P <= 47.
Proof.
  intros hp PAY CFG d c REL WF P.
  assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
            fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
            /\ vm_wf (snd (choiceD n dd)) /\ dkeep dd (snd (choiceD n dd)) /\ prstep dd (snd (choiceD n dd)) /\ d_prog (snd (choiceD n dd)) = d_prog d).
  { intros n dd cc R W EP Hn. pose proof (u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
    unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|]. destruct K1 as [X _]. congruence. }
  destruct (STEP 8%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
  destruct (STEP 5%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & S2 & E2).
  rewrite F1, F2.
  pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (set_pc c (u8_pc c)) P) as B2.
  split; [exact R2|]. split; [exact W2|].
  split; [eapply dkeep_trans; [exact K1| exact K2]|].
  split; [eapply prstep_transW; [exact S1| exact S2]|].
  set (b1 := u8_val c P) in *. set (b2 := u8_val (set_pc c (u8_pc c)) P) in *.
  pose proof (Z.mod_pos_bound b1 8 eq_refl) as M1. pose proof (Z.mod_pos_bound b2 5 eq_refl) as M2.
  split.
  - unfold wi_wbP. fold b1 b2. f_equal.
    + rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
    + rewrite Z2N.inj_mod by lia. reflexivity.
  - unfold wi_wbP, ZArmsGen.iwb_of. fold b1 b2.
    repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; lia.
Qed.

(* ===================================================================== *)
(** ** the grant's D-state (11-15 PA_zsite.v l.68-85, A_wantdefO.v l.80), over zinl_mallocO_r2's zgrant *)
(* ===================================================================== *)
Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.

Lemma zgrant_fields : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. dvcbn. repeat split; reflexivity. Qed.

Lemma zgrant_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; dvcbn; try assumption.
  - apply zgrow_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

Lemma zgrant_mfW : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(* ===================================================================== *)
(** ** the live cap refuses (P_zinlO.v l.157, model only)                  *)
(* ===================================================================== *)
Lemma zinl_refusedO {rc : runConstT} :
  forall (d : DS) (st : PState) (n : Z) (Q : bool * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    0 <= n <= 65536 -> 0 <= d_live d -> 4194304 < d_live d + (16 + n) ->
    evt psegs (Q (false, d) st) ms ->
    implM psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st Q ms.
Proof.
  intros d st n Q ms NR LV0 BIG K.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc.
  change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
  change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
  apply implM_getD. cbv beta zeta.
  destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
  { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
  destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
  - apply implMD_ret. exact K.
  - exfalso. apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia. cbn in LOK. lia.
Qed.



(** (11-15 P_arm_lib.v:76,    ) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 P_infnewO.v:223 presP_W17V14,    ) over r2's winArmP: a munch inside the op word [SPF+264, +272) and
    [SPF+280, SPF+1224) keeps what [presP F (winArmP F)] protects *)
Lemma presP_armA14 {rc : runConstT} : forall F st LA LBL m m' W,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 272) \/ (ac_sp F + 280 <= fst iv /\ snd iv <= ac_sp F + 1224)) W ->
  presP F (winArmP F) m m'.
Proof.
  intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_sp F \/ (ac_sp F <= x /\ ~ winArmP F x)) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in H1. lia. }
  unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. split; assumption.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. left. lia.
  - unfold ralloc_static in NU. apply OUT. left. lia.
Qed.

(** an 8-byte word cell read as 8 bytes *)
Lemma rw_cells_c8_cb8 : forall m A (w : word), rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (le8 w)].
Proof.
  intros m A w H. eapply rw_cells_recast; [exact H| | |].
  - cbn [cells_wf cell_wf]. rewrite length_le8. tauto.
  - cbn [cells_bytes cbytes]. reflexivity.
  - cbn [cells_size csize]. reflexivity.
Qed.

(** (11-15 A_wantdefO.v:90,    ) a fresh block is apart from every other heap block *)
Lemma fresh_apartW {rc : runConstT} : forall st (LB LA LBL : list block) (b b' : block) m,
  RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof.
  intros st LB LA LBL b b' m HP Hb'.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
  { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
  cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
  assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
  eapply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; right; left; reflexivity| | exact NE].
  apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
Qed.

(** (11-15 P_infnewO.v:244 presP_fresh14,    ) the stores into the block just granted keep every client address *)
Lemma presP_fresh14 {rc : runConstT} : forall F st LA LBL (p : bptr) (A : Z) m m' W,
  RHEAP st (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL) m -> pactx_ok F -> rblock_range A (16 + 112) ->
  munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => A <= fst iv /\ snd iv <= A + 128) W -> presP F (winVP F) m m'.
Proof.
  intros F st LA LBL p A m m' W HP AOK BR MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < A \/ A + 128 <= x) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. lia. }
  unfold pclient, winVP, plib_w, GLOBALS_TOP, P_V_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. lia.
  - destruct HC as (b & Hb & Hr).
    pose proof (fresh_apartW st (ac_lb F) LA LBL (p, A, 16 + 112) b m HP ltac:(apply in_or_app; left; exact Hb)) as D.
    cbn [blk_addr blk_size fst snd] in D. apply OUT. lia.
  - apply OUT. lia.
Qed.

(** the four pscratch cells lie at/above SPF and outside V: a presP over winVP keeps them *)
Lemma pscratch_presV {rc : runConstT} : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
Proof.
  intros F m m' AOK ((scr & S0) & (hn & S1) & (hl & S2) & (loc & S3)) PR.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME in *.
  unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF in *.
  split; [exists scr; eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S0| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]|].
  split; [exists hn; eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S1| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]|].
  split; [exists hl; eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S2| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]|].
  exists loc; eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S3| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia].
Qed.

(** the init's D-state move (11-15 P_infnewO.v l.555 MF71, as one lemma over the post's shape) *)
Lemma mf_init_shape : forall (d : DS) nb n, d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + 1 ->
  mf 1 d (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n).
Proof. intros d nb n PC AN. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** the init's D-state keeps dinv (11-15 P_infnewO.v l.547 DI1, as one lemma over the post's shape: fast, d abstract) *)
Lemma dinv_init_shape : forall (d : DS) nb n, dinv d -> d_alloc_n d <= n <= d_alloc_n d + 1 -> n < 2^31 ->
  (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < n) -> List.NoDup (map fst nb) ->
  (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
  dinv (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n).
Proof.
  intros d nb n DI AN ANB IDS NDnb FRS. destruct DI as [W L Ar H0 HB [FI ND]]. constructor; cbn; try assumption.
  - destruct W; constructor; cbn; try assumption; lia.
  - split.
    + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS (fst x) (in_map _ _ _ Hx)); lia|].
      eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
    + rewrite map_app. apply nodup_app3_14; [exact NDnb| exact ND|].
      intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex).
Qed.

Lemma presP_winVP_arm {rc : runConstT} : forall F m m', presP F (winVP F) m m' -> presP F (winArmP F) m m'.
Proof.
  intros F m m' PR. eapply presP_mono; [| exact PR]. intros a X. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia.
Qed.

Section Arm14.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis Z14 : zstepD 14%N = ZArmsGen.op_inf_new raw_malloc raw_free ps_so set_so_ps.
  Hypothesis acct_post_t26c0_r2 : acct_post_t26c0_r2_stmt librep hp.
  (* 11-15 P_infnewO.v l.291 MALLOC, used through the site zinl_mallocO_r2 (      , proved) *)
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis zinl_mallocO_r2 : zinl_mallocO_r2_stmt.
  (*      the arm_machP field lr_fa_ready (11-15: LibRepP.lux_fa_ready of the concrete librepPx) *)
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  (*      the arm_machP field lr_arena (11-15: trep_arena l.286 / PA_grow2 over the concrete librepPx) *)
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis zinl_grantO_r2 : zinl_grantO_r2_stmt librep hp.
  Hypothesis zinl_close2O_r2 : zinl_close2O_r2_stmt.
  (* 11-15 P_infnewO.v l.293-294 ZI / ZI_INIT_ (with A_pendCP.pend_close / plain_close): the     creating sites (      ) *)
  Hypothesis inflateInit2_siteO_r2 : inflateInit2_siteO_r2_stmt librep hp.
  Hypothesis inflateInit__siteO_r2 : inflateInit__siteO_r2_stmt librep hp.
  (* 11-15 P_infnewO.v l.292 TW; A_noteGO.note_siteG (an imported lemma in 11-15) as the R3 site *)
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  (* 11-15 P_infnewO.v l.295 HPUT ->    's hput site over a pending P (PendRep_r2;       ) *)
  Hypothesis hput_siteL_r2 : hput_siteL_stmt_r2 librep hp.
  Hypothesis acct_post_rc0_r2 : acct_post_rc0_r2_stmt librep hp.
  (* PA_notemsg.note_msg_siteO (an imported lemma in 11-15) as the R3 site; the rc 1 tail (      ) *)
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis acct_post_rc1hn_r2 : acct_post_rc1hn_r2_stmt librep hp.

  (** the two init entries as one (11-15 P_infnewO.v l.168 n14_init, over the two r2 sites) *)
  Lemma n14_init_r2 : forall (plain : bool) (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (pv wb : Z)
      (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc (librepG librep) hp F d st m c -> dinv d ->
    0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDP.ZI_TICKS < 2^31 ->
    Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
    (exists (p : bptr) (tl : list (bptr * Z)), d_arena d = (p, 128) :: tl) ->
    pv = mv_arena c + 16 -> rw_cells psegs m pv ZiStmtDP.fresh_zstream_cells' ->
    -2^31 <= wb < 2^31 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    implM psegs (zliftD raw_malloc raw_free req_fa G0
                   (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else wb)) d) st
      (iinit_post librep hp F d m c pv ((if plain then DEF_WBITS else wb) + WB_BIAS) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 pv)
               (Z_to_bv 64 (if plain then ZiStmtDP.P_ZLIB_VERSION_STR' else wb))
               (Z_to_bv 64 (if plain then ZiStmtDP.ZSTRM_SIZE' else ZiStmtDP.P_ZLIB_VERSION_STR'))
               (if plain then a3 else Z_to_bv 64 ZiStmtDP.ZSTRM_SIZE') a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz (if plain then P_INFLATEINIT__r2 else ZiStmtDP.P_INFLATEINIT2_)) fc None m (seg_rom psegs)).
  Proof.
    intros [|] F d st m c pv wb ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14.
    - eapply (inflateInit__siteO_r2 F d st m c pv); try eassumption; reflexivity.
    - eapply (inflateInit2_siteO_r2 F d st m c pv wb); try eassumption; reflexivity.
  Qed.

  Theorem inf_new_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 14%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    destruct PSCR as ((scr & SB0) & (hn & SBH) & (hl & SB1) & (loc & SB2)).
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & F3 & F4 & F5 & Frest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
    assert (N0 : mv_nbits c = 0) by (rewrite ENB; exact NB0).
    pose proof (vw_cur _ WF) as (_ & PCd & _).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite F1; unfold u8ro; exact PAY).
    (* ---- the model's head: the two choices and the flag are pure D steps ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 14%N d) with (zstepD 14%N d).
    rewrite Z14, op_inf_new14_unfold.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
    pose proof (choices2_simO hp (ac_pay F) (ac_cfg F) d c REL WF) as CS. cbv zeta in CS. fold P in CS.
    destruct CS as (REL2 & WF2 & K02 & PS02 & EQW & RW).
    rewrite EQW.
    set (d2 := snd (choiceD 5 (snd (choiceD 8 d)))) in *.
    set (v2 := set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) in *.
    eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|]. cbv beta.
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d2 v2 REL2 WF2) as (FV & REL6 & WF6 & K26).
    pose proof K02 as (KP2 & _). rewrite KP2 in FV, REL6 || idtac. fold P in FV, REL6 || idtac.
    destruct (flagD d2) as [plain d6] eqn:EF. cbn [fst snd] in FV, REL6, WF6, K26 |- *.
    set (c6 := flag_vmc v2 P) in *.
    (* ---- D-side facts for d6 ---- *)
    assert (MF02 : mf 0 d d2) by (apply prstep_mf; [exact PS02| exact PCd]).
    assert (DI2 : dinv d2) by (eapply prstep_dinv; [exact PS02| exact PCd| exact DI]).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF02); pose proof (mf_fe _ _ _ MF02); lia).
    pose proof (flagD_mf d2 PC2) as MF26. pose proof (flagD_dinv d2 DI2) as DI6. rewrite EF in MF26, DI6. cbn [snd] in MF26, DI6.
    assert (MF06 : mf 0 d d6) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF02| exact MF26| lia| lia]).
    assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF26); pose proof (mf_fe _ _ _ MF26); lia).
    assert (K06 : dkeep d d6) by (eapply dkeep_trans; [exact K02| exact K26]).
    pose proof K06 as (JP & JC & JFE & JH & JT & JA & JB & JS & JN & JOB & JOW & JDG & JTE).
    assert (EHV6 : mv_h c6 = mv_h c /\ mv_arena c6 = mv_arena c /\ pws c6 = pws c)
      by (subst c6 v2; unfold flag_vmc, pws; vmcbn; repeat split; reflexivity).
    destruct EHV6 as (EHV6 & EAR6 & PWS6).
    assert (PLR : flag_val v2 P = 0 \/ flag_val v2 P = 1) by (rewrite <- FV; destruct plain; [right| left]; reflexivity).
    (* ---- the op word: r2's hn band [SPF+264, SPF+272) ---- *)
    pose proof (rw_cells_cb_words m (ac_sp F + P_HN_OFF) [] 1 hn [] SBH) as OPC0.
    cbn [zcells zjunks app map firstn skipn] in OPC0.
    set (w264 := zjunk _) in OPC0. unfold P_HN_OFF in OPC0.
    (* ==== + 0x6dc: the two choice bytes, the op word saved, the flag, the mode switch ==== *)
    unfold arm_regsP. rewrite <- P_N14_ENTRY_arm. unfold wz in *. change (Z.of_N 14) with 14.
    apply implM_prefix'.
    eapply (n14_s0 _ (ac_sp F) 14 c P (Z_to_bv 64 w264) m FR fc);
      [lia| lia| lia| unfold P_V_OFF in V; exact V| exact PB| exact MEMI| unfold P_V_OFF in PRE; exact PRE
      | rewrite F1, F2; clear -PTOP CE ALO AL; unfold zlength in *; lia| exact N0| exact OPC0|].
    intros m4 z10 z11 z12 z13 z14 z15 v2' V4 MI4 OPC4 MU4 WM4. subst v2'.
    apply evt_done.
    (* ---- the relation re-packaged at m4 for d6 (the reads and the flag touched V's cursor and bit words and the op word) ---- *)
    unfold P_S_OFF, P_LOCALS_OFF in SB1, SB2.
    assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU4| exact WM4| cbn; lia]).
    assert (BAND4 : PCONSTS_any F m4)
      by (eapply pconsts_transport; [exact BAND| exact MU4| exact WM4| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (V4' : VAT psegs m4 (ac_sp F + P_V_OFF) c6) by (unfold P_V_OFF; exact V4).
    assert (MC4 : MemInvPc librep hp F d6 st m4 c6).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d6 st m m4 _ c c6 LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND4| exact MU4| exact WM4| exact MI4| exact ST4| exact V4'| exact REL6| exact WF6
                  | exact JA| exact JH| exact JT| exact JB| exact JP| exact JC| exact JS| exact JN| exact EAR6| exact EHV6].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PSCR4 : pscratch F m4).
    { split; [exists scr; eapply rw_cells_transport; [exact SB0| exact MU4| exact WM4| cbn; lia]|].
      split; [exists (le8 (Z_to_bv 64 14)); unfold P_HN_OFF; apply rw_cells_c8_cb8; exact OPC4|].
      split; [exists hl; unfold P_S_OFF; eapply rw_cells_transport; [exact SB1| exact MU4| exact WM4| cbn; lia]|].
      exists loc; unfold P_LOCALS_OFF; eapply rw_cells_transport; [exact SB2| exact MU4| exact WM4| cbn; lia]. }
    assert (PRA4 : presP F (winArmP F) m m4).
    { eapply (presP_armA14 F st LA LBL m m4 _); [exact HP| exact AOK| exact MU4| exact WM4|]. repeat constructor; cbn; lia. }
    clear V REL CH SCR HP LR AEF SO PAY CFG ERR UP UR MEMI ST AUX PB BAND OPC0.
    pose proof MC4 as (LA4 & LBL4 & errv4 & V4'' & REL4 & WF4 & BAND4' & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & UP4 & UR4 & MEMI4 & ST4' & AUX4).
    pose proof (u8_pre_ofA hp F d6 st m4 c6 LA4 LBL4 AOK V4'' REL4 WF4 CH4 HP4 IB14 IB24 IB34) as (WFC6 & _ & _ & _).
    pose proof REL4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV & _ & _ & _).
    pose proof (vw_live _ WF4) as RLV.
    destruct BAND4' as (af & rp & PC4).
    (* ==== + 0x12cc: the inlined dsl_zalloc's cap rows ==== *)
    change SIZEOF_z_stream with (Z.to_N 112).
    apply implM_prefix'.
    eapply (n14_cap _ (ac_sp F) c6 (ac_k F) af rp m4 FR fc);
      [lia| lia| unfold P_V_OFF in V4''; exact V4''| exact WFC6| exact MEMI4| exact PC4| rewrite ELV; lia| |].
    - (* ======== the cap refuses: DSL_SKIP; + 0x2470, the accounting tail ======== *)
      intros BIG z10' z11' z12'. apply evt_done.
      apply implMD_bind_cps.
      eapply (zinl_refusedO d6 st 112); [lia| lia| rewrite <- ELV; lia|].
      apply evt_done. cbv beta. cbn [fst snd negb]. apply implMD_ret. apply evt_done. cbn [fst snd].
      assert (AF4 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      unfold P_N14_SKIP.
      eapply (acct_post_t26c0_r2 LR_FRAME LR_VM F 14%N d d6 m m4 st c6); [| unfold P_HN_OFF, wz; exact OPC4].
      unfold acct_pre.
      split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [lia|].
      split; [exact MC4|]. split; [exact PSCR4|]. split; [exact PRA4|]. split; [exact DI6|]. split; [exact AF4| exact FRM].
    - (* ======== the cap passes: the allocator ======== *)
      intros OKc z11' z12'. apply evt_done.
      assert (LOK : d_live d6 + (16 + 112) <= 4194304) by (rewrite <- ELV; lia).
      apply implMD_bind_cps.
      eapply implMD_mono.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) 112 d6 st (ac_lb F ++ LA4 ++ LBL4) m4 FR fc errv4);
          [exact HP4| exact AUX4| lia| exact AB47| exact ST4'| exact CE| unfold ZINL_STACK_P, RMALLOC_STACK; lia| exact ERR4| exact MEMI4| lia| lia| exact LOK]. }
      cbv beta. intros [ok d7'] st5 ms5 PO.
      destruct PO as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m5 & errv5 & p & A & -> & Er & MAL).
      injection Er as -> ->. cbn [fst snd negb].
      rewrite (ret_pc_even P_N14_RET_MALLOC) by (unfold P_N14_RET_MALLOC; cbn; lia).
      pose proof MAL as (MI5 & ST5 & ERR5 & AUX5 & HPR & FAE & SOE & BR & HEAP5 & (junk & BLK5)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      (* ---- D-side facts for the granted state ---- *)
      pose proof (zgrant_fields d6 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
      set (d7 := zgrant d6 p (16 + 112)) in *.
      assert (DI7 : dinv d7) by (apply zgrant_dinv; [exact DI6| clear; lia| exact LOK]).
      assert (PC7 : d_pc d7 <= d_fe d7) by (rewrite G_pc, G_fe; exact PC6).
      assert (MF07 : mf 0 d d7) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF06| apply zgrant_mfW; exact PC6| lia| lia]).
      (* ---- at malloc's return (m5): V, the band, the fa_ready byte ride through the allocator ---- *)
      assert (V5 : VAT psegs m5 (ac_sp F + 520) c6).
      { unfold VAT in *. eapply rheap_pres_rw_cells; [exact HPR| exact V4''| left; unfold P_V_OFF; lia]. }
      assert (PC5 : PCONSTS m5 (ac_sp F) (ac_k F) af rp).
      { unfold PCONSTS in *. destruct PC4 as [PCA PCB].
        split; [eapply rheap_pres_rw_cells; [exact HPR| exact PCA| left; unfold P_BAND_OFF; lia]
               | eapply rheap_pres_rw_cells; [exact HPR| exact PCB| left; unfold P_PRIME_OFF; lia]]. }
      pose proof (LR_FA_READY _ _ _ _ _ LR4) as FAR4.
      assert (FAR5 : rw_cells psegs m5 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
      { eapply rheap_pres_rw_cells; [exact HPR| exact FAR4|].
        unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS. right; left. cbn. lia. }
      (* ---- FIN: from the init's entry on (the create tail), for both init entries ---- *)
      lazymatch goal with |- implM _ _ _ ?QQ _ =>
        assert (FIN : forall (mL mH : mem) (w9 z5 z6 z7 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
          w9 = Z_to_bv 64 (if plain then 1 else 0) ->
          n14_filled (ac_sp F) A c6 m5 mL mH ->
          implM psegs (n14_create_k plain (wi_wbP c P) d7) st5 QQ
            (MS (mkR (Z_to_bv 64 (if plain then P_N14_RET_I1 else P_N14_RET_I2)) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) z5 z6 z7
                     (Z_to_bv 64 (wi_wbP c P)) w9 (Z_to_bv 64 (A + 16))
                     (Z_to_bv 64 (if plain then AddrP.d_lit_zlib_version else wi_wbP c P)) (Z_to_bv 64 (if plain then 112 else AddrP.d_lit_zlib_version))
                     (if plain then z13 else Z_to_bv 64 112) z14 z15 z16 z17
                     (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F))
                     (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F)))
                     s11 z28 z29 z30 z31)
                FR (Z_to_bv 64 (if plain then AddrP.f_inflateInit_ else AddrP.f_inflateInit2_)) fc None mH (seg_rom psegs)))
      end.
      { intros mL mH w9 k5 k6 k7 k13 k14 k15 k16 k17 k28 k29 k30 k31 -> NF.
        destruct NF as (h1' & h2' & h3' & h4' & h5' & h6' & h7' & h8' & h9' & h10').
        (* the grant at the LINKED memory (zinl_grantO_r2) *)
        assert (G : zinl_grantP librep hp F d6 st c6 LA4 LBL4 m4 (ac_sp F) 112 st5 mL errv5 p A).
        { eapply (zinl_grantO_r2 LR_FRAME LR_ARENA F d6 st st5 m4 m5 mL c6 LA4 LBL4 errv4 errv5 (ac_sp F) 112 p A);
            first [exact AOK| exact V4''| exact REL4| exact WF4| exact CH4| exact SCR4| exact HP4| exact LR4| exact AEF4| exact SO4| exact PAY4| exact CFG4
                  | exact IB14| exact IB24| exact IB34| exact ERR4| exact UP4| exact UR4| exact MEMI4| exact AUX4| exact ST4'| exact A16| exact LOK
                  | exact MAL| exact h1'| exact h2'| exact h3'| exact h4'| exact h5'| idtac].
          all: try (unfold ZINL_STACK_P, RMALLOC_STACK; clear - ALO; lia). all: try (clear; lia). }
        pose proof G as (ZC & BRg & LOKg & VL & REL7 & WF7 & CHL & SCRL & HPL & LRL' & BPL).
        pose proof ZC as (MIL & STL & ERRL & AUXL & SOEL & AEFL & SOL & PAYL & CFGL & UPL & URL & FRKL & PR4L & RP4L).
        set (c7 := zgrow_c c6 A (16 + 112)) in *.
        assert (STH : stk psegs mH (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact STL| exact h6'| exact h7'| cbn; clear - BA4 CE ALO; lia]).
        assert (BANDL : PCONSTS_any F mL).
        { exists af, rp. unfold PCONSTS in *. destruct PC4 as [PCA PCB]. split.
          - apply (FRKL _ _ PCA); [unfold P_BAND_OFF; lia| rewrite const_cells_size; unfold P_BAND_OFF, P_V_OFF; lia].
          - apply (FRKL _ _ PCB); [unfold P_PRIME_OFF; lia| cbn; unfold P_PRIME_OFF, P_V_OFF; lia]. }
        assert (BANDH : PCONSTS_any F mH)
          by (eapply pconsts_transport; [exact BANDL| exact h6'| exact h7'| cbn; unfold P_BAND_OFF; clear - BA4 CE ALO; lia
                                        | cbn; unfold P_PRIME_OFF; clear - BA4 CE ALO; lia]).
        assert (OPCL : rw_cells psegs mL (ac_sp F + 264) [C8 (Z_to_bv 64 14)]) by (apply (FRKL _ _ OPC4); [lia| cbn; unfold P_V_OFF; lia]).
        assert (OPCH : rw_cells psegs mH (ac_sp F + 264) [C8 (Z_to_bv 64 14)])
          by (eapply rw_cells_transport; [exact OPCL| exact h6'| exact h7'| cbn; clear - BA4 CE ALO; lia]).
        (* the granted relation over librepG at mH (zinl_close2O_r2) *)
        assert (MG : MemInvPc (librepG librep) hp F d7 st5 mH c7).
        { eapply (zinl_close2O_r2 librep hp LR_FRAME F d6 d7 st st5 m4 mL mH _ c6 c7 LA4 LBL4 errv5 p A 112 (ac_sp F));
            first [exact AOK| exact IB14| exact IB24| exact IB34| exact G| exact h6'| exact h7'| exact h8'| exact STH| exact BANDH| exact h10'| exact REL7| exact WF7
                  | exact G_ar| exact G_h| exact G_t| exact G_bl| exact G_pg| exact G_cf| exact G_sc| exact G_an| idtac].
          all: try (clear; lia).
          all: try reflexivity.
          all: unfold wgrow, VSIZE, P_V_OFF; constructor; [right; right; cbn; clear; lia| constructor]. }
        pose proof MG as (LAg & LBLg & errvg & Vg & RELg & WFg & BANDg & CHg & SCRg & HPg & LRG & AEFg & SOg & PAYg & CFGg & IB1g & IB2g & IB3g & ERRg & UPg & URg & MEMIg & STg & AUXg).
        (* ==== the init (inflateInit_ / inflateInit2_ as one entry) ==== *)
        unfold n14_create_k. cbv zeta. rewrite n14_init_eq.
        set (wbp := if plain then 15 else wi_wbP c P) in *. set (pl := if plain then 1 else 0) in *.
        assert (WBP : -2^31 <= wbp < 2^31) by (subst wbp; destruct plain; lia).
        assert (WBP' : -15 <= wbp <= 47) by (subst wbp; destruct plain; lia).
        assert (PLB : -2^31 <= pl < 2^31) by (subst pl; destruct plain; lia).
        eapply implMD_bind.
        { eapply (n14_init_r2 plain F d7 st5 mH c7 (A + 16) (wi_wbP c P)
                   (Z_to_bv 64 (if plain then P_N14_RET_I1 else P_N14_RET_I2)) k5 k6 k7 (Z_to_bv 64 (wi_wbP c P)) (Z_to_bv 64 pl) k13 k14 k15 k16 k17
                   (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F))
                   (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) s11
                   k28 k29 k30 k31 FR fc);
            [ exact AOK| exact MG| exact DI7| exact (vw_sched32 _ WFg)| pose proof (vw_alloc_n _ WFg); lia| unfold ZiStmtDP.ZI_TICKS; lia
            | exact (vw_cfg _ WFg)| exact (di_ids _ DI7)
            | exists p, (d_arena d6); exact G_ar| reflexivity| exact h9'| lia| destruct plain; vm_compute; reflexivity| exact FRM ]. }
        cbv beta. intros [os zr] d1 st1 ms1 PO.
        destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & mI & nb & -> & FRM01 & RCR
                        & ED1 & AN1 & IDS1 & NDnb & PRHI & OS).
        assert (Eob1 : d_out_bytes d1 = d_out_bytes d7) by (rewrite ED1; reflexivity).
        (* the D-state after the init (11-15 P_infnewO.v l.539-555) *)
        assert (E1 : d_h d1 = d_h d7 /\ d_t d1 = d_t d7 /\ d_blocks d1 = nb ++ d_blocks d7 /\ d_arena d1 = d_arena d7 /\ d_prog d1 = d_prog d7
                     /\ d_cfg d1 = d_cfg d7 /\ d_pc d1 = d_pc d7 /\ d_fe d1 = d_fe d7) by (rewrite ED1; repeat split; reflexivity).
        destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1).
        assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d7) -> fst x <> b).
        { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DI7) as [FI _].
          pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
        assert (DI1 : dinv d1).
        { unfold ZiStmtDP.ZI_TICKS in AN1. pose proof (vw_alloc_n _ WFg) as AW.
          rewrite ED1. apply dinv_init_shape; [exact DI7| exact AN1| lia| exact IDS1| exact NDnb| exact FRS]. }
        assert (MF71 : mf 1 d7 d1) by (rewrite ED1; apply mf_init_shape; [exact PC7| unfold ZiStmtDP.ZI_TICKS in AN1; exact AN1]).
        assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (rewrite Eob1, G_ob, JOB; clear - RM3; lia).
        (* ==== back from the init: the note's arguments ==== *)
        replace (ret_pc (Z_to_bv 64 (if plain then P_N14_RET_I1 else P_N14_RET_I2))) with (Z_to_bv 64 (if plain then P_N14_RET_I1 else P_N14_RET_I2))
          by (destruct plain; apply bv_eq; vm_compute; reflexivity).
        apply implM_prefix'. eapply (n14_note_any FR1 fc1 (ac_sp F) plain (wi_wbP c P)); [lia| lia|]. apply evt_done.
        fold wbp pl.
        destruct os as [ist|].
        + (* ======== Z_OK: the stream is pending, the note, then filed ======== *)
          destruct OS as (RC0 & HZ0 & P0 & PL0 & MP1).
          eapply implMD_bind.
          { eapply (note_siteG_r2 P0 hp (pl_frame _ _ _ _ _ _ _ _ PL0) (pl_vm _ _ _ _ _ _ _ _ PL0) TW F (ac_sp F) d1 st1 mI c7 Printf_zfmts.ZF_inf_new_wb _
                      [Printf_model.PA_i wbp; Printf_model.PA_i pl; Printf_model.PA_i (zr_rc zr)] P_N14_FMT [] []).
              1: exact AOK. 1: exact MP1. 1: (apply rw_cells_nil17; clear - AL CE ALO AAB AB47; lia).
              1: (cbn; clear; lia). 1: exact A16. 1: (unfold P_VNOTE_DEPTH_r2; clear - ALO; lia).
              1: (cbn [u64s map app]; apply bytes_at_nil; clear - AL CE ALO AAB AB47; lia). 1: (vm_compute; reflexivity).
              1: (cbn [args_static_r2 arg_static_r2 app]; split; [li17 WBP|]; split; [li17 PLB|]; split; [li17 RCR| exact I]).
              1: (unfold nl; apply zline_inf_new; lia). 1: (vm_compute; reflexivity).
              1: apply in_line14_len. 1: apply in_line14_bytes. 1: (unfold zlength; cbn [length Z.of_nat]; clear; lia).
              1: exact OB1. 1: exact FRM01. }
          cbv beta. intros [] dn st2 ms2 PO2.
          destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & mN & -> & FRM02 & Ed2 & MP2 & FRc2 & PRIN & MU2 & WM2).
          cbn [snd] in Ed2. subst dn.
          set (l1 := s"inf_new wb=" ++ _ ++ _) in *.
          assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply in_line14_len).
          assert (DI2n : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
          assert (MF02n : mf 2 d (vnote_d_r2 true l1 d1)).
          { replace 2 with (0 + (1 + 1)) by reflexivity.
            eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF71| apply vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC7]| lia| lia]| lia| lia]. }
          (* the op word at mN *)
          assert (OPCI : rw_cells psegs mI (ac_sp F + 264) [C8 (Z_to_bv 64 14)])
            by (eapply (rw_cells_presP_keepO F (fun _ => False) mH mI); [exact OPCH| exact PRHI| lia| cbn; lia| intros a Ha X; exact X]).
          assert (OPCN : rw_cells psegs mN (ac_sp F + 264) [C8 (Z_to_bv 64 14)])
            by (eapply (rw_cells_presP_keepO F (winVP F) mI mN); [exact OPCI| exact PRIN| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]).
          cbv beta iota. rewrite RC0, Z.eqb_refl.
          (* ==== rc = 0: dsl_hput(V, K_INF, s, wb + 64) ==== *)
          replace (ret_pc (Z_to_bv 64 P_N14_RET_NOTE)) with (Z_to_bv 64 P_N14_RET_NOTE) by (apply bv_eq; vm_compute; reflexivity).
          unfold Z_OK.
          apply implM_prefix'. eapply (n14_noted_ok _ (ac_sp F) wbp mN FR2 fc2); [lia| lia|]. apply evt_done.
          eapply implMD_bind.
          { eapply (hput_siteL_r2 P0 F (vnote_d_r2 true l1 d1) st2 mN _ K_INF (ZO_inf (zr_strm zr) ist) (A + 16) (wbp + WB_BIAS) nb (ac_sp F) []);
              [ exact PL0| exact AOK| exact MP2| exact DI2n| apply rw_cells_nil17; lia| cbn; lia| exact A16| unfold ARM_STACK_P, KILL_STACK_P; lia
              | right; split; [reflexivity| exists (zr_strm zr), ist; reflexivity]| unfold WB_BIAS; lia
              | unfold P_N14_RET_HPUT; rewrite unsigned_lit by lia; reflexivity| exact FRM02 ]. }
          cbv beta. intros slot d3' st3 ms3 PO3. unfold hputL_post_r2 in PO3.
          destruct PO3 as (ra3 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR3 & fc3 & mE & dk & c3 & -> & FRM03 & MC3 & FRc3 & PRNE
                           & Eslot & KF3 & DK3 & Ed3 & DI3' & SL16 & PW3).
          apply implMD_ret. apply evt_done. cbn [fst snd].
          assert (MF3 : mf 2 d d3').
          { rewrite Ed3. replace 2 with (2 + 0) by reflexivity. eapply mf_trans; [exact MF02n| eapply mf0_hput_shape14; [exact KF3|]| lia| lia].
            pose proof (vw_cur _ (di_wf _ DI2n)) as (_ & X & _). exact X. }
          assert (OPCE : rw_cells psegs mE (ac_sp F + 264) [C8 (Z_to_bv 64 14)])
            by (eapply (rw_cells_presP_keepO F (winVP F) mN mE); [exact OPCN| exact PRNE| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]).
          (* the window from m4 to mE over V only, then from the entry over the arm's window *)
          assert (PRLH : presP F (winVP F) mL mH).
          { eapply (presP_fresh14 F st5 LA4 LBL4 p A mL mH _); [exact HPL| exact AOK| exact BRg| exact h6'| exact h7'|]. repeat constructor; cbn; lia. }
          assert (PR4E : presP F (winVP F) m4 mE).
          { eapply presP_trans; [exact PR4L|]. eapply presP_trans; [exact PRLH|].
            eapply presP_trans; [eapply presP_mono; [| exact PRHI]; intros a []|].
            eapply presP_trans; [exact PRIN| exact PRNE]. }
          pose proof (pscratch_presV F m4 mE AOK PSCR4 PR4E) as PSCRE.
          assert (PRAE : presP F (winArmP F) m mE) by (eapply presP_trans; [exact PRA4| apply presP_winVP_arm; exact PR4E]).
          assert (AFE : arm_frame d d3') by (eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
          replace (ret_pc (Z_to_bv 64 P_N14_RET_HPUT)) with (Z_to_bv 64 P_N14_RET_HPUT) by (apply bv_eq; vm_compute; reflexivity).
          (* + 0x2aa0: j + 0x1eac ; ld s3,264(sp) ; j + 0x1f70 ; then the rc 0 tail *)
          lazymatch goal with |- evt _ ?QQ _ => set (QQ0 := QQ) end.
          eapply (n14_hput_ret QQ0 (ac_sp F) 14 mE FR3 fc3).
          1: (clear - AL CE ALO; lia). 1: (clear - AAB AB47; lia). 1: (clear; lia). 1: exact OPCE.
          unfold P_N14_RC0_S3, QQ0.
          eapply (acct_post_rc0_r2 LR_FRAME LR_VM F 14%N d d3' m mE st3 c3).
          unfold acct_pre.
          split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [lia|].
          split; [exact MC3|]. split; [exact PSCRE|]. split; [exact PRAE|]. split; [exact DI3'|]. split; [exact AFE| exact FRM03].
        + (* ======== the init failed: the note, note_msg, DSL_LIBERR ======== *)
          destruct OS as (RCN & -> & MC1 & ma & ZM & MSG1).
          assert (OB1' : d_out_bytes d1 + 239 * 2 < 2^63) by (rewrite Eob1, G_ob, JOB; clear - RM3; lia).
          eapply implMD_bind.
          { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d1 st1 mI c7 Printf_zfmts.ZF_inf_new_wb _
                      [Printf_model.PA_i wbp; Printf_model.PA_i pl; Printf_model.PA_i (zr_rc zr)] P_N14_FMT [] []).
              1: exact AOK. 1: exact MC1. 1: (apply rw_cells_nil17; clear - AL CE ALO AAB AB47; lia).
              1: (cbn; clear; lia). 1: exact A16. 1: (unfold P_VNOTE_DEPTH_r2; clear - ALO; lia).
              1: (cbn [u64s map app]; apply bytes_at_nil; clear - AL CE ALO AAB AB47; lia). 1: (vm_compute; reflexivity).
              1: (cbn [args_static_r2 arg_static_r2 app]; split; [li17 WBP|]; split; [li17 PLB|]; split; [li17 RCR| exact I]).
              1: (unfold nl; apply zline_inf_new; lia). 1: (vm_compute; reflexivity).
              1: apply in_line14_len. 1: apply in_line14_bytes. 1: (unfold zlength; cbn [length Z.of_nat]; clear; lia).
              1: exact OB1. 1: exact FRM01. }
          cbv beta. intros [] dn st2 ms2 PO2.
          destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & mN & -> & FRM02 & Ed2 & MC2 & FRc2 & PRIN & MU2 & WM2).
          cbn [snd] in Ed2. subst dn.
          set (l1 := s"inf_new wb=" ++ _ ++ _) in *.
          assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply in_line14_len).
          assert (DI2n : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
          assert (MF12 : mf 1 d1 (vnote_d_r2 true l1 d1)) by (apply vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC7]).
          assert (MF02n : mf 2 d (vnote_d_r2 true l1 d1)).
          { replace 2 with (0 + (1 + 1)) by reflexivity. eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF71| exact MF12| lia| lia]| lia| lia]. }
          assert (OB2 : d_out_bytes (vnote_d_r2 true l1 d1) + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF12); lia).
          assert (OPCI : rw_cells psegs mI (ac_sp F + 264) [C8 (Z_to_bv 64 14)])
            by (eapply (rw_cells_presP_keepO F (fun _ => False) mH mI); [exact OPCH| exact PRHI| lia| cbn; lia| intros a Ha X; exact X]).
          assert (OPCN : rw_cells psegs mN (ac_sp F + 264) [C8 (Z_to_bv 64 14)])
            by (eapply (rw_cells_presP_keepO F (winVP F) mI mN); [exact OPCI| exact PRIN| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPL ltac:(apply in_or_app; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
          cbn [blk_addr blk_size fst snd] in G1, G2, G3, G4, G5.
          assert (MSG2 : rw_cells psegs mN (A + 16 + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]).
          { eapply rw_cells_transport; [exact MSG1| exact MU2| exact WM2|]. unfold noteW_G_r2, P_V_OFF. cbn. lia. }
          cbv beta iota.
          (* ==== rc <> 0: note_msg(V, s) ==== *)
          replace (ret_pc (Z_to_bv 64 P_N14_RET_NOTE)) with (Z_to_bv 64 P_N14_RET_NOTE) by (apply bv_eq; vm_compute; reflexivity).
          apply implM_prefix'.
          eapply (n14_noted_err _ (ac_sp F) (zr_rc zr) mN FR2 fc2); [lia| lia| exact RCR| unfold Z_OK in RCN; exact RCN|].
          apply evt_done.
          eapply implMD_bind.
          { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F (vnote_d_r2 true l1 d1) st2 mN _ (zr_strm zr) (A + 16) ma);
              [ exact AOK| exact MC2| exact ZM| exact MSG2| clear - G2; Z.div_mod_to_equations; lia| lia| lia| exact OB2| exact FRM02 ]. }
          cbv beta. intros [] dm st3 ms3 PO3.
          destruct PO3 as (r0 & r1 & r2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3 & r4 & r5 & r6 & FR3 & fc3 & mE & -> & FRM03 & Ed3 & MC3 & FRc3 & PRNE & MU3 & WM3).
          cbn [snd] in Ed3. subst dm.
          set (l2 := nm_lineP_r2 (zr_strm zr)) in *.
          assert (LL2 : zlength l2 <= 239).
          { subst l2. unfold nm_lineP_r2. match goal with |- context [if ?cc then _ else _] => destruct cc end; [unfold zlength; cbn; lia|].
            unfold zlength. rewrite length_firstn. lia. }
          apply implMD_ret. apply evt_done. cbn [fst snd].
          assert (DI3 : dinv (vnote_d_r2 true l2 (vnote_d_r2 true l1 d1))) by (apply vnote_d_dinv; [lia| exact OB2| exact DI2n]).
          assert (MF3 : mf 3 d (vnote_d_r2 true l2 (vnote_d_r2 true l1 d1))).
          { replace 3 with (2 + 1) by reflexivity. eapply mf_trans; [exact MF02n| apply vnote_d_mf; [lia|]| lia| lia].
            pose proof (vw_cur _ (di_wf _ DI2n)) as (_ & X & _). exact X. }
          assert (OPCE : rw_cells psegs mE (ac_sp F + 264) [C8 (Z_to_bv 64 14)])
            by (eapply (rw_cells_presP_keepO F (winVP F) mN mE); [exact OPCN| exact PRNE| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]).
          assert (PRLH : presP F (winVP F) mL mH).
          { eapply (presP_fresh14 F st5 LA4 LBL4 p A mL mH _); [exact HPL| exact AOK| exact BRg| exact h6'| exact h7'|]. repeat constructor; cbn; lia. }
          assert (PR4E : presP F (winVP F) m4 mE).
          { eapply presP_trans; [exact PR4L|]. eapply presP_trans; [exact PRLH|].
            eapply presP_trans; [eapply presP_mono; [| exact PRHI]; intros a []|].
            eapply presP_trans; [exact PRIN| exact PRNE]. }
          pose proof (pscratch_presV F m4 mE AOK PSCR4 PR4E) as PSCRE.
          assert (PRAE : presP F (winArmP F) m mE) by (eapply presP_trans; [exact PRA4| apply presP_winVP_arm; exact PR4E]).
          assert (AFE : arm_frame d (vnote_d_r2 true l2 (vnote_d_r2 true l1 d1))) by (eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
          rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
          replace (ret_pc (Z_to_bv 64 P_N14_RET_MSG)) with (Z_to_bv 64 P_N14_RET_MSG) by (apply bv_eq; vm_compute; reflexivity).
          unfold P_N14_RET_MSG.
          eapply (acct_post_rc1hn_r2 LR_FRAME LR_VM F 14%N d (vnote_d_r2 true l2 (vnote_d_r2 true l1 d1)) m mE st3 _); [| unfold P_HN_OFF, wz; exact OPCE].
          unfold acct_pre.
          split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [lia|].
          split; [exact MC3|]. split; [exact PSCRE|]. split; [exact PRAE|]. split; [exact DI3|]. split; [exact AFE| exact FRM03]. }
      (* ==== + 0x12f4: memset, the link, the hook cells, the init's entry ==== *)
      apply implM_prefix'.
      eapply (n14_fill _ (ac_sp F) A (wi_wbP c P) (flag_val v2 P) c6 (ac_k F) af rp junk m5 FR fc);
        [lia| lia| exact V5| exact WFC6| exact MI5| exact PC5| exact FAR5| exact BLK5| clear - BA1; lia| clear - BA4 CE ALO; lia
        | unfold PDSL_STATICS; clear - BA5 BA4 AL AH; lia| exact PLR| |].
      + (* plain: inflateInit_ *)
        intros PL1 mL mH j5 j6 j7 j13 j14 j15 j16 j17 j28 j29 j30 j31 NF. apply evt_done.
        assert (PLT : plain = true) by (destruct plain; [reflexivity| rewrite PL1 in FV; discriminate FV]). subst plain.
        eapply (FIN mL mH _ j5 j6 j7 j13 j14 j15 j16 j17 j28 j29 j30 j31); [rewrite PL1; reflexivity| exact NF].
      + (* not plain: inflateInit2_ *)
        intros PL0 mL mH j5 j6 j7 j14 j15 j16 j17 j28 j29 j30 j31 NF. apply evt_done.
        assert (PLF : plain = false) by (destruct plain; [rewrite PL0 in FV; discriminate FV| reflexivity]). subst plain.
        eapply (FIN mL mH _ j5 j6 j7 (Z_to_bv 64 0) j14 j15 j16 j17 j28 j29 j30 j31); [rewrite PL0; reflexivity| exact NF].
  Qed.
  (* ===================================================================== *)
  (** ** THE SEGMENT: P_A14_stmt = arm_stmtPxB 14, by the     lift (sites/ArmBud_r2.arm_stmtPxB_of0) *)
  (* ===================================================================== *)
  Hypothesis BK14 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 14%N.
  Hypothesis BKK14 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 14%N.

  Theorem P_A14_proof : P_A14_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A14_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 14%N).
    - apply arm_stmtPx_of. exact inf_new_core.
    - exact BK14.
    - exact BKK14.
  Qed.
End Arm14.
