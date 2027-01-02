(*                   edition            (             ;       "after the ubsan rows"): the 21 names this file shared word
   for word with                          (a1109e6e, placed) -- u8D .. u64D, dsl_u8_eval .. dsl_u64_eval, u32_funP,
   u8D_fun .. u64D_fun, the sd_pc / obyte / u16_fun / u32_funP / u64_fun lemmas -- are now only-parsing notations of
   P_vop_lib's constants (one constant per name); bindD_eval and every other item are unchanged. *)
(*                          (api r2          PLAIN, pin            , lps         ;                      ,              's
   order of       ): D17b/DP/Tr2/Pf/P_Vchk_lib.v = the helpers every r2 VM check arm (P_V2..P_V6, V_check_stmt 1..7) and the
   VM frame (P_S06_VOP) need, ONE copy, with the 11-15 names and statements carried to r2. Import it; do not prove these again.
   Contents and 11-15 sources:
   - pure: hex_aux_length, hex16_length, udigits_aux_length, udecZ_length, sdecZ_length (P_fr_note.v:82-99);
     dconst_vnote_d, vnote_d_n_fail (P_fr_vop.v:97-99; over the site's vnote_d_r2, which is the 11-15 vnote_d word for word);
     implMD_bind_eval (P_fr_u0.v:46); u8D, u16D, u32D, u64D, u32_funP and their lemmas u8D_fun .. u64D_fun, u32_funP_in
     (P_vop_lib.v:24-149, P_fr_vchk.v:317), with the evaluation lemmas dsl_u8_eval .. dsl_u64_eval proved pointwise by
     bindD_eval (the 11-15 route through functional extensionality, P_vop_lib.v:30-62, is not used, so no axiom);
   - the shared rodata of the want/got lines: P_STR_PASS = AddrP.a_target_run_72, P_STR_FAIL = AddrP.a_target_run_60, pf_str
     (P_tr_Vc.v:23-24; the r2 digest and alloc arms load these two);
   - walk: tr_Twg_ret, the return of the shared want/got note block (P_tr_Vc.v:57; r2 ra target_run+0x31ac, "bne s1,s0,T_fail;
     j join"; reached by the digest arm through target_run+0x319c and by the alloc arm through target_run+0x317c);
   - tactics: reframe_sides (P_fr_vop.v:104), note_side (P_fr_vchk.v:70, over note_siteG_r2's fmt_static_r2 / args_static_r2
     and the r2 scratch band P_BAND_OFF), close_mid (P_fr_vchk.v:206);
   - Section VchkLib (Variables librep hp; Hypotheses LR_FRAME, LR_VM = Tr2/ArmStmtP.arm_machP's fields lr_frame, lr_vm, RULING
        , the 11-15 AMP): minv_machine (P_fr_loop.v:51), l0_pre (P_fr_loop.v:166, over Tr2/Seg/H_frame_hdr2.hdr_pre),
     minv_advance (P_fr_vchk.v:175), chk_finish (P_fr_vop.v:115, the fail tail target_run+0x3414 by Tr2/Pf/P_tr_V.tr_Tfail).
     After the Section: minv_machine hp F K ..., l0_pre hp F K ..., minv_advance librep hp LR_FRAME LR_VM F K ...,
     chk_finish librep hp LR_FRAME LR_VM F K s sv m0 ok d3 st3 ms3 SP DC3 MID.
   r2 changes: V at SPF+520 (11-15: +536), frame 1328 (11-15: 1344), pactx_ok with the 7th conjunct (                   C1),
   the r2 loop register file (Tr2/PSpFrame.plregs, no x26). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase H_frame_hdr2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_tr_V.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_vop_lib.   (*                   edition (             ): u8D .. u64D, dsl_u8_eval .. dsl_u64_eval, u32_funP and their lemmas are P_vop_lib's (word for word the same) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.   (* LAST: vpost, chk_mid *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).

(* =================================================================== *)
(** ** The want/got lines' "pass" / "FAIL" strings (r2 names of the 11-15 P_tr_Vc.v:23-24 constants) *)
(* =================================================================== *)
Definition P_STR_PASS : Z := AddrP.a_target_run_72.          Definition P_STR_FAIL : Z := AddrP.a_target_run_60.
Definition pf_str (ok : bool) : Z := if ok then P_STR_PASS else P_STR_FAIL.

(* =================================================================== *)
(** ** Length facts of the kit's renderers (11-15 P_fr_note.v:82-99) *)
(* =================================================================== *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

(* =================================================================== *)
(** ** The D-state after a note (11-15 P_fr_vop.v:97-99, over note_siteG_r2.vnote_d_r2) *)
(* =================================================================== *)
Lemma dconst_vnote_d : forall K b l (d : DS), dconst K d -> dconst K (vnote_d_r2 b l d).
Proof. intros K b l d H. unfold vnote_d_r2. destruct (d_terse d); [| destruct (_ <? _)]; unfold dconst in *; dvcbn; exact H. Qed.
Lemma vnote_d_n_fail : forall b l (d : DS), d_n_fail (vnote_d_r2 b l d) = d_n_fail d.
Proof. intros b l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (_ <? _)]; dvcbn; reflexivity. Qed.

(* =================================================================== *)
(** ** The model's operand readers evaluated (11-15 P_fr_u0.v:46, P_vop_lib.v:24-149, P_fr_vchk.v:317) *)
(* =================================================================== *)
(** a pure MD step evaluated: continue with its value *)
Lemma implMD_bind_eval : forall {A B} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (d : DS) (a : A) (d' : DS) st Q ms,
  m0 d st = Monad.mret (a, d') st -> implM psegs (k a d') st Q ms -> implM psegs (bindD m0 k d) st Q ms.
Proof. intros A B m0 k d a d' st Q ms E H. unfold implM, bindD, Monad.mbind in *. rewrite E. cbn [Monad.mret ebind fst snd]. exact H. Qed.

Notation u8D := P_vop_lib.u8D (only parsing).
Notation u16D := P_vop_lib.u16D (only parsing).
Notation u32D := P_vop_lib.u32D (only parsing).
Notation u64D := P_vop_lib.u64D (only parsing).

(** one bind over an evaluated step, pointwise *)
Lemma bindD_eval : forall {A B} (m0 : MDP A) (f : A -> MDP B) (d : DS) s (x : A * DS),
  m0 d s = Monad.mret x s -> bindD m0 f d s = f (fst x) (snd x) s.
Proof. intros A B m0 f d s x E. unfold bindD, Monad.mbind. cbv beta. rewrite E. reflexivity. Qed.

Notation dsl_u8_eval := P_vop_lib.dsl_u8_eval (only parsing).

Notation dsl_u16_eval := P_vop_lib.dsl_u16_eval (only parsing).

Notation dsl_u32_eval := P_vop_lib.dsl_u32_eval (only parsing).

Notation dsl_u64_eval := P_vop_lib.dsl_u64_eval (only parsing).

(** against the machine's closed forms (over Tr2/Sp/P_u16_u64's obyte, u16_fun, u64_fun) *)
Notation u32_funP := P_vop_lib.u32_funP (only parsing).

Notation u8D_fun := P_vop_lib.u8D_fun (only parsing).

Notation sd_pc_sd_pc := P_vop_lib.sd_pc_sd_pc (only parsing).
Notation d_fe_sd_pc := P_vop_lib.d_fe_sd_pc (only parsing).
Notation d_prog_sd_pc := P_vop_lib.d_prog_sd_pc (only parsing).
Notation d_pc_sd_pc := P_vop_lib.d_pc_sd_pc (only parsing).

Notation obyte_pc := P_vop_lib.obyte_pc (only parsing).

Notation u16D_fun := P_vop_lib.u16D_fun (only parsing).

Notation u16_fun_pc := P_vop_lib.u16_fun_pc (only parsing).

Notation u32D_fun := P_vop_lib.u32D_fun (only parsing).

Notation u32_funP_pc := P_vop_lib.u32_funP_pc (only parsing).

Notation u64_fun_u32 := P_vop_lib.u64_fun_u32 (only parsing).

Notation u64D_fun := P_vop_lib.u64D_fun (only parsing).

(** the inlined dsl_u32 with all four bytes inside the frame (11-15 P_tr_Vc.v:212-219, P_fr_vchk.v:317) *)
Definition u32_at (payload : list byte) (pc : Z) : Z :=
  zbyte_at payload pc + 256 * zbyte_at payload (pc + 1) + 65536 * (zbyte_at payload (pc + 2) + 256 * zbyte_at payload (pc + 3)).
Lemma u32_at_range : forall payload pc, 0 <= u32_at payload pc < 2^32.
Proof.
  intros payload pc. unfold u32_at.
  pose proof (zbyte_at_range payload pc). pose proof (zbyte_at_range payload (pc + 1)).
  pose proof (zbyte_at_range payload (pc + 2)). pose proof (zbyte_at_range payload (pc + 3)). lia.
Qed.
Lemma u32_funP_in : forall fe payload pc, 0 <= pc -> pc + 4 <= fe -> u32_funP fe payload pc = (u32_at payload pc, pc + 4).
Proof.
  intros fe payload pc H0 H4. unfold u32_funP, u16_fun, obyte, u32_at.
  replace (pc <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1) with (pc + 2) by lia. replace (pc + 2 + 1) with (pc + 3) by lia. f_equal. lia.
Qed.

(* =================================================================== *)
(** ** The return of the shared want/got note block (11-15 P_tr_Vc.v:57; r2 ra target_run+0x31ac) *)
(* =================================================================== *)
Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_JOIN, P_T_FAIL in *.

(** "if (want != got) goto T_fail; goto join" with s1 = want, s0 = got *)
Lemma tr_Twg_ret : forall (Q : machine_state -> Prop) (SPF cfg cfgl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 got) (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if want =? got then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 got) (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x31ac))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RW RG K.
  destruct (Z.eqb_spec want got) as [E|NE].
  - assert (OK : (want =? got) = true) by (apply Z.eqb_eq; exact E). rewrite ?OK in K. unf.
    zstep. br_f Br. clear Br. zstep. exact K.
  - assert (OK : (want =? got) = false) by (apply Z.eqb_neq; exact NE). rewrite ?OK in K. unf.
    zstep. br_t Br. clear Br. exact K.
Qed.

(* =================================================================== *)
(** ** Tactics of the check arms *)
(* =================================================================== *)
(** the side goals [minv_reframe] leaves, by shape (11-15 P_fr_vop.v:104) *)
Ltac reframe_sides :=
  lazymatch goal with
  | |- pactx_ok _ => assumption
  | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
  | |- wbelow _ _ _ => unfold wbelow; repeat constructor; cbn; lia
  | |- stk _ _ _ _ => eapply stk_transport_disjoint; [eassumption| eassumption| eassumption| cbn; lia]
  | |- PCONSTS_any _ _ => idtac
  | |- vm_rel _ _ _ _ _ => idtac
  | |- vm_wf _ => idtac
  | |- _ <= _ => unfold zlength in *; lia
  | |- _ => idtac
  end.

(** the line side conditions of note_siteP_r2, by goal shape (11-15 P_fr_vchk.v:70; r2: the site's fmt_static_r2 /
    args_static_r2, the stack words below P_BAND_OFF) *)
Ltac note_side LINE :=
  lazymatch goal with
  | |- fmt_static_r2 _ _ = true => vm_compute; reflexivity
  | |- fp_calls _ _ _ = [] => vm_compute; reflexivity
  | |- args_static_r2 _ [] => exact I
  | |- renders _ _ _ => apply LINE
  | |- 1 <= zlength _ < _ => unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
  | |- Forall _ _ => repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
  | |- bytes_at _ _ _ _ => apply bytes_at_nil; lia
  | |- 8 * zlength _ <= _ => unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia
  end.

(** the end of a check arm's note: [ret ok] at the note's ra (11-15 P_fr_vchk.v:206) *)
Ltac close_mid ra ED3 :=
  cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
  destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
  cbn [snd] in *; rewrite (ret_pc_even ra) by (cbn; lia); apply implMD_ret.

(* =================================================================== *)
(** ** The invariant side of every check arm *)
(* =================================================================== *)
Section VchkLib.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (** the 11-15 AMP (arm_machP) carried as the two fields these lemmas use (RULING    ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.

  (** everything a segment lemma wants, out of the opened invariant + the context (11-15 P_fr_loop.v:51) *)
  Lemma minv_machine : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrP.img_hi + 65536 <= ac_sp F /\ ac_sp F + 1328 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof.
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  (** what the walk wants besides the V chunk, out of the opened invariant (11-15 P_fr_loop.v:166; V at SPF+520) *)
  Lemma l0_pre : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ hdr_pre (ac_sp F + 520) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    unfold P_V_OFF in *. split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold hdr_pre. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.

  (** the MemInvP of a cursor advance (dsl_u8 / u32 / u64 inline or by call): [d2 = sd_pc d pc'], V = set_pc c pc'
      (11-15 P_fr_vchk.v:175; V at SPF+520) *)
  Lemma minv_advance : forall F K (d : DS) st m m' s sv c LA LBL errv pc' W,
    spctx_ok F K -> spriv F s sv m -> dconst K d ->
    VAT psegs m (ac_sp F + 520) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> stk psegs m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
    d_pc d <= pc' <= d_fe d ->
    VAT psegs m' (ac_sp F + 520) (set_pc c pc') -> munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 520 + 24) -> disjoint_from W (ac_sp F) 520 ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    MINV F (sd_pc d pc') st m' /\ spriv F s sv m' /\ presP F (winF F) m m' /\ dconst K (sd_pc d pc') /\ vm_wf (sd_pc d pc').
  Proof.
    intros F K d st m m' s sv c LA LBL errv pc' W SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX PCR V' MU WM WB WD MI' ST'.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof DC as (DP & DCF & DR & DT & DSM). pose proof (vw_cur _ WF) as CUR.
    assert (WB' : wbelow W (ac_lo F) (ac_sp F + 1168)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d pc') (set_pc c pc')).
    { pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
      repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
    assert (WF2 : vm_wf (sd_pc d pc')) by (destruct WF; constructor; dvcbn; try assumption; lia).
    assert (SPR2 : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU| exact WM| exact WD| eapply wbelow_disjoint; [exact WB| cbn; lia]]).
    split; [| split; [exact SPR2| split; [| split; [exact DC| exact WF2]]]].
    - eapply (minv_reframe librep hp LR_FRAME LR_VM F d (sd_pc d pc') st m m' _ c (set_pc c pc') LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| exact REL2| exact WF2| exact WB'].
      all: try (dvcbn; reflexivity). all: reframe_sides. eapply spriv_band. exact SPR2.
    - eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM|]. eapply Forall_impl; [| exact WB]. intros [l h] Hx; cbn in *; lia.
  Qed.

  (** the end of a check arm: "if ok then ret tt else chk_fail" from the midpoint (11-15 P_fr_vop.v:115; the fail tail
      target_run+0x3414 is Tr2/Pf/P_tr_V.tr_Tfail) *)
  Lemma chk_finish : forall F K s sv m0 (ok : bool) (d3 : DS) st3 ms3,
    spctx_ok F K -> dconst K d3 -> chk_mid librep hp F s sv m0 (ok, d3) st3 ms3 ->
    implM psegs ((if ok then ret tt else chk_fail) d3) st3 (vpost librep hp F s sv m0) ms3.
  Proof.
    intros F K s sv m0 ok d3 st3 ms3 SP DC3 (y1 & t0 & t1 & t2 & y8 & y9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & y18 & y19 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & NF3).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    cbn [fst snd] in MI3, NF3 |- *. destruct ok.
    - apply implMD_ret. apply evt_done.
      exists y1, t0, t1, t2, y8, y9, a0, a1, a2, a3, a4, a5, a6, a7, y18, y19, t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3| exact PR3].
    - unfold chk_fail, modify. apply implMD_modify.
      destruct MI3 as (c3 & LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SC3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof (minv_machine F K d3 st3 m3 c3 LA3 LBL3 SP DC3 V3 REL3 WF3 CH3 HP3) as (WFC3 & S1' & S2' & S3' & _).
      pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E19' & _).
      unfold lregsP, plregs, wz, P_V_OFF in *.
      eapply (tr_Tfail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c3 m3 FR3 fc3); [lia| lia| exact V3| exact WFC3| exact MEMI3| rewrite E19'; lia|].
      intros m4 V4 MU4 WM4 MI4. apply evt_done.
      assert (SPR4 : spriv F s sv m4) by (eapply spriv_frame; [exact SPR3| exact MU4| exact WM4| cbn; lia| cbn; lia]).
      exists y1, t0, t1, t2, y8, y9, (Z_to_bv 64 (mv_n_fail c3 + 1)), a1, a2, a3, a4, a5, a6, a7, y18, y19, t3, t4, t5, t6, FR3, fc3, m4.
      split; [reflexivity|]. split; [exact FRM3|].
      split.
      { eapply (minv_reframe librep hp LR_FRAME LR_VM F d3 _ st3 m3 m4 _ c3 (fail_vmc c3) LA3 LBL3 errv3);
          try first [exact V3| exact REL3| exact WF3| exact CH3| exact SC3| exact HP3| exact LR3| exact AEF3| exact SO3| exact PAY3| exact CFG3| exact IB13| exact IB23| exact IB33
                    | exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK| exact MU4| exact WM4| exact MI4| exact V4].
        all: try (dvcbn; reflexivity). all: reframe_sides.
        all: lazymatch goal with
             | |- PCONSTS_any _ _ => eapply spriv_band; exact SPR4
             | |- vm_rel _ _ _ _ _ =>
                 pose proof REL3 as RL; unfold vm_rel, fail_vmc in RL |- *; dvcbn_in RL; dvcbn;
                 repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence
             | |- vm_wf _ => destruct WF3; constructor; dvcbn; try assumption; try lia
             end. }
      split; [exact SPR4|]. eapply presP_trans; [exact PR3|].
      eapply (presP_of_munch F st3 (LA3 ++ LBL3)); [exact HP3| lia| exact MU4| exact WM4| unfold wbelow; repeat constructor; cbn; lia].
  Qed.
End VchkLib.
