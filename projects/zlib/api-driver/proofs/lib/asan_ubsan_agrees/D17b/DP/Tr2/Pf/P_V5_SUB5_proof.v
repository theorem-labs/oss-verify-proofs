(*                          (api r2          PLAIN, pin            , lps         ): the proof of segment P_V5_SUB5,
   statement D17b/DP/Tr2/Seg/P_V_stmts.V_check_stmt 6 (the VM check arm "expect obj", entry target_run+0x1f10, exit the join
   target_run+0x3b30 through the fail tail target_run+0x3414 when the check fails).
                   11-15 proof                        (V_obj_proof l.354-704 and its helpers l.96-180, l.291-334), the same
   steps; the machine walk is D17b/DP/Tr2/Pf/P_V5_SUB5_walk (from the 11-15 P_tr_Vo.v). For the 2 s sentence gate the
   11-15 lemma's two big blocks are separate Section lemmas here: obj_tail (P_fr_vobj.v:388-400, its TAIL) and obj_after_ser
   (P_fr_vobj.v:565-703, everything after dsl_serialize returns); the static note facts are computed once (fmt_*_static, fp_*,
   pf_static, sfx_static_*, obj_args_static), and the obj line is proved once with the trailer flag symbolic.
   r2 changes: V at SPF+520, the S struct / line buffer at SPF+280 (no hn word in front of it), the 80-byte scratch band, the
   r2 loop register file, the arm's own register parking and its re-installation of s4 / s5 / s6 (s6 := band word 16 =
   pk_cfg (ac_k F), equal to ac_cfg F by pactx_ok's 7th conjunct,                    C1), the close that does not store h'
   back, the r2 format strings by their AddrP names, the r2 vnote site's vnote_d_r2.
   Imports (built r2 modules,            ,    ): D17b/DP/Tr2/Pf/P_fr_lib (          ), D17b/DP/Tr2/Pf/P_tr_V (           
   tr_F_stub), D17b/DP/Tr2/Pf/P_Vchk_lib (             , lead's order: minv_machine, l0_pre, minv_advance, chk_finish,
   dsl_u8_eval .. dsl_u64_eval, implMD_bind_eval, dconst_vnote_d, vnote_d_n_fail, udecZ_length, hex16_length, note_side,
   close_mid), D17b/DP/Tr2/Sp/P_u16_u64 (      ); the site statements D17b/DP/Tr2/Sites/note_siteG_r2 (        helper
   definitions), note_siteP_r2 (            ) and ser_siteP_r2 (this seat).
   Section hypotheses (RULING R1,              2): AMP (11-15 P_fr_vobj.v:57), TW (P_fr_vobj.v:58), note_siteP_r2 (11-15
   note_siteP, P_fr_note.v:423, used P_fr_vobj.v:63), ser_siteP_r2 (11-15 ser_siteP, P_fr_vobj.v:197).
   Local helpers under their 11-15 names (RULING    , each with its 11-15 source): slot_facts, pws_nthN, Z_nat_N (P_fr_td.v),
   ZN_eqb (P_fr_vchk.v), bindD_pure_eval, ser_refuses, z_serD_eval (P_vop_lib.v), minvc_reframe, rw_cells_presP,
   rw2_bytes_at, ser_close_facts, scr_recast2, scr2_recast (P_fr_vobj.v; the last three over the r2 80-byte scratch band). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2 ser_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_tr_V.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_Vchk_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_V5_SUB5_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).

(* =================================================================== *)
(** ** Pure helpers (RULING    ) *)
(* =================================================================== *)
(** 11-15 P_fr_vchk.v:644 *)
Lemma ZN_eqb : forall (a : Z) (g : N), 0 <= a -> (Z.to_N a =? g)%N = (a =? Z.of_N g).
Proof.
  intros a g Ha. destruct (Z.eqb_spec a (Z.of_N g)) as [E|NE].
  - apply N.eqb_eq. lia.
  - apply N.eqb_neq. lia.
Qed.

(** 11-15 P_fr_td.v:233 *)
Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

(** 11-15 P_vop_lib.v:30 *)
Lemma bindD_pure_eval : forall {A B} (h : DS -> A * DS) (f : A -> MDP B) d s,
  bindD (pureD h) f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B h f d s. unfold bindD, pureD. rewrite Monad.mbind_mret. destruct (h d); reflexivity. Qed.

(** dsl_serialize of the zlib target evaluated (11-15 P_vop_lib.v:168-179; [ser_val] is the site file's) *)
Definition ser_refuses (p : option DslZlib.zobj) : bool :=
  match p with Some (DslZlib.ZO_def _ ds) => dslp_win13 ds | _ => false end.
Lemma z_serD_eval : forall zser_def zser_inf kind p n (d : DS) s, ser_refuses p = false ->
  @z_serD PState bptr ps_so set_so_ps zser_def zser_inf kind p n d s = Monad.mret (ser_val zser_def zser_inf d p n, d) s.
Proof.
  intros zser_def zser_inf kind p n d s NR. unfold z_serD, ser_val.
  destruct p as [[bs|bs|z ds|z st]|]; try reflexivity; cbn [ser_refuses] in NR; try (rewrite NR; cbv iota);
    (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget; rewrite bindD_pure_eval; reflexivity).
Qed.

(** the scratch band's first two words (the obj line's stack arguments) (11-15 P_fr_vobj.v:312; r2 band of 80) *)
Lemma scr_recast2 : forall m A (scr : list byte), rw_cells psegs m A [CB 80 scr] ->
  exists (z0 z1 : Z) (rest : list byte), rw_cells psegs m A [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z1); CB 64 rest].
Proof.
  intros m A scr H.
  assert (L : length scr = 80%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([] ++ CB (8 * 2) (firstn 16 scr) :: [CB 64 (skipn 16 scr)])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R. cbn [app] in R.
  pose proof (zjunks_length 2 (firstn 16 scr)) as LZ.
  destruct (zjunks 2 (firstn 16 scr)) as [|z0 [|z1 [|z2 l]]]; cbn in LZ; try lia.
  exists z0, z1, (skipn 16 scr). exact R.
Qed.
Lemma scr2_recast : forall m A (w0 w1 : word) (rest : list byte), rw_cells psegs m A [C8 w0; C8 w1; CB 64 rest] ->
  rw_cells psegs m A [CB 80 (le8 w0 ++ le8 w1 ++ rest)].
Proof.
  intros m A w0 w1 rest H.
  assert (L : length rest = 64%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.
(** the two stored stack words as the line's stack-argument prefix (11-15 P_fr_vobj.v:163; r2 band of 80) *)
Lemma rw2_bytes_at : forall m A (w0 w1 : word) (rest : list byte),
  rw_cells psegs m A [C8 w0; C8 w1; CB 64 rest] -> bytes_at psegs m A (u64s [w0; w1]).
Proof.
  intros m A w0 w1 rest H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegs m A (u64s [w0; w1]) (rest ++ [])) ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

(* =================================================================== *)
(** ** The note lines' static facts, computed once (each a closed vm_compute; the 11-15 proof computed them in place) *)
(* =================================================================== *)
Lemma fmt_short_static : fmt_static_r2 P_FMT_OBJ_SHORT FMT_expect_obj_short = true.  Proof. vm_compute. reflexivity. Qed.
Lemma fmt_range_static : fmt_static_r2 P_FMT_OBJ_RANGE FMT_expect_obj_range = true.  Proof. vm_compute. reflexivity. Qed.
Lemma fmt_dead_static : fmt_static_r2 P_FMT_OBJ_DEAD FMT_expect_obj_dead = true.     Proof. vm_compute. reflexivity. Qed.
Lemma fmt_kind_static : fmt_static_r2 P_FMT_OBJ_KIND FMT_expect_obj_kind = true.     Proof. vm_compute. reflexivity. Qed.
Lemma fmt_unsup_static : fmt_static_r2 P_FMT_OBJ_UNSUP FMT_expect_obj_unsupported = true.  Proof. vm_compute. reflexivity. Qed.
Lemma fmt_obj_static : fmt_static_r2 P_FMT_OBJ FMT_expect_obj = true.                Proof. vm_compute. reflexivity. Qed.
Lemma fp_short : fp_calls (length FMT_expect_obj_short) FMT_expect_obj_short [] = [].  Proof. vm_compute. reflexivity. Qed.
Lemma fp_range : forall slot, fp_calls (length FMT_expect_obj_range) FMT_expect_obj_range [PA_u slot] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fp_dead : forall slot, fp_calls (length FMT_expect_obj_dead) FMT_expect_obj_dead [PA_u slot] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fp_kind : forall slot kind kd, fp_calls (length FMT_expect_obj_kind) FMT_expect_obj_kind [PA_u slot; PA_u kind; PA_i kd] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fp_unsup : forall slot kind, fp_calls (length FMT_expect_obj_unsupported) FMT_expect_obj_unsupported [PA_u slot; PA_u kind] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fp_obj : forall slot kind wn wh gn h sfx pf,
  fp_calls (length FMT_expect_obj) FMT_expect_obj [PA_u slot; PA_u kind; PA_lu wn; PA_lu wh; PA_lu gn; PA_lu h; PA_s sfx; PA_s pf] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma pf_static : forall ok, arg_static_r2 (Z_to_bv 64 (pf_str ok)) (PA_s (pass_fail ok)).
Proof. intros [|]; vm_compute; reflexivity. Qed.
(** the obj line's eight variadic slots: a2..a7 and the two stack words *)
Lemma obj_args_static : forall slot kind wn wh n gn h sfxw sfx ok,
  0 <= slot < 256 -> 0 <= kind < 256 -> 0 <= wn < 2^64 -> 0 <= wh < 2^64 -> 0 <= n < 2^64 -> n = gn -> 0 <= h < 2^64 ->
  arg_static_r2 (Z_to_bv 64 sfxw) (PA_s sfx) ->
  args_static_r2 ([Z_to_bv 64 slot; Z_to_bv 64 kind; Z_to_bv 64 wn; Z_to_bv 64 wh; Z_to_bv 64 n; Z_to_bv 64 h] ++ [Z_to_bv 64 sfxw; Z_to_bv 64 (pf_str ok)])
    [PA_u slot; PA_u kind; PA_lu wn; PA_lu wh; PA_lu gn; PA_lu h; PA_s sfx; PA_s (pass_fail ok)].
Proof.
  intros slot kind wn wh n gn h sfxw sfx ok R1 R2 R3 R4 R5 E R6 AS.
  cbn [args_static_r2 arg_static_r2 app]. rewrite !unsigned_lit by lia.
  split; [split; [lia| apply Z.mod_small; lia]|]. split; [split; [lia| apply Z.mod_small; lia]|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact AS|]. split; [exact (pf_static ok)| exact I].
Qed.
Lemma sfx_static_empty : arg_static_r2 (Z_to_bv 64 P_STR_EMPTY) (PA_s []).  Proof. vm_compute. reflexivity. Qed.
Lemma sfx_static_trunc : arg_static_r2 (Z_to_bv 64 P_STR_TRUNC) (PA_s (DslBytes.s " trunc")).  Proof. vm_compute. reflexivity. Qed.

Section FrVobjR2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** 11-15 P_fr_vobj.v:57-58 *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis TW : towrite_stmt.
  (** the callee dsl_vnote (11-15 P_fr_note.v:423 note_siteP; site D17b/DP/Tr2/Sites/note_siteP_r2) *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.
  (** the callee dsl_serialize at target_run+0x30e4 (11-15 P_fr_vobj.v:197 ser_siteP; site D17b/DP/Tr2/Sites/ser_siteP_r2) *)
  Hypothesis ser_siteP_r2 : ser_siteP_r2_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation LRF := (lr_frame _ _ _ _ _ _ _ AMP).
  #[local] Abbreviation LRV := (lr_vm _ _ _ _ _ _ _ AMP).
  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp LRF LRV TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_mid librep hp).

  (** P_Vchk_lib.close_mid with the arm's named return labels unfolded for the [ret_pc_even] side goals *)
  Ltac close_midV5 ra ED3 :=
    cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
    destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
    cbn [snd] in *;
    rewrite (ret_pc_even ra) by (unfold P_OBJ_SHORT_RA, P_OBJ_RESTORE, P_OBJ_KIND_RA, P_OBJ_UNSUP_RA, P_OBJ_END; cbn; lia);
    apply implMD_ret.

  (* ------------------------------------------------------------------ *)
  (** ** slot i of V and the library representation (11-15 P_fr_td.v:90, 236-264) *)
  (* ------------------------------------------------------------------ *)
  Lemma hs_rel_nth_error : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  Lemma pws_nthN : forall c i kd p n, 0 <= i -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> nthN (Z.to_N i) (pws c) 0 = p.
  Proof.
    intros c i kd p n Hi NTH. rewrite nthN_nth, Z_nat_N by lia. unfold pws. apply nth_error_nth. rewrite nth_error_map, NTH. reflexivity.
  Qed.

  Lemma slot_facts : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_error _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth, Z_nat_N by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (lr_kinds _ _ _ _ _ _ _ AMP m d ps LA LBL _ LR IN) as (KD & KI & K0 & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** MemInvPc re-established after a fragment that kept d's library-visible parts (11-15 P_fr_vobj.v:96; r2 frame) *)
  (* ------------------------------------------------------------------ *)
  Lemma minvc_reframe : forall F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    PCONSTS_any F m' ->
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1168) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvPc librep hp F d' st m' c'.
  Proof.
    intros F d d' st m m' W c c' LA LBL errv V REL WF CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND
           AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    pose proof (minv_reframe librep hp LRF LRV F d d' st m m' W c c' LA LBL errv V REL WF CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND
                  AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN) as (c'' & MIC).
    pose proof MIC as (LA'' & LBL'' & errv'' & V'' & _).
    exists LA, LBL, errv.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHC. apply (LRV m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LRF m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** frame cells at/above sp outside the window survive a [presP] (11-15 P_fr_vobj.v:150) *)
  Lemma rw_cells_presP : forall F (Wn : Z -> Prop) m m' A cs,
    presP F Wn m m' -> rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs PR [[Hwf HB] HW0] LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  (** model-side closed forms for the obj line (11-15 P_fr_vobj.v:291) *)
  Lemma ser_close_facts : forall (stream : list Z),
    let acc := firstn (Z.to_nat 4194304) stream in
    let t := (if zlength stream <=? 4194304 then 0 else 1) in
    sr_n (ser_close (dtD_limits TGT) stream) = N.of_nat (length acc)
    /\ sr_h (ser_close (dtD_limits TGT) stream) = ser_h' (DslBytes.fnv64 acc) t
    /\ sr_trunc (ser_close (dtD_limits TGT) stream) = negb (zlength stream <=? 4194304).
  Proof.
    intros stream. cbv zeta. unfold ser_close. change (DSL_SER_MAX (dtD_limits TGT)) with 4194304%N.
    rewrite lsplitN_firstn_skipn. change 4194304%N with (Z.to_N 4194304). rewrite (Z_N_nat 4194304).
    assert (LS : length (@skipn DslBytes.byte (Z.to_nat 4194304) stream) = (length stream - Z.to_nat 4194304)%nat) by apply length_skipn.
    unfold zlength. cbv zeta.
    destruct (@skipn DslBytes.byte (Z.to_nat 4194304) stream) as [|b rest'] eqn:SK; cbn [length] in LS.
    - replace (Z.of_nat (length stream) <=? 4194304) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].
      split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
      unfold ser_h', DslBytes.fnv_step, P_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
    - replace (Z.of_nat (length stream) <=? 4194304) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
      split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
      unfold ser_h', DslBytes.fnv_step, P_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the FAIL lines' end: target_run+0x3408 re-installs s4 / s5 / s6, then T_fail (11-15 P_fr_vobj.v:388-400, the TAIL) *)
  (* ------------------------------------------------------------------ *)
  Lemma obj_tail : forall F K s sv m (slot kind want_h b0 b1 b2 b3 : Z) d3 st3 m3 (y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) FR3 fc3,
    spctx_ok F K -> frm0 fc3 -> MINV F d3 st3 m3 -> spriv F s sv m3 -> presP F (winF F) m m3 -> d_n_fail d3 + 2 < 2^63 ->
    evt psegs (fun ms2 => CHKMID F s sv m (false, d3) st3 ms2)
      (MS (oregs (ac_sp F) (pk_cfg_len (ac_k F)) y1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 slot) (Z_to_bv 64 kind) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 want_h) (Z_to_bv 64 b0) (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 b2) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 255) t3 t4 t5 t6)
          FR3 (Z_to_bv 64 P_OBJ_RESTORE) fc3 None m3 (seg_rom psegs)).
  Proof.
    intros F K s sv m slot kind want_h b0 b1 b2 b3 d3 st3 m3 y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR3 fc3 SP FRM3 MI3 SPR3 PR3 NF3.
    pose proof (proj1 SP) as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof SPR3 as (_ & BAND3 & _).
    eapply (tr_V6r _ (ac_sp F) (pk_cfg_len (ac_k F)) (ac_k F) (ps_af s) (ps_rep s)); [lia| lia| exact BAND3|].
    rewrite PKC. apply evt_done. unfold chk_mid, lregsP, plregs, wz. cbn [fst snd].
    do 23 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact PR3| exact NF3].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** from dsl_serialize's return (target_run+0x30e8): the close, the compare, the obj line or the unsupported line
      (11-15 P_fr_vobj.v:565-703, the same steps, cut out of V_obj_proof as one lemma; the model continuation is DslRunD's
      vop_checkD obj branch after the serialize, word for word) *)
  (* ------------------------------------------------------------------ *)
  Lemma obj_after_ser : forall F K s sv m (d4 : DS) st m6 (ov : option (list Z)) (r h6 n6 t6 slot kind want_n want_h b0 b1 b2 b3 : Z)
      (rest scr loc : list byte) (hn : Z) (u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 : word) (FR6 : bvmap 5 word) (fc6 : bv 32),
    spctx_ok F K -> dconst K d4 -> d_out_bytes d4 + 239 < 2^63 -> d_n_fail d4 + 16 < 2^63 -> frm0 fc6 ->
    MINV F d4 st m6 -> presP F (winF F) m m6 ->
    rw_cells psegs m6 (ac_sp F) [CB 80 scr] -> PCONSTS m6 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s) ->
    rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hn)] -> rw_cells psegs m6 (ac_sp F + 1168) [CB 56 loc] -> rw_cells psegs m6 (ac_sp F + 1224) (sv_cells sv) ->
    rw_cells psegs m6 (ac_sp F + 280) (ser_cells h6 n6 t6 rest) -> 0 <= h6 < 2^64 -> 0 <= n6 < 2^64 -> (t6 = 0 \/ t6 = 1) -> 0 <= r < 2^64 ->
    match ov with
    | Some stream => r = 0 /\ h6 = DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream) /\ n6 = zlength (firstn (Z.to_nat 4194304) stream)
                     /\ t6 = (if zlength stream <=? 4194304 then 0 else 1)
    | None => r = 1 end ->
    0 <= slot < 256 -> 0 <= kind < 256 -> 0 <= want_h < 2^64 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
    b0 + 256 * b1 + 65536 * (b2 + 256 * b3) = want_n ->
    implM psegs ((match ov with
                  | None => DslPrimD.dsl_vnote ps_so set_so_ps (dtD_limits TGT)
                              (DslBytes.s "expect obj slot=" ++ udecZ slot ++ DslBytes.s " kind=" ++ udecZ kind ++ DslBytes.s " unsupported FAIL" ++ [10]) ;;; ret false
                  | Some stream =>
                      let sr := ser_close (dtD_limits TGT) stream in
                      let ok := ((Z.to_N want_n =? sr_n sr)%N && (want_h =? sr_h sr)) in
                      DslPrimD.dsl_vnote ps_so set_so_ps (dtD_limits TGT)
                        (DslBytes.s "expect obj slot=" ++ udecZ slot ++ DslBytes.s " kind=" ++ udecZ kind
                         ++ DslBytes.s " want=" ++ udecZ want_n ++ DslBytes.s "/" ++ hex16 want_h
                         ++ DslBytes.s " got=" ++ udecN (sr_n sr) ++ DslBytes.s "/" ++ hex16 (sr_h sr)
                         ++ (if sr_trunc sr then DslBytes.s " trunc" else [])
                         ++ DslBytes.s " " ++ pass_fail ok ++ [10]) ;;; ret ok
                  end) d4) st
      (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r))
      (MS (oregs (ac_sp F) (pk_cfg_len (ac_k F)) (Z_to_bv 64 P_SER_RA_OBJ) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u0 u1 u2 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 r)
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 want_h) (Z_to_bv 64 b0) (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 b2) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 255) u3 u4 u5 u6)
          FR6 (Z_to_bv 64 P_SER_RA_OBJ) fc6 None m6 (seg_rom psegs)).
  Proof.
    intros F K s sv m d4 st m6 ov r h6 n6 t6 slot kind want_n want_h b0 b1 b2 b3 rest scr loc hn u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 FR6 fc6
      SP DC4 OB4 NF4 FRM6 MI6c PRM6 SCR6 BAND6 HN6 LOC6 SAV6 HS6 H6R N6R T6R RR CASE SR KR WHR BR2 BR3 BR4 BR5 WN.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof MI6c as MI6. destruct MI6 as (c6 & LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BANDA6 & CH6 & SC6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
    unfold P_V_OFF in V6.
    destruct (scr_recast2 m6 (ac_sp F) scr SCR6) as (z0 & z1 & scr' & SCR6').
    pose proof (udecZ_length slot) as LN1. pose proof (udecZ_length kind) as LN2.
    apply implM_prefix.
    eapply (tr_V6b _ (ac_sp F) (pk_cfg_len (ac_k F)) r h6 n6 t6 slot kind want_h b0 b1 b2 b3 (ac_k F) (ps_af s) (ps_rep s) rest m6 FR6 fc6);
      [lia| lia| exact MEMI6| exact BAND6| exact HS6| exact H6R| exact N6R| exact T6R| exact RR| exact SCR6'| lia| lia| lia| lia| lia| lia| lia| |].
    - (* dsl_serialize refused the kind: the unsupported FAIL line *)
      intros RNZ. destruct ov as [stream|]; [destruct CASE as [R0 _]; exfalso; lia|].
      apply evt_done.
      assert (SPR6 : spriv F s sv m6)
        by (split; [exists scr; exact SCR6|]; split; [exact BAND6|]; split; [exists hn; exact HN6|];
            split; [eexists; apply ser_recast_line; exact HS6|]; split; [exists loc; exact LOC6| exact SAV6]).
      eapply implMD_bind.
      { eapply (NOTE F K d4 st m6 s sv FMT_expect_obj_unsupported _ [PA_u slot; PA_u kind] P_FMT_OBJ_UNSUP []);
          [ exact SP | exact MI6c | exact SPR6 | exact DC4
          | exact fmt_unsup_static
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| exact I]]
          | apply line_expect_obj_unsupported; lia
          | apply fp_unsup
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB4 | exact FRM6 ]. }
      close_midV5 P_OBJ_UNSUP_RA ED3.
      eapply (tr_R_stub _ P_OBJ_UNSUP_RA); [cbn; tauto|].
      eapply evt_mono; [eapply (obj_tail F K s sv m); [exact SP| exact FRM3| exact MI3| exact SPR3| eapply presP_trans; [exact PRM6| exact PR3]| rewrite ED3, vnote_d_n_fail; lia]|].
      intros ms2 H2. split; [exact H2| rewrite ED3; apply dconst_vnote_d; exact DC4].
    - (* the stream closed: the obj line *)
      intros m7 R0 SCR7 MU7 WM7 MI7.
      destruct ov as [stream|]; [| exfalso; lia].
      destruct CASE as (_ & EH6 & EN6 & ET6).
      apply evt_done.
      rewrite WN in *.
      destruct (ser_close_facts stream) as (SRN & SRH & SRT). cbv zeta. rewrite SRN, SRH, SRT. rewrite <- ET6, <- EH6.
      set (acc := firstn (Z.to_nat 4194304) stream) in *. clearbody acc.
      set (h' := ser_h' h6 t6) in *.
      set (gN := N.of_nat (length acc)) in *.
      assert (EG : Z.of_N gN = n6) by (subst gN; rewrite nat_N_Z, EN6; unfold zlength; reflexivity).
      rewrite (ZN_eqb want_n gN) by lia. rewrite EG.
      assert (HR7 : 0 <= h' < 2^64) by (subst h'; unfold ser_h'; apply Z.mod_pos_bound; lia).
      pose proof (obj_mism_range n6 want_n h' want_h ltac:(lia) ltac:(lia) HR7 ltac:(lia)) as MMR.
      rewrite <- (obj_mism_zero n6 want_n h' want_h) by lia.
      set (mism := obj_mism n6 want_n h' want_h) in *. set (ok := mism =? 0) in *.
      assert (HS7 : rw_cells psegs m7 (ac_sp F + 280) (ser_cells h6 n6 t6 rest)) by (eapply rw_cells_transport; [exact HS6| exact MU7| exact WM7| cbn; lia]).
      (* the trailer flag decides the suffix; kept symbolic, so the obj line is proved once *)
      subst t6.
      assert (ESW : sfx_str (negb ((if zlength stream <=? 4194304 then 0 else 1) =? 0)) = sfx_str (negb (zlength stream <=? 4194304)))
        by (destruct (zlength stream <=? 4194304); reflexivity).
      rewrite ESW in SCR7.
      lazymatch goal with |- context [hex16 ?hh ++ ?sx ++ DslBytes.s " " ++ pass_fail ?o ++ ?r] =>
        pose (sfx := sx); change (hex16 hh ++ sx ++ DslBytes.s " " ++ pass_fail o ++ r) with (hex16 hh ++ sfx ++ DslBytes.s " " ++ pass_fail o ++ r) end.
      set (sfxw := sfx_str (negb (zlength stream <=? 4194304))) in SCR7.
      assert (LSFX : zlength sfx <= 16) by (subst sfx; destruct (zlength stream <=? 4194304); cbv; discriminate).
      assert (ASFX : arg_static_r2 (Z_to_bv 64 sfxw) (PA_s sfx))
        by (subst sfx sfxw; destruct (zlength stream <=? 4194304); cbn [negb sfx_str]; first [exact sfx_static_empty| exact sfx_static_trunc]).
      assert (BSFX : Forall (fun c0 : Z => 0 <= c0 < 256) sfx)
        by (subst sfx; destruct (zlength stream <=? 4194304); cbn [negb]; repeat first [apply bytes_ok_s| apply bytes_ok_nil]).
      clearbody sfx sfxw.
      assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU7| exact WM7| cbn; lia]).
      assert (V7 : VAT psegs m7 (ac_sp F + 520) c6) by (unfold VAT in V6 |- *; eapply rw_cells_transport; [exact V6| exact MU7| exact WM7| rewrite vcells_size; cbn; lia]).
      assert (BAND7 : PCONSTS m7 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)) by
             (unfold PCONSTS in *; destruct BAND6 as [BA BB]; split;
              [eapply rw_cells_transport; [exact BA| exact MU7| exact WM7| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia]
              |eapply rw_cells_transport; [exact BB| exact MU7| exact WM7| unfold P_PRIME_OFF; cbn; lia]]).
      assert (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hn)]) by (eapply rw_cells_transport; [exact HN6| exact MU7| exact WM7| cbn; lia]).
      assert (LOC7 : rw_cells psegs m7 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact LOC6| exact MU7| exact WM7| cbn; lia]).
      assert (SAV7 : rw_cells psegs m7 (ac_sp F + 1224) (sv_cells sv)) by (eapply rw_cells_transport; [exact SAV6| exact MU7| exact WM7| unfold sv_cells, saves_cells; cbn; lia]).
      assert (MINV7 : MINV F d4 st m7) by
       (eapply (minv_reframe librep hp LRF LRV F d4 d4 st m6 m7 _ c6 c6 LA6 LBL6 errv6);
          try first [exact V6| exact REL6| exact WF6| exact CH6| exact SC6| exact HP6| exact LR6| exact AEF6| exact SO6| exact PAY6| exact CFG6| exact IB16| exact IB26| exact IB36
                    | exact ERR6| exact UP6| exact UR6| exact AUX6| exact AOK| exact MU7| exact WM7| exact MI7| exact ST7| exact V7| reflexivity];
        reframe_sides; exists (ps_af s), (ps_rep s); exact BAND7).
      assert (SPR7 : spriv F s sv m7) by
       (split; [eexists; apply scr2_recast; exact SCR7|]; split; [exact BAND7|]; split; [exists hn; exact HN7|];
        split; [eexists; apply ser_recast_line; exact HS7|]; split; [exists loc; exact LOC7| exact SAV7]).
      pose proof (rw2_bytes_at m7 (ac_sp F) _ _ _ SCR7) as STW7.
      pose proof (udecZ_length want_n) as LN3; pose proof (hex16_length want_h) as LN4; pose proof (udecZ_length (Z.of_N gN)) as LN5; pose proof (hex16_length h') as LN6.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      (* the obj line, one sentence per side goal (the size gate) *)
      1: eapply (NOTE F K d4 st m7 s sv FMT_expect_obj _ [PA_u slot; PA_u kind; PA_lu want_n; PA_lu want_h; PA_lu (Z.of_N gN); PA_lu h'; PA_s sfx; PA_s (pass_fail ok)] P_FMT_OBJ
                     [Z_to_bv 64 sfxw; Z_to_bv 64 (pf_str ok)]).
      1: exact SP. 1: exact MINV7. 1: exact SPR7. 1: exact DC4. 1: exact fmt_obj_static.
      1: (apply obj_args_static; [lia| lia| lia| lia| lia| lia| lia| exact ASFX]).
      1: (unfold pass_fail; apply line_expect_obj; lia).
      1: apply fp_obj.
      1: (unfold zlength, udecN; rewrite !length_app, LN4, LN6, LPF; cbn [length DslBytes.s]; unfold zlength in LSFX; lia).
      1: (unfold pass_fail, udecN; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| exact BSFX| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]).
      1: exact STW7. 1: (unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia). 1: exact OB4. 1: exact FRM6.
      close_midV5 P_OBJ_END ED3.
      rewrite PKC.
      unfold wz; eapply (tr_V6e _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) mism); [exact MMR|].
      fold ok; apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC4].
      unfold chk_mid, lregsP, plregs, wz; cbn [fst snd].
      do 23 eexists; split; [reflexivity|]; split; [exact FRM3|]; split; [exact MI3|]; split; [exact SPR3|].
      split; [eapply presP_trans; [exact PRM6| eapply presP_trans; [| exact PR3]]|].
      2: (rewrite ED3, vnote_d_n_fail; lia).
      eapply (presP_of_munch F st (LA6 ++ LBL6)); [exact HP6| lia| exact MU7| exact WM7| unfold wbelow; repeat constructor; cbn; lia].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** sub 6: obj (11-15 P_fr_vobj.v:354) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_obj_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 6.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre hp F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof SPR as ((scr & SCR) & BAND & (hn & HN) & (line & LINE) & (loc & LOC) & SAV).
    unfold lregsP, plregs, wz, P_V_OFF, P_TR_FRAME, ARM_STACK_P, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in *.
    assert (OPRE : opnd_pre (ac_sp F + 520) c (to_bytes (d_prog d)))
      by abstract (unfold opnd_pre, VSIZE; rewrite to_bytes_length, E1, E2, E3, E5; unfold zlength in *; split; [exact WFC| repeat split; lia]).
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LRF LRV F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 6) with P_V_OBJ.
    replace (Z_to_bv 64 (d_fe d)) with (Z_to_bv 64 (mv_frame_end c) : word) by (rewrite E5; reflexivity).
    replace (Z_to_bv 64 (d_pc d)) with (Z_to_bv 64 (mv_pc c) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (d_pc d - 1)) with (Z_to_bv 64 (mv_pc c - 1) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (ac_pay F)) with (Z_to_bv 64 (mv_prog c) : word) by (rewrite E1; reflexivity).
    set (payload := to_bytes (d_prog d)) in *.
    set (slot := zbyte_at payload (mv_pc c)). set (kind := zbyte_at payload (mv_pc c + 1)).
    set (want_n := u32_at payload (mv_pc c + 2)). set (want_h := u64_at payload (mv_pc c + 6)).
    assert (SLOT : znth (d_prog d) (d_pc d) = slot) by (subst slot payload; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (KIND : znth (d_prog d) (d_pc d + 1) = kind) by (subst kind payload; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range payload (mv_pc c)) as SR. fold slot in SR.
    pose proof (zbyte_at_range payload (mv_pc c + 1)) as KR. fold kind in KR.
    pose proof (u32_at_range payload (mv_pc c + 2)) as WNR. fold want_n in WNR.
    pose proof (u64_at_range payload (mv_pc c + 6)) as WHR. fold want_h in WHR.
    (* the FAIL lines end at target_run+0x3408: the loop registers back, then T_fail *)
    assert (TAIL : forall d3 st3 m3 (y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) FR3 fc3,
              frm0 fc3 -> MINV F d3 st3 m3 -> spriv F s sv m3 -> presP F (winF F) m m3 -> d_n_fail d3 + 2 < 2^63 ->
              evt psegs (fun ms2 => CHKMID F s sv m (false, d3) st3 ms2)
                (MS (oregs (ac_sp F) (pk_cfg_len (ac_k F)) y1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 slot) (Z_to_bv 64 kind) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 want_h) (Z_to_bv 64 (zbyte_at payload (d_pc d + 2))) (Z_to_bv 64 (256 * zbyte_at payload (d_pc d + 3)))
                         (Z_to_bv 64 (zbyte_at payload (d_pc d + 4))) (Z_to_bv 64 (256 * zbyte_at payload (d_pc d + 5)))
                         (Z_to_bv 64 255) t3 t4 t5 t6)
                    FR3 (Z_to_bv 64 P_OBJ_RESTORE) fc3 None m3 (seg_rom psegs)))
      by (intros; eapply (obj_tail F K s sv m); eassumption).
    eapply (tr_V6a _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) c payload line m FR fc);
      [lia| lia| lia| exact V| exact WFC| exact MEMI| exact PB| exact OPRE| subst payload; rewrite E1, E2; unfold zlength in *; lia| exact ST| exact LINE| | |];
      fold slot kind want_h.
    - (* short *)
      intros LT. rewrite E5, E3 in LT |- *.
      replace (14 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_obj_short _ [] P_FMT_OBJ_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | exact fmt_short_static | exact I | apply line_expect_obj_short | exact fp_short
          | note_side line_expect_obj_short .. | exact OB | exact FRM ]. }
      close_midV5 P_OBJ_SHORT_RA ED3.
      eapply (tr_F_stub _ P_OBJ_SHORT_RA); [unfold P_OBJ_SHORT_RA; cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. rewrite ED3, vnote_d_n_fail. lia.
    - (* the range / dead / kind FAIL lines *)
      intros m' fmt ra y13 y14 kd p n GE CASES V' PB' MU' WM' MI' ST'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (14 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) kind (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 2)) want_n (sd_pc d (d_pc d + 6)) st).
      { rewrite dsl_u32_eval, (u32D_fun (sd_pc d (d_pc d + 2))) by (first [exact (vw_prog _ WF)| cbn; lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u32_funP_in by lia.
        replace (d_pc d + 2 + 4) with (d_pc d + 6) by lia. subst want_n payload. rewrite E3. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 6)) want_h (sd_pc d (d_pc d + 14)) st).
      { rewrite dsl_u64_eval, (u64D_fun (sd_pc d (d_pc d + 6))) by (first [exact (vw_prog _ WF)| cbn; lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u64_fun_in by lia.
        replace (d_pc d + 6 + 8) with (d_pc d + 14) by lia. subst want_h payload. rewrite E3. reflexivity. }
      assert (MA2 : MINV F (sd_pc d (d_pc d + 14)) st m' /\ spriv F s sv m' /\ presP F (winF F) m m' /\ dconst K (sd_pc d (d_pc d + 14))
                    /\ vm_wf (sd_pc d (d_pc d + 14)))
        by abstract (exact (minv_advance librep hp LRF LRV F K d st m m' s sv c LA LBL errv (d_pc d + 14) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(cbn; lia) MI' ST')).
      destruct MA2 as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      set (d4 := sd_pc d (d_pc d + 14)) in *.
      assert (OB2 : d_out_bytes d4 + 239 < 2^63) by (subst d4; dvcbn; lia).
      assert (EH : d_h d4 = d_h d) by (subst d4; dvcbn; reflexivity).
      pose proof (udecZ_length slot) as LN1. pose proof (udecZ_length kind) as LN2.
      destruct CASES as [(SG & -> & ->) | [(SL & NTH & KD0 & -> & ->) | (SL & NTH & KDN & KDK & -> & -> & -> & ->)]].
      + (* slot out of range *)
        change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; lia).
        eapply implMD_bind.
        { eapply (NOTE F K d4 st m' s sv FMT_expect_obj_range _ [PA_u slot] P_FMT_OBJ_RANGE []);
            [ exact SP | exact MINV2 | exact SPR2 | exact DC2
            | exact fmt_range_static
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
            | apply line_expect_obj_range; lia
            | apply fp_range
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
        close_midV5 P_OBJ_RESTORE ED3.
        eapply evt_mono; [eapply TAIL; [exact FRM3| exact MI3| exact SPR3| eapply presP_trans; [exact PR2| exact PR3]| rewrite ED3, vnote_d_n_fail; subst d4; dvcbn; lia]|].
        intros ms2 H2. split; [exact H2| rewrite ED3; apply dconst_vnote_d; exact DC2].
      + (* dead slot *)
        change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
        unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite EH.
        destruct (slot_facts F d c m (pws c) LA LBL slot REL WF LR ltac:(lia)) as (kd' & p' & n' & NTH' & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
        rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'. rewrite <- EKD, KD0. cbn [Z.eqb].
        eapply implMD_bind.
        { eapply (NOTE F K d4 st m' s sv FMT_expect_obj_dead _ [PA_u slot] P_FMT_OBJ_DEAD []);
            [ exact SP | exact MINV2 | exact SPR2 | exact DC2
            | exact fmt_dead_static
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
            | apply line_expect_obj_dead; lia
            | apply fp_dead
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
        close_midV5 P_OBJ_RESTORE ED3.
        eapply evt_mono; [eapply TAIL; [exact FRM3| exact MI3| exact SPR3| eapply presP_trans; [exact PR2| exact PR3]| rewrite ED3, vnote_d_n_fail; subst d4; dvcbn; lia]|].
        intros ms2 H2. split; [exact H2| rewrite ED3; apply dconst_vnote_d; exact DC2].
      + (* kind mismatch *)
        change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
        unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite EH.
        destruct (slot_facts F d c m (pws c) LA LBL slot REL WF LR ltac:(lia)) as (kd' & p' & n' & NTH' & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
        rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'. rewrite <- EKD.
        replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact KDN).
        unfold kind_matches_u. rewrite (DslBytes.m32_mod kd). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kd (2^32)) by lia.
        replace (kd =? kind) with false by (symmetry; apply Z.eqb_neq; exact KDK). cbn [negb].
        pose proof (sdecZ_length kd) as LN3.
        eapply implMD_bind.
        { eapply (NOTE F K d4 st m' s sv FMT_expect_obj_kind _ [PA_u slot; PA_u kind; PA_i kd] P_FMT_OBJ_KIND []);
            [ exact SP | exact MINV2 | exact SPR2 | exact DC2
            | exact fmt_kind_static
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| exact I]]]
            | apply line_expect_obj_kind; lia
            | apply fp_kind
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
        close_midV5 P_OBJ_KIND_RA ED3.
        eapply (tr_R_stub _ P_OBJ_KIND_RA); [cbn; tauto|].
        eapply evt_mono; [eapply TAIL; [exact FRM3| exact MI3| exact SPR3| eapply presP_trans; [exact PR2| exact PR3]| rewrite ED3, vnote_d_n_fail; subst d4; dvcbn; lia]|].
        intros ms2 H2. split; [exact H2| rewrite ED3; apply dconst_vnote_d; exact DC2].
    - (* the serialize path *)
      intros m5 p n GE SL NTH KNZ V5 PB5 HS5 MU5 WM5 MI5 ST5. rewrite E5, E3 in GE. rewrite ?E3.
      replace (14 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) kind (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 2)) want_n (sd_pc d (d_pc d + 6)) st).
      { rewrite dsl_u32_eval, (u32D_fun (sd_pc d (d_pc d + 2))) by (first [exact (vw_prog _ WF)| cbn; lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u32_funP_in by lia.
        replace (d_pc d + 2 + 4) with (d_pc d + 6) by lia. subst want_n payload. rewrite E3. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 6)) want_h (sd_pc d (d_pc d + 14)) st).
      { rewrite dsl_u64_eval, (u64D_fun (sd_pc d (d_pc d + 6))) by (first [exact (vw_prog _ WF)| cbn; lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u64_fun_in by lia.
        replace (d_pc d + 6 + 8) with (d_pc d + 14) by lia. subst want_h payload. rewrite E3. reflexivity. }
      set (d4 := sd_pc d (d_pc d + 14)) in *.
      assert (EH : d_h d4 = d_h d) by (subst d4; dvcbn; reflexivity).
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
      unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite EH.
      (* the slot's handle; kind matches *)
      destruct (slot_facts F d c m (pws c) LA LBL slot REL WF LR ltac:(lia)) as (kd' & p' & n' & NTH' & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
      rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'. rewrite <- EKD.
      replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; exact KNZ).
      unfold kind_matches_u. rewrite (DslBytes.m32_mod kind). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kind (2^32)) by lia.
      rewrite Z.eqb_refl. cbn [negb].
      (* dsl_serialize: silent, D-state unchanged *)
      set (e := nthN (Z.to_N slot) (d_h d) h_empty) in *.
      cbn [dtD_serialize zlib_targetDP zlib_targetD].
      eapply (implMD_bind_eval _ _ d4 (ser_val zser_def zser_inf d4 (h_p e) (h_n e)) d4 st); [apply z_serD_eval; unfold ser_refuses; destruct (h_p e) as [[bs|bs|z ds|z ist]|] eqn:EPe; try reflexivity;
        exact (lr_ser_nowin13 _ _ _ _ _ _ _ AMP m d (pws c) LA LBL (Z.to_N slot) z ds LR EPe)|].
      (* MemInvPc of (d4, c4) at m5 *)
      rewrite E3 in V5. set (c4 := set_pc c (d_pc d + 14)) in *.
      assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4)
        by abstract (subst d4 c4; pose proof REL as RL; unfold vm_rel, set_pc in RL |- *; dvcbn_in RL; dvcbn;
          repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence).
      assert (WF4 : vm_wf d4) by abstract (subst d4; destruct WF; constructor; dvcbn; try assumption; lia).
      assert (DI4 : dinv d4) by abstract (subst d4; destruct DI as [W L A H0 HB HID]; constructor; [exact WF4| exact L| exact A| exact H0| exact HB| exact HID]).
      assert (DC4 : dconst K d4) by (subst d4; exact DC).
      assert (BAND5 : PCONSTS m5 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s))
        by abstract (unfold PCONSTS in *; destruct BAND as [BA BB]; split;
          [eapply rw_cells_transport; [exact BA| exact MU5| exact WM5| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia]
          |eapply rw_cells_transport; [exact BB| exact MU5| exact WM5| unfold P_PRIME_OFF; cbn; lia]]).
      assert (MIC5 : MemInvPc librep hp F d4 st m5 c4)
        by abstract (eapply (minvc_reframe F d d4 st m m5 _ c c4 LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU5| exact WM5| exact MI5| exact ST5| exact V5| exact REL4| exact WF4];
          try (subst d4 c4; dvcbn; reflexivity); reframe_sides; try (exists (ps_af s), (ps_rep s); exact BAND5)).
      (* the call: facts about the slot's payload and the site's post *)
      pose proof (ser_siteP_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP F K d4 st m5 c4 slot kind p n (skipn 20 line) P_SER_RA_OBJ
                    x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 kind) (Z_to_bv 64 13) y16 x17
                    (Z_to_bv 64 want_h) (Z_to_bv 64 (zbyte_at payload (d_pc d + 2))) (Z_to_bv 64 (256 * zbyte_at payload (d_pc d + 3)))
                    (Z_to_bv 64 (zbyte_at payload (d_pc d + 4))) (Z_to_bv 64 (256 * zbyte_at payload (d_pc d + 5)))
                    (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 255)
                    x28 x29 x30 x31 FR fc
                    SP DC4 DI4 MIC5 ltac:(unfold P_S_OFF; exact HS5) ltac:(lia) ltac:(subst c4; exact NTH) KNZ (or_intror eq_refl) FRM) as SITE.
      cbv zeta in SITE. assert (EH4 : d_h d4 = d_h d) by (subst d4; dvcbn; reflexivity). rewrite EH4 in SITE. fold e in SITE.
      destruct SITE as (EKe & ENe & EV).
      (* presP / frame pieces carried to m5 *)
      assert (PR5 : presP F (winF F) m m5)
        by abstract (eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU5| exact WM5| unfold wbelow; repeat constructor; cbn; lia]).
      assert (SCR5 : rw_cells psegs m5 (ac_sp F) [CB 80 scr]) by abstract (eapply rw_cells_transport; [exact SCR| exact MU5| exact WM5| cbn; lia]).
      assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hn)]) by abstract (eapply rw_cells_transport; [exact HN| exact MU5| exact WM5| cbn; lia]).
      assert (LOC5 : rw_cells psegs m5 (ac_sp F + 1168) [CB 56 loc]) by abstract (eapply rw_cells_transport; [exact LOC| exact MU5| exact WM5| cbn; lia]).
      assert (SAV5 : rw_cells psegs m5 (ac_sp F + 1224) (sv_cells sv)) by abstract (eapply rw_cells_transport; [exact SAV| exact MU5| exact WM5| unfold sv_cells, saves_cells; cbn; lia]).
      apply implM_prefix. unfold wz in EV.
      eapply evt_cut; [exact EV|]. clear EV.
      intros ms6 (r & u0 & u1 & u2 & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3 & u4 & u5 & u6 & FR6 & fc6 & m6 & -> & FRM6 & MI6 & PRS6 & REST6 & CASE6).
      unfold wz.
      pose proof MI6 as MI6c. destruct MI6 as (c6 & LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BANDA6 & CH6 & SC6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
      assert (PRS6F : presP F (winF F) m5 m6) by abstract (eapply presP_mono; [| exact PRS6]; unfold winVSP, winVP, winF, P_V_OFF, P_S_OFF, P_TR_FRAME; intros a Ha; lia).
      assert (WOUT : forall A len, ac_sp F <= A -> A + len <= ac_sp F + 280 \/ (ac_sp F + 300 <= A /\ A + len <= ac_sp F + 520) \/ ac_sp F + 1168 <= A ->
                       forall a, A <= a < A + len -> ~ winVSP F a)
        by abstract (intros A len HA HL a Ha X; unfold winVSP, winVP, P_V_OFF, P_S_OFF in X; lia).
      assert (SCR6 : rw_cells psegs m6 (ac_sp F) [CB 80 scr])
        by abstract (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SCR5| lia| cbn; lia| cbn; apply WOUT; lia]).
      assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hn)])
        by abstract (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact HN5| lia| cbn; lia| cbn; apply WOUT; lia]).
      assert (LOC6 : rw_cells psegs m6 (ac_sp F + 1168) [CB 56 loc])
        by abstract (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact LOC5| lia| cbn; lia| cbn; apply WOUT; lia]).
      assert (SAV6 : rw_cells psegs m6 (ac_sp F + 1224) (sv_cells sv))
        by abstract (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SAV5| lia| unfold sv_cells, saves_cells; cbn; lia| unfold sv_cells, saves_cells; cbn; apply WOUT; lia]).
      assert (BAND6 : PCONSTS m6 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s))
        by abstract (unfold PCONSTS in *; destruct BAND5 as [BA BB]; split;
          [eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact BA| unfold P_BAND_OFF; lia| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia|
                  rewrite const_cells_size; unfold P_BAND_OFF; cbn; apply WOUT; lia]
          |eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact BB| unfold P_PRIME_OFF; lia| unfold P_PRIME_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; apply WOUT; lia]]).
      (* S after the call: the stream's close (Some) or untouched (None); r accordingly *)
      assert (HS6 : exists h6 n6 t6, rw_cells psegs m6 (ac_sp F + 280) (ser_cells h6 n6 t6 (skipn 20 line)) /\ 0 <= h6 < 2^64 /\ 0 <= n6 < 2^64 /\ (t6 = 0 \/ t6 = 1) /\ 0 <= r < 2^64
                    /\ match ser_val zser_def zser_inf d4 (h_p e) (h_n e) with
                       | Some stream => r = 0 /\ h6 = DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream) /\ n6 = zlength (firstn (Z.to_nat 4194304) stream)
                                        /\ t6 = (if zlength stream <=? 4194304 then 0 else 1)
                       | None => r = 1 end)
        by abstract (destruct (ser_val zser_def zser_inf d4 (h_p e) (h_n e)) as [stream|];
        [ destruct CASE6 as [R0 PSN]; unfold PS_cellsN, P_S_OFF, wz in PSN; cbv zeta in PSN;
          exists (DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream)), (zlength (firstn (Z.to_nat 4194304) stream)), (if zlength stream <=? 4194304 then 0 else 1);
          pose proof (KitFacts.fnv_fold_range (firstn (Z.to_nat 4194304) stream) DslBytes.fnv_basis ltac:(unfold DslBytes.fnv_basis; lia)) as FR64;
          assert (LF : zlength (firstn (Z.to_nat 4194304) stream) <= 4194304) by (unfold zlength; rewrite length_firstn; lia);
          pose proof (zlength_nonneg' (firstn (Z.to_nat 4194304) stream)) as LF0;
          split;
          [ unfold ser_cells; change ([C8 (Z_to_bv 64 ?a); C8 (Z_to_bv 64 ?b); C4 (Z_to_bv 64 ?t); CB 220 ?rs]) with ([C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 b); C4 (Z_to_bv 64 t)] ++ [CB 220 rs]);
            apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact PSN|]; cbn [cells_size csize Nat.add]; replace (ac_sp F + 280 + Z.of_nat 20) with (ac_sp F + P_S_OFF + 20) by (unfold P_S_OFF; lia); exact REST6
          | split; [unfold DslBytes.fnv64 in *; exact FR64|]; split; [lia|]; split; [destruct (zlength stream <=? 4194304); lia|]; split; [lia|];
            split; [exact R0|]; split; [reflexivity|]; split; reflexivity ]
        | destruct CASE6 as [R1 PS0']; exists P_FNV_BASIS, 0, 0;
          split;
          [ unfold ser_cells, wz, P_S_OFF in *; change ([C8 (Z_to_bv 64 P_FNV_BASIS); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 220 (skipn 20 line)]) with ([C8 (Z_to_bv 64 P_FNV_BASIS); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ++ [CB 220 (skipn 20 line)]);
            apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact PS0'|]; cbn [cells_size csize Nat.add]; replace (ac_sp F + 280 + Z.of_nat 20) with (ac_sp F + 280 + 20) by lia; exact REST6
          | unfold P_FNV_BASIS; split; [lia|]; split; [lia|]; split; [left; reflexivity|]; split; [lia| exact R1] ] ]).
      destruct HS6 as (h6 & n6 & t6 & HS6 & H6R & N6R & T6R & RR & CASE).
      assert (OB4 : d_out_bytes d4 + 239 < 2^63) by (subst d4; dvcbn; lia).
      assert (NF4 : d_n_fail d4 + 16 < 2^63) by (subst d4; dvcbn; lia).
      assert (WN : zbyte_at payload (d_pc d + 2) + 256 * zbyte_at payload (d_pc d + 3) + 65536 * (zbyte_at payload (d_pc d + 4) + 256 * zbyte_at payload (d_pc d + 5)) = want_n).
      { subst want_n. unfold u32_at. rewrite <- E3.
        replace (mv_pc c + 2 + 1) with (mv_pc c + 3) by lia. replace (mv_pc c + 2 + 2) with (mv_pc c + 4) by lia. replace (mv_pc c + 2 + 3) with (mv_pc c + 5) by lia. reflexivity. }
      apply evt_done.
      eapply (obj_after_ser F K s sv m d4 st m6 (ser_val zser_def zser_inf d4 (h_p e) (h_n e)) r h6 n6 t6 slot kind want_n want_h
                (zbyte_at payload (d_pc d + 2)) (zbyte_at payload (d_pc d + 3)) (zbyte_at payload (d_pc d + 4)) (zbyte_at payload (d_pc d + 5))
                (skipn 20 line) scr loc hn);
        [exact SP| exact DC4| exact OB4| exact NF4| exact FRM6| exact MI6c| eapply presP_trans; [exact PR5| exact PRS6F]| exact SCR6| exact BAND6| exact HN6| exact LOC6| exact SAV6
        | exact HS6| exact H6R| exact N6R| exact T6R| exact RR| exact CASE| lia| lia| lia| apply zbyte_at_range| apply zbyte_at_range| apply zbyte_at_range| apply zbyte_at_range| exact WN].
  Qed.
End FrVobjR2.

(** THE SEGMENT, closed over the Section (             1): V_check_stmt 6 from AMP, TW and the two sites *)
Check V_obj_proof.
