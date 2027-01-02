(*                           (api r2          PLAIN, pin            , lps         ): the proof of segment P_V3_SUB23,
   statements D17b/DP/Tr2/Seg/P_V_stmts.V_check_stmt 3 (expect last, entry target_run+0x1ec8) and V_check_stmt 4 (expect live,
   entry target_run+0x1ed8), both exiting at the join target_run+0x3b30.
                   11-15 proofs (plain-tactic sources in w2):                        (V_last_proof l.214, V_live_proof l.651,
   ZN_eqb l.644) and D17b/DP/Sp/P_tr_Vc.v (tr_V3 l.127, tr_Twg_ret98 l.112, tr_V4 l.609, tr_live_loop l.568,
   tr_Twg_retA8 l.404, live_hit / live_cnt l.539, live_bit_eq l.553), the same steps. The shared check-arm helpers (u8D,
   dsl_u8_eval, d_*_sd_pc, udecZ_length, sdecZ_length, implMD_bind_eval, dconst_vnote_d, vnote_d_n_fail, pf_str, the tactics
   reframe_sides / note_side / close_mid, minv_machine, minv_advance, chk_finish) are IMPORTED from D17b/DP/Tr2/Pf/P_Vchk_lib
   (             ;     's order of       ); proved here under their 11-15 names (RULING    ) only what is this row's own:
   live_cnt_rel (P_vop_lib.v), ZN_eqb, pactx_facts.
   r2 changes (read off the r2 code,                     ): V at SPF+520 (11-15: +536), frame 1328 (11-15: 1344), V.pc at
   SPF+536, V.last_rc at SPF+636, V.h[] at SPF+712 .. SPF+1096 (s4 / s7 of the r2 loop register file Tr2/PSpFrame.plregs),
   the "1" of the live arm's avail test is s5; the r2 labels: short notes through target_run+0x1f48 (ra target_run+0x1f50),
   unknown / range notes through target_run+0x33c0 (ra target_run+0x33c4), last body target_run+0x2800 / +0x2f64 / line
   +0x322c..+0x3248 (ra +0x324c), live body target_run+0x2830 / +0x2f80 / range +0x2f98 / count loop +0x2fac..+0x2fd0 / line
   +0x333c..+0x3358 (ra +0x335c); the format and %s strings are the r2 rodata names of D17b/DP/AddrP (a_target_run_37, _38,
   _59, _60, _71, _72, _77, _80; checked against the pin with               ).
   Section hypotheses (        R1,    , R3;             ): LR_FRAME, LR_VM (Tr2/ArmStmtP.arm_machP fields lr_frame, lr_vm;
   11-15 AMP, P_fr_vchk.v:47), TW (11-15 P_fr_vchk.v:48), note_siteP_r2 (11-15 note_siteP, P_fr_note.v:423, used as NOTE at
   P_fr_vchk.v:53; site                               7ac12b6a). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_tr_V.   (* tr_F_stub, tr_Tfail, fail_vmc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_Vchk_lib.   (* the shared check-arm helpers *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* =================================================================== *)
(** ** Pure helpers (RULING    , each under its 11-15 name) *)
(* =================================================================== *)
(** pactx_ok's first six conjuncts, whatever follows them (           C1 adds a seventh) *)
Lemma pactx_facts {rc : runConstT} : forall F, pactx_ok F ->
  ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
  /\ In (ac_buf F) (ac_lb F).
Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

(** 11-15 P_fr_vchk.v:644 *)
Lemma ZN_eqb : forall (a : Z) (g : N), 0 <= a -> (Z.to_N a =? g)%N = (a =? Z.of_N g).
Proof.
  intros a g Ha. destruct (Z.eqb_spec a (Z.of_N g)) as [E|NE].
  - apply N.eqb_eq. lia.
  - apply N.eqb_neq. lia.
Qed.

(** the expect-live count over V's cell record (11-15 P_tr_Vc.v:539-545) *)
Definition live_hit (kind kd : Z) : bool := negb (kd =? 0) && ((kind =? 0) || (Z.land kd 4294967295 =? kind)).
Fixpoint live_cnt (kind : Z) (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | (kd, _, _) :: t => (if live_hit kind kd then 1 else 0) + live_cnt kind t end.
Lemma live_cnt_range : forall kind hs, 0 <= live_cnt kind hs <= Z.of_nat (length hs).
Proof. intros kind hs. induction hs as [|[[kd p] n] hs IH]; cbn [live_cnt length]; [lia|]. destruct (live_hit kind kd); lia. Qed.

(** the machine's count against the model's filter over [d_h] (11-15 P_vop_lib.v:147) *)
Lemma live_cnt_rel : forall (hp : option DslZlib.zobj -> Z -> Prop) kind (dh : list (handle DslZlib.zobj)) (mh : list (Z * Z * Z)),
  hs_rel hp dh mh ->
  Z.of_N (DslBytes.lengthN (filter (fun e => negb (h_kind e =? 0) && ((kind =? 0) || kind_matches_u (h_kind e) kind)) dh)) = live_cnt kind mh.
Proof.
  intros hp kind dh. unfold kind_matches_u, DslBytes.m32, DslBytes.ones32.
  induction dh as [|e dh IH]; intros [|[[kd p] n] mh] R; cbn [hs_rel] in R; try contradiction.
  - reflexivity.
  - destruct R as [[Ek [_ [_ En]]] R']. subst kd. cbn [live_cnt]. unfold live_hit.
    destruct (negb (h_kind e =? 0) && ((kind =? 0) || (Z.land (h_kind e) 4294967295 =? kind))) eqn:EB.
    + rewrite list_basics.list.filter_cons_True by (rewrite EB; exact I). cbn [DslBytes.lengthN]. rewrite N2Z.inj_succ, (IH mh R'). lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite EB; exact id). rewrite (IH mh R'). lia.
Qed.

(** the branch-free predicate the loop body computes: (kd != 0) & ((kind == 0) | (kd == kind)) (11-15 P_tr_Vc.v:553) *)
Lemma live_bit_eq : forall kind kd, 0 <= kd < 2^31 -> 0 <= kind < 256 ->
  Z.land (Z.b2z (0 <? kd)) (Z.lor (Z.b2z (kind <? 1)) (Z.b2z (Z.lxor kd kind <? 1))) = (if live_hit kind kd then 1 else 0).
Proof.
  intros kind kd KD KI. unfold live_hit. change 4294967295 with (Z.ones 32). rewrite Z.land_ones, (Z.mod_small kd (2^32)) by lia.
  pose proof (proj2 (Z.lxor_nonneg kd kind) ltac:(lia)) as LX.
  destruct (Z.ltb_spec 0 kd) as [A|A]; destruct (Z.ltb_spec kind 1) as [B|B]; destruct (Z.ltb_spec (Z.lxor kd kind) 1) as [C|C];
    destruct (Z.eqb_spec kd 0) as [D|D]; destruct (Z.eqb_spec kind 0) as [E|E]; destruct (Z.eqb_spec kd kind) as [G|G];
    cbn [Z.b2z Z.land Z.lor negb andb orb]; try reflexivity; try lia.
  all: try (exfalso; assert (X : Z.lxor kd kind = 0) by lia; apply Z.lxor_eq in X; lia).
  all: try (exfalso; subst; rewrite Z.lxor_nilpotent in C; lia).
  all: try reflexivity.
Qed.

(* =================================================================== *)
(** ** The r2 machine walks (11-15 P_tr_Vc.v, r2 offsets / frame / registers) *)
(* =================================================================== *)
Definition P_FMT_LAST_SHORT : Z := AddrP.a_target_run_37.  Definition P_FMT_LAST_UNKNOWN : Z := AddrP.a_target_run_59.
Definition P_FMT_LAST : Z := AddrP.a_target_run_77.
Definition P_FMT_LIVE_SHORT : Z := AddrP.a_target_run_38.  Definition P_FMT_LIVE_RANGE : Z := AddrP.a_target_run_71.
Definition P_FMT_LIVE : Z := AddrP.a_target_run_80.
Definition P_LIVE_LOOP : Z := (addr! (AddrP.f_target_run + 0x2fac)).       Definition P_LIVE_DONE : Z := (addr! (AddrP.f_target_run + 0x2fd4)).

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_JOIN, P_DSL_VNOTE, P_V_LAST, P_V_LIVE, P_T_FAIL,
                         P_FMT_LAST_SHORT, P_FMT_LAST_UNKNOWN, P_FMT_LAST, P_FMT_LIVE_SHORT, P_FMT_LIVE_RANGE, P_FMT_LIVE,
                         P_STR_PASS, P_STR_FAIL, P_LIVE_LOOP, P_LIVE_DONE in *.

(** after the last arm's line (ra target_run+0x324c): "if (want != got) goto T_fail; goto join", s0 = want, s1 = got *)
Lemma tr_Twg_retL : forall (Q : machine_state -> Prop) (SPF cfg cfgl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if want =? got then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x324c))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(** after the live arm's line (ra target_run+0x335c): s0 = want, s1 = got *)
Lemma tr_Twg_retC : forall (Q : machine_state -> Prop) (SPF cfg cfgl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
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

(** ** V_last, target_run+0x1ec8: "if (avail < 1) short-line else { want = dsl_u8(V); if (want > DSL_NONE) unknown-line
    else line(want, last_rc, want == last_rc) }" *)
Lemma tr_V3 : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  let want := zbyte_at payload (mv_pc v) in
  (* exit 1: no operand byte: the short FAIL line (ra target_run+0x1f50) *)
  (mv_frame_end v = mv_pc v ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1f50))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_LAST_SHORT) x12
                          (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1)) x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: want > DSL_NONE: the unknown FAIL line (ra target_run+0x33c4), a2 = want; V.pc advanced *)
  (forall (m' : word -> option byte), mv_pc v < mv_frame_end v -> 4 <= want ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 1)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x33c4))) x3 x4 x5 x6 x7 (Z_to_bv 64 want) x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_LAST_UNKNOWN)
                          (Z_to_bv 64 want) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v + 1)) x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 3: the want/got line (ra target_run+0x324c): s0 = want, s1 = got = last_rc, a4 = pass/FAIL *)
  (forall (m' : word -> option byte), mv_pc v < mv_frame_end v -> want <= 3 ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 1)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x324c))) x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 (mv_last_rc v)) (Z_to_bv 64 (SPF + 520))
                          (Z_to_bv 64 P_FMT_LAST) (Z_to_bv 64 want) (Z_to_bv 64 (mv_last_rc v)) (Z_to_bv 64 (pf_str (want =? mv_last_rc v))) x15 x16 x17 x18 x19
                          (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1))
                       x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_LAST) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL. cbv zeta. intros K1 K2 K3. unf.
  pose proof (munch_refl [(SPF + 536, SPF + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_last_rc v WF) as R3. pose proof (wf_prog v WF) as R5.
  unfold zu64, zi31 in R1, R2, R3, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  (* bne fe,pc -> operand *)
  zstep. destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [EQ|NE].
  { br_f Br. clear Br. (* auipc ; add fmt ; j +0x1f48 ; a0 ; jal *) zstep. zstep. zstep. zstep. zstep. apply (K1 EQ). }
  br_t Br. clear Br.
  vat_open V.
  (* +0x2800: bgeu pc,fe (not taken) ; pc-1+2 ; sd pc ; add ; lbu want *)
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR.
  zstep. cbn beta. rewrite <- ZB. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V |- * by lia.
  (* li 4 ; bltu want,4 -> compare *)
  zstep. zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [LT4|GE4].
  2:{ br_f Br. clear Br. (* auipc ; add fmt ; a0 ; mv a2 ; j +0x33c0 ; jal *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K2; [lia| lia| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
  (* +0x2f64: lw last_rc ; beq want,last_rc *)
  zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v)) (mv_last_rc v)) as [E|NE2].
  - br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K3; [lia| lia| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K3; [lia| lia| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(** the counting loop target_run+0x2fac .. +0x2fd0 over V.h[]: x10 walks the 24-byte cells from &V.h[|pre|] to &V.h[16] = x23
    (= SPF + 1096), x9 accumulates, x12 = kind; x11 x13 x14 scratch; exits to target_run+0x2fd4 *)
Lemma tr_live_loop : forall (post pre : list (Z * Z * Z)) (Q : machine_state -> Prop) (SPF cfg cfgl hA kind acc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> hA = SPF + 712 + 24 * Z.of_nat (length pre) ->
  rw_cells psegs m hA (hcells post) ->
  (length pre + length post = 16)%nat -> post <> [] ->
  Forall (fun e : Z * Z * Z => let '(kd, _, _) := e in 0 <= kd < 2^31) post ->
  0 <= kind < 256 -> 0 <= acc <= Z.of_nat (length pre) ->
  (forall y11 y13 y14 : word,
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (acc + live_cnt kind post)) (Z_to_bv 64 (SPF + 1096)) y11 (Z_to_bv 64 kind) y13 y14
                          x15 x16 x17 x18 x19 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_LIVE_DONE) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 acc) (Z_to_bv 64 hA) x11 (Z_to_bv 64 kind) x13 x14
                       x15 x16 x17 x18 x19 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_LIVE_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction post as [|e post IH]; intros pre Q SPF cfg cfgl hA kind acc m F fc x1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31
    SP0 SPB EhA RW LEN NE FA KI ACC K; [exfalso; apply NE; reflexivity|].
  unf.
  change (e :: post) with ([] ++ e :: post) in RW. apply (proj1 (hcells_split3 psegs _ _ [] e post)) in RW. destruct RW as (_ & VE & RW2). cbn [Datatypes.length Z.of_nat] in VE, RW2.
  rewrite Z.mul_0_r, Z.add_0_r in VE, RW2. unfold hcell in VE.
  destruct e as [[kd p] n]. apply Forall_cons_iff in FA. destruct FA as [KD FA]. cbn [fst snd] in KD.
  cbn [Datatypes.length] in LEN.
  (* lw ; seqz ; snez ; xor ; seqz ; or ; and ; add ; addw *)
  zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (live_bit_eq kind kd) by lia.
  set (b := if live_hit kind kd then 1 else 0) in *.
  assert (BR : 0 <= b <= 1) by (subst b; destruct (live_hit kind kd); lia).
  rewrite (swrap32_id (acc + b)) by lia.
  (* bne x10,x23 *)
  zstep.
  destruct post as [|e' post'].
  - (* last cell: fall through *)
    cbn [Datatypes.length Nat.add] in LEN. br_f Br. clear Br. cbn [live_cnt] in K. rewrite Z.add_0_r in K. subst b.
    replace (hA + 24) with (SPF + 1096) by lia. apply K.
  - cbn [Datatypes.length Nat.add] in LEN. br_t Br. clear Br.
    eapply (IH (pre ++ [(kd, p, n)]) Q SPF cfg cfgl (hA + 24)); try first [exact SP0| exact SPB| discriminate| exact FA| lia].
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + replace (hA + 24) with (hA + Z.of_nat 24) by lia. exact RW2.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. pose proof (live_cnt_range kind (e' :: post')) as LR. lia.
    + intros y11 y13 y14. cbn [live_cnt] in K. subst b. rewrite <- Z.add_assoc. apply K.
Qed.

(** ** V_live, target_run+0x1ed8: "if (avail < 2) short-line else { kind = u8; want = u8; if (kind > 64) range-line else
    { got = #{i | h[i].kind != 0 && (kind == 0 || (unsigned)h[i].kind == kind)}; line(kind, want, got, ==) } }" *)
Lemma tr_V4 : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  let kind := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in let got := live_cnt kind (mv_h v) in
  (* exit 1: fewer than 2 operand bytes (ra target_run+0x1f50) *)
  (mv_frame_end v - mv_pc v < 2 ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x1f50))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_LIVE_SHORT)
                          (Z_to_bv 64 (mv_frame_end v - mv_pc v)) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1)) x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: kind out of range: the range FAIL line (ra target_run+0x33c4), a2 = kind *)
  (forall (m' : word -> option byte) (y13 y14 : word), 2 <= mv_frame_end v - mv_pc v -> 64 < kind ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 2)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x33c4))) x3 x4 x5 x6 x7 (Z_to_bv 64 want) x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_LIVE_RANGE)
                          (Z_to_bv 64 kind) y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 3: the line (ra target_run+0x335c): s0 = want, s1 = got, a2 = kind, a3 = want, a4 = got, a5 = pass/FAIL *)
  (forall (m' : word -> option byte), 2 <= mv_frame_end v - mv_pc v -> kind <= 64 ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 2)) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x335c))) x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (SPF + 520))
                          (Z_to_bv 64 P_FMT_LIVE) (Z_to_bv 64 kind) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_str (want =? got))) x16 x17 x18 x19
                          (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1))
                       x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_LIVE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL. cbv zeta. intros K1 K2 K3. unf.
  pose proof (munch_refl [(SPF + 536, SPF + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HL.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  (* sub avail ; bltu s5 (= 1),avail *)
  zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 2) as [LT|GE].
  { br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
  vat_open V.
  (* +0x2830: bgeu pc,fe (no) ; add ; pc-1+2 ; sd ; lbu kind ; mv x13 ; bltu pc+1,fe (yes) *)
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
  zstep. cbn beta. rewrite <- ZB0. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V |- * by lia. zstep. zstep. br_t Br. clear Br.
  (* +0x2f80: pc+2 ; sd ; add ; lbu want *)
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
  zstep. cbn beta. rewrite <- ZB1. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in V |- * by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V2 : VAT psegs mx (SPF + 520) (set_pc v (mv_pc v + 2))) by (unfold set_pc; vat_close; exact V) end.
  (* +0x2f90: li 64 ; bgeu 64,kind -> count *)
  zstep. zstep.
  destruct (Z.le_gt_cases (zbyte_at payload (mv_pc v)) 64) as [KLE|KGT].
  2:{ br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep.
      eapply K2; [lia| lia| exact V2| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
  (* +0x2fa4: li s1,0 ; mv a0,s4 *)
  zstep. zstep.
  pose proof V2 as V3. apply (proj1 (VAT_hsplit psegs _ (SPF + 520) (set_pc v (mv_pc v + 2)) HL)) in V3. destruct V3 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
  clear V.
  assert (E712 : SPF + 712 = SPF + 712 + 24 * Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  assert (ACC0 : 0 <= 0 <= Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  eapply (tr_live_loop (mv_h v) [] Q SPF cfg cfgl (SPF + 712)); [exact SP0| exact SPB| exact E712| replace (SPF + 712) with (SPF + 520 + 192) by lia; exact VH
    | rewrite HL; reflexivity| intros E0; rewrite E0 in HL; cbn in HL; lia
    | eapply Forall_impl; [| exact HWF]; intros [[kd' p'] n'] H; cbn in H |- *; unfold zi31, zu64 in H; lia
    | exact BR0| exact ACC0|].
  intros y11 y13 y14. unf. rewrite Z.add_0_l.
  pose proof (live_cnt_range (zbyte_at payload (mv_pc v)) (mv_h v)) as GR. rewrite HL in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
  set (got := live_cnt (zbyte_at payload (mv_pc v)) (mv_h v)) in *.
  (* +0x2fd4: beq want,got *)
  zstep.
  pose proof (fun m' => K3 m') as K3'. cbv beta in K3'. clear K3.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v + 1)) got) as [E|NE].
  - br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K3'. cbv beta iota delta [pf_str P_STR_PASS P_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_neq _ _) NE) in K3'. cbv beta iota delta [pf_str P_STR_PASS P_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI].
Qed.

(* =================================================================== *)
(** ** The segment *)
(* =================================================================== *)
Section FrVchk23.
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
  (** the callee dsl_vnote at target_run+0x1f4c / +0x33c0 / +0x3248 / +0x3358 (11-15 note_siteP, P_fr_note.v:423) *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_mid librep hp).

  (* ------------------------------------------------------------------ *)
  (** ** sub 3: last (11-15 P_fr_vchk.v:214) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_last_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 3.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_last_rc _ WF) as RLR. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsP, plregs, wz, P_V_OFF in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LR_FRAME LR_VM F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd]. unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 3) with P_V_LAST.
    replace (Z_to_bv 64 (d_fe d)) with (Z_to_bv 64 (mv_frame_end c) : word) by (rewrite E5; reflexivity).
    replace (Z_to_bv 64 (d_pc d)) with (Z_to_bv 64 (mv_pc c) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (d_pc d - 1)) with (Z_to_bv 64 (mv_pc c - 1) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (ac_pay F)) with (Z_to_bv 64 (mv_prog c) : word) by (rewrite E1; reflexivity).
    set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c)).
    assert (WANT : znth (d_prog d) (d_pc d) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as WR. fold want in WR.
    eapply (tr_V3 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| exact V| exact WFC| exact MEMI| exact PB| rewrite to_bytes_length, E2; reflexivity
      | rewrite E1, E2; unfold zlength in *; lia| rewrite E3, E5; lia| rewrite E5, E2; lia| | |]; fold want.
    - (* no operand: short FAIL *)
      intros EQ. rewrite E5, E3 in EQ.
      replace (1 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_last_short _ [] P_FMT_LAST_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_side line_expect_last_short .. | exact OB | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x1f50)) ED3.
      eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x1f50))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. rewrite ED3, vnote_d_n_fail. lia.
    - (* want > DSL_NONE: unknown FAIL *)
      intros m' LT GE4 V' MU' WM' MI'. rewrite E5, E3 in LT.
      replace (1 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d want (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. reflexivity. }
      apply implM_getD. unfold DSL_NONE. replace (3 <? want) with true by (symmetry; apply Z.ltb_lt; lia).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (minv_advance librep hp LR_FRAME LR_VM F K d st m m' s sv c LA LBL errv (d_pc d + 1) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 1)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length want) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 1)) st m' s sv FMT_expect_last_unknown _ [PA_u want] P_FMT_LAST_UNKNOWN []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_last_unknown; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x33c4)) ED3.
      eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x33c4))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
    - (* the want/got line *)
      intros m' LT LE3 V' MU' WM' MI'. rewrite E5, E3 in LT.
      replace (1 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d want (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. reflexivity. }
      apply implM_getD. unfold DSL_NONE. replace (3 <? want) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (minv_advance librep hp LR_FRAME LR_VM F K d st m m' s sv c LA LBL errv (d_pc d + 1) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 1)) + 239 < 2^63) by (dvcbn; lia).
      replace (d_last_rc (sd_pc d (d_pc d + 1))) with (mv_last_rc c) by (dvcbn; exact E17).
      set (ok := want =? mv_last_rc c).
      rewrite <- E17 in RLR.
      pose proof (udecZ_length want) as LN1. pose proof (sdecZ_length (mv_last_rc c)) as LN2.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 1)) st m' s sv FMT_expect_last _ [PA_u want; PA_i (mv_last_rc c); PA_s (pass_fail ok)] P_FMT_LAST []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]
          | unfold pass_fail; apply line_expect_last; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x324c)) ED3.
      eapply (tr_Twg_retL _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want (mv_last_rc c)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** sub 4: live (11-15 P_fr_vchk.v:651) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_live_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 4.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HS & Erest).
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsP, plregs, wz, P_V_OFF in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LR_FRAME LR_VM F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 4) with P_V_LIVE.
    replace (Z_to_bv 64 (d_fe d)) with (Z_to_bv 64 (mv_frame_end c) : word) by (rewrite E5; reflexivity).
    replace (Z_to_bv 64 (d_pc d)) with (Z_to_bv 64 (mv_pc c) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (d_pc d - 1)) with (Z_to_bv 64 (mv_pc c - 1) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (ac_pay F)) with (Z_to_bv 64 (mv_prog c) : word) by (rewrite E1; reflexivity).
    set (kind := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (KIND : znth (d_prog d) (d_pc d) = kind) by (subst kind; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (WANT : znth (d_prog d) (d_pc d + 1) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold kind in SR.
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    pose proof (live_cnt_rel hp kind (d_h d) (mv_h c) HS) as GOTZ.
    pose proof (live_cnt_range kind (mv_h c)) as GR. rewrite (wf_h_len c WFC) in GR. unfold NHANDLES in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
    set (got := live_cnt kind (mv_h c)) in *.
    eapply (tr_V4 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| exact V| exact WFC| exact MEMI| exact PB| rewrite to_bytes_length, E2; reflexivity
      | rewrite E1, E2; unfold zlength in *; lia| rewrite E3, E5; lia| rewrite E5, E2; lia| | |]; fold kind want got.
    - (* short *)
      intros LT. rewrite E5, E3 in LT |- *.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_live_short _ [] P_FMT_LIVE_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_side line_expect_live_short .. | exact OB | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x1f50)) ED3.
      eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x1f50))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. rewrite ED3, vnote_d_n_fail. lia.
    - (* kind out of range *)
      intros m' y13 y14 GE KG V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d kind (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      apply implM_getD. change (DSL_KIND_MAX (dtD_limits TGT)) with 64. replace (64 <? kind) with true by (symmetry; apply Z.ltb_lt; lia).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (minv_advance librep hp LR_FRAME LR_VM F K d st m m' s sv c LA LBL errv (d_pc d + 2) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length kind) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_live_range _ [PA_u kind] P_FMT_LIVE_RANGE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_live_range; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x33c4)) ED3.
      eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x33c4))); [cbn; tauto|]. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
    - (* the line *)
      intros m' GE KLE V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d kind (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      apply implM_getD. change (DSL_KIND_MAX (dtD_limits TGT)) with 64. replace (64 <? kind) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (EH : d_h (sd_pc d (d_pc d + 2)) = d_h d) by (dvcbn; reflexivity). rewrite EH.
      set (gN := DslBytes.lengthN _). assert (EG : Z.of_N gN = got) by exact GOTZ.
      rewrite (ZN_eqb want gN) by lia. rewrite <- EG. set (ok := want =? Z.of_N gN).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (minv_advance librep hp LR_FRAME LR_VM F K d st m m' s sv c LA LBL errv (d_pc d + 2) _ SP SPR DC V REL WF BANDA CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length kind) as LN1. pose proof (udecZ_length want) as LN2. pose proof (udecZ_length (Z.of_N gN)) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_live _ [PA_u kind; PA_u want; PA_u (Z.of_N gN); PA_s (pass_fail ok)] P_FMT_LIVE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_live; lia
          | vm_compute; reflexivity
          | unfold zlength, DslBytes.udecN; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail, DslBytes.udecN; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrP.f_target_run + 0x335c)) ED3.
      eapply (tr_Twg_retC _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want (Z.of_N gN)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.
End FrVchk23.
(* Print Assumptions V_last_proof, V_live_proof: in the check text Chk_P_V3_SUB23.v. *)
