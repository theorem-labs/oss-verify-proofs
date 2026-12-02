(*         (ZIB_P,           ): the P twin of           's                 LEN's arm from        's loop invariant
   (bk_finv, InfBackMu; bk_xinv, InfBackX), in g-residue's text IbArmStmt6p.len_arm_stmt: the fast path when have >= 6
   and left >= 258, else the slow arm (IbA_Lenp.len_slow_arm). The code tables' tab_ok come from bk_finv's tables_ok.
   Two Section hypotheses, each the exact statement its owner proves:
   - [len_fast_case_stmt]: the fast case of len_arm_stmt (g-residue's IbA_LenFastp, over        's IbA_LenFast1p /
     IbFfokBkp and P-IFW; J6B/IbA_LenInv's fast branch with them);
   - IbA_DistSp.dist_arm_stmt: LEN's distance half (unit-d's DIST group).
   [LEN_ARM_P_of] gives P-TOP's premise IbArmStmt6p.LEN_ARM_P from the two. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InflateInvTab InfBackMu InfBackX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbArmStmt6p IbA_DistSp IbA_Lenp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** what tables_ok gives LEN: tab_ok for both tables at some extents within cext, root bits <= 15, the offsets *)
Lemma len_tabs : forall s, tables_ok s = true ->
  exists lext dext,
    tab_ok LENS (cat (is_codes s) (is_lencode s)) (is_lenbits s) lext = true /\ lext <= cext (is_lencode s)
    /\ tab_ok DISTS (cat (is_codes s) (is_distcode s)) (is_distbits s) dext = true /\ dext <= cext (is_distcode s)
    /\ 0 <= is_lenbits s <= 15 /\ 0 <= is_distbits s <= 15
    /\ match is_lencode s with CDyn ofs => 0 <= ofs <= 1444 | _ => True end
    /\ match is_distcode s with CDyn ofs => 0 <= ofs <= 1444 | _ => True end.
Proof.
  intros s T. unfold tables_ok in T.
  destruct (tables_ok_cases _ _ _ _ _ _ T) as [(E1 & E2 & E3 & E4 & T1 & T2) | (o2 & E1 & E2 & H1 & H2 & T1 & T2)].
  - exists 512, 32.
    split; [exact T1|]. split; [rewrite E1; cbn [cext]; lia|].
    split; [exact T2|]. split; [rewrite E2; cbn [cext]; lia|].
    split; [rewrite E3; lia|]. split; [rewrite E4; lia|].
    split; [rewrite E1; exact I | rewrite E2; exact I].
  - exists o2, (is_next s - o2).
    pose proof (tab_ok_root _ _ _ _ T1) as (RL & _). pose proof (tab_ok_root _ _ _ _ T2) as (RD & _).
    split; [exact T1|]. split; [rewrite E1; cbn [cext]; lia|].
    split; [exact T2|]. split; [rewrite E2; cbn [cext]; lia|].
    split; [lia|]. split; [lia|].
    split; [rewrite E1; cbn beta iota; lia | rewrite E2; cbn beta iota; lia].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Inv.
  Variable v : ibcv.

  (** LEN's fast path, from the loop's invariants: the case have >= 6, left >= 258 of len_arm_stmt *)
  Definition len_fast_case_stmt : Prop :=
    forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
      IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
      bk_finv b -> bk_xinv b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
      6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) ->
      exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
        /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.

  Hypothesis C : ibctx v.
  Hypothesis WN32 : bc_WN v = 32768.
  Hypothesis FAST : len_fast_case_stmt.
  Hypothesis DIST : dist_arm_stmt v.

  Theorem len_arm_inv : len_arm_stmt v.
  Proof.
    intros b I0 R M HM HF HV Hm FI XI Hstk.
    destruct (Z_le_gt_dec 6 (ir_have (w_r (b_w b)))) as [Hhv|Hhv];
      [destruct (Z_le_gt_dec 258 (ir_left (w_r (b_w b)))) as [Hlf|Hlf];
       [exact (FAST b I0 R M HM HF HV Hm FI XI Hstk Hhv Hlf)|]|].
    all: assert (Hslow : ir_have (w_r (b_w b)) < 6 \/ ir_left (w_r (b_w b)) < 258) by lia.
    all: unfold bk_finv in FI; unfold bk_xinv in XI; cbv zeta in FI, XI.
    all: destruct FI as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18
                         & F19 & F20 & F21 & F22).
    all: destruct XI as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & _).
    all: assert (NLB : LEN <> BAD) by (unfold LEN, BAD; lia).
    all: rewrite Hm in F9.
    all: specialize (F9 eq_refl).
    all: assert (Hn : snd (ZArmsGen.ib_in (b_i b)) = [])
           by (destruct X9 as [X9 | (X9 & _)]; [exact X9 | exfalso; rewrite Hm in X9; unfold LEN, TYPE in X9; lia]).
    all: destruct (len_tabs _ F9) as (lext & dext & TL & HL & TD & HD & Llb & Ldb & Llc & Ldc).
    all: assert (Lin_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                         0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
           by (intros j Hj; apply F6; lia).
    all: apply (len_slow_arm v C DIST b I0 R M lext dext HM HF HV Hm Hslow).
    all: constructor;
      [ exact Lin_b | exact F4 | exact F3 | rewrite WN32; exact X2 | intros i _; exact (X3 i) | exact F18 | exact F19
      | exact F20 | rewrite WN32; lia | exact F16 | exact Llc | exact Ldc | exact TL | exact HL | exact TD | exact HD
      | exact Hn | exact X5 | split; [exact X6|]; split; [unfold DslZlib.IB_OUT_MAX in X6; lia | exact X8] | lia ].
  Qed.
End Inv.
End FXG.

(** P-TOP's premise, from the fast case (g-residue /        ) and the distance half (unit-d) *)
Theorem LEN_ARM_P_of :
  (forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState) (v : ibcv), ibctx v -> bc_WN v = 32768 ->
     @len_fast_case_stmt fx v) ->
  (forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState) (v : ibcv), ibctx v -> @dist_arm_stmt fx v) ->
  LEN_ARM_P.
Proof. intros HFA HDI fx v C W. exact (@len_arm_inv fx v C W (HFA fx v C W) (HDI fx v C)). Qed.
