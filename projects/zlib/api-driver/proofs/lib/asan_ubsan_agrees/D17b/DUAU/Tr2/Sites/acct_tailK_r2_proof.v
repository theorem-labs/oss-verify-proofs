(*                         (                 ; sites/au/acct_tailK_r2.TAKEN): PROOF of the AU site acct_tailK_r2 (statement
                                    md5         ), r2 ASan+UBSan pin 82286177. Each [Lemma <name> : <name>_r2_stmt].
   ROUTE: my DU proofs D17b/DU/Tr2/Sp/P_tails.v (          cnt_ok, cnt_skip, cnt_liberr, tail_generic), step for step at the AU
   offsets (symbol + offset; au_a13/dis/target_run.dis): the fold +0x35f0 .. +0x3610 (9 rows), the 3-way branch +0x3614 / +0x3618,
   the counters +0x361c (ld slot 352 ; j +0x363c), +0x3624 (ld/add/sd n_liberr ; sw saw_liberr ; j), +0x3638 (ld slot 344),
   +0x363c (ld/add/sd), the clamp +0x35e4 .. +0x35ec. AU-only helpers: tail_sepA (V below s1, from actx_okA and s1 = sp),
   tail_slotsA (the three slot cells out of pslotsA), tail_rngA (the footprint for the slot and V accesses out of fpA),
   pslotsA_keep (the slots survive the tail's V stores). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).
Local Notation psegsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs.

(** the tail's footprint with V's offset folded (V = F + 480) *)
Lemma tail_fpA_lit : forall F, tail_fpA F = [(ac_fr F + 568, ac_fr F + 600); (ac_fr F + 640, ac_fr F + 648)].
Proof.
  intros F. unfold tail_fpA, V_A, A_V_OFF.
  replace (ac_fr F + 480 + 88) with (ac_fr F + 568) by lia. replace (ac_fr F + 480 + 120) with (ac_fr F + 600) by lia.
  replace (ac_fr F + 480 + 160) with (ac_fr F + 640) by lia. replace (ac_fr F + 480 + 168) with (ac_fr F + 648) by lia.
  reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_mut_lib.v l.66 (as my DU P_tails) *)
Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Section TailP.
  Context {rcT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** V lies below the slot base: V's fake frame is an ac_fk block (ablk: below KLS or ATOP), ATOP + 4096 <= ac_lo, and
      ac_lo + ARM_STACK_A <= ac_sp = ac_s1 *)
  Lemma tail_sepA : forall F, actx_okA F -> ac_s1 F = ac_sp F -> V_A F + A_V_SIZE <= ac_s1 F.
  Proof.
    intros F AOK ES.
    destruct AOK as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & (c & IC & SZ) & _).
    pose proof (A10 _ IC) as BK. cbn in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    pose proof (@ATOP_range rcT) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. lia.
  Qed.

  (** the three slot cells the tail loads: s1+344 = &V.n_skip, s1+352 = &V.n_ok (run 3's last two), s1+464 = the prime (run 4) *)
  Lemma tail_slotsA : forall F m, pslotsA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegsA m (ac_s1 F + 344)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (V_A F + 104)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (V_A F + 88))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegsA m (ac_s1 F + 464)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FNV_PRIME)].
  Proof.
    intros F m (s & SC & _ & _ & R3 & R4).
    unfold slots_ctxA in SC. cbv zeta in SC.
    destruct SC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & H104 & H88 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HP & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run3,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 in R3, R4.
    cbn [map] in R3, R4.
    split.
    - match type of R3 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L =>
        assert (E : L = firstn 13 L ++ skipn 13 L) by (symmetry; apply firstn_skipn) end.
      rewrite E in R3. apply Startup_kit.rw_cells_app in R3. destruct R3 as [_ R3]. cbn [firstn skipn] in R3.
      rewrite H104, H88 in R3.
      match type of R3 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?A _ =>
        replace (ac_s1 F + 344) with A by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3; cbn; lia) end.
      exact R3.
    - match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L =>
        assert (E : L = firstn 12 L ++ skipn 12 L) by (symmetry; apply firstn_skipn) end.
      rewrite E in R4. apply Startup_kit.rw_cells_app in R4. destruct R4 as [_ R4]. cbn [firstn skipn] in R4.
      match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L2 =>
        assert (E2 : L2 = firstn 1 L2 ++ skipn 1 L2) by (symmetry; apply firstn_skipn) end.
      rewrite E2 in R4. apply Startup_kit.rw_cells_app in R4. destruct R4 as [R4 _]. cbn [firstn skipn] in R4.
      rewrite HP in R4.
      match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?A _ =>
        replace (ac_s1 F + 464) with A by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4; cbn; lia) end.
      exact R4.
  Qed.

  (** the footprint of the tail's accesses: the two slot words, the prime word, V *)
  Lemma tail_rngA : forall F RNG, actx_okA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_s1 F + 344) 16
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_s1 F + 464) 8
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (V_A F) A_V_SIZE.
  Proof.
    intros F RNG AOK ES TOP FP.
    destruct FP as (FP1 & _ & _ & _ & _ & FPV & _).
    destruct AOK as (_ & _ & A3 & _). unfold ARM_STACK_A in A3.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FP1| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FP1| lia| lia]|].
    exact FPV.
  Qed.

  (* the slot runs' offsets, unfolded where lia must see them *)
  Local Ltac dj := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4; lia.

  (** the slots survive the tail's V stores *)
  Lemma pslotsA_keep : forall F m m', pslotsA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(ac_fr F + 568, ac_fr F + 600); (ac_fr F + 640, ac_fr F + 648)] m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegsA m m' -> V_A F + A_V_SIZE <= ac_s1 F -> pslotsA F m'.
  Proof.
    intros F m m' (s & SC & R1 & R2 & R3 & R4) MU WM SEP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    exists s. split; [exact SC|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact R1| exact MU| exact WM| rewrite Z1; cbn; dj]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact R2| exact MU| exact WM| rewrite Z2; cbn; dj]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact R3| exact MU| exact WM| rewrite Z3; cbn; dj]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact R4| exact MU| exact WM| rewrite Z4; cbn; dj].
  Qed.

  (* the stepper folds s11 = V + 576 to F + 1056; the statements keep V_A F + 576 *)
  Local Ltac fold_s11 F := try (replace (wz (ac_fr F + 1056)) with (wz (V_A F + 576)) by (unfold V_A, A_V_OFF; f_equal; lia)).

  Local Ltac unf := unfold A_TAIL_CLAMP, A_TAIL_RC2, A_TAIL_GENERIC, A_CNT_OK, A_CNT_LIBERR, A_CNT_SKIP, A_ARM_EXIT,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FNV_PRIME in *.

  (** the facts every counter / fold walk opens with *)
  Local Ltac open_ctx CTX :=
    let AOK := fresh "AOK" in let ES := fresh "ES" in let TOP := fresh "TOP" in let FP := fresh "FP" in let PS := fresh "PS" in
    destruct CTX as (AOK & ES & TOP & FP & PS);
    let SEP := fresh "SEP" in pose proof (tail_sepA _ AOK ES) as SEP;
    let SL1 := fresh "SL1" in let SL2 := fresh "SL2" in destruct (tail_slotsA _ _ PS) as [SL1 SL2];
    let RG1 := fresh "RG1" in let RG2 := fresh "RG2" in let RGV := fresh "RGV" in
    destruct (tail_rngA _ _ AOK ES TOP FP) as (RG1 & RG2 & RGV).

  (** *** the three counter blocks *)
  (** +0x361c: ld a1,352(s1) ; j +0x363c ; ld a0,0(a1) ; add a0,a0,1 ; sd a0,0(a1) ; (the join) *)
  Lemma cnt_ok : cnt_ok_r2_stmt.
  Proof.
    unfold cnt_ok_r2_stmt. intros Q F RNG v FR fc WF.
    intros until m0. intros CTX V MU WM MI K. open_ctx CTX.
    unfold tailKA in K. rewrite tail_fpA_lit in MU, K. unfold arm_regsA in *. unf.
    pose proof (wf_n_ok v WF) as R1. unfold zu64 in R1.
    unfold V_A, A_V_OFF, A_V_SIZE in *. replace (ac_fr F + 480 + 576) with (ac_fr F + 1056) in K by lia.
    vat_open V. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.set_digest_rc in V. vmcbn_in V.
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [| exact MU| exact WM| exact MI].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc. cbn [Z.eqb orb]. vat_close. exact V.
  Qed.

  (** +0x3638: ld a1,344(s1) ; ld a0,0(a1) ; add a0,a0,1 ; sd a0,0(a1) ; (the join) *)
  Lemma cnt_skip : cnt_skip_r2_stmt.
  Proof.
    unfold cnt_skip_r2_stmt. intros Q F RNG v FR fc WF.
    intros until m0. intros CTX V MU WM MI K. open_ctx CTX.
    unfold tailKA in K. rewrite tail_fpA_lit in MU, K. unfold arm_regsA in *. unf.
    pose proof (wf_n_skip v WF) as R1. unfold zu64 in R1.
    unfold V_A, A_V_OFF, A_V_SIZE in *. replace (ac_fr F + 480 + 576) with (ac_fr F + 1056) in K by lia.
    vat_open V. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.set_digest_rc in V. vmcbn_in V.
    zstep. zstep. zstep. zstep.
    eapply K; [| exact MU| exact WM| exact MI].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc. cbn [Z.eqb orb]. vat_close. exact V.
  Qed.

  (** +0x3624: ld a1,96(s10) ; add a1,a1,1 ; sd a1,96(s10) ; sw a0,112(s10) (a0 = 1) ; j the join *)
  Lemma cnt_liberr : cnt_liberr_r2_stmt.
  Proof.
    unfold cnt_liberr_r2_stmt. intros Q F RNG v FR fc WF.
    intros until m0. intros CTX V MU WM MI K. open_ctx CTX.
    unfold tailKA in K. rewrite tail_fpA_lit in MU, K. unfold arm_regsA in *. unf.
    pose proof (wf_n_liberr v WF) as R1. unfold zu64 in R1.
    unfold V_A, A_V_OFF, A_V_SIZE in *. replace (ac_fr F + 480 + 576) with (ac_fr F + 1056) in K by lia.
    vat_open V. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.set_digest_rc in V. vmcbn_in V.
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [| exact MU| exact WM| exact MI].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc. cbn [Z.eqb orb]. vat_close. exact V.
  Qed.

  (** *** tail_generic +0x35f0: [ld a0,160(s10) ; xor a1,a0,s6 ; li a0,1 ; ld a2,464(s1) ; mul ; xor s4 ; mul ;
      sw s4,116(s10) ; sd a1,160(s10)], then [beq s4,a0 -> +0x3624 ; bnez s4 -> +0x3638 ; else +0x361c] *)
  Lemma tail_generic : tail_generic_r2_stmt.
  Proof.
    unfold tail_generic_r2_stmt. intros Q F RNG v FR fc WF.
    intros until t6. intros OB RB CTX V MI K.
    pose proof CTX as CTX0.
    pose proof (cnt_ok Q F RNG v FR fc WF) as CNT0. unfold cnt_ok_r2_stmt in CNT0.
    pose proof (cnt_liberr Q F RNG v FR fc WF) as CNT1. unfold cnt_liberr_r2_stmt in CNT1.
    pose proof (cnt_skip Q F RNG v FR fc WF) as CNT2. unfold cnt_skip_r2_stmt in CNT2.
    open_ctx CTX.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch_refl [(ac_fr F + 568, ac_fr F + 600); (ac_fr F + 640, ac_fr F + 648)] m) as MU.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono_refl psegsA m) as WM.
    pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
    pose proof PS as PS0.
    unfold arm_regsA. unf.
    unfold V_A, A_V_OFF, A_V_SIZE in V, SEP, SL1, RGV |- *.
    vat_open V.
    (* ld digest ; xor op ; li 1 ; ld prime ; mul ; xor rc ; mul ; sw last_rc ; sd digest *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* beq rc,1 -> cnt_liberr ; bnez rc -> cnt_skip ; else cnt_ok *)
    zstep. destruct (Z.eq_dec rc 1) as [E1|N1].
    { brF_t Br1. clear Br1. subst rc.
      fold_s11 F. eapply CNT1; [| | rewrite tail_fpA_lit; exact MU| exact WM| exact MI| exact K].
      - destruct CTX0 as (AOK' & ES' & TOP' & FP' & PS').
        split; [exact AOK'|]. split; [exact ES'|]. split; [exact TOP'|]. split; [exact FP'|].
        eapply pslotsA_keep; [exact PS'| exact MU| exact WM| unfold V_A, A_V_OFF, A_V_SIZE; lia].
      - unfold V_A, A_V_OFF.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.set_digest_rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.P_FNV_PRIME.
        vat_close. rewrite ?Z_to_bv_mod64'.
        rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V. }
    brF_f Br1. clear Br1.
    zstep. destruct (Z.eq_dec rc 0) as [E0|N0].
    { brF_f Br0. clear Br0. subst rc.
      fold_s11 F. eapply CNT0; [| | rewrite tail_fpA_lit; exact MU| exact WM| exact MI| exact K].
      - destruct CTX0 as (AOK' & ES' & TOP' & FP' & PS').
        split; [exact AOK'|]. split; [exact ES'|]. split; [exact TOP'|]. split; [exact FP'|].
        eapply pslotsA_keep; [exact PS'| exact MU| exact WM| unfold V_A, A_V_OFF, A_V_SIZE; lia].
      - unfold V_A, A_V_OFF.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.set_digest_rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.P_FNV_PRIME.
        vat_close. rewrite ?Z_to_bv_mod64'.
        rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V. }
    brF_t Br0. clear Br0. assert (E2 : rc = 2) by lia. subst rc.
    fold_s11 F. eapply CNT2; [| | rewrite tail_fpA_lit; exact MU| exact WM| exact MI| exact K].
    - destruct CTX0 as (AOK' & ES' & TOP' & FP' & PS').
      split; [exact AOK'|]. split; [exact ES'|]. split; [exact TOP'|]. split; [exact FP'|].
      eapply pslotsA_keep; [exact PS'| exact MU| exact WM| unfold V_A, A_V_OFF, A_V_SIZE; lia].
    - unfold V_A, A_V_OFF.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.set_digest_rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.P_FNV_PRIME.
      vat_close. rewrite ?Z_to_bv_mod64'.
      rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V.
  Qed.

  (** *** tail_rc2 +0x35ec: li s4,2 ; then the fold *)
  Lemma tail_rc2 : tail_rc2_r2_stmt.
  Proof.
    unfold tail_rc2_r2_stmt. intros Q F RNG v FR fc WF.
    intros until t6. intros OB CTX V MI K.
    pose proof (tail_generic Q F RNG v FR fc WF) as TG. unfold tail_generic_r2_stmt in TG.
    unfold arm_regsA in *. unfold A_TAIL_RC2.
    zstep.
    exact (TG m op 2 ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 OB ltac:(lia) CTX V MI K).
  Qed.

  (** *** tail_clamp +0x35e4: li a0,2 ; bltu s4,a0 -> +0x35f0 ; li s4,2 ; (the fold) *)
  Lemma tail_clamp : tail_clamp_r2_stmt.
  Proof.
    unfold tail_clamp_r2_stmt. intros Q F RNG v FR fc WF.
    intros until t6. intros OB RB CTX V MI K.
    pose proof (tail_generic Q F RNG v FR fc WF) as TG. unfold tail_generic_r2_stmt in TG.
    unfold arm_regsA in *. unfold A_TAIL_CLAMP.
    zstep. zstep. destruct (Z_lt_dec rc 2) as [L2|G2].
    - brF_t Bc. clear Bc. rewrite (Z.min_l rc 2) in K by lia.
      exact (TG m op rc ra gp tp t0 t1 t2 s0 (wz 2) a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 OB ltac:(lia) CTX V MI K).
    - brF_f Bc. clear Bc. rewrite (Z.min_r rc 2) in K by lia.
      zstep.
      exact (TG m op 2 ra gp tp t0 t1 t2 s0 (wz 2) a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 OB ltac:(lia) CTX V MI K).
  Qed.
End TailP.
