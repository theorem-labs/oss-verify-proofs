(* E24b, IbA_LenInv (          ): LEN's arm from        's loop invariant (bk_finv, InfBackMu; bk_xinv, InfBackX), in
   the text        's loop cites as LEN_ARM (                     ): the fast path (len_fast_arm) when have >= 6 and
   left >= 258, else the slow arm (len_slow_arm). The code tables' tab_ok come from bk_finv's tables_ok; the fast
   call's safety and room are g-residue's FFOK_BK (J6B/IbFfokBk.ffok_bk_stmt2, with sane <> 0 in place of sane = 1),
   a Section hypothesis here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InflateInvTab InfBackMu InfBackX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IfBkRun. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IbFastShift. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbA_LenFast1. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbA_LenFast. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbA_Len.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require IbA_DistS.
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Inv.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis DCOPY : IbA_DistS.dcopy_arm_stmt v.
  Hypothesis WN32 : bc_WN v = 32768.
  (* g-residue's FFOK_BK: J6B/IbFfokBk.ffok_bk_stmt2 word for word, except is_sane (w_s w) <> 0 for = 1 *)
  Hypothesis FFOK : forall (w : iw) (WN : Z),
    (exists extL, tab_ok LENS (fun i => cat (is_codes (w_s w)) (is_lencode (w_s w)) i) (is_lenbits (w_s w)) extL = true
                  /\ extL <= cext (is_lencode (w_s w))) ->
    (exists extD, tab_ok DISTS (fun i => cat (is_codes (w_s w)) (is_distcode (w_s w)) i) (is_distbits (w_s w)) extD
                  = true /\ extD <= cext (is_distcode (w_s w))) ->
    0 <= ir_bits (w_r w) < 8 -> 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) ->
    arr_len (ic_input (w_c w)) = ir_next (w_r w) + ir_have (w_r w) -> 0 <= ir_next (w_r w) ->
    (forall j, 0 <= j < ir_next (w_r w) + ir_have (w_r w) -> 0 <= arr_get (ic_input (w_c w)) j < 256) ->
    6 <= ir_have (w_r w) < 2 ^ 31 -> 258 <= ir_left (w_r w) ->
    arr_len (is_window (w_s w)) = WN -> WN < 2 ^ 31 ->
    0 <= ir_put (w_r w) -> ir_put (w_r w) + ir_left (w_r w) = is_wsize (w_s w) -> is_wsize (w_s w) <= WN ->
    0 <= is_whave (w_s w) <= is_wsize (w_s w) -> 0 <= is_wnext (w_s w) <= is_wsize (w_s w) -> is_sane (w_s w) <> 0 ->
    ff_ok_bk (lf_s w) (ib_normc (lf_c w)) (lf_r w) = true /\ ir_put (w_r (back_fast w)) <= is_wsize (w_s w).

  Theorem len_arm_inv : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    bk_finv b -> bk_xinv b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw (pcb_arm LEN)) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm FI XI Hstk.
    unfold bk_finv in FI. unfold bk_xinv in XI. cbv zeta in FI, XI.
    destruct FI as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18
                    & F19 & F20 & F21 & F22).
    destruct XI as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & _).
    clear F7 F8 F10 F11 F12 F13 F22 X10.
    assert (NLB : LEN <> BAD) by (unfold LEN, BAD; lia).
    assert (NLT : LEN <> TYPE) by (unfold LEN, TYPE; lia).
    rewrite Hm in F9, F21, X11.
    specialize (F9 eq_refl). specialize (F21 NLB). specialize (X11 NLB).
    assert (Hn : snd (ZArmsGen.ib_in (b_i b)) = []).
    { destruct X9 as [X9 | (X9 & _)]; [exact X9 | rewrite Hm in X9; contradiction]. }
    clear X9.
    assert (Hpend : 0 <= back_pend b).
    { unfold back_pend. destruct (fst (b_i b)); [lia | unfold zlength; lia]. }
    destruct (len_tabs _ F9) as (lext & dext & TL & HL & TD & HD & Llb & Ldb & Llc & Ldc).
    assert (Lin_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                    0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
      by (intros j Hj; apply F6; lia).
    assert (Hcase : (6 <= ir_have (w_r (b_w b)) /\ 258 <= ir_left (w_r (b_w b)))
                    \/ (ir_have (w_r (b_w b)) < 6 \/ ir_left (w_r (b_w b)) < 258)) by lia.
    destruct Hcase as [[Hhv Hlf] | Hslow].
    - (* the fast path *)
      destruct (FFOK (b_w b) 32768 (ex_intro _ lext (conj TL HL)) (ex_intro _ dext (conj TD HD)) ltac:(lia) F4 X4 F5
                  F6 ltac:(lia) Hlf X2 ltac:(lia) F18 F20 ltac:(lia) F16 F17 F14)
        as (Fok & Froom).
      assert (LF : lf_facts v b).
      { constructor.
        - exact X4.
        - exact F5.
        - exact Lin_b.
        - rewrite WN32. exact X2.
        - intros i _. exact (X3 i).
        - exact F18.
        - exact F20.
        - rewrite WN32. lia.
        - exact F4.
        - exact F3.
        - lia.
        - lia.
        - split; [exact Llb | exact Ldb].
        - exact X12.
        - exact Llc.
        - exact Ldc.
        - exact X11.
        - exact Fok. }
      exact (len_fast_arm v C b I0 R M HM HF HV Hm Hhv Hlf LF Froom Hstk).
    - (* the slow arm *)
      apply (len_slow_arm v C DCOPY b I0 R M lext dext HM HF HV Hm Hslow).
      constructor.
      + exact Lin_b.
      + exact F4.
      + exact F3.
      + rewrite WN32. exact X2.
      + intros i _. exact (X3 i).
      + exact F18.
      + exact F19.
      + exact F20.
      + rewrite WN32. lia.
      + exact F16.
      + exact Llc.
      + exact Ldc.
      + exact TL.
      + exact HL.
      + exact TD.
      + exact HD.
      + exact Hn.
      + exact X5.
      + split; [exact X6|]. split; [unfold DslZlib.IB_OUT_MAX in X6; lia | exact X8].
      + lia.
  Qed.
End Inv.
End FXG.
