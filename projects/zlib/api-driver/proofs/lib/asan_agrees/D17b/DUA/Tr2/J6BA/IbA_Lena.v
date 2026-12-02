(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow arm, whole, over the walk's relation on the dsl ASan image
   (the twin of              's len_slow_arm): one back_step at LEN on the slow path, from the arm's entry to the
   dispatch or to inf_leave. The symbol is IbA_LenSym7a.ls_sym; a literal, the end of a block or an invalid code are
   IbA_LenLit2a / IbA_LenLit3a; a length goes on to the distance half (the Section hypothesis DIST, IbA_LenSa's
   dist_arm_stmtA) and MATCH's copy loop (IbA_DistCopya.dcopy_armA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IbA_DistSp IbA_Lenp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbPull6a IbFp6a IbA_LenSym2a IbA_DistFar1a IbA_DistSa IbA_DistCopya IbA_LenSym7a IbA_LenLit2a IbA_LenLit3a IbA_LenSa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Len.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).

  Lemma arm_post_preA : forall {A} (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M M1 R' M' pc',
    ib_mframe v M M1 -> ib_arm_post v r M1 R' M' pc' -> ib_arm_post v r M R' M' pc'.
  Proof. intros A r M M1 R' M' pc' H1 [H2 H3]. split; [exact (ib_mframe_trans v M M1 M' H1 H2) | exact H3]. Qed.

  Lemma arm_post_boolA : forall {A} (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M M1 R' M' pc',
    ib_mframe v M M1 -> ib_arm_post v r M1 R' M' pc' ->
    ib_arm_post v (match r with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end) M R' M' pc'.
  Proof.
    intros A r M M1 R' M' pc' H1 [H2 H3]. split; [exact (ib_mframe_trans v M M1 M' H1 H2)|].
    destruct r; exact H3.
  Qed.

  (* the distance half, from ls_E on a length code to MATCH's head, the dispatch at BAD or inf_leave *)
  Hypothesis DIST : dist_arm_stmtA v RNG.

  Theorem len_slow_armA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (lext dext : Z),
    (* zlib 1.4 (unit-d           ): LEN's entry is IbArmL6a's conjunction (s4 = (S + 108) >> 3, s10 = in());
       1.3.1: s10 = (S + 108) >> 3 *)
    IBMEM v b I0 M -> IBFIX v R ->
    (getr R 20 = zw (Z.shiftr (bc_S v + 108) 3) /\ getr R 26 = zw AddrA.f_ib_in) -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = LEN ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    (ir_have (w_r (b_w b)) < 6 \/ ir_left (w_r (b_w b)) < 258) -> len_slow_factsA v b lext dext ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof using C FP DIST.
    intros b I0 R M lext dext HM HF H25 HV Hm C400 Hslow LS0.
    destruct LS0 as [Lib Lh Lb Lwl Lwb Lpt Hl0 Lpl [Hws Lws] Lwh0 Llc Ldc LT LX DT DX Hn Hz Hout Hcl].
    assert (Hl31 : 0 <= ir_left (w_r (b_w b)) < 2 ^ 31) by lia.
    assert (Hput : 0 <= ir_put (w_r (b_w b)) <= bc_WN v) by lia.
    rewrite (back_step_len_slow b Hm Hslow).
    pose proof (ls_sym v C RNG FP b I0 R M lext HM HF H25 HV Hm C400 Hslow Hl31 LT LX Llc Lh Lb Lib Hn Hz Hput) as LS.
    revert LS. destruct (back_lsym_am (b_w b)) as [here w1 | w1 | rc w1] eqn:EA; intros LS.
    2:{ (* in() has nothing left: inf_leave *)
      rewrite (lift_ex_leave back_lsym_am b w1 Hn EA). cbv beta iota.
      destruct LS as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & C1 & G22 & G19).
      exists R1, M1, pcb_leave. split; [exact MS1|]. split; [exact MF1|].
      split; [reflexivity|].
      split; [exists 0, (ir_put (w_r (b_w (mkB (set_ret (null_in w1) Z_BUF_ERROR) (b_i b) (b_o b)))));
              rewrite bput_id; exact HM1|].
      split; [exact HF1|]. split; [exact HV1|]. split; [exact C1|]. split; [exact G22 | exact G19]. }
    2:{ destruct LS. }
    (* zlib 1.4: IbA_LenSym7a.lsE_post *)
    destruct LS as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & G26 & G10 & G19 & G20 & C92 & C400a & C240 & C296
                    & Ews & Ewc & Ep & El & Hh1 & Hb1 & Hi1 & Hlk & Ht).
    rewrite (lift_run back_lsym_am b here w1 EA). cbv beta iota.
    assert (S1m : is_mode (w_s w1) = LEN) by (rewrite Ews; exact Hm).
    assert (S1len : is_length (w_s w1) = code_val here) by (rewrite Ews; reflexivity).
    assert (S1ws : is_wsize (w_s w1) = is_wsize (w_s (b_w b))) by (rewrite Ews; reflexivity).
    assert (S1wh : is_whave (w_s w1) = is_whave (w_s (b_w b))) by (rewrite Ews; reflexivity).
    assert (S1win : is_window (w_s w1) = is_window (w_s (b_w b))) by (rewrite Ews; reflexivity).
    pose proof (term_ok_LENS 15 here Ht) as (Tb & Tc).
    destruct Hout as (Ho1 & Ho2 & Ho3).
    destruct (Z.eq_dec (code_op here) 0) as [H0|H0].
    - (* a literal *)
      assert (Hval : code_val here < 256).
      { destruct Tc as [(T1 & T2) | [(T1 & T2 & T3 & T4) | (T1 & T2)]]; [exact T2 | lia |].
        exfalso. rewrite H0 in T1. apply T1. reflexivity. }
      destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L0].
      + destruct (ll_arm_lit_flushA v C RNG FP (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G10 G19 G20 C92 C296 S1m S1len
                    H0 Hval
                    ltac:(cbn [b_w bset_w]; rewrite El; exact L0)
                    ltac:(cbn [b_w bset_w]; rewrite Ep; exact Lpt)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws; lia)
                    ltac:(cbn [b_w bset_w]; rewrite Ep; lia)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws; exact Lws)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws, S1win, Lwl; exact Lws)
                    ltac:(intros j Hj; cbn [b_w bset_w] in Hj |- *; rewrite S1win; rewrite S1ws in Hj; apply Lwb; lia)
                    Ho1 Ho2 Ho3)
          as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        exact (arm_post_preA _ M M1 R2 M2 pc2 MF1 P2).
      + destruct (ll_arm_lit_roomA v C RNG FP (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G10 G19 G20 C92 C296 S1m S1len
                    H0 Hval
                    ltac:(cbn [b_w bset_w]; rewrite Ep; exact Lpt)
                    ltac:(cbn [b_w bset_w]; rewrite El; lia)
                    ltac:(cbn [b_w bset_w]; rewrite Ep, El; lia)
                    ltac:(cbn [b_w bset_w]; rewrite Ep, El, S1win, Lwl; lia))
          as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        exact (arm_post_preA _ M M1 R2 M2 pc2 MF1 P2).
    - destruct (Z.eq_dec (Z.land (code_op here) 32) 0) as [H32|H32].
      2:{ (* the end of the block *)
        destruct (ll_arm_eobA v C RNG FP (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G10 G19 C296
                    ltac:(cbn [b_w bset_w]; rewrite El; lia) ltac:(cbn [b_w bset_w]; rewrite Ep; lia) H0 H32)
          as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        exact (arm_post_preA _ M M1 R2 M2 pc2 MF1 P2). }
      destruct (Z.eq_dec (Z.land (code_op here) 64) 0) as [H64|H64].
      2:{ (* an invalid code *)
        destruct (ll_arm_badA v C RNG FP (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G10 G19 C296
                    ltac:(cbn [b_w bset_w]; rewrite El; lia) ltac:(cbn [b_w bset_w]; rewrite Ep; lia) H0 H32 H64)
          as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        exact (arm_post_preA _ M M1 R2 M2 pc2 MF1 P2). }
      (* a length: the distance half from ls_E, then the copy loop *)
      assert (DE : dist_entryA v (bset_w b w1) I0 R1 M1 here dext).
      { unfold dist_entryA. cbn [b_w bset_w b_i b_o].
        split; [exact HM1|]. split; [exact HF1|]. split; [exact HV1|]. split; [exact S1m|].
        split; [exact G26|]. split; [exact G10|]. split; [exact G19|]. split; [exact G20|].
        split; [exact Ht|]. split; [exact Hlk|]. split; [exact H0|]. split; [exact H32|]. split; [exact H64|].
        split; [exact S1len|]. split; [exact C92|]. split; [exact C400a|]. split; [exact C240|]. split; [exact C296|].
        split; [rewrite Ews; exact DT|]. split; [rewrite Ews; exact DX|]. split; [rewrite Ews; exact Ldc|].
        constructor; cbn [b_w bset_w b_i b_o].
        - exact Hi1.
        - exact Hh1.
        - exact Hb1.
        - rewrite S1win. exact Lwl.
        - rewrite S1win. exact Lwb.
        - rewrite Ep. exact Lpt.
        - rewrite El. exact Hl0.
        - rewrite Ep, El, S1ws. exact Lpl.
        - rewrite S1ws. split; [exact Hws | exact Lws].
        - rewrite S1wh, S1ws. exact Lwh0.
        - exact Hn.
        - exact Hz.
        - exact (conj Ho1 (conj Ho2 Ho3)).
        - exact Hcl. }
      destruct (DIST (bset_w b w1) I0 R1 M1 here dext DE) as (R3 & M3 & pc3 & MS3 & P3).
      rewrite (IbA_Lenp.len_k_distp (bset_w b w1) here H0 H32 H64).
      destruct (lift ZArmsGen.ib_in (back_dist_am (code_op here)) (bset_w b w1)) as [[|] b2 | b2].
      + (* the distance is good: the copy loop *)
        destruct P3 as (-> & MF3 & I3 & DP).
        destruct (dcopy_armA v C RNG FP b2 I3 R3 M3 DP) as (R4 & M4 & pc4 & MS4 & P4).
        exists R4, M4, pc4.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
        exact (arm_post_boolA (IbA_DistSp.dcopy_k b2) M M3 R4 M4 pc4 (ib_mframe_trans v M M1 M3 MF1 MF3) P4).
      + (* an invalid distance code, or one too far back: the dispatch at BAD *)
        exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS3)|].
        exact (arm_post_boolA (BOk unit tt b2) M M1 R3 M3 pc3 MF1 P3).
      + (* in() has nothing left: inf_leave *)
        exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS3)|].
        exact (arm_post_boolA (BOut unit b2) M M1 R3 M3 pc3 MF1 P3).
  Qed.
End Len.
End FXG.
