(*         (ZIB_P,           ): the P twin of           's              LEN's slow arm (infback.c [:478-583]),
   have < 6 or left < 258: the slow symbol (IbA_LenSym5p.ls_sym) and what LEN does with it: a literal (room left:
   ll_arm_lit_room; the window to out() first: ll_arm_lit_flush), the end of the block (ll_arm_eob), an invalid code
   (ll_arm_bad), or a length: on to dist_E (+0xae8, s8 = 24 again: [ls_todist]), the distance half
   (IbA_DistSp.dist_arm_stmt, g-residue's DIST group: a Section hypothesis here) and MATCH's copy loop
   (IbA_DistCopyp.dcopy_arm). len_slow_facts lists what the slow arm needs beyond IBMEM / IBFIX / IBVARS. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbA_LenSym0p IbA_LenSym2p
  IbA_LenSym5p IbA_LenLit2p IbA_LenLit3p IbA_DistSp IbA_DistCopyp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* len_k on a length code: the distance half, then MATCH's copy loop (IbA_DistSp's dcopy_k) *)
Lemma len_k_distp : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) here,
  code_op here <> 0 -> Z.land (code_op here) 32 = 0 -> Z.land (code_op here) 64 = 0 ->
  len_k here b = match lift ZArmsGen.ib_in (back_dist_am (code_op here)) b with
                 | BOk _ true b1 => dcopy_k b1
                 | BOk _ false b1 => BOk unit tt b1
                 | BOut _ b1 => BOut unit b1
                 end.
Proof.
  intros b here H0 H32 H64. unfold len_k. cbv zeta.
  rewrite (proj2 (Z.eqb_neq _ _) H0), H32, H64. cbn [Z.eqb negb].
  unfold bbind. destruct (lift ZArmsGen.ib_in (back_dist_am (code_op here)) b) as [[|] b1 | b1]; reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Definition ltd_C : cfg := CFG [] [] [] [dist_E] [].

(** a length code at the symbol's end (op <> 0, op & 32 = 0): on to dist_E *)
(* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0xa80 .. + 0xa88: `beqz a1; and a0,a1,32;
   bnez a0`): no `s8 := 24` at 1.4, only a0 is written *)
Lemma ls_todist : forall (M : word -> option byte) (R : bvmap 5 word) (op : Z),
  getr R 11 = zw op -> 0 < op < 256 -> Z.land op 32 = 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_E) M s6p_rom) (mkst R' (zw dist_E) M s6p_rom)
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R op H11 Hop H32. unfold ls_E, dist_E. symex_pc_lit.
  symex DPImg.psegs ltd_C 8%nat [false; false] (@nil (option expr)) [(11, EVar 32%nat)] [(32%nat, 256)]
    NoRegions [op] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa80))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TODIST" G end.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Section Len.
  Variable v : ibcv.

  (** what LEN's slow arm needs beyond IBMEM / IBFIX / IBVARS and mode = LEN: the unread input's bytes, hold / bits,
      the window (its array, bytes and bounds; put + left = wsize), the code tables' offsets and tab_ok at some
      extents, in() has nothing left (              ), out()'s counters (J6B/IbA_Len's, word for word) *)
  Record len_slow_facts (b : ibst) (lext dext : Z) : Prop := LSF {
    lsf_in_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256;
    lsf_hold : 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b));
    lsf_bits : 0 <= ir_bits (w_r (b_w b)) < 64;
    lsf_win_len : arr_len (is_window (w_s (b_w b))) = bc_WN v;
    lsf_win_b : forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256;
    lsf_put : 0 <= ir_put (w_r (b_w b));
    lsf_left : 0 <= ir_left (w_r (b_w b));
    lsf_put_left : ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b));
    lsf_wsize : 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v;
    lsf_whave : 0 <= is_whave (w_s (b_w b)) <= is_wsize (w_s (b_w b));
    lsf_lc : match is_lencode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lsf_dc : match is_distcode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lsf_ltab : tab_ok LENS (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) (is_lenbits (w_s (b_w b))) lext
               = true;
    lsf_lext : lext <= cext (is_lencode (w_s (b_w b)));
    lsf_dtab : tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b)))
                 dext = true;
    lsf_dext : dext <= cext (is_distcode (w_s (b_w b)));
    lsf_in_nil : snd (ZArmsGen.ib_in (b_i b)) = [];
    lsf_in_len : zlength (snd (b_i b)) < 2 ^ 31;
    lsf_out : 0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX /\ 0 <= ZArmsGen.ibo_calls (b_o b) < 2 ^ 62
              /\ 0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64;
    lsf_calls : ZArmsGen.ibo_calls (b_o b) <= ZArmsGen.ibo_total (b_o b) }.

  Lemma arm_post_pre : forall {A} (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M M1 R' M' pc',
    ib_mframe v M M1 -> ib_arm_post v r M1 R' M' pc' -> ib_arm_post v r M R' M' pc'.
  Proof. intros A r M M1 R' M' pc' H1 [H2 H3]. split; [exact (ib_mframe_trans v M M1 M' H1 H2) | exact H3]. Qed.

  Lemma arm_post_bool : forall {A} (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M M1 R' M' pc',
    ib_mframe v M M1 -> ib_arm_post v r M1 R' M' pc' ->
    ib_arm_post v (match r with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end) M R' M' pc'.
  Proof.
    intros A r M M1 R' M' pc' H1 [H2 H3]. split; [exact (ib_mframe_trans v M M1 M' H1 H2)|].
    destruct r; exact H3.
  Qed.

  Hypothesis C : ibctx v.
  (* the distance half, from dist_E to MATCH's head, the dispatch at BAD or inf_leave: g-residue's DIST group *)
  Hypothesis DIST : dist_arm_stmt v.

  Theorem len_slow_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (lext dext : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    (ir_have (w_r (b_w b)) < 6 \/ ir_left (w_r (b_w b)) < 258) -> len_slow_facts b lext dext ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M lext dext HM HF HV Hm Hslow LS0.
    destruct LS0 as [Lib Lh Lb Lwl Lwb Lpt Hl0 Lpl [Hws Lws] Lwh0 Llc Ldc LT LX DT DX Hn Hz Hout Hcl].
    assert (Lwh : 0 <= is_whave (w_s (b_w b)) < 2 ^ 31) by lia.
    assert (Hl31 : 0 <= ir_left (w_r (b_w b)) < 2 ^ 31) by lia.
    rewrite (back_step_len_slow b Hm Hslow).
    pose proof (ls_sym v C b I0 R M lext HM HF HV Hm Hslow LT LX Llc Lh Lb Hl31 Lib Hn Hz) as LS.
    revert LS. destruct (back_lsym_am (b_w b)) as [here w1 | w1 | rc w1] eqn:EA; intros LS.
    2:{ (* in() has nothing left: inf_leave *)
      rewrite (lift_ex_leave back_lsym_am b w1 Hn EA).
      destruct LS as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & G25 & G8).
      exists R1, M1, pcb_leave. split; [exact MS1|]. split; [exact MF1|].
      split; [reflexivity|]. split; [exists 0; exact HM1|]. split; [exact HF1|]. split; [exact HV1|].
      split; [exact G25 | exact G8]. }
    2:{ destruct LS. }
    destruct LS as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & G8 & G11 & G24 & Clen & Ews & Ewc & Ep & El & Hh1 & Hb1
                    & Hi1 & Hlk & Ht).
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
      + destruct (ll_arm_lit_flush v C (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G8 G11 S1m S1len H0 Hval Clen
                    ltac:(cbn [b_w bset_w]; rewrite El; exact L0)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws; lia)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws; exact Lws)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws, S1win, Lwl; exact Lws)
                    ltac:(intros j Hj; cbn [b_w bset_w] in Hj |- *; rewrite S1win; rewrite S1ws in Hj; apply Lwb; lia)
                    Ho1 Ho2 Ho3)
          as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        exact (arm_post_pre _ M M1 R2 M2 pc2 MF1 P2).
      + destruct (ll_arm_lit_room v C (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G8 G11 S1m S1len H0 Hval
                    ltac:(cbn [b_w bset_w]; rewrite Ep; exact Lpt)
                    ltac:(cbn [b_w bset_w]; rewrite El; lia)
                    ltac:(cbn [b_w bset_w]; rewrite Ep, El; lia)
                    ltac:(cbn [b_w bset_w]; rewrite Ep, El, S1win, Lwl; lia))
          as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        exact (arm_post_pre _ M M1 R2 M2 pc2 MF1 P2).
    - destruct (Z.eq_dec (Z.land (code_op here) 32) 0) as [H32|H32].
      2:{ (* the end of the block *)
        destruct (ll_arm_eob v C (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G11 H0 H32) as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        exact (arm_post_pre _ M M1 R2 M2 pc2 MF1 P2). }
      destruct (Z.eq_dec (Z.land (code_op here) 64) 0) as [H64|H64].
      2:{ (* an invalid code *)
        destruct (ll_arm_bad v C (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G11 H0 H32 H64) as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        exact (arm_post_pre _ M M1 R2 M2 pc2 MF1 P2). }
      (* a length: on to dist_E, the distance half, then the copy loop *)
      pose proof (code_op_range here) as Rop.
      destruct (ls_todist M1 R1 (code_op here) G11 ltac:(lia) H32) as (R2 & MS2 & FR2).
      assert (HF2 : IBFIX v R2).
      { apply (IBFIXL_8 v R2); [unfold IBFIXL; rewrite !FR2 by reflexivity; exact HF1]. }
      assert (HV2 : IBVARS v w1 R2) by (unfold IBVARS; cbv zeta; rewrite !FR2 by reflexivity; exact HV1).
      assert (DE : dist_entry v (bset_w b w1) I0 R2 M1 here dext).
      { unfold dist_entry. cbn [b_w bset_w b_i b_o].
        split; [exact HM1|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact S1m|].
        split; [rewrite FR2 by reflexivity; exact G8|]. split; [rewrite FR2 by reflexivity; exact G11|].
        split; [exact Ht|]. split; [exact Hlk|]. split; [exact H0|]. split; [exact H32|]. split; [exact H64|].
        split; [exact S1len|]. split; [exact Clen|].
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
      destruct (DIST (bset_w b w1) I0 R2 M1 here dext DE) as (R3 & M3 & pc3 & MS3 & P3).
      rewrite (len_k_distp (bset_w b w1) here H0 H32 H64).
      destruct (lift ZArmsGen.ib_in (back_dist_am (code_op here)) (bset_w b w1)) as [[|] b2 | b2].
      + (* the distance is good: the copy loop *)
        destruct P3 as (-> & MF3 & I3 & DP).
        destruct (dcopy_arm v C b2 I3 R3 M3 DP) as (R4 & M4 & pc4 & MS4 & P4).
        exists R4, M4, pc4.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2
                         (msteps_trans DPImg.psegs _ _ _ MS3 MS4)))|].
        exact (arm_post_bool (dcopy_k b2) M M3 R4 M4 pc4 (ib_mframe_trans v M M1 M3 MF1 MF3) P4).
      + (* an invalid distance code, or one too far back: the dispatch at BAD *)
        exists R3, M3, pc3.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
        exact (arm_post_bool (BOk unit tt b2) M M1 R3 M3 pc3 MF1 P3).
      + (* in() has nothing left: inf_leave *)
        exists R3, M3, pc3.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
        exact (arm_post_bool (BOut unit b2) M M1 R3 M3 pc3 MF1 P3).
  Qed.
End Len.
End FXG.
