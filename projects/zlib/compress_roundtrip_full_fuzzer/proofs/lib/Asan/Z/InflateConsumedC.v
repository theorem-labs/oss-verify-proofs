(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (          s2 (1); DEV): inflate's consumed count is in [0, its input] at EVERY return code, at
   the zlib 1.4 model.  A new text: no existing statement changes.  It discharges        's DEV hypothesis HCONS of
   ZL2W/RtU2J (Section U2), under the premises ZLoopFactsC.ic_inflate_factsC already takes.

   The model gives the range at Z_OK only (InflateCall.IPOST2).  The other exits:
   - a leave (every code but the two direct returns): the count is ir_next of the restored registers, in range by
     REGS (WINV), as in inflate_m_post2's leave case, which never used its Z_OK premise for this part;
   - the direct return Z_NEED_DICT (arm_DICT): the arm RESTOREs before it returns, so next_in = ir_next; proved here
     for every arm by inf_loop_ri (the frame-lemma pattern of InflateFrameIn, with no premise);
   - a stream that enters in MEM: the loop returns at once, and the count is 0. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.Inftrees ubsan_halts.Z.InflateFast ubsan_halts.Z.InflateArms
  ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefZApi
  ubsan_halts.Z.RefInflateRel ubsan_halts.Z.RefUpdWin1 ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeH ubsan_halts.Z.RefInflateSafeK ubsan_halts.Z.RefInflateSafeS1
  ubsan_halts.Z.RefInflateSafeS2 ubsan_halts.Z.RefInflateSafeS3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeFR
  ubsan_halts.Z.RefInflateEqS ubsan_halts.Z.RefInflateEqB ubsan_halts.Z.InflateFrameIn ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInst
  ubsan_halts.Z.ZApiInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prelim ubsan_halts.Spec.ZApiC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** * 1. A direct Z_NEED_DICT return carries next_in = ir_next (every arm) *)

Definition RIr {A} (res : ares A) : Prop :=
  match res with
  | ARet rc w => rc = Z_NEED_DICT -> ic_next_in (w_c w) = ir_next (w_r w)
  | _ => True
  end.

Lemma RIr_bind : forall {A B} (m : AM A) (f : A -> AM B) w,
  RIr (m w) -> (forall a w', RIr (f a w')) -> RIr (abind m f w).
Proof. intros A B m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w') | exact Hm | exact Hm]. Qed.

Lemma RIr_bind_run : forall {A B} (m : AM A) (f : A -> AM B) w a w',
  m w = ARun a w' -> RIr (f a w') -> RIr (abind m f w).
Proof. intros A B m f w a w' E H. unfold abind. rewrite E. exact H. Qed.

Ltac ri_ret :=
  intros HQ;
  first [ exfalso; compute in HQ; discriminate HQ
        | reflexivity
        | unfold RESTORE, wset_c, wset_s, wset_r; cbv zeta;
          cbn [w_s w_c w_r ic_next_in icset_total_in icset_avail_in icset_next_in icset_avail_out icset_next_out
               icset_adler icset_data_type icset_msg icset_total_out ir_next];
          reflexivity ].

Create HintDb ri discriminated.

Ltac ri_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- forall a w, _ => intros ? ?
  | |- RIr (ARun _ _) => exact I
  | |- RIr (ALeave _) => exact I
  | |- RIr (ARet _ _) => unfold RIr; ri_ret
  | |- RIr (abind (gs _) _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind (gr _) _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind (gc _) _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind aget _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind (BITS _) _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind HOLD _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind (us _) _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind (uc _) _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind (ur _) _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind (amodify _) _ _) => eapply RIr_bind_run; [reflexivity|]
  | |- RIr (abind _ _ _) => apply RIr_bind; [|]
  | |- RIr ((if ?b then _ else _) _) => destruct b
  | |- RIr (if ?b then _ else _) => destruct b
  | |- RIr (match match_copy ?wn ?st with _ => _ end) => destruct (match_copy wn st) as [[[? ?] ?] ?]
  | |- RIr ((match inflate_table ?a ?b ?c ?d ?e ?f ?g ?h with _ => _ end) _) => destruct (inflate_table a b c d e f g h)
  | |- RIr (match inflate_table ?a ?b ?c ?d ?e ?f ?g ?h with _ => _ end) => destruct (inflate_table a b c d e f g h)
  | |- RIr ((match ?x with _ => _ end) _) => destruct x
  | |- RIr (match ?x with _ => _ end) => destruct x
  | |- RIr (amodify _ _) => exact I
  | |- RIr _ =>
      first [ solve [eauto 3 with ri nocore]
            | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                            set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                            PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
  end.
Ltac ri := repeat ri_step.

Lemma NEEDBITS_k_ri : forall k n w, RIr (NEEDBITS_k k n w).
Proof. induction k as [|k IH]; intros n w; cbn [NEEDBITS_k]; ri. Qed.
Lemma NEEDBITS_ri : forall n w, RIr (NEEDBITS n w).
Proof. intros n w. unfold NEEDBITS. apply NEEDBITS_k_ri. Qed.
#[local] Hint Resolve NEEDBITS_ri : ri.

Lemma DECODE_k_ri : forall k p index need w, RIr (DECODE_k k p index need w).
Proof. induction k as [|k IH]; intros p index need w; cbn [DECODE_k]; ri. Qed.
Lemma DECODE1_ri : forall p n w, RIr (DECODE1 p n w).
Proof. intros p n w. unfold DECODE1. apply DECODE_k_ri. Qed.
Lemma DECODE2_ri : forall p l w, RIr (DECODE2 p l w).
Proof. intros p l w. unfold DECODE2. apply DECODE_k_ri. Qed.
#[local] Hint Resolve DECODE1_ri DECODE2_ri : ri.

Lemma lens_repeat_ri : forall copy len w, RIr (lens_repeat copy len w).
Proof. intros copy len w. unfold lens_repeat, us. exact I. Qed.
#[local] Hint Resolve lens_repeat_ri : ri.

Lemma arm_DONE_ri : forall w, RIr (arm_DONE w).
Proof. intros w. unfold arm_DONE. ri. Qed.
#[local] Hint Resolve arm_DONE_ri : ri.
Lemma arm_LENGTH_ri : forall w, RIr (arm_LENGTH w).
Proof. intros w. unfold arm_LENGTH. ri. Qed.
#[local] Hint Resolve arm_LENGTH_ri : ri.
Lemma arm_BAD_ri : forall w, RIr (arm_BAD w).
Proof. intros w. unfold arm_BAD. ri. Qed.
#[local] Hint Resolve arm_BAD_ri : ri.
Lemma arm_LIT_ri : forall w, RIr (arm_LIT w).
Proof. intros w. unfold arm_LIT. ri. Qed.
#[local] Hint Resolve arm_LIT_ri : ri.
Lemma arm_MATCH_ri : forall iv w, RIr (arm_MATCH iv w).
Proof. intros iv w. unfold arm_MATCH. ri. Qed.
#[local] Hint Resolve arm_MATCH_ri : ri.
Lemma arm_DISTEXT_ri : forall iv w, RIr (arm_DISTEXT iv w).
Proof. intros iv w. unfold arm_DISTEXT. ri. Qed.
#[local] Hint Resolve arm_DISTEXT_ri : ri.
Lemma arm_DIST_ri : forall iv w, RIr (arm_DIST iv w).
Proof. intros iv w. unfold arm_DIST. ri. Qed.
#[local] Hint Resolve arm_DIST_ri : ri.
Lemma arm_LENEXT_ri : forall iv w, RIr (arm_LENEXT iv w).
Proof. intros iv w. unfold arm_LENEXT. ri. Qed.
#[local] Hint Resolve arm_LENEXT_ri : ri.
Lemma arm_LEN_ri : forall iv w, RIr (arm_LEN iv w).
Proof. intros iv w. unfold arm_LEN. ri. Qed.
#[local] Hint Resolve arm_LEN_ri : ri.
Lemma arm_LEN__ri : forall iv w, RIr (arm_LEN_ iv w).
Proof. intros iv w. unfold arm_LEN_. ri. Qed.
#[local] Hint Resolve arm_LEN__ri : ri.
Lemma codelens_body_ri : forall w, RIr (codelens_body w).
Proof. intros w. unfold codelens_body. ri. Qed.
#[local] Hint Resolve codelens_body_ri : ri.
Lemma codelens_while_ri : forall k w, RIr (codelens_while k w).
Proof. induction k as [|k IH]; intros w; cbn [codelens_while]; ri. Qed.
#[local] Hint Resolve codelens_while_ri : ri.
Lemma arm_CODELENS_ri : forall iv flush w, RIr (arm_CODELENS iv flush w).
Proof. intros iv flush w. unfold arm_CODELENS. ri. Qed.
#[local] Hint Resolve arm_CODELENS_ri : ri.
Lemma lenlens_while1_ri : forall k w, RIr (lenlens_while1 k w).
Proof. induction k as [|k IH]; intros w; cbn [lenlens_while1]; ri. Qed.
#[local] Hint Resolve lenlens_while1_ri : ri.
Lemma lenlens_while2_ri : forall k w, RIr (lenlens_while2 k w).
Proof. induction k as [|k IH]; intros w; cbn [lenlens_while2]; ri. Qed.
#[local] Hint Resolve lenlens_while2_ri : ri.
Lemma arm_LENLENS_ri : forall iv flush w, RIr (arm_LENLENS iv flush w).
Proof. intros iv flush w. unfold arm_LENLENS. ri. Qed.
#[local] Hint Resolve arm_LENLENS_ri : ri.
Lemma arm_TABLE_ri : forall iv flush w, RIr (arm_TABLE iv flush w).
Proof. intros iv flush w. unfold arm_TABLE. ri. Qed.
#[local] Hint Resolve arm_TABLE_ri : ri.
Lemma arm_COPY_ri : forall w, RIr (arm_COPY w).
Proof. intros w. unfold arm_COPY. ri. Qed.
#[local] Hint Resolve arm_COPY_ri : ri.
Lemma arm_COPY__ri : forall w, RIr (arm_COPY_ w).
Proof. intros w. unfold arm_COPY_. ri. Qed.
#[local] Hint Resolve arm_COPY__ri : ri.
Lemma arm_STORED_ri : forall iv flush w, RIr (arm_STORED iv flush w).
Proof. intros iv flush w. unfold arm_STORED. ri. Qed.
#[local] Hint Resolve arm_STORED_ri : ri.
Lemma arm_TYPEDO_ri : forall iv flush w, RIr (arm_TYPEDO iv flush w).
Proof. intros iv flush w. unfold arm_TYPEDO. ri. Qed.
#[local] Hint Resolve arm_TYPEDO_ri : ri.
Lemma arm_TYPE_ri : forall iv flush w, RIr (arm_TYPE iv flush w).
Proof. intros iv flush w. unfold arm_TYPE. ri. Qed.
#[local] Hint Resolve arm_TYPE_ri : ri.
Lemma arm_DICT_ri : forall iv flush w, RIr (arm_DICT iv flush w).
Proof. intros iv flush w. unfold arm_DICT. ri. Qed.
#[local] Hint Resolve arm_DICT_ri : ri.
Lemma arm_DICTID_ri : forall iv flush w, RIr (arm_DICTID iv flush w).
Proof. intros iv flush w. unfold arm_DICTID. ri. Qed.
#[local] Hint Resolve arm_DICTID_ri : ri.
Lemma arm_HCRC_ri : forall w, RIr (arm_HCRC w).
Proof. intros w. unfold arm_HCRC. ri. Qed.
#[local] Hint Resolve arm_HCRC_ri : ri.
Lemma name_like_ri : forall fl w, RIr (name_like fl w).
Proof. intros fl w. unfold name_like. ri. Qed.
#[local] Hint Resolve name_like_ri : ri.
Lemma arm_COMMENT_ri : forall w, RIr (arm_COMMENT w).
Proof. intros w. unfold arm_COMMENT. ri. Qed.
#[local] Hint Resolve arm_COMMENT_ri : ri.
Lemma arm_NAME_ri : forall w, RIr (arm_NAME w).
Proof. intros w. unfold arm_NAME. ri. Qed.
#[local] Hint Resolve arm_NAME_ri : ri.
Lemma arm_EXTRA_ri : forall w, RIr (arm_EXTRA w).
Proof. intros w. unfold arm_EXTRA. ri. Qed.
#[local] Hint Resolve arm_EXTRA_ri : ri.
Lemma arm_EXLEN_ri : forall w, RIr (arm_EXLEN w).
Proof. intros w. unfold arm_EXLEN. ri. Qed.
#[local] Hint Resolve arm_EXLEN_ri : ri.
Lemma arm_OS_ri : forall w, RIr (arm_OS w).
Proof. intros w. unfold arm_OS. ri. Qed.
#[local] Hint Resolve arm_OS_ri : ri.
Lemma arm_TIME_ri : forall w, RIr (arm_TIME w).
Proof. intros w. unfold arm_TIME. ri. Qed.
#[local] Hint Resolve arm_TIME_ri : ri.
Lemma arm_FLAGS_ri : forall w, RIr (arm_FLAGS w).
Proof. intros w. unfold arm_FLAGS. ri. Qed.
#[local] Hint Resolve arm_FLAGS_ri : ri.
Lemma arm_HEAD_ri : forall iv w, RIr (arm_HEAD iv w).
Proof. intros iv w. unfold arm_HEAD. ri. Qed.
#[local] Hint Resolve arm_HEAD_ri : ri.
Lemma arm_CHECK_ri : forall w, RIr (arm_CHECK w).
Proof. intros w. unfold arm_CHECK. ri. Qed.
#[local] Hint Resolve arm_CHECK_ri : ri.
Lemma arm_MEM_ri : forall w, RIr (arm_MEM w).
Proof. intros w. unfold arm_MEM. ri. Qed.
#[local] Hint Resolve arm_MEM_ri : ri.
Lemma arm_SYNC_ri : forall w, RIr (arm_SYNC w).
Proof. intros w. unfold arm_SYNC. ri. Qed.
#[local] Hint Resolve arm_SYNC_ri : ri.

(** The hints for the arms fit by name only: without this, [eauto] unfolds the arms to compare them. *)
#[local] Hint Constants Opaque : ri.

Section LoopRI.
  Variable flush : Z.

  Lemma dispatch_ri : forall w, RIr (dispatch ivar_ref flush w).
  Proof. intros w. unfold dispatch. ri. Qed.

  Theorem inf_loop_ri : forall w,
    match fst (inf_loop ivar_ref flush w) with
    | SRet rc => rc = Z_NEED_DICT -> ic_next_in (w_c (snd (inf_loop ivar_ref flush w))) = ir_next (w_r (snd (inf_loop ivar_ref flush w)))
    | SLeave => True
    end.
  Proof.
    intros w. unfold inf_loop.
    apply (iterZ_ind2 (fun _ : iw => True)
             (fun b : istop * iw => match fst b with
                                    | SRet rc => rc = Z_NEED_DICT -> ic_next_in (w_c (snd b)) = ir_next (w_r (snd b))
                                    | SLeave => True end));
      [| intros a _; exact I | exact I].
    intros a _. pose proof (dispatch_ri a) as D.
    destruct (dispatch ivar_ref flush a) as [u w'|w'|rc w']; cbn [fst snd]; [exact I | exact I | exact D].
  Qed.
End LoopRI.

(** * 2. The leave exits report next_in = ir_next of the restored registers *)

Lemma lv_pre_next_in : forall s c r, ic_next_in (snd (lv_pre s c r)) = ic_next_in c.
Proof.
  intros. unfold lv_pre. cbv zeta.
  lazymatch goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst snd]; reflexivity.
Qed.

Lemma lv_fin_consumed : forall flush s c r, zr_consumed (snd (lv_fin flush s c r)) = ic_next_in c.
Proof. intros. rewrite lv_fin_pre. cbn [snd zret_of_icall zr_consumed]. apply lv_pre_next_in. Qed.

Lemma lv_mem_consumed : forall s c r, zr_consumed (snd (lv_mem s c r)) = ic_next_in c.
Proof. intros. unfold lv_mem. cbn [snd zret_of_icall zr_consumed]. apply lv_pre_next_in. Qed.

Lemma c_rest_next_in : forall c r, ic_next_in (c_rest c r) = ir_next r.
Proof. intros. reflexivity. Qed.

(** * 3. The consumed count at every return code *)

Section CallC.
  Variable flush : Z.

  Definition IPOSTC (zc : ZCall) (p : inflate_state * ZRet) : Prop :=
    0 <= zr_consumed (snd p) <= zlength (zc_input zc).

  Theorem inflate_m_consumed : forall s zc ch p,
    INV s -> ZC zc -> ipure (inflate_m ivar_ref hooks_pure s zc flush) ch = Some p -> IPOSTC zc p.
  Proof.
    intros s zc ch p HI Hz E. pose proof Hz as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
    unfold ipure in E. rewrite (inflate_m_W0 hooks_pure) in E by (apply INV_check; exact HI).
    destruct (Z.eq_dec (is_mode s) MEM) as [EM|NM].
    - rewrite (inf_loop_MEM flush (W0 s zc)) in E; cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      unfold sret in E. cbn [fst] in E. injection E; intros <-. unfold IPOSTC.
      cbn [snd zret_of_icall zr_consumed W0 w_c icall_of_zcall ic_next_in]. lia.
    - destruct (WINV_entry' s zc HI Hz) as [HW HP].
      assert (HB : BK (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc)).
      { unfold BK, caseA. cbn [W0 w_s w_c w_r icall_of_zcall ic_outbuf ic_total_out ir_out]. unfold arr_make. rewrite arr_len_init.
        split; [reflexivity|]. unfold s_entry.
        assert (NS : is_mode s <> SYNC) by (intros ES; destruct HI as (_ & _ & HM); rewrite ES in HM; exact HM).
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|ET]; sacc; [split; [discriminate|]; split; [discriminate|] | split; [exact NM|]; split; [exact NS|]]; left; split; reflexivity. }
      pose proof (inf_loop_bk flush (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc) HW HB HP) as L.
      pose proof (inf_loop_fi _ _ _ flush (W0 s zc) (FI_W0 s zc)) as LF.
      pose proof (inf_loop_ri flush (W0 s zc)) as LR.
      destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop [s' c' r']]. destruct L as (HW' & HB' & HR'). cbn [fst snd] in LF, LR.
      unfold WINV in HW'. cbn [w_s w_c w_r] in HW'. destruct HW' as (_ & HREG & _).
      pose proof HREG as (RN & RH & RNH & _).
      destruct stop as [|rc].
      + destruct LF as (LF1 & LF2 & LF3 & LF4). cbn [w_c w_r] in LF1, LF2, LF3, LF4.
        rewrite (inf_leave_eq hooks_pure) in E. unfold sbind in E.
        destruct (lv_cond flush (s_rest s' r') (c_rest c' r') r').
        * rewrite updatewindow_pure in E. cbn [mbind fst snd] in E.
          destruct (uw_pure (s_rest s' r') _ _ _ ch) as [s2|].
          -- unfold sret in E. cbn [fst] in E. injection E; intros <-. unfold IPOSTC.
             rewrite lv_fin_consumed, c_rest_next_in. rewrite LF3 in RNH. lia.
          -- unfold sret in E. cbn [fst] in E. injection E; intros <-. unfold IPOSTC.
             rewrite lv_mem_consumed, c_rest_next_in. rewrite LF3 in RNH. lia.
        * unfold sret in E. cbn [mbind fst snd] in E. injection E; intros <-. unfold IPOSTC.
          rewrite lv_fin_consumed, c_rest_next_in. rewrite LF3 in RNH. lia.
      + unfold sret in E. cbn [fst] in E. injection E; intros <-. destruct HR' as [ERC _].
        destruct LF as ((LF2 & LF3 & _) & _). cbn [w_c w_r] in LF2, LF3.
        cbn [w_c w_r] in LR. specialize (LR ERC).
        unfold IPOSTC. cbn [snd zret_of_icall zr_consumed w_s w_c w_r]. rewrite LR. rewrite LF3 in RNH. lia.
  Qed.
End CallC.

(** * 4. The API instance's form (the premises of ZLoopFactsC.ic_inflate_factsC) *)

Lemma ic_inflate_consumedC : forall inp (x : istream) aout ok,
  INV (iz_s x) -> bytes_ok inp -> zlength inp < 2 ^ 32 -> 0 <= aout < 2 ^ 32 ->
  let '(_, consumed, _, _) := zic_inflate inp x aout ok in 0 <= consumed <= zlength inp.
Proof.
  intros inp x aout ok HI Hb Hl Ha. unfold zic_inflate.
  set (zc := mkZCall inp aout (iz_z x)).
  assert (Hz : ZC zc) by (unfold ZC, zc; cbn [zc_avail_out zc_input]; repeat split; try lia; exact Hb).
  pose proof (inflate_p_pure (wans ok) (iz_s x) zc Z_NO_FLUSH (INV_check _ HI)) as EP.
  destruct (inflate_p (wans ok) (iz_s x) zc Z_NO_FLUSH) as [[s' zr] asked] eqn:EIP. cbn [fst] in EP.
  pose proof (inflate_m_consumed Z_NO_FLUSH (iz_s x) zc (wans ok) (s', zr) HI Hz EP) as C.
  unfold IPOSTC in C. cbn [snd] in C. exact C.
Qed.

(** The same through the API record and Prelim.zlength, the vocabulary of HCONS (RtU2J: `ic_inflate za ...` with
    za := the_zapiC = ZApiInstC.zinstC, made transparent there; `cbv delta [the_zapiC]` as in its u2_INV). *)
Lemma ic_inflate_consumed_za : forall inp (x : istream) aout ok,
  INV (iz_s x) -> bytes_ok inp -> Prelim.zlength inp < 2 ^ 32 -> 0 <= aout < 2 ^ 32 ->
  let '(_, consumed, _, _) := ZApiC.ic_inflate zinstC inp x aout ok in 0 <= consumed <= Prelim.zlength inp.
Proof.
  intros inp x aout ok HI Hb Hl Ha. change (@Prelim.zlength) with (@ZIface.zlength) in *.
  cbn [ZApiC.ic_inflate zinstC]. exact (ic_inflate_consumedC inp x aout ok HI Hb Hl Ha).
Qed.
