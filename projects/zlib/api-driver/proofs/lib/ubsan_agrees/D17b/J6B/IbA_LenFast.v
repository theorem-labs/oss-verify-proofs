(*            (E24b, LEN's fast path, the arm): one back_step at LEN with have >= 6 and left >= 258, from LEN's entry
   (pcb_arm LEN) to the dispatch, over        's IBMEM / IBFIX / IBVARS: LEN's stores (IbA_LenFast2), inflate_fast
   by IfBkSpec's contract at infback.c's fixed tables on the filled state and the unread input (IbA_LenFast3), the
   reload (IbA_LenFast2), IBMEM after (IbA_LenFast4), the model (IbA_LenFast1, IbFastShift).  lf_facts lists what
   the loop invariant must give LEN here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IfSpec6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require If6_run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IfwLayout. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IfwSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IfBkRun. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IfBkSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IbFastShift. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbRomL6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbA_LenFast1 IbA_LenFast2 IbA_LenFast3 IbA_LenFast4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** ** The model: what inflate_fast_bk leaves of the state, and the modes it can set *)
Lemma inflate_fast_bk_keep : forall s c r,
  w_r (inflate_fast_bk (mkW s c r)) = r
  /\ is_last (w_s (inflate_fast_bk (mkW s c r))) = is_last s /\ is_wsize (w_s (inflate_fast_bk (mkW s c r))) = is_wsize s
  /\ is_whave (w_s (inflate_fast_bk (mkW s c r))) = is_whave s /\ is_wnext (w_s (inflate_fast_bk (mkW s c r))) = is_wnext s
  /\ is_window (w_s (inflate_fast_bk (mkW s c r))) = is_window s
  /\ is_lencode (w_s (inflate_fast_bk (mkW s c r))) = is_lencode s
  /\ is_distcode (w_s (inflate_fast_bk (mkW s c r))) = is_distcode s
  /\ is_lenbits (w_s (inflate_fast_bk (mkW s c r))) = is_lenbits s
  /\ is_distbits (w_s (inflate_fast_bk (mkW s c r))) = is_distbits s
  /\ is_codes (w_s (inflate_fast_bk (mkW s c r))) = is_codes s /\ is_lens (w_s (inflate_fast_bk (mkW s c r))) = is_lens s
  /\ is_work (w_s (inflate_fast_bk (mkW s c r))) = is_work s /\ is_sane (w_s (inflate_fast_bk (mkW s c r))) = is_sane s
  /\ ic_input (w_c (inflate_fast_bk (mkW s c r))) = ic_input c.
Proof. intros s c r. rewrite inflate_fast_bk_eq. destruct (ff_loop_bk s c r) as [f [[md [g|]]|]]; repeat split; reflexivity. Qed.

Local Ltac mode_fin :=
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  let H := fresh "H" in intros H;
  first [ discriminate H | injection H as _ <- _; first [left; reflexivity | right; reflexivity] ].

Lemma dodist_bk_mode : forall k x s here f f' md g, dodist_bk k x s here f = FBreak f' md g -> md = TYPE \/ md = BAD.
Proof.
  induction k as [|k IH]; intros x s here f f' md g H; [discriminate H|].
  rewrite dodist_bk_S in H. revert H. unfold dd_step, dd_len, dd_far. cbv beta zeta.
  destruct (negb (Z.land (code_op here) 16 =? 0)); [|destruct (Z.land (code_op here) 64 =? 0); [apply IH|]];
    mode_fin.
Qed.
Lemma dolen_bk_mode : forall k x s here f f' md g, dolen_bk k x s here f = FBreak f' md g -> md = TYPE \/ md = BAD.
Proof.
  induction k as [|k IH]; intros x s here f f' md g H; [discriminate H|].
  rewrite dolen_bk_S in H. revert H. unfold dl_step. cbv beta zeta.
  destruct (code_op here =? 0); [mode_fin|].
  destruct (negb (Z.land (code_op here) 16 =? 0)); [unfold dl_len; cbv beta zeta; apply dodist_bk_mode|].
  destruct (Z.land (code_op here) 64 =? 0); [apply IH | mode_fin].
Qed.
Lemma inflate_fast_bk_mode : forall s c r,
  is_mode (w_s (inflate_fast_bk (mkW s c r))) = is_mode s \/ is_mode (w_s (inflate_fast_bk (mkW s c r))) = TYPE
  \/ is_mode (w_s (inflate_fast_bk (mkW s c r))) = BAD.
Proof.
  intros s c r. rewrite inflate_fast_bk_eq.
  assert (HL : forall f md g, ff_loop_bk s c r = (f, Some (md, g)) -> md = TYPE \/ md = BAD).
  { unfold ff_loop_bk. apply (iterZ_res_inv (fun res => forall f md g, res = (f, Some (md, g)) -> md = TYPE \/ md = BAD)).
    - intros a f md g E. discriminate E.
    - intros a b E f md g Eb. subst b.
      destruct (fast_trip_bk _ s a) as [f'|f' md' g'] eqn:Ef.
      + destruct (_ && _); discriminate E.
      + injection E as <- <- <-. unfold fast_trip_bk in Ef. cbv zeta in Ef. exact (dolen_bk_mode _ _ _ _ _ _ _ _ Ef). }
  destruct (ff_loop_bk s c r) as [f [[md [g|]]|]] eqn:EL; cbv beta iota zeta delta [If6_run.ff_post];
    cbn [w_s is_mode iset_mode iset_bits iset_hold].
  - right. exact (HL _ _ _ eq_refl).
  - right. exact (HL _ _ _ eq_refl).
  - left. reflexivity.
Qed.

Lemma lf_msg_addr : forall m, m = MSG_NULL \/ fast_msg m -> msg6_addr m = ib_msg_addr m.
Proof. intros m H. unfold fast_msg in H. destruct H as [E|[E|[E|E]]]; subst m; reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* zlib 1.4 (                 , STATEMENT EDIT of lf_s_whave_b): back_fast no longer updates whave before
   inflate_fast (the lead's lf_s of p7; the 1.4 code has no whave store on this path), so lf_s keeps whave either way *)
Lemma lf_s_whave_a : forall w, is_wsize (w_s w) <= is_whave (w_s w) -> is_whave (lf_s w) = is_whave (w_s w).
Proof. intros w _. reflexivity. Qed.
Lemma lf_s_whave_b : forall w, is_whave (w_s w) < is_wsize (w_s w) -> is_whave (lf_s w) = is_whave (w_s w).
Proof. intros w _. reflexivity. Qed.

(* a cell through stores elsewhere, or the last store's own *)
Local Ltac cw :=
  first [ assumption
        | apply cell_write_same; [lia | lia]
        | apply cell_write_other; [cw | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                  | rewrite length_Z_to_le_bytes; lia] ].
(* agree_out through stores inside F *)
Local Ltac aw :=
  first [ apply agree_out_refl
        | apply agree_out_wbytes; [aw | lia | rewrite length_Z_to_le_bytes; lia
                                  | intros ?x ?Hx; rewrite length_Z_to_le_bytes in Hx; cbn [in_franges lf_F]; lia] ].

Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Notation FR := (bc_sp v - IB_FRAME).

  (** what the loop invariant must give LEN's fast path *)
  Record lf_facts (b : ibst) : Prop := LFF {
    lf_in_len : arr_len (ic_input (w_c (b_w b))) = ir_next (w_r (b_w b)) + ir_have (w_r (b_w b));
    lf_next : 0 <= ir_next (w_r (b_w b));
    lf_in_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
              0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256;
    lf_win_len : arr_len (is_window (w_s (b_w b))) = bc_WN v;
    lf_win_b : forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256;
    lf_put : 0 <= ir_put (w_r (b_w b));
    lf_put_left : ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b));
    lf_wsize : is_wsize (w_s (b_w b)) <= bc_WN v;
    lf_hold : 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b));
    lf_bits : 0 <= ir_bits (w_r (b_w b)) < 64;
    lf_whave : 0 <= is_whave (w_s (b_w b)) < 2 ^ 31;
    lf_wnext : 0 <= is_wnext (w_s (b_w b)) < 2 ^ 31;
    lf_lb : 0 <= is_lenbits (w_s (b_w b)) <= 15 /\ 0 <= is_distbits (w_s (b_w b)) <= 15;
    lf_sane : 0 <= is_sane (w_s (b_w b)) < 2 ^ 31;
    lf_lc : match is_lencode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lf_dc : match is_distcode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lf_msg : ic_msg (w_c (b_w b)) = MSG_NULL;
    lf_ffok : ff_ok_bk (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) = true }.

  (** ** LEN's stores, either way whave goes *)
  Lemma lf_pre_any : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) -> lf_facts b ->
    exists R1 M1, msteps s6u_segs (mkst R (zw (pcb_arm LEN)) M s6u_rom) (mkst R1 (zw AddrU.f_inflate_fast) M1 s6u_rom)
      (* zlib 1.4 (                 , STATEMENT EDIT, as IbA_LenFast2.lf_pre_a / _b on the 1.4 code): strm is loaded
         once, into s2 (x18); 1.3.1 kept it in s0 (x8) *)
      /\ getr R1 1 = zw lf_A /\ getr R1 10 = zw (bc_ZP v) /\ getr R1 18 = zw (bc_ZP v)
      /\ getr R1 11 = zw (is_wsize (w_s (b_w b)))
      /\ (forall q, reg_in q [1; 18; 10; 11; 12; 13; 14]%bv = false -> getr R1 q = getr R q)
      /\ agree_out (lf_F v) M M1 /\ (forall x : word, M x <> None -> M1 x <> None)
      /\ cell s6u_segs M1 (bc_ZP v) 8 (I0 + ir_next (w_r (b_w b)))
      /\ cell s6u_segs M1 (bc_ZP v + 8) 4 (ir_have (w_r (b_w b)))
      /\ cell s6u_segs M1 (bc_ZP v + 24) 8 (bc_W v + ir_put (w_r (b_w b)))
      /\ cell s6u_segs M1 (bc_ZP v + 32) 4 (ir_left (w_r (b_w b)))
      /\ cell s6u_segs M1 (bc_S v + 96) 8 (ir_hold (w_r (b_w b)))
      /\ cell s6u_segs M1 (bc_S v + 104) 4 (ir_bits (w_r (b_w b)))
      /\ cell s6u_segs M1 (bc_S v + 76) 4 (is_whave (lf_s (b_w b))) /\ 0 <= is_whave (lf_s (b_w b)) < 2 ^ 31.
  Proof.
    intros b I0 R M HM HF HV Hmd Hhv Hlf LF.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_d_ZS v C) as DZS. pose proof (bx_d_fZ v C) as DfZ. pose proof (bx_d_fS v C) as DfS.
    unfold IB_FRAME in *.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ Mws Mwh _ _ _ Mnx Mrng _ _ _ _ Mfr MmF MmZ MmS _ _ _].
    destruct Mfr as (_ & _ & _ & _ & F72 & _). destruct Mrng as (Mrng0 & Mrng1).
    destruct HF as (F2 & F26 & F21 & F9 & F3 & F4). destruct HV as (V8 & V24 & V10 & V27 & V19).
    destruct LF.
    assert (Hhv31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    assert (Hnx : 0 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    unfold IB_FRAME in Mnx, F72.
    destruct (Z_lt_le_dec (is_whave (w_s (b_w b))) (is_wsize (w_s (b_w b)))) as [Hlt|Hge].
    - destruct (lf_pre_b M R (bc_sp v - 256) (ir_have (w_r (b_w b))) (ir_left (w_r (b_w b)))
                  (bc_W v + ir_put (w_r (b_w b))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (bc_S v)
                  (I0 + ir_next (w_r (b_w b))) (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b))) (bc_ZP v)
                  F2 V10 V19 V27 V8 V24 F26 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hlt ltac:(lia) ltac:(lia) ltac:(lia)
                  Mnx Mws Mwh F72 MmZ MmS)
        as (R1 & Hms & R1a & R1b & R1c & R1d & R1f).
      exists R1. eexists. split; [exact Hms|].
      split; [exact R1a|]. split; [exact R1b|]. split; [exact R1c|]. split; [exact R1d|]. split; [exact R1f|].
      split; [unfold lf_mem1; aw|].
      split; [intros x Hx; unfold lf_mem1; repeat apply wbytes_grows; exact Hx|].
      rewrite (lf_s_whave_b (b_w b) Hlt). unfold lf_mem1.
      split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. lia.
    - destruct (lf_pre_a M R (bc_sp v - 256) (ir_have (w_r (b_w b))) (ir_left (w_r (b_w b)))
                  (bc_W v + ir_put (w_r (b_w b))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (bc_S v)
                  (I0 + ir_next (w_r (b_w b))) (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b))) (bc_ZP v)
                  F2 V10 V19 V27 V8 V24 F26 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hge ltac:(lia) ltac:(lia)
                  Mnx Mws Mwh F72 MmZ MmS)
        as (R1 & Hms & R1a & R1b & R1c & R1d & R1f).
      exists R1. eexists. split; [exact Hms|].
      split; [exact R1a|]. split; [exact R1b|]. split; [exact R1c|]. split; [exact R1d|]. split; [exact R1f|].
      split; [unfold lf_mem1; aw|].
      split; [intros x Hx; unfold lf_mem1; repeat apply wbytes_grows; exact Hx|].
      rewrite (lf_s_whave_a (b_w b) Hge). unfold lf_mem1.
      split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. lia.
  Qed.

  Lemma lf_kept : forall k, In k [3; 4; 8; 9; 18; 22; 19]%bv -> In k if_kept.
  Proof.
    intros k Hk. cbn [In] in Hk. repeat (destruct Hk as [E|Hk]; [subst k; unfold if_kept; cbn [In];
                                         repeat (first [left; reflexivity | right]) |]). contradiction.
  Qed.

  (** ** From inflate_fast's return to the dispatch, over the call's result X *)
  Lemma lf_post_part : forall (b : ibst) (I0 : Z) (R2 : bvmap 5 word) (M M1 M2 : word -> option byte) (u : isu) (X : iw),
    IBMEM v b I0 M -> lf_facts b -> is_mode (w_s (b_w b)) = LEN ->
    0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63 ->
    ir_have (w_r (b_w b)) < 2 ^ 31 ->
    back_fast (b_w b) = lf_back (lf_unshift (lf_c (b_w b)) X) ->
    ic_avail_in (w_c X) = ir_have (w_r (b_w b)) - ic_next_in (w_c X) ->
    ic_avail_out (w_c X) = ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) - ic_next_out (w_c X) ->
    ic_next_out (w_c X) <= is_wsize (w_s (b_w b)) ->
    0 <= ic_next_in (w_c X) <= ir_have (w_r (b_w b)) -> 0 <= ic_next_out (w_c X) <= bc_WN v ->
    is_mode (w_s X) = LEN \/ is_mode (w_s X) = TYPE \/ is_mode (w_s X) = BAD ->
    ic_msg (w_c X) = MSG_NULL \/ fast_msg (ic_msg (w_c X)) ->
    is_lens (w_s X) = is_lens (w_s (b_w b)) -> is_work (w_s X) = is_work (w_s (b_w b)) ->
    is_codes (w_s X) = is_codes (w_s (b_w b)) -> is_wnext (w_s X) = is_wnext (w_s (b_w b)) ->
    is_sane (w_s X) = is_sane (w_s (b_w b)) ->
    0 <= is_hold (w_s X) < 2 ^ is_bits (w_s X) -> 0 <= is_bits (w_s X) < 8 ->
    agree_out (lf_F v) M M1 -> (forall x : word, M x <> None -> M1 x <> None) ->
    agree_out (FFall (bc_sp v - IB_FRAME - 160) (bc_W v) (bc_WN v) (bc_ZP v) (bc_S v)) M1 M2 ->
    (forall x : word, M1 x <> None -> M2 x <> None) ->
    cells s6u_segs M2 (bc_W v) 1 1 (bc_WN v) (arr_get (ic_outbuf (w_c X))) ->
    cell s6u_segs M2 (bc_ZP v) 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) ->
    cell s6u_segs M2 (bc_ZP v + 8) 4 (ic_avail_in (w_c X)) ->
    cell s6u_segs M2 (bc_ZP v + 24) 8 (bc_W v + ic_next_out (w_c X)) ->
    cell s6u_segs M2 (bc_ZP v + 32) 4 (ic_avail_out (w_c X)) ->
    isl_scalars_w s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) (sfill (w_s X) u) ->
    cell s6u_segs M2 (bc_ZP v + 48) 8 (msg6_addr (ic_msg (w_c X))) ->
    IBFIX v R2 -> getr R2 18 = zw (bc_ZP v) ->   (*                    strm in s2 (x18) at 1.4 *)
    exists R3 M3, msteps s6u_segs (mkst R2 (zw lf_A) M2 s6u_rom) (mkst R3 (zw pcb_disp) M3 s6u_rom)
      /\ ib_mframe v M M3 /\ IBMEM v (bset_w b (back_fast (b_w b))) I0 M3 /\ IBFIX v R3
      /\ IBVARS v (back_fast (b_w b)) R3 /\ getr R3 11 = zw (is_mode (w_s (back_fast (b_w b)))).
  Proof.
    intros b I0 R2 M M1 M2 u X HM LF Hmd Hnx63 Hhv31 EB Ehv' Elf' Hout' Pnin Pnout Amode Amsg El Ew Ec Ewn Es Ph Pb
      HA1 HG1 PA PG Pout Q0 Q8 Q24 Q32 Pisl Pmsg HF2 R2_8.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmF _ _ _ _ _].
    (* back to the dispatch *)
    pose proof HF2 as (R2_2 & R2_26 & R2_21 & R2_9 & R2_3 & R2_4).
    pose proof (islw_hold s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) as Qh.
    pose proof (islw_bits s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) as Qb.
    pose proof (islw_mode s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) as Qmd.
    cbn [sfill is_hold is_bits is_mode] in Qh, Qb, Qmd.
    assert (Hh8 : 2 ^ is_bits (w_s X) <= 2 ^ 8) by (clear - Pb; apply Z.pow_le_mono_r; lia).
    assert (Hmd31 : 0 <= is_mode (w_s X) < 2 ^ 31)
      by (clear - Amode; destruct Amode as [E|[E|E]]; rewrite E; unfold LEN, TYPE, BAD; lia).
    pose proof (bx_d_fS v C) as DfS. unfold IB_FRAME in DfS, R2_2 |- *.
    assert (Hnxp : 0 <= I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X) < 2 ^ 63) by (clear - Pnin Hnx63; lia).
    assert (Bfr : 0 < bc_sp v - 256 < 2 ^ 63) by (clear - Csp1 Csp2; unfold IB_FRAME in Csp1; lia).
    assert (Bzp : 0 < bc_ZP v < 2 ^ 63) by (clear - CZ1 CZ2; lia).
    assert (Bs : 0 < bc_S v < 2 ^ 63) by (clear - CS1 CS2; lia).
    assert (Bhv : 0 <= ic_avail_in (w_c X) < 2 ^ 31) by (clear - Ehv' Pnin Hhv31; lia).
    assert (Bput : 0 <= bc_W v + ic_next_out (w_c X) < 2 ^ 63) by (clear - Pnout CW1 CW2; lia).
    assert (Blf : 0 <= ic_avail_out (w_c X) < 2 ^ 31) by (clear - Elf' Hout' Lpl Lws CW3 Pnout; lia).
    assert (Bh : 0 <= is_hold (w_s X) < 2 ^ 64) by (clear - Ph Hh8; lia).
    assert (Bb : 0 <= is_bits (w_s X) < 64) by (clear - Pb; lia).
    assert (Bds : bc_S v + 108 <= bc_sp v - 256 + 144 \/ bc_sp v - 256 + 152 <= bc_S v + 8) by (clear - DfS Csp1; lia).
    assert (Bmf : forall x : word, bc_sp v - 256 <= bv_unsigned x < bc_sp v - 256 + 256 -> M2 x <> None)
      by (intros x Hx; apply PG, HG1, MmF; unfold IB_FRAME; lia).
    destruct (lf_post M2 R2 (bc_sp v - 256) (bc_ZP v) (bc_S v)
                (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) (ic_avail_in (w_c X))
                (bc_W v + ic_next_out (w_c X)) (ic_avail_out (w_c X)) (is_hold (w_s X)) (is_bits (w_s X))
                (is_mode (w_s X)) R2_2 R2_8 R2_26 Bfr Bzp Bs Hnxp Bhv Bput Blf Bh Bb Hmd31 Bds Q0 Q8 Q24 Q32 Qh Qb Qmd
                Bmf)
      as (R3 & Hms3 & R3_8 & R3_24 & R3_10 & R3_27 & R3_19 & R3_11 & R3f).
    exists R3, (wbytes M2 (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)))).
    split; [exact Hms3|].
    rewrite EB.
    (* the writes: LEN's stores, inflate_fast's zones, next in the frame *)
    pose proof (bx_d_fZ v C) as DfZ. pose proof (bx_d_fW v C) as DfW. unfold IB_FRAME in DfZ, DfW, Csp1.
    assert (HA23 : agree_out [(bc_sp v - 256 + 144, 8)] M2
                     (wbytes M2 (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X))))).
    { apply agree_out_wbytes; [apply agree_out_refl | clear - Bfr; lia | rewrite length_Z_to_le_bytes; clear - Bfr; lia|].
      intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. lia. }
    assert (HG3 : forall x : word, M x <> None ->
                  wbytes M2 (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X))) x
                  <> None) by (intros x Hx; apply wbytes_grows, PG, HG1, Hx).
    assert (HA3 : agree_out (lfw_F v) M
                    (wbytes M2 (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X))))).
    { apply (agree_out_trans _ M M2).
      - apply (agree_out_trans _ M M1 M2).
        + eapply agree_out_weaken; [exact HA1|]. intros x Hx. cbn [in_franges lf_F lfw_F] in *. unfold IB_FRAME. lia.
        + eapply agree_out_weaken; [exact PA|]. intros x Hx. unfold FFall in Hx.
          cbn [in_franges] in Hx. cbn [in_franges lfw_F]. unfold IB_FRAME in *. lia.
      - eapply agree_out_weaken; [exact HA23|]. intros x Hx. cbn [in_franges lfw_F] in *. unfold IB_FRAME. lia. }
    (* M2's cells, in M3 *)
    assert (T3 : forall a w0 v0, cell s6u_segs M2 a w0 v0 -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                 disj_franges [(bc_sp v - 256 + 144, 8)] a (Z.of_nat w0) ->
                 cell s6u_segs (wbytes M2 (zw (bc_sp v - 256 + 144))
                                 (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)))) a w0 v0).
    { intros a w0 v0 H Ha Haw Hd. exact (cell_agree_out s6u_segs _ _ _ a w0 v0 HA23 Hd Ha Haw H). }
    assert (DjS : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n J1 J2 x Hx Hin. cbn [in_franges] in Hin. clear - J1 J2 Hx Hin DfS. lia. }
    assert (DjZ : forall a n, bc_ZP v <= a -> a + n <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n J1 J2 x Hx Hin. cbn [in_franges] in Hin. clear - J1 J2 Hx Hin DfZ. lia. }
    split.
    { split; [exact HG3|]. intros x X1 X2 X3 X4 X5. apply HA3. intros Hin. cbn [in_franges lfw_F] in Hin.
      unfold IB_FRAME in *. lia. }
    split.
    { apply (ibmem_lenfast v C b I0 M _ (lf_back (lf_unshift (lf_c (b_w b)) X)) HM HA3 HG3).
      all: cbn [lf_back lf_unshift w_s w_c w_r iset_window is_mode is_last is_wsize is_whave is_window is_lencode
                is_distcode is_lenbits is_distbits is_codes is_lens is_work is_wnext is_sane icset_input icset_next_in
                ic_input ic_next_in ic_avail_in ic_msg ic_outbuf irset_bits irset_hold irset_have irset_next irset_left
                irset_put ir_next ir_have lf_c icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      - apply T3; [exact Qmd | lia | lia | apply DjS; lia].
      - apply T3; [exact (islw_last s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia | apply DjS; lia].
      - apply T3; [exact (islw_wsize s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia | apply DjS; lia].
      - apply T3; [exact (islw_whave s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia | apply DjS; lia].
      - apply T3; [exact (islw_window s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia | apply DjS; lia].
      - eapply cells_agree_out; [exact HA23 | | lia | lia | lia | exact Pout].
        intros x Hx Hin. cbn [in_franges] in Hin. clear - Hx Hin DfW CW3. lia.
      - try change (ic_next_in (lf_c (b_w b))) with (ir_next (w_r (b_w b))).
        replace (I0 + (ic_next_in (w_c X) + ir_next (w_r (b_w b))))
          with (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) by lia.
        apply cell_write_same; clear - Bfr; unfold IB_FRAME; lia.
      - rewrite <- (lf_msg_addr _ Amsg). apply T3; [exact Pmsg | lia | lia | apply DjZ; lia].
      - intros Hm. rewrite !ib_codeptr_addr.
        split; [apply T3; [exact (islw_lencode s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia
                          | apply DjS; lia]|].
        split; [apply T3; [exact (islw_distcode s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia
                          | apply DjS; lia]|].
        split; [apply T3; [exact (islw_lenbits s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia
                          | apply DjS; lia]|].
        apply T3; [exact (islw_distbits s6u_segs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia
                  | apply DjS; lia].
      - reflexivity.
      - clear - Pnin; lia.
      - clear - Bhv; lia.
      - rewrite Ehv'. clear - Pnin; lia.
      - exact El.
      - exact Ew.
      - exact Ec.
      - exact Ewn.
      - exact Es. }
    split.
    { unfold IBFIX. unfold IB_FRAME. rewrite !R3f by reflexivity. exact HF2. }
    split.
    { unfold IBVARS. cbn [b_w bset_w lf_back lf_unshift w_s w_c w_r irset_bits irset_hold irset_have irset_next
                          irset_left irset_put ir_hold ir_bits ir_have ir_put ir_left icset_input icset_next_in
                          ic_avail_in ic_next_out ic_avail_out iset_window is_hold is_bits].
      split; [exact R3_8|]. split; [exact R3_24|]. split; [exact R3_10|]. split; [exact R3_27 | exact R3_19]. }
    cbn [b_w bset_w lf_back lf_unshift w_s iset_window is_mode]. exact R3_11.
  Qed.

  (** ** From inflate_fast's entry to the dispatch *)
  Lemma lf_call_post : forall (b : ibst) (I0 : Z) (R1 : bvmap 5 word) (M M1 : word -> option byte) (u : isu),
    IBMEM v b I0 M -> lf_facts b -> is_mode (w_s (b_w b)) = LEN ->
    ir_put (w_r (back_fast (b_w b))) <= is_wsize (w_s (b_w b)) ->
    0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63 ->
    ir_have (w_r (b_w b)) < 2 ^ 31 -> 6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) ->
    iff_pre_bk s6u_segs IB_LENFIX IB_DISTFIX ROD6_LO ROD6_HI IMG6_TOP M1 (FR - 160) (zw lf_A)
      (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) (bc_ZP v) (bc_S v)
      (I0 + ir_next (w_r (b_w b))) (bc_W v) ->
    cell s6u_segs M1 (bc_ZP v + 48) 8 (msg6_addr (ic_msg (ib_normc (lf_c (b_w b))))) ->
    agree_out (lf_F v) M M1 -> (forall x : word, M x <> None -> M1 x <> None) ->
    IBFIX v R1 -> getr R1 1 = zw lf_A -> getr R1 10 = zw (bc_ZP v) -> getr R1 18 = zw (bc_ZP v) ->
    getr R1 11 = zw (is_wsize (w_s (b_w b))) ->
    exists R3 M3, msteps s6u_segs (mkst R1 (zw AddrU.f_inflate_fast) M1 s6u_rom) (mkst R3 (zw pcb_disp) M3 s6u_rom)
      /\ ib_mframe v M M3 /\ IBMEM v (bset_w b (back_fast (b_w b))) I0 M3 /\ IBFIX v R3
      /\ IBVARS v (back_fast (b_w b)) R3 /\ getr R3 11 = zw (is_mode (w_s (back_fast (b_w b)))).
  Proof.
    intros b I0 R1 M M1 u HM LF Hmd Hout Hnx63 Hhv31 Hhv Hlf B Hmsg HA1 HG1 HF1 R1a R1b R1c R1d.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof (lf_s_proj (b_w b)) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15).
    assert (Hir : 0 <= ir_out (lf_r (b_w b)) < 2 ^ 32) by (cbn [lf_r ir_out irset_out]; rewrite P3; lia).
    assert (H2 : getr R1 2 = zw (bc_sp v - IB_FRAME - 160 + 160)).
    { rewrite (proj1 HF1). f_equal. ring. }
    assert (H11 : getr R1 11 = zw (ir_out (lf_r (b_w b)))) by (cbn [lf_r ir_out irset_out]; rewrite P3; exact R1d).
    assert (Hok : ff_ok_bk (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) = true)
      by (rewrite ff_ok_bk_sfill; exact Lok).
    destruct (inflate_fast_bk_spec_g_ok IB_LENFIX IB_DISTFIX M1 (bc_sp v - IB_FRAME - 160) (zw lf_A)
                (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) (bc_ZP v) (bc_S v)
                (I0 + ir_next (w_r (b_w b))) (bc_W v) R1 B Hmsg Hir R1a H2 R1b H11 Hok)
      as (R2 & M2 & Hms2 & R2sp & R2k & HP).
    (* the model's facts about the call *)
    pose proof (inflate_fast_bk_keep (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))
      as (K0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14).
    pose proof (inflate_fast_bk_avail_in (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ltac:(cbn [ib_normc lf_c ic_avail_in icset_next_in icset_input icset_avail_out icset_next_out
                             icset_outbuf icset_avail_in]; lia)) as Ain.
    pose proof (inflate_fast_bk_avail_out (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ltac:(cbn [ib_normc lf_c ic_avail_out icset_next_in icset_input icset_avail_out icset_next_out
                             icset_outbuf icset_avail_in]; lia)) as Aout.
    pose proof (inflate_fast_bk_mode (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))) as Amode.
    pose proof (inflate_fast_bk_msg (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))) as Amsg.
    pose proof (back_fast_normc (b_w b)) as EB.
    pose proof (inflate_fast_bk_sfill (lf_s (b_w b)) u (ib_normc (lf_c (b_w b))) (lf_r (b_w b))) as ES.
    (* both results as bound variables (generalize, not remember: remember leaves a let the kernel unfolds) *)
    revert K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13 K14 Ain Aout Amode Amsg EB ES HP.
    generalize (inflate_fast_bk (mkW (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))) as W1.
    generalize (inflate_fast_bk (mkW (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))) as X.
    intros X W1 K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13 K14 Ain Aout Amode Amsg EB ES HP. subst W1.
    unfold FPOST_w in HP. cbv zeta in HP. cbn [w_s w_c w_r] in HP.
    destruct HP as (Er & Ein & _ & Eol & Eob & Pout & Q0 & Q8 & Q24 & Q32 & Pisl & Pmsg & PA & PG & Pnin & Pnout & Ph & Pb).
    cbn [ib_normc lf_c ic_next_in ic_avail_in ic_next_out ic_avail_out ic_msg ic_input ic_outbuf icset_next_in
         icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in] in Ain, Aout, Amsg, Pnin, Pnout, Eol, Pout, Ein.
    rewrite arr_len_init in Pnin. rewrite P5, Lwl in Eol, Pout, Pnout. rewrite P1 in Amode. rewrite Lmsg in Amsg.
    assert (Ehv' : ic_avail_in (w_c X) = ir_have (w_r (b_w b)) - ic_next_in (w_c X)).
    { rewrite Ain, Z.add_0_l. apply wrap32_id. lia. }
    assert (Hout' : ic_next_out (w_c X) <= is_wsize (w_s (b_w b))).
    { rewrite EB in Hout. cbn [lf_back lf_unshift w_r w_c irset_bits irset_hold irset_have irset_next irset_left
                               irset_put ir_put ic_next_out icset_input icset_next_in] in Hout. exact Hout. }
    assert (Elf' : ic_avail_out (w_c X) = ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) - ic_next_out (w_c X)).
    { rewrite Aout. apply wrap32_id. lia. }
    clear Ain Aout.
    (* back to the dispatch *)
    assert (HF2 : IBFIX v R2).
    { unfold IBFIX. split; [rewrite R2sp; f_equal; ring|].
      rewrite !R2k by (apply lf_kept; cbn [In]; repeat (first [left; reflexivity | right])).
      exact (proj2 HF1). }
    assert (R2_8 : getr R2 18 = zw (bc_ZP v))
      by (rewrite R2k by (apply lf_kept; cbn [In]; repeat (first [left; reflexivity | right])); exact R1c).
    rewrite Z.add_0_r in Q0.
    cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in] in PA.
    rewrite P5, Lwl in PA.
    cbn [sfill is_hold is_bits] in Ph, Pb.
    assert (Pnin' : 0 <= ic_next_in (w_c X) <= ir_have (w_r (b_w b))) by (clear - Pnin Lil; lia).
    rewrite Hmd in Amode.
    destruct (lf_post_part b I0 R2 M M1 M2 u X HM LF Hmd Hnx63 Hhv31 EB Ehv' Elf' Hout' Pnin' Pnout Amode Amsg
                (eq_trans K11 P11) (eq_trans K12 P12) (eq_trans K10 P10) (eq_trans K4 P4) (eq_trans K13 P13) Ph Pb
                HA1 HG1 PA PG Pout Q0 Q8 Q24 Q32 Pisl Pmsg HF2 R2_8)
      as (R3 & M3 & Hms3 & HMF & HM3 & HF3 & HV3 & H11').
    exists R3, M3. split; [exact (msteps_trans s6u_segs _ _ _ Hms2 Hms3)|].
    split; [exact HMF|]. split; [exact HM3|]. split; [exact HF3|]. split; [exact HV3 | exact H11'].
  Qed.

  (** ** The arm *)
  Theorem len_fast_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) -> lf_facts b ->
    (* the fast path stays in the window's free room (the invariant's preservation over back_fast needs it too) *)
    ir_put (w_r (back_fast (b_w b))) <= is_wsize (w_s (b_w b)) ->
    mapped M (FR - 4096) 4096 ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw (pcb_arm LEN)) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hmd Hhv Hlf LF Hout Hstk.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    destruct (lf_pre_any b I0 R M HM HF HV Hmd Hhv Hlf LF)
      as (R1 & M1 & Hms1 & R1a & R1b & R1c & R1d & R1f & HA1 & HG1 & C0 & C8 & C24 & C32 & C80 & C88 & C64 & Hwh1).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ Mrng _ _ Mzs _ _ MmF _ _ _ _ _].
    destruct Mrng as (Mrng0 & Mrng1). destruct Mzs as (Zm & Zs).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4).
    assert (Hhv31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    assert (Hnx63 : 0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63)
      by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    destruct (lf_pre_bk v C b I0 M M1 HM Hmd ltac:(lia) Hlf Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn
                (proj1 Llb) (proj2 Llb) Lsn Llc Ldc Hstk HA1 HG1 C0 C8 C24 C32 C80 C88 C64 Hwh1) as [u B].
    pose proof (lf_s_proj (b_w b)) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15).
    (* inflate_fast *)
    assert (Hmsg : cell s6u_segs M1 (bc_ZP v + 48) 8 (msg6_addr (ic_msg (ib_normc (lf_c (b_w b)))))).
    { change (ic_msg (ib_normc (lf_c (b_w b)))) with (ic_msg (w_c (b_w b))). rewrite Lmsg in Zm |- *.
      rewrite (lf_msg_addr MSG_NULL (or_introl eq_refl)).
      eapply cell_agree_out; [exact HA1 | | lia | lia | exact Zm].
      pose proof (bx_d_ZS v C) as DZS. intros x Hx Hin. cbn [in_franges lf_F] in Hin. lia. }
    assert (HF1 : IBFIX v R1).
    { unfold IBFIX. rewrite !R1f by reflexivity. exact HF. }
    destruct (lf_call_post b I0 R1 M M1 u HM LF Hmd Hout Hnx63 Hhv31 Hhv Hlf B Hmsg HA1 HG1 HF1 R1a R1b R1c R1d)
      as (R3 & M3 & Hms3 & HMF & HM3 & HF3 & HV3 & H11').
    exists R3, M3, pcb_disp.
    split; [exact (msteps_trans s6u_segs _ _ _ Hms1 Hms3)|].
    rewrite (back_step_len_fast b Hmd Hhv Hlf). unfold ib_arm_post. cbv beta iota.
    split; [exact HMF|]. split; [reflexivity|]. split; [exists I0; exact HM3|]. split; [exact HF3|].
    split; [exact HV3 | exact H11'].
  Qed.
End Arm.
End FXG.
