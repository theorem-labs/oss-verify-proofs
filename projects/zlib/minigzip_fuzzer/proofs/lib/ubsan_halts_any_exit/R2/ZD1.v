(** * R2.ZD1 — one inflate call of the slow machine: bounds and progress (pc-inflate, 2026-11-03; R2's D)

    [slow_call]: from an SIz state and a well-formed call with room > 0, inflate_p's result has
    0 <= consumed <= |input|, |output| <= room; Z_OK means it consumed or wrote something; Z_BUF_ERROR means the
    input was empty. The leave's ret / progress facts are ZProg's (prg_leave, and the oi / rv invariants); the
    ranges are the loop invariant's (dispatch_ok's LRNGq at the leave). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms Inflate HarnessFacts InflateInv InflateInvKit InflateInvLoop InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require Import ZSem ZTrack ZS2a ZS2Defs ZS2f ZS2m ZRet ZProg.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac pj :=
  cbn [w_s w_c w_r fst snd
       ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_next_in icset_avail_in icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler
       icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret wset_r irset_in irset_out irset_ret
       zr_consumed zr_output zr_rc zret_of_icall] in *.

Local Ltac bfacts_d :=
  repeat match goal with
         | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
         | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
         end.

(** leave_tail's result, field by field *)
Lemma leave_tail_res : forall fl s c r,
  zr_consumed (snd (leave_tail fl s c r)) = ic_next_in c
  /\ zr_output (snd (leave_tail fl s c r)) = arr_slice (ic_outbuf c) 0 (ic_next_out c)
  /\ zr_rc (snd (leave_tail fl s c r))
     = (if (((wrap32 (ir_in r - ic_avail_in c) =? 0) && (wrap32 (ir_out r - ic_avail_out c) =? 0)) || (fl =? Z_FINISH))
           && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r).
Proof.
  intros fl s c r. unfold leave_tail. cbv zeta.
  match goal with |- context [if ?b then (_, _) else (_, _)] => destruct b end; cbv beta iota; pj;
    (split; [reflexivity|]); (split; reflexivity).
Qed.

(** inf_leave_p ends in leave_tail on RESTORE's call and registers, or in Z_MEM_ERROR *)
Lemma leave_p_res : forall ans fl w,
  snd (fst (inf_leave_p ans fl w)) = zret_of_icall (w_c (RESTORE w)) Z_MEM_ERROR
  \/ exists s', snd (fst (inf_leave_p ans fl w)) = snd (leave_tail fl s' (w_c (RESTORE w)) (w_r (RESTORE w))).
Proof.
  intros ans fl w. unfold inf_leave_p. cbv zeta.
  destruct (leave_need fl (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)));
    [destruct (is_window_blk (w_s (RESTORE w))) as [b|]; [| destruct ans as [[b g]|]]|]; cbv beta iota;
    first [ (right; eexists; reflexivity) | (left; reflexivity) ].
Qed.

Check 5001%nat.

Theorem slow_call : forall ans s zc, SIz s -> zcall_ok zc -> 0 < zc_avail_out zc ->
  let z := snd (fst (inflate_p ivar_slow ans s zc NF)) in
  (0 <= zr_consumed z <= zlength (zc_input zc) /\ zlength (zr_output z) <= zc_avail_out zc)
  /\ (zr_rc z = Z_OK -> 0 < zr_consumed z \/ 0 < zlength (zr_output z))
  /\ (zr_rc z = Z_BUF_ERROR -> zc_input zc = []).
Proof.
  intros ans s zc SIs ZC Hao. cbv zeta.
  destruct (SIz_chk s SIs) as (Cs & Wbs).
  pose proof (SIz_entry s zc SIs ZC) as RIs. pose proof RIs as (PI & _ & _ & _).
  pose proof PI as ((HNI & HNO) & _).
  rewrite (inflate_p_unf ivar_slow ans s zc NF Cs).
  destruct (loop_answers ivar_slow NF _ _ _ _ HNI HNO _ PI) as (m & ym & SN & Hall & Hend).
  pose proof (StepsN_Steps _ _ _ _ _ SN) as Sym.
  destruct Hend as [(yf & Ed & El) | (rc & yf & Ed & El)]; rewrite El; cbv beta iota.
  2: { (* a return: NEED_DICT / MEM / STREAM_ERROR; the bounds from the call's invariant *)
       pose proof (RETRET_dispatch ivar_slow NF ym rc yf Ed) as RC.
       pose proof (Hall ym Sym) as Pym.
       destruct (dispatch_ok ivar_slow NF _ _ _ _ HNI HNO ym Pym) as (_ & AP). rewrite Ed in AP.
       destruct AP as (LRf & _). destruct yf as [s1 c1 r1]. apply LRNGq_iff in LRf.
       destruct LRf as (_ & CI & _). unfold CINV in CI.
       destruct CI as (CIn & COut & Cn & Ca & Cna & Co & Coa & Cona & _).
       cbn [fst snd w_s w_c w_r zr_consumed zr_output zr_rc zret_of_icall].
       rewrite arr_slice_length.
       assert (NR : rc <> Z_OK /\ rc <> Z_BUF_ERROR)
         by (destruct RC as [R|[R|R]]; rewrite R; split; discriminate).
       destruct NR as (NR1 & NR2).
       split; [split; [lia | lia] | split; intros E; exfalso; [exact (NR1 E) | exact (NR2 E)]]. }
  Check 5010%nat.
  pose proof (Hall ym Sym) as Pym.
  (* the have bound at ym, for prg_leave *)
  assert (HB : 0 <= ir_have (w_r ym) < 2 ^ 32).
  { pose proof Pym as (_ & LR & _). destruct ym as [s1 c1 r1]. apply LRNGq_iff in LR.
    destruct LR as (_ & _ & RI1 & _). unfold RINV in RI1. cbn [w_r] in *.
    destruct RI1 as (Rn & Rh & Rnh & _). lia. }
  pose proof (prg_leave ym yf HB Ed) as LQf.
  (* the out and ret registers along the loop *)
  assert (O0 : OI (zc_avail_out zc) (call_start s zc)).
  { left. unfold call_start, LOAD. cbv zeta. pj. reflexivity. }
  assert (R0 : RV (call_start s zc)).
  { left. left. unfold call_start, LOAD. cbv zeta. pj. reflexivity. }
  pose proof (oi_leave _ ym yf (oi_steps _ _ _ Sym O0) Ed) as Of.
  pose proof (rv_leave ym yf (rv_steps _ _ Sym R0) Ed) as Rf.
  (* the loop invariant at the leave *)
  destruct (dispatch_ok ivar_slow NF _ _ _ _ HNI HNO ym Pym) as (_ & AP). rewrite Ed in AP.
  destruct AP as (LRf & _).
  Check 5011%nat.
  destruct yf as [s1 c1 r1]. apply LRNGq_iff in LRf.
  destruct LRf as (_ & CI & RI1 & _ & _). unfold RINV in RI1.
  destruct RI1 as (Rn & Rh & Rnh & Rp & Rl & Rpl & Rin & Rout & Rwr & _).
  unfold OI, RL, LQ in *. cbn [w_s w_c w_r] in *.
  assert (EC : w_c (RESTORE (mkW s1 c1 r1))
               = icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c1 (ir_put r1)) (ir_left r1))
                   (ir_next r1)) (ir_have r1)) by reflexivity.
  assert (ER : w_r (RESTORE (mkW s1 c1 r1)) = r1) by reflexivity.
  assert (Hin : wrap32 (ir_in r1 - ir_have r1) = ir_next r1) by (rewrite wrap32_id; lia).
  assert (Hout : wrap32 (ir_out r1 - ir_left r1) = ir_out r1 - ir_left r1) by (rewrite wrap32_id; lia).
  destruct (leave_p_res ans NF (mkW s1 c1 r1)) as [Em | (s' & Es)]; [rewrite Em | rewrite Es].
  - (* a denied window: Z_MEM_ERROR *)
    rewrite EC. pj. rewrite arr_slice_length.
    split; [split; [lia | lia] | split; intros E; exfalso; cbv in E; discriminate E].
  - destruct (leave_tail_res NF s' (w_c (RESTORE (mkW s1 c1 r1))) (w_r (RESTORE (mkW s1 c1 r1))))
      as (A1 & A2 & A3).
    rewrite A1, A2, A3. clear A1 A2 A3. rewrite EC, ER. pj. rewrite arr_slice_length, Hin, Hout.
    change (NF =? Z_FINISH) with false. rewrite orb_false_r.
    split; [split; [lia | lia]|].
    destruct (ir_next r1 =? 0) eqn:B1; destruct (ir_out r1 - ir_left r1 =? 0) eqn:B2;
      destruct (ir_ret r1 =? Z_OK) eqn:B3; cbn [andb]; bfacts_d.
    all: split; intros E.
    all: try (exfalso; cbv in E; discriminate E).
    all: try (left; lia).
    all: try (right; lia).
    all: try (exfalso; destruct Rf as [X|[X|X]]; rewrite E in X; cbv in X; discriminate X).
    all: lazymatch goal with |- _ = [] => idtac end.
    all: destruct (LQf B3) as [H0 | (H0 & HM)].
    all: try (apply length_zero_iff_nil; unfold zlength in Rnh; lia).
    all: exfalso; destruct Of as [O1 | [O1 | [O1 | O1]]]; [lia | | |];
         destruct HM as [M|[M|M]]; rewrite M in O1; cbv in O1; discriminate O1.
Qed.

Check 5002%nat.
