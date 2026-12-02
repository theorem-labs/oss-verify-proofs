(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst ZInflF RefZApi ZApiOk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* one layer of the arm and leave monads, unfolded regardless of cbn's refolding heuristic *)
Ltac amstep :=
  cbv beta iota zeta delta [abind aret aleave areturn gs gc gr us uc ur amodify aux set_mode go_bad set_msg set_adler_check
    NEEDBITS NEEDBITS_k PULLBYTE HOLD BITS DROPBITS INITBITS wset_s wset_c wset_r w_s w_c w_r
    ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
    irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret
    iv_aux iv_flush_exits ivar_ref sret sbind mbind fst snd RESTORE
    is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
    is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
    is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
    iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
    iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
    iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
    iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits
    ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
    icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
    icset_adler icset_data_type icset_msg].

(* every closed if-test, evaluated (a test on a symbolic value stays) *)
Ltac fold_ifs :=
  repeat match goal with
  | |- context [if ?c then _ else _] =>
      lazymatch c with true => fail | false => fail | _ => idtac end;
      (* never normalize a test on a symbolic value: vm_compute would expand every branch of its stuck matches *)
      tryif (match c with context [?x] => is_var x end) then fail else idtac;
      let v := eval vm_compute in c in
      lazymatch v with
      | true => change c with true
      | false => change c with false
      end
  end; cbv beta iota.

(* every closed Z comparison anywhere in the goal, evaluated; then the boolean connectives over them *)
Ltac closed_b t := tryif (match t with context [?x] => is_var x end) then fail else idtac.
Ltac fold_one t := closed_b t; let v := eval vm_compute in t in
  lazymatch v with true => change t with true | false => change t with false end.
Ltac fold_bools :=
  repeat match goal with
  | |- context [Z.eqb ?x ?y] => fold_one (Z.eqb x y)
  | |- context [Z.ltb ?x ?y] => fold_one (Z.ltb x y)
  | |- context [Z.leb ?x ?y] => fold_one (Z.leb x y)
  end; cbv beta iota delta [andb orb negb].

Ltac amrun := repeat progress (amstep; fold_bools; fold_ifs).

(* the HEAD arm on two input bytes and an empty bit buffer *)
Lemma sp_head : forall w, is_mode (w_s w) = HEAD -> is_wrap (w_s w) = 5 -> is_wbits (w_s w) = 15 ->
  ir_have (w_r w) = 2 -> ir_bits (w_r w) = 0 -> ir_hold (w_r w) = 0 ->
  exists w1, dispatch ivar_ref 0 w = ARun tt w1
    /\ ir_have (w_r w1) = 0 /\ ir_out (w_r w1) = ir_out (w_r w) /\ ir_left (w_r w1) = ir_left (w_r w)
    /\ ir_ret (w_r w1) = ir_ret (w_r w) /\ ir_in (w_r w1) = ir_in (w_r w)
    /\ is_wsize (w_s w1) = is_wsize (w_s w) /\ is_last (w_s w1) = is_last (w_s w) /\ is_wrap (w_s w1) = 5
    /\ is_reqwrap (w_s w1) = is_reqwrap (w_s w)
    /\ (is_mode (w_s w1) = BAD
        \/ ((is_mode (w_s w1) = TYPE \/ is_mode (w_s w1) = DICTID) /\ is_flags (w_s w1) = 0 /\ ir_bits (w_r w1) = 0)).
Proof.
  intros [s c r] M W WB HV BT HD. cbn [w_s w_r] in *.
  destruct r as [nx hv pt lf hd bt rin rout rret]. cbn [ir_have ir_bits ir_hold] in HV, BT, HD. subst hv bt hd.
  destruct s. cbn in M, W, WB. subst.
  unfold dispatch, arm_HEAD. amrun.
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end; amrun).
  all: eexists; split; [reflexivity|].
  all: cbn; repeat split; try reflexivity.
  all: first [left; reflexivity | right; split; [first [left; reflexivity | right; reflexivity] | split; reflexivity]].
Qed.

(* TYPE with no input left: TYPEDO's NEEDBITS 3 leaves at once *)
Lemma sp_type : forall w, is_mode (w_s w) = TYPE -> is_last (w_s w) = 0 -> ir_have (w_r w) = 0 -> ir_bits (w_r w) = 0 ->
  dispatch ivar_ref 0 w = ALeave w.
Proof.
  intros [s c r] M L HV BT. cbn [w_s w_r] in *.
  destruct r as [nx hv pt lf hd bt rin rout rret]. cbn [ir_have ir_bits] in HV, BT. subst hv bt.
  destruct s. cbn in M, L. subst.
  unfold dispatch, arm_TYPE, arm_TYPEDO. amrun. reflexivity.
Qed.

(* DICTID with no input left: NEEDBITS 32 leaves at once *)
Lemma sp_dictid : forall w, is_mode (w_s w) = DICTID -> ir_have (w_r w) = 0 -> ir_bits (w_r w) = 0 ->
  dispatch ivar_ref 0 w = ALeave w.
Proof.
  intros [s c r] M HV BT. cbn [w_s w_r] in *.
  destruct r as [nx hv pt lf hd bt rin rout rret]. cbn [ir_have ir_bits] in HV, BT. subst hv bt.
  destruct s. cbn in M. subst.
  unfold dispatch, arm_DICTID. amrun. reflexivity.
Qed.

(* BAD: rc Z_DATA_ERROR and leave *)
Lemma sp_bad : forall w, is_mode (w_s w) = BAD -> dispatch ivar_ref 0 w = ALeave (wset_r w (irset_ret (w_r w) Z_DATA_ERROR)).
Proof.
  intros [s c r] M. cbn [w_s w_r] in *. destruct s. cbn in M. subst.
  unfold dispatch, arm_BAD. amrun. reflexivity.
Qed.

(* inf_leave with no output, no window and 2 bytes consumed: the rc is the arms' rc; flags / mode / bits pass *)
Lemma sp_leave : forall w chs, ir_out (w_r w) = ir_left (w_r w) -> is_wsize (w_s w) = 0 -> is_wrap (w_s w) = 5 ->
  ir_in (w_r w) = 2 -> ir_have (w_r w) = 0 ->
  exists s' zr, inf_leave dhooks 0 w chs = MRet ((s', zr), chs) /\ zr_rc zr = ir_ret (w_r w)
    /\ is_flags s' = is_flags (w_s w) /\ is_mode s' = is_mode (w_s w) /\ is_bits s' = ir_bits (w_r w)
    /\ is_reqwrap s' = is_reqwrap (w_s w).
Proof.
  intros [s c r] chs HO HW HR HI HV. cbn [w_s w_r] in *.
  destruct r as [nx hv pt lf hd bt rin rout rret]. cbn [ir_out ir_left ir_in ir_have] in HO, HI, HV. subst rout rin hv.
  destruct s. cbn in HW, HR. subst. destruct c.
  unfold inf_leave. amstep. rewrite ?Z.sub_diag. amrun.
  do 2 eexists. split; [reflexivity|]. cbn. repeat split; reflexivity.
Qed.

Lemma sp_is0 : inflateStateCheck is0 = false /\ (is_mode is0 =? TYPE) = false.
Proof. split; vm_compute; reflexivity. Qed.

(* the arm loop of the first call, over an abstract work state (so the kernel never evaluates the arms on zi_init's
   concrete state while checking the casts): HEAD, then BAD / TYPE / DICTID, then the leave *)
Lemma sp_loop : forall W, is_mode (w_s W) = HEAD -> is_wrap (w_s W) = 5 -> is_wbits (w_s W) = 15 ->
  ir_have (w_r W) = 2 -> ir_bits (w_r W) = 0 -> ir_hold (w_r W) = 0 -> is_last (w_s W) = 0 -> is_wsize (w_s W) = 0 ->
  ir_in (w_r W) = 2 -> ir_out (w_r W) = ir_left (w_r W) ->
  1 < 64 * (ic_avail_in (w_c W) + ic_avail_out (w_c W) + 64) ->
  exists Wf, inf_loop ivar_ref 0 W = (SLeave, Wf)
    /\ ir_out (w_r Wf) = ir_left (w_r Wf) /\ is_wsize (w_s Wf) = 0 /\ is_wrap (w_s Wf) = 5
    /\ ir_in (w_r Wf) = 2 /\ ir_have (w_r Wf) = 0 /\ is_reqwrap (w_s Wf) = is_reqwrap (w_s W)
    /\ (ir_ret (w_r Wf) = Z_DATA_ERROR
        \/ ((is_mode (w_s Wf) = TYPE \/ is_mode (w_s Wf) = DICTID) /\ is_flags (w_s Wf) = 0 /\ ir_bits (w_r Wf) = 0)).
Proof.
  intros W0 M0 R0 B0 H0 T0 D0 L0 S0 I0 O0 FUEL.
  destruct (sp_head W0 M0 R0 B0 H0 T0 D0) as (W1 & E1 & H1 & O1 & L1 & K1 & I1 & S1 & L1' & R1 & Q1 & MD1).
  unfold inf_loop. rewrite iterZ_step by lia. cbv beta. rewrite E1. cbv iota.
  rewrite iterZ_step by lia. cbv beta.
  destruct MD1 as [MB | ([MT1 | MD1] & F1 & T1)].
  - rewrite (sp_bad W1 MB). cbv iota. eexists. split; [reflexivity|].
    cbn [wset_r w_r w_s irset_ret ir_out ir_left ir_in ir_have ir_ret].
    split; [rewrite O1, L1; exact O0|]. split; [rewrite S1; exact S0|]. split; [exact R1|].
    split; [rewrite I1; exact I0|]. split; [exact H1|]. split; [exact Q1| left; reflexivity].
  - rewrite (sp_type W1 MT1 ltac:(rewrite L1'; exact L0) H1 T1). cbv iota. eexists. split; [reflexivity|].
    split; [rewrite O1, L1; exact O0|]. split; [rewrite S1; exact S0|]. split; [exact R1|].
    split; [rewrite I1; exact I0|]. split; [exact H1|]. split; [exact Q1|].
    right; split; [left; exact MT1| split; [exact F1| exact T1]].
  - rewrite (sp_dictid W1 MD1 H1 T1). cbv iota. eexists. split; [reflexivity|].
    split; [rewrite O1, L1; exact O0|]. split; [rewrite S1; exact S0|]. split; [exact R1|].
    split; [rewrite I1; exact I0|]. split; [exact H1|]. split; [exact Q1|].
    right; split; [right; exact MD1| split; [exact F1| exact T1]].
Qed.

(* inflate_m over an abstract state and call (the kernel never meets zi_init's concrete state in a cast) *)
Lemma sp_m : forall s zc chs,
  inflateStateCheck s = false -> is_mode s = HEAD -> is_wrap s = 5 -> is_wbits s = 15 -> is_hold s = 0 -> is_bits s = 0 ->
  is_last s = 0 -> is_wsize s = 0 -> zlength (zc_input zc) = 2 -> 0 <= zc_avail_out zc ->
  exists s' zr, inflate_m ivar_ref dhooks s zc 0 chs = MRet ((s', zr), chs) /\ is_reqwrap s' = is_reqwrap s
    /\ (zr_rc zr = Z_OK -> is_flags s' = 0 /\ (is_mode s' = TYPE \/ is_mode s' = DICTID) /\ is_bits s' = 0).
Proof.
  intros s zc chs CK M R WB HD BT L S ZL AO.
  assert (MT : (is_mode s =? TYPE) = false) by (rewrite M; reflexivity).
  unfold inflate_m. rewrite CK, MT. cbv beta iota zeta.
  match goal with |- context [inf_loop ivar_ref 0 ?WW] => set (W := WW) end.
  assert (WS : w_s W = s) by reflexivity.
  assert (WC : w_c W = icall_of_zcall zc) by reflexivity.
  assert (WR : w_r W = mkIR 0 (zlength (zc_input zc)) 0 (zc_avail_out zc) (is_hold s) (is_bits s)
                            (zlength (zc_input zc)) (zc_avail_out zc) Z_OK) by reflexivity.
  clearbody W.
  destruct (sp_loop W ltac:(rewrite WS; exact M) ltac:(rewrite WS; exact R) ltac:(rewrite WS; exact WB)
              ltac:(rewrite WR; exact ZL) ltac:(rewrite WR; exact BT) ltac:(rewrite WR; exact HD)
              ltac:(rewrite WS; exact L) ltac:(rewrite WS; exact S) ltac:(rewrite WR; exact ZL) ltac:(rewrite WR; reflexivity)
              ltac:(rewrite WC; cbn [icall_of_zcall ic_avail_in ic_avail_out]; rewrite ZL; lia))
    as (Wf & EL & OF & SF & RF & IF & HF & QF & CS).
  rewrite EL. cbv beta iota zeta.
  destruct (sp_leave Wf chs OF SF RF IF HF) as (s' & zr & ELV & RC & FL & MDs & BTs & QS).
  rewrite ELV. exists s', zr. split; [reflexivity|]. split; [rewrite QS, QF, WS; reflexivity|].
  intros ROK. rewrite ROK in RC.
  destruct CS as [CB | (MS & FS & TS)]; [rewrite CB in RC; discriminate RC|].
  rewrite FL, MDs, BTs. exact (conj FS (conj MS TS)).
Qed.

(* the first call over an abstract API stream (again so that no kernel cast meets zi_init's concrete state: a cast on
   the concrete call makes the kernel explore every branch of the arm code) *)
Lemma sp_first_call : forall c x ulen ok x' ai' ao' bs,
  inflateStateCheck (iz_s x) = false -> is_mode (iz_s x) = HEAD -> is_wrap (iz_s x) = 5 -> is_wbits (iz_s x) = 15 ->
  is_hold (iz_s x) = 0 -> is_bits (iz_s x) = 0 -> is_last (iz_s x) = 0 -> is_wsize (iz_s x) = 0 ->
  zs_total_in (iz_z x) = 0 -> 2 <= zlength c -> 0 <= ulen ->
  zi_inflateF c x 2 ulen ok Z_NO_FLUSH = (x', ai', ao', bs, Z_OK) ->
  is_flags (iz_s x') = 0 /\ (is_mode (iz_s x') = TYPE \/ is_mode (iz_s x') = DICTID) /\ is_bits (iz_s x') = 0
  /\ is_reqwrap (iz_s x') = is_reqwrap (iz_s x).
Proof.
  intros c x ulen ok x' ai' ao' bs CK M R WB HD BT L S T0 Hl Hu E.
  unfold zi_inflateF in E. cbv zeta in E. unfold inflate_p in E. change Z_NO_FLUSH with 0 in E.
  destruct (sp_m (iz_s x) (zi_zcall c x 2 ulen) [wans ok] CK M R WB HD BT L S
              ltac:(unfold zi_zcall; cbn [zc_input]; rewrite T0; apply zlen_first_skip; lia)
              ltac:(unfold zi_zcall; cbn [zc_avail_out]; lia))
    as (s' & zr & EM & QS & OKS).
  rewrite EM in E. cbv beta iota zeta in E.
  injection E as EX _ _ _ ERC. subst x'. cbn [iz_s].
  destruct (OKS ERC) as (FS & MS & TS).
  exact (conj FS (conj MS (conj TS QS))).
Qed.

Theorem zi_first_call_pre : forall c ulen ok x' ai' ao' bs,
  zi_inflateF c zi_init 2 ulen ok Z_NO_FLUSH = (x', ai', ao', bs, Z_OK) ->
  2 <= zlength c -> 0 <= ulen < 2^32 ->
  is_flags (iz_s x') = 0 /\ is_mode (iz_s x') <> DICT /\ is_mode (iz_s x') <> MEM /\ is_bits (iz_s x') < 40
  /\ is_reqwrap (iz_s x') = 5.
Proof.
  intros c ulen ok x' ai' ao' bs E Hl Hu.
  destruct (sp_first_call c zi_init ulen ok x' ai' ao' bs ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
              ltac:(vm_compute; reflexivity) Hl (proj1 Hu) E) as (FS & MS & TS & QS).
  assert (Q0 : is_reqwrap (iz_s zi_init) = 5) by (vm_compute; reflexivity).
  rewrite FS, TS, QS, Q0.
  split; [reflexivity|]. split; [destruct MS as [-> | ->]; unfold TYPE, DICTID, DICT; lia|].
  split; [destruct MS as [-> | ->]; unfold TYPE, DICTID, MEM; lia|]. split; [lia| reflexivity].
Qed.
