(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZB3Null — R2's B3-NULL: the window malloc answers NULL (       ,           ; pc-inflate        split of B3)

    Over R2/ZRun's [zi_step] / [zi_run] and GzI/IRealS's [inflate_den]; nothing from Z1's proof.
    - [zi_step_den] (N1): a call from a handle with no window, whose run asks for one
      ([snd (inflate_p ivar_ref None ..) = Some n]), answered NULL: Z_MEM_ERROR, mode MEM, still no window, the same
      block; and it consumes and writes exactly what the same call with ANY granted window [(pw, jw)] consumes and
      writes (the loop is the same run; the two leaves touch only the totals, the check and data_type).
    - [zi_step_mem] / [zi_run_mem] (N2): from mode MEM with no window, every call with [izc_ok] returns Z_MEM_ERROR,
      consumes nothing, writes nothing, and leaves mode MEM, no window, the same block ([arm_MEM] = areturn).
    - [zi_run_den]: the two together, a session whose first call is the denied one: codes all Z_MEM_ERROR, the output
      and the unread input are the granted call's.
    - [zi_step_alloc_irrel]: at every other call the allocator's answer does not matter.
    - The proofs never expand inflate's loop: [inflate_p_unf] / [inflate_den_unf] state both calls folded over the
      shared start [w0_of]. (Expanding both and destructing the loop made the kernel's Qed check run past 240 s.)
    NEW; every theorem is closed under the global context (Print Assumptions,       removed). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Import ListNotations.
Local Open Scope Z_scope.

(** The two leaves change only the call's totals, adler and data_type: what was consumed and written is RESTORE's. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma leave_tail_io0 : forall f s c r,
  zr_consumed (snd (leave_tail f s c r)) = ic_next_in c /\
  zr_output (snd (leave_tail f s c r)) = arr_slice (ic_outbuf c) 0 (ic_next_out c).
Proof.
  intros f s c r. unfold leave_tail. cbv zeta.
  match goal with |- context [if negb (Z.land ?a 4 =? 0) && ?b then _ else _] =>
    destruct (negb (Z.land a 4 =? 0) && b) end; split; reflexivity.
Qed.

Lemma leave_tail_io : forall f s c r s' z, leave_tail f s c r = (s', z) ->
  zr_consumed z = ic_next_in c /\ zr_output z = arr_slice (ic_outbuf c) 0 (ic_next_out c).
Proof. intros f s c r s' z E. pose proof (leave_tail_io0 f s c r) as H. rewrite E in H. exact H. Qed.

Lemma lv_preI_io : forall w,
  ic_next_in (snd (lv_preI w)) = ic_next_in (w_c (RESTORE w)) /\
  ic_outbuf (snd (lv_preI w)) = ic_outbuf (w_c (RESTORE w)) /\
  ic_next_out (snd (lv_preI w)) = ic_next_out (w_c (RESTORE w)).
Proof.
  intros w. unfold lv_preI. cbv zeta.
  match goal with |- context [if negb (Z.land ?a 4 =? 0) && ?b then _ else _] =>
    destruct (negb (Z.land a 4 =? 0) && b) end; repeat split; reflexivity.
Qed.

(** At mode MEM the dispatch returns Z_MEM_ERROR at once, so the loop stops there with nothing touched. *)
Lemma dispatch_mem : forall iv f w, is_mode (w_s w) = MEM -> dispatch iv f w = ARet Z_MEM_ERROR w.
Proof. intros iv f w Hm. unfold dispatch, abind, gs. cbv beta iota zeta. rewrite Hm. reflexivity. Qed.

Lemma inf_loop_mem : forall iv f w, is_mode (w_s w) = MEM -> 0 <= ic_avail_in (w_c w) -> 0 <= ic_avail_out (w_c w) ->
  inf_loop iv f w = (SRet Z_MEM_ERROR, w).
Proof.
  intros iv f w Hm Hi Ho. unfold inf_loop. rewrite iterZ_step by lia. cbv beta.
  rewrite (dispatch_mem iv f w Hm). reflexivity.
Qed.

Lemma inflate_p_mem : forall iv ans s zc f, is_mode s = MEM -> 0 <= zc_avail_out zc ->
  inflate_p iv ans s zc f = ((s, zret_of_icall (icall_of_zcall zc) Z_MEM_ERROR), None).
Proof.
  intros iv ans s zc f Hm Ho. unfold inflate_p.
  assert (Hc : inflateStateCheck s = false) by (unfold inflateStateCheck; rewrite Hm; reflexivity).
  rewrite Hc. cbv beta iota zeta. rewrite Hm. change (MEM =? TYPE) with false. cbv beta iota.
  rewrite inf_loop_mem; [reflexivity | exact Hm | | exact Ho].
  change (0 <= zlength (zc_input zc)). unfold zlength. lia.
Qed.

Lemma izc_ok_ao : forall inb ao, izc_ok inb ao = true -> 0 <= ao.
Proof.
  intros inb ao H. unfold izc_ok in H. apply andb_prop in H as [H _]. apply andb_prop in H as [_ H].
  apply Z.leb_le in H. exact H.
Qed.

(* route (b) (         ): izc_ok's input test leaves 4 bytes of room, so the premise does too *)
Lemma izc_ok_intro : forall (inb : list Z) ao, zlength inb + 4 < rt_bud -> 0 <= ao < 2 ^ 64 -> izc_ok inb ao = true.
Proof.
  intros inb ao Hl Ha. unfold izc_ok. unfold zlength in Hl.
  apply andb_true_intro; split; [apply andb_true_intro; split|].
  - apply Z.ltb_lt. lia.
  - apply Z.leb_le. lia.
  - apply Z.ltb_lt. lia.
Qed.

Lemma zlength_skipn_le : forall (k : nat) (l : list Z), zlength (skipn k l) <= zlength l.
Proof. intros k l. unfold zlength. rewrite <- (firstn_skipn k l) at 2. rewrite length_app. lia. Qed.

(** inflate_p and inflate_den share their start ([w0_of]) and their loop; only the leave differs. Stated folded, so
    the proofs below never expand the loop. *)
Definition w0_of (s : inflate_state) (zc : ZCall) : iw :=
  let c := icall_of_zcall zc in
  let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
  let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
  let w := LOAD w in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).

Lemma inflate_p_unf : forall iv ans s zc f, inflate_p iv ans s zc f =
  if inflateStateCheck s then ((s, zret_of_icall (icall_of_zcall zc) Z_STREAM_ERROR), None)
  else let '(stop, w) := inf_loop iv f (w0_of s zc) in
       match stop with
       | SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None)
       | SLeave => inf_leave_p ans f w
       end.
Proof. reflexivity. Qed.

Lemma inflate_den_unf : forall iv s zc f, inflate_den iv s zc f =
  if inflateStateCheck s then (s, zret_of_icall (icall_of_zcall zc) Z_STREAM_ERROR)
  else let '(stop, w) := inf_loop iv f (w0_of s zc) in
       match stop with
       | SRet rc => (w_s w, zret_of_icall (w_c w) rc)
       | SLeave => let '(s', c') := lv_preI w in (iset_mode s' MEM, zret_of_icall c' Z_MEM_ERROR)
       end.
Proof. reflexivity. Qed.

(** A leave that asks for the window: granted, it is [leave_tail] on RESTORE's call and registers. *)
Lemma leave_granted : forall f w n, snd (inf_leave_p None f w) = Some n ->
  forall b g, exists s', fst (inf_leave_p (Some (b, g)) f w) = leave_tail f s' (w_c (RESTORE w)) (w_r (RESTORE w)).
Proof.
  intros f w n H b g. revert H. unfold inf_leave_p. cbv zeta.
  destruct (leave_need f (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)));
    [|intros H; cbn [snd] in H; discriminate H].
  destruct (is_window_blk (w_s (RESTORE w))); [intros H; cbn [snd] in H; discriminate H|].
  intros _. cbn [fst]. eexists. reflexivity.
Qed.

Section B3Null.
Context {ptr : Type}.

(** (N1) the denied call. *)
Theorem zi_step_den : forall (i : istate ptr) inb ao n,
  ii_w i = None -> izc_ok inb ao = true ->
  snd (inflate_p ivar_ref None (ii_x i) (izc i inb ao) Z_NO_FLUSH) = Some n ->
  forall i1 used outb rc msg, zi_step i inb ao None = (i1, used, outb, rc, msg) ->
  rc = Z_MEM_ERROR /\ ii_w i1 = None /\ is_mode (ii_x i1) = MEM /\ ii_s i1 = ii_s i /\
  (forall pw jw i2 used2 outb2 rc2 msg2, zi_step i inb ao (Some (pw, jw)) = (i2, used2, outb2, rc2, msg2) ->
     used2 = used /\ outb2 = outb).
Proof.
  intros i inb ao n Hw Hok Hn.
  (* the run: the check passes, the loop leaves, and the leave asks for the window *)
  assert (Hn' := Hn). rewrite inflate_p_unf in Hn'. revert Hn'.
  destruct (inflateStateCheck (ii_x i)) eqn:Hc; [intros H; cbn [snd] in H; discriminate H|].
  destruct (inf_loop ivar_ref Z_NO_FLUSH (w0_of (ii_x i) (izc i inb ao))) as [stop w1] eqn:El.
  destruct stop as [|rc0]; [|intros H; cbn [snd] in H; discriminate H].
  intros Hn'. cbv beta iota in Hn'. pose proof (leave_granted Z_NO_FLUSH w1 n Hn') as Hgr.
  (* the denied call *)
  intros i1 used outb rc msg E.
  unfold zi_step in E. rewrite Hok, Hw in E. cbv beta iota zeta delta [negb] in E. rewrite Hn in E.
  cbv beta iota in E. rewrite inflate_den_unf, Hc, El in E. cbv beta iota in E.
  pose proof (lv_preI_io w1) as (P1 & P2 & P3).
  destruct (lv_preI w1) as [s' c'] eqn:Ep. cbn [snd] in P1, P2, P3.
  unfold ifin in E. cbv beta iota zeta in E.
  injection E as E1 E2 E3 E4 E5. subst i1 used outb rc msg.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  (* the same call, granted *)
  intros pw jw i2 used2 outb2 rc2 msg2 E'.
  unfold zi_step in E'. rewrite Hok, Hw in E'. cbv beta iota zeta delta [negb] in E'. rewrite Hn in E'.
  cbv beta iota in E'. rewrite inflate_p_unf, Hc, El in E'. cbv beta iota in E'.
  destruct (Hgr IB_WINDOW (jorc jw)) as [s3 Eg]. rewrite Eg in E'.
  destruct (leave_tail Z_NO_FLUSH s3 (w_c (RESTORE w1)) (w_r (RESTORE w1))) as [s4 z4] eqn:Et.
  apply leave_tail_io in Et as (Q1 & Q2).
  unfold ifin in E'. cbv beta iota zeta in E'.
  injection E' as E1 E2 E3 E4 E5. subst i2 used2 outb2 rc2 msg2.
  rewrite Q1, Q2. cbn [zret_of_icall zr_consumed zr_output]. rewrite P1, P2, P3. split; reflexivity.
Qed.

(** The allocator's answer matters only at a call from a handle with no window whose run asks for one. *)
Lemma zi_step_alloc_irrel : forall (i : istate ptr) inb ao a a',
  (ii_w i <> None \/ snd (inflate_p ivar_ref None (ii_x i) (izc i inb ao) Z_NO_FLUSH) = None) ->
  zi_step i inb ao a = zi_step i inb ao a'.
Proof.
  intros i inb ao a a' H. unfold zi_step. cbv zeta.
  destruct (negb (izc_ok inb ao)); [reflexivity|].
  destruct (ii_w i) as [w|]; [reflexivity|].
  destruct H as [H|H]; [congruence|]. rewrite H. reflexivity.
Qed.

(** (N2) after the denial: one call. *)
Lemma zi_step_mem : forall (i : istate ptr) inb ao a,
  ii_w i = None -> is_mode (ii_x i) = MEM -> izc_ok inb ao = true ->
  exists i1 msg, zi_step i inb ao a = (i1, 0, [], Z_MEM_ERROR, msg) /\
    ii_w i1 = None /\ is_mode (ii_x i1) = MEM /\ ii_s i1 = ii_s i.
Proof.
  intros i inb ao a Hw Hm Hok.
  pose proof (izc_ok_ao inb ao Hok) as Ho.
  unfold zi_step. rewrite Hok, Hw. cbv beta iota zeta delta [negb].
  rewrite (inflate_p_mem ivar_ref None (ii_x i) (izc i inb ao) Z_NO_FLUSH Hm Ho).
  cbn [snd fst].
  exists (mkIState (ii_x i) (zr_strm (zret_of_icall (icall_of_zcall (izc i inb ao)) Z_MEM_ERROR)) (ii_s i) None),
    (imsg (zs_msg (zr_strm (zret_of_icall (icall_of_zcall (izc i inb ao)) Z_MEM_ERROR)))).
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hm|reflexivity].
Qed.

(** (N2) after the denial: any session. *)
Theorem zi_run_mem : forall ops (i : istate ptr) u,
  ii_w i = None -> is_mode (ii_x i) = MEM ->
  zlength (u ++ zi_fed ops) + 4 < rt_bud ->
  Forall (fun o => 0 <= zop_ao o < 2 ^ 64) ops ->
  exists i', zi_run i u ops = (i', u ++ zi_fed ops, repeat Z_MEM_ERROR (length ops), []) /\
    ii_w i' = None /\ is_mode (ii_x i') = MEM /\ ii_s i' = ii_s i.
Proof.
  induction ops as [|o ops IH]; intros i u Hw Hm Hl Hops.
  - exists i. cbn [zi_run zi_fed map concat length repeat]. rewrite app_nil_r.
    split; [reflexivity|]. split; [exact Hw|]. split; [exact Hm|reflexivity].
  - inversion Hops as [|o0 ops0 Ho Hops']; subst o0 ops0.
    change (zi_fed (o :: ops)) with (zop_extra o ++ zi_fed ops) in *.
    rewrite app_assoc in *.
    assert (Hok : izc_ok (u ++ zop_extra o) (zop_ao o) = true).
    { apply izc_ok_intro; [|exact Ho].
      unfold zlength in *. rewrite length_app with (l := u ++ zop_extra o) in Hl. lia. }
    destruct (zi_step_mem i (u ++ zop_extra o) (zop_ao o) (zop_alloc o) Hw Hm Hok) as (i1 & msg & E & Hw1 & Hm1 & Hs1).
    cbn [zi_run]. rewrite E. cbv beta iota.
    replace (skipn (Z.to_nat 0) (u ++ zop_extra o)) with (u ++ zop_extra o) by reflexivity.
    destruct (IH i1 (u ++ zop_extra o) Hw1 Hm1 Hl Hops') as (i' & E' & Hw' & Hm' & Hs').
    rewrite E'. exists i'. cbn [length repeat app].
    split; [reflexivity|]. split; [exact Hw'|]. split; [exact Hm'|congruence].
Qed.

(** (N1) then (N2): a session whose first call is the denied one. *)
Theorem zi_run_den : forall (i : istate ptr) u o ops n,
  ii_w i = None -> zop_alloc o = None ->
  zlength (u ++ zi_fed (o :: ops)) + 4 < rt_bud -> Forall (fun o => 0 <= zop_ao o < 2 ^ 64) (o :: ops) ->
  snd (inflate_p ivar_ref None (ii_x i) (izc i (u ++ zop_extra o) (zop_ao o)) Z_NO_FLUSH) = Some n ->
  forall i' u' codes outs, zi_run i u (o :: ops) = (i', u', codes, outs) ->
  codes = repeat Z_MEM_ERROR (S (length ops)) /\ ii_w i' = None /\ is_mode (ii_x i') = MEM /\ ii_s i' = ii_s i /\
  (forall pw jw i2 used2 outb2 rc2 msg2,
     zi_step i (u ++ zop_extra o) (zop_ao o) (Some (pw, jw)) = (i2, used2, outb2, rc2, msg2) ->
     outs = outb2 /\ u' = skipn (Z.to_nat used2) (u ++ zop_extra o) ++ zi_fed ops).
Proof.
  intros i u o ops n Hw Ha Hl Hops Hn i' u' codes outs E.
  inversion Hops as [|o0 ops0 Ho Hops']; subst o0 ops0.
  change (zi_fed (o :: ops)) with (zop_extra o ++ zi_fed ops) in Hl. rewrite app_assoc in Hl.
  assert (Hok : izc_ok (u ++ zop_extra o) (zop_ao o) = true).
  { apply izc_ok_intro; [|exact Ho].
    unfold zlength in *. rewrite length_app with (l := u ++ zop_extra o) in Hl. lia. }
  cbn [zi_run] in E. rewrite Ha in E.
  destruct (zi_step i (u ++ zop_extra o) (zop_ao o) None) as [[[[i1 used] outb] rc] msg] eqn:E1.
  cbv beta iota in E.
  destruct (zi_step_den i (u ++ zop_extra o) (zop_ao o) n Hw Hok Hn i1 used outb rc msg E1)
    as (Hrc & Hw1 & Hm1 & Hs1 & Hgr).
  assert (Hl1 : zlength (skipn (Z.to_nat used) (u ++ zop_extra o) ++ zi_fed ops) + 4 < rt_bud).
  { pose proof (zlength_skipn_le (Z.to_nat used) (u ++ zop_extra o)) as Hk.
    unfold zlength in *. rewrite !length_app in *. lia. }
  destruct (zi_run_mem ops i1 (skipn (Z.to_nat used) (u ++ zop_extra o)) Hw1 Hm1 Hl1 Hops')
    as (i3 & E3 & Hw3 & Hm3 & Hs3).
  rewrite E3 in E. cbv beta iota in E. injection E as <- <- <- <-.
  split; [subst rc; reflexivity|]. split; [exact Hw3|]. split; [exact Hm3|]. split; [congruence|].
  intros pw jw i2 used2 outb2 rc2 msg2 E2.
  destruct (Hgr pw jw i2 used2 outb2 rc2 msg2 E2) as [-> ->]. rewrite app_nil_r. split; reflexivity.
Qed.

End B3Null.

End RtBudS.
