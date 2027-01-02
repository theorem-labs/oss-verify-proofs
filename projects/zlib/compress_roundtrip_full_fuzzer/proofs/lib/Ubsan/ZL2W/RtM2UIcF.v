(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2UIcF — UBSan twin of g-residue's RtM2IcF r3 (       ,           ): inflate_call's contract in streaming-file mode (g-residue,           ;           's piece 1 of
      RtM2DStepF,           s1 (c)).  NEW.

    RtM2ICGenDefs r1's [ic_gen_spec] at M2-file's comparison invariant [CMP := es_rel at MFile /\ fcmp] (fcmp from
    RtM2FileDefs r2), no client ranges read ([CF := []]), ebuf the one owned block written ([CO := [(eb, 65536)]]).
    inflate_call(r, moved): the step, inflate, *moved, then expect's streaming-file loop: read(efd, ebuf,
    min(k, 65536)) when the buffered bytes are used up, memcmp of the next chunk; a failed read returns 1 (RT_STOP).
    From U_inflate_call's walks (U_ic_s1w; s2f0, s2fr, s2fc, s4n, s4p, s5r, s5c) and the contracts of inflate
    (RtM2ZDefs), memcmp (RtM2Defs) and read (RtM2FileDefs).  The prefix up to inflate's return is RtM2IcW.ic_whole's
    (          , r5) where the two modes agree; the helper lemmas are RtM2IcW's, copied (RtM2IcW is not Required, so
    this file does not wait on its build). *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_settings_decode Ubsan.ZL2W.UU_rt_plan_chainA Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UDefs
  Ubsan.ZL2W.RtM2UKit Ubsan.ZL2W.RtM2UWholeKit Ubsan.ZL2W.RtM2UMemDefs Ubsan.ZL2W.RtM2URun Ubsan.ZL2W.RtM2UZDefs
  Ubsan.ZL2W.RtM2URunEnd Ubsan.ZL2W.RtM2URunInit Ubsan.ZL2W.RtM2UICGenDefs Ubsan.ZL2W.RtM2UFileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_inflate_call
  Core.ZL2W.UU_inflate_call Ubsan.ZL2W.UU_ic_s1w.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** RtM2IcW's helpers (r5,           ), copied *)
Lemma zpub_splitF : forall m S nin ain tin nout aout tout p1 p2,
  rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2) ->
  rw_cells psegs m S [C8 (wz nin); C4 (wz ain); CB 4 p1; C8 (wz tin)]
  /\ rw_cells psegs m (S + 24) [C8 (wz nout); C4 (wz aout)]
  /\ rw_cells psegs m (S + 36) [CB 4 p2; C8 (wz tout)].
Proof.
  intros m S nin ain tin nout aout tout p1 p2 H.
  assert (H' : rw_cells psegs m S ([C8 (wz nin); C4 (wz ain); CB 4 p1; C8 (wz tin)] ++ [C8 (wz nout); C4 (wz aout)]
                                    ++ [CB 4 p2; C8 (wz tout)])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H']. apply rwc_app in H'. destruct H' as [H2 H3].
  cbn [cells_size csize] in *.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]| eapply rwc_eq; [exact H3| lia]].
Qed.

Lemma zpub_joinF : forall m S nin ain tin nout aout tout p1 p2,
  rw_cells psegs m S [C8 (wz nin); C4 (wz ain); CB 4 p1; C8 (wz tin)] ->
  rw_cells psegs m (S + 24) [C8 (wz nout); C4 (wz aout)] ->
  rw_cells psegs m (S + 36) [CB 4 p2; C8 (wz tout)] ->
  rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2).
Proof.
  intros m S nin ain tin nout aout tout p1 p2 H1 H2 H3.
  exact (rwc_join _ _ _ _ _ H1 (rwc_join _ _ _ _ _ H2 H3 ltac:(cbn [cells_size csize]; lia))
           ltac:(cbn [cells_size csize]; lia)).
Qed.

Lemma c3_splitF : forall m A (a b c : word) d, rw_cells psegs m A [C8 a; C8 b; C8 c; C4 d] ->
  rw_cells psegs m A [C8 a] /\ rw_cells psegs m (A + 8) [C8 b] /\ rw_cells psegs m (A + 16) [C8 c]
  /\ rw_cells psegs m (A + 24) [C4 d].
Proof.
  intros m A a b c d H.
  assert (H' : rw_cells psegs m A ([C8 a] ++ [C8 b] ++ [C8 c] ++ [C4 d])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H']. apply rwc_app in H'. destruct H' as [H2 H'].
  apply rwc_app in H'. destruct H' as [H3 H4]. cbn [cells_size csize] in *.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]|]. split; [eapply rwc_eq; [exact H3| lia]|].
  eapply rwc_eq; [exact H4| lia].
Qed.

Lemma c3_joinF : forall m A (a b c : word) d, rw_cells psegs m A [C8 a] -> rw_cells psegs m (A + 8) [C8 b] ->
  rw_cells psegs m (A + 16) [C8 c] -> rw_cells psegs m (A + 24) [C4 d] -> rw_cells psegs m A [C8 a; C8 b; C8 c; C4 d].
Proof.
  intros m A a b c d H1 H2 H3 H4.
  exact (rwc_join _ _ _ _ _ H1 (rwc_join _ _ _ _ _ H2 (rwc_join _ _ _ _ _ H3 H4 ltac:(cbn [cells_size csize]; lia))
           ltac:(cbn [cells_size csize]; lia)) ltac:(cbn [cells_size csize]; lia)).
Qed.

(** streaming-file mode's comparison cells: exp, exp_n, exp_off (all 0), efd; then ebuf, e_have, e_off *)
Lemma esf_split : forall m R (a b c : word) (d : word),
  rw_cells psegs m (R + 264) [C8 a; C8 b; C8 c; C4 d] ->
  rw_cells psegs m (R + 264) [C8 a; C8 b] /\ rw_cells psegs m (R + 280) [C8 c] /\ rw_cells psegs m (R + 288) [C4 d].
Proof.
  intros m R a b c d H.
  assert (H' : rw_cells psegs m (R + 264) ([C8 a; C8 b] ++ [C8 c] ++ [C4 d])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H']. apply rwc_app in H'. destruct H' as [H2 H3].
  cbn [cells_size csize] in *.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]| eapply rwc_eq; [exact H3| lia]].
Qed.

Lemma esf_join : forall m R (a b c : word) (d : word),
  rw_cells psegs m (R + 264) [C8 a; C8 b] -> rw_cells psegs m (R + 280) [C8 c] -> rw_cells psegs m (R + 288) [C4 d] ->
  rw_cells psegs m (R + 264) [C8 a; C8 b; C8 c; C4 d].
Proof.
  intros m R a b c d H1 H2 H3.
  exact (rwc_join _ _ _ _ _ H1 (rwc_join _ _ _ _ _ H2 H3 ltac:(cbn [cells_size csize]; lia))
           ltac:(cbn [cells_size csize]; lia)).
Qed.

Lemma ebf_split : forall m R (a b c : word),
  rw_cells psegs m (R + 296) [C8 a; C8 b; C8 c] ->
  rw_cells psegs m (R + 296) [C8 a] /\ rw_cells psegs m (R + 304) [C8 b; C8 c].
Proof.
  intros m R a b c H.
  assert (H' : rw_cells psegs m (R + 296) ([C8 a] ++ [C8 b; C8 c])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H2]. cbn [cells_size csize] in *.
  split; [exact H1| eapply rwc_eq; [exact H2| lia]].
Qed.

Lemma ebf_join : forall m R (a b c : word),
  rw_cells psegs m (R + 296) [C8 a] -> rw_cells psegs m (R + 304) [C8 b; C8 c] ->
  rw_cells psegs m (R + 296) [C8 a; C8 b; C8 c].
Proof.
  intros m R a b c H1 H2. exact (rwc_join _ _ _ _ _ H1 H2 ltac:(cbn [cells_size csize]; lia)).
Qed.

Lemma eho_split : forall m R (b c : word),
  rw_cells psegs m (R + 304) [C8 b; C8 c] -> rw_cells psegs m (R + 304) [C8 b] /\ rw_cells psegs m (R + 312) [C8 c].
Proof.
  intros m R b c H.
  assert (H' : rw_cells psegs m (R + 304) ([C8 b] ++ [C8 c])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H2]. cbn [cells_size csize] in *.
  split; [exact H1| eapply rwc_eq; [exact H2| lia]].
Qed.

Lemma eho_join : forall m R (b c : word),
  rw_cells psegs m (R + 304) [C8 b] -> rw_cells psegs m (R + 312) [C8 c] -> rw_cells psegs m (R + 304) [C8 b; C8 c].
Proof.
  intros m R b c H1 H2. exact (rwc_join _ _ _ _ _ H1 H2 ltac:(cbn [cells_size csize]; lia)).
Qed.

Lemma istep_slotF : forall m PL pl (k : nat), plan_cellsU m PL pl -> plan_ok pl ->
  ro_cells psegs m (PL + 24 * ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl)) + 248) [C8 (wz (st_out (istep pl k)))]
  /\ ro_cells psegs m (PL + 24 * ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl)) + 256)
       [C4 (wz (st_flush (istep pl k)))]
  /\ ro_cells psegs m (PL + 40) [C4 (wz (Z.of_nat (p_ni pl)))] /\ step_ok (istep pl k) /\ (1 <= p_ni pl <= 8)%nat.
Proof.
  intros m PL pl k (_ & _ & PNI & _ & PI) (_ & NI & _ & IOK & _).
  pose proof (Z.mod_pos_bound (Z.of_nat k mod 2 ^ 64) (Z.of_nat (p_ni pl)) ltac:(lia)) as MB.
  set (ix := Z.to_nat ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl))).
  assert (IXE : Z.of_nat ix = (Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl)) by (unfold ix; rewrite Z2Nat.id; lia).
  assert (KM : (ix < 8)%nat) by lia.
  pose proof (PI _ (conj (Nat.le_0_l _) KM)) as H. unfold step_cells in H.
  unfold istep. fold ix. rewrite <- IXE.
  assert (H' : rw_cells psegs m (PL + 240 + 24 * Z.of_nat ix)
                 ([C8 (wz (st_in (nth ix (p_i pl) dflt_step)))] ++ [C8 (wz (st_out (nth ix (p_i pl) dflt_step)))]
                  ++ [C4 (wz (st_flush (nth ix (p_i pl) dflt_step)))]))
    by exact H.
  apply rwc_app in H'. destruct H' as [_ H']. apply rwc_app in H'. destruct H' as [HO HF]. cbn [cells_size csize] in *.
  split; [eapply roc_eq; [exact (proj1 HO)| lia]|]. split; [eapply roc_eq; [exact (proj1 HF)| lia]|].
  split; [exact (proj1 PNI)|]. split; [apply IOK; exact KM| exact NI].
Qed.

Lemma istep_fl6F : forall pl (k : nat), plan_ok pl -> iflush_ok pl -> 0 <= st_flush (istep pl k) <= 6.
Proof.
  intros pl k (_ & NI & _) IFL.
  pose proof (Z.mod_pos_bound (Z.of_nat k mod 2 ^ 64) (Z.of_nat (p_ni pl)) ltac:(lia)) as MB.
  set (ix := Z.to_nat ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl))).
  assert (IXE : Z.of_nat ix = (Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl)) by (unfold ix; rewrite Z2Nat.id; lia).
  unfold istep. fold ix. apply IFL. lia.
Qed.

Lemma leqb_trueF : forall a b, leqb a b = true -> a = b.
Proof. intros a b H. unfold leqb in H. destruct (list_eq_dec Z.eq_dec a b) as [E|_]; [exact E| discriminate]. Qed.

Lemma wr_at_subF : forall (m : mem) a n n', wr_at psegs m a n -> 0 <= n' <= n -> wr_at psegs m a n'.
Proof. intros m a n n' (H0 & H1 & H) Hn. split; [lia|]. split; [lia|]. intros i Hi. apply H. lia. Qed.

Lemma bytes_at_skip_takeF : forall (m : mem) A (bs : list byte) (k j : nat), bytes_at psegs m A bs ->
  (k <= length bs)%nat -> bytes_at psegs m (A + Z.of_nat k) (firstn j (skipn k bs)).
Proof.
  intros m A bs k j H Hk.
  rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Nat.min k (length bs)) with k in H by lia.
  rewrite <- (firstn_skipn j (skipn k bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Lemma bytes_at_skipF : forall (m : mem) A (bs : list byte) (k : nat), bytes_at psegs m A bs ->
  (k <= length bs)%nat -> bytes_at psegs m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk.
  rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Nat.min k (length bs)) with k in H by lia. exact H.
Qed.

Lemma Forall_firstnF : forall {A} (P : A -> Prop) k l, Forall P l -> Forall P (firstn k l).
Proof. intros A P k l H. rewrite <- (firstn_skipn k l) in H. apply Forall_app in H. exact (proj1 H). Qed.

Lemma Forall_skipnF : forall {A} (P : A -> Prop) k l, Forall P l -> Forall P (skipn k l).
Proof. intros A P k l H. rewrite <- (firstn_skipn k l) in H. apply Forall_app in H. exact (proj2 H). Qed.

Lemma rlen_skipnF : forall (l : list Z) k, 0 <= k <= rlen l -> rlen (skipn (Z.to_nat k) l) = rlen l - k.
Proof. intros l k H. unfold rlen in *. rewrite length_skipn. lia. Qed.

Lemma zbytes_skipnF : forall (l : list Z) k, zbytes (skipn k l) = skipn k (zbytes l).
Proof. intros l k. unfold zbytes. symmetry. apply skipn_map. Qed.

Lemma zbytes_firstnF : forall (l : list Z) k, zbytes (firstn k l) = firstn k (zbytes l).
Proof. intros l k. unfold zbytes. symmetry. apply firstn_map. Qed.

Lemma zbytes_lengthF : forall (l : list Z), length (zbytes l) = length l.
Proof. intros l. unfold zbytes. apply length_map. Qed.

Lemma bytes_keepsF : forall V (m m' : mem) A bs, keeps psegs V m m' -> bytes_at psegs m A bs ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> ~ outside V x) -> bytes_at psegs m' A bs.
Proof.
  intros V m m' A bs K B H. eapply bytes_at_agree; [exact B|]. intros x Hx. exact (proj1 (K x (H _ Hx))).
Qed.

Lemma ao_carry_roF : forall W A m m' B cs, agree_out W A m m' -> ro_cells psegs m B cs -> A <= B ->
  disjoint_from W B (Z.of_nat (cells_size cs)) -> ro_cells psegs m' B cs.
Proof.
  intros W A m m' B cs AO [Hwf Hb] HA D. split; [exact Hwf|]. eapply bytes_at_agree; [exact Hb|].
  rewrite (cells_bytes_length cs Hwf). intros x Hx. apply AO; [lia| eapply disjoint_outside; [exact D| exact Hx]].
Qed.

Lemma ic_ie_endF : forall rc, U_inflate_call.ic_ie rc (wz 0) = wz (Z.b2z (false || (rc =? 1))).
Proof. intros rc. unfold U_inflate_call.ic_ie. destruct (rc =? 1); reflexivity. Qed.

Ltac djicF := cbn [disjoint_from app cells_size csize zpub U_inflate_call.ic_frame]; repeat split; lia.
(** arithmetic side conditions over rlen / RT_PIECE_MAX *)
Ltac lz := unfold rlen, RT_PIECE_MAX in *; lia.
(** a segment's writes [(R + 304 | R + 312, R + 320)] or [(R + 256, R + 260); (MV, MV + 4)] lie in the run *)
Ltac fw1 := constructor; [right; constructor; cbn [fst snd]; lia| constructor].
Ltac fw2 := constructor; [right; constructor; cbn [fst snd]; lia|
                          constructor; [right; apply Exists_cons_tl; constructor; cbn [fst snd]; lia| constructor]].
Ltac hwt := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [outside] in Hx |- *; destruct Hx as (_ & ? & ? & _); repeat split; lia.

Lemma ic_moved_usedF : forall AIN used, 0 <= used <= AIN ->
  U_inflate_call.ic_moved 0 (AIN - used) AIN = Z.b2z (negb (0 =? 0) || negb (used =? 0)).
Proof.
  intros AIN used H. unfold U_inflate_call.ic_moved. cbn [Z.eqb andb negb orb].
  destruct (Z.eqb_spec (AIN - used) AIN), (Z.eqb_spec used 0); cbn; lia.
Qed.

(** ** New helpers *)
(** agree_out at a smaller write list *)
Lemma ao_sub : forall W W' A (m m' : mem), agree_out W A m m' ->
  (forall x, A <= x -> outside W' x -> outside W x) -> agree_out W' A m m'.
Proof. intros W W' A m m' H S x HA Ho. apply H; [exact HA| apply S; [exact HA| exact Ho]]. Qed.

Lemma outside_app2 : forall (W1 W2 : list (Z * Z)) x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H1 H2; cbn in *; [exact H2|].
  destruct H1 as [H1a H1b]. split; [exact H1a| exact (IH W2 x H1b H2)].
Qed.

Lemma rlen_firstn_min : forall (a b : list Z), Z.of_nat (length (firstn (Nat.min (length a) (length b)) b)) =
  Z.min (rlen a) (rlen b).
Proof. intros a b. rewrite length_firstn. unfold rlen. lia. Qed.

Section IcF.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable zstk : rt_zcallee -> Z.
Variable fstk : rt_fcallee -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cstate : forall c s s' sp a n, client c s sp a n -> client c s' sp a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_cwl : forall c s m m' O sp tp lo (Xc : list (Z * Z)),
  env c s m O sp tp lo -> Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) Xc ->
  munch ((lo, bv_unsigned sp) :: Xc ++ fp_of addr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp Xc.
(* r4 (          's cure (R),       ): L_owr ("every owned block is writable") left this Section; cbuf / obuf from the
   run's cells and inflate's (R') post, ebuf threaded from fcmp through the expect loop *)
Hypothesis INFLATE : rt_inflate_spec z addr env frame client zstk isr isown.
Hypothesis MEMCMP : rt_memcmp_spec addr env frame cstk.
Hypothesis READ : rt_read_spec e addr env frame fstk.
Variable icstk : Z.
Hypothesis HIC : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 0 <= fstk RFRead
  /\ 64 + zstk ZInflate <= icstk /\ 64 + cstk RCMemcmp <= icstk /\ 64 + fstk RFRead <= icstk.

Local Notation rcore := (rcore_c z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

Lemma implM_mchk3F : forall {B} rc (k : @M St B) s Q ms,
  (rc = 0 \/ rc = -5 \/ rc = 1 -> implM psegs k s Q ms) ->
  implM psegs (e_bind e (mchk e rc RZ_OK RZ_BUF_ERROR RZ_STREAM_END) (fun _ => k)) s Q ms.
Proof.
  intros B rc k s Q ms H. apply (implM_ebind e MON). unfold mchk, RZ_OK, RZ_BUF_ERROR, RZ_STREAM_END.
  destruct (Z.eqb_spec rc 0) as [->|N0]; cbn [orb].
  - apply (implM_eret e MON). apply evt_done. apply H. left. reflexivity.
  - destruct (Z.eqb_spec rc (-5)) as [->|N5]; cbn [orb].
    + apply (implM_eret e MON). apply evt_done. apply H. right. left. reflexivity.
    + destruct (Z.eqb_spec rc 1) as [->|N1]; cbn [orb].
      * apply (implM_eret e MON). apply evt_done. apply H. right. right. reflexivity.
      * apply (implM_eabort e MON).
Qed.

Lemma implM_eunrF : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_unr e) s Q ms.
Proof. intros A s Q ms. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. Qed.

Lemma in_fp_not_outsideF : forall (O : list (ptr * Z)) p n x, In (p, n) O -> addr p <= x < addr p + n ->
  ~ outside (fp_of addr O) x.
Proof.
  intros O p n x HI Hx Ho. apply (proj1 (outside_In _ x) Ho (addr p) (addr p + n)); [| exact Hx].
  unfold fp_of. apply in_map_iff. exists (p, n). split; [reflexivity| exact HI].
Qed.

Lemma apart_writesF : forall c s m O sp tp lo (Xc W : list (Z * Z)),
  env c s m O sp tp lo -> Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) Xc ->
  Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                    \/ Exists (fun cv => fst cv <= fst iv /\ snd iv <= snd cv) Xc) W ->
  apart_iv W (fp_of addr O).
Proof.
  intros c s m O sp tp lo Xc W EV HXc HW.
  pose proof LAWS as LW. destruct LW as (_ & _ & L_ssep & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  pose proof (L_ssep _ _ _ _ _ _ _ EV) as SS.
  unfold apart_iv. rewrite Forall_forall in HW |- *. intros [l h] Hin. specialize (HW _ Hin). cbn [fst snd] in HW.
  rewrite Forall_forall. intros [a b] Hab. cbn [fst snd].
  destruct HW as [HS | HX].
  - rewrite Forall_forall in SS. specialize (SS _ Hab). cbn [fst snd] in SS. lia.
  - apply Exists_exists in HX. destruct HX as ([el eh] & Hcv & Hc1 & Hc2). cbn [fst snd] in Hc1, Hc2.
    rewrite Forall_forall in HXc. specialize (HXc _ Hcv). cbn [fst snd] in HXc.
    pose proof (L_csep _ _ _ _ _ _ _ _ _ EV HXc) as CS. rewrite Forall_forall in CS. specialize (CS _ Hab).
    cbn [fst snd] in CS. lia.
Qed.

Lemma mset_es_same : forall (r : mrun z) es, m_es z r = es -> mset_es z r es = r.
Proof. intros [ds is din iin ik en es0 cb ob] es E. cbn in E. subst. reflexivity. Qed.

Lemma mset_es_twice : forall (r : mrun z) a b, mset_es z (mset_es z r a) b = mset_es z r b.
Proof. intros [ds is din iin ik en es0 cb ob] a b. reflexivity. Qed.

(** RtMProg's expect loop, one round at a time *)
Lemma mexpect_file_read : forall f (r : mrun z) fd' eb' q, q <> [] -> m_es z r = MFile fd' eb' [] ->
  mexpect_file e z (S f) r q =
  e_bind e (e_read e fd' eb' (Z.min (rlen q) RT_PIECE_MAX))
    (fun got => match got with
                | None => e_ret e (false, r)
                | Some bs => if rlen bs =? 0 then e_abort e else mexpect_file e z f (mset_es z r (MFile fd' eb' bs)) q
                end).
Proof. intros f r fd' eb' q HQ HE. destruct q as [|q0 q1]; [contradiction|]. cbn [mexpect_file]. rewrite HE. reflexivity. Qed.

Lemma mexpect_file_cmp : forall f (r : mrun z) fd' eb' buf q, q <> [] -> buf <> [] -> m_es z r = MFile fd' eb' buf ->
  mexpect_file e z (S f) r q =
  (if leqb (firstn (Nat.min (length buf) (length q)) q) (firstn (Nat.min (length buf) (length q)) buf)
   then mexpect_file e z f (mset_es z r (MFile fd' eb' (skipn (Nat.min (length buf) (length q)) buf)))
          (skipn (Nat.min (length buf) (length q)) q)
   else e_abort e).
Proof.
  intros f r fd' eb' buf q HQ HB HE. destruct q as [|q0 q1]; [contradiction|]. destruct buf as [|b0 b1]; [contradiction|].
  cbn [mexpect_file]. rewrite HE. reflexivity.
Qed.

Lemma mexpect_file_nil : forall f (r : mrun z), mexpect_file e z (S f) r [] = e_ret e (true, r).
Proof. reflexivity. Qed.

Lemma mexpect_file_0 : forall (r : mrun z) q, mexpect_file e z 0 r q = e_unr e.
Proof. reflexivity. Qed.

(** ** The theorem *)
Theorem ic_file : forall (fd : Z) (eb : ptr),
  ic_gen_spec e z addr env frame client dsr isr dsown isown icstk
    (fun r s m R => es_rel addr (m_es z r) 0 m R /\ fcmp z addr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].
Proof using St ptr Cl e z addr env frame client cstk zstk fstk dsr isr dsown isown LAWS MON DSR_K ISR_K L_cmono L_cstate L_csub L_cwl INFLATE MEMCMP READ icstk HIC.
  intros fd eb. unfold ic_gen_spec.
  intros Ok pl fuel r R PL MV ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo E PRE AL ALN FRM.
  destruct PRE as (A0 & A1 & RC & (ES & FC) & PC & POK & IFL & _ & _ & ME & (j320 & J) & (xmv & CMV)
                   & CLR & CLM & SPM & MVR & RR & MVP & PLR & APL & RM8 & (PLP & PLA8 & MVA4)).
  subst a0 a1.
  set (Ob := [(eb, RT_PIECE_MAX)] ++ Ok) in *.
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  destruct HIC as (HZ1 & HZ2 & HZ3 & HB1 & HB2 & HB3).
  unfold RT_RUN in RR, APL, CLR.
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0. pose proof STK0 as (LO0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPRG. unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  set (sp1 := wz (bv_unsigned sp - 64)).
  assert (HS1 : bv_unsigned sp1 = bv_unsigned sp - 64) by (unfold sp1; apply unsigned_lit; lia).
  assert (AL1 : bv_unsigned sp1 mod 16 = 0) by (rewrite HS1; Z.div_mod_to_equations; lia).
  (* the run's pieces *)
  destruct RC as (RCL & DS & IS).
  destruct RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (nin & o2 & q2 & p2 & p2' & C2 & BIN & FIN & LIN) & C3
                   & RDIN & RIIN & BOK & WCB0 & WOB0).
  destruct FC as ((buf & EES) & EB0 & EB1 & EBW).
  pose proof ES as ES0. rewrite EES in ES0. cbn [es_rel] in ES0. destruct ES0 as (EH & ESC & ESE & ESB & REH & RFD).
  pose proof (zpub_reads _ _ _ _ _ _ _ _ _ _ C2) as (AINC & _ & _).
  replace (R + 120 + 8) with (R + 128) in AINC by lia.
  destruct (zpub_splitF _ _ _ _ _ _ _ _ _ _ C2) as (Z2a & Z2b & Z2c).
  replace (R + 120 + 24) with (R + 144) in Z2b by lia. replace (R + 120 + 36) with (R + 156) in Z2c by lia.
  destruct (c3_splitF _ _ _ _ _ _ C3) as (CCB & COB & CIK & CEN).
  replace (R + 232 + 8) with (R + 240) in COB by lia. replace (R + 232 + 16) with (R + 248) in CIK by lia.
  replace (R + 232 + 24) with (R + 256) in CEN by lia.
  destruct (esf_split _ _ _ _ _ _ ESC) as (ESX & ESO & ESF).
  destruct (ebf_split _ _ _ _ _ ESE) as (ESEB & ESHO).
  destruct (istep_slotF m PL pl (m_ik z r) PC POK) as (SLO & SLF & SNI & (SIN & SOUT & SFL) & NIR).
  set (st := istep pl (m_ik z r)) in *.
  pose proof (istep_fl6F pl (m_ik z r) POK IFL) as FL6. fold st in FL6.
  pose proof (Z.mod_pos_bound (Z.of_nat (m_ik z r)) (2 ^ 64) ltac:(lia)) as IKM.
  assert (CIKw : rw_cells psegs m (R + 248) [C8 (wz (Z.of_nat (m_ik z r) mod 2 ^ 64))]) by (rewrite wz_mod; exact CIK).
  unfold bufs_ok, RT_PIECE_MAX in BOK.
  assert (PIN : exists P, rw_cells psegs m (R + 120) [C8 (wz P); C4 (wz (rlen (m_iin z r))); CB 4 p2;
                                                       C8 (wz (zc_itin z (m_is z r)))]
                  /\ bytes_at psegs m P (zbytes (m_iin z r)) /\ 0 <= P /\ P + rlen (m_iin z r) < 2 ^ 64
                  /\ ((m_iin z r = [] /\ P = 0)
                      \/ (addr (m_cbuf z r) <= P /\ P + rlen (m_iin z r) <= addr (m_cbuf z r) + 65536))).
  { destruct LIN as [[E0 N0]|[L1 U1]].
    - exists (nin mod 2 ^ 64). rewrite wz_mod. split; [exact Z2a|].
      pose proof (Z.mod_pos_bound nin (2 ^ 64) ltac:(lia)).
      rewrite E0. split; [apply bytes_at_nil; lia|]. unfold rlen. cbn [length Z.of_nat].
      split; [lia|]. split; [lia| left; split; [reflexivity| rewrite N0; reflexivity]].
    - exists nin. split; [exact Z2a|]. split; [exact BIN|]. pose proof BIN as (B0 & _). unfold RT_PIECE_MAX in U1.
      split; [lia|]. split; [lia| right; lia]. }
  destruct PIN as (P & Z2a' & BIN' & P0 & P1 & PLOC).
  clear Z2a BIN LIN.
  (* segment 1 *)
  pose proof UU_ic_s1w.icu_s1w_proof as W1. unfold UU_ic_s1w.icu_s1w_stmt in W1.
  unfold minflate_call. cbv zeta. fold st.
  eapply implM_evt.
  { apply (W1 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             (wz o2) (wz q2) F fc m lo R PL MV (addr (m_obuf z r)) (Z.of_nat (m_ik z r) mod 2 ^ 64) (Z.of_nat (p_ni pl))
             (rlen (m_iin z r)) (st_in st) (st_out st) (st_flush st));
      [exact STK0| lia| lia| exact RM8| lia| exact PLP| exact PLA8| lia| exact (proj1 C0)| exact AINC|
       unfold rlen in RIIN |- *; lia| exact Z2b|
       exact (proj1 COB)| exact CIKw| lia| exact SNI| lia| exact SLO| exact SLF| lia| lia| lia| lia| lia|
       exact (L_mi _ _ _ _ _ _ _ E)]. }
  intros ms1 (ub & m1 & -> & FRC & STK1 & ZOUT & IK1w & MU1 & WM1 & MI1).
  assert (IK1 : rw_cells psegs m1 (R + 248) [C8 (wz (Z.of_nat (m_ik z r) + 1))]).
  { rewrite <- (wz_mod (Z.of_nat (m_ik z r) + 1)). rewrite <- Z.add_mod_idemp_l by lia. rewrite wz_mod. exact IK1w. }
  clear IK1w.
  fold sp1.
  assert (CL0 : Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) [(R, R + 320)]).
  { constructor; [cbn [fst snd]; replace (R + 320 - R) with 320 by lia; exact CLR| constructor]. }
  assert (MU1' : munch ((lo, bv_unsigned sp) :: [(R, R + 320)] ++ fp_of addr (Ob ++ rown r)) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside app] in *. destruct Hx as (Hx1 & Hx2 & _).
    split; [lia|]. split; [lia|]. split; [lia| exact I]. }
  destruct (L_cwl c s m m1 (Ob ++ rown r) sp tp lo [(R, R + 320)] E CL0 MU1' WM1 MI1) as [E1 FR1].
  assert (KM1 : keeps psegs (fp_of addr (Ob ++ rown r)) m m1).
  { eapply keeps_of_munch; [exact MU1| exact WM1|].
    eapply (apart_writesF c s m _ sp tp lo [(R, R + 320)]); [exact E| exact CL0|].
    constructor; [left; cbn [fst snd]; lia|]. constructor; [right; constructor; cbn [fst snd]; lia|].
    constructor; [right; constructor; cbn [fst snd]; lia| constructor]. }
  assert (INO : forall q k, In (q, k) [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)] -> In (q, k) (Ob ++ rown r)).
  { intros q k H. unfold rown_c. rewrite !in_app_iff. tauto. }
  assert (IS1 : isr (m_is z r) m1 (R + 120)).
  { eapply ISR_K; [exact IS|].
    change ((R + 120 + 48, R + 120 + 112) :: fp_of addr (isown (m_is z r)))
      with ([(R + 120 + 48, R + 120 + 112)] ++ fp_of addr (isown (m_is z r))).
    apply keeps_app.
    - apply keeps_of_eq. intros x Hx. apply not_outside1 in Hx. apply MU1. cbn [outside]. repeat split; lia.
    - eapply keeps_incl; [exact KM1|]. unfold rown_c. rewrite !fp_of_app'. intros y Hy. rewrite !in_app_iff. tauto. }
  assert (DS1 : dsr (m_ds z r) m1 (R + 8)).
  { eapply DSR_K; [exact DS|].
    change ((R + 8 + 48, R + 8 + 112) :: fp_of addr (dsown (m_ds z r)))
      with ([(R + 8 + 48, R + 8 + 112)] ++ fp_of addr (dsown (m_ds z r))).
    apply keeps_app.
    - apply keeps_of_eq. intros x Hx. apply not_outside1 in Hx. apply MU1. cbn [outside]. repeat split; lia.
    - eapply keeps_incl; [exact KM1|]. unfold rown_c. rewrite !fp_of_app'. intros y Hy. rewrite !in_app_iff. tauto. }
  assert (ZP1 : rw_cells psegs m1 (R + 120)
                  (zpub P (rlen (m_iin z r)) (zc_itin z (m_is z r)) (addr (m_obuf z r)) (st_out st)
                        (zc_itout z (m_is z r)) p2 p2')).
  { apply zpub_joinF.
    - eapply rw_cells_transport; [exact Z2a'| exact MU1| exact WM1| djicF].
    - eapply rwc_eq; [exact ZOUT| lia].
    - eapply rwc_eq; [eapply rw_cells_transport; [exact Z2c| exact MU1| exact WM1| djicF]| lia]. }
  assert (BIN1 : bytes_at psegs m1 P (zbytes (m_iin z r))).
  { destruct PLOC as [[E0 _]|[L1 U1]].
    - rewrite E0. apply bytes_at_nil. unfold rlen in P1. rewrite E0 in P1. cbn [length Z.of_nat] in P1. lia.
    - eapply bytes_keepsF; [exact KM1| exact BIN'|]. intros x Hx. rewrite zbytes_lengthF in Hx.
      apply (in_fp_not_outsideF _ (m_cbuf z r) RT_PIECE_MAX);
        [apply INO; left; reflexivity| unfold rlen, RT_PIECE_MAX in *; lia]. }
  (* inflate *)
  set (O1 := Ob ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]).
  assert (PIO : Permutation (Ob ++ rown r) ((O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown (m_is z r))).
  { unfold O1, rown_c. rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_head.
    apply Permutation_sym.
    exact (Permutation_app_comm [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)] (isown (m_is z r))). }
  pose proof (L_perm _ _ _ _ _ _ _ _ PIO E1) as E1i.
  (* r7 (       , the mirror of g-residue's                   's cure (R)): the buffers' writability from the run's
     cells, not L_owr *)
  pose proof (wr_at_transport psegs m m1 _ _ WCB0 WM1) as WCB1.
  pose proof (wr_at_transport psegs m m1 _ _ WOB0 WM1) as WOB1.
  assert (WOB : wr_at psegs m1 (addr (m_obuf z r)) (st_out st))
    by (eapply wr_at_subF; [exact WOB1| unfold RT_PIECE_MAX in *; lia]).
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (INFLATE O1 [] (m_obuf z r) RT_PIECE_MAX (m_is z r) (R + 120) P (addr (m_obuf z r)) (st_out st)
             (st_flush st) (m_iin z r) p2 p2').
    - eapply call_env; [exact LAWS| exact E1i| rewrite HS1; lia].
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact IS1|]. split; [exact ZP1|].
      split; [exact BIN1|]. split; [exact FIN|].
      split.
      { destruct PLOC as [[E0 _]|[L1 U1]]; [left; exact E0| right]. split.
        - exists (m_cbuf z r), RT_PIECE_MAX. split.
          + unfold O1. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
          + unfold RT_PIECE_MAX. lia.
        - lia. }
      split; [lia|]. split; [unfold RT_PIECE_MAX; lia|]. split; [exact WOB|].
      split; [rewrite HS1; lia|]. split; [unfold rlen in RIIN |- *; lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split.
      { intros EI. destruct PLOC as [[_ P00]|[L1 U1]]; [left; exact P00| right].
        rewrite EI in U1. unfold rlen in U1. cbn [length Z.of_nat] in U1.
        split.
        - exists (m_cbuf z r), RT_PIECE_MAX. split.
          + unfold O1. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
          + unfold RT_PIECE_MAX. lia.
        - unfold RT_PIECE_MAX in *. lia. }
      split; [split; [eapply L_csub; [eapply L_cmono; [eapply L_cstate; exact CLR| rewrite HS1; lia]| lia| unfold RT_RUN; lia| lia]|
                      rewrite Zplus_mod, RM8; reflexivity]|].
      (* r4 ((R')): obuf, whole *)
      exact WOB1.
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM. }
  intros [[[rc is1] used] outb] st2 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2c & a3c & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0I & IRR & IS2 & TI & TO & (p1n & p2n & ZP2) & OB2 & FOB
                    & USED & MADE & (j112 & CB2) & WOB2)).
  cbv beta in ENV2. cbn [fst snd] in ENV2. cbv beta iota. subst a0b. rewrite rwint_wz.
  rewrite ret_pc_even by (unfold UU_inflate_call.icu_ret1; first [lia| reflexivity]).
  apply implM_mchk3F. intros RC3.
  (* lia over the whole context case-splits every disjunction in it (TI's three <> premises, RC3, ..): keep it small *)
  specialize (TO ltac:(clear - RC3; lia) ltac:(clear - RC3; lia) ltac:(clear - RC3; lia)).
  clear TI.
  cbv zeta.
  match goal with |- implM _ _ _ ?QQ _ => set (Qpost := QQ) end.
  apply (implM_ebind e MON). unfold mexpect. cbn [m_es]. rewrite EES. cbv beta iota.
  match goal with |- implM _ (mexpect_file _ _ _ ?rr _) _ _ _ => set (r1 := rr) end.
  match goal with |- implM _ _ _ ?QQ _ => set (Qx := QQ) end.
  set (moved := negb (rlen outb =? 0) || negb (used =? 0)) in *.
  set (O2 := (O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown is1) in *.
  set (O2k := ((Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) ++ [(m_obuf z r, RT_PIECE_MAX)]) ++ isown is1).
  assert (EO2 : O2 = [] ++ (eb, RT_PIECE_MAX) :: O2k) by reflexivity.
  assert (ER1 : m_es z r1 = MFile fd eb buf) by reflexivity.
  pose proof (ao_munch _ (bv_unsigned sp1) _ _ MU1) as AO01.
  pose proof (ao_frame addr env frame client LAWS _ _ _ _ _ _ _ FRAME2) as AO12.
  rewrite HS1 in AO01, AO12.
  assert (PC1 : plan_cellsU m1 PL pl)
    by (eapply (plan_cellsU_carry addr env frame client LAWS); [exact FR1| exact PC| lia| cbn; repeat split; lia]).
  assert (PC2 : plan_cellsU m2 PL pl)
    by (eapply (plan_cellsU_carry addr env frame client LAWS); [exact FRAME2| exact PC1| lia| cbn; repeat split; lia]).
  pose proof (ao_trans _ _ _ _ _ _ AO01 AO12) as AO02.
  (* the end of every path: back at the caller, the run as the model's next with the comparison source [buf'] *)
  assert (CLOSE : forall (go : bool) (buf' : list Z) (EH' : Z) (stF : St) (mF : mem)
                         (t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f : word) (Ff : bvmap 5 word) (fcf : bv 32),
            frm0 fcf -> env c stF mF O2 sp1 tp lo -> frame c st2 stF m2 mF sp1 [(R, R + 320); (MV, MV + 4)] ->
            keeps psegs (fp_of addr O2k) m2 mF ->
            agree_out [(R + 256, R + 260); (MV, MV + 4); (R + 304, R + 320)] (bv_unsigned sp - 64) m2 mF ->
            rw_cells psegs mF (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))] ->
            rw_cells psegs mF MV [C4 (wz (Z.b2z moved))] ->
            rw_cells psegs mF (R + 304) [C8 (wz EH'); C8 (wz (EH' - rlen buf'))] ->
            bytes_at psegs mF (addr eb + EH' - rlen buf') (zbytes buf') -> rlen buf' <= EH' <= RT_PIECE_MAX ->
            wr_at psegs mF (addr eb) RT_PIECE_MAX ->
            stk psegs mF lo (bv_unsigned sp1 + 64) ->
            Qpost (go, moved, mset_es z r1 (MFile fd eb buf')) stF
              (MS (mkR ra (wz (bv_unsigned sp1 + 64)) gp tp t0f t1f t2f s0 s1 (wz (if go then 0 else 1)) a1f a2f a3f a4f a5f
                       a6f a7f s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f)
                  Ff (ret_pc ra) fcf None mF (seg_rom psegs))).
  { intros go buf' EH' stF mF t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f Ff fcf FRMF ENVF FRF KF AOF CENF
      CMVF CHF BFF RHF WEF STKF.
    clear RC3. unfold Qpost.
    assert (SPE : wz (bv_unsigned sp1 + 64) = sp).
    { rewrite HS1. replace (bv_unsigned sp - 64 + 64) with (bv_unsigned sp) by lia. apply Z_to_bv_bv_unsigned. }
    rewrite SPE.
    assert (STKS : stk psegs mF (bv_unsigned sp1) (bv_unsigned sp)).
    { replace (bv_unsigned sp) with (bv_unsigned sp1 + 64) by lia.
      exact (proj2 (stk_split psegs mF lo (bv_unsigned sp1) (bv_unsigned sp1 + 64) STKF ltac:(lia))). }
    pose proof (ao_trans _ _ _ _ _ _ AO12 AOF) as AO1F.
    pose proof (ao_trans _ _ _ _ _ _ AO01 AO1F) as AO0F.
    exists t0f, t1f, t2f, (wz (if go then 0 else 1)), a1f, a2f, a3f, a4f, a5f, a6f, a7f, t3f, t4f, t5f, t6f, Ff, fcf, mF.
    split; [reflexivity|]. split; [exact FRMF|].
    split.
    { eapply L_perm; [| eapply (ret_env addr env frame client LAWS); [exact ENVF| exact E| lia| exact STKS]].
      unfold O2, O1, r1. cbn [snd]. unfold rown_c. cbn [m_ds m_is m_cbuf m_obuf mset_es].
      rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_head.
      exact (Permutation_app_comm [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)] (isown is1)). }
    split.
    { assert (OX : forall l h, R <= l -> h <= R + RT_RUN -> forall x, outside [(R, R + RT_RUN); (MV, MV + 4)] x ->
                     outside [(l, h)] x).
      { intros l h H1 H2 x [Hx _]. split; [unfold RT_RUN in H2, Hx; clear - H1 H2 Hx; lia| exact I]. }
      assert (OS : forall x, outside [(R, R + RT_RUN); (MV, MV + 4)] x -> outside [(R, R + 320); (MV, MV + 4)] x).
      { intros x [Hx1 [Hx2 _]]. split; [unfold RT_RUN in Hx1; clear - Hx1; lia|]. split; [exact Hx2| exact I]. }
      pose proof (L_fmono _ _ _ _ _ sp _ _ _ FR1 ltac:(lia) (OX R (R + 320) ltac:(lia) ltac:(unfold RT_RUN; lia))) as G1.
      pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME2 ltac:(lia)
                    (OX (R + 120) (R + 120 + 112) ltac:(lia) ltac:(unfold RT_RUN; lia))) as G2.
      pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRF ltac:(lia) OS) as G3.
      eapply L_ftr; [exact G1|]. eapply L_ftr; [exact G2| exact G3]. }
    split.
    { change ((R + 8, R + 120) :: fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]))
        with ([(R + 8, R + 120)] ++ fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)])).
      apply keeps_app.
      { apply keeps_of_eq. intros x Hx. apply not_outside1 in Hx. apply AO0F; [lia| cbn [outside app]; repeat split; lia]. }
      assert (I1 : incl (fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)])) (fp_of addr (Ob ++ rown r))).
      { unfold fp_of. apply incl_map. intros y Hy. unfold Ob, rown_c. clear - Hy. rewrite !in_app_iff in *.
        cbn [In] in *. tauto. }
      assert (I2 : incl (fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]))
                        ((P, P + rlen (m_iin z r)) :: fp_of addr (O1 ++ []))).
      { rewrite app_nil_r. intros y Hy. right. unfold O1, Ob. clear - Hy. rewrite !fp_of_app' in *.
        rewrite !in_app_iff in *. tauto. }
      assert (I3 : incl (fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)])) (fp_of addr O2k)).
      { unfold O2k. intros y Hy. clear - Hy. rewrite !fp_of_app' in *. rewrite !in_app_iff in *. tauto. }
      eapply keeps_trans; [eapply keeps_incl; [exact KM1| exact I1]|].
      eapply keeps_trans; [eapply keeps_incl; [exact KEEP2| exact I2]| eapply keeps_incl; [exact KF| exact I3]]. }
    (* the run as the model's next, at mF *)
    cbv beta. cbn [fst snd]. unfold rcore_c, rcells.
    unfold r1. cbn [m_ds m_is m_din m_iin m_ik m_end m_es m_cbuf m_obuf mset_es].
    assert (KF2 : forall V, incl V (fp_of addr O2k) -> keeps psegs V m2 mF)
      by (intros V HV; eapply keeps_incl; [exact KF| exact HV]).
    assert (CBO2 : In (m_cbuf z r, RT_PIECE_MAX) O2k).
    { unfold O2k. apply in_or_app. left. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right.
      left. reflexivity. }
    assert (C0F : rw_cells psegs mF R [C8 (wz PL)]) by (eapply ao_carry; [exact AO0F| exact C0| lia| djicF]).
    assert (C1F : rw_cells psegs mF (R + 8)
                    (zpub n1 (rlen (m_din z r)) (zc_dtin z (m_ds z r)) o1 q1 (zc_dtout z (m_ds z r)) p1 p1'))
      by (eapply ao_carry; [exact AO0F| exact C1| lia| djicF]).
    assert (C2F : rw_cells psegs mF (R + 120)
                    (zpub (P + used) (rlen (m_iin z r) - used) (zc_itin z is1) (addr (m_obuf z r) + rlen outb)
                          (st_out st - rlen outb) (zc_itout z is1) p1n p2n))
      by (eapply ao_carry; [exact AOF| exact ZP2| lia| djicF]).
    assert (CCBF : rw_cells psegs mF (R + 232) [C8 (wz (addr (m_cbuf z r)))])
      by (eapply ao_carry; [exact AO0F| exact CCB| lia| djicF]).
    assert (COBF : rw_cells psegs mF (R + 240) [C8 (wz (addr (m_obuf z r)))])
      by (eapply ao_carry; [exact AO0F| exact COB| lia| djicF]).
    assert (CIKF : rw_cells psegs mF (R + 248) [C8 (wz (Z.of_nat (m_ik z r) + 1))])
      by (eapply ao_carry; [exact AO1F| exact IK1| lia| djicF]).
    rewrite ic_ie_endF in CENF.
    assert (BINF : bytes_at psegs mF (P + used) (zbytes (skipn (Z.to_nat used) (m_iin z r)))).
    { destruct PLOC as [[E0 _]|[L1 U1]].
      - assert (U0 : used = 0) by (rewrite E0 in USED; unfold rlen in USED; cbn in USED; lia).
        rewrite E0, U0. cbn [skipn]. apply bytes_at_nil. unfold rlen in P1. rewrite E0 in P1. cbn [length Z.of_nat] in P1. lia.
      - assert (B2 : bytes_at psegs m2 P (zbytes (m_iin z r))).
        { eapply bytes_keepsF; [exact KEEP2| exact BIN1|]. intros x Hx Ho. rewrite zbytes_lengthF in Hx. cbn [outside] in Ho.
          destruct Ho as [Ho _]. apply Ho. unfold rlen. lia. }
        pose proof (bytes_at_skipF _ _ _ (Z.to_nat used) B2 ltac:(rewrite zbytes_lengthF; unfold rlen in USED; lia)) as B3.
        rewrite <- zbytes_skipnF in B3. replace (P + Z.of_nat (Z.to_nat used)) with (P + used) in B3 by lia.
        eapply bytes_keepsF; [exact KF| exact B3|]. intros x Hx. rewrite zbytes_lengthF, length_skipn in Hx.
        apply (in_fp_not_outsideF _ (m_cbuf z r) RT_PIECE_MAX); [exact CBO2| unfold rlen, RT_PIECE_MAX in *; lia]. }
    assert (DSF : dsr (m_ds z r) mF (R + 8)).
    { eapply DSR_K; [exact DS1|].
      change ((R + 8 + 48, R + 8 + 112) :: fp_of addr (dsown (m_ds z r)))
        with ([(R + 8 + 48, R + 8 + 112)] ++ fp_of addr (dsown (m_ds z r))).
      apply keeps_app.
      - apply keeps_of_eq. intros x Hx. apply not_outside1 in Hx. apply AO1F; [lia| cbn [outside app]; repeat split; lia].
      - eapply keeps_trans; [eapply keeps_incl; [exact KEEP2|]| apply KF2].
        + intros y Hy. right. rewrite app_nil_r. unfold O1. clear - Hy. rewrite !fp_of_app'. rewrite !in_app_iff.
          tauto.
        + unfold O2k. intros y Hy. clear - Hy. rewrite !fp_of_app'. rewrite !in_app_iff. tauto. }
    assert (ISF : isr is1 mF (R + 120)).
    { eapply ISR_K; [exact IS2|].
      change ((R + 120 + 48, R + 120 + 112) :: fp_of addr (isown is1))
        with ([(R + 120 + 48, R + 120 + 112)] ++ fp_of addr (isown is1)).
      apply keeps_app.
      - apply keeps_of_eq. intros x Hx. apply not_outside1 in Hx. apply AOF; [lia| cbn [outside]; repeat split; lia].
      - apply KF2. unfold O2k. intros y Hy. clear - Hy. rewrite !fp_of_app'. rewrite !in_app_iff. tauto. }
    split; [reflexivity|].
    split.
    { split; [| split; [exact DSF| exact ISF]].
      split; [exact C0F|].
      split; [exists n1, o1, q1, p1, p1'; exact C1F|].
      split.
      { exists (P + used), (addr (m_obuf z r) + rlen outb), (st_out st - rlen outb), p1n, p2n.
        split; [rewrite rlen_skipnF by exact USED; exact C2F|].
        split; [exact BINF|]. split.
        - rewrite <- (firstn_skipn (Z.to_nat used) (m_iin z r)) in FIN. apply Forall_app in FIN. exact (proj2 FIN).
        - destruct PLOC as [[E0 P00]|[L1 U1]];
            [left; split; [rewrite E0; destruct (Z.to_nat used); reflexivity|
                           rewrite E0 in USED; unfold rlen in USED; cbn in USED; lia]| right].
          rewrite rlen_skipnF by exact USED. unfold RT_PIECE_MAX. lia. }
      split.
      { apply c3_joinF.
        - exact CCBF.
        - eapply rwc_eq; [exact COBF| lia].
        - eapply rwc_eq; [replace (Z.of_nat (S (m_ik z r))) with (Z.of_nat (m_ik z r) + 1) by lia; exact CIKF| lia].
        - rewrite ME. eapply rwc_eq; [exact CENF| lia]. }
      split; [exact RDIN|]. split.
      - unfold rlen in RIIN |- *. rewrite length_skipn. lia.
      - split; [unfold bufs_ok, RT_PIECE_MAX; exact BOK|].
        (* r4 ((R)): cbuf kept by inflate and the expect tail; obuf from inflate's post, kept after *)
        assert (CBK2 : In (addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX)
                          ((P, P + rlen (m_iin z r)) :: fp_of addr (O1 ++ []))).
        { right. rewrite app_nil_r. unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX).
          split; [reflexivity|]. unfold O1. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
        assert (CBKF : In (addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX) (fp_of addr O2k)).
        { unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity| exact CBO2]. }
        assert (OBKF : In (addr (m_obuf z r), addr (m_obuf z r) + RT_PIECE_MAX) (fp_of addr O2k)).
        { unfold fp_of. apply in_map_iff. exists (m_obuf z r, RT_PIECE_MAX). split; [reflexivity|].
          unfold O2k. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
        split.
        + apply (wr_at_keeps_r _ m2 mF (addr (m_cbuf z r)) RT_PIECE_MAX _ _ KF CBKF); [lia| lia|].
          exact (wr_at_keeps_r _ m1 m2 (addr (m_cbuf z r)) RT_PIECE_MAX _ _ KEEP2 CBK2 ltac:(lia) ltac:(lia) WCB1).
        + exact (wr_at_keeps_r _ m2 mF (addr (m_obuf z r)) RT_PIECE_MAX _ _ KF OBKF ltac:(lia) ltac:(lia) WOB2). }
    split.
    { (* CMP at mF: es_rel at MFile and fcmp *)
      split.
      - cbn [es_rel]. exists EH'.
        split; [apply esf_join; [eapply ao_carry; [exact AO0F| exact ESX| lia| djicF]|
                                 eapply ao_carry; [exact AO0F| exact ESO| lia| djicF]|
                                 eapply ao_carry; [exact AO0F| exact ESF| lia| djicF]]|].
        split; [apply ebf_join; [eapply ao_carry; [exact AO0F| exact ESEB| lia| djicF]| exact CHF]|].
        split; [exact BFF|].
        split; [exact RHF| exact RFD].
      - unfold fcmp. split; [exists buf'; reflexivity|]. split; [exact EB0|]. split; [exact EB1| exact WEF]. }
    split; [exact CMVF|].
    split.
    { (* the run's 320 bytes, from their pieces *)
      pose proof (rwc_cut m R 320 j320 0 120 J ltac:(lia)) as Q0. replace (R + Z.of_nat 0) with R in Q0 by lia.
      pose proof (rwc_cut m R 320 j320 232 16 J ltac:(lia)) as Q2. replace (R + Z.of_nat 232) with (R + 232) in Q2 by lia.
      pose proof (rwc_cut m R 320 j320 260 44 J ltac:(lia)) as Q5. replace (R + Z.of_nat 260) with (R + 260) in Q5 by lia.
      assert (Q0F : rw_cells psegs mF R [CB 120 (firstn 120 (skipn 0 j320))])
        by (eapply ao_carry; [exact AO0F| exact Q0| lia| djicF]).
      assert (Q1F : rw_cells psegs mF (R + 120) [CB 112 j112]) by (eapply ao_carry; [exact AOF| exact CB2| lia| djicF]).
      assert (Q2F : rw_cells psegs mF (R + 232) [CB 16 (firstn 16 (skipn 232 j320))])
        by (eapply ao_carry; [exact AO0F| exact Q2| lia| djicF]).
      assert (Q5F : rw_cells psegs mF (R + 260) [CB 44 (firstn 44 (skipn 260 j320))])
        by (eapply ao_carry; [exact AO0F| exact Q5| lia| djicF]).
      pose proof (rwc_join _ _ _ _ _ Q0F
                   (rwc_join _ _ _ _ _ Q1F
                     (rwc_join _ _ _ _ _ Q2F
                       (rwc_join _ _ _ _ _ CIKF
                         (rwc_join _ _ _ _ _ CENF
                           (rwc_join _ _ _ _ _ Q5F CHF ltac:(cbn [cells_size csize]; lia))
                           ltac:(cbn [cells_size csize]; lia))
                         ltac:(cbn [cells_size csize]; lia))
                       ltac:(cbn [cells_size csize]; lia))
                     ltac:(cbn [cells_size csize]; lia))
                   ltac:(cbn [cells_size csize]; lia)) as ALL.
      eexists. exact (rwc_flat _ _ _ ALL). }
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [intros HI0; cbn [m_iin]; rewrite HI0; apply skipn_nil|].
    rewrite TO. apply Z.mod_pos_bound. lia. }
  (* PLOC and BOK's apart-ness are used up: drop the disjunctions, so lia stays quick *)
  destruct BOK as (BK1 & BK2 & BK3 & BK4 & _). clear PLOC.
  (* the cells the post-inflate walks read, at m2 *)
  assert (FRC2 : rw_cells psegs m2 (bv_unsigned sp1) (U_inflate_call.ic_frame ra s0 s1 s2 s3 s4 s5 ub)).
  { rewrite HS1. eapply ao_carry; [exact AO12| exact FRC| lia| djicF]. }
  assert (CEN2 : rw_cells psegs m2 (R + 256) [C4 (wz 0)]).
  { rewrite ME in CEN. eapply ao_carry; [exact AO02| exact CEN| lia| djicF]. }
  assert (CMV2 : rw_cells psegs m2 MV [C4 xmv]) by (eapply ao_carry; [exact AO02| exact CMV| lia| djicF]).
  assert (ESF2 : rw_cells psegs m2 (R + 288) [C4 (wz fd)]) by (eapply ao_carry; [exact AO02| exact ESF| lia| djicF]).
  assert (COB2 : rw_cells psegs m2 (R + 240) [C8 (wz (addr (m_obuf z r)))])
    by (eapply ao_carry; [exact AO02| exact COB| lia| djicF]).
  assert (ESEB2 : rw_cells psegs m2 (R + 296) [C8 (wz (addr eb))])
    by (eapply ao_carry; [exact AO02| exact ESEB| lia| djicF]).
  assert (ESHO2 : rw_cells psegs m2 (R + 304) [C8 (wz EH); C8 (wz (EH - rlen buf))])
    by (eapply ao_carry; [exact AO02| exact ESHO| lia| djicF]).
  destruct (istep_slotF m2 PL pl (m_ik z r) PC2 POK) as (SLO2 & _ & _ & _ & _). fold st in SLO2.
  destruct (zpub_splitF _ _ _ _ _ _ _ _ _ _ ZP2) as (_ & ZO2 & _).
  assert (AOUTC : ro_cells psegs m2 (R + 152) [C4 (wz (st_out st - rlen outb))]).
  { assert (H : rw_cells psegs m2 (R + 120 + 24) ([C8 (wz (addr (m_obuf z r) + rlen outb))]
                                                  ++ [C4 (wz (st_out st - rlen outb))])) by exact ZO2.
    apply rwc_app in H. destruct H as [_ H]. cbn [cells_size csize] in H. eapply roc_eq; [exact (proj1 H)| lia]. }
  pose proof (zpub_reads _ _ _ _ _ _ _ _ _ _ ZP2) as (AIN2C & _ & _).
  replace (R + 120 + 8) with (R + 128) in AIN2C by lia.
  pose proof (Z.mod_pos_bound (Z.of_nat (m_ik z r) mod 2 ^ 64) (Z.of_nat (p_ni pl)) ltac:(lia)) as KMB.
  set (S3 := PL + 240 + 24 * ((Z.of_nat (m_ik z r) mod 2 ^ 64) mod Z.of_nat (p_ni pl))) in *.
  assert (ICC : UU_inflate_call.icu_common m2 R MV S3 (st_out st) (st_out st - rlen outb) (rlen (m_iin z r) - used) fd
                  (addr (m_obuf z r)) (wz 0) xmv).
  { unfold UU_inflate_call.icu_common. split; [eapply roc_eq; [exact SLO2| unfold S3; lia]|]. split; [exact AOUTC|]. split; [exact AIN2C|].
    split; [exact CEN2|]. split; [exact CMV2|]. split; [exact (proj1 ESF2)| exact (proj1 COB2)]. }
  assert (ICR : UU_inflate_call.icu_ranges R MV S3 rc (st_out st) (st_out st - rlen outb) (rlen (m_iin z r) - used)
                  (rlen (m_iin z r)) fd).
  { unfold UU_inflate_call.icu_ranges, S3. unfold rlen in *. repeat split; lia. }
  clear RC3.
  assert (GOT : 0 <= rlen outb) by (unfold rlen; lia).
  assert (CLF : forall stx, Forall (fun iv => client c stx sp1 (fst iv) (snd iv - fst iv)) [(R, R + 320); (MV, MV + 4)]).
  { intros stx. constructor.
    - cbn [fst snd]. replace (R + 320 - R) with 320 by lia. apply (L_cstate c s). eapply L_cmono; [exact CLR| lia].
    - constructor; [| constructor]. cbn [fst snd]. replace (MV + 4 - MV) with 4 by lia. apply (L_cstate c s).
      eapply L_cmono; [exact CLM| lia]. }
  assert (OBO : In (m_obuf z r, RT_PIECE_MAX) O2k)
    by (unfold O2k; apply in_or_app; left; apply in_or_app; right; left; reflexivity).
  (* writes in the free stack and in the run keep the owned blocks other than ebuf *)
  assert (KW : forall stx mx mx' (W : list (Z * Z)),
            env c stx mx O2 sp1 tp lo -> munch W mx mx' -> wmono psegs mx mx' ->
            Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp1)
                              \/ Exists (fun cv => fst cv <= fst iv /\ snd iv <= snd cv) [(R, R + 320); (MV, MV + 4)]) W ->
            keeps psegs (fp_of addr O2) mx mx').
  { intros stx mx mx' W EX MUx WMx HW. eapply keeps_of_munch; [exact MUx| exact WMx|].
    eapply (apart_writesF c stx mx O2 sp1 tp lo); [exact EX| exact (CLF stx)| exact HW]. }
  assert (KO2 : forall mx mx', keeps psegs (fp_of addr O2) mx mx' -> keeps psegs (fp_of addr O2k) mx mx').
  { intros mx mx' K. eapply keeps_incl; [exact K|]. rewrite EO2. cbn [app fp_of map]. intros y Hy. right. exact Hy. }
  (* a segment writing only the free stack and the run's cells keeps env, the frame and the owned blocks *)
  assert (STEPW : forall stx mx my (W : list (Z * Z)),
            env c stx mx O2 sp1 tp lo -> munch W mx my -> wmono psegs mx my -> mem_inv psegs my ->
            Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp1)
                              \/ Exists (fun cv => fst cv <= fst iv /\ snd iv <= snd cv) [(R, R + 320); (MV, MV + 4)]) W ->
            (forall x, outside ((lo, bv_unsigned sp1) :: [(R, R + 320); (MV, MV + 4)]) x -> outside W x) ->
            env c stx my O2 sp1 tp lo /\ frame c stx stx mx my sp1 [(R, R + 320); (MV, MV + 4)]
            /\ keeps psegs (fp_of addr O2k) mx my /\ agree_out W (bv_unsigned sp1) mx my).
  { intros stx mx my W EX MUx WMx MIx HWF HW.
    assert (MUx' : munch ((lo, bv_unsigned sp1) :: [(R, R + 320); (MV, MV + 4)] ++ fp_of addr O2) mx my).
    { eapply munch_weaken; [| exact MUx]. intros x Hx. apply HW. cbn [outside app] in Hx |- *.
      destruct Hx as (H1 & H2 & H3 & _). repeat split; assumption. }
    destruct (L_cwl c stx mx my O2 sp1 tp lo [(R, R + 320); (MV, MV + 4)] EX (CLF stx) MUx' WMx MIx) as [EY FRY].
    split; [exact EY|]. split; [exact FRY|]. split; [apply KO2; exact (KW stx mx my W EX MUx WMx HWF)|].
    apply ao_munch. exact MUx. }
  set (Wl := [(R + 256, R + 260); (MV, MV + 4); (R + 304, R + 320)]).
  assert (AOW : forall mx my W, agree_out Wl (bv_unsigned sp1) m2 mx -> agree_out W (bv_unsigned sp1) mx my ->
                (forall x, outside Wl x -> outside W x) -> agree_out Wl (bv_unsigned sp1) m2 my).
  { intros mx my W A1 A2 HW. eapply ao_sub; [exact (ao_trans _ _ _ _ _ _ A1 A2)|].
    intros x _ Ho. apply outside_app2; [exact Ho| apply HW; exact Ho]. }
  (* r4 ((R),                  ): ebuf's writability is threaded, not read off env by L_owr: fcmp gives it at entry,
     the free-stack segments keep it (wmono), inflate and memcmp keep it (ebuf is owned), read gives it back *)
  assert (EBO2 : In (addr eb, addr eb + RT_PIECE_MAX) (fp_of addr O2)) by (rewrite EO2; left; reflexivity).
  assert (WEB2 : wr_at psegs m2 (addr eb) RT_PIECE_MAX).
  { assert (EBK2 : In (addr eb, addr eb + RT_PIECE_MAX) ((P, P + rlen (m_iin z r)) :: fp_of addr (O1 ++ []))).
    { right. rewrite app_nil_r. unfold fp_of. apply in_map_iff. exists (eb, RT_PIECE_MAX).
      split; [reflexivity|]. unfold O1, Ob. left. reflexivity. }
    exact (wr_at_keeps_r _ m1 m2 (addr eb) RT_PIECE_MAX _ _ KEEP2 EBK2 ltac:(lia) ltac:(lia)
             (wr_at_transport psegs m m1 _ _ EBW WM1)). }
  assert (OBX : forall mx, keeps psegs (fp_of addr O2k) m2 mx -> bytes_at psegs mx (addr (m_obuf z r)) (zbytes outb)).
  { intros mx K. eapply bytes_keepsF; [exact K| exact OB2|]. intros x Hx. rewrite zbytes_lengthF in Hx.
    apply (in_fp_not_outsideF _ (m_obuf z r) RT_PIECE_MAX); [exact OBO| unfold rlen, RT_PIECE_MAX in *; lia]. }
  assert (MOV1 : 0 < rlen outb -> Z.b2z moved = 1).
  { intros H. unfold moved. replace (rlen outb =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  (* ebuf's buffered bytes, from the entry to m2 *)
  assert (ESB2 : bytes_at psegs m2 (addr eb + (EH - rlen buf)) (zbytes buf)).
  { replace (addr eb + (EH - rlen buf)) with (addr eb + EH - rlen buf) by lia.
    assert (EBO : In (eb, RT_PIECE_MAX) (Ob ++ rown r)) by (unfold Ob; left; reflexivity).
    assert (EB1' : bytes_at psegs m1 (addr eb + EH - rlen buf) (zbytes buf)).
    { eapply bytes_keepsF; [exact KM1| exact ESB|]. intros x Hx. rewrite zbytes_lengthF in Hx.
      apply (in_fp_not_outsideF _ eb RT_PIECE_MAX); [exact EBO| unfold rlen, RT_PIECE_MAX in *; lia]. }
    eapply bytes_keepsF; [exact KEEP2| exact EB1'|]. intros x Hx Ho. rewrite zbytes_lengthF in Hx. cbn [outside] in Ho.
    destruct Ho as [_ Ho]. revert Ho. apply (in_fp_not_outsideF _ eb RT_PIECE_MAX).
    - rewrite app_nil_r. unfold O1, Ob. left. reflexivity.
    - unfold rlen, RT_PIECE_MAX in *. lia. }
  (** the expect loop, by its fuel: at read(efd, ebuf, ..) with nothing buffered, and at memcmp of the next chunk *)
  assert (LOOP : forall f : nat,
    (forall (q : list Z) (EH' Kr Qr : Z) (stx : St) (mx : mem)
            (t0x t1x t2x a3x a4x a5x a6x a7x s3x t3x t4x t5x t6x : word) (Fx : bvmap 5 word) (fcx : bv 32),
       Kr = rlen q -> Qr = addr (m_obuf z r) + (rlen outb - rlen q) ->
       1 <= rlen q <= rlen outb -> q = skipn (Z.to_nat (rlen outb - rlen q)) outb ->
       frm0 fcx -> env c stx mx O2 sp1 tp lo -> frame c st2 stx m2 mx sp1 [(R, R + 320); (MV, MV + 4)] ->
       keeps psegs (fp_of addr O2k) m2 mx -> agree_out Wl (bv_unsigned sp1) m2 mx ->
       rw_cells psegs mx (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))] -> rw_cells psegs mx MV [C4 (wz 1)] ->
       rw_cells psegs mx (R + 304) [C8 (wz EH'); C8 (wz EH')] -> 0 <= EH' <= RT_PIECE_MAX ->
       rw_cells psegs mx (bv_unsigned sp1) (U_inflate_call.ic_frame ra s0 s1 s2 s3 s4 s5 ub) ->
       wr_at psegs mx (addr eb) RT_PIECE_MAX ->
       implM psegs (mexpect_file e z f (mset_es z r1 (MFile fd eb [])) q) stx Qx
         (MS (mkR (wz UU_inflate_call.icu_ret3) sp1 gp tp t0x t1x t2x (wz R) (wz Kr) (wz fd) (wz (addr eb))
                  (wz (Z.min Kr 65536)) a3x a4x a5x a6x a7x (wz Qr) s3x (wz EH') (wz EH') s6
                  s7 s8 s9 s10 s11 t3x t4x t5x t6x)
             Fx (wz UU_inflate_call.icu_read) fcx None mx (seg_rom psegs)))
    /\ (forall (q buf' : list Z) (EH' EOFF Kr Qr S5r : Z) (a1x : word) (stx : St) (mx : mem)
               (t0x t1x t2x a3x a4x a5x a6x a7x t3x t4x t5x t6x : word) (Fx : bvmap 5 word) (fcx : bv 32),
       Kr = rlen q -> Qr = addr (m_obuf z r) + (rlen outb - rlen q) ->
       1 <= rlen q <= rlen outb -> q = skipn (Z.to_nat (rlen outb - rlen q)) outb ->
       S5r = Z.min (EH' - EOFF) Kr -> a1x = wz (addr eb + EOFF) ->
       EH' - EOFF = rlen buf' -> 0 <= EOFF -> EH' <= RT_PIECE_MAX -> 1 <= rlen buf' ->
       bytes_at psegs mx (addr eb + EOFF) (zbytes buf') ->
       frm0 fcx -> env c stx mx O2 sp1 tp lo -> frame c st2 stx m2 mx sp1 [(R, R + 320); (MV, MV + 4)] ->
       keeps psegs (fp_of addr O2k) m2 mx -> agree_out Wl (bv_unsigned sp1) m2 mx ->
       rw_cells psegs mx (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))] -> rw_cells psegs mx MV [C4 (wz 1)] ->
       rw_cells psegs mx (R + 304) [C8 (wz EH'); C8 (wz EOFF)] ->
       rw_cells psegs mx (bv_unsigned sp1) (U_inflate_call.ic_frame ra s0 s1 s2 s3 s4 s5 ub) ->
       wr_at psegs mx (addr eb) RT_PIECE_MAX ->
       implM psegs (mexpect_file e z f (mset_es z r1 (MFile fd eb buf')) q) stx Qx
         (MS (mkR (wz UU_inflate_call.icu_ret4) sp1 gp tp t0x t1x t2x (wz R) (wz Kr) (wz Qr) a1x (wz S5r)
                  a3x a4x a5x a6x a7x (wz Qr) (wz S5r) (wz EOFF) (wz EH') s6
                  s7 s8 s9 s10 s11 t3x t4x t5x t6x)
             Fx (wz UU_inflate_call.icu_memcmp) fcx None mx (seg_rom psegs)))).
  { induction f as [|f IH].
    { split; intros; rewrite mexpect_file_0; apply implM_eunrF. }
    destruct IH as [IHR IHC].
    split.
    - (* read(efd, ebuf, min(k, 65536)) *)
      intros q EH' Kr Qr stx mx t0x t1x t2x a3x a4x a5x a6x a7x s3x t3x t4x t5x t6x Fx fcx
             EK EQr QR QE FMx Ex FRx KPx AOx CEx CMx CHx REx FCx WEx.
      assert (QN : q <> []) by (intros H; subst q; unfold rlen in QR; cbn in QR; lia).
      rewrite (mexpect_file_read f (mset_es z r1 (MFile fd eb [])) fd eb q QN eq_refl).
      apply (implM_ebind e MON). eapply implM_mono.
      { apply (READ [] O2k eb RT_PIECE_MAX fd (Z.min (rlen q) RT_PIECE_MAX) ltac:(unfold RT_PIECE_MAX; lia)).
        - rewrite <- EO2. exact Ex.
        - split; [reflexivity|]. split; [reflexivity|]. split; [rewrite EK; unfold RT_PIECE_MAX; reflexivity|].
          split; [split; [lia| unfold RT_PIECE_MAX in *; lia]|]. split; [exact EB0|]. split; [exact EB1|]. exact WEx.
        - rewrite HS1. lia.
        - exact AL1.
        - exact FMx. }
      intros got st4 ms4 POST.
      destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                        & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & (WE4 & GOTP)).
      cbv beta in ENV4, KEEP4. rewrite <- EO2 in ENV4. cbn [app] in KEEP4.
      rewrite ret_pc_even by (unfold UU_inflate_call.icu_ret3; first [lia| reflexivity]).
      pose proof (ao_frame addr env frame client LAWS _ _ _ _ _ _ _ FRAME4) as AO4.
      assert (FR4 : frame c st2 st4 m2 m4 sp1 [(R, R + 320); (MV, MV + 4)]).
      { eapply L_ftr; [exact FRx| eapply L_fmono; [exact FRAME4| lia| intros x _; exact I]]. }
      assert (KP4 : keeps psegs (fp_of addr O2k) m2 m4) by (eapply keeps_trans; [exact KPx| exact KEEP4]).
      assert (AOQ4 : agree_out Wl (bv_unsigned sp1) m2 m4) by (eapply AOW; [exact AOx| exact AO4| intros x Ho; exact I]).
      assert (FC4 : rw_cells psegs m4 (bv_unsigned sp1) (U_inflate_call.ic_frame ra s0 s1 s2 s3 s4 s5 ub))
        by (eapply ao_carry; [exact AO4| exact FCx| lia| djicF]).
      assert (CE4 : rw_cells psegs m4 (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))])
        by (eapply ao_carry; [exact AO4| exact CEx| lia| djicF]).
      assert (CM4 : rw_cells psegs m4 MV [C4 (wz 1)]) by (eapply ao_carry; [exact AO4| exact CMx| lia| djicF]).
      assert (CH4 : rw_cells psegs m4 (R + 304) [C8 (wz EH'); C8 (wz EH')])
        by (eapply ao_carry; [exact AO4| exact CHx| lia| djicF]).
      destruct got as [bs|].
      + (* read N > 0 bytes into ebuf: e_have = N, e_off = 0, then memcmp *)
        cbv beta iota in GOTP. destruct GOTP as (A0D & RBL & BB4 & FB4).
        cbv beta iota. destruct (Z.eqb_spec (rlen bs) 0) as [B0|BP]; [apply (implM_eabort e MON)|].
        rewrite mset_es_twice.
        assert (BPOS : 0 < rlen bs) by (unfold rlen in *; lia).
        pose proof UU_inflate_call.icu_s4p_proof as W4. unfold UU_inflate_call.icu_s4p_stmt in W4.
        subst a0d.
        eapply implM_evt.
        { apply (W4 (wz UU_inflate_call.icu_ret3) sp1 gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d s3x (wz EH') (wz EH')
                   s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d ra s0 s1 s2 s3 s4 s5 ub (wz EH') (wz EH') Fd fcd m4 lo R Kr Qr
                   (rlen bs) (addr eb));
            [exact (L_stk _ _ _ _ _ _ _ ENV4)| lia| exact FC4| lia| lia|
             eapply ao_carry_roF; [exact (ao_trans _ _ _ _ _ _ AOx AO4)| exact (proj1 ESEB2)| lia| unfold Wl; djicF]|
             exact CH4| lz| lz| lz| lz| lia| exact (L_mi _ _ _ _ _ _ _ ENV4)]. }
        intros ms5 (m5 & -> & CH5 & FC5 & STK5 & MU5 & WM5 & MI5).
        destruct (STEPW st4 m4 m5 [(R + 304, R + 320)] ENV4 MU5 WM5 MI5 ltac:(fw1) ltac:(hwt)) as (E5 & FR45 & KP45 & AO45).
        eapply (IHC q bs (rlen bs) 0 Kr Qr (Z.min (rlen bs) Kr) (wz (addr eb)) st4 m5);
          [ exact EK| exact EQr| exact QR| exact QE| rewrite Z.sub_0_r; reflexivity| rewrite Z.add_0_r; reflexivity
          | lia| lia| lz| lia| | exact FRM4| exact E5
          | eapply L_ftr; [exact FR4| exact FR45]| eapply keeps_trans; [exact KP4| exact KP45]
          | eapply AOW; [exact AOQ4| exact AO45| intros x Ho; unfold Wl in Ho; cbn [outside] in Ho |- *; clear - Ho; tauto]
          | eapply ao_carry; [exact AO45| exact CE4| lia| djicF]| eapply ao_carry; [exact AO45| exact CM4| lia| djicF]
          | exact CH5| exact FC5| exact (wr_at_transport psegs m4 m5 _ _ WE4 WM5)].
        rewrite Z.add_0_r. eapply bytes_keepsF; [exact (KW st4 m4 m5 _ ENV4 MU5 WM5 ltac:(fw1))| exact BB4|].
        intros x Hx. rewrite zbytes_lengthF in Hx. apply (in_fp_not_outsideF _ eb RT_PIECE_MAX).
        * rewrite EO2. left. reflexivity.
        * unfold rlen, RT_PIECE_MAX in *. lia.
      + (* read failed: inflate_call returns 1 (RT_STOP) *)
        cbv beta iota in GOTP. cbv beta iota. subst a0d.
        apply (implM_eret e MON).
        pose proof UU_inflate_call.icu_s4n_proof as W4. unfold UU_inflate_call.icu_s4n_stmt in W4.
        eapply evt_mono.
        { apply (W4 (wz UU_inflate_call.icu_ret3) sp1 gp tp t0d t1d t2d (wz R) (wz Kr) a1d a2d a3d a4d a5d a6d a7d (wz Qr)
                   s3x (wz EH') (wz EH') s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d ra s0 s1 s2 s3 s4 s5 ub Fd fcd m4
                   lo (-1));
            [exact (L_stk _ _ _ _ _ _ _ ENV4)| lia| exact FC4| lia| exact (L_mi _ _ _ _ _ _ _ ENV4)]. }
        intros msf (-> & STKF).
        unfold Qx. cbv beta iota. apply (implM_eret e MON). apply evt_done.
        eapply (CLOSE false [] EH' st4 m4);
          [ exact FRM4| exact ENV4| exact FR4| exact KP4| rewrite <- HS1; exact AOQ4| exact CE4
          | rewrite MOV1 by lia; exact CM4| | | | exact WE4| exact STKF].
        * replace (EH' - rlen []) with EH' by (unfold rlen; cbn; lia). exact CH4.
        * apply bytes_at_nil. unfold rlen, RT_PIECE_MAX in *. cbn [length Z.of_nat]. lia.
        * unfold rlen, RT_PIECE_MAX in *. cbn [length Z.of_nat]. lia.
    - (* memcmp(q, ebuf + e_off, min(e_have - e_off, k)) *)
      intros q buf' EH' EOFF Kr Qr S5r a1x stx mx t0x t1x t2x a3x a4x a5x a6x a7x t3x t4x t5x t6x Fx fcx
             EK EQr QR QE ES5 EA1 EHB EO0 EHM BL1 BFx FMx Ex FRx KPx AOx CEx CMx CHx FCx WEx.
      assert (QN : q <> []) by (intros H; subst q; unfold rlen in QR; cbn in QR; lia).
      assert (BN : buf' <> []) by (intros H; subst buf'; unfold rlen in BL1; cbn in BL1; lia).
      rewrite (mexpect_file_cmp f (mset_es z r1 (MFile fd eb buf')) fd eb buf' q QN BN eq_refl).
      set (mm := Nat.min (length buf') (length q)).
      assert (EMM : Z.of_nat mm = S5r) by (unfold mm; rewrite ES5, EK; unfold rlen in *; lia).
      destruct (leqb (firstn mm q) (firstn mm buf')) eqn:LQ; [| apply (implM_eabort e MON)].
      apply leqb_trueF in LQ. cbv beta iota.
      assert (OBQ : bytes_at psegs mx Qr (zbytes q)).
      { rewrite EQr. pose proof (OBX mx KPx) as OB.
        pose proof (bytes_at_skipF _ _ _ (Z.to_nat (rlen outb - rlen q)) OB
                      ltac:(rewrite zbytes_lengthF; unfold rlen in *; lia)) as H.
        rewrite <- zbytes_skipnF, <- QE in H.
        replace (addr (m_obuf z r) + Z.of_nat (Z.to_nat (rlen outb - rlen q))) with (addr (m_obuf z r) + (rlen outb - rlen q))
          in H by lia.
        exact H. }
      assert (FQ : Forall (fun x => 0 <= x < 256) q) by (rewrite QE; apply Forall_skipnF; exact FOB).
      apply implM_tt. apply implM_bind'. eapply implM_mono.
      { apply (MEMCMP O2 Qr (addr eb + EOFF) (firstn mm q) (firstn mm buf') ltac:(rewrite LQ; reflexivity)).
        - exact Ex.
        - split; [reflexivity|]. split; [exact EA1|].
          split; [f_equal; rewrite length_firstn; unfold mm in *; lia|].
          split.
          { pose proof (bytes_at_skip_takeF _ _ _ 0 mm OBQ ltac:(lia)) as H.
            replace (Qr + Z.of_nat 0) with Qr in H by lia. rewrite zbytes_firstnF. exact H. }
          split.
          { pose proof (bytes_at_skip_takeF _ _ _ 0 mm BFx ltac:(lia)) as H.
            replace (addr eb + EOFF + Z.of_nat 0) with (addr eb + EOFF) in H by lia. rewrite zbytes_firstnF. exact H. }
          split; [apply Forall_firstnF; exact FQ|]. rewrite <- LQ. apply Forall_firstnF. exact FQ.
        - rewrite HS1. lia.
        - exact AL1.
        - exact FMx. }
      intros [] st5 ms5 POST.
      destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                        & m5 & -> & FRM5 & ENV5 & FRAME5 & KEEP5 & EQ5).
      cbv beta in ENV5, KEEP5, EQ5.
      assert (A0Z : a0d = wz 0).
      { apply bv_eq. rewrite (proj2 EQ5 LQ). rewrite unsigned_lit by lia. reflexivity. }
      subst a0d.
      rewrite ret_pc_even by (unfold UU_inflate_call.icu_ret4; first [lia| reflexivity]).
      pose proof (ao_frame addr env frame client LAWS _ _ _ _ _ _ _ FRAME5) as AO5.
      assert (FR5 : frame c st2 st5 m2 m5 sp1 [(R, R + 320); (MV, MV + 4)]).
      { eapply L_ftr; [exact FRx| eapply L_fmono; [exact FRAME5| lia| intros x _; exact I]]. }
      assert (KP5 : keeps psegs (fp_of addr O2k) m2 m5) by (eapply keeps_trans; [exact KPx| exact (KO2 _ _ KEEP5)]).
      pose proof (wr_at_keeps_r _ mx m5 (addr eb) RT_PIECE_MAX _ _ KEEP5 EBO2 ltac:(lia) ltac:(lia) WEx) as WE5.
      assert (AOQ5 : agree_out Wl (bv_unsigned sp1) m2 m5) by (eapply AOW; [exact AOx| exact AO5| intros x Ho; exact I]).
      assert (FC5 : rw_cells psegs m5 (bv_unsigned sp1) (U_inflate_call.ic_frame ra s0 s1 s2 s3 s4 s5 ub))
        by (eapply ao_carry; [exact AO5| exact FCx| lia| djicF]).
      assert (CE5 : rw_cells psegs m5 (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))])
        by (eapply ao_carry; [exact AO5| exact CEx| lia| djicF]).
      assert (CM5 : rw_cells psegs m5 MV [C4 (wz 1)]) by (eapply ao_carry; [exact AO5| exact CMx| lia| djicF]).
      assert (CH5 : rw_cells psegs m5 (R + 304) [C8 (wz EH'); C8 (wz EOFF)])
        by (eapply ao_carry; [exact AO5| exact CHx| lia| djicF]).
      destruct (eho_split _ _ _ _ CH5) as (CEH5 & CEO5).
      assert (BF5 : bytes_at psegs m5 (addr eb + EOFF) (zbytes buf')).
      { eapply bytes_keepsF; [exact KEEP5| exact BFx|]. intros x Hx. rewrite zbytes_lengthF in Hx.
        apply (in_fp_not_outsideF _ eb RT_PIECE_MAX); [rewrite EO2; left; reflexivity| unfold rlen, RT_PIECE_MAX in *; lia]. }
      rewrite mset_es_twice.
      destruct (Z_lt_ge_dec S5r Kr) as [SLT|SGE].
      + (* more to check: the chunk used up the buffered bytes; round the loop to read *)
        assert (MMB : mm = length buf') by (unfold mm in *; unfold rlen in *; lia).
        assert (SB : skipn mm buf' = []) by (rewrite MMB; apply skipn_all).
        rewrite SB.
        pose proof UU_inflate_call.icu_s5c_proof as W5. unfold UU_inflate_call.icu_s5c_stmt in W5.
        eapply implM_evt.
        { apply (W5 (wz UU_inflate_call.icu_ret4) sp1 gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d s6 s7 s8 s9 s10 s11
                   t3d t4d t5d t6d ra s0 s1 s2 s3 s4 s5 ub (wz EOFF) Fd fcd m5 lo R Kr Qr (addr eb) EH' EOFF S5r fd);
            [exact (L_stk _ _ _ _ _ _ _ ENV5)| lia| exact FC5| lia| lia|
             eapply ao_carry_roF; [exact (ao_trans _ _ _ _ _ _ AOx AO5)| exact (proj1 ESF2)| lia| unfold Wl; djicF]|
             eapply ao_carry_roF; [exact (ao_trans _ _ _ _ _ _ AOx AO5)| exact (proj1 ESEB2)| lia| unfold Wl; djicF]|
             exact CH5| lia| lz| lz| lz| lz| lia| lz| lz| lz| lia| exact (L_mi _ _ _ _ _ _ _ ENV5)]. }
        intros ms6 (m6 & -> & CEO6 & FC6 & STK6 & MU6 & WM6 & MI6).
        destruct (STEPW st5 m5 m6 [(R + 312, R + 320)] ENV5 MU6 WM6 MI6 ltac:(fw1) ltac:(hwt)) as (E6 & FR56 & KP56 & AO56).
        assert (RQ : rlen (skipn mm q) = rlen q - S5r).
        { rewrite <- EMM. unfold rlen. rewrite length_skipn. lia. }
        eapply (IHR (skipn mm q) EH' (Kr - S5r) (Qr + S5r) st5 m6);
          [ rewrite RQ; lia| rewrite RQ; lia| rewrite RQ; lia| | exact FRM5| exact E6
          | eapply L_ftr; [exact FR5| exact FR56]| eapply keeps_trans; [exact KP5| exact KP56]
          | eapply AOW; [exact AOQ5| exact AO56| intros x Ho; unfold Wl in Ho; cbn [outside] in Ho |- *; clear - Ho;
                         repeat split; try exact I; lia]
          | eapply ao_carry; [exact AO56| exact CE5| lia| djicF]| eapply ao_carry; [exact AO56| exact CM5| lia| djicF]
          | apply eho_join; [eapply ao_carry; [exact AO56| exact CEH5| lia| djicF]| exact CEO6]| lia| exact FC6
          | exact (wr_at_transport psegs m5 m6 _ _ WE5 WM6)].
        rewrite RQ. rewrite QE at 1. rewrite skipn_skipn. f_equal. lia.
      + (* the last chunk: e_off += k; inflate_call returns 0 *)
        assert (EMQ : mm = length q) by (unfold mm in *; unfold rlen in *; lia).
        assert (SQ : skipn mm q = []) by (rewrite EMQ; apply skipn_all).
        rewrite SQ.
        destruct f as [|f']; [rewrite mexpect_file_0; apply implM_eunrF|].
        rewrite mexpect_file_nil. apply (implM_eret e MON).
        pose proof UU_inflate_call.icu_s5r_proof as W5. unfold UU_inflate_call.icu_s5r_stmt in W5.
        replace S5r with Kr by lia.
        eapply evt_mono.
        { apply (W5 (wz UU_inflate_call.icu_ret4) sp1 gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d s6 s7 s8 s9 s10
                   s11 t3d t4d t5d t6d ra s0 s1 s2 s3 s4 s5 ub (wz EOFF) Fd fcd m5 lo R Kr Qr EH' EOFF);
            [exact (L_stk _ _ _ _ _ _ _ ENV5)| lia| exact FC5| lia| lia| exact CEO5| lz| lz| lz| lia| lz| lz| lia|
             exact (L_mi _ _ _ _ _ _ _ ENV5)]. }
        intros msf (a1F & a2F & a3F & mF & -> & CEOF & STKF & MUF & WMF & MIF).
        destruct (STEPW st5 m5 mF [(R + 312, R + 320)] ENV5 MUF WMF MIF ltac:(fw1) ltac:(hwt)) as (EF & FR5F & KP5F & AO5F).
        unfold Qx. cbv beta iota. apply (implM_eret e MON). apply evt_done.
        assert (RB : rlen (skipn mm buf') = rlen buf' - Kr) by (unfold rlen in *; rewrite length_skipn; lia).
        eapply (CLOSE true (skipn mm buf') EH' st5 mF);
          [ exact FRM5| exact EF| eapply L_ftr; [exact FR5| exact FR5F]| eapply keeps_trans; [exact KP5| exact KP5F]
          | rewrite <- HS1; eapply AOW; [exact AOQ5| exact AO5F| intros x Ho; unfold Wl in Ho; cbn [outside] in Ho |- *;
                                         clear - Ho; repeat split; try exact I; lia]
          | eapply ao_carry; [exact AO5F| exact CE5| lia| djicF]
          | rewrite MOV1 by lia; eapply ao_carry; [exact AO5F| exact CM5| lia| djicF]
          | | | rewrite RB; lia| exact (wr_at_transport psegs m5 mF _ _ WE5 WMF)| exact STKF].
        * apply eho_join; [eapply ao_carry; [exact AO5F| exact CEH5| lia| djicF]|].
          replace (EH' - rlen (skipn mm buf')) with (EOFF + Kr) by (rewrite RB; lia). exact CEOF.
        * replace (addr eb + EH' - rlen (skipn mm buf')) with (addr eb + EOFF + Z.of_nat mm) by (rewrite RB; lia).
          rewrite zbytes_skipnF. apply bytes_at_skipF; [| rewrite zbytes_lengthF; unfold mm; lia].
          eapply bytes_keepsF; [exact (KW st5 m5 mF _ ENV5 MUF WMF ltac:(fw1))| exact BF5|].
          intros x Hx. rewrite zbytes_lengthF in Hx. apply (in_fp_not_outsideF _ eb RT_PIECE_MAX).
          -- rewrite EO2. left. reflexivity.
          -- unfold rlen, RT_PIECE_MAX in *. lia. }
  (* after inflate: got = 0, or expect's loop *)
  destruct (Z.eq_dec (rlen outb) 0) as [G0|GP].
  - (* got = 0: expect returns at once *)
    assert (OB0 : outb = []) by (destruct outb as [|ob0 ob1]; [reflexivity| unfold rlen in G0; cbn in G0; lia]).
    destruct fuel as [|fuel']; [rewrite mexpect_file_0; apply implM_eunrF|].
    subst outb. rewrite mexpect_file_nil. apply (implM_eret e MON).
    pose proof UU_inflate_call.icu_s2f0_proof as W2. unfold UU_inflate_call.icu_s2f0_stmt in W2.
    eapply evt_mono.
    { apply (W2 (wz UU_inflate_call.icu_ret1) sp1 gp tp t0b t1b t2b a1b a2c a3c a4b a5b a6b a7b s4 s5 s6 s7 s8 s9 s10 s11
               t3b t4b t5b t6b ra s0 s1 s2 s3 s4 s5 ub (wz 0) xmv Fb fcb m2 lo R MV S3 rc (st_out st)
               (st_out st - rlen []) (rlen (m_iin z r) - used) (rlen (m_iin z r)) fd (addr (m_obuf z r)));
        [exact (L_stk _ _ _ _ _ _ _ ENV2)| lia| exact FRC2| exact ICC| exact ICR| lia| unfold rlen; cbn; lia|
         lz| lia| lia| exact (L_mi _ _ _ _ _ _ _ ENV2)]. }
    intros msf (a1f & a2f & a3f & mF & -> & CENF & CMVF & STKF & MUF & WMF & MIF).
    destruct (STEPW st2 m2 mF [(R + 256, R + 260); (MV, MV + 4)] ENV2 MUF WMF MIF ltac:(fw2) ltac:(hwt))
      as (EF & FRF & KPF & AOF).
    unfold Qx. cbv beta iota. apply (implM_eret e MON). apply evt_done.
    rewrite <- (mset_es_same r1 (MFile fd eb buf) ER1).
    eapply (CLOSE true buf EH st2 mF);
      [ exact FRM2| exact EF| exact FRF| exact KPF
      | rewrite <- HS1; eapply ao_sub; [exact AOF| intros x _ Ho; cbn [outside] in Ho |- *; clear - Ho; tauto]
      | exact CENF| | eapply ao_carry; [exact AOF| exact ESHO2| lia| djicF]| | lia
      | exact (wr_at_transport psegs m2 mF _ _ WEB2 WMF)| exact STKF].
    + rewrite (ic_moved_usedF (rlen (m_iin z r)) used USED) in CMVF. unfold moved. unfold rlen in CMVF |- *. exact CMVF.
    + eapply bytes_keepsF; [exact (KW st2 m2 mF _ ENV2 MUF WMF ltac:(fw2))|
                            replace (addr eb + EH - rlen buf) with (addr eb + (EH - rlen buf)) by lia; exact ESB2|].
      intros x Hx. rewrite zbytes_lengthF in Hx. apply (in_fp_not_outsideF _ eb RT_PIECE_MAX).
      * rewrite EO2. left. reflexivity.
      * unfold rlen, RT_PIECE_MAX in *. lia.
  - (* got > 0 *)
    assert (GPOS : 0 < rlen outb) by lia.
    destruct (LOOP fuel) as [LR LC].
    rewrite <- (mset_es_same r1 (MFile fd eb buf) ER1).
    destruct (list_eq_dec Z.eq_dec buf []) as [B0|BN].
    + (* nothing buffered: read *)
      subst buf.
      replace (EH - rlen []) with EH in ESHO2 by (unfold rlen; cbn; lia).
      pose proof UU_inflate_call.icu_s2fr_proof as W2. unfold UU_inflate_call.icu_s2fr_stmt in W2.
      eapply implM_evt.
      { apply (W2 (wz UU_inflate_call.icu_ret1) sp1 gp tp t0b t1b t2b a1b a2c a3c a4b a5b a6b a7b s4 s5 s6 s7 s8 s9 s10 s11
                 t3b t4b t5b t6b ra s0 s1 s2 s3 s4 s5 ub (wz 0) xmv Fb fcb m2 lo R MV S3 rc (st_out st)
                 (st_out st - rlen outb) (rlen (m_iin z r) - used) (rlen (m_iin z r)) fd (addr (m_obuf z r))
                 (addr eb) EH);
          [exact (L_stk _ _ _ _ _ _ _ ENV2)| lia| exact FRC2| exact ICC| exact ICR| lia| lia| lz|
           exact (proj1 (ebf_join _ _ _ _ _ ESEB2 ESHO2))| lz| lz| lia| lia|
           exact (L_mi _ _ _ _ _ _ _ ENV2)]. }
      intros ms3 (m3 & -> & CE3 & CM3 & FC3 & STK3 & MU3 & WM3 & MI3).
      destruct (STEPW st2 m2 m3 [(R + 256, R + 260); (MV, MV + 4)] ENV2 MU3 WM3 MI3 ltac:(fw2) ltac:(hwt))
        as (E3 & FR3 & KP3 & AO3).
      eapply (LR outb EH (st_out st - (st_out st - rlen outb)) (addr (m_obuf z r)) st2 m3);
        [ lia| lia| lia| replace (rlen outb - rlen outb) with 0 by lia; reflexivity| exact FRM2| exact E3| exact FR3| exact KP3
        | eapply ao_sub; [exact AO3| intros x _ Ho; unfold Wl in Ho; cbn [outside] in Ho |- *; clear - Ho; tauto]| exact CE3| exact CM3
        | eapply ao_carry; [exact AO3| exact ESHO2| lia| djicF]| lz| exact FC3
        | exact (wr_at_transport psegs m2 m3 _ _ WEB2 WM3)].
    + (* buffered bytes left: memcmp at once *)
      assert (BL : 1 <= rlen buf) by (destruct buf as [|b0 b1]; [contradiction| unfold rlen; cbn; lia]).
      pose proof UU_inflate_call.icu_s2fc_proof as W2. unfold UU_inflate_call.icu_s2fc_stmt in W2.
      eapply implM_evt.
      { apply (W2 (wz UU_inflate_call.icu_ret1) sp1 gp tp t0b t1b t2b a1b a2c a3c a4b a5b a6b a7b s4 s5 s6 s7 s8 s9 s10 s11
                 t3b t4b t5b t6b ra s0 s1 s2 s3 s4 s5 ub (wz 0) xmv Fb fcb m2 lo R MV S3 rc (st_out st)
                 (st_out st - rlen outb) (rlen (m_iin z r) - used) (rlen (m_iin z r)) fd (addr (m_obuf z r))
                 (addr eb) EH (EH - rlen buf));
          [exact (L_stk _ _ _ _ _ _ _ ENV2)| lia| exact FRC2| exact ICC| exact ICR| lia| lia| lz|
           exact (proj1 (ebf_join _ _ _ _ _ ESEB2 ESHO2))| lz| lz| lz| lia| lia|
           exact (L_mi _ _ _ _ _ _ _ ENV2)]. }
      intros ms3 (m3 & -> & CE3 & CM3 & FC3 & STK3 & MU3 & WM3 & MI3).
      destruct (STEPW st2 m2 m3 [(R + 256, R + 260); (MV, MV + 4)] ENV2 MU3 WM3 MI3 ltac:(fw2) ltac:(hwt))
        as (E3 & FR3 & KP3 & AO3).
      eapply (LC outb buf EH (EH - rlen buf) (st_out st - (st_out st - rlen outb)) (addr (m_obuf z r))
                 (Z.min (EH - (EH - rlen buf)) (st_out st - (st_out st - rlen outb))) (wz (addr eb + (EH - rlen buf)))
                 st2 m3);
        [ lia| lia| lia| replace (rlen outb - rlen outb) with 0 by lia; reflexivity| reflexivity| reflexivity
        | lia| lia| lia| lia| | exact FRM2| exact E3| exact FR3| exact KP3
        | eapply ao_sub; [exact AO3| intros x _ Ho; unfold Wl in Ho; cbn [outside] in Ho |- *; clear - Ho; tauto]| exact CE3| exact CM3
        | eapply ao_carry; [exact AO3| exact ESHO2| lia| djicF]| exact FC3
        | exact (wr_at_transport psegs m2 m3 _ _ WEB2 WM3)].
      eapply bytes_keepsF; [exact (KW st2 m2 m3 _ ENV2 MU3 WM3 ltac:(fw2))| exact ESB2|].
      intros x Hx. rewrite zbytes_lengthF in Hx. apply (in_fp_not_outsideF _ eb RT_PIECE_MAX).
      * rewrite EO2. left. reflexivity.
      * unfold rlen, RT_PIECE_MAX in *. lia.
Qed.

End IcF.
