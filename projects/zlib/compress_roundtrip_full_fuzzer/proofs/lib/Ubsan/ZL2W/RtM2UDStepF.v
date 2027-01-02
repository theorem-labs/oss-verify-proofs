(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2UDStepF — the UBSan twin of           's RtM2DStepF (                ;        ,           ,          
      ruling): deflate_step's contract in streaming-file mode (RtM2UDStepFileDefs.rt_deflate_step_file_spec) at
      RtM2URun's core, over the UBSan walk UU_deflate_step (frame 160 bytes, six locals) and the UBSan contracts of
      file-mode deflate (RtM2UZDefs.rt_deflate_spec_file) and the generic inflate_call (RtM2UICGenDefs.ic_gen_spec).
      Made by a 3-way merge: base = plain RtM2DStep r7 (        ) and theirs = plain RtM2DStepF, both under my
      mechanical UBSan map (           ), mine = RtM2UDStep r7; the UBSan trap premises are [0 < PL], [PL mod 8 = 0]
      (no [0 < PE]: only the whole-file inflate_call asks it).            's text follows.
      The file-mode twin of RtM2DStep (          ,           ;           s1).  What differs from RtM2DStep:
      - the comparison invariant is es_rel at MFile and the caller's [FCMP], whose blocks [Oc] (ebuf) are owned by
        the caller and kept by every call but inflate_call's, which returns the invariant itself;
      - the piece lies in an owned block of the caller (its read buffer), kept by every call;
      - deflate's file-mode contract keeps the totals mod 2 ^ 64; r9 (          ,           ,           s2): it asks
        the input total with the call's input below 2 ^ 64, so the deflate loop carries the input total, with the
        input still to go, up to the entry total plus the piece (the loop invariant), as RtM2DStep carries it up to
        the data offset;
      - inflate_call may return RT_STOP (go = false): deflate_step then returns 1 (segments 4r / 6r).
      RtM2DStep's text follows, deflate_step's own description:
      deflate_step(r, p, n, flush, room): ds.next_in = p, ds.avail_in = n; loop: deflate(&ds, flush) into cbuf with
      room droom(flush, room), checked; the made bytes go to inflate piece by piece (the feed loop, one inflate_call
      per piece and more while inflate has input); then the exit: Z_STREAM_END returns, a break with a marker flush
      drains inflate (inflate_call while inflate's total_out is behind deflate's total_in), a break without one
      returns, else round again.  The calls run at deflate_step's frame (sp - 160); *moved lives in that frame. *)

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
  Ubsan.ZL2W.RtM2URunEnd Ubsan.ZL2W.RtM2URunInit Ubsan.ZL2W.RtM2UIcW Ubsan.ZL2W.RtM2UDStepFileDefs
  Ubsan.ZL2W.RtM2UICGenDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_inflate_call
  Core.ZL2W.U_deflate_step Ubsan.ZL2W.UU_deflate_step.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** deflate_step's UBSan frame (160 bytes) in four parts: the six locals at 0 .. 48, the two ints at 48 and 52, the
    saved registers at 56 (         the plain frame has four locals, so every offset past them is 16 higher) *)
Lemma dsf_split : forall m A l0 l1 l2 l3 l4 l5 m1 m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11,
  rw_cells psegs m A (UU_deflate_step.dsu_frame l0 l1 l2 l3 l4 l5 m1 m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  rw_cells psegs m A [C8 l0; C8 l1; C8 l2; C8 l3; C8 l4; C8 l5] /\ rw_cells psegs m (A + 48) [C4 m1]
  /\ rw_cells psegs m (A + 52) [C4 m2]
  /\ rw_cells psegs m (A + 56) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
                                C8 ra].
Proof.
  intros m A l0 l1 l2 l3 l4 l5 m1 m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 H. unfold UU_deflate_step.dsu_frame in H.
  assert (H' : rw_cells psegs m A ([C8 l0; C8 l1; C8 l2; C8 l3; C8 l4; C8 l5] ++ [C4 m1] ++ [C4 m2]
                                   ++ [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1;
                                       C8 s0; C8 ra])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H']. apply rwc_app in H'. destruct H' as [H2 H'].
  apply rwc_app in H'. destruct H' as [H3 H4]. cbn [cells_size csize] in *.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]|]. split; [eapply rwc_eq; [exact H3| lia]|].
  eapply rwc_eq; [exact H4| lia].
Qed.

Lemma dsf_join : forall m A l0 l1 l2 l3 l4 l5 m1 m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11,
  rw_cells psegs m A [C8 l0; C8 l1; C8 l2; C8 l3; C8 l4; C8 l5] -> rw_cells psegs m (A + 48) [C4 m1] ->
  rw_cells psegs m (A + 52) [C4 m2] ->
  rw_cells psegs m (A + 56) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
                             C8 ra] ->
  rw_cells psegs m A (UU_deflate_step.dsu_frame l0 l1 l2 l3 l4 l5 m1 m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Proof.
  intros m A l0 l1 l2 l3 l4 l5 m1 m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 H1 H2 H3 H4.
  unfold UU_deflate_step.dsu_frame.
  exact (rwc_join _ _ _ _ _ H1 (rwc_join _ _ _ _ _ H2 (rwc_join _ _ _ _ _ H3 H4 ltac:(cbn [cells_size csize]; lia))
           ltac:(cbn [cells_size csize]; lia)) ltac:(cbn [cells_size csize]; lia)).
Qed.

(** the frame's saved registers, as segment 1 stores them *)
Definition dsv (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) : list cell :=
  [C8 s11x; C8 s10x; C8 s9x; C8 s8x; C8 s7x; C8 s6x; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x; C8 s0x; C8 rax].

(** the model's room is the walk's *)
Lemma droom_ds : forall fl room, droom fl room = U_deflate_step.ds_room fl room.
Proof. intros fl room. reflexivity. Qed.

(** the model's stall count is the walk's *)
Lemma stall_ds : forall (mv : bool) st, (if mv then 0 else st + 1) = U_deflate_step.ds_stall (Z.b2z mv) st.
Proof. intros mv st. destruct mv; reflexivity. Qed.

(** a z_stream prefix's first 24 bytes, as next_in / avail_in and the rest *)
Lemma zhead_split : forall m S (a b t : word) p, rw_cells psegs m S [C8 a; C4 b; CB 4 p; C8 t] ->
  rw_cells psegs m S [C8 a; C4 b] /\ rw_cells psegs m (S + 12) [CB 4 p; C8 t].
Proof.
  intros m S a b t p H. assert (H' : rw_cells psegs m S ([C8 a; C4 b] ++ [CB 4 p; C8 t])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H2]. cbn [cells_size csize] in H2.
  split; [exact H1| eapply rwc_eq; [exact H2| lia]].
Qed.

Lemma zhead_join : forall m S (a b t : word) p, rw_cells psegs m S [C8 a; C4 b] ->
  rw_cells psegs m (S + 12) [CB 4 p; C8 t] -> rw_cells psegs m S [C8 a; C4 b; CB 4 p; C8 t].
Proof.
  intros m S a b t p H1 H2. exact (rwc_join _ _ _ _ _ H1 H2 ltac:(cbn [cells_size csize]; lia)).
Qed.

(** a write inside a byte run leaves a byte run *)
Lemma cb_write : forall (m m' : mem) A (n k w : nat) j cs,
  rw_cells psegs m A [CB n j] -> (k + w <= n)%nat -> cells_size cs = w ->
  munch [(A + Z.of_nat k, A + Z.of_nat k + Z.of_nat w)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (A + Z.of_nat k) cs ->
  exists j', rw_cells psegs m' A [CB n j'].
Proof.
  intros m m' A n k w j cs H HK HW MU WM HC.
  pose proof (rwc_cut m A n j 0 k H ltac:(lia)) as Q0. replace (A + Z.of_nat 0) with A in Q0 by lia.
  pose proof (rwc_cut m A n j (k + w) (n - (k + w)) H ltac:(lia)) as Q2.
  assert (Q0' : rw_cells psegs m' A [CB k (firstn k (skipn 0 j))]).
  { eapply rw_cells_transport; [exact Q0| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (Q2' : rw_cells psegs m' (A + Z.of_nat (k + w)) [CB (n - (k + w)) (firstn (n - (k + w)) (skipn (k + w) j))]).
  { eapply rw_cells_transport; [exact Q2| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  pose proof (rwc_join _ _ _ _ _ Q0' (rwc_join _ _ _ _ _ HC Q2' ltac:(rewrite HW; lia))
                ltac:(cbn [cells_size csize]; lia)) as ALL.
  pose proof (rwc_flat _ _ _ ALL) as FL.
  rewrite cells_size_app in FL. cbn [cells_size csize] in FL. rewrite cells_size_app in FL. cbn [cells_size csize] in FL.
  rewrite HW in FL. replace (k + 0 + (w + (n - (k + w) + 0)))%nat with n in FL by lia.
  eexists. exact FL.
Qed.

(** the same, with a second write [F, F + G) below the run (UBSan segment 5l also writes its frame's stall slot) *)
Lemma cb_write2 : forall (m m' : mem) F G A (n k w : nat) j cs,
  rw_cells psegs m A [CB n j] -> (k + w <= n)%nat -> cells_size cs = w -> 0 <= G -> F + G <= A ->
  munch [(F, F + G); (A + Z.of_nat k, A + Z.of_nat k + Z.of_nat w)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (A + Z.of_nat k) cs ->
  exists j', rw_cells psegs m' A [CB n j'].
Proof.
  intros m m' F G A n k w j cs H HK HW HG HF MU WM HC.
  pose proof (rwc_cut m A n j 0 k H ltac:(lia)) as Q0. replace (A + Z.of_nat 0) with A in Q0 by lia.
  pose proof (rwc_cut m A n j (k + w) (n - (k + w)) H ltac:(lia)) as Q2.
  assert (Q0' : rw_cells psegs m' A [CB k (firstn k (skipn 0 j))]).
  { eapply rw_cells_transport; [exact Q0| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
    repeat split; lia. }
  assert (Q2' : rw_cells psegs m' (A + Z.of_nat (k + w)) [CB (n - (k + w)) (firstn (n - (k + w)) (skipn (k + w) j))]).
  { eapply rw_cells_transport; [exact Q2| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
    repeat split; lia. }
  pose proof (rwc_join _ _ _ _ _ Q0' (rwc_join _ _ _ _ _ HC Q2' ltac:(rewrite HW; lia))
                ltac:(cbn [cells_size csize]; lia)) as ALL.
  pose proof (rwc_flat _ _ _ ALL) as FL.
  rewrite cells_size_app in FL. cbn [cells_size csize] in FL. rewrite cells_size_app in FL. cbn [cells_size csize] in FL.
  rewrite HW in FL. replace (k + 0 + (w + (n - (k + w) + 0)))%nat with n in FL by lia.
  eexists. exact FL.
Qed.

(** a kept range keeps its cells *)
Lemma rwc_keeps : forall V (m m' : mem) A cs, keeps psegs V m m' -> rw_cells psegs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> ~ outside V x) -> rw_cells psegs m' A cs.
Proof.
  intros V m m' A cs K [[Hwf Hb] Hw] H. split; [split; [exact Hwf|]|].
  - eapply bytes_keeps; [exact K| exact Hb|]. rewrite (cells_bytes_length cs Hwf). exact H.
  - destruct Hw as (Ha & Hn & Hw). split; [lia|]. split; [lia|]. intros i Hi.
    destruct (K (wa (A + i))) as [_ W]; [rewrite wa_unsigned by lia; apply H; lia|]. apply W. apply Hw. exact Hi.
Qed.

(** a z_stream prefix as next_in, the rest of its first 24 bytes, next_out / avail_out, and the tail *)
Lemma zpub4_split : forall m S nin ain tin nout aout tout p1 p2,
  rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2) ->
  rw_cells psegs m S [C8 (wz nin)] /\ rw_cells psegs m (S + 8) [C4 (wz ain); CB 4 p1; C8 (wz tin)]
  /\ rw_cells psegs m (S + 24) [C8 (wz nout); C4 (wz aout)] /\ rw_cells psegs m (S + 36) [CB 4 p2; C8 (wz tout)].
Proof.
  intros m S nin ain tin nout aout tout p1 p2 H. destruct (zpub_split _ _ _ _ _ _ _ _ _ _ H) as (Ha & Hb & Hc).
  assert (Ha' : rw_cells psegs m S ([C8 (wz nin)] ++ [C4 (wz ain); CB 4 p1; C8 (wz tin)])) by exact Ha.
  apply rwc_app in Ha'. destruct Ha' as [H1 H2]. cbn [cells_size csize] in H2.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]|]. split; [exact Hb| exact Hc].
Qed.

Lemma zpub4_join : forall m S nin ain tin nout aout tout p1 p2,
  rw_cells psegs m S [C8 (wz nin)] -> rw_cells psegs m (S + 8) [C4 (wz ain); CB 4 p1; C8 (wz tin)] ->
  rw_cells psegs m (S + 24) [C8 (wz nout); C4 (wz aout)] -> rw_cells psegs m (S + 36) [CB 4 p2; C8 (wz tout)] ->
  rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2).
Proof.
  intros m S nin ain tin nout aout tout p1 p2 H1 H2 H3 H4. apply zpub_join; [| exact H3| exact H4].
  exact (rwc_join _ _ _ _ _ H1 H2 ltac:(cbn [cells_size csize]; lia)).
Qed.

(** deflate's break test, false *)
Lemma brk_false : forall a b c, negb a && b && negb c = false -> a = true \/ b = false \/ c = true.
Proof. intros a b c H. destruct a, b, c; cbn in H; try discriminate; auto. Qed.

Ltac djds := cbn [disjoint_from app cells_size csize zpub UU_deflate_step.dsu_frame]; repeat split; lia.

Section DStepF.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable zstk : rt_zcallee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Variable icstk : Z.
(** the caller's comparison invariant and its blocks (streaming-file mode: ebuf), with their two laws *)
Variable FCMP : mrun z -> St -> mem -> Z -> Prop.
Variable Oc : list (ptr * Z).
Hypothesis FSTAB : fcmp_stable z addr FCMP Oc.
Hypothesis FHOME : fcmp_home z FCMP Oc.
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
(** writes in the free stack, in client ranges and in the owned blocks keep [env]; the client ranges are the frame *)
Hypothesis L_cwl : forall c s m m' O sp tp lo (Xc : list (Z * Z)),
  env c s m O sp tp lo -> Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) Xc ->
  munch ((lo, bv_unsigned sp) :: Xc ++ fp_of addr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp Xc.
(** the owned blocks are writable *)
(* r-R (          ,           ;           s1): L_owr ("every owned block is writable") left this Section: it is false
   at the round-trip instance; cbuf's writability is in the run's cells (RtM2URun.rcells) instead *)
(** the caller's own frame (between a callee's sp and the caller's entry sp) is client memory *)
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
(** a frame sheds client intervals that lie in the free stack below its sp *)
Hypothesis L_fdrop2 : forall c s s' m m' sp X1 X2, frame c s s' m m' sp (X1 ++ X2) ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo
                             /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X2) ->
  frame c s s' m m' sp X1.
Hypothesis DEFLATE : rt_deflate_spec_file z addr env frame client zstk dsr dsown.
(** inflate_call at the file-mode comparison invariant, writing only the comparison's blocks *)
Hypothesis IC : ic_gen_spec e z addr env frame client dsr isr dsown isown icstk
  (fun r s m R => es_rel addr (m_es z r) 0 m R /\ FCMP r s m R) [] Oc.
(** the C's step index wraps at 2^64, and so does RtLoop's istep *)
Lemma ISTEP : forall pl k, istep pl k
  = nth (Z.to_nat ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl))) (p_i pl) (mkStep 1 1 RZ_NO_FLUSH).
Proof. intros. reflexivity. Qed.
Hypothesis HDS : 0 <= zstk ZDeflate /\ 0 <= icstk /\ 160 + zstk ZDeflate <= hstk HDeflateStep
  /\ 160 + icstk <= hstk HDeflateStep.

Local Notation rcore := (rcore_c z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

(** What holds for the whole call: the caller's entry (its env, owning [Ob] = the comparison's blocks [Oc] and the
    rest, among them the block holding the piece [exp] at [PE]; the run as client memory), the plan, and the call's
    bounds. *)
Definition dsfix (c : Cl) (s00 : St) (m00 : mem) (sp tp : word) (lo : Z) (Ob : list (ptr * Z)) (pl : rt_plan)
    (R PL PE : Z) (exp : list Z) (r0 : mrun z) : Prop :=
  env c s00 m00 (Ob ++ rown r0) sp tp lo /\ plan_ok pl /\ Forall (fun x => 0 <= x < 256) exp
  /\ (exists (Ob' : list (ptr * Z)) (pb : ptr) (kb : Z), Ob = Oc ++ Ob' /\ In (pb, kb) Ob'
        /\ addr pb <= PE /\ PE + rlen exp <= addr pb + kb /\ bytes_at psegs m00 PE (zbytes exp))
  /\ client c s00 sp R RT_RUN
  /\ bv_unsigned sp <= R /\ bv_unsigned sp <= PL /\ PE + rlen exp < 2 ^ 64
  /\ R + RT_RUN <= 2 ^ 64 /\ PL + 432 <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R)
  /\ 0 <= PE /\ lo + hstk HDeflateStep <= bv_unsigned sp /\ bv_unsigned sp mod 16 = 0
  (* UBSan: the walk's trap premises (       ; file mode: no [0 < PE], which only the whole-file inflate_call asks) *)
  /\ R mod 8 = 0 /\ iflush_ok pl /\ 0 < PL /\ PL mod 8 = 0.

(** What holds between deflate_step's segments (its frame at sp - 160 pushed): the env at the entry sp, the frame
    so far, the run's core and comparison invariant, the plan, the caller's blocks other than the comparison's kept
    since the entry (so the piece's bytes too), the frame's cells, inflate's total_out.  UBSan: six 8-byte locals
    (sp - 160: spare, flush - 1, flush = Z_FINISH, &r->ds, the deflate stall count, the moved flag), then the two
    *moved ints. *)
Definition dsi (c : Cl) (s00 : St) (m00 : mem) (sp tp : word) (lo : Z) (Ob : list (ptr * Z)) (pl : rt_plan)
    (R PL PE : Z) (exp : list Z) (l0 l1 l2 l3 l4 l5 x1 x2 : word) (sv : list cell) (r : mrun z) (s : St) (m : mem)
    : Prop :=
  env c s m (Ob ++ rown r) sp tp lo
  /\ frame c s00 s m00 m sp [(R, R + RT_RUN)]
  /\ rcore r s m R PL /\ es_rel addr (m_es z r) 0 m R /\ FCMP r s m R
  /\ plan_cellsU m PL pl /\ (forall Ob' : list (ptr * Z), Ob = Oc ++ Ob' -> keeps psegs (fp_of addr Ob') m00 m)
  /\ (exists j : list byte, rw_cells psegs m R [CB 320 j])
  /\ rw_cells psegs m (bv_unsigned sp - 160) [C8 l0; C8 l1; C8 l2; C8 l3; C8 l4; C8 l5]
  /\ rw_cells psegs m (bv_unsigned sp - 160 + 48) [C4 x1]
  /\ rw_cells psegs m (bv_unsigned sp - 160 + 52) [C4 x2]
  /\ rw_cells psegs m (bv_unsigned sp - 160 + 56) sv /\ Z.of_nat (cells_size sv) = 104
  /\ 0 <= zc_itout z (m_is z r) < 2 ^ 64.

Lemma dsfix_sp : forall c s00 m00 sp tp lo Ob pl R PL PE exp r0, dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  0 <= lo /\ lo + 160 <= bv_unsigned sp /\ bv_unsigned sp < 2 ^ 64
  /\ bv_unsigned (wz (bv_unsigned sp - 160)) = bv_unsigned sp - 160.
Proof.
  intros c s00 m00 sp tp lo Ob pl R PL PE exp r0 (E00 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LOB & _ & _ & _ & _ & _).
  pose proof LAWS as (_ & L_stk & _). pose proof (L_stk _ _ _ _ _ _ _ E00) as (LO0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPRG. unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  pose proof HDS as (_ & HI0 & _ & HI1).
  split; [lia|]. split; [lia|]. split; [lia|]. apply unsigned_lit. lia.
Qed.

Lemma rwc4_rw : forall m A (x : word), rw_cells psegs m A [C4 x] ->
  forall a, A <= a < A + 4 -> wview psegs m (wa a) <> None /\ exists b, mrd psegs m (wa a) = Some b.
Proof. intros m A x H a Ha. apply (rwc_rw m A [C4 x] H). cbn [cells_size csize]. lia. Qed.

Lemma fin_fp_not_outside : forall (O : list (ptr * Z)) p n x, In (p, n) O -> addr p <= x < addr p + n ->
  ~ outside (fp_of addr O) x.
Proof.
  intros O p n x HI Hx Ho. apply (proj1 (outside_In _ x) Ho (addr p) (addr p + n)); [| exact Hx].
  unfold fp_of. apply in_map_iff. exists (p, n). split; [reflexivity| exact HI].
Qed.

(** the comparison invariant moves with its cells in the run record (R + 264 .. R + 320) and the comparison's
    blocks [Oc] *)
Lemma cmpf_xport : forall (r r' : mrun z) (s s' : St) (m m' : mem) (R : Z),
  es_rel addr (m_es z r) 0 m R -> FCMP r s m R -> m_es z r' = m_es z r ->
  (forall (A : Z) (cs : list cell), rw_cells psegs m A cs -> R + 264 <= A ->
     A + Z.of_nat (cells_size cs) <= R + 320 -> rw_cells psegs m' A cs) ->
  keeps psegs (fp_of addr Oc) m m' ->
  es_rel addr (m_es z r') 0 m' R /\ FCMP r' s' m' R.
Proof.
  intros r r' s s' m m' R ES FC EES CX K.
  pose proof FSTAB as FS. unfold fcmp_stable in FS. pose proof FHOME as FH. unfold fcmp_home in FH.
  split; [| exact (FS r r' s s' m m' R FC EES K)].
  rewrite EES. destruct (m_es z r) as [exp off|fd eb buf] eqn:ME; cbn [es_rel] in ES |- *.
  - destruct ES as (C1 & C2 & HR).
    split; [apply CX; [exact C1| lia| cbn [cells_size csize]; lia]|].
    split; [apply CX; [exact C2| lia| cbn [cells_size csize]; lia]| exact HR].
  - destruct ES as (H & C1 & C2 & B & HR).
    exists H. split; [apply CX; [exact C1| lia| cbn [cells_size csize]; lia]|].
    split; [apply CX; [exact C2| lia| cbn [cells_size csize]; lia]|].
    split; [| exact HR].
    pose proof (FH r s m R fd eb buf FC ME) as HO.
    eapply bytes_keeps; [exact K| exact B|]. intros x Hx. rewrite zbytes_length in Hx.
    apply (fin_fp_not_outside Oc eb RT_PIECE_MAX x HO). unfold rlen in *. lia.
Qed.

(** the piece's bytes, in an owned block, are kept by whatever keeps that block *)
Lemma home_kept : forall V (O : list (ptr * Z)) (m m' : mem) pb kb PE (exp : list Z),
  keeps psegs V m m' -> (forall y, In y (fp_of addr O) -> In y V) -> In (pb, kb) O ->
  addr pb <= PE -> PE + rlen exp <= addr pb + kb ->
  bytes_at psegs m PE (zbytes exp) -> bytes_at psegs m' PE (zbytes exp).
Proof.
  intros V O m m' pb kb PE exp K INC IN H1 H2 B.
  eapply bytes_keeps; [eapply keeps_incl; [exact K| exact INC]| exact B|].
  intros y Hy. rewrite zbytes_length in Hy. apply (fin_fp_not_outside O pb kb y IN). unfold rlen in *. lia.
Qed.

(** the caller's blocks other than the comparison's, kept since the entry, stay kept across a step that keeps them *)
Lemma kd_step : forall (Ob Ob' : list (ptr * Z)) (m00 m m1 : mem) V,
  Ob = Oc ++ Ob' -> (forall Ob'' : list (ptr * Z), Ob = Oc ++ Ob'' -> keeps psegs (fp_of addr Ob'') m00 m) ->
  keeps psegs V m m1 -> (forall y, In y (fp_of addr Ob') -> In y V) ->
  forall Ob'' : list (ptr * Z), Ob = Oc ++ Ob'' -> keeps psegs (fp_of addr Ob'') m00 m1.
Proof.
  intros Ob Ob' m00 m m1 V EOB KD K INC Ob'' EOB''. rewrite EOB in EOB''. apply app_inv_head in EOB''. subst Ob''.
  eapply keeps_trans; [exact (KD Ob' EOB)| eapply keeps_incl; [exact K| exact INC]].
Qed.

(** inflate_call(r, &moved) from deflate_step's frame: *moved is the frame's slot 48 ([site]) or 52; the call keeps
    every frame cell but that slot, the plan, the data and cbuf's bytes. *)
Lemma ds_ic : forall (fuel : nat) (Qc : bool * bool * mrun z -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp gp tp : word) (lo : Z) (Ob : list (ptr * Z)) (pl : rt_plan) (R PL PE : Z)
    (exp : list Z) (r0 : mrun z) (l0 l1 l2 l3 l4 l5 x1 x2 : word) (sv : list cell) (r : mrun z) (s : St) (m : mem)
    (site : bool) (RA : Z) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 x2 sv r s m ->
  m_end z r = false -> frm0 fc -> 0 <= RA < 2 ^ 64 -> RA mod 2 = 0 ->
  (forall (go mv : bool) (r' : mrun z) (s' : St) (m' : mem)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5
       (if site then wz (Z.b2z mv) else x1) (if site then x2 else wz (Z.b2z mv)) sv r' s' m' ->
     frm0 fc' -> m_ds z r' = m_ds z r -> m_din z r' = m_din z r -> m_cbuf z r' = m_cbuf z r ->
     m_obuf z r' = m_obuf z r -> m_ik z r' = S (m_ik z r) -> (m_iin z r = [] -> m_iin z r' = []) ->
     keeps psegs [(addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX)] m m' ->
     keeps psegs [(R + 8, R + 120)] m m' ->
     Qc (go, mv, r') s'
       (MS (mkR (wz RA) (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' s0 s1 (wz (if go then 0 else 1)) a1' a2' a3' a4'
                a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz RA) fc' None m' (seg_rom psegs))) ->
  implM psegs (minflate_call e z pl fuel r) s Qc
    (MS (mkR (wz RA) (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 s0 s1 (wz R)
             (wz (bv_unsigned sp - 160 + if site then 48 else 52)) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz rtu_inflate_call_entry) fc None m (seg_rom psegs)).
Proof.
  intros fuel Qc c s00 m00 sp gp tp lo Ob pl R PL PE exp r0 l0 l1 l2 l3 l4 l5 x1 x2 sv r s m site RA
    t0 t1 t2 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc FIX DSI MEND FRM RAR RAE KQ.
  destruct FIX as (E00 & POK & FEXP & CLE0 & CLR0 & SPR & SPP & PEB & RRB & PLB & RPL & PE0 & LOB & SPA & RA8 & IFL & PLP & PLA8).
  destruct CLE0 as (Ob' & pb & kb & EOB & INB & HB1 & HB2 & DA0). subst Ob.
  destruct DSI as (E & FR & RC & ES & EW & PC & DA & (j320 & J) & FL03 & FX1 & FX2 & FSV & SVZ & HIO).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof HDS as (HZ0 & HI0 & HZ1 & HI1).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0. pose proof STK0 as (LO0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPRG. unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  assert (HS1 : bv_unsigned (wz (bv_unsigned sp - 160)) = bv_unsigned sp - 160) by (apply unsigned_lit; lia).
  assert (AL1 : bv_unsigned (wz (bv_unsigned sp - 160)) mod 16 = 0) by (rewrite HS1; Z.div_mod_to_equations; lia).
  set (sp1 := wz (bv_unsigned sp - 160)) in *.
  set (MV := bv_unsigned sp - 160 + (if site then 48 else 52)).
  assert (MVR : bv_unsigned sp - 160 + 48 <= MV <= bv_unsigned sp - 160 + 52) by (unfold MV; destruct site; lia).
  assert (CMV : exists xmv : word, rw_cells psegs m MV [C4 xmv]) by (unfold MV; destruct site; eexists; eassumption).
  unfold RT_RUN in *.
  eapply implM_mono.
  { apply (IC Ob' pl fuel r R PL MV).
    - eapply call_env; [exact LAWS| exact E| rewrite HS1; lia].
    - split; [reflexivity|]. split; [reflexivity|].
      split; [exact RC|]. split; [split; [exact ES| exact EW]|]. split; [exact PC|]. split; [exact POK|].
      split; [exact IFL|]. split; [constructor|]. split; [constructor|].
      split; [exact MEND|].
      split; [exists j320; exact J|]. split; [exact CMV|].
      split; [eapply L_cmono; [eapply L_cstate; exact CLR0| rewrite HS1; lia]|].
      split; [eapply L_cown; [exact E| rewrite HS1; lia| lia]|].
      split; [rewrite HS1; lia|]. split; [unfold RT_RUN; lia|]. split; [unfold RT_RUN; lia|].
      split; [lia|]. split; [exact PLB|]. split; [unfold RT_RUN; exact RPL|].
      split; [exact RA8|]. split; [exact PLP|]. split; [exact PLA8|].
      clear -SPA; unfold MV; destruct site; cbv beta iota; Z.div_mod_to_equations; lia.
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM. }
  intros [[go mv] r'] s' ms' POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m' & -> & FRM' & ENV' & FRAME' & KEEP' & (A0 & RC' & (ES' & EW') & CMV' & (j' & J')
                    & EDS & EDIN & ECB & EOB & EIK & EII & HIO')).
  cbn [fst snd] in *. subst a0b. unfold RT_RUN in *.
  rewrite ret_pc_even by lia.
  (* the frame region keeps its stack; the env comes back to the entry sp *)
  assert (STK1 : stk psegs m (bv_unsigned sp1) (bv_unsigned sp))
    by exact (proj2 (stk_split psegs m lo (bv_unsigned sp1) (bv_unsigned sp) STK0 ltac:(rewrite HS1; lia))).
  assert (STK1' : stk psegs m' (bv_unsigned sp1) (bv_unsigned sp)).
  { eapply stk_call; [exact LAWS| exact STK1| exact FRAME'|]. intros a Ha Hn.
    assert (Hm : MV <= a < MV + 4).
    { rewrite HS1 in Ha. destruct (Z_lt_le_dec a MV); destruct (Z_lt_le_dec a (MV + 4));
        try lia; (exfalso; apply Hn; cbn [outside]; split; [lia| split; [lia| exact I]]). }
    exact (rwc4_rw _ _ _ CMV' a Hm). }
  assert (E' : env c s' m' ((Oc ++ Ob') ++ rown r') sp tp lo).
  { eapply (ret_env addr env frame client LAWS); [exact ENV'| exact E00| rewrite HS1; lia| exact STK1']. }
  assert (DXR : forall A n, MV + 4 <= A -> A + n <= R -> disjoint_from [(R, R + 320); (MV, MV + 4)] A n).
  { intros A n H1 H2. cbn [disjoint_from]. repeat split; lia. }
  apply KQ; [| exact FRM'| exact EDS| exact EDIN| exact ECB| exact EOB| exact EIK| exact EII| |].
  2:{ eapply keeps_incl; [exact KEEP'|]. intros y Hy. destruct Hy as [<-|[]]. right.
      unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity|].
      rewrite !in_app_iff. right. right. left. reflexivity. }
  2:{ eapply keeps_incl; [exact KEEP'|]. intros y Hy. destruct Hy as [<-|[]]. left. reflexivity. }
  split; [exact E'|].
  split.
  { eapply L_ftr; [exact FR|].
    eapply (L_fdrop2 _ _ _ _ _ _ [(R, R + RT_RUN)] [(MV, MV + 4)]).
    - eapply L_fmono; [exact FRAME'| rewrite HS1; lia| intros x Hx; unfold RT_RUN; exact Hx].
    - exists s, m, ((Oc ++ Ob') ++ rown r), sp, tp, lo. split; [exact E|].
      constructor; [cbn [fst snd]; lia| constructor]. }
  split; [exact RC'|]. split; [exact ES'|]. split; [exact EW'|].
  split; [eapply (plan_cellsU_carry addr env frame client LAWS); [exact FRAME'| exact PC| rewrite HS1; lia|];
          cbn [disjoint_from]; repeat split; lia|].
  split.
  { eapply kd_step; [reflexivity| exact DA| exact KEEP'|].
    intros y Hy. cbn [In]. right. rewrite !fp_of_app', !in_app_iff. tauto. }
  split; [exists j'; exact J'|].
  assert (MVS : MV = bv_unsigned sp - 160 + (if site then 48 else 52)) by reflexivity.
  clearbody MV.
  split; [eapply (carry addr env frame client LAWS); [exact FRAME'| exact FL03| rewrite HS1; lia|];
          cbn [disjoint_from cells_size csize]; repeat split; lia|].
  destruct site; cbv iota in MVS; rewrite MVS in CMV'.
  - split; [exact CMV'|].
    split; [eapply (carry addr env frame client LAWS); [exact FRAME'| exact FX2| rewrite HS1; lia|];
            cbn [disjoint_from cells_size csize]; repeat split; lia|].
    split; [eapply (carry addr env frame client LAWS); [exact FRAME'| exact FSV| rewrite HS1; lia|];
            cbn [disjoint_from]; rewrite SVZ; repeat split; lia|].
    split; [exact SVZ| exact HIO'].
  - split; [eapply (carry addr env frame client LAWS); [exact FRAME'| exact FX1| rewrite HS1; lia|];
            cbn [disjoint_from cells_size csize]; repeat split; lia|].
    split; [exact CMV'|].
    split; [eapply (carry addr env frame client LAWS); [exact FRAME'| exact FSV| rewrite HS1; lia|];
            cbn [disjoint_from]; rewrite SVZ; repeat split; lia|].
    split; [exact SVZ| exact HIO'].
Qed.

(** segment 3f's write (is.next_in, is.avail_in) keeps the invariant, with inflate's input now [x] at [P] in cbuf *)
Lemma dsi_s3f : forall c s00 m00 (sp tp : word) lo Ob pl R PL PE exp r0 l0 l1 l2 l3 l4 l5 x1 x2 sv r s m m1 (x : list Z) P,
  dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 x2 sv r s m ->
  rw_cells psegs m1 (R + 120) [C8 (wz P); C4 (wz (rlen x))] ->
  munch [(R + 120, R + 132)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
  bytes_at psegs m1 P (zbytes x) -> Forall (fun y => 0 <= y < 256) x ->
  addr (m_cbuf z r) <= P -> P + rlen x <= addr (m_cbuf z r) + RT_PIECE_MAX -> rlen x < 2 ^ 31 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 x2 sv (mset_iin z r x) s m1.
Proof.
  intros c s00 m00 sp tp lo Ob pl R PL PE exp r0 l0 l1 l2 l3 l4 l5 x1 x2 sv r s m m1 x P FIX DSI ZH MU WM MI BX FXR PL0 PL1 RX.
  destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (LO0 & LOS & SPR & HS1).
  pose proof FIX as (E00 & POK & FEXP & CLE0 & CLR0 & SPRR & SPP & PEB & RRB & PLB & RPL & PE0 & LOB & SPA & RA8 & IFL & PLP & PLA8).
  pose proof CLE0 as (Ob' & pb & kb & EOBh & INB & HB1 & HB2 & DA0).
  destruct DSI as (E & FR & RC & ES & EW & PC & DA & (j & J) & FL03 & FX1 & FX2 & FSV & SVZ & HIO).
  destruct RC as (RCL & DS & IS).
  destruct RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (nin & o2 & q2 & p2 & p2' & C2 & BIN & FIN & LIN) & C3 & RDIN
                   & RIIN & BOK & WCB & WOB).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof HDS as (HZ0 & HI0 & HZ1 & HI1).
  unfold RT_RUN in *.
  assert (CL12 : client c s sp (R + 120) 12) by (eapply L_csub; [eapply L_cstate; exact CLR0| lia| lia| lia]).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E CL12) as SEP.
  assert (FC : Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) [(R + 120, R + 132)]).
  { constructor; [cbn [fst snd]; replace (R + 132 - (R + 120)) with 12 by lia; exact CL12| constructor]. }
  assert (MU' : munch ((lo, bv_unsigned sp) :: [(R + 120, R + 132)] ++ fp_of addr (Ob ++ rown r)) m m1).
  { eapply munch_weaken; [| exact MU]. intros y Hy. cbn [outside app] in *. destruct Hy as (_ & Hy & _).
    split; [exact Hy| exact I]. }
  destruct (L_cwl c s m m1 (Ob ++ rown r) sp tp lo [(R + 120, R + 132)] E FC MU' WM MI) as [E1 FRW].
  assert (APO : apart_iv [(R + 120, R + 132)] (fp_of addr (Ob ++ rown r))).
  { constructor; [| constructor]. eapply Forall_impl; [| exact SEP]. intros [l h] H; cbn [fst snd] in *; lia. }
  pose proof (keeps_of_munch _ _ _ _ MU WM APO) as KM.
  split; [exact E1|].
  split.
  { eapply L_ftr; [exact FR|]. eapply L_fmono; [exact FRW| lia|].
    intros y Hy. cbn [outside] in *. unfold RT_RUN in *. destruct Hy as [Hy _]. split; [lia| exact I]. }
  split.
  { split; [|split].
    - cbn [m_iin m_is m_ds m_din m_cbuf m_obuf m_ik m_end mset_iin].
      split; [eapply rw_cells_transport; [exact C0| exact MU| exact WM| djds]|].
      split; [exists n1, o1, q1, p1, p1'; eapply rw_cells_transport; [exact C1| exact MU| exact WM| djds]|].
      split.
      { destruct (zpub_split _ _ _ _ _ _ _ _ _ _ C2) as (Z2a & Z2b & Z2c).
        destruct (zhead_split _ _ _ _ _ _ Z2a) as (_ & Z2t).
        exists P, o2, q2, p2, p2'. split; [|split; [exact BX| split; [exact FXR| right; split; [exact PL0| exact PL1]]]].
        apply zpub_join.
        - apply zhead_join; [exact ZH| eapply rw_cells_transport; [exact Z2t| exact MU| exact WM| djds]].
        - eapply rw_cells_transport; [exact Z2b| exact MU| exact WM| djds].
        - eapply rw_cells_transport; [exact Z2c| exact MU| exact WM| djds]. }
      split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM| djds]|].
      split; [exact RDIN|]. split; [exact RX| split; [exact BOK|
        split; [exact (wr_at_transport psegs m m1 _ _ WCB WM)| exact (wr_at_transport psegs m m1 _ _ WOB WM)]]].
    - eapply DSR_K; [exact DS|]. eapply keeps_of_munch; [exact MU| exact WM|].
      constructor; [| constructor]. constructor; [cbn [fst snd]; lia|].
      eapply incl_Forall; [| exact (Forall_inv APO)].
      unfold rown_c. rewrite !fp_of_app'. intros y Hy. rewrite !in_app_iff. tauto.
    - eapply ISR_K; [exact IS|]. eapply keeps_of_munch; [exact MU| exact WM|].
      constructor; [| constructor]. constructor; [cbn [fst snd]; lia|].
      eapply incl_Forall; [| exact (Forall_inv APO)].
      unfold rown_c. rewrite !fp_of_app'. intros y Hy. rewrite !in_app_iff. tauto. }
  assert (CXa : forall (A : Z) (cs : list cell), rw_cells psegs m A cs -> R + 264 <= A ->
                  A + Z.of_nat (cells_size cs) <= R + 320 -> rw_cells psegs m1 A cs).
  { intros A cs HC HA1 HA2. eapply rw_cells_transport; [exact HC| exact MU| exact WM|].
    cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Ka : keeps psegs (fp_of addr Oc) m m1).
  { eapply keeps_incl; [exact KM|]. intros y Hy. rewrite EOBh, !fp_of_app', !in_app_iff. tauto. }
  destruct (cmpf_xport r (mset_iin z r x) s s m m1 R ES EW eq_refl CXa Ka) as [ES1 EW1].
  split; [exact ES1|]. split; [exact EW1|].
  split; [eapply plan_cellsU_xport; [exact PC| exact MU| exact WM|]; cbn [disjoint_from]; split; [lia| exact I]|].
  split.
  { eapply kd_step; [exact EOBh| exact DA| exact KM|].
    intros y Hy. rewrite EOBh, !fp_of_app', !in_app_iff. tauto. }
  split.
  { eapply (cb_write m m1 R 320 120 12 j [C8 (wz P); C4 (wz (rlen x))]); [exact J| lia| reflexivity| | exact WM| exact ZH].
    eapply munch_weaken; [| exact MU]. intros y Hy. cbn [outside] in *. destruct Hy as [Hy _].
    split; [lia| exact I]. }
  split; [eapply rw_cells_transport; [exact FL03| exact MU| exact WM| djds]|].
  split; [eapply rw_cells_transport; [exact FX1| exact MU| exact WM| djds]|].
  split; [eapply rw_cells_transport; [exact FX2| exact MU| exact WM| djds]|].
  split; [eapply rw_cells_transport; [exact FSV| exact MU| exact WM|]; cbn [disjoint_from]; rewrite SVZ;
          split; [lia| exact I]|].
  split; [exact SVZ| exact HIO].
Qed.

(** inflate_call's step in the plan, at the C's index (ik mod 2^64) mod ni *)
Lemma istep_slot2 : forall m PL pl (k : nat), plan_cellsU m PL pl -> plan_ok pl ->
  ro_cells psegs m (PL + 24 * ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl)) + 240) [C8 (wz (st_in (istep pl k)))]
  /\ ro_cells psegs m (PL + 40) [C4 (wz (Z.of_nat (p_ni pl)))] /\ step_ok (istep pl k) /\ (1 <= p_ni pl <= 8)%nat.
Proof.
  intros m PL pl k (_ & _ & PNI & _ & PI) (_ & NI & _ & IOK & _).
  pose proof (Z.mod_pos_bound (Z.of_nat k mod 2 ^ 64) (Z.of_nat (p_ni pl)) ltac:(lia)) as MB.
  set (ix := Z.to_nat ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl))).
  assert (IXE : Z.of_nat ix = (Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl)) by (unfold ix; rewrite Z2Nat.id; lia).
  assert (KM : (ix < 8)%nat) by lia.
  pose proof (PI _ (conj (Nat.le_0_l _) KM)) as H. unfold step_cells in H.
  rewrite ISTEP. fold ix.
  assert (H' : rw_cells psegs m (PL + 240 + 24 * Z.of_nat ix)
                 ([C8 (wz (st_in (nth ix (p_i pl) dflt_step)))]
                  ++ [C8 (wz (st_out (nth ix (p_i pl) dflt_step))); C4 (wz (st_flush (nth ix (p_i pl) dflt_step)))]))
    by exact H.
  apply rwc_app in H'. destruct H' as [HI _].
  split; [eapply roc_eq; [exact (proj1 HI)| lia]|]. split; [exact (proj1 PNI)|].
  split; [apply IOK; exact KM| exact NI].
Qed.

(** ** The feed loop: from its head, the made bytes [rest] (at cbuf + FED) not yet fed, inflate's stall count [STF],
    and whether deflate ended ([RET] = 1) *)
Definition feed_stmt (f : nat) : Prop :=
  forall (Qf : bool * mrun z -> St -> machine_state -> Prop) (c : Cl) (s00 : St) (m00 : mem) (sp gp tp : word) (lo : Z)
    (Ob : list (ptr * Z)) (pl : rt_plan) (R PL PE : Z) (exp : list Z) (r0 : mrun z) (FL B4 STD : Z)
    (l0 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
    (r : mrun z) (s : St) (m : mem) (rest : list Z) (RET FED RM STF AOUT MV9 MADE : Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1 x2
    (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r s m ->
  frm0 fc -> 0 <= FED -> FED + rlen rest = MADE -> MADE <= RM <= RT_PIECE_MAX ->
  bytes_at psegs m (addr (m_cbuf z r) + FED) (zbytes rest) -> Forall (fun x => 0 <= x < 256) rest ->
  - 2 ^ 31 <= RET < 2 ^ 31 -> 0 <= STF <= RT_STALL_MAX ->
  (RET <> 1 -> forall (r' : mrun z) (s' : St) (m' : mem) (x1' : word) (STF' : Z)
       (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1' x2
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_iin z r' = [] ->
     m_ds z r' = m_ds z r -> m_din z r' = m_din z r -> m_cbuf z r' = m_cbuf z r -> m_obuf z r' = m_obuf z r ->
     keeps psegs [(R + 8, R + 120)] m m' ->
     Qf (true, r') s'
       (MS (mkR ra' (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' (wz R) (wz FL) a0' a1' a2' a3' a4' a5' a6' a7'
                (wz STF') (wz RET) (wz MADE) (wz RM) (wz MADE) (wz 1) (wz AOUT)
                (wz (UU_deflate_step.dsu_nz (addr (m_cbuf z r)))) (wz 1023) (wz (addr (m_cbuf z r))) t3' t4' t5' t6') F' (wz UU_deflate_step.dsu_exit) fc' None m' (seg_rom psegs))) ->
  (RET = 1 -> forall (r' : mrun z) (s' : St) (m' : mem) (x1' : word)
       (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1' x2
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_end z r' = true -> m_iin z r' = [] ->
     m_ds z r' = m_ds z r -> m_din z r' = m_din z r -> m_cbuf z r' = m_cbuf z r -> m_obuf z r' = m_obuf z r ->
     keeps psegs [(R + 8, R + 120)] m m' ->
     Qf (true, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 0) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  (forall (r' : mrun z) (s' : St) (m' : mem) (x1' : word)
       (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1' x2
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_ds z r' = m_ds z r ->
     Qf (false, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 1) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  implM psegs (minflate_feed e z pl f r rest STF (RET =? 1)) s Qf
    (MS (mkR ra (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7
             (wz STF) (wz RET) (wz FED) (wz RM) (wz MADE) (wz 1) (wz AOUT)
             (wz (UU_deflate_step.dsu_nz (addr (m_cbuf z r)))) (wz 1023) (wz (addr (m_cbuf z r)))
             t3 t4 t5 t6) F (wz UU_deflate_step.dsu_feed) fc None m (seg_rom psegs)).

(** the feed site's inflate_call, then back to the head (segment 4g) *)
Lemma feed_ic : forall f, feed_stmt f ->
  forall (Qf : bool * mrun z -> St -> machine_state -> Prop) (c : Cl) (s00 : St) (m00 : mem) (sp gp tp : word) (lo : Z)
    (Ob : list (ptr * Z)) (pl : rt_plan) (R PL PE : Z) (exp : list Z) (r0 : mrun z) (FL B4 STD : Z)
    (l0 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
    (r : mrun z) (s : St) (m : mem) (rest : list Z) (RET FED RM STF AOUT MV9 MADE : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1 x2
    (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r s m ->
  frm0 fc -> m_end z r = false -> 0 <= FED -> FED + rlen rest = MADE -> MADE <= RM <= RT_PIECE_MAX ->
  bytes_at psegs m (addr (m_cbuf z r) + FED) (zbytes rest) -> Forall (fun x => 0 <= x < 256) rest ->
  - 2 ^ 31 <= RET < 2 ^ 31 -> 0 <= STF <= RT_STALL_MAX ->
  (RET <> 1 -> forall (r' : mrun z) (s' : St) (m' : mem) (x1' : word) (STF' : Z)
       (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1' x2
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_iin z r' = [] ->
     m_ds z r' = m_ds z r -> m_din z r' = m_din z r -> m_cbuf z r' = m_cbuf z r -> m_obuf z r' = m_obuf z r ->
     keeps psegs [(R + 8, R + 120)] m m' ->
     Qf (true, r') s'
       (MS (mkR ra' (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' (wz R) (wz FL) a0' a1' a2' a3' a4' a5' a6' a7'
                (wz STF') (wz RET) (wz MADE) (wz RM) (wz MADE) (wz 1) (wz AOUT)
                (wz (UU_deflate_step.dsu_nz (addr (m_cbuf z r)))) (wz 1023) (wz (addr (m_cbuf z r))) t3' t4' t5' t6') F' (wz UU_deflate_step.dsu_exit) fc' None m' (seg_rom psegs))) ->
  (RET = 1 -> forall (r' : mrun z) (s' : St) (m' : mem) (x1' : word)
       (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1' x2
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_end z r' = true -> m_iin z r' = [] ->
     m_ds z r' = m_ds z r -> m_din z r' = m_din z r -> m_cbuf z r' = m_cbuf z r -> m_obuf z r' = m_obuf z r ->
     keeps psegs [(R + 8, R + 120)] m m' ->
     Qf (true, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 0) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  (forall (r' : mrun z) (s' : St) (m' : mem) (x1' : word)
       (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1' x2
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_ds z r' = m_ds z r ->
     Qf (false, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 1) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  implM psegs
    (e_bind e (minflate_call e z pl f r)
       (fun x => match x with
                 | (go, moved, r') =>
                     if negb go then e_ret e (false, r')
                     else let stall' := if moved then 0 else STF + 1 in
                          if RT_STALL_MAX <? stall' then e_abort e
                          else minflate_feed e z pl f r' rest stall' (RET =? 1)
                 end)) s Qf
    (MS (mkR (wz UU_deflate_step.dsu_ret2) (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 (wz R) (wz FL) (wz R)
             (wz (bv_unsigned sp - 160 + 48)) a2 a3 a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM) (wz MADE) (wz 1) (wz AOUT)
             (wz (UU_deflate_step.dsu_nz (addr (m_cbuf z r)))) (wz 1023) (wz (addr (m_cbuf z r))) t3 t4 t5 t6)
        F (wz rtu_inflate_call_entry) fc None m (seg_rom psegs)).
Proof.
  intros f IH Qf c s00 m00 sp gp tp lo Ob pl R PL PE exp r0 FL B4 STD l0 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x
    s10x s11x r s m rest RET FED RM STF AOUT MV9 MADE t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    FIX DSI FRM MEND HF0 HFR HMR BR FRR RRET RST KX KE KS.
  apply (implM_ebind e MON).
  eapply (ds_ic f) with (site := true); [exact FIX| exact DSI| exact MEND| exact FRM| unfold UU_deflate_step.dsu_ret2; lia|
    unfold UU_deflate_step.dsu_ret2; reflexivity|].
  intros go mv r' s' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' DSI' FRM' EDS EDIN ECB EOB EIK EII
    KCB KDS.
  cbv iota in DSI'.
  destruct go.
  2:{ (* inflate_call returned RT_STOP: segment 4r returns 1 *)
      cbv beta iota zeta. cbn [negb]. cbv iota. apply (implM_eret e MON).
      destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (LO0 & LOS & SPR & HS1).
      pose proof DSI' as (E' & FR' & RC' & ES' & EW' & PC' & DA' & J' & FL03 & FX1 & FX2 & FSV & SVZ & HIO').
      pose proof LAWS as (L_mi & L_stk & _).
      pose proof (L_stk _ _ _ _ _ _ _ E') as STK'.
      pose proof UU_deflate_step.dsu_s4r_proof as W. unfold UU_deflate_step.dsu_s4r_stmt in W.
      eapply evt_mono.
      { apply (W (wz UU_deflate_step.dsu_ret2) (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' (wz R) (wz FL)
                 a1' a2' a3' a4' a5' a6' a7' (wz STF) (wz RET) (wz FED) (wz RM) (wz MADE) (wz 1)
                 (wz AOUT) (wz (UU_deflate_step.dsu_nz (addr (m_cbuf z r)))) (wz 1023) (wz (addr (m_cbuf z r)))
                 t3' t4' t5' t6'
                 l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) (wz (Z.b2z mv)) x2 rax s0x s1x s2x s3x s4x s5x
                 s6x s7x s8x s9x s10x s11x F' fc' m' lo 1).
        - rewrite HS1. exact (proj1 (stk_split psegs m' lo (bv_unsigned sp - 160) (bv_unsigned sp) STK' ltac:(lia))).
        - rewrite HS1. lia.
        - rewrite HS1. apply dsf_join; [exact FL03| exact FX1| exact FX2| exact FSV].
        - lia.
        - lia.
        - exact (L_mi _ _ _ _ _ _ _ E'). }
      intros ms' (-> & _).
      replace (wz (bv_unsigned (wz (bv_unsigned sp - 160)) + 160)) with sp
        by (rewrite HS1; replace (bv_unsigned sp - 160 + 160) with (bv_unsigned sp) by lia;
            symmetry; apply Z_to_bv_bv_unsigned).
      eapply KS; [exact DSI'| exact FRM'| exact EDS]. }
  cbv beta iota zeta. cbn [negb].
  rewrite (stall_ds mv STF).
  destruct (Z.ltb_spec RT_STALL_MAX (U_deflate_step.ds_stall (Z.b2z mv) STF)) as [OV|OK];
    [apply (implM_eabort e MON)|].
  (* segment 4g: the stall count, back to the head *)
  pose proof DSI' as (E' & FR' & RC' & ES' & EW' & PC' & DA' & J' & FL03 & FX1 & FX2 & FSV & SVZ & HIO').
  pose proof UU_deflate_step.dsu_s4g_proof as W4. unfold UU_deflate_step.dsu_s4g_stmt in W4.
  eapply implM_evt.
  { apply (W4 (wz UU_deflate_step.dsu_ret2) (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7'
             t3' t4' t5' t6' l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
             s9x s10x s11x F' fc' m' R FL (addr (m_cbuf z r)) RET FED RM STF AOUT MADE (Z.b2z mv)).
    - destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (_ & _ & _ & HS1). rewrite HS1.
      apply dsf_join; [exact FL03| exact FX1| exact FX2| exact FSV].
    - destruct mv; cbn; lia.
    - unfold RT_STALL_MAX in *. lia.
    - intros H0. destruct mv; cbn in H0; [discriminate|]. unfold U_deflate_step.ds_stall, RT_STALL_MAX in *. cbn in OK.
      lia. }
  intros ms3 (a0c & ->).
  rewrite <- ECB.
  eapply IH; [exact FIX| exact DSI'| exact FRM'| exact HF0| exact HFR| exact HMR| |exact FRR| exact RRET|
              unfold RT_STALL_MAX in *; destruct mv; unfold U_deflate_step.ds_stall in *; cbn in *; lia| | |].
  - rewrite ECB. eapply bytes_keeps; [exact KCB| exact BR|]. intros x Hx. rewrite zbytes_length in Hx.
    intros Hn. cbn [outside] in Hn. destruct Hn as [Hn _]. apply Hn. unfold RT_PIECE_MAX, rlen in *. lia.
  - intros NE r'' s'' m'' x1'' STF'' ra'' t0'' t1'' t2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6''
      F'' fc'' D'' FR'' EI'' ED'' EDI'' EC'' EO'' KD''.
    rewrite ECB. eapply KX; [exact NE| exact D''| exact FR''| exact EI''| congruence| congruence| congruence|
      congruence| eapply keeps_trans; [exact KDS| exact KD'']].
  - intros EQ r'' s'' m'' x1'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc'' D'' FR''
      EE'' EI'' ED'' EDI'' EC'' EO'' KD''.
    eapply KE; [exact EQ| exact D''| exact FR''| exact EE''| exact EI''| congruence| congruence| congruence|
      congruence| eapply keeps_trans; [exact KDS| exact KD'']].
  - intros r'' s'' m'' x1'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc'' D'' FR''
      ED''.
    eapply KS; [exact D''| exact FR''| congruence].
Qed.

Theorem ds_feed : forall f, feed_stmt f.
Proof.
  induction f as [|f IH].
  { unfold feed_stmt. intros. cbn [minflate_feed]. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. }
  unfold feed_stmt at 1.
  intros Qf c s00 m00 sp gp tp lo Ob pl R PL PE exp r0 FL B4 STD l0 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x
    s11x r s m rest RET FED RM STF AOUT MV9 MADE ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    FIX DSI FRM HF0 HFR HMR BR FRR RRET RST KX KE KS.
  destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (LO0 & LOS & SPR & HS1).
  pose proof FIX as (E00 & POK & FEXP & CLE0 & CLR0 & SPRR & SPP & PEB & RRB & PLB & RPL & PE0 & LOB & SPA & RA8 & IFL & PLP & PLA8).
  pose proof CLE0 as (Ob' & pb & kb & EOBh & INB & HB1 & HB2 & DA0).
  pose proof DSI as (E & FR & RC & ES & EW & PC & DA & J & FL03 & FX1 & FX2 & FSV & SVZ & HIO).
  pose proof RC as (RCL & DS & IS).
  destruct RCL as (C0 & _ & (nin & o2 & q2 & p2 & p2' & C2 & BIN & FIN & LIN) & C3 & RDIN & RIIN & BOK).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK.
  assert (STK1 : stk psegs m lo (bv_unsigned (wz (bv_unsigned sp - 160)))).
  { rewrite HS1. exact (proj1 (stk_split psegs m lo (bv_unsigned sp - 160) (bv_unsigned sp) STK ltac:(lia))). }
  pose proof (zpub_reads _ _ _ _ _ _ _ _ _ _ C2) as (AINC & _ & _). replace (R + 120 + 8) with (R + 128) in AINC by lia.
  destruct (c3_split _ _ _ _ _ _ C3) as (CCB & COB & CIK & CEN).
  replace (R + 232 + 16) with (R + 248) in CIK by lia. replace (R + 232 + 24) with (R + 256) in CEN by lia.
  assert (FRC : rw_cells psegs m (bv_unsigned (wz (bv_unsigned sp - 160)))
                  (UU_deflate_step.dsu_frame l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1 x2 rax s0x s1x s2x s3x s4x s5x
                     s6x s7x s8x s9x s10x s11x)).
  { rewrite HS1. apply dsf_join; [exact FL03| exact FX1| exact FX2| exact FSV]. }
  unfold RT_RUN in RRB, RPL. unfold bufs_ok, RT_PIECE_MAX in BOK. unfold RT_PIECE_MAX in HMR. unfold RT_STALL_MAX in RST.
  cbn [minflate_feed].
  destruct (m_iin z r) as [|b0 iin'] eqn:EIIN.
  - destruct rest as [|b rest'].
    + (* nothing left to feed *)
      assert (FEM : FED = MADE) by (change (rlen (@nil Z)) with 0 in HFR; lia).
      try rewrite EIIN in AINC. change (rlen (@nil Z)) with 0 in AINC.
      cbv beta iota zeta. rewrite ?EIIN. cbn [is_nil andb].
      destruct (Z.eqb_spec RET 1) as [R1|R1]; cbn [negb orb].
      * subst RET. destruct (m_end z r) eqn:EEND; cbn [orb].
        -- (* deflate and inflate both ended: return (segment 3e) *)
           apply (implM_eret e MON).
           pose proof UU_deflate_step.dsu_s3e_proof as W. unfold UU_deflate_step.dsu_s3e_stmt in W.
           try rewrite EEND in CEN.
           eapply evt_mono.
           { apply (W ra (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x
                      s11x F fc m lo R FL (addr (m_cbuf z r)) FED RM STF AOUT MADE 1).
             all: first [exact STK1| exact FRC| exact AINC| exact FEM| exact (proj1 CEN)| exact (L_mi _ _ _ _ _ _ _ E)|
                         (rewrite HS1; lia)| lia]. }
           intros ms' (-> & _).
           replace (wz (bv_unsigned (wz (bv_unsigned sp - 160)) + 160)) with sp
             by (rewrite HS1; replace (bv_unsigned sp - 160 + 160) with (bv_unsigned sp) by lia;
                 symmetry; apply Z_to_bv_bv_unsigned).
           eapply KE; [reflexivity| exact DSI| exact FRM| exact EEND| exact EIIN| reflexivity| reflexivity|
                       reflexivity| reflexivity| apply keeps_of_eq; intros; reflexivity].
        -- (* inflate not ended: on to inflate_call (segment 3c) *)
           pose proof UU_deflate_step.dsu_s3c_proof as W. unfold UU_deflate_step.dsu_s3c_stmt in W.
           try rewrite EEND in CEN.
           eapply implM_evt.
           { apply (W ra (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
                      R FL (addr (m_cbuf z r)) FED RM STF AOUT MADE).
             all: first [exact AINC| exact FEM| exact (proj1 CEN)| lia]. }
           intros ms1 ->. rewrite HS1.
           eapply (feed_ic f IH) with (RET := 1); [exact FIX| exact DSI| exact FRM| exact EEND| exact HF0| exact HFR|
             unfold RT_PIECE_MAX; exact HMR| exact BR| exact FRR| exact RRET| unfold RT_STALL_MAX; exact RST|
             exact KX| exact KE| exact KS].
      * (* deflate not ended: the loop's exit (segment 3x) *)
        apply (implM_eret e MON).
        pose proof UU_deflate_step.dsu_s3x_proof as W. unfold UU_deflate_step.dsu_s3x_stmt in W.
        eapply evt_mono.
        { apply (W ra (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
                   R FL (addr (m_cbuf z r)) RET FED RM STF AOUT MADE).
          all: first [exact AINC| exact FEM| exact R1| lia]. }
        intros ms' ->. rewrite FEM.
        eapply KX; [exact R1| exact DSI| exact FRM| exact EIIN| reflexivity| reflexivity| reflexivity| reflexivity|
                    apply keeps_of_eq; intros; reflexivity].
    + (* the next piece goes in (segment 3f) *)
      cbv beta iota zeta.
      destruct (istep_slot2 m PL pl (m_ik z r) PC POK) as (SLI & SNI & (SINR & _ & _) & NIR).
      assert (RLP : 1 <= rlen (b :: rest')) by (unfold rlen; cbn [length]; lia).
      set (piece := Z.min (st_in (istep pl (m_ik z r))) (rlen (b :: rest'))) in *.
      assert (PR : 1 <= piece <= rlen (b :: rest')) by (unfold piece; lia).
      destruct (Z.to_nat piece) as [|kk] eqn:EPK; [lia|].
      cbn [m_iin m_end mset_iin firstn is_nil andb].
      destruct (m_end z r) eqn:EEND; [apply (implM_eabort e MON)|].
      try rewrite EEND in CEN.
      pose proof UU_deflate_step.dsu_s3f_proof as W. unfold UU_deflate_step.dsu_s3f_stmt in W.
      pose proof C2 as C2'. destruct (zpub_split _ _ _ _ _ _ _ _ _ _ C2') as (Z2a & _ & _).
      destruct (zhead_split _ _ _ _ _ _ Z2a) as (ZH0 & _).
      try rewrite EIIN in ZH0. change (rlen (@nil Z)) with 0 in ZH0.
      rewrite <- (wz_mod (Z.of_nat (m_ik z r))) in CIK.
      pose proof (Z.mod_pos_bound (Z.of_nat (m_ik z r)) (2 ^ 64) ltac:(lia)) as IKR.
      eapply implM_evt.
      { apply (W ra (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x
                 (wz nin) F fc m lo R FL (addr (m_cbuf z r)) RET FED RM STF AOUT MADE PL
                 (Z.of_nat (m_ik z r) mod 2 ^ 64) (Z.of_nat (p_ni pl)) (st_in (istep pl (m_ik z r)))).
        all: first [exact STK1| exact FRC| exact (proj1 C0)| exact (proj1 CIK)| exact SNI| exact SLI| exact ZH0|
                    exact (proj1 CEN)| exact (L_mi _ _ _ _ _ _ _ E)| (rewrite HS1; lia)| lia]. }
      intros ms1 (m1 & -> & ZIN & FR1 & STK1' & MU1 & WM1 & MI1).
      assert (EPC : Z.min (st_in (istep pl (m_ik z r))) (MADE - FED) = piece) by (unfold piece; f_equal; lia).
      rewrite EPC in ZIN |- *. rewrite HS1.
      set (x := firstn (S kk) (b :: rest')).
      assert (LX : rlen x = piece).
      { unfold x, rlen. rewrite length_firstn. rewrite <- EPK. unfold rlen in PR. lia. }
      assert (CBA : R + 120 + 12 <= addr (m_cbuf z r) \/ addr (m_cbuf z r) + 65536 <= R + 120).
      { pose proof (L_csep _ _ _ _ _ _ _ _ _ E
                      (L_csub c s sp R RT_RUN (R + 120) 12 (L_cstate c s00 s sp R RT_RUN CLR0)
                         ltac:(lia) ltac:(unfold RT_RUN; lia) ltac:(lia))) as SEP.
        rewrite Forall_forall in SEP. specialize (SEP (addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX)).
        cbn [fst snd] in SEP. unfold RT_PIECE_MAX in SEP. apply SEP.
        unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity|].
        unfold rown_c. rewrite !in_app_iff. right. right. right. left. reflexivity. }
      assert (BR1 : bytes_at psegs m1 (addr (m_cbuf z r) + FED) (zbytes (b :: rest'))).
      { eapply bytes_at_transport; [exact BR| exact MU1|]. rewrite zbytes_length. cbn [disjoint_from].
        unfold rlen in *. split; [lia| exact I]. }
      assert (DSI1 : dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) x1 x2
                       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) (mset_iin z r x) s m1).
      { eapply dsi_s3f; [exact FIX| exact DSI| rewrite LX; exact ZIN| exact MU1| exact WM1| exact MI1| | | | | ].
        - unfold x. rewrite zbytes_firstn.
          pose proof (bytes_at_skip_take m1 (addr (m_cbuf z r) + FED) (zbytes (b :: rest')) 0 (S kk) BR1
                        ltac:(lia)) as H. cbn [skipn] in H. replace (addr (m_cbuf z r) + FED + Z.of_nat 0)
                        with (addr (m_cbuf z r) + FED) in H by lia. exact H.
        - exact (Forall_firstn' _ _ _ FRR).
        - lia.
        - unfold RT_PIECE_MAX. lia.
        - lia. }
      assert (KM1 : keeps psegs [(R + 8, R + 120)] m m1).
      { eapply keeps_of_munch; [exact MU1| exact WM1|]. constructor; [constructor; [cbn [fst snd]; lia| constructor]|
          constructor]. }
      eapply (feed_ic f IH) with (r := mset_iin z r x) (rest := skipn (S kk) (b :: rest')) (FED := piece + FED);
        [exact FIX| exact DSI1| exact FRM| exact EEND| lia| | unfold RT_PIECE_MAX; lia| |
        exact (Forall_skipn' _ _ _ FRR)| exact RRET| unfold RT_STALL_MAX; lia| | |].
      3:{ intros NE rq sq mq x1q STFq raq t0q t1q t2q a0q a1q a2q a3q a4q a5q a6q a7q t3q t4q t5q t6q Fq fcq Dq FRq
            EIq EDq EDIq ECq EOq KDq.
          eapply KX; [exact NE| exact Dq| exact FRq| exact EIq| exact EDq| exact EDIq| exact ECq| exact EOq|
            eapply keeps_trans; [exact KM1| exact KDq]]. }
      3:{ intros EQ rq sq mq x1q t0q t1q t2q a1q a2q a3q a4q a5q a6q a7q t3q t4q t5q t6q Fq fcq Dq FRq EEq EIq EDq EDIq
            ECq EOq KDq.
          eapply KE; [exact EQ| exact Dq| exact FRq| exact EEq| exact EIq| exact EDq| exact EDIq| exact ECq| exact EOq|
            eapply keeps_trans; [exact KM1| exact KDq]]. }
      3:{ intros rq sq mq x1q t0q t1q t2q a1q a2q a3q a4q a5q a6q a7q t3q t4q t5q t6q Fq fcq Dq FRq EDq.
          eapply KS; [exact Dq| exact FRq| exact EDq]. }
      * rewrite <- EPK. rewrite rlen_skipn by lia. lia.
      * cbn [m_cbuf mset_iin]. rewrite zbytes_skipn.
        replace (addr (m_cbuf z r) + (piece + FED)) with (addr (m_cbuf z r) + FED + Z.of_nat (S kk)) by lia.
        apply bytes_at_skip; [exact BR1|]. rewrite zbytes_length. unfold rlen in PR. lia.
  - (* inflate still has input (segment 3i) *)
    cbv beta iota zeta. rewrite ?EIIN. cbn [is_nil andb].
    destruct (m_end z r) eqn:EEND; [apply (implM_eabort e MON)|].
    try rewrite EEND in CEN.
    pose proof UU_deflate_step.dsu_s3i_proof as W. unfold UU_deflate_step.dsu_s3i_stmt in W.
    eapply implM_evt.
    { apply (W ra (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
               R FL (addr (m_cbuf z r)) RET FED RM STF AOUT MADE (rlen (b0 :: iin'))).
      all: first [exact AINC| exact (proj1 CEN)| (try rewrite EIIN in RIIN; unfold rlen in *; cbn [length] in *; lia)|
                  lia]. }
    intros ms1 ->. rewrite HS1.
    eapply (feed_ic f IH); [exact FIX| exact DSI| exact FRM| exact EEND| exact HF0| exact HFR|
      unfold RT_PIECE_MAX; exact HMR| exact BR| exact FRR| exact RRET| unfold RT_STALL_MAX; exact RST| exact KX| exact KE| exact KS].
Qed.

(** ** The drain loop: from the drain site's return (inflate_call returned 0, *moved2 = [MV2], the stall count [S1]
    before its update) *)
Definition drain_stmt (f : nat) : Prop :=
  forall (Qr : bool * mrun z -> St -> machine_state -> Prop) (c : Cl) (s00 : St) (m00 : mem) (sp gp tp : word) (lo : Z)
    (Ob : list (ptr * Z)) (pl : rt_plan) (R PL PE : Z) (exp : list Z) (r0 : mrun z) (l0 l1 l2 l3 l4 l5 x1 : word) (MV2 S1 : Z)
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
    (r : mrun z) (s : St) (m : mem)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 (wz MV2)
    (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r s m ->
  frm0 fc -> 0 <= MV2 <= 1 -> 0 <= S1 < 2 ^ 31 -> U_deflate_step.ds_stall MV2 S1 <= RT_STALL_MAX ->
  0 <= zc_dtin z (m_ds z r) < 2 ^ 64 -> m_iin z r = [] ->
  (forall (r' : mrun z) (s' : St) (m' : mem) (x2' : word)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 x2'
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> zc_itout z (m_is z r') = zc_dtin z (m_ds z r') -> m_iin z r' = [] ->
     m_ds z r' = m_ds z r -> m_din z r' = m_din z r -> m_cbuf z r' = m_cbuf z r -> m_obuf z r' = m_obuf z r ->
     Qr (true, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 0) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  (forall (r' : mrun z) (s' : St) (m' : mem) (x2' : word)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 x2'
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_ds z r' = m_ds z r ->
     Qr (false, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 1) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  implM psegs (minflate_drain e z pl f r (U_deflate_step.ds_stall MV2 S1)) s Qr
    (MS (mkR ra (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 (wz R) (wz S1) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz 1023)
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz UU_deflate_step.dsu_ret3) fc None m (seg_rom psegs)).

(** the run's two totals, as the drain reads them *)
Lemma totals_cells : forall r s m R PL,
  rcore r s m R PL -> 0 <= zc_itout z (m_is z r) < 2 ^ 64 ->
  ro_cells psegs m (R + 160) [C8 (wz (zc_itout z (m_is z r)))] /\ ro_cells psegs m (R + 24) [C8 (wz (zc_dtin z (m_ds z r)))]
  /\ ro_cells psegs m (R + 256) [C4 (wz (Z.b2z (m_end z r)))] /\ 0 <= zc_itout z (m_is z r) < 2 ^ 64.
Proof.
  intros r s m R PL ((_ & (n1 & o1 & q1 & p1 & p1' & C1) & (nin & o2 & q2 & p2 & p2' & C2 & _) & C3 & _) & _ & _)
    HIO.
  pose proof (zpub_reads _ _ _ _ _ _ _ _ _ _ C1) as (_ & DTI & _).
  pose proof (zpub_reads _ _ _ _ _ _ _ _ _ _ C2) as (_ & _ & ITO).
  destruct (c3_split _ _ _ _ _ _ C3) as (_ & _ & _ & CEN).
  split; [eapply roc_eq; [exact ITO| lia]|]. split; [eapply roc_eq; [exact DTI| lia]|].
  split; [eapply roc_eq; [exact (proj1 CEN)| lia]| exact HIO].
Qed.

Lemma drain_ic : forall f, drain_stmt f ->
  forall (Qr : bool * mrun z -> St -> machine_state -> Prop) (c : Cl) (s00 : St) (m00 : mem) (sp gp tp : word) (lo : Z)
    (Ob : list (ptr * Z)) (pl : rt_plan) (R PL PE : Z) (exp : list Z) (r0 : mrun z) (l0 l1 l2 l3 l4 l5 x1 x2 : word) (ST : Z)
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
    (r : mrun z) (s : St) (m : mem)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 x2
    (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r s m ->
  frm0 fc -> m_end z r = false -> 0 <= ST < 2 ^ 31 -> 0 <= zc_dtin z (m_ds z r) < 2 ^ 64 -> m_iin z r = [] ->
  (forall (r' : mrun z) (s' : St) (m' : mem) (x2' : word)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 x2'
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> zc_itout z (m_is z r') = zc_dtin z (m_ds z r') -> m_iin z r' = [] ->
     m_ds z r' = m_ds z r -> m_din z r' = m_din z r -> m_cbuf z r' = m_cbuf z r -> m_obuf z r' = m_obuf z r ->
     Qr (true, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 0) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  (forall (r' : mrun z) (s' : St) (m' : mem) (x2' : word)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 x2'
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_ds z r' = m_ds z r ->
     Qr (false, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 1) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  implM psegs
    (e_bind e (minflate_call e z pl f r)
       (fun x => match x with
                 | (go, moved, r') =>
                     if negb go then e_ret e (false, r')
                     else let stall' := if moved then 0 else ST + 1 in
                          if RT_STALL_MAX <? stall' then e_abort e else minflate_drain e z pl f r' stall'
                 end)) s Qr
    (MS (mkR (wz UU_deflate_step.dsu_ret3) (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 (wz R) (wz ST) (wz R)
             (wz (bv_unsigned sp - 160 + 52)) a2 a3 a4 a5 a6 a7 (wz 1023) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rtu_inflate_call_entry) fc None m (seg_rom psegs)).
Proof.
  intros f IH Qr c s00 m00 sp gp tp lo Ob pl R PL PE exp r0 l0 l1 l2 l3 l4 l5 x1 x2 ST rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
    s9x s10x s11x r s m t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    FIX DSI FRM MEND RST RDT RII KR KS.
  apply (implM_ebind e MON).
  eapply (ds_ic f) with (site := false); [exact FIX| exact DSI| exact MEND| exact FRM| unfold UU_deflate_step.dsu_ret3; lia|
    unfold UU_deflate_step.dsu_ret3; reflexivity|].
  intros go mv r' s' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' DSI' FRM' EDS EDIN ECB EOB EIK EII
    KCB KDS.
  cbv iota in DSI'.
  destruct go.
  2:{ (* inflate_call returned RT_STOP: segment 6r returns 1 *)
      cbv beta iota zeta. cbn [negb]. cbv iota. apply (implM_eret e MON).
      destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (LO0 & LOS & SPR & HS1).
      pose proof DSI' as (E' & FR' & RC' & ES' & EW' & PC' & DA' & J' & FL03 & FX1 & FX2 & FSV & SVZ & HIO').
      pose proof LAWS as (L_mi & L_stk & _).
      pose proof (L_stk _ _ _ _ _ _ _ E') as STK'.
      pose proof UU_deflate_step.dsu_s6r_proof as W. unfold UU_deflate_step.dsu_s6r_stmt in W.
      eapply evt_mono.
      { apply (W (wz UU_deflate_step.dsu_ret3) (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' (wz R) (wz ST)
                 a1' a2' a3' a4' a5' a6' a7' (wz 1023) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                 l0 l1 l2 l3 l4 l5 x1 (wz (Z.b2z mv)) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                 s9x s10x s11x F' fc' m' lo 1).
        - rewrite HS1. exact (proj1 (stk_split psegs m' lo (bv_unsigned sp - 160) (bv_unsigned sp) STK' ltac:(lia))).
        - rewrite HS1. lia.
        - rewrite HS1. apply dsf_join; [exact FL03| exact FX1| exact FX2| exact FSV].
        - lia.
        - lia.
        - exact (L_mi _ _ _ _ _ _ _ E'). }
      intros ms' (-> & _).
      replace (wz (bv_unsigned (wz (bv_unsigned sp - 160)) + 160)) with sp
        by (rewrite HS1; replace (bv_unsigned sp - 160 + 160) with (bv_unsigned sp) by lia;
            symmetry; apply Z_to_bv_bv_unsigned).
      eapply KS; [exact DSI'| exact FRM'| exact EDS]. }
  cbv beta iota zeta. cbn [negb].
  rewrite (stall_ds mv ST).
  destruct (Z.ltb_spec RT_STALL_MAX (U_deflate_step.ds_stall (Z.b2z mv) ST)) as [OV|OK];
    [apply (implM_eabort e MON)|].
  eapply IH; [exact FIX| exact DSI'| exact FRM'| destruct mv; cbn; lia| exact RST| exact OK| rewrite EDS; exact RDT|
    exact (EII RII)| |].
  intros r'' s'' m'' x2'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc'' D'' FR'' EQ''
    EI'' ED'' EDI'' EC'' EO''.
  eapply KR; [exact D''| exact FR''| exact EQ''| exact EI''| congruence| congruence| congruence| congruence].
  intros r'' s'' m'' x2'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc'' D'' FR'' ED''.
  eapply KS; [exact D''| exact FR''| congruence].
Qed.

Theorem ds_drain : forall f, drain_stmt f.
Proof.
  induction f as [|f IH].
  { unfold drain_stmt. intros. cbn [minflate_drain]. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. }
  unfold drain_stmt at 1.
  intros Qr c s00 m00 sp gp tp lo Ob pl R PL PE exp r0 l0 l1 l2 l3 l4 l5 x1 MV2 S1 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x
    s10x s11x r s m ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    FIX DSI FRM RMV RS1 RSS RDT RII KR KS.
  destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (LO0 & LOS & SPR & HS1).
  pose proof FIX as (E00 & POK & FEXP & CLE0 & CLR0 & SPRR & SPP & PEB & RRB & PLB & RPL & PE0 & LOB & SPA & RA8 & IFL & PLP & PLA8).
  pose proof CLE0 as (Ob' & pb & kb & EOBh & INB & HB1 & HB2 & DA0).
  pose proof DSI as (E & FR & RC & ES & EW & PC & DA & J & FL03 & FX1 & FX2 & FSV & SVZ & HIO).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK.
  assert (STK1 : stk psegs m lo (bv_unsigned (wz (bv_unsigned sp - 160)))).
  { rewrite HS1. exact (proj1 (stk_split psegs m lo (bv_unsigned sp - 160) (bv_unsigned sp) STK ltac:(lia))). }
  assert (FRC : rw_cells psegs m (bv_unsigned (wz (bv_unsigned sp - 160)))
                  (UU_deflate_step.dsu_frame l0 l1 l2 l3 l4 l5 x1 (wz MV2) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)).
  { rewrite HS1. apply dsf_join; [exact FL03| exact FX1| exact FX2| exact FSV]. }
  destruct (totals_cells r s m R PL RC HIO) as (ITO & DTI & CEN & ITR).
  unfold RT_RUN in RRB. unfold RT_STALL_MAX in RSS.
  cbn [minflate_drain].
  destruct (Z.ltb_spec (zc_itout z (m_is z r)) (zc_dtin z (m_ds z r))) as [LT|GE]; cbv beta iota.
  - (* still behind: inflate_call again (segment 6c) *)
    destruct (m_end z r) eqn:EEND; cbv beta iota; [apply (implM_eabort e MON)|].
    try rewrite EEND in CEN.
    pose proof UU_deflate_step.dsu_s6c_proof as W. unfold UU_deflate_step.dsu_s6c_stmt in W.
    eapply implM_evt.
    { apply (W ra (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               l0 l1 l2 l3 l4 l5 x1 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m R S1 MV2
               (zc_itout z (m_is z r)) (zc_dtin z (m_ds z r))).
      all: first [exact FRC| exact ITO| exact DTI| exact CEN| lia|
                  (intros H0; subst MV2; unfold U_deflate_step.ds_stall in RSS; cbn in RSS; lia)]. }
    intros ms1 ->. rewrite HS1.
    eapply (drain_ic f IH); [exact FIX| exact DSI| exact FRM| exact EEND|
      unfold U_deflate_step.ds_stall in *; destruct (Z.eqb_spec MV2 0); lia| exact RDT| exact RII| exact KR| exact KS].
  - destruct (Z.eqb_spec (zc_itout z (m_is z r)) (zc_dtin z (m_ds z r))) as [EQ|NE]; cbv beta iota;
      [|apply (implM_eabort e MON)].
    (* caught up: return 0 (segment 6e) *)
    apply (implM_eret e MON).
    pose proof UU_deflate_step.dsu_s6e_proof as W. unfold UU_deflate_step.dsu_s6e_stmt in W.
    rewrite <- EQ in DTI.
    eapply evt_mono.
    { apply (W ra (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               l0 l1 l2 l3 l4 l5 x1 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m lo R S1 MV2
               (zc_itout z (m_is z r))).
      all: first [exact STK1| exact FRC| exact ITO| exact DTI| exact (L_mi _ _ _ _ _ _ _ E)| (rewrite HS1; lia)| lia|
                  (intros H0; subst MV2; unfold U_deflate_step.ds_stall in RSS; cbn in RSS; lia)]. }
    intros ms' (-> & _).
    replace (wz (bv_unsigned (wz (bv_unsigned sp - 160)) + 160)) with sp
      by (rewrite HS1; replace (bv_unsigned sp - 160 + 160) with (bv_unsigned sp) by lia;
          symmetry; apply Z_to_bv_bv_unsigned).
    eapply KR; [exact DSI| exact FRM| exact EQ| exact RII| reflexivity| reflexivity| reflexivity| reflexivity].
Qed.

(** deflate's call and segment 2's write of the moved flag keep the invariant, at the model's next run *)
Lemma dsi_dcall : forall c s00 m00 (sp tp : word) lo Ob pl R PL PE exp r0 (l0 l1 l2 l3 l4 x5 y5 x1 x2 : word)
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
    (r : mrun z) (s : St) (m : mem) (s1 : St) (m1 m2 : mem) (ds1 : zDS z) (used NIN NOUT AOUT : Z)
    (p1' p2' j112 : list byte),
  dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 x5 x1 x2
    (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r s m ->
  m_iin z r = [] ->
  env c s1 m1 (((Ob ++ isown (m_is z r)) ++ (m_cbuf z r, RT_PIECE_MAX) :: [(m_obuf z r, RT_PIECE_MAX)]) ++ dsown ds1)
    (wz (bv_unsigned sp - 160)) tp lo ->
  frame c s s1 m m1 (wz (bv_unsigned sp - 160)) [(R + 8, R + 8 + 112)] ->
  keeps psegs (fp_of addr ((Ob ++ isown (m_is z r)) ++ [(m_obuf z r, RT_PIECE_MAX)])) m m1 ->
  dsr ds1 m1 (R + 8) ->
  rw_cells psegs m1 (R + 8) (zpub NIN (rlen (m_din z r) - used) (zc_dtin z ds1) NOUT AOUT (zc_dtout z ds1) p1' p2') ->
  rw_cells psegs m1 (R + 8) [CB 112 j112] -> wr_at psegs m1 (addr (m_cbuf z r)) RT_PIECE_MAX ->
  0 <= used <= rlen (m_din z r) ->
  munch [(bv_unsigned sp - 160 + 40, bv_unsigned sp - 160 + 48)] m1 m2 -> wmono psegs m1 m2 -> mem_inv psegs m2 ->
  rw_cells psegs m2 (bv_unsigned sp - 160)
    (UU_deflate_step.dsu_frame l0 l1 l2 l3 l4 y5 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 y5 x1 x2
    (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
    (mset_ds_din z r ds1 (skipn (Z.to_nat used) (m_din z r))) s1 m2.
Proof.
  intros c s00 m00 sp tp lo Ob pl R PL PE exp r0 l0 l1 l2 l3 l4 x5 y5 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x
    r s m s1 m1 m2 ds1 used NIN NOUT AOUT p1' p2' j112 FIX DSI II ENV1 FRAME1 KEEP1 DS1 ZP1 CB112 WCB1 USED MU2 WM2 MI2
    FR2.
  destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (LO0 & LOS & SPR & HS1).
  pose proof FIX as (E00 & POK & FEXP & CLE0 & CLR0 & SPRR & SPP & PEB & RRB & PLB & RPL & PE0 & LOB & SPA & RA8 & IFL & PLP & PLA8).
  pose proof CLE0 as (Ob' & pb & kb & EOBh & INB & HB1 & HB2 & DA0).
  destruct DSI as (E & FR & RC & ES & EW & PC & DA & (j & J) & FL03 & FX1 & FX2 & FSV & SVZ & HIO).
  destruct RC as (RCL & DS & IS).
  destruct RCL as (C0 & _ & (nin & o2 & q2 & p2 & p2x & C2 & BIN & FIN & LIN) & C3 & RDIN & RIIN & BOK & WCB & WOB).
  (* r10 (R'): obuf stays writable across deflate (it is on the call's keep list) *)
  assert (WOB1 : wr_at psegs m1 (addr (m_obuf z r)) RT_PIECE_MAX).
  { apply (wr_at_keeps_r _ m m1 _ _ (addr (m_obuf z r)) (addr (m_obuf z r) + RT_PIECE_MAX) KEEP1); [| lia| lia| exact WOB].
    unfold fp_of. apply in_map_iff. exists (m_obuf z r, RT_PIECE_MAX). split; [reflexivity|].
    rewrite !in_app_iff. cbn [In]. tauto. }
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof HDS as (HZ0 & HI0 & HZ1 & HI1).
  unfold RT_RUN in *.
  set (sp1 := wz (bv_unsigned sp - 160)) in *.
  (* the env back at the entry sp, then segment 2's write in the frame *)
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK.
  assert (STKF : stk psegs m (bv_unsigned sp1) (bv_unsigned sp))
    by (rewrite HS1; exact (proj2 (stk_split psegs m lo (bv_unsigned sp - 160) (bv_unsigned sp) STK ltac:(lia)))).
  assert (STKF1 : stk psegs m1 (bv_unsigned sp1) (bv_unsigned sp)).
  { eapply stk_call; [exact LAWS| exact STKF| exact FRAME1|]. intros a Ha Hn. exfalso. apply Hn.
    rewrite HS1 in Ha. cbn [outside]. split; [lia| exact I]. }
  assert (PERM : Permutation (((Ob ++ isown (m_is z r)) ++ (m_cbuf z r, RT_PIECE_MAX) :: [(m_obuf z r, RT_PIECE_MAX)])
                               ++ dsown ds1)
                             (Ob ++ rown (mset_ds_din z r ds1 (skipn (Z.to_nat used) (m_din z r))))).
  { unfold rown_c. cbn [m_ds m_is m_cbuf m_obuf mset_ds_din]. rewrite <- !app_assoc. apply Permutation_app_head.
    match goal with |- Permutation (?A ++ (?B ++ ?D)) (?D ++ (?A ++ ?B)) =>
      rewrite (app_assoc A B D); apply Permutation_app_comm end. }
  pose proof (L_perm _ _ _ _ _ _ _ _ PERM ENV1) as ENV1'.
  assert (E1 : env c s1 m1 (Ob ++ rown (mset_ds_din z r ds1 (skipn (Z.to_nat used) (m_din z r)))) sp tp lo).
  { eapply (ret_env addr env frame client LAWS); [exact ENV1'| exact E00| rewrite HS1; lia| exact STKF1]. }
  assert (MU2' : munch ((lo, bv_unsigned sp) :: [] ++ fp_of addr (Ob ++ rown (mset_ds_din z r ds1 (skipn (Z.to_nat used)
                          (m_din z r))))) m1 m2).
  { eapply munch_weaken; [| exact MU2]. intros y Hy. cbn [outside app] in *. destruct Hy as [Hy _].
    split; [lia| exact I]. }
  destruct (L_cwl c s1 m1 m2 _ sp tp lo [] E1 (Forall_nil _) MU2' WM2 MI2) as [E2 FRW].
  (* the owned blocks and the run lie apart from the stall slot *)
  pose proof (L_ssep _ _ _ _ _ _ _ E1) as SSEP.
  assert (APW : apart_iv [(bv_unsigned sp - 160 + 40, bv_unsigned sp - 160 + 48)]
                  ((R, R + 320) :: fp_of addr (Ob ++ rown (mset_ds_din z r ds1 (skipn (Z.to_nat used) (m_din z r)))))).
  { constructor; [| constructor]. constructor; [cbn [fst snd]; lia|].
    eapply Forall_impl; [| exact SSEP]. intros [l h] H; cbn [fst snd] in *; lia. }
  pose proof (keeps_of_munch _ _ _ _ MU2 WM2 APW) as KM2.
  pose proof (Forall_inv_tail (Forall_inv APW)) as SEPO.
  assert (DJ2 : forall A n, R <= A -> disjoint_from [(bv_unsigned sp - 160 + 40, bv_unsigned sp - 160 + 48)] A n).
  { intros A n HA. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (DJ1 : forall A n, (A + n <= R + 8 \/ R + 120 <= A) -> disjoint_from [(R + 8, R + 8 + 112)] A n).
  { intros A n HA. cbn [disjoint_from]. split; [lia| exact I]. }
  split; [exact E2|].
  split.
  { eapply L_ftr; [exact FR|]. eapply L_ftr.
    - eapply L_fmono; [exact FRAME1| rewrite HS1; lia|]. intros y Hy. cbn [outside] in *. unfold RT_RUN in *.
      destruct Hy as [Hy _]. split; [lia| exact I].
    - eapply L_fmono; [exact FRW| lia| intros y _; exact I]. }
  split.
  { split; [|split].
    - unfold rcells. cbn [m_iin m_is m_ds m_din m_cbuf m_obuf m_ik m_end mset_ds_din].
      split; [eapply rw_cells_transport; [eapply (carry addr env frame client LAWS);
                [exact FRAME1| exact C0| rewrite HS1; lia| apply DJ1; cbn [cells_size csize]; lia]| exact MU2| exact WM2|
                apply DJ2; lia]|].
      split.
      { exists NIN, NOUT, AOUT, p1', p2'. rewrite rlen_skipn by lia.
        eapply rw_cells_transport; [exact ZP1| exact MU2| exact WM2| apply DJ2; lia]. }
      split.
      { exists nin, o2, q2, p2, p2x. rewrite II in C2, BIN, LIN |- *.
        split; [eapply rw_cells_transport; [eapply (carry addr env frame client LAWS);
                  [exact FRAME1| exact C2| rewrite HS1; lia| apply DJ1; cbn [cells_size csize zpub]; lia]| exact MU2|
                  exact WM2| apply DJ2; lia]|].
        split; [cbn [zbytes map]; destruct BIN as (B0 & B1 & _); apply bytes_at_nil; cbn [length Z.of_nat] in B1; lia|].
        split; [constructor| exact LIN]. }
      split; [eapply rw_cells_transport; [eapply (carry addr env frame client LAWS);
                [exact FRAME1| exact C3| rewrite HS1; lia| apply DJ1; cbn [cells_size csize]; lia]| exact MU2| exact WM2|
                apply DJ2; lia]|].
      split; [rewrite rlen_skipn by lia; lia|]. split; [exact RIIN| split; [exact BOK|
        split; [exact (wr_at_transport psegs m1 m2 _ _ WCB1 WM2)| exact (wr_at_transport psegs m1 m2 _ _ WOB1 WM2)]]].
    - cbn [m_ds mset_ds_din]. eapply DSR_K; [exact DS1|]. eapply keeps_of_munch; [exact MU2| exact WM2|].
      constructor; [| constructor]. constructor; [cbn [fst snd]; lia|].
      eapply incl_Forall; [| exact SEPO].
      unfold rown_c. cbn [m_ds mset_ds_din]. rewrite !fp_of_app'. intros y Hy. rewrite !in_app_iff. tauto.
    - cbn [m_is mset_ds_din]. eapply ISR_K; [exact IS|].
      change ((R + 120 + 48, R + 120 + 112) :: fp_of addr (isown (m_is z r)))
        with ([(R + 120 + 48, R + 120 + 112)] ++ fp_of addr (isown (m_is z r))).
      apply keeps_app.
      + eapply keeps_trans.
        * apply keeps_of_eq. intros y Hy. apply not_outside1 in Hy.
          eapply (agree_call addr env frame client LAWS); [exact FRAME1| rewrite HS1; lia| cbn [outside]; split; [lia| exact I]].
        * eapply keeps_of_munch; [exact MU2| exact WM2|]. constructor; [constructor; [cbn [fst snd]; lia| constructor]|
            constructor].
      + eapply keeps_trans.
        * eapply keeps_incl; [exact KEEP1|]. rewrite !fp_of_app'. intros y Hy. rewrite !in_app_iff. tauto.
        * eapply keeps_of_munch; [exact MU2| exact WM2|]. constructor; [| constructor].
          eapply incl_Forall; [| exact SEPO].
          unfold rown_c. cbn [m_is mset_ds_din]. rewrite !fp_of_app'. intros y Hy. rewrite !in_app_iff. tauto. }
  assert (CXa : forall (A : Z) (cs : list cell), rw_cells psegs m A cs -> R + 264 <= A ->
                  A + Z.of_nat (cells_size cs) <= R + 320 -> rw_cells psegs m2 A cs).
  { intros A cs HC HA1 HA2. eapply rw_cells_transport; [eapply (carry addr env frame client LAWS);
      [exact FRAME1| exact HC| rewrite HS1; lia| apply DJ1; lia]| exact MU2| exact WM2| apply DJ2; lia]. }
  assert (Ka : keeps psegs (fp_of addr Oc) m m2).
  { eapply keeps_trans.
    - eapply keeps_incl; [exact KEEP1|]. intros y Hy. rewrite EOBh, !fp_of_app', !in_app_iff. tauto.
    - eapply keeps_incl; [exact KM2|]. intros y Hy. cbn [In]. right. rewrite EOBh, !fp_of_app', !in_app_iff. tauto. }
  destruct (cmpf_xport r (mset_ds_din z r ds1 (skipn (Z.to_nat used) (m_din z r))) s s1 m m2 R ES EW eq_refl CXa Ka)
    as [ES1 EW1].
  split; [exact ES1|]. split; [exact EW1|].
  split.
  { eapply plan_cellsU_xport; [eapply (plan_cellsU_carry addr env frame client LAWS);
      [exact FRAME1| exact PC| rewrite HS1; lia| apply DJ1; lia]| exact MU2| exact WM2|
      cbn [disjoint_from]; split; [lia| exact I]]. }
  split.
  { eapply kd_step with (m := m1); [exact EOBh| | exact KM2|].
    - eapply kd_step; [exact EOBh| exact DA| exact KEEP1|]. intros y Hy. rewrite EOBh, !fp_of_app', !in_app_iff. tauto.
    - intros y Hy. cbn [In]. right. rewrite EOBh, !fp_of_app', !in_app_iff. tauto. }
  split.
  { pose proof (rwc_cut m R 320 j 0 8 J ltac:(lia)) as Q0. replace (R + Z.of_nat 0) with R in Q0 by lia.
    pose proof (rwc_cut m R 320 j 120 200 J ltac:(lia)) as Q2. replace (R + Z.of_nat 120) with (R + 120) in Q2 by lia.
    assert (Q0F : rw_cells psegs m1 R [CB 8 (firstn 8 (skipn 0 j))])
      by (eapply (carry addr env frame client LAWS); [exact FRAME1| exact Q0| rewrite HS1; lia| apply DJ1; cbn; lia]).
    assert (Q2F : rw_cells psegs m1 (R + 120) [CB 200 (firstn 200 (skipn 120 j))])
      by (eapply (carry addr env frame client LAWS); [exact FRAME1| exact Q2| rewrite HS1; lia| apply DJ1; cbn; lia]).
    pose proof (rwc_join _ _ _ _ _ Q0F (rwc_join _ _ _ _ _ CB112 Q2F ltac:(cbn [cells_size csize]; lia))
                  ltac:(cbn [cells_size csize]; lia)) as ALL.
    pose proof (rwc_flat _ _ _ ALL) as FLT. cbn [cells_size csize cells_bytes cbytes app] in FLT.
    eexists. eapply rw_cells_transport; [exact FLT| exact MU2| exact WM2| apply DJ2; lia]. }
  rewrite HS1 in *.
  destruct (dsf_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR2) as (F03 & F1 & F2 & FS).
  split; [exact F03|]. split; [exact F1|]. split; [exact F2|]. split; [exact FS|].
  split; [exact SVZ| exact HIO].
Qed.

(** a z_stream prefix at its next_out / avail_out seam *)
Lemma zpub_out_split : forall m S nin ain tin nout aout tout p1 p2,
  rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2) ->
  rw_cells psegs m S [C8 (wz nin); C4 (wz ain); CB 4 p1; C8 (wz tin)]
  /\ rw_cells psegs m (S + 24) [C8 (wz nout); C4 (wz aout)] /\ rw_cells psegs m (S + 36) [CB 4 p2; C8 (wz tout)].
Proof. intros. apply zpub_split. assumption. Qed.

(** segment 5l's writes (UBSan: the frame's deflate stall slot at +32, then ds.next_out, ds.avail_out) keep the
    invariant; the frame's cells come from the walk's post *)
Lemma dsi_s5l : forall c s00 m00 (sp tp : word) lo Ob pl R PL PE exp r0 (l0 l1 l2 l3 l4 l4' l5 x1 x2 : word)
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) r s m m1 NOUT AOUT,
  dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4 l5 x1 x2
    (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r s m ->
  rw_cells psegs m1 (R + 32) [C8 (wz NOUT); C4 (wz AOUT)] ->
  rw_cells psegs m1 (bv_unsigned sp - 160)
    (UU_deflate_step.dsu_frame l0 l1 l2 l3 l4' l5 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
  munch [(bv_unsigned sp - 160 + 32, bv_unsigned sp - 160 + 40); (R + 32, R + 44)] m m1 -> wmono psegs m m1 ->
  mem_inv psegs m1 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 l1 l2 l3 l4' l5 x1 x2
    (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r s m1.
Proof.
  intros c s00 m00 sp tp lo Ob pl R PL PE exp r0 l0 l1 l2 l3 l4 l4' l5 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x
    s10x s11x r s m m1 NOUT AOUT FIX DSI ZO FR1 MU WM MI.
  destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (LO0 & LOS & SPR & HS1).
  pose proof FIX as (E00 & POK & FEXP & CLE0 & CLR0 & SPRR & SPP & PEB & RRB & PLB & RPL & PE0 & LOB & SPA & RA8 & IFL & PLP & PLA8).
  pose proof CLE0 as (Ob' & pb & kb & EOBh & INB & HB1 & HB2 & DA0).
  destruct DSI as (E & FR & RC & ES & EW & PC & DA & (j & J) & FL03 & FX1 & FX2 & FSV & SVZ & HIO).
  destruct RC as (RCL & DS & IS).
  destruct RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (nin & o2 & q2 & p2 & p2' & C2 & BIN & FIN & LIN) & C3 & RDIN
                   & RIIN & BOK & WCB & WOB).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof HDS as (HZ0 & HI0 & HZ1 & HI1).
  unfold RT_RUN in *.
  assert (CL12 : client c s sp (R + 32) 12) by (eapply L_csub; [eapply L_cstate; exact CLR0| lia| lia| lia]).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E CL12) as SEP.
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP.
  assert (FC : Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) [(R + 32, R + 44)]).
  { constructor; [cbn [fst snd]; replace (R + 44 - (R + 32)) with 12 by lia; exact CL12| constructor]. }
  assert (MU' : munch ((lo, bv_unsigned sp) :: [(R + 32, R + 44)] ++ fp_of addr (Ob ++ rown r)) m m1).
  { eapply munch_weaken; [| exact MU]. intros y Hy. cbn [outside app] in *. destruct Hy as (Hy0 & Hy1 & _).
    split; [lia|]. split; [exact Hy1| exact I]. }
  destruct (L_cwl c s m m1 (Ob ++ rown r) sp tp lo [(R + 32, R + 44)] E FC MU' WM MI) as [E1 FRW].
  assert (APO : apart_iv [(bv_unsigned sp - 160 + 32, bv_unsigned sp - 160 + 40); (R + 32, R + 44)]
                  (fp_of addr (Ob ++ rown r))).
  { constructor; [| constructor; [| constructor]].
    - eapply Forall_impl; [| exact SSEP]. intros [l h] H; cbn [fst snd] in *; lia.
    - eapply Forall_impl; [| exact SEP]. intros [l h] H; cbn [fst snd] in *; lia. }
  pose proof (keeps_of_munch _ _ _ _ MU WM APO) as KM.
  split; [exact E1|].
  split.
  { eapply L_ftr; [exact FR|]. eapply L_fmono; [exact FRW| lia|].
    intros y Hy. cbn [outside] in *. unfold RT_RUN in *. destruct Hy as [Hy _]. split; [lia| exact I]. }
  split.
  { split; [|split].
    - split; [eapply rw_cells_transport; [exact C0| exact MU| exact WM| djds]|].
      split.
      { exists n1, NOUT, AOUT, p1, p1'.
        destruct (zpub_split _ _ _ _ _ _ _ _ _ _ C1) as (Z1a & Z1b & Z1c).
        apply zpub_join.
        - eapply rw_cells_transport; [exact Z1a| exact MU| exact WM| djds].
        - eapply rwc_eq; [exact ZO| lia].
        - eapply rw_cells_transport; [exact Z1c| exact MU| exact WM| djds]. }
      split.
      { exists nin, o2, q2, p2, p2'. split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM| djds]|].
        split; [|split; [exact FIN| exact LIN]].
        destruct LIN as [[E0 _]|[L1 U1]].
        - rewrite E0 in BIN |- *. cbn [zbytes map] in *. destruct BIN as (B0 & B1 & _). apply bytes_at_nil.
          cbn [length Z.of_nat] in B1. lia.
        - eapply bytes_at_transport; [exact BIN| exact MU|]. rewrite zbytes_length. cbn [disjoint_from].
          pose proof SEP as SEP'. rewrite Forall_forall in SEP'.
          assert (INC : In (addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX) (fp_of addr (Ob ++ rown r))).
          { unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity|].
            unfold rown_c. rewrite !in_app_iff. right. right. right. left. reflexivity. }
          specialize (SEP' _ INC). pose proof SSEP as SSEP'. rewrite Forall_forall in SSEP'. specialize (SSEP' _ INC).
          cbn [fst snd] in SEP', SSEP'. unfold rlen, RT_PIECE_MAX in *. repeat split; lia. }
      split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM| djds]|].
      split; [exact RDIN|]. split; [exact RIIN| split; [exact BOK|
        split; [exact (wr_at_transport psegs m m1 _ _ WCB WM)| exact (wr_at_transport psegs m m1 _ _ WOB WM)]]].
    - eapply DSR_K; [exact DS|]. eapply keeps_of_munch; [exact MU| exact WM|].
      constructor; [| constructor; [| constructor]].
      all: constructor; [cbn [fst snd]; lia|].
      all: eapply incl_Forall; [| first [exact (Forall_inv APO)| exact (Forall_inv (Forall_inv_tail APO))]].
      all: unfold rown_c; rewrite !fp_of_app'; intros y Hy; rewrite !in_app_iff; tauto.
    - eapply ISR_K; [exact IS|]. eapply keeps_of_munch; [exact MU| exact WM|].
      constructor; [| constructor; [| constructor]].
      all: constructor; [cbn [fst snd]; lia|].
      all: eapply incl_Forall; [| first [exact (Forall_inv APO)| exact (Forall_inv (Forall_inv_tail APO))]].
      all: unfold rown_c; rewrite !fp_of_app'; intros y Hy; rewrite !in_app_iff; tauto. }
  assert (CXa : forall (A : Z) (cs : list cell), rw_cells psegs m A cs -> R + 264 <= A ->
                  A + Z.of_nat (cells_size cs) <= R + 320 -> rw_cells psegs m1 A cs).
  { intros A cs HC HA1 HA2. eapply rw_cells_transport; [exact HC| exact MU| exact WM|].
    cbn [disjoint_from]. repeat split; lia. }
  assert (Ka : keeps psegs (fp_of addr Oc) m m1).
  { eapply keeps_incl; [exact KM|]. intros y Hy. rewrite EOBh, !fp_of_app', !in_app_iff. tauto. }
  destruct (cmpf_xport r r s s m m1 R ES EW eq_refl CXa Ka) as [ES1 EW1].
  split; [exact ES1|]. split; [exact EW1|].
  split; [eapply plan_cellsU_xport; [exact PC| exact MU| exact WM|]; cbn [disjoint_from]; repeat split; lia|].
  split.
  { eapply kd_step; [exact EOBh| exact DA| exact KM|].
    intros y Hy. rewrite EOBh, !fp_of_app', !in_app_iff. tauto. }
  split.
  { eapply (cb_write2 m m1 (bv_unsigned sp - 160 + 32) 8 R 320 32 12 j [C8 (wz NOUT); C4 (wz AOUT)]);
      [exact J| lia| reflexivity| lia| lia| | exact WM| exact ZO].
    eapply munch_weaken; [| exact MU]. intros y Hy. cbn [outside] in *. destruct Hy as (Hy0 & Hy1 & _).
    split; [lia|]. split; [lia| exact I]. }
  destruct (dsf_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR1) as (F05 & F1 & F2 & FS).
  split; [exact F05|]. split; [exact F1|]. split; [exact F2|]. split; [exact FS|].
  split; [exact SVZ| exact HIO].
Qed.

(** *moved as segment 2 computes it, from the made count and avail_in before / after *)
Lemma ds_moved : forall X AIN used, 0 <= used <= AIN ->
  U_inflate_call.ic_moved X (AIN - used) AIN = Z.b2z (negb (X =? 0) || negb (used =? 0)).
Proof.
  intros X AIN used H. unfold U_inflate_call.ic_moved.
  destruct (Z.eqb_spec X 0), (Z.eqb_spec (AIN - used) AIN), (Z.eqb_spec used 0); cbn; lia.
Qed.

Lemma implM_mchk_d : forall {B} rc cc (k : @M St B) s Q ms,
  (rc = 0 \/ rc = -5 \/ rc = cc -> implM psegs k s Q ms) ->
  implM psegs (e_bind e (mchk e rc RZ_OK RZ_BUF_ERROR cc) (fun _ => k)) s Q ms.
Proof.
  intros B rc cc k s Q ms H. apply (implM_ebind e MON). unfold mchk, RZ_OK, RZ_BUF_ERROR.
  destruct (Z.eqb_spec rc 0), (Z.eqb_spec rc (-5)), (Z.eqb_spec rc cc); cbn [orb];
    first [apply (implM_eret e MON); apply evt_done; apply H; lia | apply (implM_eabort e MON)].
Qed.

(** ** The deflate loop: from deflate's entry (segment 1 or 5l), the run's deflate input the piece [p] (at [QP])
    from [k] on, the deflate stall count [STD] *)
Definition mdloop_stmt (f : nat) : Prop :=
  forall (Qd : dexit * mrun z -> St -> machine_state -> Prop) (c : Cl) (s00 : St) (m00 : mem) (sp gp tp : word)
    (lo : Z) (Ob : list (ptr * Z)) (pl : rt_plan) (R PL PE : Z) (exp : list Z) (r0 : mrun z) (QP : Z) (p : list Z)
    (FL ROOM STD : Z) (k : nat) (l0 x5 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
    (r : mrun z) (s : St) (m : mem) (p1 p2 : list byte)
    (t0 t1 t2 a2 a4 a5 a6 a7 s3 s8 s9 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  dsfix c s00 m00 sp tp lo Ob pl R PL PE exp r0 ->
  dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8)) (wz STD) x5 x1 x2
    (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r s m ->
  frm0 fc -> m_iin z r = [] -> 0 <= FL <= 5 -> 1 <= ROOM <= RT_PIECE_MAX -> rlen exp < 2 ^ 32 ->
  0 <= STD <= RT_STALL_MAX ->
  (k <= length p)%nat -> m_din z r = skipn k p -> PE <= QP -> QP + rlen p <= PE + rlen exp ->
  zbytes p = firstn (length p) (skipn (Z.to_nat (QP - PE)) (zbytes exp)) -> Forall (fun x => 0 <= x < 256) p ->
  rlen p <= RT_PIECE_MAX ->
  0 <= zc_dtin z (m_ds z r) -> zc_dtin z (m_ds z r) + rlen (m_din z r) <= zc_dtin z (m_ds z r0) + (QP + rlen p - PE) ->
  zc_dtin z (m_ds z r0) + (QP + rlen p - PE) < 2 ^ 64 ->
  rw_cells psegs m (R + 8) (zpub (QP + Z.of_nat k) (rlen (m_din z r)) (zc_dtin z (m_ds z r)) (addr (m_cbuf z r))
                              (U_deflate_step.ds_room FL ROOM) (zc_dtout z (m_ds z r)) p1 p2) ->
  (forall (r' : mrun z) (s' : St) (m' : mem) (x4' x5' x1' x2' : word)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8)) x4' x5' x1' x2'
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_iin z r' = [] -> 0 <= zc_dtin z (m_ds z r') <= zc_dtin z (m_ds z r0) + (QP + rlen p - PE) ->
     FL = 4 ->
     Qd (DXEnd, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 0) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  (forall (r' : mrun z) (s' : St) (m' : mem) (x1' x2' : word) (STD' MV9' AOUT' RET' MADE' STF' : Z)
          (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8)) (wz STD') (wz MV9')
       x1' x2' (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> m_iin z r' = [] -> m_din z r' = [] -> FL <> 4 -> 0 < AOUT' < 2 ^ 31 -> RET' <> 1 ->
     - 2 ^ 31 <= RET' < 2 ^ 31 -> 0 <= MV9' <= 1 -> 0 <= STD' <= RT_STALL_MAX -> 0 <= MADE' < 2 ^ 31 ->
     0 <= zc_dtin z (m_ds z r') <= zc_dtin z (m_ds z r0) + (QP + rlen p - PE) ->
     Qd (DXBreak, r') s'
       (MS (mkR ra' (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' (wz R) (wz FL) a0' a1' a2' a3' a4' a5' a6' a7'
                (wz STF') (wz RET') (wz MADE') (wz (U_deflate_step.ds_room FL ROOM)) (wz MADE') (wz 1) (wz AOUT')
                (wz (UU_deflate_step.dsu_nz (addr (m_cbuf z r')))) (wz 1023) (wz (addr (m_cbuf z r')))
                t3' t4' t5' t6') F' (wz UU_deflate_step.dsu_exit) fc' None m' (seg_rom psegs))) ->
  (forall (r' : mrun z) (s' : St) (m' : mem) (x4' x5' x1' : word)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8)) x4' x5' x1' x2
       (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r' s' m' ->
     frm0 fc' -> 0 <= zc_dtin z (m_ds z r') <= zc_dtin z (m_ds z r0) + (QP + rlen p - PE) ->
     Qd (DXStop, r') s'
       (MS (mkR rax sp gp tp t0' t1' t2' s0x s1x (wz 1) a1' a2' a3' a4' a5' a6' a7' s2x s3x s4x s5x s6x s7x s8x s9x
                s10x s11x t3' t4' t5' t6') F' (ret_pc rax) fc' None m' (seg_rom psegs))) ->
  implM psegs (mdloop e z pl f r FL (U_deflate_step.ds_room FL ROOM) STD) s Qd
    (MS (mkR (wz UU_deflate_step.dsu_ret1) (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 (wz R) (wz FL) (wz (R + 8)) (wz FL)
             a2 (wz STD) a4 a5 a6 a7 (wz (rlen (m_din z r))) s3 (wz (R + 8)) (wz (U_deflate_step.ds_room FL ROOM))
             (wz (Z.b2z (FL =? 4))) (wz 1) s8 s9 (wz 1023) s11 t3 t4 t5 t6)
        F (wz UU_deflate_step.dsu_deflate) fc None m (seg_rom psegs)).

Theorem ds_mdloop : forall f, mdloop_stmt f.
Proof.
  induction f as [|f IH].
  { unfold mdloop_stmt. intros. cbn [mdloop]. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. }
  unfold mdloop_stmt at 1.
  intros Qd c s00 m00 sp gp tp lo Ob pl R PL PE exp r0 QP p FL ROOM STD k l0 x5 x1 x2 rax s0x s1x s2x s3x s4x s5x s6x s7x
    s8x s9x s10x s11x r s m p1 p2 t0 t1 t2 a2 a4 a5 a6 a7 s3 s8 s9 s11 t3 t4 t5 t6 F fc
    FIX DSI FRM II RFL RRM RXE RSTD PK DIN PQ QPP PSL FP FPM DT0 DTB DTX ZDS KEND KBRK KSTOP.
  destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (LO0 & LOS & SPR & HS1).
  pose proof FIX as (E00 & POK & FEXP & CLE0 & CLR0 & SPRR & SPP & PEB & RRB & PLB & RPL & PE0 & LOB & SPA & RA8 & IFL & PLP & PLA8).
  pose proof CLE0 as (Ob' & pb & kb & EOBh & INB & HB1 & HB2 & DA0).
  pose proof DSI as (E & FR & RC & ES & EW & PC & DA & J & FL03 & FX1 & FX2 & FSV & SVZ & HIO).
  pose proof RC as (RCL & DS & IS).
  destruct RCL as (C0 & _ & _ & C3 & RDIN & RIIN & BOK & WCB & WOB).
  destruct (c3_split _ _ _ _ _ _ C3) as (CCB & COB & CIK & CEN).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof HDS as (HZ0 & HI0 & HZ1 & HI1).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK.
  pose proof PE0 as RPE. pose proof PEB as RPEN.
  unfold RT_RUN in RRB, RPL. unfold bufs_ok, RT_PIECE_MAX in BOK. unfold RT_PIECE_MAX in RRM.
  unfold RT_STALL_MAX in RSTD.
  assert (RMR : 0 <= U_deflate_step.ds_room FL ROOM <= 65536).
  { unfold U_deflate_step.ds_room. destruct (((FL =? 1) || (FL =? 2) || (FL =? 3)) && (ROOM <? 7)); lia. }
  assert (RMP : 0 < U_deflate_step.ds_room FL ROOM).
  { unfold U_deflate_step.ds_room. destruct (((FL =? 1) || (FL =? 2) || (FL =? 3)) && (ROOM <? 7)); lia. }
  assert (B4R : 0 <= Z.b2z (FL =? 4) <= 1) by (destruct (FL =? 4); cbn; lia).
  assert (LDIN : rlen (m_din z r) = rlen p - Z.of_nat k) by (rewrite DIN; unfold rlen; rewrite length_skipn; lia).
  assert (LEXP : Z.of_nat (length (zbytes exp)) = rlen exp) by (rewrite zbytes_length; reflexivity).
  (* the deflate input's bytes, inside the data *)
  assert (BDIN : bytes_at psegs m (QP + Z.of_nat k) (zbytes (m_din z r))).
  { rewrite DIN. rewrite zbytes_skipn, PSL. rewrite skipn_firstn_comm, skipn_skipn.
    pose proof (home_kept _ Ob' m00 m pb kb PE exp (DA Ob' EOBh) (fun y Hy => Hy) INB HB1 HB2 DA0) as DAm.
    pose proof (bytes_at_skip_take m PE (zbytes exp) (k + Z.to_nat (QP - PE)) (length p - k) DAm) as H.
    replace (PE + Z.of_nat (k + Z.to_nat (QP - PE))) with (QP + Z.of_nat k) in H by lia.
    apply H. unfold rlen in *. lia. }
  (* deflate(&r->ds, flush) *)
  cbn [mdloop].
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (DEFLATE (Ob ++ isown (m_is z r)) [(m_obuf z r, RT_PIECE_MAX)] (m_cbuf z r) RT_PIECE_MAX (m_ds z r) (R + 8)
             (QP + Z.of_nat k) (addr (m_cbuf z r)) (U_deflate_step.ds_room FL ROOM) FL (m_din z r) p1 p2).
    - eapply call_env with (sp0 := sp) (lo := lo); [exact LAWS| | rewrite HS1; lia].
      eapply L_perm; [| exact E]. unfold rown_c. rewrite <- !app_assoc. apply Permutation_app_head.
      match goal with |- Permutation (?D ++ (?A ++ ?B)) (?A ++ (?B ++ ?D)) =>
        rewrite (app_assoc A B D); apply Permutation_app_comm end.
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact DS|]. split; [exact ZDS|].
      split; [exact BDIN|]. split; [rewrite DIN; exact (Forall_skipn' _ _ _ FP)|].
      split.
      { right. exists pb, kb. split; [rewrite EOBh, !in_app_iff; left; left; right; exact INB|].
        unfold rlen in *. split; lia. }
      split; [lia|]. split; [unfold RT_PIECE_MAX; lia|].
      split.
      { eapply wr_at_sub; [exact WCB| unfold RT_PIECE_MAX in *; lia]. }
      split; [rewrite HS1; lia|]. split; [unfold rlen, RT_PIECE_MAX in *; lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [unfold rlen in *; lia|].
      split; [lia| split; [lia| split; [split; [exact RMP| lia]|
        split; [split; [eapply L_cmono with (sp := sp);
                  [eapply L_csub; [eapply L_cstate; exact CLR0| lia| unfold RT_RUN in *; lia| lia]| rewrite HS1; lia]|
                rewrite Zplus_mod, RA8; reflexivity]|
                split; [lia| exact WCB]]]]].
    - rewrite HS1. lia.
    - rewrite HS1. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [[[rc ds1] used] made] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (A0 & RCR & DS1 & DTI1 & DTO1 & (p1' & p2' & ZP1) & MB & MFR
                    & USED & MADER & (j112 & CB112) & WCB1)).
  cbv beta iota. cbn [snd fst] in ENV1. subst a0b. rewrite rwint_wz.
  (* r9: the input total stays below the entry total plus the piece, so its mod 2^64 is the total itself *)
  assert (DTI1x : zc_dtin z ds1 = zc_dtin z (m_ds z r) + used)
    by (rewrite DTI1; apply Z.mod_small; unfold rlen in *; lia).
  clear DTI1. rename DTI1x into DTI1.
  rewrite ret_pc_even by (unfold UU_deflate_step.dsu_ret1; first [lia| reflexivity]).
  apply implM_mchk_d. intros RCC.
  cbv zeta.
  (* segment 2 *)
  destruct (zpub_split _ _ _ _ _ _ _ _ _ _ ZP1) as (_ & ZP1b & _).
  assert (ZP1b' : rw_cells psegs m1 (R + 8 + 24) ([C8 (wz (addr (m_cbuf z r) + rlen made))]
                    ++ [C4 (wz (U_deflate_step.ds_room FL ROOM - rlen made))])) by exact ZP1b.
  apply rwc_app in ZP1b'. destruct ZP1b' as [_ AO1]. cbn [cells_size csize] in AO1.
  pose proof (zpub_reads _ _ _ _ _ _ _ _ _ _ ZP1) as (AI1 & _ & _).
  assert (CCB1 : rw_cells psegs m1 (R + 232) [C8 (wz (addr (m_cbuf z r)))]).
  { eapply (carry addr env frame client LAWS); [exact FRAME1| exact CCB| rewrite HS1; lia|].
    cbn [disjoint_from cells_size csize]. split; [lia| exact I]. }
  assert (FRC1 : rw_cells psegs m1 (bv_unsigned (wz (bv_unsigned sp - 160)))
                   (UU_deflate_step.dsu_frame l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8)) (wz STD) x5 x1 x2 rax s0x s1x s2x
                      s3x s4x s5x s6x s7x s8x s9x s10x s11x)).
  { rewrite HS1. eapply (carry addr env frame client LAWS); [exact FRAME1| | rewrite HS1; lia|].
    - apply dsf_join; [exact FL03| exact FX1| exact FX2| exact FSV].
    - cbn [disjoint_from]. unfold UU_deflate_step.dsu_frame. cbn [cells_size csize]. split; [lia| exact I]. }
  pose proof UU_deflate_step.dsu_s2_proof as W2. unfold UU_deflate_step.dsu_s2_stmt in W2.
  eapply implM_evt.
  { apply (W2 (wz UU_deflate_step.dsu_ret1) (wz (bv_unsigned sp - 160)) gp tp t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b
             s3 s8 s9 s11 t3b t4b t5b t6b l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8)) (wz STD) x5 x1 x2 rax s0x s1x s2x s3x
             s4x s5x s6x s7x s8x s9x s10x s11x Fb fcb m1 lo R FL rc (Z.b2z (FL =? 4)) (rlen (m_din z r))
             (rlen (m_din z r) - used) (U_deflate_step.ds_room FL ROOM - rlen made) (U_deflate_step.ds_room FL ROOM)
             (addr (m_cbuf z r))).
    all: first [exact (L_stk _ _ _ _ _ _ _ ENV1)| exact FRC1| exact (proj1 CCB1)| exact (L_mi _ _ _ _ _ _ _ ENV1)|
                (eapply roc_eq; [exact AI1| lia])| (eapply roc_eq; [exact (proj1 AO1)| lia])|
                (unfold RZ_FINISH, RZ_STREAM_END, RZ_OK in RCC; destruct (FL =? 4); cbn in RCC |- *; lia)|
                (rewrite HS1; lia)| (unfold rlen in *; lia)| lia]. }
  intros ms2 (a0c & m2 & -> & FR2 & STK2 & MU2 & WM2 & MI2).
  rewrite HS1 in FR2, MU2.
  assert (DSI2 : dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8)) (wz STD)
                   (wz (U_inflate_call.ic_moved (U_deflate_step.ds_room FL ROOM - (U_deflate_step.ds_room FL ROOM
                          - rlen made)) (rlen (m_din z r) - used) (rlen (m_din z r)))) x1 x2
                   (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                   (mset_ds_din z r ds1 (skipn (Z.to_nat used) (m_din z r))) s1 m2).
  { eapply dsi_dcall; [exact FIX| exact DSI| exact II| exact ENV1| exact FRAME1| exact KEEP1| exact DS1| exact ZP1|
                       exact CB112| exact WCB1| exact USED| exact MU2| exact WM2| exact MI2| exact FR2]. }
  assert (MB2 : bytes_at psegs m2 (addr (m_cbuf z r) + 0) (zbytes made)).
  { rewrite Z.add_0_r. eapply bytes_at_transport; [exact MB| exact MU2|]. rewrite zbytes_length.
    pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP. rewrite Forall_forall in SSEP.
    assert (INC : In (addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX) (fp_of addr (Ob ++ rown r))).
    { unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity|].
      unfold rown_c. rewrite !in_app_iff. right. right. right. left. reflexivity. }
    specialize (SSEP _ INC). cbn [fst snd] in SSEP. unfold RT_PIECE_MAX, rlen in *. cbn [disjoint_from].
    split; [lia| exact I]. }
  (* the feed loop *)
  apply (implM_ebind e MON).
  eapply (ds_feed f) with (r := mset_ds_din z r ds1 (skipn (Z.to_nat used) (m_din z r))) (rest := made) (FED := 0)
    (STF := 0) (RET := rc) (MADE := U_deflate_step.ds_room FL ROOM - (U_deflate_step.ds_room FL ROOM - rlen made));
    [exact FIX| exact DSI2| exact FRM1| lia| lia| unfold RT_PIECE_MAX; lia| exact MB2| exact MFR| exact RCR|
     unfold RT_STALL_MAX; lia| | |].
  - (* deflate did not end: the loop's exit *)
    intros NE r2 s2' m3 x1' STF' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' D3 FR3 EI3 ED3
      EDI3 EC3 EO3 KD3.
    cbv beta iota. cbn [negb].
    destruct (Z.eqb_spec rc RZ_STREAM_END) as [E1|_]; [unfold RZ_STREAM_END in E1; contradiction|].
    cbn [m_din mset_ds_din] in EDI3. cbn [m_ds mset_ds_din] in ED3. cbn [m_cbuf mset_ds_din] in EC3 |- *.
    assert (DTB2 : 0 <= zc_dtin z (m_ds z r2) <= zc_dtin z (m_ds z r0) + (QP + rlen p - PE))
      by (rewrite ED3, DTI1; unfold rlen in *; lia).
    pose proof (ds_moved (rlen made) (rlen (m_din z r)) used USED) as MVE.
    replace (U_deflate_step.ds_room FL ROOM - (U_deflate_step.ds_room FL ROOM - rlen made)) with (rlen made) in * by lia.
    destruct (negb (FL =? RZ_FINISH) && is_nil (m_din z r2) && negb (rlen made =? U_deflate_step.ds_room FL ROOM))
      eqn:BRK.
    + (* DXBreak *)
      apply (implM_eret e MON). apply evt_done.
      apply andb_prop in BRK. destruct BRK as [BRK BF]. apply andb_prop in BRK. destruct BRK as [BF4 BNI].
      apply negb_true_iff, Z.eqb_neq in BF4. apply negb_true_iff, Z.eqb_neq in BF.
      destruct (m_din z r2) eqn:ED2; [| discriminate].
      rewrite <- EC3.
      eapply KBRK; [exact D3| exact FR3| exact EI3| exact ED2| unfold RZ_FINISH in BF4; exact BF4| unfold rlen in *; lia|
        intros H; apply NE; exact H| exact RCR| | unfold RT_STALL_MAX; lia| unfold rlen in *; lia| exact DTB2].
      unfold U_inflate_call.ic_moved. destruct (_ && _); lia.
    + (* round again: segment 5l, then the loop *)
      apply brk_false in BRK.
      rewrite (stall_ds _ STD).
      rewrite <- MVE.
      set (MV9 := U_inflate_call.ic_moved (rlen made) (rlen (m_din z r) - used) (rlen (m_din z r))) in *.
      assert (MV9R : 0 <= MV9 <= 1) by (unfold MV9, U_inflate_call.ic_moved; destruct (_ && _); lia).
      destruct (Z.ltb_spec RT_STALL_MAX (U_deflate_step.ds_stall MV9 STD)) as [OV|OKS];
        [apply (implM_eabort e MON)|].
      pose proof D3 as (E3 & FR3' & RC3 & ES3 & EW3 & PC3 & DA3 & J3 & FL033 & FX13 & FX23 & FSV3 & SVZ3 & HIO3).
      pose proof RC3 as ((C03 & (n13 & o13 & q13 & p13 & p13' & C13) & _ & C33 & RDIN3 & RIIN3 & BOK3) & _ & _).
      destruct (zpub4_split _ _ _ _ _ _ _ _ _ _ C13) as (Z3a & Z3b & Z3c & Z3d).
      destruct (c3_split _ _ _ _ _ _ C33) as (CCB3 & _ & _ & _).
      pose proof (zpub_reads _ _ _ _ _ _ _ _ _ _ C13) as (AI3 & _ & _).
      pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
      assert (FRC3 : rw_cells psegs m3 (bv_unsigned (wz (bv_unsigned sp - 160)))
                       (UU_deflate_step.dsu_frame l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8)) (wz STD) (wz MV9) x1' x2 rax s0x
                          s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)).
      { rewrite HS1. apply dsf_join; [exact FL033| exact FX13| exact FX23| exact FSV3]. }
      pose proof UU_deflate_step.dsu_s5l_proof as W5. unfold UU_deflate_step.dsu_s5l_stmt in W5.
      eapply implM_evt.
      { apply (W5 ra' (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                 l0 x1' x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x (wz o13) (wz q13) F' fc' m3 lo R FL
                 (addr (m_cbuf z r)) rc (rlen made) (U_deflate_step.ds_room FL ROOM) STF'
                 (U_deflate_step.ds_room FL ROOM - rlen made) (rlen made) (Z.b2z (FL =? 4)) STD MV9
                 (rlen (m_din z r2))).
        all: first [exact FRC3| (rewrite HS1; exact (proj1 (stk_split psegs m3 lo (bv_unsigned sp - 160) (bv_unsigned sp)
                                   STK3 ltac:(lia))))| (eapply roc_eq; [exact AI3| lia])| (eapply rwc_eq; [exact Z3c| lia])|
                    (rewrite <- EC3; eapply roc_eq; [exact (proj1 CCB3)| lia])| exact (L_mi _ _ _ _ _ _ _ E3)|
                    (rewrite HS1; lia)|
                    (intros H0; unfold U_deflate_step.ds_stall in OKS; rewrite H0 in OKS; cbn in OKS;
                     unfold RT_STALL_MAX in OKS; lia)|
                    (unfold RZ_FINISH in BRK; destruct BRK as [B|[B|B]];
                     [left; apply Z.eqb_eq in B; exact B
                     | right; right; revert B; destruct (m_din z r2); cbn [is_nil]; intros B;
                       [discriminate| unfold rlen; cbn [length]; lia]
                     | right; left; apply Z.eqb_eq in B; lia])|
                    (unfold rlen in *; lia)| lia]. }
      intros ms4 (m4 & -> & ZO4 & FR4 & STK4 & MU4 & WM4 & MI4). rewrite HS1 in FR4, MU4.
      assert (DSI4 : dsi c s00 m00 sp tp lo Ob pl R PL PE exp l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8))
                       (wz (U_deflate_step.ds_stall MV9 STD)) (wz MV9)
                       x1' x2 (dsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) r2 s2' m4).
      { eapply dsi_s5l; [exact FIX| exact D3| exact ZO4| exact FR4| exact MU4| exact WM4| exact MI4]. }
      (* the next deflate's z_stream prefix: next_in from deflate's post, kept since *)
      destruct (zpub4_split _ _ _ _ _ _ _ _ _ _ ZP1) as (N1 & _ & _ & _).
      assert (N3 : rw_cells psegs m3 (R + 8) [C8 (wz (QP + Z.of_nat k + used))]).
      { eapply rwc_keeps; [exact KD3| eapply rw_cells_transport; [exact N1| exact MU2| exact WM2|]|].
        - cbn [disjoint_from cells_size csize]. split; [lia| exact I].
        - intros y Hy Hn. cbn [cells_size csize] in Hy. cbn [outside] in Hn. destruct Hn as [Hn _]. apply Hn. lia. }
      eapply (IH Qd c s00 m00 sp gp tp lo Ob pl R PL PE exp r0 QP p FL ROOM (U_deflate_step.ds_stall MV9 STD)
                (Z.to_nat used + k)%nat l0 (wz MV9) x1' x2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x r2 s2' m4
                p13 p13' t0' t1' t2' a2' a4' a5' a6' a7' (wz rc) (wz (U_deflate_step.ds_room FL ROOM - rlen made))
                (wz (UU_deflate_step.dsu_nz (addr (m_cbuf z r)))) (wz (addr (m_cbuf z r))) t3' t4' t5' t6' F' fc');
        [exact FIX| exact DSI4| exact FR3| exact EI3| exact RFL| unfold RT_PIECE_MAX; exact RRM| exact RXE|
         unfold RT_STALL_MAX in *; unfold U_deflate_step.ds_stall in *; destruct (MV9 =? 0); lia| | | exact PQ| exact QPP|
         exact PSL| exact FP| exact FPM| | | exact DTX| | exact KEND| exact KBRK| exact KSTOP].
      * rewrite DIN in USED. unfold rlen in USED. rewrite length_skipn in USED. lia.
      * rewrite EDI3, DIN, skipn_skipn. reflexivity.
      * rewrite ED3, DTI1. lia.
      * rewrite EDI3, ED3, DTI1. rewrite rlen_skipn by lia. lia.
      * rewrite EDI3. rewrite rlen_skipn by lia. rewrite ED3, DTI1, DTO1 in *.
        apply zpub4_join.
        -- replace (QP + Z.of_nat (Z.to_nat used + k)) with (QP + Z.of_nat k + used) by lia.
           eapply rw_cells_transport; [exact N3| exact MU4| exact WM4|].
                      cbn [disjoint_from cells_size csize]. repeat split; lia.
        -- eapply rw_cells_transport; [| exact MU4| exact WM4| cbn [disjoint_from cells_size csize]; repeat split; lia].
           try rewrite EDI3 in Z3b; try rewrite rlen_skipn in Z3b by lia; try rewrite ED3 in Z3b;
           try rewrite DTI1 in Z3b; exact Z3b.
        -- rewrite EC3. eapply rwc_eq; [exact ZO4| lia].
                -- eapply rw_cells_transport; [| exact MU4| exact WM4| cbn [disjoint_from cells_size csize]; repeat split; lia].
           try rewrite ED3 in Z3d; try rewrite DTO1 in Z3d; exact Z3d.
  - (* deflate ended, and so has inflate: return *)
    intros EQ r2 s2' m3 x1' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' D3 FR3 EE3 EI3 ED3 EDI3 EC3 EO3
      KD3.
    cbv beta iota. cbn [negb]. subst rc. cbn [Z.eqb RZ_STREAM_END].
    apply (implM_eret e MON). apply evt_done.
    cbn [m_ds mset_ds_din] in ED3.
    eapply KEND; [exact D3| exact FR3| exact EI3| rewrite ED3, DTI1; unfold rlen in *; lia|].
    revert RCC. unfold RZ_FINISH, RZ_STREAM_END, RZ_OK. destruct (Z.eqb_spec FL 4) as [E4|N4]; intros RCC; [exact E4| lia].
  - (* inflate_call returned RT_STOP: deflate_step stops *)
    intros r2 s2' m3 x1' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' D3 FR3 ED3.
    cbv beta iota. cbn [negb]. apply (implM_eret e MON). apply evt_done.
    cbn [m_ds mset_ds_din] in ED3.
    eapply KSTOP; [exact D3| exact FR3| rewrite ED3, DTI1; unfold rlen in *; lia].
Qed.

Lemma nth_firstn_lt : forall {A} (l : list A) n i, (i < n)%nat -> nth_error (firstn n l) i = nth_error l i.
Proof.
  induction l as [|x l IH]; intros n i H; destruct n as [|n]; [lia| destruct i; reflexivity| lia|].
  destruct i as [|i]; [reflexivity|]. cbn. apply IH. lia.
Qed.

(** a byte run inside another one is its slice *)
Lemma bytes_slice : forall (m : mem) A B (bs bs' : list byte), bytes_at psegs m A bs -> bytes_at psegs m B bs' ->
  A <= B -> B + Z.of_nat (length bs') <= A + Z.of_nat (length bs) ->
  bs' = firstn (length bs') (skipn (Z.to_nat (B - A)) bs).
Proof.
  intros m A B bs bs' (HA0 & HA1 & HA) (HB0 & HB1 & HB) H1 H2.
  apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length bs')) as [Hi|Hi].
  - rewrite <- (HB i Hi). rewrite nth_firstn_lt by lia. rewrite nth_error_skipn.
    rewrite <- HA by lia. f_equal. f_equal. lia.
  - transitivity (@None byte); [apply nth_error_None; lia|]. symmetry. apply nth_error_None.
    rewrite length_firstn. lia.
Qed.

(** ** deflate_step(r, p, n, flush, room) in whole-file mode *)
Theorem rt_deflate_step_file_c : rt_deflate_step_file_spec e z addr env frame client hstk rcore rown FCMP Oc.
Proof.
  unfold rt_deflate_step_file_spec, call_contract.
  intros Obs pl fuel r R PL Q p fl room pb kb ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6 F fc m c s lo E PRE AL ALN FRM.
  destruct PRE as (A0 & A1 & A2 & A3 & A4 & RC & ES & (fd & eb & buf & EES) & EW & PC & POK & DA & FPP & INB & HB1 & HB2
                   & SPR & SPP & RRB & PLB & RPL & Q0 & QPB & RFL & RRM & RPM & II & (j & J) & CLR & RPOS & (RA8 & IFL)
                   & HIO & TIN0 & TINP & (PLP & PLA8)).
  subst a0 a1 a2 a3 a4.
  set (Ob := Oc ++ Obs) in *.
  match goal with |- implM _ _ _ ?QQ _ => set (Qpost := QQ) end.
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof HDS as (HZ0 & HI0 & HZ1 & HI1).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK. pose proof STK as (LO0 & _ & _).
  assert (FIX : dsfix c s m sp tp lo Ob pl R PL Q p r).
  { split; [exact E|]. split; [exact POK|]. split; [exact FPP|].
    split; [exists Obs, pb, kb; split; [reflexivity|]; split; [exact INB|]; split; [exact HB1|];
            split; [exact HB2| exact DA]|].
    split; [exact CLR|].
    split; [exact SPR|]. split; [exact SPP|]. split; [exact QPB|]. split; [exact RRB|]. split; [exact PLB|].
    split; [exact RPL|]. split; [exact Q0|]. split; [lia|]. split; [exact ALN|].
    split; [exact RA8|]. split; [exact IFL|]. split; [exact PLP| exact PLA8]. }
  destruct (dsfix_sp _ _ _ _ _ _ _ _ _ _ _ _ _ FIX) as (_ & LOS & SPRG & HS1).
  unfold RT_RUN in RRB, RPL, CLR. unfold RT_PIECE_MAX in RRM, RPM.
  pose proof RC as (RCL & DS & IS).
  destruct RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (nin & o2 & q2 & p2 & p2' & C2 & BIN & FIN & LIN) & C3 & RDIN
                   & RIIN & BOK & WCB & WOB).
  unfold bufs_ok, RT_PIECE_MAX in BOK.
  destruct (zpub_split _ _ _ _ _ _ _ _ _ _ C1) as (Z1a & Z1b & Z1c).
  destruct (zhead_split _ _ _ _ _ _ Z1a) as (Z1h & Z1t).
  destruct (c3_split _ _ _ _ _ _ C3) as (CCB & COB & CIK & CEN).
  (* segment 1: the frame, ds.next_in / avail_in, ds.next_out / avail_out *)
  unfold mdeflate_step.
  pose proof UU_deflate_step.dsu_s1_proof as W1. unfold UU_deflate_step.dsu_s1_stmt in W1.
  eapply implM_evt.
  { apply (W1 ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             (wz n1) (wz (rlen (m_din z r))) (wz o1) (wz q1) F fc m lo R Q (rlen p) fl room (addr (m_cbuf z r))).
    all: first [exact STK| exact Z1h| (eapply rwc_eq; [exact Z1b| lia])| (eapply roc_eq; [exact (proj1 CCB)| lia])|
                exact (L_mi _ _ _ _ _ _ _ E)| (left; lia)| (unfold rlen in *; lia)| lia]. }
  intros ms1 (l0 & l5 & mx1 & mx2 & m1 & -> & FR1 & STK1 & DIN1 & DOUT1 & MU1 & WM1 & MI1).
  set (r1 := mset_din z r p).
  (* the owned blocks lie apart from segment 1's writes *)
  assert (CL20 : client c s sp (R + 8) 12) by (eapply L_csub; [exact CLR| lia| lia| lia]).
  assert (CL44 : client c s sp (R + 32) 12) by (eapply L_csub; [exact CLR| lia| lia| lia]).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E CL20) as SEP20.
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E CL44) as SEP44.
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP.
  assert (APO : apart_iv [(bv_unsigned sp - 160, bv_unsigned sp); (R + 8, R + 20); (R + 32, R + 44)]
                  (fp_of addr (Ob ++ rown r))).
  { constructor; [| constructor; [| constructor; [| constructor]]].
    - eapply Forall_impl; [| exact SSEP]. intros [l h] H; cbn [fst snd] in *; lia.
    - eapply Forall_impl; [| exact SEP20]. intros [l h] H; cbn [fst snd] in *; lia.
    - eapply Forall_impl; [| exact SEP44]. intros [l h] H; cbn [fst snd] in *; lia. }
  pose proof (keeps_of_munch _ _ _ _ MU1 WM1 APO) as KM1.
  assert (FC : Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) [(R + 8, R + 20); (R + 32, R + 44)]).
  { constructor; [cbn [fst snd]; replace (R + 20 - (R + 8)) with 12 by lia; exact CL20|].
    constructor; [cbn [fst snd]; replace (R + 44 - (R + 32)) with 12 by lia; exact CL44| constructor]. }
  assert (MU1' : munch ((lo, bv_unsigned sp) :: [(R + 8, R + 20); (R + 32, R + 44)] ++ fp_of addr (Ob ++ rown r)) m m1).
  { eapply munch_weaken; [| exact MU1]. intros y Hy. cbn [outside app] in *. destruct Hy as (Hy0 & Hy1 & Hy2 & _).
    split; [lia|]. split; [exact Hy1|]. split; [exact Hy2| exact I]. }
  destruct (L_cwl c s m m1 (Ob ++ rown r) sp tp lo _ E FC MU1' WM1 MI1) as [E1 FRW].
  assert (DJW : forall A n, (A + n <= R + 8 \/ R + 20 <= A) -> (A + n <= R + 32 \/ R + 44 <= A) ->
                  (A + n <= bv_unsigned sp - 160 \/ bv_unsigned sp <= A) ->
                  disjoint_from [(bv_unsigned sp - 160, bv_unsigned sp); (R + 8, R + 20); (R + 32, R + 44)] A n).
  { intros A n H1 H2 H3. cbn [disjoint_from]. repeat split; lia. }
  (* the invariant at deflate's first entry *)
  assert (DSI1 : dsi c s m sp tp lo Ob pl R PL Q p l0 (wz (fl - 1)) (wz (Z.b2z (fl =? 4))) (wz (R + 8)) (wz 0) l5
                   mx1 mx2
                   (dsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) r1 s m1).
  { split; [exact E1|].
    split.
    { eapply L_fmono; [exact FRW| lia|]. intros y Hy. cbn [outside] in *. unfold RT_RUN in *.
      destruct Hy as [Hy _]. split; [lia| split; [lia| exact I]]. }
    split.
    { split; [|split].
      - unfold rcells. cbn [m_iin m_is m_ds m_din m_cbuf m_obuf m_ik m_end mset_din r1].
        split; [eapply rw_cells_transport; [exact C0| exact MU1| exact WM1| apply DJW; cbn; lia]|].
        split.
        { exists Q, (addr (m_cbuf z r)), (U_deflate_step.ds_room fl room), p1, p1'. apply zpub_join.
          - apply zhead_join; [exact DIN1|]. eapply rw_cells_transport; [exact Z1t| exact MU1| exact WM1|].
            apply DJW; cbn; lia.
          - eapply rwc_eq; [exact DOUT1| lia].
          - eapply rw_cells_transport; [exact Z1c| exact MU1| exact WM1| apply DJW; cbn; lia]. }
        split.
        { exists nin, o2, q2, p2, p2'. split; [eapply rw_cells_transport; [exact C2| exact MU1| exact WM1|
            apply DJW; cbn [cells_size csize zpub]; lia]|].
          rewrite II in BIN, LIN |- *. split; [cbn [zbytes map]; destruct BIN as (B0 & B1 & _); apply bytes_at_nil;
            cbn [length Z.of_nat] in B1; lia|]. split; [constructor| exact LIN]. }
        split; [eapply rw_cells_transport; [exact C3| exact MU1| exact WM1| apply DJW; cbn; lia]|].
        split; [unfold rlen in *; lia|]. split; [exact RIIN| split; [exact BOK|
          split; [exact (wr_at_transport psegs m m1 _ _ WCB WM1)| exact (wr_at_transport psegs m m1 _ _ WOB WM1)]]].
      - cbn [m_ds mset_din r1]. eapply DSR_K; [exact DS|]. eapply keeps_of_munch; [exact MU1| exact WM1|].
        constructor; [| constructor; [| constructor; [| constructor]]].
        all: constructor; [cbn [fst snd]; lia|].
        all: eapply incl_Forall; [| first [exact (Forall_inv APO)| exact (Forall_inv (Forall_inv_tail APO))|
                                           exact (Forall_inv (Forall_inv_tail (Forall_inv_tail APO)))]].
        all: unfold rown_c; rewrite !fp_of_app'; intros y Hy; rewrite !in_app_iff; tauto.
      - cbn [m_is mset_din r1]. eapply ISR_K; [exact IS|]. eapply keeps_of_munch; [exact MU1| exact WM1|].
        constructor; [| constructor; [| constructor; [| constructor]]].
        all: constructor; [cbn [fst snd]; lia|].
        all: eapply incl_Forall; [| first [exact (Forall_inv APO)| exact (Forall_inv (Forall_inv_tail APO))|
                                           exact (Forall_inv (Forall_inv_tail (Forall_inv_tail APO)))]].
        all: unfold rown_c; rewrite !fp_of_app'; intros y Hy; rewrite !in_app_iff; tauto. }
    assert (CXa : forall (A : Z) (cs : list cell), rw_cells psegs m A cs -> R + 264 <= A ->
                    A + Z.of_nat (cells_size cs) <= R + 320 -> rw_cells psegs m1 A cs).
    { intros A cs HC HA1 HA2. eapply rw_cells_transport; [exact HC| exact MU1| exact WM1| apply DJW; lia]. }
    assert (Ka : keeps psegs (fp_of addr Oc) m m1).
    { eapply keeps_incl; [exact KM1|]. intros y Hy. unfold Ob. rewrite !fp_of_app', !in_app_iff. tauto. }
    destruct (cmpf_xport r r1 s s m m1 R ES EW eq_refl CXa Ka) as [ES1 EW1].
    split; [exact ES1|]. split; [exact EW1|].
    split; [eapply plan_cellsU_xport; [exact PC| exact MU1| exact WM1| apply DJW; lia]|].
    split.
    { intros Ob'' EOB''. unfold Ob in EOB''. apply app_inv_head in EOB''. subst Ob''.
      eapply keeps_incl; [exact KM1|]. intros y Hy. unfold Ob. rewrite !fp_of_app', !in_app_iff. tauto. }
    split.
    { pose proof (rwc_cut m R 320 j 0 8 J ltac:(lia)) as K0. replace (R + Z.of_nat 0) with R in K0 by lia.
      pose proof (rwc_cut m R 320 j 20 12 J ltac:(lia)) as K2. replace (R + Z.of_nat 20) with (R + 20) in K2 by lia.
      pose proof (rwc_cut m R 320 j 44 276 J ltac:(lia)) as K4. replace (R + Z.of_nat 44) with (R + 44) in K4 by lia.
      assert (K0F : rw_cells psegs m1 R [CB 8 (firstn 8 (skipn 0 j))])
        by (eapply rw_cells_transport; [exact K0| exact MU1| exact WM1| apply DJW; cbn; lia]).
      assert (K2F : rw_cells psegs m1 (R + 20) [CB 12 (firstn 12 (skipn 20 j))])
        by (eapply rw_cells_transport; [exact K2| exact MU1| exact WM1| apply DJW; cbn; lia]).
      assert (K4F : rw_cells psegs m1 (R + 44) [CB 276 (firstn 276 (skipn 44 j))])
        by (eapply rw_cells_transport; [exact K4| exact MU1| exact WM1| apply DJW; cbn; lia]).
      pose proof (rwc_join _ _ _ _ _ K0F
                    (rwc_join _ _ _ _ _ DIN1
                      (rwc_join _ _ _ _ _ K2F
                        (rwc_join _ _ _ _ _ DOUT1 K4F ltac:(cbn [cells_size csize]; lia))
                        ltac:(cbn [cells_size csize]; lia))
                      ltac:(cbn [cells_size csize]; lia))
                    ltac:(cbn [cells_size csize]; lia)) as ALL.
      eexists. exact (rwc_flat _ _ _ ALL). }
    destruct (dsf_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR1) as (F03 & F1 & F2 & FS).
    split; [exact F03|]. split; [exact F1|]. split; [exact F2|]. split; [exact FS|].
    split; [reflexivity| exact HIO]. }
  assert (ZDS1 : rw_cells psegs m1 (R + 8)
                   (zpub (Q + Z.of_nat 0) (rlen (m_din z r1)) (zc_dtin z (m_ds z r1)) (addr (m_cbuf z r1))
                      (U_deflate_step.ds_room fl room) (zc_dtout z (m_ds z r1)) p1 p1')).
  { cbn [m_din m_ds m_cbuf mset_din r1]. replace (Q + Z.of_nat 0) with Q by lia. apply zpub_join.
    - apply zhead_join; [exact DIN1|]. eapply rw_cells_transport; [exact Z1t| exact MU1| exact WM1|].
      apply DJW; cbn; lia.
    - eapply rwc_eq; [exact DOUT1| lia].
    - eapply rw_cells_transport; [exact Z1c| exact MU1| exact WM1| apply DJW; cbn; lia]. }
  (* the end of every path: back at the caller, the run as the model's next *)
  assert (CLOSE : forall (b : bool) (r' : mrun z) (s' : St) (m' : mem) (x4' x5' x1' x2' : word)
                         (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
            dsi c s m sp tp lo Ob pl R PL Q p l0 (wz (fl - 1)) (wz (Z.b2z (fl =? 4))) (wz (R + 8)) x4' x5' x1' x2'
              (dsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) r' s' m' ->
            frm0 fc' -> (b = true -> m_iin z r' = []) ->
            0 <= zc_dtin z (m_ds z r') <= zc_dtin z (m_ds z r) + (Q + rlen p - Q) ->
            Qpost (b, r') s'
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (if b then 0 else 1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5
                       s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegs))).
  { intros b r' s' m' x4' x5' x1' x2' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc'
      (E' & FR' & RC' & ES' & EW' & PC' & DA' & J' & _ & _ & _ & _ & _ & HIO') FRM' EI' DT'.
    unfold Qpost.
    exists t0', t1', t2', (wz (if b then 0 else 1)), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact E'|]. split; [exact FR'|].
    split.
    { eapply keeps_incl; [exact (DA' Obs eq_refl)|]. intros y Hy. destruct Hy as [<-|[]].
      unfold fp_of. apply in_map_iff. exists (pb, kb). split; [reflexivity| exact INB]. }
    split; [reflexivity|]. split; [exact RC'|]. split; [exact ES'|]. split; [exact EW'|].
    split; [cbn [fst snd]; lia|]. split; [exact EI'|]. split; [exact J'|]. split; [exact HIO'| cbn [fst snd]; lia]. }
  (* the deflate loop *)
  apply (implM_ebind e MON).
  eapply (ds_mdloop fuel) with (r := r1) (k := 0%nat) (QP := Q) (p := p) (FL := fl) (ROOM := room) (STD := 0);
    [exact FIX| exact DSI1| exact FRM| exact II| exact RFL| unfold RT_PIECE_MAX; lia|
     unfold rlen, RT_PIECE_MAX in *; lia| unfold RT_STALL_MAX; lia|
     lia|
     reflexivity| lia| lia| | exact FPP| exact RPM| (cbn [m_ds mset_din r1]; lia)|
     (cbn [m_ds m_din mset_din r1]; lia)| lia| exact ZDS1| | |].
  - (* p is the piece itself *)
    rewrite Z.sub_diag. cbn [Z.to_nat skipn]. rewrite <- (zbytes_length p), firstn_all. reflexivity.
  - (* deflate ended, and so has inflate *)
    intros r' s' m' x4' x5' x1' x2' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' D' FR' EI' DT' F4E.
    cbv beta iota. apply (implM_eret e MON). apply evt_done.
    eapply CLOSE; [exact D'| exact FR'| intros _; exact EI'| exact DT'].
  - (* a break *)
    intros r' s' m' x1' x2' STD' MV9' AOUT' RET' MADE' STF' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5'
      t6' F' fc' D' FR' EI' ED' F4' AO' RT' RR' MVR' SR' MR' DT'.
    cbv beta iota.
    pose proof D' as (E' & FRA' & RC' & ES' & EW' & PC' & DA' & J' & FL03' & FX1' & FX2' & FSV' & SVZ' & HIO').
    destruct (totals_cells r' s' m' R PL RC' HIO') as (ITO & DTI & CEN' & ITR).
    pose proof RC' as ((_ & (n1' & o1' & q1' & p1'' & p1''' & C1') & _) & _ & _).
    pose proof (zpub_reads _ _ _ _ _ _ _ _ _ _ C1') as (AI' & _ & _).
    rewrite ED' in AI'. change (rlen (@nil Z)) with 0 in AI'.
    pose proof (L_stk _ _ _ _ _ _ _ E') as STK'.
    assert (STK1' : stk psegs m' lo (bv_unsigned (wz (bv_unsigned sp - 160)))).
    { rewrite HS1. exact (proj1 (stk_split psegs m' lo (bv_unsigned sp - 160) (bv_unsigned sp) STK' ltac:(lia))). }
    assert (FRC' : rw_cells psegs m' (bv_unsigned (wz (bv_unsigned sp - 160)))
                     (UU_deflate_step.dsu_frame l0 (wz (fl - 1)) (wz (Z.b2z (fl =? 4))) (wz (R + 8)) (wz STD') (wz MV9') x1' x2' ra s0 s1
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { rewrite HS1. apply dsf_join; [exact FL03'| exact FX1'| exact FX2'| exact FSV']. }
    assert (SPE : wz (bv_unsigned (wz (bv_unsigned sp - 160)) + 160) = sp).
    { rewrite HS1. replace (bv_unsigned sp - 160 + 160) with (bv_unsigned sp) by lia. apply Z_to_bv_bv_unsigned. }
    destruct ((fl =? RZ_PARTIAL_FLUSH) || (fl =? RZ_SYNC_FLUSH) || (fl =? RZ_FULL_FLUSH)) eqn:MK.
    + (* a marker flush: drain inflate *)
      assert (FL13 : 1 <= fl <= 3).
      { unfold RZ_PARTIAL_FLUSH, RZ_SYNC_FLUSH, RZ_FULL_FLUSH in MK.
        destruct (Z.eqb_spec fl 1), (Z.eqb_spec fl 2), (Z.eqb_spec fl 3); cbn in MK; try discriminate; lia. }
      destruct fuel as [|f'].
      { cbn [minflate_drain]. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. }
      cbn [minflate_drain].
      destruct (Z.ltb_spec (zc_itout z (m_is z r')) (zc_dtin z (m_ds z r'))) as [LT|GE]; cbv beta iota.
      * (* inflate behind: segment 5c, then the drain loop *)
        destruct (m_end z r') eqn:EEND; cbv beta iota; [apply (implM_eabort e MON)|].
        try rewrite EEND in CEN'.
        pose proof UU_deflate_step.dsu_s5c_proof as W. unfold UU_deflate_step.dsu_s5c_stmt in W.
        eapply implM_evt.
        { apply (W ra' (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   l0 x1' x2' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc' m' R fl (addr (m_cbuf z r')) RET' MADE'
                   (U_deflate_step.ds_room fl room) STF' AOUT' MADE' (Z.b2z (fl =? 4)) STD' MV9' 0
                   (zc_itout z (m_is z r')) (zc_dtin z (m_ds z r'))).
          all: first [exact FRC'| (eapply roc_eq; [exact AI'| lia])| exact ITO| exact DTI| exact CEN'| (unfold RT_STALL_MAX in *; lia)| lia]. }
        intros ms1 ->. rewrite HS1.
        eapply (drain_ic f' (ds_drain f')) with (ST := 0);
          [exact FIX| exact D'| exact FR'| exact EEND| lia| lia| exact EI'| |].
        { intros r'' s'' m'' x2'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc'' D''
            FR'' EQ'' EI'' ED'' EDI'' EC'' EO''.
          eapply CLOSE; [exact D''| exact FR''| intros _; exact EI''| rewrite ED''; exact DT']. }
        { intros r'' s'' m'' x2'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc'' D''
            FR'' ED''.
          eapply CLOSE; [exact D''| exact FR''| intros H; discriminate H| rewrite ED''; exact DT']. }
      * destruct (Z.eqb_spec (zc_itout z (m_is z r')) (zc_dtin z (m_ds z r'))) as [EQ|NE]; cbv beta iota;
          [| apply (implM_eabort e MON)].
        (* inflate caught up: return (segment 5d) *)
        apply (implM_eret e MON).
        pose proof UU_deflate_step.dsu_s5d_proof as W. unfold UU_deflate_step.dsu_s5d_stmt in W.
        rewrite <- EQ in DTI.
        eapply evt_mono.
        { apply (W ra' (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   l0 x1' x2' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc' m' lo R fl (addr (m_cbuf z r')) RET' MADE'
                   (U_deflate_step.ds_room fl room) STF' AOUT' MADE' (Z.b2z (fl =? 4)) STD' MV9' 0
                   (zc_itout z (m_is z r'))).
          all: first [exact STK1'| exact FRC'| (eapply roc_eq; [exact AI'| lia])| exact ITO| exact DTI| exact (L_mi _ _ _ _ _ _ _ E')|
                      (rewrite HS1; lia)| (unfold RT_STALL_MAX in *; lia)| lia]. }
        intros ms' (-> & _). rewrite SPE.
        eapply CLOSE; [exact D'| exact FR'| intros _; exact EI'| exact DT'].
    + (* no marker: return (segment 5r) *)
      assert (FL05 : fl = 0 \/ fl = 5).
      { unfold RZ_PARTIAL_FLUSH, RZ_SYNC_FLUSH, RZ_FULL_FLUSH in MK.
        destruct (Z.eqb_spec fl 1), (Z.eqb_spec fl 2), (Z.eqb_spec fl 3); cbn in MK; try discriminate; lia. }
      apply (implM_eret e MON).
      pose proof UU_deflate_step.dsu_s5r_proof as W. unfold UU_deflate_step.dsu_s5r_stmt in W.
      eapply evt_mono.
      { apply (W ra' (wz (bv_unsigned sp - 160)) gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                 l0 x1' x2' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc' m' lo R fl (addr (m_cbuf z r')) RET' MADE'
                 (U_deflate_step.ds_room fl room) STF' AOUT' MADE' (Z.b2z (fl =? 4)) STD' MV9' 0).
        all: first [exact STK1'| exact FRC'| (eapply roc_eq; [exact AI'| lia])| exact FL05| exact (L_mi _ _ _ _ _ _ _ E')| (rewrite HS1; lia)|
                    (unfold RT_STALL_MAX in *; lia)| lia]. }
      intros ms' (-> & _). rewrite SPE.
      eapply CLOSE; [exact D'| exact FR'| intros _; exact EI'| exact DT'].
  - (* inflate_call returned RT_STOP: deflate_step returns 1 *)
    intros r' s' m' x4' x5' x1' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' D' FR' DT'.
    cbv beta iota. apply (implM_eret e MON). apply evt_done.
    eapply CLOSE; [exact D'| exact FR'| intros H; discriminate H| exact DT'].
Qed.

End DStepF.
