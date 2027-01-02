(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2IcWB.v from ZL2W/RtM2IcWA.v, stage md5                                  *)
(** * ZL2W.RtM2IcWB — (g-residue,           ;       's ASan composition): inflate_call's contract in whole-file mode
      on the round-trip ASan image, at RtM2CoreB's core; deflate_step's ASan contract composes it.  RtM2IcW's proof,
      re-cut over UB_inflate_call's walks (s1 at every 64-bit ik as UB_ic_s1w, s2m0, s2m1, s3) and the ASan contracts
      of inflate (RtM2ZDefsB) and memcmp (RtM2DefsB), on statement layer DRAFT r2 (RtM2ShB).  The pre adds the run's
      and the plan's shadow ([rsha]), the plan as client memory, the moved flag's shadow granule and the data's
      addressability; the shadow passes inflate_call's own stores (below lo, LA4) and inflate's frame (LA2); [acc] of
      inflate's input and room comes from the owned blocks (LA3). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2KitB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB
  AsanUbsan.ZL2W.RtM2ZDefsB AsanUbsan.ZL2W.RtM2CoreB AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2KitB3
  AsanUbsan.ZL2W.RtM2RunInitB AsanUbsan.ZL2W.RtM2RunB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_inflate_call
  Core.ZL2W.U_rt_plan_chain AsanUbsan.ZL2W.UB_inflate_call AsanUbsan.ZL2W.UB_ic_s1w.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** RtM2IcW's cell kit, on this image *)
Lemma zpub_splitA : forall m S nin ain tin nout aout tout p1 p2,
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

Lemma zpub_joinA : forall m S nin ain tin nout aout tout p1 p2,
  rw_cells psegs m S [C8 (wz nin); C4 (wz ain); CB 4 p1; C8 (wz tin)] ->
  rw_cells psegs m (S + 24) [C8 (wz nout); C4 (wz aout)] ->
  rw_cells psegs m (S + 36) [CB 4 p2; C8 (wz tout)] ->
  rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2).
Proof.
  intros m S nin ain tin nout aout tout p1 p2 H1 H2 H3.
  exact (rwc_join _ _ _ _ _ H1 (rwc_join _ _ _ _ _ H2 H3 ltac:(cbn [cells_size csize]; lia))
           ltac:(cbn [cells_size csize]; lia)).
Qed.

Lemma c3_splitA : forall m A (a b c : word) d, rw_cells psegs m A [C8 a; C8 b; C8 c; C4 d] ->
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

Lemma c3_joinA : forall m A (a b c : word) d, rw_cells psegs m A [C8 a] -> rw_cells psegs m (A + 8) [C8 b] ->
  rw_cells psegs m (A + 16) [C8 c] -> rw_cells psegs m (A + 24) [C4 d] -> rw_cells psegs m A [C8 a; C8 b; C8 c; C4 d].
Proof.
  intros m A a b c d H1 H2 H3 H4.
  exact (rwc_join _ _ _ _ _ H1 (rwc_join _ _ _ _ _ H2 (rwc_join _ _ _ _ _ H3 H4 ltac:(cbn [cells_size csize]; lia))
           ltac:(cbn [cells_size csize]; lia)) ltac:(cbn [cells_size csize]; lia)).
Qed.

Lemma esw_splitA : forall m R PE n off,
  rw_cells psegs m (R + 264) [C8 (wz PE); C8 (wz n); C8 (wz off); C4 (wz (-1))] ->
  rw_cells psegs m (R + 264) [C8 (wz PE); C8 (wz n)] /\ rw_cells psegs m (R + 280) [C8 (wz off)]
  /\ rw_cells psegs m (R + 288) [C4 (wz (-1))].
Proof.
  intros m R PE n off H.
  assert (H' : rw_cells psegs m (R + 264) ([C8 (wz PE); C8 (wz n)] ++ [C8 (wz off)] ++ [C4 (wz (-1))])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H']. apply rwc_app in H'. destruct H' as [H2 H3].
  cbn [cells_size csize] in *.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]| eapply rwc_eq; [exact H3| lia]].
Qed.

Lemma esw_joinA : forall m R PE n off,
  rw_cells psegs m (R + 264) [C8 (wz PE); C8 (wz n)] -> rw_cells psegs m (R + 280) [C8 (wz off)] ->
  rw_cells psegs m (R + 288) [C4 (wz (-1))] ->
  rw_cells psegs m (R + 264) [C8 (wz PE); C8 (wz n); C8 (wz off); C4 (wz (-1))].
Proof.
  intros m R PE n off H1 H2 H3.
  exact (rwc_join _ _ _ _ _ H1 (rwc_join _ _ _ _ _ H2 H3 ltac:(cbn [cells_size csize]; lia))
           ltac:(cbn [cells_size csize]; lia)).
Qed.

Lemma istep_slotA : forall m PL pl (k : nat), plan_cellsA m PL pl -> plan_ok pl ->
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
  pose proof (PI _ (conj (Nat.le_0_l _) KM)) as H. unfold U_rt_plan_chain.step_cells in H.
  unfold istep. fold ix. rewrite <- IXE.
  assert (H' : rw_cells psegs m (PL + 240 + 24 * Z.of_nat ix)
                 ([C8 (wz (st_in (nth ix (p_i pl) U_rt_plan_chain.dflt_step)))]
                  ++ [C8 (wz (st_out (nth ix (p_i pl) U_rt_plan_chain.dflt_step)))]
                  ++ [C4 (wz (st_flush (nth ix (p_i pl) U_rt_plan_chain.dflt_step)))]))
    by exact H.
  apply rwc_app in H'. destruct H' as [_ H']. apply rwc_app in H'. destruct H' as [HO HF]. cbn [cells_size csize] in *.
  split; [eapply roc_eq; [exact (proj1 HO)| lia]|]. split; [eapply roc_eq; [exact (proj1 HF)| lia]|].
  split; [exact (proj1 PNI)|]. split; [apply IOK; exact KM| exact NI].
Qed.

Lemma istep_fl6A : forall pl (k : nat), plan_ok pl -> iflush_ok pl -> 0 <= st_flush (istep pl k) <= 6.
Proof.
  intros pl k (_ & NI & _) IFL.
  pose proof (Z.mod_pos_bound (Z.of_nat k mod 2 ^ 64) (Z.of_nat (p_ni pl)) ltac:(lia)) as MB.
  set (ix := Z.to_nat ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl))).
  assert (IXE : Z.of_nat ix = (Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl)) by (unfold ix; rewrite Z2Nat.id; lia).
  unfold istep. fold ix. apply IFL. lia.
Qed.

Lemma leqb_trueA : forall a b, leqb a b = true -> a = b.
Proof. intros a b H. unfold leqb in H. destruct (list_eq_dec Z.eq_dec a b) as [E|_]; [exact E| discriminate]. Qed.

Lemma wr_at_subA : forall (m : mem) a n n', wr_at psegs m a n -> 0 <= n' <= n -> wr_at psegs m a n'.
Proof. intros m a n n' (H0 & H1 & H) Hn. split; [lia|]. split; [lia|]. intros i Hi. apply H. lia. Qed.

Lemma bytes_at_skip_takeA : forall (m : mem) A (bs : list byte) (k j : nat), bytes_at psegs m A bs ->
  (k <= length bs)%nat -> bytes_at psegs m (A + Z.of_nat k) (firstn j (skipn k bs)).
Proof.
  intros m A bs k j H Hk.
  rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Nat.min k (length bs)) with k in H by lia.
  rewrite <- (firstn_skipn j (skipn k bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Lemma bytes_at_skipA : forall (m : mem) A (bs : list byte) (k : nat), bytes_at psegs m A bs ->
  (k <= length bs)%nat -> bytes_at psegs m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk.
  rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Nat.min k (length bs)) with k in H by lia. exact H.
Qed.

Lemma Forall_firstnA : forall {A} (P : A -> Prop) k l, Forall P l -> Forall P (firstn k l).
Proof. intros A P k l H. rewrite <- (firstn_skipn k l) in H. apply Forall_app in H. exact (proj1 H). Qed.

Lemma Forall_skipnA : forall {A} (P : A -> Prop) k l, Forall P l -> Forall P (skipn k l).
Proof. intros A P k l H. rewrite <- (firstn_skipn k l) in H. apply Forall_app in H. exact (proj2 H). Qed.

Lemma rlen_skipnA : forall (l : list Z) k, 0 <= k <= rlen l -> rlen (skipn (Z.to_nat k) l) = rlen l - k.
Proof. intros l k H. unfold rlen in *. rewrite length_skipn. lia. Qed.

Lemma zbytes_skipnA : forall (l : list Z) k, zbytes (skipn k l) = skipn k (zbytes l).
Proof. intros l k. unfold zbytes. symmetry. apply skipn_map. Qed.

Lemma zbytes_firstnA : forall (l : list Z) k, zbytes (firstn k l) = firstn k (zbytes l).
Proof. intros l k. unfold zbytes. symmetry. apply firstn_map. Qed.

Lemma zbytes_lengthA : forall (l : list Z), length (zbytes l) = length l.
Proof. intros l. unfold zbytes. apply length_map. Qed.

Lemma es_whole_invA : forall {ptr : Type} (es : @msrc ptr) exp, es_whole es exp -> exists off, es = MWhole exp off.
Proof. intros ptr es exp H. destruct es as [exp' off|fd eb buf]; cbn in H; [subst; exists off; reflexivity| contradiction]. Qed.

Lemma bytes_keepsA : forall V (m m' : mem) A bs, keeps psegs V m m' -> bytes_at psegs m A bs ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> ~ outside V x) -> bytes_at psegs m' A bs.
Proof.
  intros V m m' A bs K B H. eapply bytes_at_agree; [exact B|]. intros x Hx. exact (proj1 (K x (H _ Hx))).
Qed.

Lemma fp_of_appI : forall {ptr} (addr : ptr -> Z) (O1 O2 : list (ptr * Z)),
  fp_of addr (O1 ++ O2) = fp_of addr O1 ++ fp_of addr O2.
Proof. intros ptr addr O1 O2. unfold fp_of. apply map_app. Qed.

Lemma ic_ie_endA : forall rc, U_inflate_call.ic_ie rc (wz 0) = wz (Z.b2z (false || (rc =? 1))).
Proof. intros rc. unfold U_inflate_call.ic_ie. destruct (rc =? 1); reflexivity. Qed.

Lemma ic_moved_usedA : forall AIN used, 0 <= used <= AIN ->
  U_inflate_call.ic_moved 0 (AIN - used) AIN = Z.b2z (negb (0 =? 0) || negb (used =? 0)).
Proof.
  intros AIN used H. unfold U_inflate_call.ic_moved. cbn [Z.eqb andb negb orb].
  destruct (Z.eqb_spec (AIN - used) AIN), (Z.eqb_spec used 0); cbn; lia.
Qed.

(**         (B,           ): A's sanitizer bundles kept as LOCAL names (A's bodies, over B's ib_shR), so the A
    proof's bookkeeping carries; the B walk's own premise forms are derived from them at each segment. *)
Definition ica_far (a n b k : Z) : Prop := a + n <= b \/ b + k <= a.
Definition ica_shP (m : mem) (lo R PL : Z) : Prop :=
  UB_inflate_call.ib_shR m lo R /\ PL mod 8 = 0 /\ zshR psegs m PL 54 /\ shad PL + 54 <= lo /\ ica_far (shad PL) 54 R 320.
Definition ica_shM (m : mem) (lo R MV S3 : Z) : Prop :=
  UB_inflate_call.ib_shR m lo R /\ S3 mod 8 = 0 /\ zshR psegs m (S3 + 248) 1 /\ zshR psegs m MV 1 /\
  shad (S3 + 248) + 1 <= lo /\ shad MV + 1 <= lo /\
  ica_far (shad (S3 + 248)) 1 R 320 /\ ica_far (shad (S3 + 248)) 1 MV 4 /\
  ica_far (shad MV) 1 R 320 /\ ica_far (shad MV) 1 MV 4 /\ ica_far (shad R) 40 MV 4.

(** B: one shadow byte of a cell inside an aligned region whose shadow is below lo and off rt_run *)
Lemma ib_shx_in : forall lo R B nB a, B mod 8 = 0 -> B <= a -> a < B + 8 * nB -> shad B + nB <= lo ->
  ica_far (shad B) nB R 320 -> UB_inflate_call.ib_shx lo R a 1.
Proof. intros lo R B nB a HB H1 H2 H3 H4. unfold UB_inflate_call.ib_shx, ica_far, shad in *. Z.div_mod_to_equations. lia. Qed.

(** B: a 4-aligned word whose granule's shadow byte is zero is addressable *)
Lemma acc_mv4 : forall (m : mem) MV, 0 <= MV -> MV mod 4 = 0 -> zshR psegs m MV 1 -> acc psegs m MV 4.
Proof.
  intros m MV H0 H4 Z1. apply (acc_of_zshR m (8 * (MV / 8)) 1 MV 4).
  - rewrite Z.mul_comm. apply Z.mod_mul. lia.
  - Z.div_mod_to_equations. lia.
  - unfold zshR in *. replace (shad (8 * (MV / 8))) with (shad MV); [exact Z1|].
    unfold shad. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity.
  - Z.div_mod_to_equations. lia.
  - cbn [Z.of_nat]. Z.div_mod_to_equations. lia.
Qed.

(** B: the both-image walk's sanitizer bundle (ib_chk) from A's (ica_shM) and the word alignment of MV *)
Lemma ib_chk_of_shM : forall (m : mem) lo R MV S3, ica_shM m lo R MV S3 -> 0 <= MV -> MV mod 4 = 0 -> 0 <= S3 ->
  UB_inflate_call.ib_chk m lo R MV S3.
Proof.
  intros m lo R MV S3 (SR & S8 & ZS & ZM & L1 & L2 & F1 & F2 & F3 & F4 & F5) H0 H4 HS.
  unfold UB_inflate_call.ib_chk, UB_inflate_call.ib_shx, ica_far in *.
  split; [exact SR|]. split; [exact H4|].
  split; [eapply (acc_of_zshR m (S3 + 248) 1); [rewrite Zplus_mod, S8; reflexivity| lia| exact ZS| lia| cbn [Z.of_nat]; lia]|].
  split; [split; [exact L1| exact F1]|].
  split; [exact (acc_mv4 m MV H0 H4 ZM)|].
  split; [split; [exact L2| exact F3]|].
  exact F5.
Qed.

Ltac unrl := repeat match goal with H : rlp _ _ _ _ |- _ => unfold rlp in H end.
Ltac unfar := repeat match goal with H : ica_far _ _ _ _ |- _ => unfold ica_far in H end.
Ltac djic := cbn [disjoint_from app cells_size csize zpub UB_inflate_call.ib_frame Z.of_nat]; repeat split;
  first [lia | match goal with H : rlp _ _ _ _ |- _ => let H2 := fresh in pose proof H as H2; unfold rlp in H2; lia end].
(** a shadow run apart from writes at or above lo *)
Ltac djs := cbn [disjoint_from Z.of_nat]; repeat split;
  first [lia | exact I | match goal with H : ica_far _ _ _ _ |- _ =>
                           let H2 := fresh in pose proof H as H2; unfold ica_far in H2; lia end].

Section IcA.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable zstk : rt_zcallee -> Z.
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
(* r7 (          's cure (R), mirrored): L_owr left this Section; obuf's writability is in rcellsA *)
Hypothesis LSE : law_sha_env env.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSO : law_sha_owned addr env.
Hypothesis LSP : law_sha_place env client.
(** r3: LA5, and the client laws (the run and the plan may lie in a fake frame below lo) *)
Hypothesis LSA : law_sha_apart env client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis INFLATE : rta_inflate_spec z addr env frame client zstk isr isown.
Hypothesis MEMCMP : rta_memcmp_spec addr env frame cstk.
Variable icstk : Z.
Hypothesis HIC : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 112 + zstk ZInflate <= icstk /\ 112 + cstk RCMemcmp <= icstk.

Local Notation rcore := (rcore_cA z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

(** inflate_call in whole-file mode on the ASan image, given [IKP] of the step count (RtM2IcW.ic_whole_spec_gen, plus
    the shadow premises) *)
Definition ic_whole_spec_genA (IKP : nat -> Prop) : Prop :=
  forall (Ob : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL PE MV : Z) (exp : list Z),
  call_contract psegs env frame rtb_inflate_call_entry icstk (Ob ++ rown r) (minflate_call e z pl fuel r)
    [(R, R + RT_RUN); (MV, MV + 4)] ((R + 8, R + 120) :: fp_of addr (Ob ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]))
    (fun res => Ob ++ rown (snd res))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz MV
       /\ rcore r s m R PL /\ es_relA addr (m_es z r) PE m R /\ es_whole (m_es z r) exp
       /\ plan_cellsA m PL pl /\ plan_ok pl
       /\ bytes_at psegs m PE (zbytes exp) /\ Forall (fun x => 0 <= x < 256) exp /\ client c s sp PE (rlen exp)
       /\ ((PE + rlen exp <= MV \/ MV + 4 <= PE) /\ (PE + rlen exp <= R \/ R + RT_RUN <= PE))
       /\ m_end z r = false /\ IKP (m_ik z r) /\ zc_itout z (m_is z r) = es_off (m_es z r)
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ (exists xmv : word, rw_cells psegs m MV [C4 xmv])
       /\ client c s sp R RT_RUN /\ client c s sp MV 4
       /\ bv_unsigned sp <= MV /\ (0 <= R /\ MV + 4 <= 2 ^ 64 /\ (MV + 4 <= R \/ R + RT_RUN <= MV)) /\ R + RT_RUN <= 2 ^ 64
       /\ (0 <= PL /\ (MV + 4 <= PL \/ PL + 432 <= MV)) /\ PL + 432 <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R)
       /\ (R mod 8 = 0 /\ iflush_ok pl)
       /\ rsha m R PL /\ client c s sp PL 432 /\ zshR psegs m MV 1 /\ acc psegs m PE (rlen exp)
       (* B (       ): UBSan's trap premises of the both-image walk, as RtM2UIcW's (       ) *)
       /\ (0 < PL /\ PL mod 8 = 0 /\ MV mod 4 = 0 /\ 0 < PE))
    (fun res s' m' a0' =>
       a0' = wz 0 /\ fst (fst res) = true
       /\ rcore (snd res) s' m' R PL /\ es_relA addr (m_es z (snd res)) PE m' R /\ es_whole (m_es z (snd res)) exp
       /\ zc_itout z (m_is z (snd res)) = es_off (m_es z (snd res))
       /\ rw_cells psegs m' MV [C4 (wz (Z.b2z (snd (fst res))))]
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])
       /\ m_ds z (snd res) = m_ds z r /\ m_din z (snd res) = m_din z r
       /\ m_cbuf z (snd res) = m_cbuf z r /\ m_obuf z (snd res) = m_obuf z r
       /\ m_ik z (snd res) = S (m_ik z r) /\ (m_iin z r = [] -> m_iin z (snd res) = [])).

Definition ic_whole_specA : Prop := ic_whole_spec_genA (fun _ => True).

Lemma implM_mchk3A : forall {B} rc (k : @M St B) s Q ms,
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

Lemma in_fp_not_outsideA : forall (O : list (ptr * Z)) p n x, In (p, n) O -> addr p <= x < addr p + n ->
  ~ outside (fp_of addr O) x.
Proof.
  intros O p n x HI Hx Ho. apply (proj1 (outside_In _ x) Ho (addr p) (addr p + n)); [| exact Hx].
  unfold fp_of. apply in_map_iff. exists (p, n). split; [reflexivity| exact HI].
Qed.

Lemma apart_writesA : forall c s m O sp tp lo (Xc W : list (Z * Z)),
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

(** r3: a cell list carried by an [agree_outK] lies in the kept region; a store's writes lie at or above lo or in
    the run *)
Local Ltac ktac := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
  cbn [cells_size csize zpub UB_inflate_call.ib_frame] in Hx; unfold kreg; lia.
Local Ltac fwr CL := repeat first [apply Forall_nil | apply Forall_cons;
  [first [left; cbn [fst]; lia | right; eexists; eexists; split; [exact CL| cbn [fst snd]; lia]]|]].

Theorem ic_wholeA : ic_whole_specA.
Proof.
  unfold ic_whole_specA, ic_whole_spec_genA.
  intros Ob pl fuel r R PL PE MV exp ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo E PRE AL ALN FRM.
  destruct PRE as (A0 & A1 & RC & ES & EW & PC & POK & DA & FDA & CLE & DPE & ME & IKB & HIO & (j320 & J) & (xmv & CMV)
                   & CLR & CLM & SPM & MVR & RR & MVP & PLR & APL & (RM8 & IFL) & ((_ & ZR) & (PM8 & ZP)) & CLP & ZMV
                   & ACCPE & (PLpos & _ & MV4 & PEpos)).
  cbv beta in IKB.
  subst a0 a1.
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  destruct HIC as (HZ1 & HZ2 & HB1 & HB2).
  unfold RT_RUN in RR, APL, CLR, DPE, MVR.
  (* r3: the placements, folded (RtM2ShB.rlp) *)
  destruct DPE as [DPM DPR]. change (rlp PE (rlen exp) MV (MV + 4)) in DPM. change (rlp PE (rlen exp) R (R + 320)) in DPR.
  destruct MVR as (R0 & MV64 & MVR). change (rlp MV 4 R (R + 320)) in MVR.
  destruct MVP as [PL0 MVP]. change (rlp MV 4 PL (PL + 432)) in MVP.
  pose proof CLAWS as CLW. destruct CLW as (_ & CLK & LCS).
  pose proof (rlp_of env client _ _ _ _ _ _ _ R 320 LCS E CLR) as RLO.
  pose proof (rlp_of env client _ _ _ _ _ _ _ PL 432 LCS E CLP) as PLO.
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0. pose proof STK0 as (LO0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPRG. unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  (* the ASan constants, and where the shadow of the run, the plan, *moved and the data lies (LA1, LA4) *)
  destruct (LSE _ _ _ _ _ _ _ E) as ((SHC & _) & DYN).  (* r5: LA1 has no free-stack conjunct *)
  pose proof (sha_place_al env client _ _ _ _ _ _ _ R 320 LSP E CLR RM8 ltac:(lia)) as SRL.
  pose proof (sha_place_al env client _ _ _ _ _ _ _ PL 432 LSP E CLP PM8 ltac:(lia)) as SPLo.
  replace ((320 + 7) / 8) with 40 in SRL by reflexivity. replace ((432 + 7) / 8) with 54 in SPLo by reflexivity.
  pose proof (LSP _ _ _ _ _ _ _ MV 4 MV E CLM ltac:(lia)) as SMV.
  assert (SPE : forall x, PE <= x < PE + rlen exp -> shad x < lo)
    by (intros x Hx; exact (LSP _ _ _ _ _ _ _ PE (rlen exp) x E CLE Hx)).
  assert (SPLx : forall x, PL <= x < PL + 432 -> shad x < lo)
    by (intros x Hx; exact (LSP _ _ _ _ _ _ _ PL 432 x E CLP Hx)).
  (* r3: the shadow of the run, the plan and *moved apart from the run and *moved (LA5), folded as ica_far *)
  assert (CM1x : client c s sp MV 1) by (eapply L_csub; [exact CLM| lia| lia| lia]).
  assert (FRR : ica_far (shad R) 40 R 320).
  { pose proof (sha_apart_8 env client _ _ _ _ _ _ _ R 320 R 320 LSA E CLR RM8 ltac:(lia) ltac:(reflexivity) CLR
                  ltac:(lia)) as H.
    replace (320 / 8) with 40 in H by reflexivity. exact H. }
  assert (FRV : ica_far (shad R) 40 MV 4).
  { pose proof (sha_apart_8 env client _ _ _ _ _ _ _ R 320 MV 4 LSA E CLR RM8 ltac:(lia) ltac:(reflexivity) CLM
                  ltac:(lia)) as H.
    replace (320 / 8) with 40 in H by reflexivity. exact H. }
  assert (FPR : ica_far (shad PL) 54 R 320).
  { pose proof (sha_apart_8 env client _ _ _ _ _ _ _ PL 432 R 320 LSA E CLP PM8 ltac:(lia) ltac:(reflexivity) CLR
                  ltac:(lia)) as H.
    replace (432 / 8) with 54 in H by reflexivity. exact H. }
  assert (FMR : ica_far (shad MV) 1 R 320)
    by exact (sha_apart_1 env client _ _ _ _ _ _ _ MV R 320 LSA E CM1x CLR ltac:(lia)).
  assert (FMM : ica_far (shad MV) 1 MV 4)
    by exact (sha_apart_1 env client _ _ _ _ _ _ _ MV MV 4 LSA E CM1x CLM ltac:(lia)).
  set (sp1 := wz (bv_unsigned sp - 112)).
  assert (HS1 : bv_unsigned sp1 = bv_unsigned sp - 112) by (unfold sp1; apply unsigned_lit; lia).
  assert (AL1 : bv_unsigned sp1 mod 16 = 0) by (rewrite HS1; Z.div_mod_to_equations; lia).
  (* the run's pieces *)
  destruct RC as (RCL & DS & IS).
  destruct RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (nin & o2 & q2 & p2 & p2' & C2 & BIN & FIN & LIN) & C3
                   & RDIN & RIIN & BOK & WCB0 & WOB0).
  destruct (es_whole_invA _ _ EW) as [off EES].
  pose proof ES as ES0. rewrite EES in ES0. cbn [es_relA] in ES0. destruct ES0 as (ESC & ESB & ROFF & RPE & RPEN).
  rewrite EES in HIO. cbn [es_off] in HIO.
  pose proof (zpub_readsA _ _ _ _ _ _ _ _ _ _ C2) as (AINC & _ & _).
  replace (R + 120 + 8) with (R + 128) in AINC by lia.
  destruct (zpub_splitA _ _ _ _ _ _ _ _ _ _ C2) as (Z2a & Z2b & Z2c).
  replace (R + 120 + 24) with (R + 144) in Z2b by lia. replace (R + 120 + 36) with (R + 156) in Z2c by lia.
  destruct (c3_splitA _ _ _ _ _ _ C3) as (CCB & COB & CIK & CEN).
  replace (R + 232 + 8) with (R + 240) in COB by lia. replace (R + 232 + 16) with (R + 248) in CIK by lia.
  replace (R + 232 + 24) with (R + 256) in CEN by lia.
  destruct (esw_splitA _ _ _ _ _ ESC) as (ESX & ESO & ESF).
  destruct (istep_slotA m PL pl (m_ik z r) PC POK) as (SLO & SLF & SNI & (SIN & SOUT & SFL) & NIR).
  set (st := istep pl (m_ik z r)) in *.
  pose proof (istep_fl6A pl (m_ik z r) POK IFL) as FL6. fold st in FL6.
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
      rewrite E0. split; [apply bytes_at_nilA; lia|]. unfold rlen. cbn [length Z.of_nat].
      split; [lia|]. split; [lia| left; split; [reflexivity| rewrite N0; reflexivity]].
    - exists nin. split; [exact Z2a|]. split; [exact BIN|]. pose proof BIN as (B0 & _). unfold RT_PIECE_MAX in U1.
      split; [lia|]. split; [lia| right; lia]. }
  destruct PIN as (P & Z2a' & BIN' & P0 & P1 & PLOC).
  clear Z2a BIN LIN.
  (* segment 1 (at every 64-bit ik): the 112-byte frame; is.next_out = obuf, is.avail_out = st.out; ik++ *)
  assert (SHP : ica_shP m lo R PL).
  { unfold ica_shP, UB_inflate_call.ib_shR.
    split; [split; [exact RM8| split; [exact ZR| split; [lia| exact FRR]]]|].
    split; [exact PM8|]. split; [exact ZP|]. split; [lia| exact FPR]. }
  pose proof UB_ic_s1w.icb_s1w_proof as W1. unfold UB_ic_s1w.icb_s1w_stmt in W1.
  unfold minflate_call. cbv zeta. fold st.
  eapply implM_evt.
  { apply (W1 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             (wz o2) (wz q2) F fc m lo R PL MV (addr (m_obuf z r)) (Z.of_nat (m_ik z r) mod 2 ^ 64) (Z.of_nat (p_ni pl))
             (rlen (m_iin z r)) (st_in st) (st_out st) (st_flush st));
      [exact STK0| lia| exact DYN| exact SHC| exact (proj1 SHP)| exact PLpos| exact PM8| lia| lia| lia| exact (proj1 C0)
      | exact AINC| unfold rlen in RIIN |- *; lia| exact Z2b| exact (proj1 COB)| exact CIKw| lia| exact SNI| lia
      | eapply acc_of_zshR; [exact PM8| lia| exact ZP| lia| lia]
      | eapply (ib_shx_in lo R PL 54); [exact PM8| lia| lia| lia| exact FPR]
      | exact SLO| exact SLF
      | eapply acc_of_zshR; [exact PM8| lia| exact ZP| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia]
      | eapply (ib_shx_in lo R PL 54); [exact PM8| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact FPR]
      | eapply acc_of_zshR; [exact PM8| lia| exact ZP| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia]
      | eapply (ib_shx_in lo R PL 54); [exact PM8| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact FPR]
      | lia| lia| lia| unfold rlp in RLO; lia| unfold rlp in PLO; lia| exact (L_mi _ _ _ _ _ _ _ E)]. }
  intros ms1 (a2b & a3b & a4x & jk & m1 & -> & FRC & STK1 & ZOUT & IK1w & MU1 & WM1 & MI1).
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
    eapply (apart_writesA c s m _ sp tp lo [(R, R + 320)]); [exact E| exact CL0|].
    constructor; [left; cbn [fst snd]; lia|]. constructor; [right; constructor; cbn [fst snd]; lia|].
    constructor; [right; constructor; cbn [fst snd]; lia| constructor]. }
  (* the shadow and the data's addressability past s1's stores (all at or above lo) *)
  assert (ZR1 : zshR psegs m1 R 40) by (eapply zshR_munch; [exact ZR| exact MU1| djs]).
  assert (ZP1 : zshR psegs m1 PL 54) by (eapply zshR_munch; [exact ZP| exact MU1| djs]).
  assert (ZMV1 : zshR psegs m1 MV 1) by (eapply zshR_munch; [exact ZMV| exact MU1| djs]).
  assert (ACC1 : acc psegs m1 PE (rlen exp)).
  { eapply (acc_munch_cl env client c s m _ sp tp lo); [exact LSA| exact E| exact CLE| exact MU1| exact SPE| fwr CLR| exact ACCPE]. }
  assert (INO : forall q k, In (q, k) [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)] -> In (q, k) (Ob ++ rown r)).
  { intros q k H. unfold rown_c. rewrite !in_app_iff. clear - H. cbn [In] in *. tauto. }
  assert (IS1 : isr (m_is z r) m1 (R + 120)).
  { eapply ISR_K; [exact IS|].
    change ((R + 120 + 48, R + 120 + 112) :: fp_of addr (isown (m_is z r)))
      with ([(R + 120 + 48, R + 120 + 112)] ++ fp_of addr (isown (m_is z r))).
    apply keeps_app.
    - apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx. apply MU1. cbn [outside]. unfold rlp in RLO. repeat split; lia.
    - eapply keeps_incl; [exact KM1|]. unfold rown_c. rewrite !fp_of_appI. intros y Hy. rewrite !in_app_iff. clear - Hy; tauto. }
  assert (DS1 : dsr (m_ds z r) m1 (R + 8)).
  { eapply DSR_K; [exact DS|].
    change ((R + 8 + 48, R + 8 + 112) :: fp_of addr (dsown (m_ds z r)))
      with ([(R + 8 + 48, R + 8 + 112)] ++ fp_of addr (dsown (m_ds z r))).
    apply keeps_app.
    - apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx. apply MU1. cbn [outside]. unfold rlp in RLO. repeat split; lia.
    - eapply keeps_incl; [exact KM1|]. unfold rown_c. rewrite !fp_of_appI. intros y Hy. rewrite !in_app_iff. clear - Hy; tauto. }
  assert (ZP1c : rw_cells psegs m1 (R + 120)
                  (zpub P (rlen (m_iin z r)) (zc_itin z (m_is z r)) (addr (m_obuf z r)) (st_out st)
                        (zc_itout z (m_is z r)) p2 p2')).
  { apply zpub_joinA.
    - eapply rw_cells_transport; [exact Z2a'| exact MU1| exact WM1| djic].
    - eapply rwc_eq; [exact ZOUT| lia].
    - eapply rwc_eq; [eapply rw_cells_transport; [exact Z2c| exact MU1| exact WM1| djic]| lia]. }
  assert (BIN1 : bytes_at psegs m1 P (zbytes (m_iin z r))).
  { destruct PLOC as [[E0 _]|[L1 U1]].
    - rewrite E0. apply bytes_at_nilA. unfold rlen in P1. rewrite E0 in P1. cbn [length Z.of_nat] in P1. lia.
    - eapply bytes_keepsA; [exact KM1| exact BIN'|]. intros x Hx. rewrite zbytes_lengthA in Hx.
      apply (in_fp_not_outsideA _ (m_cbuf z r) RT_PIECE_MAX);
        [apply INO; left; reflexivity| unfold rlen, RT_PIECE_MAX in *; lia]. }
  (* inflate(&r->is, st.flush) at inflate_call's frame *)
  set (O1 := Ob ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]).
  assert (PIO : Permutation (Ob ++ rown r) ((O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown (m_is z r))).
  { unfold O1, rown_c. rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_head.
    apply Permutation_sym.
    exact (Permutation_app_comm [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)] (isown (m_is z r))). }
  pose proof (L_perm _ _ _ _ _ _ _ _ PIO E1) as E1i.
  assert (E1s : env c s m1 ((O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown (m_is z r)) sp1 tp lo)
    by (eapply (call_env addr env frame client LAWS); [exact E1i| rewrite HS1; lia]).
  assert (CBIN : In (m_cbuf z r, RT_PIECE_MAX) ((O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown (m_is z r))).
  { apply in_or_app. left. apply in_or_app. left. unfold O1. apply in_or_app. right. apply in_or_app. right.
    left. reflexivity. }
  assert (OBIN : In (m_obuf z r, RT_PIECE_MAX) ((O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown (m_is z r))).
  { apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
  (* r7 ((R) mirrored): the buffers' writability from the run's cells, not L_owr *)
  pose proof (wr_at_transport psegs m m1 _ _ WCB0 WM1) as WCB1.
  pose proof (wr_at_transport psegs m m1 _ _ WOB0 WM1) as WOB1.
  assert (WOB : wr_at psegs m1 (addr (m_obuf z r)) (st_out st))
    by (eapply wr_at_subA; [exact WOB1| unfold RT_PIECE_MAX in *; lia]).
  assert (CR1 : client c s sp1 R 320) by (eapply L_cmono; [exact CLR| lia]).
  assert (CP1 : client c s sp1 PL 432) by (eapply L_cmono; [exact CLP| lia]).
  assert (CM1 : client c s sp1 MV 4) by (eapply L_cmono; [exact CLM| lia]).
  assert (CE1 : client c s sp1 PE (rlen exp)) by (eapply L_cmono; [exact CLE| lia]).
  assert (CRs : forall sq, client c sq sp1 R 320) by (intros sq; apply (L_cstate c s); exact CR1).
  assert (CPs : forall sq, client c sq sp1 PL 432) by (intros sq; apply (L_cstate c s); exact CP1).
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (INFLATE O1 [] (m_obuf z r) RT_PIECE_MAX (m_is z r) (R + 120) P (addr (m_obuf z r)) (st_out st)
             (st_flush st) (m_iin z r) p2 p2').
    - eapply (call_env addr env frame client LAWS); [exact E1i| rewrite HS1; lia].
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact IS1|]. split; [exact ZP1c|].
      split; [exact BIN1|]. split; [exact FIN|].
      split.
      { destruct PLOC as [[E0 _]|[L1 U1]]; [left; exact E0| right]. split.
        - exists (m_cbuf z r), RT_PIECE_MAX. split.
          + unfold O1. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
          + unfold RT_PIECE_MAX. lia.
        - lia. }
      split; [lia|]. split; [unfold RT_PIECE_MAX; lia|]. split; [exact WOB|].
      split; [lia|]. split; [unfold rlen in RIIN |- *; lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split.
      { intros EI. destruct PLOC as [[_ P00]|[L1 U1]]; [left; exact P00| right].
        rewrite EI in U1. unfold rlen in U1. cbn [length Z.of_nat] in U1.
        split.
        - exists (m_cbuf z r), RT_PIECE_MAX. split.
          + unfold O1. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
          + unfold RT_PIECE_MAX. lia.
        - unfold RT_PIECE_MAX in *. lia. }
      split; [split; [eapply L_csub; [eapply L_cmono; [eapply L_cstate; exact CLR| rewrite HS1; lia]| lia| lia| lia]|
                      rewrite Zplus_mod, RM8; reflexivity]|].
      split; [eapply acc_of_zshR; [exact RM8| lia| exact ZR1| lia| lia]|].
      split.
      + destruct PLOC as [[E0 _]|[L1 U1]].
        * rewrite E0. exact (acc_nil _ _).
        * eapply (acc_in_owned addr env _ _ _ _ _ _ _ (m_cbuf z r) RT_PIECE_MAX);
            [exact LSO| exact E1i| exact CBIN| lia| unfold rlen, RT_PIECE_MAX in *; lia].
      + split; [eapply (acc_in_owned addr env _ _ _ _ _ _ _ (m_obuf z r) RT_PIECE_MAX);
          [exact LSO| exact E1i| exact OBIN| lia| unfold RT_PIECE_MAX in *; lia]|].
        (* r7 ((R') mirrored): obuf, whole *)
        exact WOB1.
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM. }
  intros [[[rc is1] used] outb] st2 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2c & a3c & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0I & IRR & IS2 & TI & TO & (p1n & p2n & ZP2) & OB2 & FOB
                    & USED & MADE & (j112 & CB2) & WOB2)).
  cbv beta in ENV2. cbn [fst snd] in ENV2. cbv beta iota. subst a0b. rewrite rwint_wzI.
  rewrite ret_pc_even by (unfold UB_inflate_call.ib_ret1; first [lia| reflexivity]).
  apply implM_mchk3A. intros RC3.
  assert (RCG : rc <> 2 /\ rc <> -4 /\ rc <> -2) by (clear - RC3; lia).
  specialize (TO (proj1 RCG) (proj1 (proj2 RCG)) (proj2 (proj2 RCG))). clear TI RCG.
  cbv zeta. apply (implM_ebind e MON). unfold mexpect. cbn [m_es]. rewrite EES. cbv beta iota.
  destruct (Z.ltb_spec (rlen exp - off) (rlen outb)) as [LT|GE]; [apply (implM_eabort e MON)|].
  destruct (leqb outb (firstn (length outb) (skipn (Z.to_nat off) exp))) eqn:LQ; [| apply (implM_eabort e MON)].
  apply leqb_trueA in LQ.
  apply (implM_eret e MON). apply evt_done. cbv beta iota.
  set (O2 := (O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown is1) in *.
  match goal with |- context [e_ret e ?x] => set (res := x) end.
  match goal with |- implM _ _ _ ?QQ _ => set (Qpost := QQ) end.
  pose proof (ao_munchK _ (kreg (bv_unsigned sp1) R PL) _ _ MU1) as AO01.
  pose proof (ao_frameK addr env frame client LAWS _ _ _ _ _ _ _ R PL CLK FRAME2 (CRs _) (CPs _)) as AO12.
  rewrite HS1 in AO01, AO12.
  assert (PC1 : plan_cellsA m1 PL pl)
    by (eapply plan_cellsA_carry; [exact CLK| exact FR1| exact PC| exact CLP| cbn; repeat split; lia]).
  assert (PC2 : plan_cellsA m2 PL pl)
    by (eapply plan_cellsA_carry; [exact CLK| exact FRAME2| exact PC1| exact (CPs _)| cbn; repeat split; lia]).
  (* the end of every path: back at the caller, the run as the model's next *)
  assert (CLOSE : forall (stF : St) (mF : mem) (t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f : word)
                         (Ff : bvmap 5 word) (fcf : bv 32),
            frm0 fcf -> env c stF mF O2 sp1 tp lo -> frame c st2 stF m2 mF sp1 [(R, R + 320); (MV, MV + 4)] ->
            keeps psegs (fp_of addr O2) m2 mF ->
            agree_outK [(R + 256, R + 260); (MV, MV + 4); (R + 280, R + 288)] (kreg (bv_unsigned sp - 112) R PL) m2 mF ->
            rw_cells psegs mF (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))] ->
            rw_cells psegs mF MV [C4 (wz (Z.b2z (snd (fst res))))] ->
            rw_cells psegs mF (R + 280) [C8 (wz (off + rlen outb))] ->
            stk psegs mF lo (bv_unsigned sp1 + 112) ->
            Qpost res stF (MS (mkR ra (wz (bv_unsigned sp1 + 112)) gp tp t0f t1f t2f s0 s1 (wz 0) a1f a2f a3f a4f a5f
                                   a6f a7f s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f)
                               Ff (ret_pc ra) fcf None mF (seg_rom psegs))).
  { intros stF mF t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f Ff fcf FRMF ENVF FRF KF AOF CENF CMVF CEOF
      STKF.
    unfold Qpost.
    assert (SPE1 : wz (bv_unsigned sp1 + 112) = sp).
    { rewrite HS1. replace (bv_unsigned sp - 112 + 112) with (bv_unsigned sp) by lia. apply Z_to_bv_bv_unsigned. }
    rewrite SPE1.
    assert (STKS : stk psegs mF (bv_unsigned sp1) (bv_unsigned sp)).
    { replace (bv_unsigned sp) with (bv_unsigned sp1 + 112) by lia.
      exact (proj2 (stk_split psegs mF lo (bv_unsigned sp1) (bv_unsigned sp1 + 112) STKF ltac:(lia))). }
    pose proof (ao_transK _ _ _ _ _ _ AO12 AOF) as AO1F.
    pose proof (ao_transK _ _ _ _ _ _ AO01 AO1F) as AO0F.
    exists t0f, t1f, t2f, (wz 0), a1f, a2f, a3f, a4f, a5f, a6f, a7f, t3f, t4f, t5f, t6f, Ff, fcf, mF.
    split; [reflexivity|]. split; [exact FRMF|].
    split.
    { eapply L_perm; [| eapply (ret_env addr env frame client LAWS); [exact ENVF| exact E| lia| exact STKS]].
      unfold O2, O1, res. cbn [snd]. unfold rown_c. cbn [m_ds m_is m_cbuf m_obuf mset_es].
      rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_head.
      exact (Permutation_app_comm [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)] (isown is1)). }
    split.
    { assert (OX : forall l h, R <= l -> h <= R + RT_RUN -> forall x, outside [(R, R + RT_RUN); (MV, MV + 4)] x ->
                     outside [(l, h)] x).
      { intros l h H1 H2 x [Hx _]. split; [clear - H1 H2 Hx; unfold RT_RUN in *; lia| exact I]. }
      assert (OS : forall x, outside [(R, R + RT_RUN); (MV, MV + 4)] x -> outside [(R, R + 320); (MV, MV + 4)] x).
      { intros x [Hx1 [Hx2 _]]. split; [clear - Hx1; unfold RT_RUN in *; lia|]. split; [exact Hx2| exact I]. }
      pose proof (L_fmono _ _ _ _ _ sp _ _ _ FR1 ltac:(lia) (OX R (R + 320) ltac:(lia) ltac:(unfold RT_RUN; lia))) as G1.
      pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME2 ltac:(lia)
                    (OX (R + 120) (R + 120 + 112) ltac:(lia) ltac:(unfold RT_RUN; lia))) as G2.
      pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRF ltac:(lia) OS) as G3.
      eapply L_ftr; [exact G1|]. eapply L_ftr; [exact G2| exact G3]. }
    split.
    { change ((R + 8, R + 120) :: fp_of addr O1) with ([(R + 8, R + 120)] ++ fp_of addr O1).
      apply keeps_app.
      { apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx. apply AO0F; [unfold kreg; lia| cbn [outside app]; unfold rlp in RLO, MVR; repeat split; lia]. }
      assert (I1 : incl (fp_of addr O1) (fp_of addr (Ob ++ rown r))).
      { unfold fp_of. apply incl_map. intros y Hy. unfold O1 in Hy. unfold rown_c. clear - Hy.
        rewrite !in_app_iff in *. cbn [In] in *.
        destruct Hy as [Hy|[Hy|[Hy|[]]]]; [tauto| tauto| subst y; right; right; right; left; reflexivity]. }
      assert (I2 : incl (fp_of addr O1) ((P, P + rlen (m_iin z r)) :: fp_of addr (O1 ++ []))).
      { rewrite app_nil_r. intros y Hy. right. exact Hy. }
      assert (I3 : incl (fp_of addr O1) (fp_of addr O2)).
      { unfold O2. rewrite !fp_of_appI. intros y Hy. rewrite !in_app_iff. clear - Hy; tauto. }
      eapply keeps_trans; [eapply keeps_incl; [exact KM1| exact I1]|].
      eapply keeps_trans; [eapply keeps_incl; [exact KEEP2| exact I2]| eapply keeps_incl; [exact KF| exact I3]]. }
    cbv beta. unfold res. cbn [fst snd]. unfold rcore_cA, rcellsA.
    cbn [m_ds m_is m_din m_iin m_ik m_end m_es m_cbuf m_obuf mset_es].
    assert (KF2 : forall V, incl V (fp_of addr O2) -> keeps psegs V m2 mF) by (intros V HV; eapply keeps_incl; [exact KF| exact HV]).
    assert (CBO2 : In (m_cbuf z r, RT_PIECE_MAX) O2).
    { unfold O2, O1. apply in_or_app. left. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right.
      left. reflexivity. }
    assert (C0F : rw_cells psegs mF R [C8 (wz PL)]) by (eapply ao_carryK; [exact AO0F| exact C0| ktac| djic]).
    assert (C1F : rw_cells psegs mF (R + 8)
                    (zpub n1 (rlen (m_din z r)) (zc_dtin z (m_ds z r)) o1 q1 (zc_dtout z (m_ds z r)) p1 p1'))
      by (eapply ao_carryK; [exact AO0F| exact C1| ktac| djic]).
    assert (C2F : rw_cells psegs mF (R + 120)
                    (zpub (P + used) (rlen (m_iin z r) - used) (zc_itin z is1) (addr (m_obuf z r) + rlen outb)
                          (st_out st - rlen outb) (zc_itout z is1) p1n p2n))
      by (eapply ao_carryK; [exact AOF| exact ZP2| ktac| djic]).
    assert (CCBF : rw_cells psegs mF (R + 232) [C8 (wz (addr (m_cbuf z r)))])
      by (eapply ao_carryK; [exact AO0F| exact CCB| ktac| djic]).
    assert (COBF : rw_cells psegs mF (R + 240) [C8 (wz (addr (m_obuf z r)))])
      by (eapply ao_carryK; [exact AO0F| exact COB| ktac| djic]).
    assert (CIKF : rw_cells psegs mF (R + 248) [C8 (wz (Z.of_nat (m_ik z r) + 1))])
      by (eapply ao_carryK; [exact AO1F| exact IK1| ktac| djic]).
    rewrite ic_ie_endA in CENF.
    assert (BINF : bytes_at psegs mF (P + used) (zbytes (skipn (Z.to_nat used) (m_iin z r)))).
    { destruct PLOC as [[E0 _]|[L1 U1]].
      - assert (U0 : used = 0) by (rewrite E0 in USED; unfold rlen in USED; cbn in USED; lia).
        rewrite E0, U0. cbn [skipn]. apply bytes_at_nilA. unfold rlen in P1. rewrite E0 in P1. cbn [length Z.of_nat] in P1. lia.
      - assert (B2 : bytes_at psegs m2 P (zbytes (m_iin z r))).
        { eapply bytes_keepsA; [exact KEEP2| exact BIN1|]. intros x Hx Ho. rewrite zbytes_lengthA in Hx. cbn [outside] in Ho.
          destruct Ho as [Ho _]. apply Ho. unfold rlen. lia. }
        pose proof (bytes_at_skipA _ _ _ (Z.to_nat used) B2 ltac:(rewrite zbytes_lengthA; unfold rlen in USED; lia)) as B3.
        rewrite <- zbytes_skipnA in B3. replace (P + Z.of_nat (Z.to_nat used)) with (P + used) in B3 by lia.
        eapply bytes_keepsA; [exact KF| exact B3|]. intros x Hx. rewrite zbytes_lengthA, length_skipn in Hx.
        apply (in_fp_not_outsideA _ (m_cbuf z r) RT_PIECE_MAX); [exact CBO2| unfold rlen, RT_PIECE_MAX in *; lia]. }
    assert (DSF : dsr (m_ds z r) mF (R + 8)).
    { eapply DSR_K; [exact DS1|].
      change ((R + 8 + 48, R + 8 + 112) :: fp_of addr (dsown (m_ds z r)))
        with ([(R + 8 + 48, R + 8 + 112)] ++ fp_of addr (dsown (m_ds z r))).
      apply keeps_app.
      - apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx. apply AO1F; [unfold kreg; lia| cbn [outside app]; unfold rlp in RLO, MVR; repeat split; lia].
      - eapply keeps_trans; [eapply keeps_incl; [exact KEEP2|]| apply KF2].
        + intros y Hy. right. rewrite app_nil_r. unfold O1. rewrite !fp_of_appI. rewrite !in_app_iff. clear - Hy; tauto.
        + unfold O2, O1. rewrite !fp_of_appI. intros y Hy. rewrite !in_app_iff. clear - Hy; tauto. }
    assert (ISF : isr is1 mF (R + 120)).
    { eapply ISR_K; [exact IS2|].
      change ((R + 120 + 48, R + 120 + 112) :: fp_of addr (isown is1))
        with ([(R + 120 + 48, R + 120 + 112)] ++ fp_of addr (isown is1)).
      apply keeps_app.
      - apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx. apply AOF; [unfold kreg; lia| cbn [outside]; unfold rlp in RLO, MVR; repeat split; lia].
      - apply KF2. unfold O2. rewrite !fp_of_appI. intros y Hy. rewrite !in_app_iff. clear - Hy; tauto. }
    split; [reflexivity|]. split; [reflexivity|].
    split.
    { split; [| split; [exact DSF| exact ISF]].
      split; [exact C0F|].
      split; [exists n1, o1, q1, p1, p1'; exact C1F|].
      split.
      { exists (P + used), (addr (m_obuf z r) + rlen outb), (st_out st - rlen outb), p1n, p2n.
        split; [rewrite rlen_skipnA by exact USED; exact C2F|].
        split; [exact BINF|]. split.
        - rewrite <- (firstn_skipn (Z.to_nat used) (m_iin z r)) in FIN. apply Forall_app in FIN. exact (proj2 FIN).
        - destruct PLOC as [[E0 P00]|[L1 U1]];
            [left; split; [rewrite E0; destruct (Z.to_nat used); reflexivity|
                           rewrite E0 in USED; unfold rlen in USED; cbn in USED; lia]| right].
          rewrite rlen_skipnA by exact USED. unfold RT_PIECE_MAX. lia. }
      split.
      { apply c3_joinA.
        - exact CCBF.
        - eapply rwc_eq; [exact COBF| lia].
        - eapply rwc_eq; [replace (Z.of_nat (S (m_ik z r))) with (Z.of_nat (m_ik z r) + 1) by lia; exact CIKF| lia].
        - rewrite ME. eapply rwc_eq; [exact CENF| lia]. }
      split; [exact RDIN|]. split.
      - unfold rlen in RIIN |- *. rewrite length_skipn. lia.
      - split; [unfold bufs_ok, RT_PIECE_MAX; exact BOK|].
        (* r7 ((R) mirrored): cbuf kept by inflate and segment 2; obuf from inflate's post, kept by segment 2 *)
        assert (CBK2 : In (addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX)
                          ((P, P + rlen (m_iin z r)) :: fp_of addr (O1 ++ []))).
        { right. rewrite app_nil_r. unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX).
          split; [reflexivity|]. unfold O1. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
        assert (CBKF : In (addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX) (fp_of addr O2)).
        { unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity| exact CBO2]. }
        assert (OBKF : In (addr (m_obuf z r), addr (m_obuf z r) + RT_PIECE_MAX) (fp_of addr O2)).
        { unfold fp_of. apply in_map_iff. exists (m_obuf z r, RT_PIECE_MAX). split; [reflexivity|].
          unfold O2. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
        split.
        + apply (wr_at_keeps_rA _ m2 mF (addr (m_cbuf z r)) RT_PIECE_MAX _ _ KF CBKF); [lia| lia|].
          exact (wr_at_keeps_rA _ m1 m2 (addr (m_cbuf z r)) RT_PIECE_MAX _ _ KEEP2 CBK2 ltac:(lia) ltac:(lia) WCB1).
        + exact (wr_at_keeps_rA _ m2 mF (addr (m_obuf z r)) RT_PIECE_MAX _ _ KF OBKF ltac:(lia) ltac:(lia) WOB2). }
    split.
    { cbn [es_relA]. split; [| split; [eapply ao_carryK; [exact AO0F| exact ESB| ktac| djic]|]].
      - apply esw_joinA; [eapply ao_carryK; [exact AO0F| exact ESX| ktac| djic]| exact CEOF|
                         eapply ao_carryK; [exact AO0F| exact ESF| ktac| djic]].
      - unfold rlen in *. lia. }
    split; [reflexivity|].
    split; [cbn [es_off]; rewrite TO; rewrite Z.mod_small; unfold rlen in *; lia|].
    split; [exact CMVF|].
    split.
    { pose proof (rwc_cut m R 320 j320 0 120 J ltac:(lia)) as Q0. replace (R + Z.of_nat 0) with R in Q0 by lia.
      pose proof (rwc_cut m R 320 j320 232 16 J ltac:(lia)) as Q2. replace (R + Z.of_nat 232) with (R + 232) in Q2 by lia.
      pose proof (rwc_cut m R 320 j320 260 20 J ltac:(lia)) as Q5. replace (R + Z.of_nat 260) with (R + 260) in Q5 by lia.
      pose proof (rwc_cut m R 320 j320 288 32 J ltac:(lia)) as Q7. replace (R + Z.of_nat 288) with (R + 288) in Q7 by lia.
      assert (Q0F : rw_cells psegs mF R [CB 120 (firstn 120 (skipn 0 j320))])
        by (eapply ao_carryK; [exact AO0F| exact Q0| ktac| djic]).
      assert (Q1F : rw_cells psegs mF (R + 120) [CB 112 j112]) by (eapply ao_carryK; [exact AOF| exact CB2| ktac| djic]).
      assert (Q2F : rw_cells psegs mF (R + 232) [CB 16 (firstn 16 (skipn 232 j320))])
        by (eapply ao_carryK; [exact AO0F| exact Q2| ktac| djic]).
      assert (Q5F : rw_cells psegs mF (R + 260) [CB 20 (firstn 20 (skipn 260 j320))])
        by (eapply ao_carryK; [exact AO0F| exact Q5| ktac| djic]).
      assert (Q7F : rw_cells psegs mF (R + 288) [CB 32 (firstn 32 (skipn 288 j320))])
        by (eapply ao_carryK; [exact AO0F| exact Q7| ktac| djic]).
      pose proof (rwc_join _ _ _ _ _ Q0F
                   (rwc_join _ _ _ _ _ Q1F
                     (rwc_join _ _ _ _ _ Q2F
                       (rwc_join _ _ _ _ _ CIKF
                         (rwc_join _ _ _ _ _ CENF
                           (rwc_join _ _ _ _ _ Q5F
                             (rwc_join _ _ _ _ _ CEOF Q7F ltac:(cbn [cells_size csize]; lia))
                             ltac:(cbn [cells_size csize]; lia))
                           ltac:(cbn [cells_size csize]; lia))
                         ltac:(cbn [cells_size csize]; lia))
                       ltac:(cbn [cells_size csize]; lia))
                     ltac:(cbn [cells_size csize]; lia))
                   ltac:(cbn [cells_size csize]; lia)) as ALL.
      eexists. exact (rwc_flat _ _ _ ALL). }
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. intros HI0. unfold res. cbn [snd m_iin mset_es]. rewrite HI0. apply skipn_nil. }
  (* the cells and the shadow the post-inflate walks read, at m2 *)
  pose proof (ao_transK _ _ _ _ _ _ AO01 AO12) as AO02.
  assert (FRC2 : rw_cells psegs m2 (bv_unsigned sp1)
                   (UB_inflate_call.ib_frame jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { rewrite HS1. eapply ao_carryK; [exact AO12| exact FRC| ktac| djic]. }
  assert (CEN2 : rw_cells psegs m2 (R + 256) [C4 (wz 0)]).
  { rewrite ME in CEN. eapply ao_carryK; [exact AO02| exact CEN| ktac| djic]. }
  assert (CMV2 : rw_cells psegs m2 MV [C4 xmv]) by (eapply ao_carryK; [exact AO02| exact CMV| ktac| djic]).
  assert (ESF2 : rw_cells psegs m2 (R + 288) [C4 (wz (-1))]) by (eapply ao_carryK; [exact AO02| exact ESF| ktac| djic]).
  assert (COB2 : rw_cells psegs m2 (R + 240) [C8 (wz (addr (m_obuf z r)))])
    by (eapply ao_carryK; [exact AO02| exact COB| ktac| djic]).
  assert (ESX2 : rw_cells psegs m2 (R + 264) [C8 (wz PE); C8 (wz (rlen exp))])
    by (eapply ao_carryK; [exact AO02| exact ESX| ktac| djic]).
  assert (ESO2 : rw_cells psegs m2 (R + 280) [C8 (wz off)]) by (eapply ao_carryK; [exact AO02| exact ESO| ktac| djic]).
  assert (EN2 : ro_cells psegs m2 (R + 272) [C8 (wz (rlen exp))]).
  { assert (H : rw_cells psegs m2 (R + 264) ([C8 (wz PE)] ++ [C8 (wz (rlen exp))])) by exact ESX2.
    apply rwc_app in H. destruct H as [_ H]. cbn [cells_size csize] in H. eapply roc_eq; [exact (proj1 H)| lia]. }
  destruct (istep_slotA m2 PL pl (m_ik z r) PC2 POK) as (SLO2 & _ & _ & _ & _). fold st in SLO2.
  destruct (zpub_splitA _ _ _ _ _ _ _ _ _ _ ZP2) as (_ & ZO2 & _).
  assert (AOUTC : ro_cells psegs m2 (R + 152) [C4 (wz (st_out st - rlen outb))]).
  { assert (H : rw_cells psegs m2 (R + 120 + 24) ([C8 (wz (addr (m_obuf z r) + rlen outb))]
                                                  ++ [C4 (wz (st_out st - rlen outb))])) by exact ZO2.
    apply rwc_app in H. destruct H as [_ H]. cbn [cells_size csize] in H. eapply roc_eq; [exact (proj1 H)| lia]. }
  pose proof (zpub_readsA _ _ _ _ _ _ _ _ _ _ ZP2) as (AIN2C & _ & _).
  replace (R + 120 + 8) with (R + 128) in AIN2C by lia.
  pose proof (Z.mod_pos_bound (Z.of_nat (m_ik z r) mod 2 ^ 64) (Z.of_nat (p_ni pl)) ltac:(lia)) as KMB.
  set (kz := (Z.of_nat (m_ik z r) mod 2 ^ 64) mod Z.of_nat (p_ni pl)) in *.
  set (S3 := PL + 24 * kz) in *.
  assert (ICC : UB_inflate_call.ib_common m2 R MV S3 (st_out st) (st_out st - rlen outb) (rlen (m_iin z r) - used) (-1)
                  (addr (m_obuf z r)) (wz 0) xmv).
  { unfold UB_inflate_call.ib_common. split; [exact SLO2|]. split; [exact AOUTC|]. split; [exact AIN2C|].
    split; [exact CEN2|]. split; [exact CMV2|]. split; [exact (proj1 ESF2)| exact (proj1 COB2)]. }
  assert (ICR : U_inflate_call.ic_ranges R MV S3 rc (st_out st) (st_out st - rlen outb) (rlen (m_iin z r) - used)
                  (rlen (m_iin z r)) (-1)).
  { unfold U_inflate_call.ic_ranges, S3. unfold rlen in *. unfold rlp in MVR, MVP. repeat split; lia. }
  assert (GOT : 0 <= rlen outb) by (unfold rlen; lia).
  (* the shadow past inflate (LA2): the run, the step's out cell (in the plan), *moved *)
  (* r3: inflate's footprint is the run's z_stream, client memory; LA2 + LA5 keep the shadow (RtM2ShB.sha_keep) *)
  assert (XC2 : xin_client client c s sp1 [(R + 120, R + 120 + 112)])
    by exact (xin1 client c s sp1 R 320 (R + 120) (R + 120 + 112) CR1 ltac:(lia) ltac:(lia)).
  assert (ZR2 : zshR psegs m2 R 40)
    by (eapply (zshR_keep m1 m2 R 40 R 320 (sha_keep env frame client c s st2 m1 m2 sp1 _ _ _ _ R 320 LSF LSA E1s FRAME2
                                              XC2 CR1) RM8); [lia| lia| exact ZR1]).
  assert (ZP2s : zshR psegs m2 PL 54)
    by (eapply (zshR_keep m1 m2 PL 54 PL 432 (sha_keep env frame client c s st2 m1 m2 sp1 _ _ _ _ PL 432 LSF LSA E1s
                                                FRAME2 XC2 CP1) PM8); [lia| lia| exact ZP1]).
  assert (ZS3 : zshR psegs m2 (S3 + 248) 1).
  { pose proof (zshR_sub m2 PL 54 (3 * Z.to_nat kz + 31) 1 PM8 ltac:(lia) ZP2s ltac:(lia)) as H.
    replace (PL + 8 * Z.of_nat (3 * Z.to_nat kz + 31)) with (S3 + 248) in H by (unfold S3; lia). exact H. }
  assert (ZMV2 : zshR psegs m2 MV 1)
    by (exact (zshR1_keep m1 m2 MV 4 MV (sha_keep env frame client c s st2 m1 m2 sp1 _ _ _ _ MV 4 LSF LSA E1s FRAME2
                                           XC2 CM1) ltac:(lia) ZMV1)).
  pose proof (SPLx (S3 + 248) ltac:(unfold S3; lia)) as SS3.
  assert (S38 : S3 mod 8 = 0).
  { unfold S3. replace (PL + 24 * kz) with ((PL / 8 + 3 * kz) * 8) by (pose proof (Z.div_mod PL 8 ltac:(lia)); lia).
    apply Z_mod_mult. }
  assert (LOS : lo <= bv_unsigned sp) by lia.
  assert (CS3 : client c s sp (S3 + 248) 1) by (eapply L_csub; [exact CLP| unfold S3; lia| unfold S3; lia| lia]).
  assert (FSR : ica_far (shad (S3 + 248)) 1 R 320)
    by exact (sha_apart_1 env client _ _ _ _ _ _ _ (S3 + 248) R 320 LSA E CS3 CLR ltac:(lia)).
  assert (FSM : ica_far (shad (S3 + 248)) 1 MV 4)
    by exact (sha_apart_1 env client _ _ _ _ _ _ _ (S3 + 248) MV 4 LSA E CS3 CLM ltac:(lia)).
  assert (SHM : forall mm, zshR psegs mm R 40 -> zshR psegs mm (S3 + 248) 1 -> zshR psegs mm MV 1 ->
                  ica_shM mm lo R MV S3).
  { intros mm H1 H2 H3. unfold ica_shM, UB_inflate_call.ib_shR.
    split; [split; [exact RM8| split; [exact H1| split; [lia| exact FRR]]]|].
    split; [exact S38|]. split; [exact H2|]. split; [exact H3|].
    split; [lia|]. split; [lia|]. split; [exact FSR|]. split; [exact FSM|]. split; [exact FMR|].
    split; [exact FMM| exact FRV]. }
  assert (CLF : forall stx, Forall (fun iv => client c stx sp1 (fst iv) (snd iv - fst iv)) [(R, R + 320); (MV, MV + 4)]).
  { intros stx. constructor.
    - cbn [fst snd]. replace (R + 320 - R) with 320 by lia. apply (L_cstate c s). exact CR1.
    - constructor; [| constructor]. cbn [fst snd]. replace (MV + 4 - MV) with 4 by lia. apply (L_cstate c s). exact CM1. }
  destruct (Z.eq_dec (rlen outb) 0) as [G0|GP].
  - (* got = 0: expect returns at once *)
    apply (implM_eret e MON).
    pose proof UB_inflate_call.icb_s2m0_proof as W2. unfold UB_inflate_call.icb_s2m0_stmt in W2.
    eapply evt_mono.
    { apply (W2 (wz UB_inflate_call.ib_ret1) sp1 gp tp t0b t1b t2b a1b a2c a3c a4b a5b a6b a7b t3b t4b t5b t6b
               jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) xmv Fb fcb m2 lo R MV S3 rc (st_out st)
               (st_out st - rlen outb) (rlen (m_iin z r) - used) (rlen (m_iin z r)) (-1) (addr (m_obuf z r))
               (rlen exp) off);
        [exact (L_stk _ _ _ _ _ _ _ ENV2)| lia| exact FRC2| exact ICC| exact ICR| exact (ib_chk_of_shM m2 lo R MV S3 (SHM m2 ZR2 ZS3 ZMV2) ltac:(lia) MV4 ltac:(lia))| lia| lia
        | exact EN2| exact ESO2| lia| lia| unfold rlp in RLO; lia| lia| exact (L_mi _ _ _ _ _ _ _ ENV2)]. }
    intros msf (a1f & a2f & a3f & a4f & mF & -> & CENF & CMVF & CEOF & STKF & MUF & WMF & MIF).
    assert (MUF' : munch ((lo, bv_unsigned sp1) :: [(R, R + 320); (MV, MV + 4)] ++ fp_of addr O2) m2 mF).
    { eapply munch_weaken; [| exact MUF]. intros x Hx. cbn [outside app] in *. destruct Hx as (_ & Hx2 & Hx3 & _).
      repeat split; lia. }
    destruct (L_cwl c st2 m2 mF O2 sp1 tp lo [(R, R + 320); (MV, MV + 4)] ENV2 (CLF st2) MUF' WMF MIF) as [EF FRF].
    eapply CLOSE; [exact FRM2| exact EF| exact FRF| | apply ao_munchK; exact MUF| exact CENF| | | exact STKF].
    + eapply keeps_of_munch; [exact MUF| exact WMF|].
      eapply (apart_writesA c st2 m2 O2 sp1 tp lo); [exact ENV2| exact (CLF st2)|].
      constructor; [right; constructor; cbn [fst snd]; lia|].
      constructor; [right; apply Exists_cons_tl; constructor; cbn [fst snd]; lia|].
      constructor; [right; constructor; cbn [fst snd]; lia| constructor].
    + unfold res. cbn [fst snd]. rewrite G0. rewrite <- (ic_moved_usedA (rlen (m_iin z r)) used USED). exact CMVF.
    + rewrite G0, Z.add_0_r. exact CEOF.
  - (* got > 0: memcmp(obuf, exp + exp_off, got), then exp_off += got *)
    pose proof UB_inflate_call.icb_s2m1_proof as W2. unfold UB_inflate_call.icb_s2m1_stmt in W2.
    eapply implM_evt.
    { apply (W2 (wz UB_inflate_call.ib_ret1) sp1 gp tp t0b t1b t2b a1b a2c a3c a4b a5b a6b a7b t3b t4b t5b t6b
               jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) xmv Fb fcb m2 lo R MV S3 rc (st_out st)
               (st_out st - rlen outb) (rlen (m_iin z r) - used) (rlen (m_iin z r)) (-1) (addr (m_obuf z r))
               PE (rlen exp) off);
        [exact (L_stk _ _ _ _ _ _ _ ENV2)| lia| exact FRC2| exact ICC| exact ICR| exact (ib_chk_of_shM m2 lo R MV S3 (SHM m2 ZR2 ZS3 ZMV2) ltac:(lia) MV4 ltac:(lia))| lia| lia
        | exact (proj1 ESX2)| exact ESO2| lia| lia| lia| lia| lia| unfold rlp in RLO; lia| lia| exact (L_mi _ _ _ _ _ _ _ ENV2)]. }
    intros ms3 (a4y & m3 & -> & CEN3 & CMV3 & FRC3 & STK3 & MU3 & WM3 & MI3).
    assert (MU3' : munch ((lo, bv_unsigned sp1) :: [(R, R + 320); (MV, MV + 4)] ++ fp_of addr O2) m2 m3).
    { eapply munch_weaken; [| exact MU3]. intros x Hx. cbn [outside app] in *. destruct Hx as (_ & Hx2 & Hx3 & _).
      repeat split; lia. }
    destruct (L_cwl c st2 m2 m3 O2 sp1 tp lo [(R, R + 320); (MV, MV + 4)] ENV2 (CLF st2) MU3' WM3 MI3) as [E3 FR3].
    assert (KS3 : keeps psegs (fp_of addr O2) m2 m3).
    { eapply keeps_of_munch; [exact MU3| exact WM3|].
      eapply (apart_writesA c st2 m2 O2 sp1 tp lo); [exact ENV2| exact (CLF st2)|].
      constructor; [right; constructor; cbn [fst snd]; lia|].
      constructor; [right; apply Exists_cons_tl; constructor; cbn [fst snd]; lia| constructor]. }
    assert (ZR3 : zshR psegs m3 R 40) by (eapply zshR_munch; [exact ZR2| exact MU3| djs]).
    assert (ACC3 : acc psegs m3 PE (rlen exp)).
    { eapply (acc_munch_cl env client c st2 m2 O2 sp1 tp lo); [exact LSA| exact ENV2| exact (L_cstate c s st2 sp1 PE (rlen exp) CE1)
                                                            | exact MU3| exact SPE| fwr (CRs st2)|].
      exact (acc_keep m1 m2 PE (rlen exp) (sha_keep env frame client c s st2 m1 m2 sp1 _ _ _ _ PE (rlen exp) LSF LSA E1s
                                             FRAME2 XC2 CE1) ACC1). }
    assert (DA3 : bytes_at psegs m3 PE (zbytes exp)).
    { assert (OPE : forall X, Forall (fun iv => R <= fst iv /\ snd iv <= R + 320 \/ MV <= fst iv /\ snd iv <= MV + 4) X ->
                    forall x, PE <= x < PE + rlen exp -> outside X x).
      { clear - DPM DPR. unfold rlp in DPM, DPR. induction X as [|[l h] X IH]; intros HX x Hx; cbn; [exact I|]. inversion HX as [|? ? H1 H2]; subst.
        cbn [fst snd] in H1. split; [lia| exact (IH H2 x Hx)]. }
      destruct (L_fclient _ _ _ _ _ _ _ PE (rlen exp) FR1 CLE
                  (OPE [(R, R + 320)] ltac:(constructor; [left; cbn; lia| constructor]))) as [AG1 CL1].
      pose proof (L_cmono _ _ _ sp1 _ _ CL1 ltac:(lia)) as CL1b.
      destruct (L_fclient _ _ _ _ _ _ _ PE (rlen exp) FRAME2 CL1b
                  (OPE [(R + 120, R + 120 + 112)] ltac:(constructor; [left; cbn; lia| constructor]))) as [AG2 CL2].
      destruct (L_fclient _ _ _ _ _ _ _ PE (rlen exp) FR3 CL2
                  (OPE [(R, R + 320); (MV, MV + 4)] ltac:(constructor; [left; cbn; lia| constructor; [right; cbn; lia| constructor]]))) as [AG3 _].
      eapply bytes_at_agree; [eapply bytes_at_agree; [eapply bytes_at_agree; [exact DA|]|]|].
      - rewrite zbytes_lengthA. exact AG1.
      - rewrite zbytes_lengthA. exact AG2.
      - rewrite zbytes_lengthA. exact AG3. }
    assert (OB2IN : In (m_obuf z r, RT_PIECE_MAX) O2).
    { unfold O2. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
    assert (OB3 : bytes_at psegs m3 (addr (m_obuf z r)) (zbytes outb)).
    { eapply bytes_keepsA; [exact KS3| exact OB2|]. intros x Hx. rewrite zbytes_lengthA in Hx.
      apply (in_fp_not_outsideA _ (m_obuf z r) RT_PIECE_MAX); [exact OB2IN| unfold rlen, RT_PIECE_MAX in *; lia]. }
    (* memcmp is called at once: its entry is the next pc *)
    apply implM_ttA. apply implM_bind'. eapply implM_mono.
    { apply (MEMCMP O2 (addr (m_obuf z r)) (PE + off) outb (firstn (length outb) (skipn (Z.to_nat off) exp))
               ltac:(rewrite <- LQ; reflexivity)).
      - exact E3.
      - split; [reflexivity|]. split; [reflexivity|]. split; [f_equal; unfold rlen; lia|].
        split; [exact OB3|].
        split.
        { rewrite zbytes_firstnA, zbytes_skipnA. replace (PE + off) with (PE + Z.of_nat (Z.to_nat off)) by lia.
          apply bytes_at_skip_takeA; [exact DA3| rewrite zbytes_lengthA; unfold rlen in *; lia]. }
        split; [exact FOB|].
        split; [apply Forall_firstnA; apply Forall_skipnA; exact FDA|].
        split.
        + eapply (acc_in_owned addr env _ _ _ _ _ _ _ (m_obuf z r) RT_PIECE_MAX);
            [exact LSO| exact E3| exact OB2IN| lia| unfold rlen, RT_PIECE_MAX in *; lia].
        + eapply acc_sub; [exact ACC3| lia|]. rewrite length_firstn, length_skipn. unfold rlen in *. lia.
      - rewrite HS1. lia.
      - exact AL1.
      - exact FRM2. }
    intros [] st4 ms4 POST.
    destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                      & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & EQ4).
    cbv beta in ENV4, EQ4 |- *.
    assert (A0Z : a0d = wz 0).
    { apply bv_eq. rewrite (proj2 EQ4 LQ). rewrite unsigned_lit by lia. reflexivity. }
    subst a0d.
    rewrite ret_pc_even by (unfold UB_inflate_call.ib_ret2; first [lia| reflexivity]).
    pose proof (ao_frameK addr env frame client LAWS _ _ _ _ _ _ _ R PL CLK FRAME4 (CRs _) (CPs _)) as AO34. rewrite HS1 in AO34.
    assert (ZR4 : zshR psegs m4 R 40).
    { eapply (zshR_keep m3 m4 R 40 R 320 (sha_keep env frame client c st2 st4 m3 m4 sp1 _ _ _ _ R 320 LSF LSA E3 FRAME4
                                             (xin0 client c st2 sp1) (CRs st2)) RM8); [lia| lia| exact ZR3]. }
    apply (implM_eret e MON).
    pose proof UB_inflate_call.icb_s3_proof as W3. unfold UB_inflate_call.icb_s3_stmt in W3.
    eapply evt_mono.
    { apply (W3 (wz UB_inflate_call.ib_ret2) sp1 gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d
               (wz (addr (m_obuf z r))) (wz (shad (R + 288))) (wz (shad (R + 128))) (wz (rlen (m_iin z r)))
               (wz (shad (S3 + 248))) (wz (shad (R + 152))) t3d t4d t5d t6d
               jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Fd fcd m4 lo R
               (st_out st - (st_out st - rlen outb)) off);
        [exact (L_stk _ _ _ _ _ _ _ ENV4)| lia| | lia| lia| | | lia| lia| lia| unfold rlp in RLO; lia| exact (L_mi _ _ _ _ _ _ _ ENV4)].
      - rewrite HS1. eapply ao_carryK; [exact AO34| rewrite <- HS1; exact FRC3| ktac| djic].
      - unfold UB_inflate_call.ib_shR. split; [exact RM8| split; [exact ZR4| split; [lia| exact FRR]]].
      - eapply ao_carryK; [exact AO34| eapply ao_carryK; [exact (ao_munchK _ (kreg (bv_unsigned sp - 112) R PL) _ _ MU3)| exact ESO2| ktac| djic]| ktac| djic]. }
    intros msf (mF & -> & CEOF & STKF & MUF & WMF & MIF).
    replace (off + (st_out st - (st_out st - rlen outb))) with (off + rlen outb) in CEOF by lia.
    assert (MUF' : munch ((lo, bv_unsigned sp1) :: [(R, R + 320); (MV, MV + 4)] ++ fp_of addr O2) m4 mF).
    { eapply munch_weaken; [| exact MUF]. intros x Hx. cbn [outside app] in *. destruct Hx as (_ & Hx2 & Hx3 & _).
      repeat split; lia. }
    destruct (L_cwl c st4 m4 mF O2 sp1 tp lo [(R, R + 320); (MV, MV + 4)] ENV4 (CLF st4) MUF' WMF MIF) as [EF FRF].
    assert (KSF : keeps psegs (fp_of addr O2) m4 mF).
    { eapply keeps_of_munch; [exact MUF| exact WMF|].
      eapply (apart_writesA c st4 m4 O2 sp1 tp lo); [exact ENV4| exact (CLF st4)|].
      constructor; [right; constructor; cbn [fst snd]; lia| constructor]. }
    pose proof LAWS as LW2. destruct LW2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_ftr2 & L_fmono2 & _).
    eapply CLOSE; [exact FRM4| exact EF| | | | | | exact CEOF| exact STKF].
    + eapply L_ftr2; [exact FR3|]. eapply L_ftr2; [| exact FRF].
      eapply L_fmono2; [exact FRAME4| lia| intros x _; exact I].
    + eapply keeps_trans; [exact KS3|]. eapply keeps_trans; [exact KEEP4| exact KSF].
    + exact (ao_transK _ _ _ _ _ _ (ao_munchK _ _ _ _ MU3) (ao_transK _ _ _ _ _ _ AO34 (ao_munchK _ _ _ _ MUF))).
    + eapply ao_carryK; [exact (ao_transK _ _ _ _ _ _ AO34 (ao_munchK _ _ _ _ MUF))| exact CEN3| ktac| djic].
    + unfold res. cbn [fst snd]. destruct (Z.eqb_spec (rlen outb) 0) as [E0|_]; [contradiction|]. cbn [negb orb Z.b2z].
      eapply ao_carryK; [exact (ao_transK _ _ _ _ _ _ AO34 (ao_munchK _ _ _ _ MUF))| exact CMV3| ktac| djic].
Qed.

End IcA.
