(* SPDX-License-Identifier: MIT *)
(** * GzRU.PGets: gzgets (zlib 1.4 gzread.c l.613-681) on gzio_fuzzer's +PR image, its contract

    [gzgets_ok] is [GzReadContracts.gzgets_stmt], over PlainE0/GzRU/RGets.v's segments, musl's memchr
    ([GzRU.MemchrZ.memchr_z]) and memcpy ([P.F_memcpy.memcpy_spec]), and gz_fetch's and gz_error's contracts (section
    hypotheses: GzR/PFetch's [gz_fetch_ok], [ERR]).  The model looks for the newline with [=? 10] on out's Z values
    while the machine compares bytes; they agree because out holds bytes (er_api's slot 13: [pg_find_bytes]).

    The paths: NULL handle, len < 1, a write handle, or a serious error with nothing buffered (NULL, [pg_ret_entry]);
    a read handle has no stall (er_api's slot 16, (R)), so read_unstall is the identity; the pending skip with gz_skip
    inlined ([pg_skip]: gz_fetch inside; at the end of the input gz_error(Z_BUF_ERROR, "unexpected end of file") for a
    gzip stream with err Z_OK ([pg_err]), then past = 1, skip = 0); len = 1 (the empty string, [pg_after_skip]); the
    copy loop ([pg_main]: memchr for the newline in min(x.have, left) bytes of out and memcpy of the bytes through it
    ([pg_chr_cpy]), then the exit or the next round ([pg_cpy_exit], [pg_cpy_more]); or gz_fetch: past = 1 at the end
    of the file, and 1.4: a failed fetch that left nothing ends the loop with what was copied); the exit
    ([pg_exit_bytes]: NULL when nothing was copied, else the NUL after the bytes and buf). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame RLook RDecomp14 RFetch PAvail PDecomp
  PFetch PRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzRU Require Import MemchrZ RGets.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma pg_byte_unsigned : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof.
  intros v Hv. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. exact Hv.
Qed.

(** memchr's search and the model's [find] agree on a window of bytes. *)
Lemma pg_find_bytes : forall (w : list Z) (s : nat), Forall (fun v => 0 <= v < 256) w ->
  find (fun p => snd p =? 10) (combine (seq s (length w)) w)
  = match find_byte 10 (gz_bytes w) with Some i => Some ((s + i)%nat, nth i w 0) | None => None end.
Proof.
  induction w as [|v w IH]; intros s Hw; [reflexivity|].
  inversion Hw as [|? ? Hv Hw']; subst. cbn [length seq combine find gz_bytes map find_byte snd].
  rewrite pg_byte_unsigned by lia.
  destruct (Z.eqb_spec v 10) as [E|E].
  - subst v. rewrite Nat.add_0_r. reflexivity.
  - unfold gz_bytes in IH. rewrite (IH (S s) Hw').
    destruct (find_byte 10 (map (Z_to_bv 8) w)) as [i|]; [|reflexivity].
    cbn [nth]. rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma pg_gz_bytes_app : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros l1 l2. unfold gz_bytes. apply map_app. Qed.

Lemma pg_len_gz_bytes : forall l, Z.of_nat (length (gz_bytes l)) = zlen l.
Proof. intros l. unfold gz_bytes, zlen. rewrite length_map. reflexivity. Qed.

Lemma pg_upd_app : forall {X} (l1 l2 : list X) x, upd (l1 ++ l2) (length l1) x = l1 ++ upd l2 0 x.
Proof. induction l1 as [|y l1 IH]; intros l2 x; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

(** The NUL after the bytes read: the string, and the caller's whole array. *)
Lemma pg_nul_bytes : forall (m : mem) Bf (acc : list Z) (rest : list byte),
  (1 <= length rest)%nat -> u8arr psegs m Bf (upd (gz_bytes acc ++ rest) (Z.to_nat (zlen acc)) (Z_to_bv 8 0)) ->
  bytes_at psegs m Bf (gz_bytes (acc ++ [0])) /\ rd_arr psegs m Bf (zlen acc + Z.of_nat (length rest)).
Proof.
  intros m Bf acc rest Hr U.
  assert (E : Z.to_nat (zlen acc) = length (gz_bytes acc)) by (unfold zlen, gz_bytes; rewrite length_map; lia).
  rewrite E, pg_upd_app in U.
  destruct rest as [|r0 rest']; [cbn in Hr; lia|]. cbn [upd] in U.
  split.
  - rewrite pg_gz_bytes_app. destruct U as [Ub _]. apply bytes_at_app in Ub. destruct Ub as [Ub1 Ub2].
    apply bytes_at_app. split; [exact Ub1|].
    change (Z_to_bv 8 0 :: rest') with ([Z_to_bv 8 0] ++ rest') in Ub2. apply bytes_at_app in Ub2. exact (proj1 Ub2).
  - exists (gz_bytes acc ++ Z_to_bv 8 0 :: rest'). split; [|exact U].
    rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes. cbn [length]. lia.
Qed.

Lemma pg_forall_lsub : forall (P : Z -> Prop) l off n, Forall P l -> Forall P (lsub l off n).
Proof.
  intros P l off n H. unfold lsub.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in H. apply Forall_app in H. destruct H as [_ H].
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) l)) in H. apply Forall_app in H. exact (proj1 H).
Qed.

(** An array where the memory is the same is still an array. *)
Lemma pg_u8arr_agree : forall (m m' : mem) a bs, u8arr psegs m a bs ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> m' x = m x) -> u8arr psegs m' a bs.
Proof.
  intros m m' a bs [[H0 [H1 H2]] [_ [_ H3]]] E.
  split; (split; [exact H0| split; [exact H1|]]).
  - intros i Hi. unfold mrd. rewrite (E (wa (a + Z.of_nat i))) by (rewrite wa_unsigned by lia; lia). exact (H2 i Hi).
  - intros i Hi. unfold wview. rewrite (E (wa (a + i))) by (rewrite wa_unsigned by lia; lia). exact (H3 i Hi).
Qed.

Lemma pg_u8arr_nil : forall (m : mem) a, 0 <= a < 2 ^ 64 -> u8arr psegs m a [].
Proof.
  intros m a Ha. split; (split; [lia| split; [cbn; lia|]]).
  - intros i Hi. cbn in Hi. lia.
  - intros i Hi. cbn in Hi. lia.
Qed.

Lemma pg_zlen_app : forall l1 l2 : list Z, zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros l1 l2. unfold zlen. rewrite length_app. lia. Qed.

Lemma pg_zlen_firstn : forall (l : list Z) k, 0 <= k <= zlen l -> zlen (firstn (Z.to_nat k) l) = k.
Proof. intros l k Hk. unfold zlen in *. rewrite length_firstn. lia. Qed.

Section Gets.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hs96 : 96 <= stack_of FGzgets.
Hypothesis Hsf : 96 + stack_of FGz_fetch <= stack_of FGzgets.
Hypothesis Hse : 96 + stack_of FGz_error <= stack_of FGzgets.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x60000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis FETCHC :
  gz_fetch_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
(** 1.4: gz_error at the end of the input inside the skip. *)
Hypothesis ERR : gz_error_stmt psegs gops gzio_pc stack_of addr env frame.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pg_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pg_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pg_implM_gunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (gunr gops (A:=A)) s Q ms.
Proof. intros A s Q ms. rewrite gunr_munr. apply implM_unr. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma pg_client_frame : forall c s s' m m' sp X E n, frame c s s' m m' sp X -> client c s sp E n -> client c s' sp E n.
Proof. exact (proj1 CLAWS). Qed.

Lemma pg_client_keep : forall c s s' m m' sp X E n (x : word), frame c s s' m m' sp X -> client c s sp E n ->
  E <= bv_unsigned x < E + n -> outside X (bv_unsigned x) -> m' x = m x.
Proof. exact (proj1 (proj2 CLAWS)). Qed.

Lemma pg_client_stack : forall c s m O sp tp lo E n, env c s m O sp tp lo -> client c s sp E n ->
  E + n <= lo \/ bv_unsigned sp <= E.
Proof. exact (proj2 (proj2 CLAWS)). Qed.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

(** 1.4: the loop's flag (a failed fetch that left nothing) no longer turns the result into NULL. *)
Definition pg_kl (x : G * list Z * bool) : @M St (option G * option (list Z))%type :=
  match x with
  | (g2, got, _) => gret gops (Some g2, match got with [] => None | _ => Some got end)
  end.

(** 1.4: len = 1 gives the empty string. *)
Definition pg_ks (len : Z) (r : G * Z) : @M St (option G * option (list Z))%type :=
  match r with
  | (g1, r1) =>
      if r1 =? -1 then gret gops (Some g1, None)
      else if len - 1 =? 0 then gret gops (Some g1, Some [])
      else gbind gops (gzgets_loop gops gfuel gfuel g1 (len - 1) []) pg_kl
  end.

Lemma pg_unfold : forall (g : G) len,
  gzgets gops gfuel (Some g) len =
  if len <? 1 then gret gops (Some g, None)
  else if not_reading g then gret gops (Some g, None)
  else gbind gops (read_unstall gops g) (fun g' => gbind gops (gz_skip_pending gops gfuel g') (pg_ks len)).
Proof. reflexivity. Qed.

(** No stall: read_unstall is the identity. *)
Lemma pg_unstall0 : forall g : G, g_again g = 0 -> read_unstall gops g = gret gops g.
Proof. intros g H. unfold read_unstall. rewrite H. reflexivity. Qed.

(** gz_skip's and gzgets' step over [k] bytes of out. *)
Definition pg_upd (g : G) (k : Z) : G :=
  set_pos (x_pos (g_x g) + k) (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g)).

(** One round of the copy loop with bytes in out. *)
Definition pg_body (n : nat) (g : G) (left : Z) (acc : list Z) : @M St (G * list Z * bool)%type :=
  let k := Z.min (x_have (g_x g)) left in
  let window := lsub (b_data (g_out g)) (x_next (g_x g)) k in
  let '(k', eol) :=
    match find (fun p => snd p =? 10) (combine (seq 0 (length window)) window) with
    | Some (i, _) => (Z.of_nat i + 1, true)
    | None => (k, false)
    end in
  let bs := firstn (Z.to_nat k') window in
  let g2 := set_pos (x_pos (g_x g) + k') (set_xnext (x_next (g_x g) + k') (set_have (x_have (g_x g) - k') g)) in
  if negb (left - k' =? 0) && negb eol then gzgets_loop gops gfuel n g2 (left - k') (acc ++ bs)
  else gret gops (g2, acc ++ bs, false).

Lemma pg_loop_have : forall n (g : G) left acc s Q ms, x_have (g_x g) <> 0 ->
  implM psegs (pg_body n g left acc) s Q ms -> implM psegs (gzgets_loop gops gfuel (S n) g left acc) s Q ms.
Proof.
  intros n g left acc s Q ms Hh H. cbn [gzgets_loop].
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hh).
  apply pg_implM_gbind'. apply pg_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity.
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hh).
  exact H.
Qed.

Lemma pg_loop_fetch : forall n (g : G) left acc s Q ms, x_have (g_x g) = 0 ->
  implM psegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt psegs (Q (fst r, acc, true) s') ms'
                     else if x_have (g_x (fst r)) =? 0 then evt psegs (Q (set_past 1 (fst r), acc, false) s') ms'
                     else implM psegs (pg_body n (fst r) left acc) s' Q ms') ms ->
  implM psegs (gzgets_loop gops gfuel (S n) g left acc) s Q ms.
Proof.
  intros n g left acc s Q ms Hh H. cbn [gzgets_loop]. rewrite Hh.
  replace (0 =? 0) with true by reflexivity.
  apply pg_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)); [apply pg_implM_gret; exact H'|].
  destruct (x_have (g_x g1) =? 0); [apply pg_implM_gret; exact H'| exact H'].
Qed.

Lemma pg_body_found : forall n (g : G) left acc i v,
  find (fun p => snd p =? 10)
    (combine (seq 0 (length (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))))
             (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))) = Some (i, v) ->
  pg_body n g left acc
  = gret gops (pg_upd g (Z.of_nat i + 1),
               acc ++ firstn (Z.to_nat (Z.of_nat i + 1)) (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)),
               false).
Proof.
  intros n g left acc i v H. unfold pg_body. cbv zeta. rewrite H. rewrite andb_false_r. reflexivity.
Qed.

Lemma pg_body_nf : forall n (g : G) left acc,
  find (fun p => snd p =? 10)
    (combine (seq 0 (length (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))))
             (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))) = None ->
  pg_body n g left acc
  = if negb (left - Z.min (x_have (g_x g)) left =? 0)
    then gzgets_loop gops gfuel n (pg_upd g (Z.min (x_have (g_x g)) left)) (left - Z.min (x_have (g_x g)) left)
           (acc ++ firstn (Z.to_nat (Z.min (x_have (g_x g)) left))
                     (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)))
    else gret gops (pg_upd g (Z.min (x_have (g_x g)) left),
                    acc ++ firstn (Z.to_nat (Z.min (x_have (g_x g)) left))
                              (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)), false).
Proof.
  intros n g left acc H. unfold pg_body. cbv zeta. rewrite H. cbn [negb]. rewrite andb_true_r. reflexivity.
Qed.

(** 1.4's skip loop arms (GzR/PRead's [pr_skip_have] / [pr_skip_end] / [pr_skip_fetch]). *)
Lemma pg_skip_have : forall n (g : G) s Q ms, x_have (g_x g) <> 0 ->
  (if g_skip (gz_skip_have g) =? 0 then evt psegs (Q (gz_skip_have g, 0) s) ms
   else implM psegs (gz_skip_loop gops gfuel n (gz_skip_have g)) s Q ms) ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh H. cbn [gz_skip_loop].
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. apply pg_implM_gbind'. apply pg_implM_gret. apply evt_done. cbv beta iota.
  destruct (g_skip (gz_skip_have g) =? 0); [apply pg_implM_gret; exact H| exact H].
Qed.

Lemma pg_skip_end : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM psegs (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
               else gret gops g) s
    (fun g' s' ms' => evt psegs (Q (ps_end g', 0) s') ms') ms ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He Ha H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pg_implM_gbind'. apply pg_implM_gbind'. eapply implM_mono; [exact H|]. intros g' s' ms' H'.
  apply pg_implM_gret. apply evt_done. cbv beta iota. apply pg_implM_gret. exact H'.
Qed.

Lemma pg_skip_fetch : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g = 0 ->
  implM psegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt psegs (Q (fst r, -1) s') ms'
                     else if g_skip (fst r) =? 0 then evt psegs (Q (fst r, 0) s') ms'
                     else implM psegs (gz_skip_loop gops gfuel n (fst r)) s' Q ms') ms ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He H. cbn [gz_skip_loop].
  rewrite Hh, He. cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pg_implM_gbind'. apply pg_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'.
  cbn [fst snd] in H'. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)).
  - apply pg_implM_gret. apply evt_done. cbv beta iota. apply pg_implM_gret. exact H'.
  - apply pg_implM_gret. apply evt_done. cbv beta iota.
    destruct (g_skip g1 =? 0); [apply pg_implM_gret; exact H'| exact H'].
Qed.

(* ------------------------------------------------------------------------- *)
(* The handle after a step, a cleared seek, past = 1                         *)
(* ------------------------------------------------------------------------- *)

(** 1.4: the handle has junk and again. *)
Ltac pg_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast glevel
                 gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [pg_upd set_pos set_have set_xnext set_x set_seek set_skip set_skip14 set_past g_self g_x g_mode g_fd g_path
       g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip
       g_seek g_err g_msg g_strm s_src s_ain s_nout s_aout s_z x_have x_next x_pos] in *.

Lemma pg_upd_ok : forall (g : G) k, gz_ok g -> gz_er (Some g) -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (pg_upd g k).
Proof.
  intros g k H Her Hm Hk Hp. destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & Hhv & _).
  specialize (Hhv ltac:(lia)).
  unfold gz_ok, pg_upd in *. pg_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); unfold POS_MAX in *; lia.
Qed.

Lemma pg_upd_er : forall (g : G) k, gz_er (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_er (Some (pg_upd g k)).
Proof.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12). clear H. pg_rec g.
  specialize (H5 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 H12))))))))))). intros _. lia.
Qed.

Lemma pg_upd_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) ->
  gz_fields addr (pg_upd g k) inp outp (nxt + k) start skip ni no how eof past rst ao.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao H Hm Hk.
  unfold gz_fields, out_live, comp_live in *. pg_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
  intros Hol _. rewrite (F3 Hol (fun _ => ltac:(lia))). lia.
Qed.

(** past = 1: GzR/PRead's lemmas (1.4). *)
Lemma pg_past_ok : forall g : G, gz_ok g -> gz_ok (set_past 1 g).
Proof. exact pr_past_ok. Qed.

Lemma pg_past_er : forall g : G, gz_er (Some g) -> gz_er (Some (set_past 1 g)).
Proof. exact pr_past_er. Qed.

Lemma pg_past_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_past 1 g) inp outp nxt start skip ni no how eof 1 rst ao.
Proof. exact (pr_past_fields addr). Qed.

(** The head cells change (inside [(A, A + 136)]) to those of [g']: the handle is [g']. *)
Lemma pg_rel_hd : forall (st : St) (m m' : mem) (g g' : G) A nxt nxt' inp outp start skip skip' ni no ti to how eof
    past past' rst ao pad0 pad1 p1 p2,
  A = addr (g_self g) -> gz_ok g' -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 -> s_ain (g_strm g) = 0 ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A, A + 136)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' A
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past'
             (g_level g') (g_strategy g') rst skip' (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  gz_fields addr g' inp outp nxt' start skip' ni no how eof past' rst ao ->
  s_ain (g_strm g') = 0 ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gzh st m' A (Some g').
Proof.
  intros st m m' g g' A nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2
         Hfile Hok' HA HA63 Eain Hzs Hf Hmem Hz Hdisj Hrng MU WM GH Hf' Eain' Eself Ein Eout Epath Emsg Ez Esize Emode
         Edir.
  split; [split; [rewrite Eself; exact Hfile|]|].
  2: { intros g1 E. injection E as <-. exact (conj Hok' (conj HA HA63)). }
  rewrite Hfile in GH, Hzs, Hz, MU |- *.
  refine (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
            m m' g g' nxt' inp outp start skip' ni ni no ti to how eof past' rst ao pad0 pad1 p1 p2
            nxt start skip no how eof past rst ao Hf Hmem Hz Hdisj Hrng _ WM GH _ Hf' Eain' Eself Ein Eout Epath Emsg Ez
            Esize Emode Edir ltac:(eapply gz_live_fields; [exact Hf| exact Hf'| exact Emode])).
  - eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv in Hx. cbn [outside] in Hx |- *.
    destruct Hx as [Hx _]. split; [unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx; lia| exact I].
  - rewrite Eain'. rewrite Eain in Hzs. eapply rw_cells_transport; [exact Hzs| exact MU| exact WM|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
Qed.

Lemma pg_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

Lemma pg_used0 : forall g : G, g_seek g = 0 -> gz_used g = x_pos (g_x g).
Proof. intros g H. unfold gz_used. rewrite H. cbn [Z.eqb]. lia. Qed.


Lemma pg_gzf_away : forall (s : St) (m m' : mem) file (g : G) W,
  gzh s m file (Some g) -> src_ok g -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g) ->
  gzh s m' file (Some g).
Proof.
  intros s m m' file g W [[Hfile Hrel] Hok] Hs Hmu Hwm HW. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away_src psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Hs| exact Hmu| exact Hwm| exact HW].
Qed.

(** 1.4's entry test ([GzRead.not_reading]): not reading, or a serious error with no stall and nothing buffered. *)
Lemma pg_not_reading : forall g : G, not_reading g = true ->
  g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5 /\ g_again g = 0 /\ x_have (g_x g) = 0).
Proof.
  intros g H. unfold not_reading, read_blocked in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H H2].
    apply negb_true_iff in H. apply orb_false_iff in H. destruct H as [H0 H1].
    apply Z.eqb_neq in H0, H1. apply Z.eqb_eq in H2, H3. unfold Z_OK, Z_BUF_ERROR in H0, H1.
    split; [exact H0|]. split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma pg_reading : forall g : G, not_reading g = false ->
  g_mode g = GZ_READ /\ (g_err g = 0 \/ g_err g = -5 \/ g_again g <> 0 \/ x_have (g_x g) <> 0).
Proof.
  intros g H. unfold not_reading, read_blocked in H. apply orb_false_iff in H. destruct H as [H1 H2].
  apply negb_false_iff in H1. apply Z.eqb_eq in H1. split; [exact H1|].
  destruct (Z.eq_dec (g_err g) 0) as [E0|N0]; [left; exact E0|].
  destruct (Z.eq_dec (g_err g) (-5)) as [E5|N5]; [right; left; exact E5|].
  destruct (Z.eq_dec (g_again g) 0) as [EA|NA]; [| right; right; left; exact NA].
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [EH|NH]; [| right; right; right; exact NH].
  exfalso. rewrite EA, EH in H2. unfold Z_OK, Z_BUF_ERROR in H2.
  rewrite (proj2 (Z.eqb_neq _ _) N0), (proj2 (Z.eqb_neq _ _) N5) in H2. cbn in H2. discriminate H2.
Qed.

(** The window memchr searches, the bytes copied, memchr's result. *)
Definition pg_w (g : G) (left : Z) : list Z := lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left).
Definition pg_n' (g : G) (left : Z) : Z :=
  match find_byte 10 (gz_bytes (pg_w g left)) with Some i => Z.of_nat i + 1 | None => Z.min (x_have (g_x g)) left end.
Definition pg_r (g : G) (left nxt : Z) : Z :=
  match find_byte 10 (gz_bytes (pg_w g left)) with Some i => nxt + Z.of_nat i | None => 0 end.

Lemma pg_n'_eq : forall (g : G) left nxt, 0 < nxt ->
  ggt_n' (pg_r g left nxt) nxt (Z.min (x_have (g_x g)) left) = pg_n' g left.
Proof.
  intros g left nxt Hn. unfold ggt_n', pg_r, pg_n'. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|].
  - replace (nxt + Z.of_nat i =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota. lia.
  - reflexivity.
Qed.

(** The search's facts: the index found is inside the window, the bytes copied are the window's first [n']. *)
Lemma pg_find_cases : forall (g : G) left,
  Forall (fun v => 0 <= v < 256) (pg_w g left) ->
  (exists i, find_byte 10 (gz_bytes (pg_w g left)) = Some i /\ (i < length (pg_w g left))%nat
             /\ find (fun p => snd p =? 10) (combine (seq 0 (length (pg_w g left))) (pg_w g left))
                = Some (i, nth i (pg_w g left) 0)
             /\ pg_n' g left = Z.of_nat i + 1)
  \/ (find_byte 10 (gz_bytes (pg_w g left)) = None
      /\ find (fun p => snd p =? 10) (combine (seq 0 (length (pg_w g left))) (pg_w g left)) = None
      /\ pg_n' g left = Z.min (x_have (g_x g)) left).
Proof.
  intros g left Hw. pose proof (pg_find_bytes (pg_w g left) 0 Hw) as Ef. cbn [Nat.add] in Ef.
  unfold pg_n'. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|] eqn:Eb.
  - left. exists i. split; [reflexivity|]. split.
    + destruct (find_byte_Some _ _ _ Eb) as (Hl & _). unfold gz_bytes in Hl. rewrite length_map in Hl. exact Hl.
    + split; [exact Ef| reflexivity].
  - right. split; [reflexivity|]. split; [exact Ef| reflexivity].
Qed.

Lemma pg_implM_of_evt : forall {X} (x : @M St X) s Q ms, evt psegs (fun ms' => implM psegs x s Q ms') ms ->
  implM psegs x s Q ms.
Proof. intros X x s Q ms H. eapply implM_evt; [exact H|]. intros ms' H'. exact H'. Qed.

(** gzgets' return of NULL from its entry, the handle as it was: nothing written outside the free stack. *)
Lemma pg_ret_entry : forall (f : option G) file Bf n (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) c lo s m
    m' (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (own f) sp tp lo -> match f with Some _ => gzh s m file f | None => True end -> api_ok f ->
  rd_ok rd_eof f s -> (forall g, f = Some g -> src_ok g) -> 0 <= n -> rd_arr psegs m Bf n ->
  (Bf + n <= lo \/ bv_unsigned sp <= Bf) -> munch [(lo, bv_unsigned sp)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> frm0 fc ->
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [(Bf, Bf + n)] []
    (fun r : option G * option (list Z) => own (fst r))
    (fun r s' m' a0' => match fst r with Some _ => gzh s' m' file (fst r) | None => True end
       /\ gz_step f (fst r) n /\ api_ok (fst r) /\ rd_ok rd_eof (fst r) s'
       /\ match snd r with
          | None => a0' = wz 0
          | Some bs => a0' = wz Bf /\ bytes_at psegs m' Bf (gz_bytes (bs ++ [0]))
          end
       /\ rd_arr psegs m' Bf n)
    (f, None) s (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros f file Bf n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
         t3 t4 t5 t6 F fc Henv Hgf Hapi Hrok Hsrc Hn [bs [Hbl Hbs]] HBfs MU WM MI Hfc. laws.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own f)) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI) as [Henv' Hfr'].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [exact Henv'|]. split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split.
  { destruct f as [g|]; [|exact I].
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
    eapply pg_gzf_away; [exact Hgf| exact (Hsrc g eq_refl)| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  split; [exact (gz_step_same f n Hn)|]. split; [exact Hapi|]. split; [exact Hrok|]. split; [reflexivity|].
  exists bs. split; [exact Hbl|]. eapply u8arr_transport; [exact Hbs| exact MU| exact WM|].
  cbn [disjoint_from]. split; [rewrite Hbl; lia| exact I].
Qed.

(* ------------------------------------------------------------------------- *)
(* The paths                                                                 *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A Bf len0 : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGzgets.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x60000 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis HBf : 0 < Bf.
Hypothesis HBf63 : Bf + len0 < 2 ^ 63.
Hypothesis Hlen0 : 1 <= len0 < 2 ^ 31.
Hypothesis HBfs : Bf + len0 <= lo \/ bv_unsigned sp <= Bf.
Hypothesis HU : gz_used g0 + len0 <= POS_MAX.
Hypothesis Hm0 : g_mode g0 = GZ_READ.

Local Notation Q := (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                       [(Bf, Bf + len0)] [] (fun r : option G * option (list Z) => own (fst r))
                       (fun r s' m' a0' => match fst r with Some _ => gzh s' m' A (fst r) | None => True end
                          /\ gz_step (Some g0) (fst r) len0 /\ api_ok (fst r) /\ rd_ok rd_eof (fst r) s'
                          /\ match snd r with
                             | None => a0' = wz 0
                             | Some bs => a0' = wz Bf /\ bytes_at psegs m' Bf (gz_bytes (bs ++ [0]))
                             end
                          /\ rd_arr psegs m' Bf len0)).

Lemma pg_sp' : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp - 96.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pg_sp_mod : bv_unsigned (wz (bv_unsigned sp + -96)) mod 16 = 0.
Proof.
  rewrite pg_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 96) 6 16) by lia.
  replace (bv_unsigned sp - 96 + 6 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** In gzgets' body: what the gz layer owns at the frame's sp, the client framed since the entry, the frame, the
    handle, the caller's buffer its own. *)
Definition pg_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -96)) tp lo /\ frame c sE st mE m sp [(Bf, Bf + len0)]
  /\ ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ gzh st m A (Some g) /\ gz_er (Some g)
  /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st /\ client c st sp Bf len0.

Lemma pg_stk : forall st m g, pg_inv st m g -> stk psegs m lo (bv_unsigned sp + -96) /\ mem_inv psegs m.
Proof.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pg_sp' in S.
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in S by lia. exact S.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

Lemma pg_env_sp : forall st m g, pg_inv st m g -> env c st m (own (Some g)) sp tp lo.
Proof.
  intros st m g Hinv. destruct (pg_stk st m g Hinv) as [STK _]. destruct Hinv as (Henv & _ & FR & _). laws.
  unfold ggt_frame in FR.
  pose proof (pf_frame_stk m lo (bv_unsigned sp) 96 _ STK FR eq_refl ltac:(lia)) as STKt.
  exact (Lpop c st m _ sp (wz (bv_unsigned sp + -96)) tp lo sE mE _ Henv HenvE ltac:(rewrite pg_sp'; lia)
           ltac:(rewrite pg_sp'; exact STKt)).
Qed.

Lemma pg_sep : forall st m g, pg_inv st m g ->
  Forall (fun iv => Bf + len0 <= fst iv \/ snd iv <= Bf) (gz_fp addr dblocks iblocks g).
Proof.
  intros st m g Hinv. pose proof (pg_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & Hcl).
  laws. exact (Lcsep _ _ _ _ _ _ _ _ _ Hsp Hcl).
Qed.

Lemma pg_sepA : forall st m g, pg_inv st m g -> Bf + len0 <= A \/ A + GZ_STATE_SIZE <= Bf.
Proof.
  intros st m g Hinv. pose proof (pg_sep st m g Hinv) as Hsep. destruct Hinv as (_ & _ & _ & [[Hfile _] _] & _).
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D.
  rewrite <- Hfile in D. exact D.
Qed.

(** gz_fetch returned: the invariant for its handle, the caller's buffer untouched. *)
Lemma pg_fetch_ret : forall st st' m m' g g',
  pg_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -96)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -96)) tp lo ->
  gzh st' m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st' ->
  pg_inv st' m' g' /\ (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x).
Proof.
  intros st st' m m' g g' (Henv & Hfr & FR & _ & _ & _ & _ & Hcl) Hfr' Henv' Hgf' Her' Hm' Hrok'. laws.
  unfold ggt_frame in FR.
  pose proof (Lmono c st st' m m' sp (wz (bv_unsigned sp + -96)) [] [] Hfr' ltac:(rewrite pg_sp'; lia) (fun x H => H))
    as Fr0.
  split; [|intros x Hx; exact (pg_client_keep c st st' m m' sp [] Bf len0 x Fr0 Hcl Hx I)].
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -96)) [] [(Bf, Bf + len0)] Hfr'
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
  - unfold ggt_frame. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx.
    eapply Labove; [exact Hfr'| rewrite pg_sp'; lia| exact I].
  - exact (pg_client_frame c st st' m m' sp [] Bf len0 Fr0 Hcl).
Qed.

(** A write inside the caller's buffer: [env] and the client framed. *)
Lemma pg_cpy_env : forall st m m' g E n, pg_inv st m g -> munch [(E, E + n)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> Bf <= E -> E + n <= Bf + len0 ->
  env c st m' (own (Some g)) (wz (bv_unsigned sp + -96)) tp lo /\ frame c sE st mE m' sp [(Bf, Bf + len0)].
Proof.
  intros st m m' g E n Hinv MU WM MI H1 H2. pose proof (pg_env_sp st m g Hinv) as Hsp.
  destruct Hinv as (_ & Hfr & _ & _ & _ & _ & _ & Hcl). laws.
  assert (MU' : munch [(Bf, Bf + len0)] m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lcw c st m m' _ sp tp lo Bf len0 Hsp Hcl MU' WM MI) as [Henv1 Hfr1].
  split.
  - eapply Lpush; [exact Henv1| rewrite pg_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1).
Qed.

Lemma pg_munch_head : forall m m' g, A = addr (g_self g) -> munch [(A, A + 136)] m m' ->
  forall o, munch ((lo, o) :: fp_of addr (own (Some g))) m m'.
Proof.
  intros m m' g Hfile MU o. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]]. rewrite <- Hfile in Hx.
  split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

(** A head write (or none) between calls: the invariant for the new handle. *)
Lemma pg_inv_head : forall st m m' g g', pg_inv st m g -> munch [(A, A + 136)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> pg_inv st m' g'.
Proof.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _ & _ & _ & Hcl) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pg_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -96)) [] [(Bf, Bf + len0)] Hfr1
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
Qed.

Lemma pg_inv_same : forall st m m' g, pg_inv st m g -> munch [] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> pg_inv st m' g.
Proof.
  intros st m m' g Hinv MU WM MI FR. pose proof Hinv as (_ & _ & _ & Hgf & Her & Hm & Hrok & _).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  eapply pg_inv_head; [exact Hinv| | exact WM| exact MI| exact FR| | exact Her| exact Hm| exact Hrok| reflexivity].
  - eapply munch_weaken; [|exact MU]. intros x _. exact I.
  - eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
    apply Forall_forall. intros iv _. exact I.
Qed.

(** The handle's fd is the entry's, its position no lower (gz_step's fd and x.pos conjuncts). *)
Definition pg_from (g : G) : Prop := g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g).

(** gzgets' return of NULL after writes inside the state block (or none). *)
Lemma pg_exit_none : forall st m m' g g' W (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> munch W m m' -> sub_fp W [(A, A + GZ_STATE_SIZE)] -> wmono psegs m m' -> mem_inv psegs m' ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> gz_used g' <= gz_used g0 + len0 -> pg_from g' -> rd_arr psegs m' Bf len0 ->
  frm0 fc ->
  Q (Some g', None) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros st m m' g g' W t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU Hsub WM MI Hgf' Her' Hm' Hrok' Eo Hused
         [Hfd' Hxp'] Harr Hfc.
  pose proof (pg_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply Hsub. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. rewrite Hfile. exact (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx). }
  destruct (Lown c st m m' _ sp tp lo Hsp MU' WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia)
                                                  (fun x _ => I)))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [exact Hgf'|]. split.
  { split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm', Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| lia]. }
  split; [exact (pf_api_read g' Her' Hm')|]. split; [exact Hrok'|]. split; [reflexivity| exact Harr].
Qed.

(** gzgets' return of buf after the NUL write in the caller's buffer. *)
Lemma pg_exit_str : forall st m m' g bs (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> munch [(Bf, Bf + len0)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  bytes_at psegs m' Bf (gz_bytes (bs ++ [0])) -> rd_arr psegs m' Bf len0 -> gz_used g <= gz_used g0 + len0 ->
  pg_from g -> frm0 fc ->
  Q (Some g, Some bs) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz Bf) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros st m m' g bs t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hb Harr Hused [Hfd' Hxp'] Hfc.
  pose proof (pg_env_sp st m g Hinv) as Hsp. pose proof (pg_sep st m g Hinv) as Hsep.
  destruct Hinv as (_ & Hfr & _ & Hgf & Her & Hm & Hrok & Hcl). laws.
  destruct (Lcw c st m m' _ sp tp lo Bf len0 Hsp Hcl MU WM MI) as [Henv1 Hfr1].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [exact Henv1|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)|]. split; [apply keeps_nil|].
  cbn [fst snd]. split.
  { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hsep]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  split.
  { split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm, Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| lia]. }
  split; [exact (pf_api_read g Her Hm)|]. split; [exact Hrok|]. split; [split; [reflexivity| exact Hb]| exact Harr].
Qed.

(** At the NUL store (0x20520) with [acc] read (1.4: possibly none, for len = 1): the NUL after the bytes, and buf. *)
Lemma pg_nul_exit : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (bp : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  bp = Bf + zlen acc -> pg_inv st m g -> 0 <= zlen acc <= len0 - 1 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m (Bf + zlen acc) rest ->
  gz_used g <= gz_used g0 + len0 -> pg_from g -> frm0 fc ->
  evt psegs (Q (Some g, Some acc) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_NUL) fc None m (seg_rom psegs)).
Proof.
  intros g st m acc rest bp ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 F fc
         Ebp Hinv Hacc Hb Hrl Hu Hused Hfrom Hfc. subst bp.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  assert (Hall : Z.of_nat (length (gz_bytes acc ++ rest)) = len0)
    by (rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes; lia).
  assert (U : u8arr psegs m Bf (gz_bytes acc ++ rest))
    by (apply pr_u8arr_app; [exact Hb| rewrite pg_len_gz_bytes; exact Hu]).
  eapply evt_mono.
  { eapply ggx_nul with (A := A) (lo := lo) (Bf := Bf) (i := zlen acc) (bs := gz_bytes acc ++ rest);
      first [exact FR | exact STK | exact U | exact MI | (rewrite Hall; exact HBfs) | lia]. }
  intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & U').
  rewrite Hall in MU.
  destruct (pg_nul_bytes m' Bf acc rest ltac:(lia) U') as [Hnb Hna].
  eapply (pg_exit_str st m m' g acc); [exact Hinv| exact MU| exact WM| exact MI'| exact Hnb| | exact Hused|
                                      exact Hfrom| exact Hfc].
  replace len0 with (zlen acc + Z.of_nat (length rest)) by lia. exact Hna.
Qed.

(** The exit test (0x204b8) with [acc] read: NULL when nothing was copied, else the NUL after the bytes and buf. *)
Lemma pg_exit_bytes : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (bp : Z) (fl : bool)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  bp = Bf + zlen acc -> pg_inv st m g -> zlen acc <= len0 - 1 -> 1 < len0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m bp rest ->
  gz_used g <= gz_used g0 + len0 -> pg_from g -> frm0 fc ->
  implM psegs (pg_kl (g, acc, fl)) st Q
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros g st m acc rest bp fl ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 F fc
         Ebp Hinv Hacc Hl2 Hb Hrl Hu Hused Hfrom Hfc. subst bp.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  unfold pg_kl. cbv beta iota.
  destruct acc as [|a acc'].
  - (* nothing copied: NULL *)
    apply pg_implM_gret.
    replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia).
    eapply evt_mono.
    { eapply ggx_null with (A := A) (lo := lo); first [exact FR | exact STK | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_exit_none st m m' g g []); [exact Hinv| exact MU| intros x _; exact I| exact WM| exact MI'| | exact Her|
                                          exact Hm| exact Hrok| reflexivity| exact Hused| exact Hfrom| | exact Hfc].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
      apply Forall_forall. intros iv _. exact I.
    + exists (gz_bytes [] ++ rest). split; [rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes; lia|].
      apply pr_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU| exact WM| exact I].
      * rewrite pg_len_gz_bytes. eapply u8arr_transport; [exact Hu| exact MU| exact WM| exact I].
  - (* bytes copied: the NUL, buf *)
    apply pg_implM_gret.
    eapply evt_cut.
    { eapply ggx_to_nul with (A := A) (lo := lo)
        (P := fun m1 => u8arr psegs m1 Bf (gz_bytes (a :: acc')) /\ u8arr psegs m1 (Bf + zlen (a :: acc')) rest);
        first [exact FR | exact STK | exact (conj Hb Hu) | exact MI | (unfold zlen; cbn [length]; lia) | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 & [Hb1 Hu1] & MU1 & WM1 & MI1).
    pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    eapply (pg_nul_exit g st m1 (a :: acc') rest); [reflexivity| exact Hinv1| unfold zlen in *; cbn [length] in *; lia|
                                                  exact Hb1| exact Hrl| exact Hu1| exact Hused| exact Hfrom| exact Hfc].
Qed.

(** One round with bytes in out: memchr for the newline in [n = min(x.have, left)] bytes, memcpy of the [n'] bytes
    through it to the caller's buffer; on to memcpy's return with what holds there. *)
Lemma pg_chr_cpy : forall (P : machine_state -> Prop) (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (left : Z) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m g -> x_have (g_x g) <> 0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m (Bf + zlen acc) rest ->
  Forall (fun v => 0 <= v < 256) (b_data (g_out g)) ->
  (forall (m2 : mem) (nxt : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     pg_inv st m2 g -> (forall p, b_ptr (g_out g) = Some p -> nxt = addr p + x_next (g_x g)) ->
     0 < nxt -> nxt + Z.min (x_have (g_x g)) left < 2 ^ 63 -> 0 < pg_n' g left <= Z.min (x_have (g_x g)) left ->
     zlen (pg_w g left) = Z.min (x_have (g_x g)) left ->
     u8arr psegs m2 Bf (gz_bytes (acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left))) ->
     u8arr psegs m2 (Bf + zlen acc + pg_n' g left) (skipn (Z.to_nat (pg_n' g left)) rest) ->
     P (MS (mkR (wz PC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
                (wz A) (wz (Bf + zlen acc)) (wz (pg_r g left nxt)) (wz nxt) (wz (pg_n' g left)) (wz left) (wz (-1))
                (wz (Z.min (x_have (g_x g)) left)) (wz (pg_n' g left)) s11 t3 t4 t5 t6)
           F (wz PC_GGT_CPY) fc None m2 (seg_rom psegs))) ->
  evt psegs P
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (Bf + zlen acc)) x20 x21 x22 (wz left) (wz (-1)) (wz (x_have (g_x g))) x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_LOOP) fc None m (seg_rom psegs)).
Proof.
  intros P g st m acc rest left ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 F fc
         Elf Hlf Hinv Hh Hb Hrl Hu Hrange K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl). unfold ggt_frame in FR.
  destruct (pg_stk st m g Hinv) as [STK MI].
  pose proof (pg_sep st m g Hinv) as Hsep.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & Hhv & Hsize & Hwant & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  specialize (Hhv Hh).
  assert (HS : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; lia).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  pose proof Hmem as (_ & Hmout & _). pose proof (Hmout Hol) as Hob.
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [lia| exact Eout]. }
  pose proof Hsep as Hsep'. rewrite Forall_forall in Hsep'. pose proof (Hsep' _ Hpo) as Dpo. cbn [fst snd] in Dpo.
  pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
  pose proof (pg_sepA st m g Hinv) as DA.
  set (n0 := Z.min (x_have (g_x g)) left) in *.
  assert (Hn0 : 0 < n0 <= x_have (g_x g) /\ n0 <= left) by (unfold n0; lia).
  assert (Hwl : zlen (pg_w g left) = n0) by (unfold pg_w; fold n0; apply pr_lsub_len; lia).
  assert (Hwlen : length (gz_bytes (pg_w g left)) = Z.to_nat n0) by (unfold gz_bytes; rewrite length_map; unfold zlen in Hwl; lia).
  assert (Hsrc : bytes_at psegs m nxt (gz_bytes (pg_w g left))).
  { rewrite Enxt. unfold pg_w, lsub, gz_bytes. fold n0. rewrite <- firstn_map, <- skipn_map.
    apply pr_bytes_sub; [exact (proj1 Hob)| lia| lia|]. rewrite length_map. unfold zlen in Elo. lia. }
  assert (Hwr : Forall (fun v => 0 <= v < 256) (pg_w g left)) by (apply pg_forall_lsub; exact Hrange).
  (* the result of the search *)
  assert (Hrr : pg_r g left nxt = 0 \/ nxt <= pg_r g left nxt < nxt + n0).
  { unfold pg_r. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|] eqn:Eb; [right| left; reflexivity].
    destruct (find_byte_Some _ _ _ Eb) as (Hl & _). rewrite Hwlen in Hl. lia. }
  assert (Hn' : 0 < pg_n' g left <= n0).
  { unfold pg_n'. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|] eqn:Eb; [|fold n0; lia].
    destruct (find_byte_Some _ _ _ Eb) as (Hl & _). rewrite Hwlen in Hl. lia. }
  (* memchr(x.next, '\n', n) *)
  eapply evt_cut.
  { eapply ggl_to_memchr with (A := A) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
      (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (how := how)
      (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1) (str := Bf) (bp := Bf + zlen acc)
      (left := left) (len := len0) (seek := g_seek g);
      first [exact Hhead | lia]. }
  intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
  fold n0.
  unfold GG_MEMCHR.
  eapply evt_cut.
  { eapply memchr_z with (P := nxt) (c := 10) (n := Z.to_nat n0) (buf := gz_bytes (pg_w g left));
      [exact Hsrc| rewrite Hwlen; lia| lia| rewrite unsigned_lit by lia; reflexivity|
       rewrite unsigned_lit by lia; reflexivity| rewrite unsigned_lit by lia; lia| exact MI]. }
  intros ms2 (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m1 & -> & MU1 & WM1 & MI1 & Hsrc1).
  rewrite ret_pc_even by (unfold PC_GGT_CHR; lia).
  assert (Er : memchr_res nxt 10 (Z.of_nat (Z.to_nat n0)) (gz_bytes (pg_w g left)) = pg_r g left nxt).
  { unfold memchr_res, pg_r. rewrite Nat2Z.id. rewrite firstn_all2 by lia. reflexivity. }
  rewrite Er.
  (* memcpy(bp, x.next, n') *)
  eapply evt_cut.
  { eapply ggl_to_memcpy with (A := A) (str := Bf) (len := len0) (bp := Bf + zlen acc) (left := left) (n := n0)
      (nxt := nxt) (r := pg_r g left nxt); lia. }
  intros ms3 (y0 & y1 & y2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & ->).
  assert (En' : ggt_n' (pg_r g left nxt) nxt n0 = pg_n' g left) by (apply pg_n'_eq; lia).
  rewrite En'.
  pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1
                ltac:(unfold ggt_frame; eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| exact I])) as Hinv1.
  assert (Hu1 : u8arr psegs m1 (Bf + zlen acc) rest) by (eapply u8arr_transport; [exact Hu| exact MU1| exact WM1| exact I]).
  assert (Hb1 : u8arr psegs m1 Bf (gz_bytes acc)) by (eapply u8arr_transport; [exact Hb| exact MU1| exact WM1| exact I]).
  destruct (pr_u8arr_split m1 (Bf + zlen acc) rest (pg_n' g left) Hu1 ltac:(lia)) as [Hdst Hrest].
  assert (Hsrc2 : bytes_at psegs m1 nxt (gz_bytes (firstn (Z.to_nat (pg_n' g left)) (pg_w g left)))).
  { unfold gz_bytes. rewrite <- firstn_map. pose proof Hsrc1 as H. unfold gz_bytes in H.
    rewrite <- (firstn_skipn (Z.to_nat (pg_n' g left)) (map (Z_to_bv 8) (pg_w g left))) in H.
    apply bytes_at_app in H. exact (proj1 H). }
  assert (Hsl : length (gz_bytes (firstn (Z.to_nat (pg_n' g left)) (pg_w g left))) = Z.to_nat (pg_n' g left)).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in Hwl. lia. }
  unfold GG_MEMCPY.
  eapply evt_cut.
  { eapply memcpy_spec with (src := gz_bytes (firstn (Z.to_nat (pg_n' g left)) (pg_w g left)))
      (junk := firstn (Z.to_nat (pg_n' g left)) rest).
    - rewrite unsigned_lit by lia. exact Hsrc2.
    - rewrite unsigned_lit by lia. exact Hsl.
    - rewrite !unsigned_lit by lia. exact Hdst.
    - rewrite !unsigned_lit by lia. lia.
    - exact MI1. }
  intros ms4 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & Hc2 & _).
  rewrite ret_pc_even by (unfold PC_GGT_CPY; lia).
  rewrite !unsigned_lit in MU2, Hc2 by lia.
  destruct (pg_cpy_env st m1 m2 g (Bf + zlen acc) (pg_n' g left) Hinv1 MU2 WM2 MI2 ltac:(lia) ltac:(lia)) as [Henv2 Hfr2].
  apply evt_done. apply K.
  - refine (conj Henv2 (conj Hfr2 (conj _ (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
    + unfold ggt_frame. eapply rw_cells_transport; [eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| exact I]|
                                           exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| eapply pa_gzf_away; [exact zrd_frame| exact zri_frame|
                           exact Hgf0| exact Eain| exact MU1| exact WM1| apply Forall_forall; intros iv _; exact I]|
                           exact Eain| exact MU2| exact WM2|].
      apply Forall_forall. intros [x y] Hxy. pose proof (Hsep' _ Hxy) as D. cbn [fst snd] in D |- *.
      cbn [disjoint_from]. split; [lia| exact I].
  - intros p Ep. rewrite Eout in Ep. injection Ep as <-. rewrite Enxt, Eoutp. reflexivity.
  - rewrite Enxt, Eoutp. lia.
  - rewrite Enxt, Eoutp. lia.
  - exact Hn'.
  - exact Hwl.
  - rewrite pg_gz_bytes_app. apply pr_u8arr_app.
    + eapply u8arr_transport; [exact Hb1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
      rewrite pg_len_gz_bytes. lia.
    + rewrite pg_len_gz_bytes. exact (u8arr_of_rw_cells psegs m2 _ _ _ Hc2).
  - eapply u8arr_transport; [exact Hrest| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.


(** gz_fetch keeps the caller's buffer: its arrays stay. *)
Lemma pg_rd_arr_keep : forall (m m' : mem), (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x) ->
  rd_arr psegs m Bf len0 -> rd_arr psegs m' Bf len0.
Proof.
  intros m m' E [bs [Hl Hbs]]. exists bs. split; [exact Hl|]. apply (pg_u8arr_agree m m'); [exact Hbs|].
  intros x Hx. apply E. lia.
Qed.

Lemma pg_arr_keep : forall (m m' : mem) acc rest, (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x) ->
  zlen acc <= len0 -> Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr psegs m Bf (gz_bytes acc) -> u8arr psegs m (Bf + zlen acc) rest ->
  u8arr psegs m' Bf (gz_bytes acc) /\ u8arr psegs m' (Bf + zlen acc) rest.
Proof.
  intros m m' acc rest E Hz Hl H1 H2. assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia). split.
  - apply (pg_u8arr_agree m m'); [exact H1|]. intros x Hx. apply E. rewrite pg_len_gz_bytes in Hx. lia.
  - apply (pg_u8arr_agree m m'); [exact H2|]. intros x Hx. apply E. lia.
Qed.

(** A head write keeps the caller's buffer. *)
Lemma pg_arr_head : forall st m m' g a bs, pg_inv st m g -> munch [(A, A + 136)] m m' -> wmono psegs m m' ->
  Bf <= a -> a + Z.of_nat (length bs) <= Bf + len0 -> u8arr psegs m a bs -> u8arr psegs m' a bs.
Proof.
  intros st m m' g a bs Hinv MU WM H1 H2 U. pose proof (pg_sepA st m g Hinv) as D.
  eapply u8arr_transport; [exact U| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
  unfold GZ_STATE_SIZE in D. lia.
Qed.

(** The head cells of a handle with bytes in out, and the invariant after a step over [k] of them. *)
Lemma pg_head : forall st m g, pg_inv st m g -> x_have (g_x g) <> 0 ->
  exists nxt inp outp start skip how eof past rst pad0 pad1 po,
    b_ptr (g_out g) = Some po /\ nxt = addr po + x_next (g_x g) /\ 0 < addr po /\ addr po + 2 * g_size g < 2 ^ 63
    /\ 0 <= x_next (g_x g) /\ x_next (g_x g) + x_have (g_x g) = 2 * g_size g
    /\ zlen (b_data (g_out g)) = 2 * g_size g
    /\ rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                             (g_size g) (g_want g) inp outp (g_direct g) how start eof past (g_level g) (g_strategy g)
                             rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1)
    /\ forall m' k, munch [(A, A + 136)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
         ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ->
         rw_cells psegs m' A (gz_head (x_have (g_x g) - k) (nxt + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g)
                                (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start eof past
                                (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
         0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> pg_inv st m' (pg_upd g k).
Proof.
  intros st m g Hinv Hh.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & Hhv & Hsize & Hwant & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  specialize (Hhv Hh).
  assert (HS : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; lia).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [lia| exact Eout]. }
  pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
  exists nxt, inp, outp, start, skip, how, eof, past, rst, pad0, pad1, po.
  split; [exact Eout|]. split; [rewrite Enxt, Eoutp; reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact Hhv|]. split; [exact Elo|]. split; [exact Hhead|].
  intros m' k MU WM MI FR' GH' Hk Hp.
  assert (Hgf' : gzh st m' A (Some (pg_upd g k))).
  { eapply (pg_rel_hd st m m' g (pg_upd g k) A nxt (nxt + k) inp outp start skip skip ni no ti to how eof past past rst
              ao pad0 pad1 p1 p2);
      [exact Hfile| | exact HA'| exact HA63| exact Eain| exact Hzs| exact Hfields| exact Hmem| exact Hz| exact Hdisj|
       exact Hrng| exact MU| exact WM| exact GH'| | exact Eain| reflexivity| reflexivity| reflexivity| reflexivity|
       reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
    - apply pg_upd_ok; [exact Hgok| exact Her| exact Hm| exact Hk| exact Hp].
    - apply pg_upd_fields; [exact Hfields| exact Hm| exact Hk]. }
  exact (pg_inv_head st m m' g (pg_upd g k) Hinv MU WM MI FR' Hgf' (pg_upd_er g k Her Hm Hk) Hm
           (pg_rd_same g (pg_upd g k) st Hrok eq_refl eq_refl) eq_refl).
Qed.

(** memcpy returned (0x1fd90) with the newline found or [left] bytes copied: the state updated, the exit. *)
Lemma pg_cpy_exit : forall (g : G) (st : St) (m2 : mem) (acc : list Z) (rest : list byte) (left nxt r : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m2 g -> g_seek g = 0 -> x_have (g_x g) <> 0 ->
  (forall p, b_ptr (g_out g) = Some p -> nxt = addr p + x_next (g_x g)) ->
  0 < nxt -> nxt + Z.min (x_have (g_x g)) left < 2 ^ 63 -> 0 < pg_n' g left <= Z.min (x_have (g_x g)) left ->
  zlen (pg_w g left) = Z.min (x_have (g_x g)) left ->
  (0 < r < 2 ^ 63 \/ (r = 0 /\ pg_n' g left = left)) ->
  u8arr psegs m2 Bf (gz_bytes (acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left))) ->
  Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr psegs m2 (Bf + zlen acc + pg_n' g left) (skipn (Z.to_nat (pg_n' g left)) rest) ->
  x_pos (g_x g) + left <= gz_used g0 + len0 - 1 -> pg_from g -> frm0 fc ->
  implM psegs (pg_kl (pg_upd g (pg_n' g left), acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left), false)) st Q
    (MS (mkR (wz PC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (Bf + zlen acc)) (wz r) (wz nxt) (wz (pg_n' g left)) (wz left) (wz (-1))
             (wz (Z.min (x_have (g_x g)) left)) (wz (pg_n' g left)) s11 t3 t4 t5 t6)
        F (wz PC_GGT_CPY) fc None m2 (seg_rom psegs)).
Proof.
  intros g st m2 acc rest left nxt r t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
         Elf Hlf Hinv Es0 Hh Enx Hnx0 Hnx1 Hn' Hwl Hr Hb Hrl Hu Hpos Hfrom Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m2 g Hinv) as [STK MI].
  destruct (pg_head st m2 g Hinv Hh) as (nxt2 & inp & outp & start & skip & how & eof & past & rst & pad0 & pad1 & po &
                                         Eout & Enxt & Hpo0 & Hpo1 & Hx0 & Hhv & Elo & Hhead & Hupd).
  assert (Enx2 : nxt2 = nxt) by (rewrite (Enx po Eout); exact Enxt). clear Enxt.
  subst nxt2.
  destruct Hgf as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _]. pose proof Hgok as (Ok1 & Ok2 & Ok3 & _).
  unfold POS_MAX in *.
  set (n' := pg_n' g left) in *.
  eapply implM_evt.
  { eapply ggl_out with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
      (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (how := how)
      (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact Hhead | exact MI | exact Hr | lia]. }
  intros ms3 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
              w3 & w4 & w5 & w6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
  pose proof (Hupd m3 n' MU3 WM3 MI3 FR3 GH3 ltac:(lia) ltac:(lia)) as Hinv3.
  assert (Elen : zlen (firstn (Z.to_nat n') (pg_w g left)) = n') by (apply pg_zlen_firstn; lia).
  assert (Eacc : zlen (acc ++ firstn (Z.to_nat n') (pg_w g left)) = zlen acc + n')
    by (rewrite pg_zlen_app, Elen; reflexivity).
  eapply (pg_exit_bytes (pg_upd g n') st m3 (acc ++ firstn (Z.to_nat n') (pg_w g left)) (skipn (Z.to_nat n') rest)).
  - rewrite Eacc. lia.
  - exact Hinv3.
  - rewrite Eacc. lia.
  - lia.
  - eapply (pg_arr_head st m2 m3 g); [exact Hinv| exact MU3| exact WM3| lia| rewrite pg_len_gz_bytes, Eacc; lia|
                                      exact Hb].
  - rewrite length_skipn, Eacc. lia.
  - eapply (pg_arr_head st m2 m3 g); [exact Hinv| exact MU3| exact WM3| lia| rewrite length_skipn; lia| exact Hu].
  - rewrite (pg_used0 (pg_upd g n') Es0). cbn [pg_upd set_pos set_x g_x x_pos]. lia.
  - split; [exact (proj1 Hfrom)| cbn [pg_upd set_pos set_x g_x x_pos]; pose proof (proj2 Hfrom); lia].
  - exact Hfc.
Qed.

(** memcpy returned (0x1fd90) with no newline found and room left: the state updated, the copy loop again. *)
Lemma pg_cpy_more : forall (P : machine_state -> Prop) (g : G) (st : St) (m2 : mem) (acc : list Z) (left nxt : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  left = len0 - 1 - zlen acc -> pg_inv st m2 g -> x_have (g_x g) <> 0 ->
  (forall p, b_ptr (g_out g) = Some p -> nxt = addr p + x_next (g_x g)) ->
  0 < nxt -> nxt + Z.min (x_have (g_x g)) left < 2 ^ 63 -> 0 < pg_n' g left < left ->
  pg_n' g left <= x_have (g_x g) -> x_pos (g_x g) + left <= gz_used g0 + len0 - 1 ->
  (forall (m3 : mem) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 : word),
     pg_inv st m3 (pg_upd g (pg_n' g left)) -> munch [(A, A + 136)] m2 m3 -> wmono psegs m2 m3 ->
     P (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
               (wz A) (wz (Bf + zlen acc + pg_n' g left)) x20 x21 x22 (wz (left - pg_n' g left)) (wz (-1))
               (wz (x_have (g_x g) - pg_n' g left)) x26 s11 t3 t4 t5 t6)
          F (wz PC_GGT_LOOP) fc None m3 (seg_rom psegs))) ->
  evt psegs P
    (MS (mkR (wz PC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (Bf + zlen acc)) (wz 0) (wz nxt) (wz (pg_n' g left)) (wz left) (wz (-1))
             (wz (Z.min (x_have (g_x g)) left)) (wz (pg_n' g left)) s11 t3 t4 t5 t6)
        F (wz PC_GGT_CPY) fc None m2 (seg_rom psegs)).
Proof.
  intros P g st m2 acc left nxt t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Elf Hinv Hh Enx Hnx0 Hnx1 Hn'1 Hn'2
         Hpos K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m2 g Hinv) as [STK MI].
  destruct (pg_head st m2 g Hinv Hh) as (nxt2 & inp & outp & start & skip & how & eof & past & rst & pad0 & pad1 & po &
                                         Eout & Enxt & Hpo0 & Hpo1 & Hx0 & Hhv & Elo & Hhead & Hupd).
  assert (Enx2 : nxt2 = nxt) by (rewrite (Enx po Eout); exact Enxt). clear Enxt.
  subst nxt2.
  destruct Hgf as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _]. pose proof Hgok as (Ok1 & Ok2 & Ok3 & _).
  unfold POS_MAX in *.
  eapply evt_cut.
  { eapply ggl_more with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
      (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (how := how)
      (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
  intros ms3 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y26 & w3 & w4 & w5 & w6 &
              m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
  apply evt_done. apply K; [exact (Hupd m3 (pg_n' g left) MU3 WM3 MI3 FR3 GH3 ltac:(lia) ltac:(lia))| exact MU3|
                            exact WM3].
Qed.

(** The copy loop (0x1fd2c): [acc] read into the caller's buffer, [left] bytes of room. *)
Lemma pg_main : forall n (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (bp left : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  bp = Bf + zlen acc -> left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m g -> g_seek g = 0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m bp rest ->
  x_pos (g_x g) + left <= gz_used g0 + len0 - 1 -> pg_from g -> frm0 fc ->
  implM psegs (gzgets_loop gops gfuel n g left acc) st (fun r s' ms' => implM psegs (pg_kl r) s' Q ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz (x_have (g_x g))) x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros g st m acc rest bp left ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6
    F fc Ebp Elf Hlf Hinv Es0 Hb Hrl Hu Hpos Hfrom Hfc.
  { cbn [gzgets_loop]. apply pg_implM_gunr. }
  subst bp.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbytes & _).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Eh0].
  - (* out empty: gz_fetch *)
    apply pg_loop_fetch; [exact Eh0|].
    rewrite Eh0.
    eapply implM_evt; [eapply ggl_to_fetch with (A := A)|].
    intros ms1 (c1 & ->).
    pose proof (FETCHC g A Eh0) as FC. unfold gz_contract, call_contract in FC.
    eapply implM_mono.
    { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
      eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf eq_refl) (conj Hm (conj Her Hrok)))|
                  rewrite pg_sp'; lia| exact pg_sp_mod| exact Hfc]. }
    intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
    destruct Hres as [(Ec0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]].
    cbn [fst snd] in Ec0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1.
    rewrite ret_pc_even by (unfold PC_GGT_MFETCH; lia).
    destruct (pg_fetch_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf2 Her1 Hm1 Hrok1) as [Hinv2 Hkeep].
    destruct (pg_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
    destruct (pg_arr_keep m m2 acc rest Hkeep ltac:(lia) Hrl Hb Hu) as [Hb2 Hu2].
    destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
    assert (Hfrom1 : pg_from g1)
      by (split; [rewrite (same_pos_fd g g1 Hpos1); exact (proj1 Hfrom)| rewrite (proj1 Hpos1); exact (proj2 Hfrom)]).
    assert (Eused1 : gz_used g1 = x_pos (g_x g)) by (rewrite (same_pos_used g g1 Hpos1); exact (pg_used0 g Es0)).
    assert (Hhv1 : x_have (g_x g1) = 0) by (rewrite (same_pos_have g g1 Hpos1); exact Eh0).
    subst e0. rewrite (pa_gzw_wz r1). cbv beta. cbn [fst snd].
    rewrite Hhv1.
    pose proof Hgf2 as Hgf2'. destruct Hgf2' as [[Hfile1 Hrel1] Hok1].
    destruct (Hok1 g1 eq_refl) as [Hgok1 [HA1 HA1']].
    destruct Hrel1 as (nx1 & ip1 & op1 & sa1 & sk1 & ni1 & no1 & ti1 & to1 & hw1 & eo1 & pa1 & rs1 & ao1 & q0 & q1 &
                       z1 & z2 & Hh1 & Hzs1 & Hf1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
    rewrite Hhv1 in Hh1.
    destruct Hr as [Er|Er]; subst r1.
    + (* 0: the end of the file, past = 1 *)
      replace ((0 =? -1) && (0 =? 0)) with false by reflexivity. replace (0 =? 0) with true by reflexivity.
      cbv iota. cbv beta.
      assert (Hgf3 : forall m3, munch [(A, A + 136)] m2 m3 -> wmono psegs m2 m3 ->
                rw_cells psegs m3 A (gz_head 0 nx1 (x_pos (g_x g1)) (g_mode g1) (g_fd g1)
                                       (addr (fst (g_path g1))) (g_size g1) (g_want g1) ip1 op1 (g_direct g1) hw1 sa1
                                       eo1 1 (g_level g1) (g_strategy g1) rs1 sk1 (g_seek g1) (g_err g1)
                                       (msg_addr addr g1) (pad0_14 g1 q0) q1) ->
                gzh st2 m3 A (Some (set_past 1 g1))).
      { intros m3 MU3 WM3 GH3.
        eapply (pg_rel_hd st2 m2 m3 g1 (set_past 1 g1) A nx1 nx1 ip1 op1 sa1 sk1 sk1 ni1 no1 ti1 to1 hw1 eo1 pa1 1 rs1
                  ao1 q0 q1 z1 z2);
          [exact Hfile1| exact (pg_past_ok g1 Hgok1)| exact HA1| exact HA1'| exact Eain1| exact Hzs1| exact Hf1|
           exact Hmem1| exact Hz1| exact Hdisj1| exact Hrng1| exact MU3| exact WM3| |
           exact (pg_past_fields g1 _ _ _ _ _ _ _ _ _ _ _ _ Hf1 Hm1)| exact Eain1| reflexivity| reflexivity|
           reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
        change (x_have (g_x (set_past 1 g1))) with (x_have (g_x g1)). rewrite Hhv1. exact GH3. }
      destruct acc as [|a acc'].
      * (* nothing copied: NULL *)
        unfold pg_kl. cbv beta iota.
        replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia).
        eapply evt_mono.
        { eapply ggl_past_null with (A := A) (lo := lo) (mode := g_mode g1) (fd := g_fd g1)
            (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip1) (outp := op1)
            (direct := g_direct g1) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g1)
            (strategy := g_strategy g1) (reset := rs1) (skip := sk1) (seek := g_seek g1) (err := g_err g1)
            (msg := msg_addr addr g1) (pad0 := pad0_14 g1 q0) (pad1 := q1);
            first [exact FR2 | exact STK2 | exact Hh1 | exact MI2 | lia]. }
        intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 &
                    STK3 & GH3).
        apply pg_implM_gret. apply evt_done.
        eapply (pg_exit_none st2 m2 m3 g1 (set_past 1 g1) [(A, A + 136)]);
          [exact Hinv2| exact MU3| | exact WM3| exact MI3| exact (Hgf3 m3 MU3 WM3 GH3)| exact (pg_past_er g1 Her1)|
           exact Hm1| exact (pg_rd_same g1 (set_past 1 g1) st2 Hrok1 eq_refl eq_refl)| reflexivity| | exact Hfrom1| |
           exact Hfc2].
        -- intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
           split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
        -- change (gz_used (set_past 1 g1)) with (gz_used g1). rewrite Eused1. lia.
        -- exists (gz_bytes [] ++ rest). split; [rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes; lia|].
           apply pr_u8arr_app.
           ++ eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| rewrite pg_len_gz_bytes; lia|
                                                exact Hb2].
           ++ rewrite pg_len_gz_bytes. eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| lia|
                                                                         exact Hu2].
      * (* bytes copied: past = 1, the NUL, buf *)
        unfold pg_kl. cbv beta iota.
        assert (Hp0 : 0 < zlen (a :: acc')) by (unfold zlen; cbn [length]; lia).
        eapply evt_cut.
        { eapply ggl_past_mark with (A := A) (lo := lo) (mode := g_mode g1) (fd := g_fd g1)
            (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip1) (outp := op1)
            (direct := g_direct g1) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g1)
            (strategy := g_strategy g1) (reset := rs1) (skip := sk1) (seek := g_seek g1) (err := g_err g1)
            (msg := msg_addr addr g1) (pad0 := pad0_14 g1 q0) (pad1 := q1);
            first [exact FR2 | exact STK2 | exact Hh1 | exact MI2 | lia]. }
        intros ms3 (r0 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                    w3 & w4 & w5 & w6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
        pose proof (pg_inv_head st2 m2 m3 g1 (set_past 1 g1) Hinv2 MU3 WM3 MI3 FR3 (Hgf3 m3 MU3 WM3 GH3)
                      (pg_past_er g1 Her1) Hm1 (pg_rd_same g1 (set_past 1 g1) st2 Hrok1 eq_refl eq_refl) eq_refl)
          as Hinv3.
        apply evt_done. apply pg_implM_gret.
        eapply (pg_nul_exit (set_past 1 g1) st2 m3 (a :: acc') rest);
          [reflexivity| exact Hinv3| lia| | exact Hrl| | | exact Hfrom1| exact Hfc2].
        -- eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| rewrite pg_len_gz_bytes; lia|
                                             exact Hb2].
        -- eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| lia| exact Hu2].
        -- change (gz_used (set_past 1 g1)) with (gz_used g1). rewrite Eused1. lia.
    + (* -1 with out empty (1.4): the exit with what was copied *)
      replace ((-1 =? -1) && (0 =? 0)) with true by reflexivity. cbv iota. cbv beta.
      eapply evt_cut.
      { eapply ggl_fetch_m1 with (A := A) (mode := g_mode g1) (fd := g_fd g1)
          (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip1) (outp := op1)
          (direct := g_direct g1) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g1)
          (strategy := g_strategy g1) (reset := rs1) (skip := sk1) (seek := g_seek g1) (err := g_err g1)
          (msg := msg_addr addr g1) (pad0 := pad0_14 g1 q0) (pad1 := q1)
          (P := fun m3 => u8arr psegs m3 Bf (gz_bytes acc) /\ u8arr psegs m3 (Bf + zlen acc) rest);
          first [exact FR2 | exact STK2 | exact Hh1 | exact (conj Hb2 Hu2) | exact MI2]. }
      intros ms3 (r0 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                  w3 & w4 & w5 & w6 & m3 & -> & FR3 & STK3 & [Hb3 Hu3] & MU3 & WM3 & MI3).
      pose proof (pg_inv_same st2 m2 m3 g1 Hinv2 MU3 WM3 MI3 FR3) as Hinv3.
      apply evt_done.
      eapply (pg_exit_bytes g1 st2 m3 acc rest); [reflexivity| exact Hinv3| lia| lia| exact Hb3| exact Hrl| exact Hu3|
                                                 rewrite Eused1; lia| exact Hfrom1| exact Hfc2].
  - (* bytes in out *)
    apply pg_loop_have; [exact Eh0|].
    assert (Hwr : Forall (fun v => 0 <= v < 256) (pg_w g left)) by (apply pg_forall_lsub; exact Hbytes).
    destruct (pg_find_cases g left Hwr) as [(i & Eb & Hi & Ef & En')|(Eb & Ef & En')].
    + (* the newline found: the bytes through it, the exit *)
      rewrite (pg_body_found n g left acc i _ Ef).
      change (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)) with (pg_w g left).
      rewrite <- En'.
      apply pg_implM_gret. cbv beta.
      eapply pg_chr_cpy; [exact Elf| exact Hlf| exact Hinv| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hbytes|].
      intros m2 nxt v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 Enx Hnx0 Hnx1 Hn' Hwl Hb2 Hu2. cbv beta.
      eapply pg_cpy_exit; [exact Elf| exact Hlf| exact Hinv2| exact Es0| exact Eh0| exact Enx| exact Hnx0| exact Hnx1|
                           exact Hn'| exact Hwl| | exact Hb2| exact Hrl| exact Hu2| exact Hpos| exact Hfrom| exact Hfc].
      left. unfold pg_r. rewrite Eb. cbv beta iota. lia.
    + (* no newline *)
      rewrite (pg_body_nf n g left acc Ef).
      change (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)) with (pg_w g left).
      rewrite <- En'.
      assert (Er0 : forall nxt, pg_r g left nxt = 0) by (intros nxt; unfold pg_r; rewrite Eb; reflexivity).
      destruct (Z.eq_dec (left - pg_n' g left) 0) as [El0|El0].
      * (* left bytes copied: the exit *)
        rewrite El0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
        apply pg_implM_gret. cbv beta.
        eapply pg_chr_cpy; [exact Elf| exact Hlf| exact Hinv| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hbytes|].
        intros m2 nxt v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 Enx Hnx0 Hnx1 Hn' Hwl Hb2 Hu2. cbv beta.
        eapply pg_cpy_exit; [exact Elf| exact Hlf| exact Hinv2| exact Es0| exact Eh0| exact Enx| exact Hnx0| exact Hnx1|
                             exact Hn'| exact Hwl| | exact Hb2| exact Hrl| exact Hu2| exact Hpos| exact Hfrom| exact Hfc].
        right. split; [apply Er0| lia].
      * (* room left: the copy loop again *)
        replace (negb (left - pg_n' g left =? 0)) with true
          by (rewrite (proj2 (Z.eqb_neq _ _) El0); reflexivity).
        cbv iota.
        apply pg_implM_of_evt.
        eapply pg_chr_cpy; [exact Elf| exact Hlf| exact Hinv| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hbytes|].
        intros m2 nxt v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 Enx Hnx0 Hnx1 Hn' Hwl Hb2 Hu2. cbv beta.
        rewrite (Er0 nxt).
        apply pg_implM_of_evt.
        assert (Elen : zlen (firstn (Z.to_nat (pg_n' g left)) (pg_w g left)) = pg_n' g left)
          by (apply pg_zlen_firstn; lia).
        eapply pg_cpy_more; [exact Elf| exact Hinv2| exact Eh0| exact Enx| exact Hnx0| exact Hnx1| lia| lia| exact Hpos|].
        intros m3 r0 w0 w1 w2 b0 b1 b2 b3 b4 b5 b6 b7 y20 y21 y22 y26 w3 w4 w5 w6 Hinv3 MU3 WM3. cbv beta.
        eapply (IH (pg_upd g (pg_n' g left)) st m3 (acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left))
                   (skipn (Z.to_nat (pg_n' g left)) rest));
          [| | lia| exact Hinv3| exact Es0| | | | | | exact Hfc].
        -- rewrite pg_zlen_app, Elen. lia.
        -- rewrite pg_zlen_app, Elen. lia.
        -- eapply (pg_arr_head st m2 m3 g); [exact Hinv2| exact MU3| exact WM3| lia|
                                            rewrite pg_len_gz_bytes, pg_zlen_app, Elen; lia| exact Hb2].
        -- rewrite length_skipn, pg_zlen_app, Elen. lia.
        -- eapply (pg_arr_head st m2 m3 g); [exact Hinv2| exact MU3| exact WM3| lia| rewrite length_skipn; lia|
                                            exact Hu2].
        -- cbn [pg_upd set_pos set_x g_x x_pos]. lia.
        -- split; [exact (proj1 Hfrom)| cbn [pg_upd set_pos set_x g_x x_pos]; pose proof (proj2 Hfrom); lia].
Qed.

(** After the skip (0x20400): 1.4: the empty string for len = 1, else the copy loop with left = len - 1. *)
Lemma pg_after_skip : forall (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> g_seek g = 0 -> x_pos (g_x g) <= gz_used g0 -> rd_arr psegs m Bf len0 -> pg_from g -> frm0 fc ->
  implM psegs (pg_ks len0 (g, 0)) st Q
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_MAIN) fc None m (seg_rom psegs)).
Proof.
  intros g st m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 F fc
    Hinv Es0 Hp0 [bs [Hbl Hbs]] Hfrom Hfc.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  unfold pg_ks. replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (Z.eq_dec len0 1) as [E1|E1].
  - (* len = 1: the empty string *)
    replace (len0 - 1 =? 0) with true by (rewrite E1; reflexivity). cbv iota. apply pg_implM_gret.
    replace (wz len0) with (wz 1) by (rewrite E1; reflexivity).
    eapply evt_cut.
    { eapply ggm_left0 with (A := A) (lo := lo) (P := fun m1 => u8arr psegs m1 Bf bs);
        first [exact FR | exact STK | exact Hbs | exact MI]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                w3 & w4 & w5 & w6 & m1 & -> & FR1 & STK1 & Hbs1 & MU1 & WM1 & MI1).
    pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    replace (wz 1) with (wz len0) by (rewrite E1; reflexivity).
    eapply (pg_nul_exit g st m1 [] bs Bf); [unfold zlen; cbn; lia| exact Hinv1| unfold zlen; cbn; lia| |
                                           unfold zlen; cbn; lia| | | exact Hfrom| exact Hfc].
    + change (gz_bytes []) with (@nil byte). apply pg_u8arr_nil. lia.
    + replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia). exact Hbs1.
    + rewrite (pg_used0 g Es0). lia.
  - (* the copy loop *)
    replace (len0 - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
    apply pg_implM_gbind'.
    pose proof Hgf as Hgf0. destruct Hgf0 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok _].
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & _).
    pose proof Hgok as (Ok1 & _).
    eapply implM_evt.
    { eapply ggm_start with (A := A) (lo := lo) (buf := Bf) (len := len0);
        first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y26 & w3 & w4 & w5 & w6 &
                m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    eapply (pg_main gfuel g st m1 [] bs Bf (len0 - 1)); [| | lia| exact Hinv1| exact Es0| | | | | exact Hfrom| exact Hfc].
    + unfold zlen; cbn; lia.
    + unfold zlen; cbn; lia.
    + change (gz_bytes []) with (@nil byte). apply pg_u8arr_nil. lia.
    + unfold zlen; cbn; lia.
    + eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1| exact I].
    + lia.
Qed.

(** The handle's cells and relation inside the invariant (GzR/PRead's [pr_rel]). *)
Lemma pg_rel : forall st m g, pg_inv st m g ->
  exists nxt inp outp skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                          (pad0_14 g pad0) pad1)
    /\ rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem psegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ A + GZ_STATE_SIZE < 2 ^ 63 /\ s_ain (g_strm g) = 0 /\ skip = g_skip g.
Proof.
  intros st m g (_ & _ & _ & Hgz & Her & Hm & _).
  destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Hsk & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  rewrite Eain in Hzs.
  exists nxt, inp, outp, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H1|]. split; [exact Eain| exact Hsk].
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input inside the skip, returning to [R]
    inside gzgets' frame: the handle [pd_ge g 0 e mg], the caller's buffer untouched (GzR/PRead's [pr_err]). *)
Lemma pg_err : forall (R : Z) (g : G) (st : St) (m : mem)
    (s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  pg_inv st m g -> g_how g = GZIP -> g_eof g = 1 -> x_have (g_x g) = 0 -> frm0 fc -> 0 <= R < 2 ^ 64 -> R mod 2 = 0 ->
  (forall (h e : Z) (mg : option (ptr * list Z)) (st1 : St) (m1 : mem)
          (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32),
     pg_inv st1 m1 (pd_ge g h e mg) -> frm0 fc1 -> h = 0 -> (e = Z_BUF_ERROR \/ e = Z_MEM_ERROR) ->
     (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x) ->
     K (pd_ge g h e mg) st1
       (MS (mkR (wz R) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz R) fc1 None m1 (seg_rom psegs))) ->
  implM psegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz R) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0v s1v (wz A) (wz (-5)) (wz GDC_MSG_EOF)
             a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GZ_ERROR_FN) fc None m
        (seg_rom psegs)).
Proof.
  laws. intros R g st m s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Heof1 Hhv0 Hfc HR64 HR KK.
  pose proof INV as (Henv & Hfr & FR & Hgz & Her & Hm & Hrok & Hcl). unfold ggt_frame in FR.
  destruct (pg_stk st m g INV) as [STK MI].
  pose proof pg_sp' as Hspi. pose proof pg_sp_mod as Hsp96.
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf & Hag).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) by (intros N; contradiction).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof (pd_own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (pd_own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr psegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  pose proof (ERR g Z_BUF_ERROR (Some msg_unexpected_eof) GDC_MSG_EOF (pd_own_err dblocks iblocks g) nxt inp outp start
                skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Hplen Hpin HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
  assert (Henv' : env c st m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ pd_own_err dblocks iblocks g)
                    (wz (bv_unsigned sp + -96)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  destruct (pd_lit_eof m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite Hspi; lia | exact Hsp96 | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead.
    - exact Hpath.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite (ret_pc_even R HR64 HR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  change (set_msg mg (set_err e' (set_have h g))) with (pd_ge g h e' mg) in *.
  assert (Eh0 : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Hhv0]).
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                   :: fp_of addr (pd_own_err dblocks iblocks g)))
    by (left; rewrite Hfile; reflexivity).
  assert (KPe : keeps psegs (pd_kept addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr psegs m' outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree psegs m m' _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells psegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply pa_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  pose proof (Lmono c st s' m m' sp (wz (bv_unsigned sp + -96)) [] [] Hfr2 ltac:(rewrite Hspi; lia) (fun x H => H))
    as Fr0.
  assert (T2 : pg_inv s' m' (pd_ge g h e' mg)).
  { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hm (conj _ _))))))).
    - eapply Lperm; [exact (pd_ge_perm dblocks iblocks g h e' mg Hsz)| exact Henv2].
    - eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact I]].
    - unfold ggt_frame. apply (pa_rw_cells_eq psegs m m' _ _ FR). intros x Hx.
      eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    - split.
      + split; [exact Hfile|]. rewrite Hfile.
        refine (pd_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_keeps zri_keeps m m' g h e' mg nxt
                  inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj Hrng ZP2 Hm
                  Hsz Hsrc KPe U2 Hhead2 _).
        intros p bs Em. exact (Hmsg2 p bs Em).
      + intros g1 E. injection E as <-. split; [| split; assumption].
        apply pd_ge_ok; [exact Hgok| exact Hh'|]. destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia.
    - intros g1 E Hm1. injection E as <-.
      exact (pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehow) Hh' Hmok2 Hm1).
    - intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)).
    - exact (pg_client_frame c st s' m m' sp [] Bf len0 Fr0 Hcl). }
  eapply KK; [exact T2| exact Hfc'| exact Eh0| exact He'|].
  intros x Hx. exact (pg_client_keep c st s' m m' sp [] Bf len0 x Fr0 Hcl Hx I).
Qed.

(** At [PC_GGT_SPAST] with out empty: past = 1, skip = 0 ([ps_end]), then the empty string (len = 1) or the copy
    loop. *)
Lemma pg_spast : forall (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> x_have (g_x g) = 0 -> rd_arr psegs m Bf len0 -> x_pos (g_x g) <= gz_used g0 -> pg_from g ->
  frm0 fc ->
  implM psegs (pg_ks len0 (ps_end g, 0)) st Q
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SPAST) fc None m (seg_rom psegs)).
Proof.
  intros g st m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 F fc
    Hinv Hh0 [bs [Hbl Hbs]] Hp0 Hfrom Hfc.
  pose proof (pg_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Eain & Esk).
  subst skip.
  assert (Es0 : g_seek (ps_end g) = 0) by reflexivity.
  assert (Hpe : x_pos (g_x (ps_end g)) = x_pos (g_x g)) by reflexivity.
  (* the head after past = 1, skip = 0: the handle [ps_end g] *)
  assert (Hgf2 : forall m2, munch [(A, A + 136)] m m2 -> wmono psegs m m2 ->
            rw_cells psegs m2 A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                                   (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) 1
                                   (g_level g) (g_strategy g) rst 0 (g_seek g) (g_err g) (msg_addr addr g)
                                   (pad0_14 g pad0) pad1) ->
            gzh st m2 A (Some (ps_end g))).
  { intros m2 MU2 WM2 GH2.
    eapply (pg_rel_hd st m m2 g (ps_end g) A nxt nxt inp outp (g_start g) (g_skip g) 0 ni no ti to (g_how g) (g_eof g)
              (g_past g) 1 rst ao pad0 pad1 p1 p2);
      [exact Hfile| exact (ps_end_ok g Hgok)| exact HA0| exact HA63| exact Eain| rewrite Eain; exact Hzs| exact Hfields|
       exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact MU2| exact WM2| |
       exact (ps_end_fields addr g inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao
                Hfields Hm)|
       exact Eain| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
       reflexivity| reflexivity].
    exact GH2. }
  unfold pg_ks. replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (Z.eq_dec len0 1) as [E1|E1].
  - (* len = 1: the empty string *)
    replace (len0 - 1 =? 0) with true by (rewrite E1; reflexivity). cbv iota. apply pg_implM_gret.
    replace (wz len0) with (wz 1) by (rewrite E1; reflexivity).
    eapply evt_cut.
    { eapply ggs_past_nul with (A := A) (lo := lo); first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                w3 & w4 & w5 & w6 & m1 & -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    pose proof (pg_inv_head st m m1 g (ps_end g) Hinv MU1 WM1 MI1 FR1 (Hgf2 m1 MU1 WM1 GH1) (ps_end_er g Her) Hm
                  (pg_rd_same g (ps_end g) st Hrok eq_refl eq_refl) eq_refl) as Hinv1.
    replace (wz 1) with (wz len0) by (rewrite E1; reflexivity).
    eapply (pg_nul_exit (ps_end g) st m1 [] bs Bf); [unfold zlen; cbn; lia| exact Hinv1| unfold zlen; cbn; lia| |
                                                    unfold zlen; cbn; lia| | | | exact Hfc].
    + change (gz_bytes []) with (@nil byte). apply pg_u8arr_nil. lia.
    + replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia).
      eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
      unfold GZ_STATE_SIZE in DA. lia.
    + rewrite (pg_used0 (ps_end g) Es0), Hpe. lia.
    + split; [exact (proj1 Hfrom)| rewrite Hpe; exact (proj2 Hfrom)].
  - (* the copy loop *)
    replace (len0 - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
    apply pg_implM_gbind'.
    eapply implM_evt.
    { eapply ggs_past_loop with (A := A) (lo := lo); first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y26 & w3 & w4 & w5 & w6 &
                m1 & -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    pose proof (pg_inv_head st m m1 g (ps_end g) Hinv MU1 WM1 MI1 FR1 (Hgf2 m1 MU1 WM1 GH1) (ps_end_er g Her) Hm
                  (pg_rd_same g (ps_end g) st Hrok eq_refl eq_refl) eq_refl) as Hinv1.
    change (x_have (g_x g)) with (x_have (g_x (ps_end g))).
    eapply (pg_main gfuel (ps_end g) st m1 [] bs Bf (len0 - 1)); [| | lia| exact Hinv1| exact Es0| | | | |
                                                                  | exact Hfc].
    + unfold zlen; cbn; lia.
    + unfold zlen; cbn; lia.
    + change (gz_bytes []) with (@nil byte). apply pg_u8arr_nil. lia.
    + unfold zlen; cbn; lia.
    + eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
      unfold GZ_STATE_SIZE in DA. lia.
    + rewrite Hpe. lia.
    + split; [exact (proj1 Hfrom)| rewrite Hpe; exact (proj2 Hfrom)].
Qed.

(** The skip loop (0x203bc) with the handle's skip left (1.4's gz_skip, GzR/PRead's [pr_skip]). *)
Lemma pg_skip : forall n (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> 0 < g_skip g -> x_pos (g_x g) + g_skip g <= gz_used g0 -> rd_arr psegs m Bf len0 ->
  pg_from g -> frm0 fc ->
  implM psegs (gz_skip_loop gops gfuel n g) st (fun r s' ms' => implM psegs (pg_ks len0 r) s' Q ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) (wz (g_skip g)) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SKIP) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros g st m ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6
    F fc Hinv Hsk Hused Harr Hfrom Hfc.
  { cbn [gz_skip_loop]. apply pg_implM_gunr. }
  pose proof (pg_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Eain & Esk).
  subst skip.
  destruct (Her g eq_refl Hm) as (Ehow & _ & _ & Heof & Hhv & Hsize & Hwant & _ & Herr & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & Ok9 & _ & Ok11 & _ & _ & _ & _ & Ok16 & Ok17 & Ok18 & _ &
                      _ & _ & _ & Ok23 & _).
  unfold in_int in Ok9, Ok11, Ok18. pose proof HU as HU'. unfold POS_MAX in Ok3, HU'.
  assert (Hseek1 : g_seek g = 1) by (rewrite Ok17; destruct (Z.eqb_spec (g_skip g) 0); [lia| reflexivity]).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - pose proof Hhead as GH0. rewrite Hh0 in GH0.
    destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
    + (* gz_fetch *)
      rewrite He0 in GH0.
      apply pg_skip_fetch; [exact Hh0| exact He0|].
      eapply implM_evt.
      { eapply ggs_to_fetch with (A := A); first [exact HAlo | exact GH0]. }
      intros ms1 (b1 & ->).
      pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
        eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf0 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite pg_sp'; lia| exact pg_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
      rewrite ret_pc_even by (unfold PC_GGT_SFETCH; lia).
      destruct (pg_fetch_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hinv2 Hkeep].
      pose proof (pg_rd_arr_keep m m2 Hkeep Harr) as Harr2.
      pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5). rewrite Hh0 in P4.
      assert (Hfrom1 : pg_from g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
      subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
      destruct (pg_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
      destruct (pg_rel st2 m2 g1 Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
        r1' & r2' & Hhead2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Esk2).
      subst skip2.
      pose proof Hhead2 as GH2. rewrite P4 in GH2.
      destruct Hr as [Er|Er]; subst r1.
      * (* 0: the skip loop again *)
        replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
        replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; lia). cbv iota.
        eapply implM_evt.
        { eapply ggs_fetch_loop with (A := A) (r := 0) (have := x_have (g_x g1));
            first [exact HAlo | exact FR2 | exact STK2 | exact Hhead2 | (left; reflexivity) | exact MI2 | lia]. }
        intros ms3 (ra3 & y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                    y3 & y4 & y5 & y6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
        pose proof (pg_inv_same st2 m2 m3 g1 Hinv2 MU3 WM3 MI3 FR3) as Hinv3.
        eapply IH; [exact Hinv3| rewrite P3; lia| rewrite P1, P3; exact Hused| | exact Hfrom1| exact Hfc2].
        destruct Harr2 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
        eapply u8arr_transport; [exact Hbs| exact MU3| exact WM3| exact I].
      * (* -1 with out empty: NULL *)
        replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4; reflexivity). cbv iota.
        unfold pg_ks. replace (-1 =? -1) with true by reflexivity. cbv iota.
        eapply evt_mono; [eapply ggs_fetch_m1 with (A := A); first [exact HAlo | exact FR2 | exact STK2 | exact GH2 |
                                                                     exact MI2 | lia]|].
        intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 &
                    STK3 & _).
        apply pg_implM_gret. apply evt_done.
        destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
        eapply (pg_exit_none st2 m2 m3 g1 g1 []);
          [exact Hinv2| exact MU3| intros x _; exact I| exact WM3| exact MI3| | exact Her1| exact Hm1| exact Hrok1|
           reflexivity| | exact Hfrom1| | exact Hfc2].
        -- eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| exact Eain1| exact MU3| exact WM3|].
           apply Forall_forall. intros iv _. exact I.
        -- replace (gz_used g1) with (x_pos (g_x g) + g_skip g)
             by (unfold gz_used; rewrite P1, P2, P3, Hseek1; reflexivity). lia.
        -- destruct Harr2 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
           eapply u8arr_transport; [exact Hbs| exact MU3| exact WM3| exact I].
    + (* at the end of the input: past = 1, skip = 0 *)
      apply pg_skip_end; [exact Hh0| exact He| exact Eain|].
      destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
      * apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
        assert (Heof1 : g_eof g = 1) by lia.
        pose proof GH0 as GHe. rewrite Ege2 in GHe.
        eapply implM_evt.
        { eapply ggs_eof_err with (A := A); first [exact HAlo | exact GHe | exact Hzs | exact Ege1 | lia]. }
        intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
        eapply (pg_err PC_GGT_SPAST g st m); [exact Hinv| exact Ege1| exact Heof1| exact Hh0| exact Hfc|
                                             unfold PC_GGT_SPAST; lia| unfold PC_GGT_SPAST; reflexivity|].
        intros h e mg st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Eh He' Hagree.
        subst h. cbv beta. apply evt_done.
        eapply (pg_spast (pd_ge g 0 e mg) st1 m1); [exact Hinv1| reflexivity| | | | exact Hfc1].
        -- destruct Harr as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
           apply (pg_u8arr_agree m m1); [exact Hbs|]. intros x Hx. apply Hagree. lia.
        -- unfold pd_ge; cbn. lia.
        -- unfold pd_ge; split; cbn; [exact (proj1 Hfrom)| exact (proj2 Hfrom)].
      * apply pg_implM_gret. apply evt_done.
        assert (Hne : g_how g <> 2 \/ g_err g <> 0).
        { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
        eapply evt_mono.
        { eapply ggs_eof_skip with (A := A); first [exact HAlo | exact GH0 | exact Hzs | exact Hne | lia]. }
        intros ms1 (u0 & u1 & ->).
        eapply (pg_spast g st m); [exact Hinv| exact Hh0| exact Harr| lia| exact Hfrom| exact Hfc].
  - (* bytes in out: skip in them *)
    apply pg_skip_have; [exact Hh|].
    rewrite pr_skip_have_eq.
    specialize (Hhv Hh).
    assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
    pose proof Hfields as (_ & Fout & Fnxt & _).
    destruct (Fout Hol) as (po & Eout & Eoutp).
    pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
    assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
    { change (In (addr po, addr po + zlen (b_data (g_out g)))
                 ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
    pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
    pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
    assert (Harr_away : forall m', munch [(A, A + 136)] m m' -> wmono psegs m m' -> rd_arr psegs m' Bf len0).
    { intros m' MU WM. destruct Harr as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      eapply u8arr_transport; [exact Hbs| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
      unfold GZ_STATE_SIZE in DA. lia. }
    destruct (Z_le_gt_dec (g_skip g) (x_have (g_x g))) as [Hle|Hgt].
    + (* the skip ends in out: the main part *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (g_skip g) by lia.
      replace (g_skip (ps_upd g (g_skip g)) =? 0) with true
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; rewrite Z.sub_diag; reflexivity).
      cbv beta iota.
      eapply evt_mono.
      { eapply ggs_done with (A := A) (have := x_have (g_x g)) (nxt := nxt) (rem := g_skip g);
          first [exact HAlo | exact FR | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y19 & y20 & y21 & y22 & y23 & y24 & y25 &
                  y26 & y3 & y4 & y5 & y6 & m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      pose proof (ps_upd_fields addr g (g_skip g) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g)
                    rst ao Hfields Hm ltac:(lia)) as Hf2.
      rewrite Z.sub_diag in Hf2.
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (g_skip g)))).
      { eapply (pg_rel_hd st m m2 g (ps_upd g (g_skip g)) A nxt (nxt + g_skip g) inp outp (g_start g) (g_skip g) 0 ni no
                  ti to (g_how g) (g_eof g) (g_past g) (g_past g) rst ao pad0 pad1 p1 p2);
          [exact Hfile| exact (ps_upd_ok g (g_skip g) Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia) ltac:(unfold POS_MAX; lia))|
           exact HA0| exact HA63| exact Eain| rewrite Eain; exact Hzs| exact Hfields| exact Hmem| exact Hz| exact Hdisj|
           exact Hrng| exact MU2| exact WM2| exact GH2| exact Hf2| exact Eain| reflexivity| reflexivity| reflexivity|
           reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity]. }
      pose proof (pg_inv_head st m m2 g (ps_upd g (g_skip g)) Hinv MU2 WM2 MI2 FR2 Hgf2
                    (ps_upd_er g (g_skip g) Her Hm ltac:(lia)) Hm
                    (pg_rd_same g (ps_upd g (g_skip g)) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      eapply (pg_after_skip (ps_upd g (g_skip g)) st m2); [exact Hinv2| | | exact (Harr_away m2 MU2 WM2)| | exact Hfc].
      * unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_seek]; rewrite Z.sub_diag;
          reflexivity.
      * unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]; lia.
      * split; [exact (proj1 Hfrom)|].
        unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos].
        pose proof (proj2 Hfrom); lia.
    + (* all of out skipped: the skip loop again *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (x_have (g_x g)) by lia.
      replace (g_skip (ps_upd g (x_have (g_x g))) =? 0) with false
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; symmetry; apply Z.eqb_neq; lia).
      cbv iota.
      eapply implM_evt.
      { eapply ggs_more with (A := A) (have := x_have (g_x g)) (nxt := nxt) (rem := g_skip g);
          first [exact HAlo | exact FR | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                  y3 & y4 & y5 & y6 & m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (x_have (g_x g))))).
      { eapply (pg_rel_hd st m m2 g (ps_upd g (x_have (g_x g))) A nxt (nxt + x_have (g_x g)) inp outp (g_start g)
                  (g_skip g) (g_skip g - x_have (g_x g)) ni no ti to (g_how g) (g_eof g) (g_past g) (g_past g) rst ao
                  pad0 pad1 p1 p2);
          [exact Hfile| exact (ps_upd_ok g (x_have (g_x g)) Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia)
                                ltac:(unfold POS_MAX; lia))|
           exact HA0| exact HA63| exact Eain| rewrite Eain; exact Hzs| exact Hfields| exact Hmem| exact Hz| exact Hdisj|
           exact Hrng| exact MU2| exact WM2| exact GH2|
           exact (ps_upd_fields addr g (x_have (g_x g)) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g)
                    (g_past g) rst ao Hfields Hm ltac:(lia))|
           exact Eain| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| reflexivity]. }
      pose proof (pg_inv_head st m m2 g (ps_upd g (x_have (g_x g))) Hinv MU2 WM2 MI2 FR2 Hgf2
                    (ps_upd_er g (x_have (g_x g)) Her Hm ltac:(lia)) Hm
                    (pg_rd_same g (ps_upd g (x_have (g_x g))) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      eapply IH; [exact Hinv2| unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; lia|
                  unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos g_skip]; lia|
                  exact (Harr_away m2 MU2 WM2)|
                  split; [exact (proj1 Hfrom)|
                          unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos];
                          pose proof (proj2 Hfrom); lia]|
                  exact Hfc].
Qed.

(** At the entry, the frame pushed: the invariant. *)
Lemma pg_entry_inv : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono psegs mE m1 -> mem_inv psegs m1 ->
  ggt_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> gzh sE mE A (Some g0) -> src_ok g0 -> gz_er (Some g0) ->
  rd_ok rd_eof (Some g0) sE -> client c sE sp Bf len0 -> pg_inv sE m1 g0.
Proof.
  intros m1 MU WM MI1 FR1 Hgf Hsrc Her Hrok Hcl. laws.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  refine (conj _ (conj _ (conj FR1 (conj _ (conj Her (conj Hm0 (conj Hrok Hcl))))))).
  - exact (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -96)) tp lo HenvE ltac:(rewrite pg_sp'; lia) MU' WM MI1).
  - eapply Lloc; [exact MU| exact WM| do 3 eexists; split; [exact HenvE| lia]].
  - eapply pg_gzf_away; [exact Hgf| exact Hsrc| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I].
Qed.

(** gzgets on a read handle from its entry (1.4): the serious-error test (no stall on a read handle, er_api's slot 16),
    the frame, the pending skip, then the main part. *)
Lemma pg_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzh sE mE A (Some g0) -> src_ok g0 -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE -> client c sE sp Bf len0 ->
  rd_arr psegs mE Bf len0 -> frm0 fc ->
  implM psegs (gzgets gops gfuel (Some g0) len0) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz GZ_GETS) fc None mE (seg_rom psegs)).
Proof.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hgf Hsrc Her Hrok Hcl Harr Hfc. laws.
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof Hgf as Hf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g0 eq_refl) as [Hgok [HA' HA63]].
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  unfold in_int in Ok4, Ok18. unfold POS_MAX in Ok16.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  destruct (Her g0 eq_refl Hm0) as (_ & _ & Eain & _ & _ & _ & _ & _ & Herr0 & _ & _ & _ & _ & _ & _ & Hag).
  assert (Hfrom0 : pg_from g0) by (split; [reflexivity| lia]).
  assert (Herr0' : - 2^31 <= g_err g0 < 2^31)
    by (unfold Z_OK, Z_MEM_ERROR, Z_DATA_ERROR, Z_BUF_ERROR in Herr0; lia).
  pose proof Hhead as GK. eapply glk_hd_of in GK; [| exact Hm0].
  rewrite Hag in GK.
  rewrite pg_unfold.
  replace (len0 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
  destruct (not_reading g0) eqn:Enr.
  - (* a serious error, nothing buffered: NULL *)
    apply pg_implM_gret.
    destruct (pg_not_reading g0 Enr) as [Hc|(E1 & E2 & _ & Eh0)]; [contradiction|].
    rewrite Eh0 in GK.
    eapply evt_mono.
    { eapply ggt_blocked with (A := A) (lo := lo) (buf := Bf) (len := len0);
        first [exact STK | exact GK | exact MI | exact Hm0 | (unfold Z_OK; lia) | (unfold Z_BUF_ERROR; lia) | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_ret_entry (Some g0) A Bf len0);
      [exact HenvE| exact Hf0| exact (pf_api_read g0 Her Hm0)| exact Hrok| intros g E; injection E as <-; exact Hsrc|
       lia| exact Harr| exact HBfs| exact MU| exact WM| exact MI'| exact Hfc].
  - destruct (pg_reading g0 Enr) as [_ Hrd].
    rewrite (pg_unstall0 g0 Hag).
    apply pg_implM_gbind'. apply pg_implM_gret. apply evt_done. cbv beta.
    apply pg_implM_gbind'.
    eapply implM_evt.
    { eapply ggt_good0 with (A := A) (lo := lo) (buf := Bf) (len := len0) (have := x_have (g_x g0));
        first [exact STK | exact GK | exact MI | exact Hm0 | (unfold Z_OK, Z_BUF_ERROR; lia) | lia]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y19 & y20 & y21 & y22 & y23 & y24 & y25 &
                y26 & w3 & w4 & w5 & w6 & m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    pose proof (pg_entry_inv m1 MU1 WM1 MI1 FR1 Hf0 Hsrc Her Hrok Hcl) as Hinv1.
    assert (Harr1 : rd_arr psegs m1 Bf len0).
    { destruct Harr as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. cbn [disjoint_from].
      split; [rewrite Hbl; lia| exact I]. }
    (* the handle's parts at m1 *)
    pose proof Hinv1 as (_ & _ & _ & Hgf1 & _).
    pose proof Hgf1 as Hgf1'. destruct Hgf1' as [[Hfile1 Hrel1] _].
    destruct Hrel1 as (nx1 & ip1 & op1 & sa1 & sk1 & ni1 & no1 & ti1 & to1 & hw1 & eo1 & pa1 & rs1 & ao1 & q0 & q1 &
                       z1 & z2 & Hh1 & Hzs1 & Hf1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
    pose proof Hf1 as (_ & _ & _ & _ & _ & Esk & _). subst sk1.
    unfold gz_skip_pending.
    destruct (Z.eq_dec (g_skip g0) 0) as [Ek0|Ek].
    + (* no skip pending *)
      assert (Es0 : g_seek g0 = 0) by (rewrite Ok17, Ek0; reflexivity).
      rewrite Ek0. cbn [negb Z.eqb]. apply pg_implM_gret.
      pose proof Hh1 as GH1. rewrite Ek0 in GH1.
      eapply evt_cut.
      { eapply ggt_s_noskip with (A := A) (lo := lo) (buf := Bf) (len := len0);
          first [exact FR1 | exact STK1 | exact GH1 | exact MI1 | lia]. }
      intros ms2 (r1 & v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u19 & u20 & u21 & u22 & u23 & u24 & u25 &
                  u26 & v3 & v4 & v5 & v6 & m2 & -> & FR2 & STK2 & _ & MU2 & WM2 & MI2).
      pose proof (pg_inv_same sE m1 m2 g0 Hinv1 MU2 WM2 MI2 FR2) as Hinv2.
      apply evt_done. cbv beta.
      eapply pg_after_skip; [exact Hinv2| exact Es0| rewrite (pg_used0 g0 Es0); lia| | exact Hfrom0| exact Hfc].
      destruct Harr1 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      eapply u8arr_transport; [exact Hbs| exact MU2| exact WM2| exact I].
    + (* a skip pending: the skip loop *)
      replace (negb (g_skip g0 =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Ek); reflexivity). cbv iota.
      unfold gz_skip.
      apply pg_implM_of_evt.
      eapply evt_mono.
      { eapply ggt_s_skip with (A := A) (lo := lo) (buf := Bf) (len := len0) (skip := g_skip g0);
          first [exact FR1 | exact STK1 | exact Hh1 | exact MI1 | lia]. }
      intros ms2 (r1 & v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u20 & u21 & u22 & u23 & u24 & u25 & u26 &
                  v3 & v4 & v5 & v6 & m2 & -> & FR2 & STK2 & _ & MU2 & WM2 & MI2).
      pose proof (pg_inv_same sE m1 m2 g0 Hinv1 MU2 WM2 MI2 FR2) as Hinv2.
      eapply pg_skip; [exact Hinv2| lia| | | exact Hfrom0| exact Hfc].
      * rewrite (gz_used_ok g0 Hgok). lia.
      * destruct Harr1 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
        eapply u8arr_transport; [exact Hbs| exact MU2| exact WM2| exact I].
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* gzgets                                                                    *)
(* ------------------------------------------------------------------------- *)

(** [GzReadContracts.gzgets_stmt]. *)
Theorem gzgets_ok :
  gzgets_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_eof.
Proof.
  unfold gzgets_stmt, gz_contract, call_contract. intros f file Bf len Hlen Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Ha1 & Ha2 & Hbuf & Hrok). subst a1 a2. rewrite (pa_gzw_wz len). laws.
  change (wz (gzio_pc FGzgets)) with (wz GZ_GETS).
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hbuf as (HBf0 & HBf63 & Hcl & bs & Hbl & Hbs).
  pose proof (pg_client_stack c s m _ sp tp lo Bf (Z.max len 0) Henv Hcl) as HBfs.
  unfold in_int in Hlen.
  assert (Harr : rd_arr psegs m Bf (Z.max len 0)) by (exists bs; exact (conj Hbl Hbs)).
  destruct f as [g|].
  2: { (* NULL: NULL *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzgets. apply pg_implM_gret.
    eapply evt_mono; [eapply ggt_null with (lo := lo); first [exact STK | exact MI | lia]|].
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_ret_entry None 0 Bf (Z.max len 0));
      [exact Henv| exact I| exact Hapi| exact Hrok| intros g E; discriminate E| lia| exact Harr| exact HBfs| exact MU|
       exact WM| exact MI'| exact Hfc]. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _).
  unfold in_int in Ok4.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  destruct (Z.ltb_spec len 1) as [Hl1|Hl1].
  - (* len < 1: NULL *)
    rewrite pg_unfold. replace (len <? 1) with true by (symmetry; apply Z.ltb_lt; exact Hl1). cbv iota.
    apply pg_implM_gret.
    eapply evt_mono; [eapply ggt_len0 with (A := addr (g_self g)) (lo := lo); first [exact STK | exact MI | lia]|].
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_ret_entry (Some g) (addr (g_self g)) Bf (Z.max len 0));
      [exact Henv| exact Hf0| exact Hapi| exact Hrok| intros g' E; injection E as <-; exact Hsrc| lia| exact Harr|
       exact HBfs| exact MU| exact WM| exact MI'| exact Hfc].
  - destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hm|Hm].
    2: { (* not a read handle: NULL *)
      rewrite pg_unfold. replace (len <? 1) with false by (symmetry; apply Z.ltb_ge; exact Hl1). cbv iota.
      replace (not_reading g) with true by (unfold not_reading; rewrite (proj2 (Z.eqb_neq _ _) Hm); reflexivity).
      apply pg_implM_gret.
      eapply evt_mono.
      { eapply ggt_notread with (A := addr (g_self g)) (lo := lo) (mode := g_mode g) (fd := g_fd g)
          (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
          (direct := g_direct g) (how := how) (start := start) (eof := eof) (level := g_level g)
          (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (err := g_err g)
          (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
          first [exact STK | exact Hhead | exact MI | lia]. }
      intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' &
                  _).
      eapply (pg_ret_entry (Some g) (addr (g_self g)) Bf (Z.max len 0));
        [exact Henv| exact Hf0| exact Hapi| exact Hrok| intros g' E; injection E as <-; exact Hsrc| lia| exact Harr|
         exact HBfs| exact MU| exact WM| exact MI'| exact Hfc]. }
    pose proof (Hroom g eq_refl) as HU.
    rewrite (Z.max_l len 0) in * by lia.
    eapply (pg_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g (addr (g_self g)) Bf len);
      first [exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact HBf0 |
             exact HBfs | exact Hm | exact Hf0 | exact Hsrc | exact Her | exact Hrok | exact Hcl | exact Harr | exact Hfc |
             (unfold gz_used; lia) | lia].
Qed.

End Gets.
