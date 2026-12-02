(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import MuslSys MuslSeal.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition harness_entry := 0x168c4%Z.

(** The template "gzio.XXXXXX" with its NUL, as the harness stores it (one doubleword, one word). *)
Definition TPL0 : list Z := [103; 122; 105; 111; 46; 88; 88; 88; 88; 88; 88; 0]%Z.

(** A store of a literal (x0, or a value the step computed) leaves its bytes as a literal list; name them as
    the word's bytes so the cell bookkeeping ([mem_after_store]) applies. *)
Ltac lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
      change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) =>
      change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z)); mem_after_store
  end.

Ltac lstep := step; try lit_store.

(** [Z.of_nat] of a closed numeral in [H], as the [Z] literal. *)
Ltac nat_lits H :=
  repeat match type of H with
  | context [Z.of_nat ?n] =>
      let v := eval vm_compute in (Z.of_nat n) in
      lazymatch v with Z0 => idtac | Zpos ?p => is_ground p | Zneg ?p => is_ground p end;
      change (Z.of_nat n) with v in H
  end.

Lemma rw_cells_app_elim : forall m A cs1 cs2,
  rw_cells psegs m A (cs1 ++ cs2) ->
  rw_cells psegs m A cs1 /\ rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[W B] (HA & HN & HW)].
  apply cells_wf_app in W as [W1 W2].
  rewrite cells_bytes_app in B. apply bytes_at_app in B as [B1 B2].
  rewrite cells_size_app in HN, HW.
  pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
  split.
  - split; [split; assumption|]. split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
  - split; [split; assumption|]. split; [lia|]. split; [lia|]. intros i Hi.
    replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia.
    apply HW. lia.
Qed.

Lemma rw_cells_CB_len : forall m A n bs, rw_cells psegs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[W _] _]. cbn in W. tauto. Qed.

(** The template's two stored words are the bytes of [TPL0]. *)
Lemma tpl_cells : forall m A,
  rw_cells psegs m A [C8 (wz 6365935029749119591); C4 (wz 5789784)] ->
  rw_cells psegs m A [CB 12 (gz_bytes TPL0)].
Proof.
  intros m A H. pose proof (rw_cells_merge psegs m A [] [C8 (wz 6365935029749119591); C4 (wz 5789784)] [] ltac:(exact H)) as H'.
  cbn [app cells_size csize Nat.add] in H'.
  enough (E : cells_bytes [C8 (wz 6365935029749119591); C4 (wz 5789784)] = gz_bytes TPL0)
    by (rewrite <- E; exact H').
  rewrite <- (gz_bytes_unsigned (cells_bytes _)); f_equal; vm_compute; reflexivity.
Qed.

(** The mode cell's size [(b & 13) + 2] (the C's [(b | 2) & 0xF]) and its 16-byte VLA. *)
Lemma msz_facts : forall b, 0 <= b < 256 ->
  2 <= Z.land b 13 + 2 <= 15 /\ Z.land (Z.land b 13 + 2 + 15) 16 = 16
  /\ Z.land b 13 + 2 = Z.land (Z.lor b 2) 15.
Proof.
  intros b Hb.
  assert (Hall : forallb (fun k => (2 <=? Z.land k 13 + 2) && (Z.land k 13 + 2 <=? 15)
                                   && (Z.land (Z.land k 13 + 2 + 15) 16 =? 16)
                                   && (Z.land k 13 + 2 =? Z.land (Z.lor k 2) 15))
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In b (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia. }
  specialize (Hall b Hk). repeat (apply andb_prop in Hall as [Hall ?]).
  rewrite Z.leb_le in *. rewrite Z.eqb_eq in *. lia.
Qed.

Lemma zxb_byte : forall b, 0 <= b < 256 -> bv_unsigned (zxb (Z_to_bv 8 b)) = b.
Proof.
  intros b Hb. unfold zxb.
  assert (E : bv_unsigned (Z_to_bv 8 b) = b).
  { rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. }
  rewrite E. apply unsigned_lit. lia.
Qed.

Lemma bytes_at_tl : forall m A b l, bytes_at psegs m A (gz_bytes (b :: l)) -> bytes_at psegs m (A + 1) (gz_bytes l).
Proof.
  intros m A b l H. change (gz_bytes (b :: l)) with ([Z_to_bv 8 b] ++ gz_bytes l) in H.
  apply bytes_at_app in H as [_ H]. exact H.
Qed.

Lemma bytes_at_firstn : forall m A l k, bytes_at psegs m A (gz_bytes l) -> bytes_at psegs m A (gz_bytes (firstn k l)).
Proof.
  intros m A l k H. rewrite <- (firstn_skipn k l) in H. unfold gz_bytes in H. rewrite map_app in H.
  apply bytes_at_app in H as [H _]. exact H.
Qed.

Lemma upd_app_r : forall {X} (a b : list X) i x, (length a <= i)%nat -> upd (a ++ b) i x = a ++ upd b (i - length a) x.
Proof.
  induction a as [|y a IH]; intros b i x H; cbn in *.
  - rewrite Nat.sub_0_r. reflexivity.
  - destruct i as [|i]; [lia|]. cbn. rewrite IH by lia. reflexivity.
Qed.

Lemma firstn_S_upd : forall {X} (l : list X) j x, (j < length l)%nat -> firstn (S j) (upd l j x) = firstn j l ++ [x].
Proof.
  induction l as [|y l IH]; intros [|j] x H; cbn in *; try lia.
  - reflexivity.
  - rewrite IH by lia. reflexivity.
Qed.

(** The mode cell after the copy and the harness's NUL at [k]: its first [k + 1] bytes. *)
Lemma upd_firstn_cell : forall (cpy jr : list byte) (k : nat) (x : byte),
  (length cpy <= k)%nat -> (k < length cpy + length jr)%nat ->
  firstn (S k) (upd (cpy ++ jr) k x) = cpy ++ firstn (k - length cpy) jr ++ [x].
Proof.
  intros cpy jr k x H1 H2. rewrite upd_app_r by exact H1. rewrite firstn_app.
  rewrite firstn_all2 by lia. f_equal. replace (S k - length cpy)%nat with (S (k - length cpy)) by lia.
  apply firstn_S_upd. lia.
Qed.

Lemma upto_nul_prefix : forall l, In 0 l -> exists suf, l = upto_nul l ++ 0 :: suf.
Proof.
  induction l as [|b l IH]; intros H; [contradiction|]. cbn [upto_nul].
  destruct (Z.eqb_spec b 0) as [->|Hb].
  - exists l. reflexivity.
  - destruct H as [H|H]; [congruence|]. destruct (IH H) as [suf E]. exists suf. cbn. f_equal. exact E.
Qed.

Lemma upto_nul_range : forall l, Forall (fun c => 0 <= c < 256) l -> Forall (fun c => 0 < c < 256) (upto_nul l).
Proof.
  induction l as [|b l IH]; intros H; cbn [upto_nul]; [constructor|].
  inversion H; subst. destruct (Z.eqb_spec b 0); [constructor|]. constructor; [lia| apply IH; assumption].
Qed.

Lemma upto_nul_length : forall l, (length (upto_nul l) <= length l)%nat.
Proof. induction l as [|b l IH]; cbn [upto_nul length]; [lia|]. destruct (b =? 0); cbn [length]; lia. Qed.

Lemma bytes_at_firstn_b : forall m A (bs : list byte) k, bytes_at psegs m A bs -> bytes_at psegs m A (firstn k bs).
Proof.
  intros m A bs k H. rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H as [H _]. exact H.
Qed.

Lemma gz_bytes_app : forall a b, gz_bytes (a ++ b) = gz_bytes a ++ gz_bytes b.
Proof. intros. unfold gz_bytes. apply map_app. Qed.

(** The mode cell: the copy of [nn] input bytes, the stack bytes [jr] after it, and the NUL at [msz - 1]; its
    first [msz] bytes are the model's [vla_bytes] for the uninitialized bytes [J]. *)
Lemma mode_vla_bytes : forall (d' : list Z) (msz : Z) (nn : nat) (jr : list byte),
  2 <= msz <= 16 -> Z.of_nat nn = (if zlen d' <? msz then zlen d' else msz - 1) -> length jr = (16 - nn)%nat ->
  let J := map bv_unsigned (firstn (Z.to_nat (msz - 1) - nn) jr) in
  firstn (Z.to_nat msz) (upd (gz_bytes (firstn nn d') ++ jr) (Z.to_nat (msz - 1)) (Z_to_bv 8 0))
    = gz_bytes (vla_bytes (vla_peek msz d') J)
  /\ vla_bytes (vla_peek msz d') J = firstn nn d' ++ J ++ [0].
Proof.
  intros d' msz nn jr Hm Hnn Hjr J.
  assert (Hle : (nn <= length d')%nat /\ (nn <= Z.to_nat (msz - 1))%nat).
  { unfold zlen in Hnn. destruct (Z.ltb_spec (Z.of_nat (length d')) msz); lia. }
  assert (HJ : length J = (Z.to_nat (msz - 1) - nn)%nat).
  { subst J. rewrite length_map, length_firstn. lia. }
  assert (HV : vla_bytes (vla_peek msz d') J = firstn nn d' ++ J ++ [0]).
  { unfold vla_bytes, vla_peek. cbn [v_size v_copy].
    replace (Z.to_nat (if msz <=? zlen d' then msz - 1 else zlen d')) with nn
      by (unfold zlen in *; destruct (Z.leb_spec msz (Z.of_nat (length d'))), (Z.ltb_spec (Z.of_nat (length d')) msz); lia).
    replace (1 <=? msz) with true by (symmetry; apply Z.leb_le; lia).
    rewrite firstn_app, firstn_all2 by (rewrite length_firstn; lia). rewrite length_firstn.
    replace (Nat.min nn (length d')) with nn by lia.
    rewrite firstn_app, (firstn_all2 J) by lia. rewrite HJ.
    replace (Z.to_nat (msz - 1) - nn - (Z.to_nat (msz - 1) - nn))%nat with 0%nat by lia.
    cbn [firstn]. rewrite app_nil_r, <- app_assoc. reflexivity. }
  split; [|exact HV].
  rewrite HV. replace (Z.to_nat msz) with (S (Z.to_nat (msz - 1))) by lia.
  rewrite upd_firstn_cell.
  2:{ unfold gz_bytes. rewrite length_map, length_firstn. lia. }
  2:{ unfold gz_bytes. rewrite length_map, length_firstn. lia. }
  assert (LC : length (gz_bytes (firstn nn d')) = nn) by (unfold gz_bytes; rewrite length_map, length_firstn; lia).
  rewrite LC, !gz_bytes_app. subst J. rewrite gz_bytes_unsigned. reflexivity.
Qed.

(** The operations [dec_plan] decodes from the input after the mode byte. *)
Definition ops_of (d1 : list Z) : list gop :=
  match dec_op d1 with
  | None => []
  | Some (o1, d2) => match dec_op d2 with None => [o1] | Some (o2, _) => [o1; o2] end
  end.

Lemma p_ops_cons : forall b d', p_ops (dec_plan (b :: d')) = ops_of d'.
Proof.
  intros b d'. unfold dec_plan, ops_of. cbn [dec_mode].
  destruct (dec_op d') as [[o1 d2]|]; [destruct (dec_op d2) as [[o2 ?]|]|]; reflexivity.
Qed.

Lemma p_ops_nil : p_ops (dec_plan []) = ops_of [].
Proof. reflexivity. Qed.

Lemma hp_skipn_repeat : forall (A : Type) (x : A) b n, skipn b (repeat x n) = repeat x (n - b).
Proof.
  intros A x. induction b as [|b IH]; intros n; [cbn [skipn]; rewrite Nat.sub_0_r; reflexivity|].
  destruct n as [|n]; [reflexivity|]. cbn [repeat skipn]. rewrite IH. reflexivity.
Qed.

Lemma hp_firstn_repeat : forall (A : Type) (x : A) a n, firstn a (repeat x n) = repeat x (Nat.min a n).
Proof.
  intros A x. induction a as [|a IH]; intros n; [reflexivity|].
  destruct n as [|n]; [reflexivity|]. cbn [repeat firstn Nat.min]. rewrite IH. reflexivity.
Qed.

(** Harness patch 03 zero-fills a cell before the copy: what follows the copy in it is zeros, so the junk the
    cell's bytes take from it ([mode_vla_bytes], HarnessCase's [cell_vla_bytes]) is zeros, which is no junk. *)
Lemma zero_junk : forall (k a b n : nat) (r : list byte), (k <= a)%nat -> (k + b <= n)%nat ->
  map bv_unsigned (firstn k (firstn a (skipn b (repeat (Z_to_bv 8 0) n)) ++ r)) = repeat 0 k.
Proof.
  intros k a b n r Ha Hb.
  rewrite hp_skipn_repeat, hp_firstn_repeat, firstn_app, repeat_length, hp_firstn_repeat.
  replace (k - Nat.min a (n - b))%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r, map_repeat.
  replace (Nat.min k (Nat.min a (n - b))) with k by lia. reflexivity.
Qed.

Lemma vla_bytes_zeros : forall v k, vla_bytes v (repeat 0 k) = vla_bytes v [].
Proof.
  intros v k. unfold vla_bytes. cbv zeta. f_equal. cbn [app].
  rewrite <- repeat_app, !firstn_app, !hp_firstn_repeat. f_equal. f_equal. lia.
Qed.

(** Harness patch 01's cells (cases 3, 8, 19): never empty, so the model's cell may reach past the bytes the
    call is given into the slack after them. *)
Lemma vla_none_bytes : forall m A (cel jr : list byte) n,
  bytes_at psegs m A cel -> bytes_at psegs m (A + Z.of_nat (length cel)) jr ->
  bytes_at psegs m A (gz_bytes (map bv_unsigned (firstn n (cel ++ jr)))).
Proof.
  intros m A cel jr n H1 H2. rewrite gz_bytes_unsigned. apply bytes_at_firstn_b.
  apply bytes_at_app. split; assumption.
Qed.

(** What a stack cell's bytes may be: the copied prefix, then whatever the stack held, then the NUL (zeros
    for a zero-initialized cell; any [sz] bytes for one that only receives data). *)
Definition vla_ok (i : vla_init) (bs : list Z) : Prop :=
  match i with
  | VCopy v => exists J, bs = vla_bytes v J
  | VZero v => bs = vla_bytes v []
  | VNone sz => zlen bs = sz
  end /\ Forall (fun c => 0 <= c < 256) bs.

Section Pro.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
(** The caller's frame is its own: memory between a pushed stack pointer and one [env] held at. *)
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
(** A call leaves the client's memory outside its client writes alone, and it stays the client's. *)
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
(** Pushing a frame keeps the caller's memory its own. *)
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
(** Part of the caller's memory is the caller's. *)
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
(** Client writes below the stack pointer, and above the floor [lo] of some [env], are no client writes at that
    stack pointer. *)
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].

(** The harness's return: what [GzContracts.gz_post] says of a call that owns nothing before or after, writes
    no client memory, and returns fuzz_one's result in a0. *)
Definition hpost (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    : Z -> St -> machine_state -> Prop :=
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] [] (fun _ => [])
    (fun r _ _ a0 => a0 = gzw r).
(** The instance's monad is [Spec.Monad]'s. *)
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.

(** The sealed mkstemp, as the harness calls it: the template "gzio.XXXXXX" at [T] in the caller's frame (with
    the bytes [slack] after it, which strlen's word read may touch); it becomes "gzio.aef000". *)
Hypothesis MKSTEMP : forall (T : Z) (slack : list byte),
  call_contract psegs env frame mkstemp_entry 112 [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    [(T, T + 12)] [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz T /\ client c s sp T 12 /\ bv_unsigned sp <= T
       /\ rw_cells psegs m T [CB 12 (gz_bytes TPL0)]
       /\ bytes_at psegs m (T + 12) slack /\ ((- (T + 12)) mod 8 <= Z.of_nat (length slack))%Z)
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells psegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]).

Hypothesis GZOPEN : gzopen_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.

(** The model learns a stack cell's bytes from the machine (as [GzCallees.gfresh_spec] does a fresh block's). *)
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at psegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM psegs (k bs) s Q ms ->
  implM psegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.

(** close(fd), for what mkstemp returns. *)
Hypothesis CLOSE : forall (O : list (ptr * Z)) (fd : Z),
  (fd = -1 \/ 3 <= fd <= 4096) ->
  call_contract psegs env frame close_entry 32 O (c_close gops fd) [] [] (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd) (fun _ _ _ _ => True).

(** The harness's state when gzopen has returned: the loop over the decoded operations and the epilogue
    (TEMPORARY HYPOTHESIS: GzH/HarnessLoop.v proves it). *)
Hypothesis AFTER : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option (gzst ptr DS IS)) (file : Z) (dp : Z) (rest : list Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s4v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (j1 j2 cb : list byte),
  env c s0st m00 [] sp0 tp lo ->
  frame c s0st s m00 m sp0 [] ->
  env c s m (owned dblocks iblocks r) (wz (bv_unsigned sp0 + -160)) tp lo ->
  gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r ->
  frm0 fc ->
  rw_cells psegs m (bv_unsigned sp0 + -144) [C8 (wz 0); CB 16 j1] ->
  rw_cells psegs m (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  rw_cells psegs m (bv_unsigned sp0 + -120 + 12) [CB 4 j2] ->
  rw_cells psegs m (bv_unsigned sp0 + -104)
    [C8 s11o; C8 s10o; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0] ->
  rw_cells psegs m (bv_unsigned sp0 + -160) [CB 16 cb] ->
  bytes_at psegs m dp (gz_bytes rest) -> Forall (fun x => 0 <= x < 256) rest ->
  client c s (wz (bv_unsigned sp0 + -160)) dp (zlen rest) -> 0 < dp -> dp + zlen rest <= lo -> zlen rest < 2 ^ 31 ->
  lo + GZ_STACK + 131072 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 <= 2 ^ 47 ->
  open_ok r -> api_ok r ->
  implM psegs
    (gbind gops (run_ops_p gops hops gfuel r (ops_of rest))
       (fun x => let (file', stop) := x in
                 gbind gops (gzclose gops gfuel file')
                   (fun _ => gbind gops (remove_path gops hops GZIO_NAME)
                               (fun _ => gbind gops (h_vla_close hops)
                                           (fun _ => gret gops (if stop then -1 else 0))))))
    s (hpost ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo)
    (MS (mkR (wz 92612) (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 s1v (wz file)
             a1 a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp0 + -160)) (wz dp) s4v s5o (wz (zlen rest)) s7o s8o s9o
             (wz (bv_unsigned sp0 + -144)) s11o t3 t4 t5 t6)
        F (wz 92612) fc None m (seg_rom psegs)).

Lemma implM_gbind : forall A B (m : M St A) (f : A -> M St B) s Q1 Q ms,
  implM psegs m s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> implM psegs (f a) s' Q ms') ->
  implM psegs (gbind gops m f) s Q ms.
Proof. intros. rewrite GBIND. eapply implM_bind; eauto. Qed.

(** What a call leaves above its stack pointer, outside its client writes, is unchanged. *)
Lemma frame_carry : forall c s s' m m' sp X A cs,
  frame c s s' m m' sp X -> rw_cells psegs m A cs -> bv_unsigned sp <= A ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside X x) ->
  rw_cells psegs m' A cs.
Proof.
  intros c s s' m m' sp X A cs FRM H HA HX.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (rw_cells_agree psegs m m' A cs H). intros x Hx. eapply L_above; [exact FRM| lia| apply HX; lia].
Qed.

Ltac carry H FRM :=
  apply (frame_carry _ _ _ _ _ _ _ _ _ FRM) in H;
  [ | rewrite ?unsigned_lit by lia; lia
    | let x := fresh "x" in let Hx := fresh "Hx" in
      intros x Hx; cbn [cells_size csize Nat.add outside] in Hx |- *; nat_lits Hx; lia ].

(** gzopen's pre at the harness's call: the sealed name in the frame, the template's slack cell after it (musl's
    strlen reads the aligned word holding the NUL), and the mode string in its cell, all above the call's stack
    pointer. *)
Ltac gzopen_pre RTPL FRJ MODE BSR :=
  split;
  [ split; [ pose proof (rw_cells_bytes_at _ _ _ _ RTPL) as TB; cbn [cells_bytes cbytes] in TB;
             rewrite app_nil_r in TB; exact TB
           | unfold GZIO_NAME; repeat (apply Forall_cons; [lia|]); apply Forall_nil ]
  | split; [ right; rewrite unsigned_lit by lia; lia
           | split;
             [ lazymatch goal with |- exists sl, bytes_at _ _ ?A sl /\ _ =>
                 lazymatch type of FRJ with rw_cells _ _ ?B _ =>
                   replace A with B by (unfold zlen, GZIO_NAME; cbn [length]; lia) end end;
               let SLK := fresh "SLK" in
               pose proof (rw_cells_bytes_at _ _ _ _ FRJ) as SLK; cbn [cells_bytes cbytes] in SLK;
               rewrite app_nil_r in SLK;
               eexists; split; [exact SLK | rewrite (rw_cells_CB_len _ _ _ _ FRJ);
                                            split; [Z.div_mod_to_equations; lia | rewrite unsigned_lit by lia; lia]]
             | split; [ split; [exact MODE | apply upto_nul_range; exact BSR]
                      | split; [ right; rewrite unsigned_lit by lia; lia | split; reflexivity ] ] ] ] ].

Lemma frame_carry_b : forall c s s' m m' sp X A bs,
  frame c s s' m m' sp X -> bytes_at psegs m A bs -> bv_unsigned sp <= A ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> outside X x) ->
  bytes_at psegs m' A bs.
Proof.
  intros c s s' m m' sp X A bs FRM H HA HX.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (bytes_at_agree psegs m m' A bs H). intros x Hx. eapply L_above; [exact FRM| lia| apply HX; lia].
Qed.

Lemma fuzz_one_pro : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (d : list Z) (Data : Z),
  env c s m [] sp tp lo ->
  (lo + GZ_STACK + 131072 <= bv_unsigned sp)%Z -> (bv_unsigned sp mod 16 = 0)%Z -> frm0 fc ->
  a0 = wz Data -> a1 = wz (zlen d) ->
  bytes_at psegs m Data (gz_bytes d) -> Forall (fun x => 0 <= x < 256) d -> client c s sp Data (zlen d) ->
  0 < Data -> Data + zlen d <= lo -> zlen d < 2 ^ 31 ->
  implM psegs (fuzz_one_p gops hops gfuel d) s
    (hpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz harness_entry) fc None m (seg_rom psegs)).
Proof.
  intros until Data. intros ENV LO AL FRM -> -> DATA DRNG CLI DPOS DLO DLEN.
  set (Q := hpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo).
  pose proof (STK FGzopen) as STK0.
  assert (LD : Z.of_nat (length (gz_bytes d)) = zlen d) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  pose proof (bytes_at_bound _ _ _ _ DATA) as DB. rewrite LD in DB.
  destruct LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                    & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  unfold harness_entry.
  apply implM_evt with (P := fun ms' => implM psegs (fuzz_one_p gops hops gfuel d) s Q ms');
    [| intros ms' HP; exact HP].
  carve_frame 144%nat ST.
  pose proof (rw_cells_below psegs _ _ _ MI FR ltac:(cbn; lia)) as SPB. cbn [cells_size csize Nat.add] in SPB.
  nat_lits SPB. unfold UTOP in SPB.
  do 26 lstep.
  (* the template's cells, the slack after them, and the rest of the frame *)
  lazymatch type of FR with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?ct :: ?cw :: ?cj :: ?rest) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] (ct :: cw :: cj :: rest) FR) as [FR0 FR1];
    pose proof (rw_cells_app_elim mm _ [ct; cw] (cj :: rest) FR1) as [FRT FR2];
    pose proof (rw_cells_app_elim mm _ [cj] rest FR2) as [FRJ FR3];
    clear FR FR1 FR2
  end.
  cbn [cells_size csize Nat.add] in FRT, FRJ, FR3. nat_lits FRT. nat_lits FRJ. nat_lits FR3.
  replace (bv_unsigned sp + -144 + 24) with (bv_unsigned sp + -120) in FRT by lia.
  replace (bv_unsigned sp + -144 + 24 + 12) with (bv_unsigned sp + -120 + 12) in FRJ by lia.
  replace (bv_unsigned sp + -144 + 24 + 12 + 4) with (bv_unsigned sp + -104) in FR3 by lia.
  apply tpl_cells in FRT.
  pose proof (rw_cells_CB_len _ _ _ _ FRJ) as LJ.
  apply evt_done.
  unfold fuzz_one_p.
  eapply implM_gbind.
  { eapply (MKSTEMP (bv_unsigned sp + -120) _).
    - eapply L_push; [exact ENV | | exact MU | exact WM | exact MI]. rewrite unsigned_lit by lia. lia.
    - refine (conj eq_refl (conj _ (conj _ (conj FRT (conj _ _))))).
      + eapply L_cframe; [exact ENV | | | ]; rewrite ?unsigned_lit by lia; lia.
      + rewrite unsigned_lit by lia. lia.
      + pose proof (rw_cells_bytes_at _ _ _ _ FRJ) as SLK. cbn [cells_bytes cbytes] in SLK.
        rewrite app_nil_r in SLK. exact SLK.
      + rewrite LJ. Z.div_mod_to_equations. lia.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros rfd s1' ms1 POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m2 & E & FRM1 & ENV1 & FRAME1 & KEEP1 & RA0 & RFD & RTPL).
  subst ms1.
  (* what the harness has done to its caller's memory so far *)
  lazymatch type of FRAME1 with frame _ _ _ ?mA _ _ _ => pose proof (L_fl c s m mA sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as FA0 end.
  pose proof (L_fdrop _ _ _ _ _ _ _
                (L_fmono _ _ _ _ _ sp _ _ _ FRAME1 ltac:(rewrite unsigned_lit by lia; lia) ltac:(intros x Hx; exact Hx))
                ltac:(exists s, m, [], sp, tp, lo; split; [exact ENV | apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]]))
    as FA1.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA0 FA1) as FACC. clear FA0 FA1.
  carry FR0 FRAME1. carry FRJ FRAME1. carry FR3 FRAME1.
  pose proof (L_cmono _ _ _ (wz (bv_unsigned sp + -144)) _ _ CLI ltac:(rewrite unsigned_lit by lia; lia)) as CLI1.
  destruct (L_fclient _ _ _ _ _ _ _ _ _ FRAME1 CLI1 ltac:(intros x Hx; cbn [outside]; lia)) as [AG1 CLI2].
  pose proof (bytes_at_agree psegs _ _ _ _ DATA ltac:(unfold gz_bytes; rewrite length_map; exact AG1)) as DATA'.
  clear DATA AG1 CLI1. rename DATA' into DATA.
  replace (ret_pc (wz 92460)) with (wz 92460) by (apply bv_eq; vm_compute; reflexivity).
  (* harness patch 05: mkstemp's result is tested at 0x1685c (bltz a0, 0x170e4); a refused open returns 0 at once,
     the created file is closed and the call goes on *)
  destruct rfd as [fd|e]; cbv beta iota in RA0, RFD |- *; subst a0'.
  2: { (* refused: a0 = -1; li s4, 0 and j 0x17094 (the epilogue's last block): the registers back, return 0 *)
    eapply implM_evt; [| intros ms' HP; exact HP].
    step. if_cases K; zify_cond K.
    2: { exfalso. unfold gzw in K. rewrite ?zb_signed in K. vm_compute in K. first [congruence | lia | discriminate]. }
    do 19 step.
    apply evt_done. rewrite GRET. apply implM_ret. apply evt_done.
    unfold hpost, gz_post.
    do 18 eexists. split; [reflexivity|].
    split; [exact FRM1|].
    split.
    { (* the frame is free stack again: [env] at the entry's sp *)
      eapply L_pop; [exact ENV1 | exact ENV | rewrite unsigned_lit by lia; lia |].
      rewrite unsigned_lit by lia.
      pose proof (stk_of_rw_cells _ _ _ _ FR0) as K2. pose proof (stk_of_rw_cells _ _ _ _ RTPL) as K3.
      pose proof (stk_of_rw_cells _ _ _ _ FRJ) as K4. pose proof (stk_of_rw_cells _ _ _ _ FR3) as K5.
      cbn [cells_size csize Nat.add] in K2, K3, K4, K5. nat_lits K2. nat_lits K3. nat_lits K4. nat_lits K5.
      replace (bv_unsigned sp + -144 + 24) with (bv_unsigned sp + -120) in K2 by lia.
      replace (bv_unsigned sp + -120 + 12 + 4) with (bv_unsigned sp + -104) in K4 by lia.
      replace (bv_unsigned sp + -104 + 104) with (bv_unsigned sp) in K5 by lia.
      apply (stk_merge psegs _ _ (bv_unsigned sp + -120) _ K2); [| lia].
      apply (stk_merge psegs _ _ (bv_unsigned sp + -120 + 12) _ K3); [| lia].
      apply (stk_merge psegs _ _ (bv_unsigned sp + -104) _ K4 K5). lia. }
    split; [exact FACC|].
    split; [apply keeps_nil|].
    apply bv_eq; vm_compute; reflexivity. }
  eapply implM_evt; [| intros ms' HP; exact HP].
  step. if_cases K05; zify_cond K05.
  { exfalso. unfold gzw in K05. rewrite Z.mod_small in K05 by lia.
    rewrite ?zb_signed in K05. rewrite ?unsigned_lit in K05 by lia.
    rewrite ?(proj2 (Z.ltb_lt _ _)) in K05 by lia. lia. }
  clear K05.
  step.
  apply evt_done.
  eapply implM_gbind.
  { eapply (CLOSE [] fd).
    - right; exact RFD.
    - exact ENV1.
    - reflexivity.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia.
    - exact FRM1. }
  intros cr s2' ms2 POST.
  unfold fuzz_rest_p.
  destruct POST as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5''
                    & t6'' & F'' & fc'' & m3 & E & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  subst ms2.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FACC
                (L_fmono _ _ _ _ _ sp _ _ _ FRAME2 ltac:(rewrite unsigned_lit by lia; lia) ltac:(intros x Hx; exact Hx)))
    as FACC'.
  clear FACC. rename FACC' into FACC.
  carry FR0 FRAME2. carry FRJ FRAME2. carry FR3 FRAME2. carry RTPL FRAME2.
  destruct (L_fclient _ _ _ _ _ _ _ _ _ FRAME2 CLI2 ltac:(intros x Hx; cbn [outside]; exact I)) as [AG2 CLI3].
  pose proof (bytes_at_agree psegs _ _ _ _ DATA ltac:(unfold gz_bytes; rewrite length_map; exact AG2)) as DATA'.
  clear DATA AG2 CLI2. rename DATA' into DATA.
  replace (ret_pc (wz 92468)) with (wz 92468) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (L_stk _ _ _ _ _ _ _ ENV2) as ST2. pose proof (L_mi _ _ _ _ _ _ _ ENV2) as MI2.
  rewrite unsigned_lit in ST2 by lia.
  assert (HSP1 : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, bv_unsigned (wz (bv_unsigned sp + -144)))] m3) as MU2.
  pose proof (wmono_refl psegs m3) as WM2.
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d as [|b d'].
  { (* an empty input: the mode cell has 8 bytes, nothing is copied into it, and no operation runs *)
    step. if_cases K; zify_cond K; [| exfalso; unfold zlen in K; cbn [length] in K; lia].
    do 2 step.
    carve_frame 4096%nat ST2.
    do 6 step.
    repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
      rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
    replace (bv_unsigned sp + -144 - 4096) with (bv_unsigned sp + -4240) by lia.
    replace (bv_unsigned sp + -144 - 16) with (bv_unsigned sp + -160) by lia.
    lstep.
    step. if_cases K2; zify_cond K2.
    { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
      rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
    (* the mode cell (8 bytes, zeroed by memset: harness patch 03) and the rest of the 16 *)
    lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
      pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [4072%nat; 8%nat; 8%nat] FR
                    ltac:(cbn [sum_nat]; lia)) as FRS
    end.
    clear FR. cbn [app mk_CB_cells] in FRS.
    lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
      pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
      pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
      clear FRS FRC
    end.
    cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
    replace (bv_unsigned sp + -4240 + 4080) with (bv_unsigned sp + -160) in MZ, R2 by lia.
    pose proof (bytes_at_firstn _ _ _ 0 DATA) as SRC.
    assert (LSRC : length (gz_bytes (firstn 0 (@nil Z))) = 0%nat) by reflexivity.
    do 5 step.
    lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp + -160) 8 j0) end.
    all: try exact MZ.
    all: try (rewrite unsigned_lit by lia; reflexivity).
    all: try reflexivity.
    all: try assumption.
    lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
    lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
      pose proof (rw_cells_split_CB psegs mm A [] 8 zs [] [0%nat; 8%nat] MZ0 ltac:(cbn [sum_nat]; lia)) as MZS
    end.
    clear MZ0. cbn [app mk_CB_cells] in MZS.
    lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
      pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
    end.
    cbn [cells_size csize Nat.add] in DST, Z1. nat_lits DST. nat_lits Z1.
    do 3 step. try if_true.
    do 3 step.
    lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
      call (memcpy_z (bv_unsigned sp + -160) Data 0 (gz_bytes (firstn 0 (@nil Z))) jk) end.
    all: try exact DST.
    all: try exact SRC.
    all: try exact LSRC.
    all: try (rewrite unsigned_lit by lia; reflexivity).
    all: try (left; unfold zlen in *; cbn [length] in *; lia).
    all: try assumption.
    lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
    lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
      replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
      pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] [] (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2))
        as REST
    end end.
    cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
    clear Z1 R2.
    pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
    lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
      pose proof (u8arr_of_rw_cells psegs mm A _ _
                    (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
    end end.
    cbn [cells_bytes cbytes app] in U. rewrite app_nil_r in U.
    clear CPY REST.
    step.
    lazymatch type of U with u8arr _ ?mm ?A ?bs =>
      pose proof (u8arr_store_ok psegs mm A bs 7 _ U ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
    step.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm ?a (le1 ?v)) _) =>
      replace (write_to_mem mm a (le1 v))
        with (write_to_mem mm (wa (bv_unsigned sp + -160 + 7)) [Z_to_bv 8 (bv_unsigned v)])
        by (f_equal; try reflexivity; unfold wa; f_equal; lia);
      lazymatch type of U with u8arr _ _ ?A ?bs =>
        pose proof (u8arr_write psegs mm A bs 7 (Z_to_bv 8 (bv_unsigned v)) U
                      ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
      end
    end.
    clear U.
    store_done.
    do 3 step.
    apply evt_done.
    assert (PM : p_mode (dec_plan []) = vla_peek 8 []) by reflexivity.
    lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
      replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
      replace (Z.to_nat 7) with (Z.to_nat (8 - 1)) in U' by reflexivity;
      destruct (mode_vla_bytes [] 8 0 jr ltac:(lia) ltac:(reflexivity) LREST) as [VB1 VB2];
      destruct U' as [UB UW];
      pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat 8) UB) as UB2;
      rewrite VB1 in UB2;
      set (J := map bv_unsigned (firstn (Z.to_nat (8 - 1) - 0) jr)) in *
    end.
    eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp + -160));
      [ exact UB2
      | rewrite PM; split; [cbv beta iota; subst J; rewrite zero_junk by lia; apply vla_bytes_zeros|]; rewrite VB2;
        apply Forall_app; split; [constructor | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia]]
      | ].
    cbv beta.
    set (bs := vla_bytes (vla_peek 8 []) J) in *.
    assert (BV : exists suf, bs = upto_nul bs ++ 0 :: suf)
      by (apply upto_nul_prefix; rewrite VB2; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    destruct BV as [suf BV].
    assert (BSR : Forall (fun c => 0 <= c < 256) bs)
      by (rewrite VB2; apply Forall_app; split;
          [constructor | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia]]).
    lazymatch type of UB2 with bytes_at _ ?mm ?A _ =>
      assert (MODE : bytes_at psegs mm A (gz_bytes (upto_nul bs ++ [0])));
      [ rewrite BV in UB2; change (upto_nul bs ++ 0 :: suf) with (upto_nul bs ++ [0] ++ suf) in UB2;
        rewrite app_assoc, gz_bytes_app in UB2; apply bytes_at_app in UB2 as [UB3 _]; exact UB3 | ]
    end.
    assert (LBS : (length bs <= 16)%nat) by (rewrite VB2, !length_app; cbn [length firstn]; subst J;
                                             rewrite length_map, length_firstn; lia).
    eapply implM_gbind;
      [ eapply (GZOPEN GZIO_NAME (upto_nul bs) (bv_unsigned sp + -120) (bv_unsigned sp + -160)) | ].
    all: try solve [unfold zlen, GZIO_NAME; cbn [length]; lia].
    all: try solve [unfold zlen; pose proof (upto_nul_length bs); lia].
    all: try solve [eapply L_push; [exact ENV2 | rewrite !unsigned_lit by lia; lia | exact MU2 | exact WM2 | assumption]].
    all: try solve [gzopen_pre RTPL FRJ MODE BSR].
    all: try solve [rewrite unsigned_lit by lia; lia].
    all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
    all: try solve [assumption].
    intros r s3' ms3 POST.
    destruct POST as (t0''' & t1''' & t2''' & a0''' & a1''' & a2''' & a3''' & a4''' & a5''' & a6''' & a7''' & t3''' & t4'''
                      & t5''' & t6''' & F''' & fc''' & m4 & E & FRM3 & ENV3 & FRAME3 & KEEP3 & file & GZF & A0 & OPEN0 & API0).
    subst ms3.
    lazymatch type of FRAME3 with frame _ _ _ ?mA _ _ _ =>
      pose proof (L_fmono _ _ _ _ _ sp _ [] [] (L_fl c s2' m3 mA (wz (bv_unsigned sp + -144)) [] lo MU2 WM2
                    ltac:(do 3 eexists; split; [eassumption| lia])) ltac:(rewrite unsigned_lit by lia; lia)
                    (fun x H => H)) as FA2
    end.
    pose proof (L_ftr _ _ _ _ _ _ _ _ _ (L_ftr _ _ _ _ _ _ _ _ _ FACC FA2)
                  (L_fmono _ _ _ _ _ sp _ _ _ FRAME3 ltac:(rewrite unsigned_lit by lia; lia)
                     ltac:(intros ? Hxx; exact Hxx))) as FACC'.
    clear FACC FA2. rename FACC' into FACC.
    pose proof (rw_cells_of_u8arr psegs _ _ _ (conj UB UW)) as CELL.
    carry FR0 FRAME3. carry FRJ FRAME3. carry FR3 FRAME3. carry RTPL FRAME3. carry CELL FRAME3.
    pose proof (L_cmono _ _ _ (wz (bv_unsigned sp + -160)) _ _ CLI3 ltac:(rewrite !unsigned_lit by lia; lia)) as CLI4.
    destruct (L_fclient _ _ _ _ _ _ _ _ _ FRAME3 CLI4 ltac:(intros ? ?; cbn [outside]; exact I)) as [AG3 CLI5].
    pose proof (bytes_at_agree psegs _ _ _ _ DATA ltac:(unfold gz_bytes; rewrite length_map; exact AG3)) as DATA'.
    clear DATA AG3 CLI4. rename DATA' into DATA.
    replace (ret_pc (wz 92612)) with (wz 92612) by (apply bv_eq; vm_compute; reflexivity).
    subst a0'''.
    rewrite p_ops_nil.
    rewrite upd_length, length_app, LSRC, LREST in CELL.
    eapply AFTER;
      [ exact ENV | exact FACC | exact ENV3 | exact GZF | exact FRM3 | exact FR0 | exact RTPL | exact FRJ
      | exact FR3 | exact CELL | exact DATA | exact DRNG | exact CLI5 | lia | lia | lia | lia | exact AL | lia
      | exact OPEN0 | exact API0 ]. }
  pose proof (Forall_inv DRNG) as BR. cbn [zlen length] in *.
  step. if_cases K; zify_cond K.
  { exfalso. unfold zlen in K. cbn [length] in K. lia. }
  pose proof (u8ro_read psegs _ Data (gz_bytes (b :: d')) 0 (Z_to_bv 8 b) _ DATA eq_refl ltac:(lia) eq_refl) as RD0.
  do 6 step.
  cbv beta in BR. rewrite (zxb_byte b) by lia.
  destruct (msz_facts b BR) as (MSZ & M16 & MEQ).
  carve_frame 4096%nat ST2.
  do 3 step.
  rewrite ?M16.
  do 3 step.
  assert (A16 : bv_unsigned (wz (Z.land (bv_unsigned (wz (Z.land b 13 + 17))) 16)) = 16).
  { rewrite (unsigned_lit (Z.land b 13 + 17)) by lia. replace (Z.land b 13 + 17) with (Z.land b 13 + 2 + 15) by lia.
    rewrite M16. reflexivity. }
  rewrite A16.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  replace (bv_unsigned sp + -144 - 4096) with (bv_unsigned sp + -4240) by lia.
  replace (bv_unsigned sp + -144 - 16) with (bv_unsigned sp + -160) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen - 1, msz - 1) *)
  set (nz := if zlen d' <? Z.land b 13 + 2 then zlen d' else Z.land b 13 + 2 - 1).
  assert (NZ : 0 <= nz <= zlen d' /\ nz <= Z.land b 13 + 2 - 1).
  { subst nz. unfold zlen in *. destruct (Z.ltb_spec (Z.of_nat (length d')) (Z.land b 13 + 2)); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  (* the probe piece, the mode cell (msz bytes, zeroed by memset: harness patch 03) and the rest of the 16 *)
  set (msn := Z.to_nat (Z.land b 13 + 2)).
  assert (MS16 : (nn <= msn - 1 /\ 2 <= msn <= 16)%nat) by (subst msn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [4072%nat; msn; (16 - msn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
  replace (bv_unsigned sp + -4240 + 4080) with (bv_unsigned sp + -160) in MZ, R2 by lia.
  pose proof (bytes_at_firstn _ _ _ nn (bytes_at_tl _ _ _ _ DATA)) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d')) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp + -160) msn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; subst msn; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB psegs mm A [] msn zs [] [nn; (msn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1. nat_lits DST. nat_lits Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp + -160) (Data + 1) nn (gz_bytes (firstn nn d')) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite NN; rewrite unsigned_lit by (unfold zlen in *; cbn [length] in *; lia);
            subst nz; unfold zlen in *; cbn [length] in *;
            destruct (Z.ltb_spec (Z.of_nat (length d')) (Z.land b 13 + 2)); lia).
  (* the mode cell as one byte array, then the harness's NUL at [msz - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the mode cell and the 16 bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?k _] => replace k with (16 - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells psegs mm A _ _
                       (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok psegs mm A bs (Z.land b 13 + 1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write psegs mm A bs (Z.land b 13 + 1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 3 step.
  all: apply evt_done.
  (* the model learns the mode cell, then gzopen(path, mode) *)
  all: assert (PM : p_mode (dec_plan (b :: d')) = vla_peek (Z.land b 13 + 2) d')
         by (unfold dec_plan; cbn [dec_mode]; rewrite <- MEQ;
             destruct (dec_op d') as [[o1 d2]|]; [destruct (dec_op d2) as [[o2 ?]|]|]; reflexivity).
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (Z.land b 13 + 1)) with (Z.to_nat (Z.land b 13 + 2 - 1)) in U' by lia;
         destruct (mode_vla_bytes d' (Z.land b 13 + 2) nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST)
           as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat (Z.land b 13 + 2)) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (Z.land b 13 + 2 - 1) - nn) jr)) in *
       end.
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp + -160));
         [ exact UB2
         | rewrite PM; split; [cbv beta iota; subst J; rewrite zero_junk by (subst msn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ apply Forall_inv_tail in DRNG; rewrite <- (firstn_skipn nn d') in DRNG;
             apply Forall_app in DRNG as [F1 _]; exact F1
           | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek (Z.land b 13 + 2) d') J) in *.
  all: assert (BV : exists suf, bs = upto_nul bs ++ 0 :: suf)
         by (apply upto_nul_prefix; rewrite VB2; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
  all: destruct BV as [suf BV].
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs).
  all: [> rewrite VB2; apply Forall_app; split;
          [ apply Forall_inv_tail in DRNG; rewrite <- (firstn_skipn nn d') in DRNG;
            apply Forall_app in DRNG as [F1 _]; exact F1
          | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ] | idtac
       | rewrite VB2; apply Forall_app; split;
          [ apply Forall_inv_tail in DRNG; rewrite <- (firstn_skipn nn d') in DRNG;
            apply Forall_app in DRNG as [F1 _]; exact F1
          | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ] | idtac ].
  all: lazymatch type of UB2 with bytes_at _ ?mm ?A _ =>
         assert (MODE : bytes_at psegs mm A (gz_bytes (upto_nul bs ++ [0])));
         [ rewrite BV in UB2; change (upto_nul bs ++ 0 :: suf) with (upto_nul bs ++ [0] ++ suf) in UB2;
           rewrite app_assoc, gz_bytes_app in UB2; apply bytes_at_app in UB2 as [UB3 _]; exact UB3 | ]
       end.
  all: assert (LBS : (length bs <= 16)%nat) by (rewrite VB2, !length_app, length_firstn; cbn [length]; subst J;
                                                rewrite length_map, length_firstn; lia).
  all: eapply implM_gbind;
         [ eapply (GZOPEN GZIO_NAME (upto_nul bs) (bv_unsigned sp + -120) (bv_unsigned sp + -160)) | ].
  all: try solve [unfold zlen, GZIO_NAME; cbn [length]; lia].
  all: try solve [unfold zlen; pose proof (upto_nul_length bs); lia].
  all: try solve [eapply L_push; [exact ENV2 | rewrite !unsigned_lit by lia; lia | exact MU2 | exact WM2 | assumption]].
  all: try solve [gzopen_pre RTPL FRJ MODE BSR].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  all: intros r s3' ms3 POST.
  all: destruct POST as (t0''' & t1''' & t2''' & a0''' & a1''' & a2''' & a3''' & a4''' & a5''' & a6''' & a7''' & t3''' & t4'''
                         & t5''' & t6''' & F''' & fc''' & m4 & E & FRM3 & ENV3 & FRAME3 & KEEP3 & file & GZF & A0 & OPEN0 & API0).
  all: subst ms3.
  (* the frame since entry: the local writes before gzopen, then gzopen's *)
  all: lazymatch type of FRAME3 with frame _ _ _ ?mA _ _ _ =>
         pose proof (L_fmono _ _ _ _ _ sp _ [] [] (L_fl c s2' m3 mA (wz (bv_unsigned sp + -144)) [] lo MU2 WM2
                       ltac:(do 3 eexists; split; [eassumption| lia])) ltac:(rewrite unsigned_lit by lia; lia)
                       (fun x H => H)) as FA2
       end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ (L_ftr _ _ _ _ _ _ _ _ _ FACC FA2)
                     (L_fmono _ _ _ _ _ sp _ _ _ FRAME3 ltac:(rewrite unsigned_lit by lia; lia)
                        ltac:(intros ? Hxx; exact Hxx))) as FACC'.
  all: clear FACC FA2. all: rename FACC' into FACC.
  (* the harness's cells survive gzopen *)
  all: pose proof (rw_cells_of_u8arr psegs _ _ _ (conj UB UW)) as CELL.
  all: carry FR0 FRAME3. all: carry FRJ FRAME3. all: carry FR3 FRAME3. all: carry RTPL FRAME3. all: carry CELL FRAME3.
  all: pose proof (L_cmono _ _ _ (wz (bv_unsigned sp + -160)) _ _ CLI3 ltac:(rewrite !unsigned_lit by lia; lia)) as CLI4.
  all: destruct (L_fclient _ _ _ _ _ _ _ _ _ FRAME3 CLI4 ltac:(intros ? ?; cbn [outside]; exact I)) as [AG3 CLI5].
  all: pose proof (bytes_at_agree psegs _ _ _ _ DATA ltac:(unfold gz_bytes; rewrite length_map; exact AG3)) as DATA'.
  all: clear DATA AG3 CLI4. all: rename DATA' into DATA.
  all: replace (ret_pc (wz 92612)) with (wz 92612) by (apply bv_eq; vm_compute; reflexivity).
  all: subst a0'''.
  all: rewrite p_ops_cons.
  all: replace (zlen (b :: d') + -1) with (zlen d') by (unfold zlen; cbn [length]; lia).
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (16 - nn))%nat with 16%nat in CELL by lia.
  all: unfold zlen in DLO, DLEN, CLI5; cbn [length] in DLO, DLEN, CLI5.
  all: eapply AFTER;
         [ exact ENV | exact FACC | exact ENV3 | exact GZF | exact FRM3 | exact FR0 | exact RTPL | exact FRJ
         | exact FR3 | exact CELL | exact (bytes_at_tl _ _ _ _ DATA) | exact (Forall_inv_tail DRNG)
         | eapply L_csub; [exact CLI5 | lia | unfold zlen; lia | unfold zlen; lia]
         | lia | unfold zlen; lia | unfold zlen; lia | lia | exact AL | lia | exact OPEN0
         | exact API0 ].
Qed.

End Pro.
