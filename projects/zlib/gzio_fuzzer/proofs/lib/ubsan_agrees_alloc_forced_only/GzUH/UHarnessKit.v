(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage UF_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** GzH/HarnessPro's tactics and cell lemmas, at [usegs]. *)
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
  rw_cells usegs m A (cs1 ++ cs2) ->
  rw_cells usegs m A cs1 /\ rw_cells usegs m (A + Z.of_nat (cells_size cs1)) cs2.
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

Lemma rw_cells_CB_len : forall m A n bs, rw_cells usegs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[W _] _]. cbn in W. tauto. Qed.

Lemma zxb_byte : forall b, 0 <= b < 256 -> bv_unsigned (zxb (Z_to_bv 8 b)) = b.
Proof.
  intros b Hb. unfold zxb.
  assert (E : bv_unsigned (Z_to_bv 8 b) = b).
  { rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. }
  rewrite E. apply unsigned_lit. lia.
Qed.

Lemma bytes_at_firstn : forall m A l k, bytes_at usegs m A (gz_bytes l) -> bytes_at usegs m A (gz_bytes (firstn k l)).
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

Lemma bytes_at_firstn_b : forall m A (bs : list byte) k, bytes_at usegs m A bs -> bytes_at usegs m A (firstn k bs).
Proof.
  intros m A bs k H. rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H as [H _]. exact H.
Qed.

Lemma gz_bytes_app : forall a b, gz_bytes (a ++ b) = gz_bytes a ++ gz_bytes b.
Proof. intros. unfold gz_bytes. apply map_app. Qed.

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

(** Harness patch 03 zero-fills a cell before the copy: the junk the cell's bytes take from it is zeros. *)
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

Lemma zlen_cons1 : forall {A} (x : A) l, zlen (x :: l) = zlen l + 1.
Proof. intros. unfold zlen. cbn [length]. lia. Qed.

(** A branch on literal registers: the arm not taken is refuted by computation. *)
Ltac br_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) =>
      let K := fresh "K" in if_cases K; try (exfalso; vm_compute in K; discriminate K)
  | _ => idtac
  end.

Lemma zxb_wz : forall b, 0 <= b < 256 -> zxb (Z_to_bv 8 b) = Z_to_bv 64 b.
Proof. intros b Hb. apply bv_eq. rewrite zxb_byte by lia. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma gzw_small : forall v, 0 <= v < 2 ^ 64 -> gzw v = Z_to_bv 64 v.
Proof. intros v Hv. unfold gzw. rewrite Z.mod_small by lia. reflexivity. Qed.

(** A C result as the harness tests its sign ([bltz a0] / [bgez a0]). *)
Lemma gzw_signed : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> bv_signed (gzw v) = v.
Proof.
  intros v Hv. rewrite zb_signed. unfold gzw.
  assert (M : 0 <= v mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  rewrite unsigned_lit by lia.
  destruct (Z_lt_le_dec v 0) as [Hn|Hp].
  - replace (v mod 2 ^ 64) with (v + 2 ^ 64) by (apply Z.mod_unique with (-1); lia).
    replace (v + 2 ^ 64 <? 2 ^ 63) with false by (symmetry; apply Z.ltb_ge; lia). lia.
  - rewrite Z.mod_small by lia. replace (v <? 2 ^ 63) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma gzw_sign : forall v, - 2 ^ 63 <= v < 2 ^ 63 ->
  (bv_unsigned (gzw v) < 2 ^ 63 -> 0 <= v) /\ (2 ^ 63 <= bv_unsigned (gzw v) -> v < 0).
Proof.
  intros v Hv. pose proof (gzw_signed v Hv) as S. rewrite zb_signed in S.
  pose proof (bv_unsigned_in_range 64 (gzw v)) as R. unfold bv_modulus in R.
  split; intros H.
  - rewrite (proj2 (Z.ltb_lt _ _) H) in S. lia.
  - rewrite (proj2 (Z.ltb_ge _ _) H) in S. lia.
Qed.

(** A C result tested against 0 ([beqz a0]). *)
Lemma gzw_zero : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> (bv_unsigned (gzw v) = 0 <-> v = 0).
Proof.
  intros v Hv. pose proof (gzw_signed v Hv) as S. rewrite zb_signed in S.
  split; intros H.
  - rewrite H in S. destruct (0 <? 2 ^ 63) eqn:E; [lia | vm_compute in E; discriminate E].
  - subst v. reflexivity.
Qed.

(** The size operand of case 1 ([(b & 15) + 1]) and its cell's 16 bytes. *)
Lemma sz_facts : forall b, 0 <= b < 256 ->
  1 <= Z.land b 15 + 1 <= 16 /\ Z.land (Z.land b 15 + 1 + 15) 48 = 16.
Proof.
  intros b Hb.
  assert (Hall : forallb (fun k => (1 <=? Z.land k 15 + 1) && (Z.land k 15 + 1 <=? 16)
                                   && (Z.land (Z.land k 15 + 1 + 15) 48 =? 16))
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In b (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia. }
  specialize (Hall b Hk). repeat (apply andb_prop in Hall as [Hall ?]).
  rewrite Z.leb_le in *. rewrite Z.eqb_eq in *. lia.
Qed.

(** A case's cell (GzH/HarnessKit's text): the copy of [nn] input bytes, the stack bytes [jr] after it, and the
    NUL at [sz - 1]; its first [sz] bytes are the model's [vla_bytes] for the uninitialized bytes [J]. *)
Lemma cell_vla_bytes : forall (d' : list Z) (msz : Z) (nn : nat) (jr : list byte),
  1 <= msz <= 16 -> Z.of_nat nn = (if zlen d' <? msz then zlen d' else msz - 1) -> length jr = (16 - nn)%nat ->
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
      by (unfold zlen in *; destruct (Z.leb_spec msz (Z.of_nat (length d'))), (Z.ltb_spec (Z.of_nat (length d')) msz);
          lia).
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

(** memcpy at U (GzU/UF_memcpy, 0x2e538) with its addresses and count as plain integers, so its footprint is
    [(D, D + n)] (GzH/MuslSeal's [memcpy_z]). *)
Definition memcpy_post_z (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (D : Z) (n : nat) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(D, D + Z.of_nat n)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' D [CB n src].

Lemma memcpy_z : forall (D S : Z) (n : nat) (src junk : list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  rw_cells usegs m D [CB n junk] ->
  bytes_at usegs m S src ->
  length src = n ->
  bv_unsigned a0 = D -> bv_unsigned a1 = S -> bv_unsigned a2 = Z.of_nat n ->
  (S + Z.of_nat n <= D \/ D + Z.of_nat n <= S)%Z ->
  mem_inv usegs m ->
  evt usegs (memcpy_post_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 D n src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2f040) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros DST SRC LEN H0 H1 H2 SEP MI. subst D S n.
  eapply evt_mono.
  - eapply memcpy_spec_u; [exact SRC | rewrite H2, Nat2Z.id; reflexivity | rewrite H2, Nat2Z.id; exact DST
                           | rewrite H2; exact SEP | exact MI].
  - intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM
                & MI' & RW & _).
    rewrite H2 in MU. rewrite H2, Nat2Z.id in RW.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. auto.
Qed.

(** memset(D, 0, n) at U (musl's memset at 0x2eab8) in [memcpy_z]'s shape (GzH/MuslSeal's [memset_z]): the
    harness's zero-filled cells (harness patch 03).  A statement: the cases that zero a cell take it. *)
Definition memset_post_z (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (D : Z) (n : nat) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(D, D + Z.of_nat n)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' D [CB n (repeat (Z_to_bv 8 0%Z) n)].

Definition memset_z_stmt : Prop :=
  forall (D : Z) (n : nat) (junk : list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  rw_cells usegs m D [CB n junk] ->
  bv_unsigned a0 = D -> bv_unsigned a1 = 0%Z -> bv_unsigned a2 = Z.of_nat n ->
  mem_inv usegs m ->
  evt usegs (memset_post_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 D n m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2f5c0) fc None m (seg_rom usegs)).

Set Default Proof Using "All".

Section Kit.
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
Hypothesis LAWS : env_laws usegs addr env frame client.
(** GzH/HarnessPro's L_fclient and L_csub. *)
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** A stack cell's bytes come in through [h_vla_open] (HarnessPro's VLA_OPEN and VLA_CLOSE, at [usegs]). *)
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

Lemma igb : forall A B (m : M St A) (f : A -> M St B) s Q1 Q ms,
  implM usegs m s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> implM usegs (f a) s' Q ms') ->
  implM usegs (gbind gops m f) s Q ms.
Proof. intros. rewrite GBIND. eapply implM_bind; eauto. Qed.

(** A call whose model is [ret a]: the machine's return is the rest's start, in the same state. *)
Lemma pure_call : forall A B (a : A) (P : M St B) s Q1 Q ms,
  implM usegs (gret gops a) s Q1 ms -> (forall ms', Q1 a s ms' -> implM usegs P s Q ms') -> implM usegs P s Q ms.
Proof. intros A B a P s Q1 Q ms H K. rewrite GRET in H. eapply implM_evt; [exact H | exact K]. Qed.

Lemma gz_room_mono : forall (f : option G) a b, b <= a -> gz_room f a -> gz_room f b.
Proof. intros f a b Hab H g Hg. specialize (H g Hg). lia. Qed.

Lemma room_k : forall (f : option G) (k : nat), croom k f -> hroom k f.
Proof.
  intros f k [H [L _]]. split; [eapply gz_room_mono; [| exact H] | eapply gz_low_mono; [| exact L]].
  - assert (0 <= 2 ^ 32) by (apply Z.pow_nonneg; lia). lia.
  - lia.
Qed.

Lemma room_0 : forall (f : option G) (k : nat), croom k f -> gz_room f 0.
Proof.
  intros f k [H _]. eapply gz_room_mono; [| exact H].
  assert (0 <= 2 ^ 32) by (apply Z.pow_nonneg; lia). assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia). nia.
Qed.

Lemma frame_carry0 : forall c s s' m m' sp A cs,
  frame c s s' m m' sp [] -> rw_cells usegs m A cs -> bv_unsigned sp <= A -> rw_cells usegs m' A cs.
Proof.
  intros c s s' m m' sp A cs FRM H HA.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (rw_cells_agree usegs m m' A cs H). intros x Hx. eapply L_above; [exact FRM | lia | exact I].
Qed.

(** The harness's world across a call that owns [owned r] before and [owned r'] after, writes no client memory,
    and leaves the handle [r'] at [file']: the input still to decode loses its decoded prefix [pre]. *)
Lemma hw_call : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp pre rest s' m' (r' : option G) file',
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) ->
  frame c s s' m m' (wz (bv_unsigned sp0 + -192)) [] ->
  env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s' m' file' r' -> mode_ok r' -> api_ok r' ->
  hworld c s0st m00 lo sp0 tp rsav s' m' r' file' (dp + zlen pre) rest.
Proof.
  intros until file'. intros HW FRM ENV' GZF' MOK' API'.
  destruct HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                  & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGztell) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -192)) = bv_unsigned sp0 + -192) by (apply unsigned_lit; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  destruct (L_fclient _ _ _ _ _ _ _ _ _ FRM CLI ltac:(intros ? ?; exact I)) as [AG CLI'].
  pose proof (bytes_at_agree usegs _ _ _ _ DATA ltac:(unfold gz_bytes; rewrite length_map; exact AG)) as DATA'.
  rewrite gz_bytes_app in DATA'. apply bytes_at_app in DATA' as [_ DATA'].
  unfold gz_bytes at 1 in DATA'. rewrite length_map in DATA'.
  destruct CELLS as ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in FR0; [| rewrite SPU; lia].
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in RTPL; [| rewrite SPU; lia].
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in FRJ; [| rewrite SPU; lia].
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in FR3; [| rewrite SPU; lia].
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in CELL; [| rewrite SPU; lia].
  apply Forall_app in DRNG as [_ DRNG].
  unfold UHarnessDefs.hworld, hcells.
  split; [exact ENV0|]. split.
  { eapply L_ftr; [exact FACC|]. eapply L_fmono; [exact FRM | rewrite SPU; lia | intros ? Hxx; exact Hxx]. }
  split; [exact ENV'|]. split; [exact GZF'|]. split; [exact MOK'|]. split; [exact API'|].
  split; [split; [exists z0, j1; exact FR0 | split; [exact RTPL | split; [exists j2; exact FRJ | split;
           [exact FR3 | split; [exists cb; exact CELL | exact LRS]]]]]|].
  split; [unfold zlen; exact DATA'|].
  split; [exact DRNG|].
  split; [eapply L_csub; [exact CLI' | lia | lia | lia]|].
  repeat split; try lia; assumption.
Qed.

(** The join after a call that ends no call: the handle [r'] at [file'], the decoded bytes [pre] consumed. *)
Lemma join_gen : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp pre rest s' m'
    (r' : option G) file' (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) ->
  frame c s s' m m' (wz (bv_unsigned sp0 + -192)) [] ->
  env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s' m' file' r' -> mode_ok r' -> api_ok r' -> frm0 fc -> hroom k r' ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest (r', false) s'
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file') a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz loop_join) fc None m' (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ENV' GZF' MOK' API' FC ROOM.
  unfold UHarnessDefs.at_join.
  exists file', ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, (wz (dp + zlen pre)), s3v, s4v, s5v, s6v,
    (wz TABLE), (wz (Z.of_nat k)), (wz (zlen rest)), s10v, s11v, t3, t4, t5, t6, F, fc, m'.
  cbn [fst snd].
  split; [exact (hw_call _ _ _ _ _ _ _ _ _ _ _ _ pre rest _ _ _ _ HW FRM ENV' GZF' MOK' API')|].
  split; [exact FC|]. split; [exact ROOM|]. reflexivity.
Qed.

(** The exit after a call whose result ends the call ([goto exit], -1 in s4). *)
Lemma join_stop : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp pre rest s' m'
    (r' : option G) file' (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6
                           : word)
    (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) ->
  frame c s s' m m' (wz (bv_unsigned sp0 + -192)) [] ->
  env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s' m' file' r' -> mode_ok r' -> api_ok r' -> frm0 fc -> hroom k r' ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest (r', true) s'
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file') a0 a1 a2 a3 a4 a5 a6 a7
             s2v s3v (wz (-1)) s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_exit) fc None m' (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ENV' GZF' MOK' API' FC ROOM.
  unfold UHarnessDefs.at_join.
  exists file', ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2v, s3v, (wz (-1)), s5v, s6v, s7v, s8v, s9v, s10v,
    s11v, t3, t4, t5, t6, F, fc, m'.
  cbn [fst snd].
  split; [exact (hw_call _ _ _ _ _ _ _ _ _ _ _ _ pre rest _ _ _ _ HW FRM ENV' GZF' MOK' API')|].
  split; [exact FC|]. split; [exact ROOM|]. reflexivity.
Qed.

(** The join after a call that ends no call: the handle [r'] still at [file], one byte decoded. *)
Lemma join_after : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp b d' s' m'
    (r' : option G) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: d') ->
  frame c s s' m m' (wz (bv_unsigned sp0 + -192)) [] ->
  env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s' m' file r' -> mode_ok r' -> api_ok r' -> frm0 fc -> hroom k r' ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + 1) d' (r', false) s'
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 1)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen d')) s10v s11v t3 t4 t5 t6)
        F (wz loop_join) fc None m' (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ENV' GZF' MOK' API' FC ROOM.
  exact (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp [b] d' s' m' r' file ra t0 t1 t2 a0 a1 a2 a3 a4 a5
           a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 F fc HW FRM ENV' GZF' MOK' API' FC ROOM).
Qed.

(** After an API call ([GzContracts.res_file] and [gz_step]): the handle is still at [file], NULL stays NULL (a
    live handle at [file] is not at 0), its mode stays, and its room shrinks by at most the call's [kk]. *)
Lemma gzf_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f : option G) (r : option G * Z) a0' kk,
  gzf s m file f -> res_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file r s' m' a0' ->
  gz_step f (fst r) kk -> gzf s' m' file (fst r).
Proof.
  intros s m s' m' file f r a0' kk GZ [_ RF] [LIVE _]. revert RF LIVE. destruct (fst r) as [g'|]; intros RF LIVE.
  - exact RF.
  - rewrite (LIVE eq_refl) in GZ. destruct GZ as [R0 _].
    split; [exact R0 | intros g HH; discriminate HH].
Qed.

Lemma live_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) g',
  gzf s m file f -> gzf s' m' file f' -> f' = Some g' -> exists g, f = Some g.
Proof.
  intros s m s' m' file f f' g' GZ GZ' E. destruct f as [g|]; [exists g; reflexivity|].
  exfalso. destruct GZ as [R0 _]. destruct GZ' as [_ B]. destruct (B g' E) as (_ & FP & _).
  unfold gzf_rel in R0. cbn in R0. lia.
Qed.

Lemma hw_mode : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> mode_ok r.
Proof. intros until rest. intros (_ & _ & _ & _ & MOK & _). exact MOK. Qed.

Lemma hw_api : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> api_ok r.
Proof. intros until rest. intros (_ & _ & _ & _ & _ & API & _). exact API. Qed.

Lemma mode_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk,
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> mode_ok f -> mode_ok f'.
Proof.
  intros s m s' m' file f f' kk GZ GZ' [_ STEP] MOK g' Hg'.
  destruct (live_after _ _ _ _ _ _ _ _ GZ GZ' Hg') as [g Hg].
  destruct (STEP g g' Hg Hg') as [EM _]. rewrite EM. exact (MOK g Hg).
Qed.

(** The room above, across a call: [gz_used] grows by at most the call's [kk]. *)
Lemma room_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk a,
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> gz_room f (a + kk) -> a + kk <= POS_MAX ->
  gz_room f' a.
Proof.
  intros s m s' m' file f f' kk a GZ GZ' [_ STEP] ROOM HA g' Hg'.
  destruct (live_after _ _ _ _ _ _ _ _ GZ GZ' Hg') as [g Hg].
  destruct (STEP g g' Hg Hg') as [_ EU]. specialize (ROOM g Hg). unfold gz_used in EU. lia.
Qed.

(** The lower room: [x.pos] drops by at most one below min(0, old) ([gz_step]'s last clause). *)
Lemma low_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk a,
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> gz_low f (a + 1) -> gz_low f' a.
Proof.
  intros s m s' m' file f f' kk a GZ GZ' [_ STEP] LOW g' Hg'.
  destruct (live_after _ _ _ _ _ _ _ _ GZ GZ' Hg') as [g Hg].
  destruct (STEP g g' Hg Hg') as (_ & _ & _ & EL). specialize (LOW g Hg). lia.
Qed.

Lemma hroom_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk (k : nat),
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> 0 <= kk <= 2 ^ 32 ->
  croom k f -> hroom k f'.
Proof.
  intros s m s' m' file f f' kk k GZ GZ' STEP HK [ROOM [LOW KB]]. unfold hroom.
  split; [| exact (low_after _ _ _ _ _ _ _ _ _ GZ GZ' STEP LOW)].
  eapply room_after; [exact GZ | exact GZ' | exact STEP | |].
  - eapply gz_room_mono; [| exact ROOM]. lia.
  - assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
    assert (E62 : POS_MAX = 4611686018427387904) by reflexivity. rewrite ?E61, ?E32, ?E62 in *. lia.
Qed.

(** A handle survives writes that keep its allocations (GzH/HarnessKit's text at [usegs]). *)
Lemma keeps_head : forall m m' (g : G) A n,
  keeps usegs (gz_fp addr dblocks iblocks g) m m' -> addr (g_self g) <= A -> A + n <= addr (g_self g) + GZ_STATE_SIZE ->
  agree_on m m' A n.
Proof.
  intros m m' g A n K H1 H2. eapply keeps_agree_iv; [exact K | | exact H1 | exact H2].
  unfold gz_fp, gz_allocs, fp_of. cbn [map fst snd]. left. reflexivity.
Qed.

Lemma keeps_owned : forall m m' (g : G) pn A n,
  keeps usegs (gz_fp addr dblocks iblocks g) m m' -> In pn (gz_owned dblocks iblocks g) ->
  addr (fst pn) <= A -> A + n <= addr (fst pn) + snd pn -> agree_on m m' A n.
Proof.
  intros m m' g pn A n K Hin H1 H2. eapply keeps_agree_iv; [exact K | | exact H1 | exact H2].
  unfold gz_fp, gz_allocs, fp_of. cbn [map]. right.
  exact (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Hin).
Qed.

Lemma owned_path : forall (g : G), In (fst (g_path g), zlen (snd (g_path g)) + 1) (gz_owned dblocks iblocks g).
Proof. intros g. unfold gz_owned. apply in_or_app. right. left. reflexivity. Qed.

Lemma owned_msg : forall (g : G) p bs, g_msg g = Some (p, bs) -> In (p, zlen bs + 1) (gz_owned dblocks iblocks g).
Proof.
  intros g p bs E. unfold gz_owned. apply in_or_app. right. right. apply in_or_app. left. rewrite E. left.
  reflexivity.
Qed.

Lemma owned_in : forall (g : G) p, g_size g <> 0 -> b_ptr (g_in g) = Some p ->
  In (p, zlen (b_data (g_in g))) (gz_owned dblocks iblocks g).
Proof.
  intros g p Hs E. unfold gz_owned. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  apply in_or_app. left. apply in_or_app. left. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma owned_out : forall (g : G) p, g_size g <> 0 -> b_ptr (g_out g) = Some p ->
  In (p, zlen (b_data (g_out g))) (gz_owned dblocks iblocks g).
Proof.
  intros g p Hs E. unfold gz_owned. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  apply in_or_app. left. apply in_or_app. right. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma owned_z : forall (g : G) pn, In pn (z_allocs dblocks iblocks g) -> In pn (gz_owned dblocks iblocks g).
Proof. intros g pn H. unfold gz_owned. apply in_or_app. right. right. apply in_or_app. right. exact H. Qed.

Lemma zlen_gz_bytes : forall l, Z.of_nat (length (gz_bytes l)) = zlen l.
Proof. intros l. unfold gz_bytes, zlen. rewrite length_map. reflexivity. Qed.

Lemma zlen_snoc0 : forall (l : list Z), zlen (l ++ [0]) = zlen l + 1.
Proof. intros l. unfold zlen. rewrite length_app. cbn [length]. lia. Qed.

Lemma gz_rel_keep : forall m m' (g : G),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m (addr (g_self g)) g ->
  src_ok g -> keeps usegs (gz_fp addr dblocks iblocks g) m m' ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g.
Proof.
  intros m m' g ZRDK ZRIK REL SRC K.
  destruct REL as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                   & p1 & p2 & HEAD & ZS & FIELDS & MEM & ZST & DISJ & RNG).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  destruct FIELDS as (FIN & FOUT & FNXT & FRD & FWR & FSK & FNI & FCL).
  destruct MEM as (MIN & MOUT & MSRC & MPATH & MMSG).
  split; [|split; [|split; [|split; [|split]]]].
  - eapply rw_cells_agree; [exact HEAD|]. rewrite gz_head_size.
    apply keeps_head with (g := g); [exact K | lia | unfold GZ_STATE_SIZE; lia].
  - eapply rw_cells_agree; [exact ZS|]. rewrite zs_head_size.
    apply keeps_head with (g := g);
      [exact K | unfold GZ_OFF_STRM; lia | unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia].
  - exact (conj FIN (conj FOUT (conj FNXT (conj FRD (conj FWR (conj FSK (conj FNI FCL))))))).
  - split; [|split; [|split; [|split]]].
    + intros Hs. destruct (FIN Hs) as (p & Ep & ->). eapply u8arr_agree; [exact (MIN Hs)|].
      rewrite zlen_gz_bytes. apply (keeps_owned m m' g _ _ _ K (owned_in g p Hs Ep)); cbn [fst snd]; lia.
    + intros Hl. destruct (FOUT Hl) as (p & Ep & ->). eapply u8arr_agree; [exact (MOUT Hl)|].
      rewrite zlen_gz_bytes. apply (keeps_owned m m' g _ _ _ K (owned_out g p (proj1 Hl) Ep)); cbn [fst snd]; lia.
    + intros Ha. destruct (SRC Ha) as [off Eoff]. specialize (MSRC Ha). rewrite Eoff in MSRC |- *. exact MSRC.
    + eapply u8arr_agree; [exact MPATH|]. rewrite zlen_gz_bytes, zlen_snoc0.
      apply (keeps_owned m m' g _ _ _ K (owned_path g)); cbn [fst snd]; lia.
    + intros p bs Em. eapply u8arr_agree; [exact (MMSG p bs Em)|]. rewrite zlen_gz_bytes, zlen_snoc0.
      apply (keeps_owned m m' g _ _ _ K (owned_msg g p bs Em)); cbn [fst snd]; lia.
  - unfold gz_zstate in *. revert ZST. destruct (s_z (g_strm g)) as [|d|i] eqn:EZ; intros ZST.
    + destruct ZST as [j Zj]. exists j. eapply rw_cells_agree; [exact Zj|].
      apply keeps_head with (g := g); [exact K | unfold GZ_OFF_STRM, ZSTREAM_PUB; lia |].
      cbn [cells_size csize Nat.add]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + destruct ZST as (Z1 & Z2 & Z3). split; [|split; assumption].
      apply (ZRDK _ m m' _ d Z1). eapply keeps_sub; [exact K|].
      apply not_outside_sub. apply Forall_cons.
      * exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split.
        { unfold gz_fp, gz_allocs, fp_of. cbn [map fst snd]. left. reflexivity. }
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      * apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        unfold gz_fp, gz_allocs, fp_of. cbn [map]. right.
        apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))).
        apply owned_z. unfold z_allocs. rewrite EZ. exact Hpn.
    + destruct ZST as (Z1 & Z2 & Z3). split; [|split; assumption].
      apply (ZRIK m m' _ i Z1). eapply keeps_sub; [exact K|].
      apply not_outside_sub. apply Forall_cons.
      * exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split.
        { unfold gz_fp, gz_allocs, fp_of. cbn [map fst snd]. left. reflexivity. }
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      * apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        unfold gz_fp, gz_allocs, fp_of. cbn [map]. right.
        apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))).
        apply owned_z. unfold z_allocs. rewrite EZ. exact Hpn.
  - split; assumption.
Qed.

Lemma gzf_keep : forall (s : St) (m m' : mem) file (f : option G),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzf s m file f -> api_ok f -> keeps usegs (fp_of addr (owned f)) m m' -> gzf s m' file f.
Proof.
  intros s m m' file f ZRDK ZRIK [REL OK] API K. split; [|exact OK].
  destruct f as [g|]; [|exact REL].
  destruct REL as [-> REL]. split; [reflexivity|].
  apply (gz_rel_keep m m' g ZRDK ZRIK REL); [exact (proj1 (API g eq_refl)) | exact K].
Qed.

(** The harness's own writes on the free stack (a case's cell) leave the handle alone. *)
Lemma gzf_local : forall c (s : St) (m m1 : mem) file (r : option G) (sp0 tp : word) lo,
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  env c s m (owned r) (wz (bv_unsigned sp0 + -192)) tp lo -> gzf s m file r -> api_ok r ->
  munch [(lo, bv_unsigned sp0 + -192)] m m1 -> wmono usegs m m1 -> 0 <= bv_unsigned sp0 + -192 ->
  gzf s m1 file r.
Proof.
  intros c s m m1 file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM SP.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  eapply gzf_keep; [exact ZRDK | exact ZRIK | exact GZF | exact API |].
  apply (munch_keeps usegs _ _ _ _ MU WM).
  pose proof LAWS as (_ & _ & L_sep & _).
  pose proof (L_sep _ _ _ _ _ _ _ ENV) as SEP. rewrite unsigned_lit in SEP by lia.
  exact (outside_one_of _ _ _ SEP).
Qed.

Lemma cells_size_map_C8k : forall l, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity|]. rewrite IH. lia. Qed.

(** The world at the case's start, for its call: the handle, the stack bound, the alignment. *)
Lemma hw_call_pre : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest (fn : gz_fn),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest ->
  env c s m (owned r) (wz (bv_unsigned sp0 + -192)) tp lo /\ gzf s m file r
  /\ lo <= bv_unsigned (wz (bv_unsigned sp0 + -192)) - stack_of fn
  /\ bv_unsigned (wz (bv_unsigned sp0 + -192)) mod 16 = 0.
Proof.
  intros until fn. intros (ENV0 & FACC & ENV & GZF & _ & _ & _ & _ & _ & _ & _ & _ & _ & LO & AL & SPB).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK fn) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit by lia.
  split; [exact ENV|]. split; [exact GZF|]. split; [lia|]. Z.div_mod_to_equations. lia.
Qed.

(** The world unchanged: a leaf call that touches no memory. *)
Lemma join_same : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp b d'
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: d') -> frm0 fc ->
  croom k r ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen (b :: d') - zlen d') d' (r, false) s
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 1)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen d')) s10v s11v t3 t4 t5 t6)
        F (wz loop_join) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof HW as (_ & _ & ENV & GZF & MOK & API & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & L_frefl & _).
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | apply L_frefl | exact ENV | exact GZF | exact MOK | exact API | exact FRM
                     | exact (room_k _ _ ROOM)].
Qed.

End Kit.
