
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 9 lemmas that no proof uses are taken out; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_dkit Z_adler32 Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma land_ones64 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Ltac br_norm K := zify_cond K; rewrite ?unsigned_lit in K by lia; rewrite ?land_ones64 in K by lia.
Ltac br_true := let K := fresh "K" in if_cases K; br_norm K; [clear K | exfalso; lia].
Ltac br_false := let K := fresh "K" in if_cases K; br_norm K; [exfalso; lia | clear K].
Ltac br_cases K := if_cases K; br_norm K.

Definition PC_AZ_FIN : Z := 0x1a474.
Definition PC_AZ_MOD : Z := 0x1a430.
Definition PC_AZ_TAIL : Z := 0x1a410.
Definition PC_AZ_TAIL1 : Z := 0x1a414.
Definition PC_AZ_BYTES : Z := 0x1a418.
Definition PC_AZ_DO16 : Z := 0x1a344.
Definition PC_AZ_NMAX : Z := 0x1a208.
Definition PC_AZ_IN16 : Z := 0x1a21c.
Definition PC_AZ_SHORT : Z := 0x1a14c.

Definition az_frame (s0 s1 s2 : word) (j : list byte) : list cell := [CB 8 j; C8 s2; C8 s1; C8 s0].

Definition az_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v lo : Z) (m0 : mem) : machine_state -> Prop := adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v lo m0.

Lemma shl16_small : forall b, 0 <= b < 2 ^ 48 -> b ≪ 16 mod 18446744073709551616 = b * 2 ^ 16.
Proof. intros b Hb. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. lia. Qed.

Ltac az_magic MI :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    let bs := eval vm_compute in (option.default [] (image_bytes psegs 0x10690 8)) in
    let RO := fresh "ROM" in
    assert (RO : ro_cells psegs mm 0x10690 [CB (length bs) bs])
      by (apply ro_cells_image; [exact MI| vm_compute; reflexivity| lia| cbn; lia]);
    cbn [length] in RO end.

Definition azq (x : Z) : Z := Z.shiftr (x * 4223091239536077) 64.

Lemma az_red_core : forall x, 0 <= x < RLIM ->
  x - Z.shiftr (Z.shiftr (x - azq x) 1 + azq x) 15 * 65521 = x mod ABASE.
Proof.
  intros x Hx. pose proof (RT_div x Hx) as E. unfold RT, RH, RD, RQ, AMAGIC_IMAGE in E. unfold azq.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in E.
  rewrite (Z.add_comm (Z.shiftr (x - _) 1)). rewrite E.
  rewrite (Z.mod_eq x ABASE) by (unfold ABASE; lia). unfold ABASE. lia.
Qed.

Lemma az_red1 : forall x, 0 <= x < RLIM ->
  x - (Z.shiftr ((Z.shiftr (x - (azq x) mod 18446744073709551616) 1 + azq x) mod 18446744073709551616) 15 * 65521) mod 18446744073709551616
  = x mod ABASE.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx) as Q. pose proof (RH_bound x Hx) as R. pose proof (RT_bound x Hx) as T.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Q, R, T. change (983265 * 4294967296 + 221234637) with 4223091239536077 in Q, R, T.
  fold (azq x) in Q, R, T. rewrite (Z.add_comm (azq x)) in T. unfold RLIM in *.
  rewrite (Z.mod_small (azq x)) by lia.
  rewrite (Z.mod_small (Z.shiftr (x - azq x) 1 + azq x)) by lia.
  rewrite (Z.mod_small (_ * 65521)) by lia.
  apply az_red_core. unfold RLIM. lia.
Qed.

Lemma az_red2 : forall x, 0 <= x < RLIM ->
  x - Z.shiftr ((Z.shiftr (x - (azq x) mod 18446744073709551616) 1 + azq x) mod 18446744073709551616) 15 * 65521
  = x mod ABASE.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx) as Q. pose proof (RH_bound x Hx) as R. pose proof (RT_bound x Hx) as T.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Q, R, T. change (983265 * 4294967296 + 221234637) with 4223091239536077 in Q, R, T.
  fold (azq x) in Q, R, T. rewrite (Z.add_comm (azq x)) in T. unfold RLIM in *.
  rewrite (Z.mod_small (azq x)) by lia.
  rewrite (Z.mod_small (Z.shiftr (x - azq x) 1 + azq x)) by lia.
  apply az_red_core. unfold RLIM. lia.
Qed.

Lemma bZ_cons : forall c d, bZ (c :: d) = bv_unsigned c :: bZ d.
Proof. reflexivity. Qed.

Lemma Forall_bZ : forall d, Forall (fun b => 0 <= b < 256) (bZ d).
Proof.
  induction d as [|c d IH]; [constructor|]. rewrite bZ_cons. constructor; [|exact IH].
  pose proof (bv_unsigned_in_range 8 c) as R. change (bv_modulus 8) with 256 in R. lia.
Qed.

Lemma adl_bnd : forall d u v U V N, 0 <= u <= U -> 0 <= v <= V -> Z.of_nat (length d) <= N ->
  0 <= fst (adl_raw (bZ d) u v) <= U + 255 * N /\ 0 <= snd (adl_raw (bZ d) u v) <= V + N * (U + 255 * N).
Proof.
  intros d u v U V N Hu Hv HN.
  destruct (adl_raw_bound (bZ d) u v (Forall_bZ d) ltac:(lia) ltac:(lia)) as [H1 H2]. rewrite bZ_length in H1, H2.
  set (n := Z.of_nat (length d)) in *. assert (Hn : 0 <= n <= N) by lia.
  assert (M1 : 255 * n <= 255 * N) by lia.
  assert (M2 : n * (u + 255 * n) <= N * (U + 255 * N)) by (apply Z.mul_le_mono_nonneg; lia).
  lia.
Qed.

Ltac get_x13 R := lazymatch R with TNode (TNode _ (Some _) (TNode _ (Some _) (TNode _ (Some ?v) _))) None _ => v end.
Ltac get_x14 R := lazymatch R with TNode _ None (TNode _ (Some _) (TNode _ (Some _) (TNode _ (Some ?v) _))) => v end.
Lemma TNode_eq3 : forall {A} (l l' r r' : tree A) (v v' : option A),
  l = l' -> v = v' -> r = r' -> TNode l v r = TNode l' v' r'.
Proof. intros; subst; reflexivity. Qed.
Lemma Some_eq1 : forall {A} (x y : A), x = y -> Some x = Some y.
Proof. intros; subst; reflexivity. Qed.
Lemma wz_eq1 : forall x y, x = y -> wz x = wz y.
Proof. intros; subst; reflexivity. Qed.
Lemma MS_eq2 : forall r r' (F : bvmap 5 word) (pc pc' : word) (fc : bv 32) rv (m : mem) ro,
  r = r' -> pc = pc' -> MS r F pc fc rv m ro = MS r' F pc' fc rv m ro.
Proof. intros; subst; reflexivity. Qed.

Ltac zreg_eq :=
  lazymatch goal with
  | |- ?x = ?y =>
      first [ constr_eq x y; reflexivity
            | is_evar x; reflexivity
            | is_evar y; reflexivity
            | lazymatch goal with
              | |- MS _ _ _ _ _ _ _ = MS _ _ _ _ _ _ _ => apply MS_eq2; zreg_eq
              | |- TNode _ _ _ = TNode _ _ _ => apply TNode_eq3; zreg_eq
              | |- Some _ = Some _ => apply Some_eq1; zreg_eq
              | |- Z_to_bv _ _ = Z_to_bv _ _ => apply wz_eq1;
                   first [ lia
                         | lazymatch goal with |- ?u = ?v => is_Zlit u; first [is_Zlit v | unfold v] end; reflexivity
                         | cbn [fst snd adl_raw map bZ app]; lia ]
              | |- mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ => unfold mkR; zreg_eq
              | |- _ = mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => unfold mkR; zreg_eq
              end ]
  end.

Ltac set_acc A B :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    let va := get_x14 R in let vb := get_x13 R in
    replace va with (wz A) by (cbn [bZ map adl_raw fst snd]; f_equal; lia);
    replace vb with (wz B) by (cbn [bZ map adl_raw fst snd]; f_equal; lia) end.

Ltac az_rd BY p i :=
  let RD := fresh "RD" in
  pose proof (u8ro_read psegs _ p _ i _ (wa (p + i)) BY eq_refl ltac:(lia) eq_refl) as RD;
  try (replace (p + 0) with p in RD by lia).

Lemma firstn_blk : forall (q : nat) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (d : list byte),
  firstn (S q * 16) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::d)
  = [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15] ++ firstn (q * 16) d.
Proof. reflexivity. Qed.
Lemma firstn_blk0 : forall (d : list byte), firstn (0 * 16) d = [].
Proof. reflexivity. Qed.
Lemma bZ_app : forall xs ys, bZ (xs ++ ys) = bZ xs ++ bZ ys.
Proof. intros. unfold bZ. apply map_app. Qed.
