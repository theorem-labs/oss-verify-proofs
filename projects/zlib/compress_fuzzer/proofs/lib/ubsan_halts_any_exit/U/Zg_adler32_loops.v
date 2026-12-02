                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_adler32.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_dkit Z_ukit Z_adler32 Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Zg_adler32_loops: the encoded 1.3.1 proofs, dropped with them *)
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

Definition PC_AZ_FIN : Z := 0x1aff4.
Definition PC_AZ_MOD : Z := 0x1afac.
Definition PC_AZ_TAIL : Z := 0x1af88.
Definition PC_AZ_TAIL1 : Z := 0x1af8c.
Definition PC_AZ_BYTES : Z := 0x1af90.
Definition PC_AZ_DO16 : Z := 0x1ae74.
Definition PC_AZ_NMAX : Z := 0x1acbc.
Definition PC_AZ_IN16 : Z := 0x1acd4.
Definition PC_AZ_SHORT : Z := 0x1abb8.
Definition AZ_TRAP : Z := 0x1b038.

Definition az_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition az_frame (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) : list cell := CB 24 j :: az_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

Definition az_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v lo : Z) (m0 : mem) : machine_state -> Prop := adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v lo m0.

Lemma shl16_small : forall b, 0 <= b < 2 ^ 48 -> b ≪ 16 mod 18446744073709551616 = b * 2 ^ 16.
Proof. intros b Hb. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. lia. Qed.

Ltac az_epilogue FR STK sp := do 14 zs; release_frame FR STK (bv_unsigned sp); zs.

Lemma az_fin : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (q1 t0 t1 t2 q8 q9 q10 q11 q12 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (a b lo : Z) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -128) (az_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j) ->
  stk usegs m lo (bv_unsigned sp + -128) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
  0 <= a < 2^16 -> 0 <= b < 2^16 ->
  mem_inv usegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono usegs m0 m ->
  evt usegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z.lor (b * 2 ^ 16) a) lo m0)
    (MS (mkR q1 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 q8 q9 q10 q11 q12 (wz b) (wz a) q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_FIN) fc None m (seg_rom usegs)).
Proof.
  intros until j. intros FR STK LO SP63 Ha Hb MI MU WM.
  unfold PC_AZ_FIN, az_frame, az_saved in *.
  do 2 zs. rewrite shl16_small by lia.
  do 14 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold az_post, adler32_postS. do 14 eexists. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact STK].
Qed.

Ltac az_magic MI :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    let bs := eval vm_compute in (option.default [] (image_bytes usegs 0x10690 8)) in
    let RO := fresh "ROM" in
    assert (RO : ro_cells usegs mm 0x10690 [CB (length bs) bs])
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
  pose proof (u8ro_read usegs _ p _ i _ (wa (p + i)) BY eq_refl ltac:(lia) eq_refl) as RD;
  try (replace (p + 0) with p in RD by lia).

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

Lemma az_bytes : forall (d : list byte) (ra sp gp tp t0 t1 t2 q8 q9 x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b e l : Z),
  e = p + Z.of_nat (length d) -> l = Z.of_nat (length d) ->
  bytes_at usegs m p d -> d <> [] -> 0 <= p -> p + Z.of_nat (length d) < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists x15', ms' = MS (mkR ra sp gp tp t0 t1 t2 q8 q9 (wz (-1)) (wz e) (wz 0)
                   (wz (snd (adl_raw (bZ d) a b))) (wz (fst (adl_raw (bZ d) a b))) x15' q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
               F (wz PC_AZ_MOD) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 q8 q9 (wz (-1)) (wz p) (wz l) (wz b) (wz a) x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_BYTES) fc None m (seg_rom usegs)).
Proof.
  induction d as [|c d IH]; intros until l; intros He Hln BY NE Hp Hl MI; [congruence|].
  cbn [length] in Hl, BY, He, Hln |- *. rewrite Nat2Z.inj_succ in *.
  pose proof (u8ro_read usegs m p (c :: d) 0 c (wa (p + 0)) BY eq_refl ltac:(lia) eq_refl) as RD.
  replace (p + 0) with p in RD by lia.
  assert (BY' : bytes_at usegs m (p + 1) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. exact (proj2 BY). }
  unfold PC_AZ_BYTES. zs. br_false. zs. zs. zs. zs. zs.
  replace (wz (a + bv_unsigned c + b)) with (wz (b + (a + bv_unsigned c))) by (f_equal; lia).
  rewrite bZ_cons, adl_raw_cons.
  destruct d as [|c2 d2].
  - cbn [length] in *. zs. br_false.
    apply evt_done. eexists. cbn [bZ map adl_raw fst snd]. zreg_eq.
  - pose proof (Nat2Z.is_nonneg (length d2)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_true.
    apply IH; [lia | lia | exact BY' | discriminate | lia | lia | exact MI].
Qed.

Lemma az_mod : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (q1 t0 t1 t2 q8 q9 q10 q11 q12 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (a b lo : Z) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -128) (az_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j) ->
  stk usegs m lo (bv_unsigned sp + -128) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
  0 <= a < RLIM -> 0 <= b < RLIM ->
  mem_inv usegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono usegs m0 m ->
  evt usegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE)) lo m0)
    (MS (mkR q1 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 q8 q9 q10 q11 q12 (wz b) (wz a) q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_MOD) fc None m (seg_rom usegs)).
Proof.
  intros until j. intros FR STK LO SP63 Ha Hb MI MU WM.
  unfold PC_AZ_MOD, RLIM in *. az_magic MI.
  pose proof (RQ_bound a Ha) as Qa. pose proof (RQ_bound b Hb) as Qb.
  pose proof (RH_bound a Ha) as Ha2. pose proof (RH_bound b Hb) as Hb2.
  pose proof (RT_bound a Ha) as Ta. pose proof (RT_bound b Hb) as Tb.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Qa, Qb, Ha2, Hb2, Ta, Tb.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in *.
  do 18 zs. fold (azq a) (azq b). rewrite ?az_red1, ?az_red2 by (unfold RLIM; lia).
  pose proof (Z.mod_pos_bound a ABASE ltac:(unfold ABASE; lia)) as Ma. pose proof (Z.mod_pos_bound b ABASE ltac:(unfold ABASE; lia)) as Mb.
  unfold ABASE in Ma, Mb.
  eapply az_fin; first [exact FR | exact STK | exact LO | exact SP63 | exact MI | exact MU | exact WM | unfold ABASE; lia].
Qed.

Lemma az_tail1 : forall (d : list byte) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (q1 t0 t1 t2 q8 q9 q10 x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (p a b lo : Z) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -128) (az_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j) ->
  stk usegs m lo (bv_unsigned sp + -128) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
  bytes_at usegs m p d -> d <> [] -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^63 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv usegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono usegs m0 m ->
  evt usegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR q1 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 q8 q9 q10 (wz p) (wz (Z.of_nat (length d))) (wz b) (wz a) x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_TAIL1) fc None m (seg_rom usegs)).
Proof.
  intros until j. intros FR STK LO SP63 BY NE LE Hp Hl Ha Hb MI MU WM.
  destruct (adl_bnd d a b (2^32) (2^39) 15 ltac:(lia) ltac:(lia) LE) as [B1 B2].
  unfold PC_AZ_TAIL1. zs.
  eapply evt_cut.
  { eapply evt_eq; [ | eapply az_bytes with (e := p + Z.of_nat (length d)) (l := Z.of_nat (length d)) (p := p) (a := a) (b := b);
      [reflexivity | reflexivity | exact BY | exact NE | lia | lia | exact MI]]. reflexivity. }
  intros ms' (x15' & ->).
  eapply az_mod; first [exact FR | exact STK | exact LO | exact SP63 | (unfold RLIM; lia) | exact MI | exact MU | exact WM].
Qed.

Lemma az_tail : forall (d : list byte) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (q1 t0 t1 t2 q8 q9 q10 x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (p a b lo : Z) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -128) (az_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j) ->
  stk usegs m lo (bv_unsigned sp + -128) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
  bytes_at usegs m p d -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^63 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv usegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono usegs m0 m ->
  evt usegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR q1 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 q8 q9 q10 (wz p) (wz (Z.of_nat (length d))) (wz b) (wz a) x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_TAIL) fc None m (seg_rom usegs)).
Proof.
  intros until j. intros FR STK LO SP63 BY LE Hp Hl Ha Hb MI MU WM.
  unfold PC_AZ_TAIL. destruct d as [|c d].
  - cbn [length Z.of_nat]. zs. br_true. cbn [bZ map adl_raw fst snd].
    eapply az_mod; first [exact FR | exact STK | exact LO | exact SP63 | (unfold RLIM; lia) | exact MI | exact MU | exact WM].
  - assert (Hpos : Z.of_nat (length (c :: d)) <> 0) by (cbn [length]; rewrite Nat2Z.inj_succ; lia).
    zs. br_false.
    eapply az_tail1; first [exact FR | exact STK | exact LO | exact SP63 | exact BY | (intro H; discriminate) | exact LE | exact Hp | exact Hl | exact Ha | exact Hb | exact MI | exact MU | exact WM].
Qed.



Lemma bZ_app : forall xs ys, bZ (xs ++ ys) = bZ xs ++ bZ ys.
Proof. intros. unfold bZ. apply map_app. Qed.



Lemma az_blk16_ub : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (q1 sp' gp tp q22 q23 q24 q25 q26 q27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b n : Z),
  bytes_at usegs m p (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  0 <= p -> p + 16 < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists q23' q24' q25',
      ms' = MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) (wz (p + 16)) (wz (n - 16))
                   (wz (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)))
                   (wz (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)))
                   (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) (wz 15) (wz (p + 16)) q23' q24' q25' q26 q27 (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
               F (wz 0x1af80) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) (wz p) (wz n) (wz b) (wz a)
             (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) (wz 15) q22 q23 q24 q25 q26 q27 (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
        F (wz 0x1ae74) fc None m (seg_rom usegs)).
Proof.
  intros until n. intros BY Hp Hl MI. cbv zeta.
  az_rd BY p 0. az_rd BY p 1. az_rd BY p 2. az_rd BY p 3. az_rd BY p 4. az_rd BY p 5. az_rd BY p 6. az_rd BY p 7.
  az_rd BY p 8. az_rd BY p 9. az_rd BY p 10. az_rd BY p 11. az_rd BY p 12. az_rd BY p 13. az_rd BY p 14. az_rd BY p 15.
  zs. br_false.
  do 15 (zs; br_false).
  do 51 zs. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 3 eexists. zreg_eq.
Qed.

Lemma firstn_blk : forall (q : nat) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (d : list byte),
  firstn (S q * 16) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::d)
  = [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15] ++ firstn (q * 16) d.
Proof. reflexivity. Qed.
Lemma firstn_blk0 : forall (d : list byte), firstn (0 * 16) d = [].
Proof. reflexivity. Qed.
Lemma adl_raw_app_bZ : forall (X Y : list byte) (a b : Z),
  adl_raw (bZ (X ++ Y)) a b = adl_raw (bZ Y) (fst (adl_raw (bZ X) a b)) (snd (adl_raw (bZ X) a b)).
Proof.
  induction X as [|x X IH]; intros Y a b.
  - reflexivity.
  - cbn [app]. rewrite !bZ_cons, !adl_raw_cons. rewrite IH. reflexivity.
Qed.
Lemma bytes_rest16 : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte) (m : mem) (p : Z),
  bytes_at usegs m p (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  bytes_at usegs m (p + 16) rest.
Proof.
  intros c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 rest m p H.
  change (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) with ([c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15] ++ rest) in H.
  apply bytes_at_app in H. destruct H as [_ H].
  replace (p + Z.of_nat (length [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15])) with (p + 16) in H by reflexivity.
  exact H.
Qed.

Lemma az_do16 : forall (q : nat) (d : list byte)
    (q1 sp' gp tp q22 q23 q24 q25 q26 q27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b n : Z),
  bytes_at usegs m p d -> (1 <= q)%nat -> 16 * Z.of_nat q <= Z.of_nat (length d) -> Z.of_nat (length d) = n -> n < 16 * Z.of_nat q + 16 ->
  0 <= p -> p + n < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists q23' q24' q25',
      ms' = MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) (wz (p + 16 * Z.of_nat q)) (wz (n - 16 * Z.of_nat q))
                   (wz (snd (adl_raw (bZ (firstn (q * 16) d)) a b))) (wz (fst (adl_raw (bZ (firstn (q * 16) d)) a b)))
                   (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) (wz 15) (wz (p + 16 * Z.of_nat q)) q23' q24' q25' q26 q27 (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
               F (wz 0x1af84) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) (wz p) (wz n) (wz b) (wz a)
             (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) (wz 15) q22 q23 q24 q25 q26 q27 (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
        F (wz PC_AZ_DO16) fc None m (seg_rom usegs)).
Proof.
  induction q as [|q IH]; intros until n; intros BY Hq Hlen Hn HN Hp Hpn MI.
  - lia.
  - destruct q as [|k].
    + subst n.
      do 16 (destruct d as [|? d]; [cbn [length Z.of_nat] in Hlen; lia |]).
      rewrite firstn_blk, firstn_blk0, app_nil_r.
      eapply evt_cut.
      { eapply az_blk16_ub; [exact BY | lia | lia | exact MI]. }
      intros ms' (q23' & q24' & q25' & ->).
      zs. br_false.
      apply evt_done. do 3 eexists. zreg_eq.
    + do 16 (destruct d as [|? d]; [cbn [length Z.of_nat] in Hlen; lia |]).
      cbn [length] in Hn, Hlen, HN, Hpn. rewrite ?Nat2Z.inj_succ in Hn, Hlen, HN, Hpn.
      rewrite firstn_blk, adl_raw_app_bZ.
      eapply evt_cut.
      { eapply az_blk16_ub; [exact BY | lia | lia | exact MI]. }
      intros ms' (q23' & q24' & q25' & ->).
      zs. br_true.
      eapply evt_mono.
      { eapply IH; [ exact (bytes_rest16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY) | lia | lia | lia | lia | lia | lia | exact MI ]. }
      intros ms' H; cbv beta in H; destruct H as (x & y & z & E). exists x, y, z. rewrite E. zreg_eq.
Qed.

Lemma swrap_k1 : forall k, -347 <= k <= -1 -> bv_swrap 32 (k mod 18446744073709551616 + 1) = k + 1.
Proof.
  intros k Hk.
  assert (E : k mod 18446744073709551616 = k + 18446744073709551616).
  { replace k with ((k + 18446744073709551616) + (-1) * 18446744073709551616) at 1 by ring.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  rewrite E.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma az_iblk16_ub : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (q1 sp' gp tp q11 q12 q21 q22 q23 q24 q25 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b k : Z),
  -347 <= k <= -1 ->
  bytes_at usegs m p (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  0 <= p -> p + 16 < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists q1' q21' q22' q25',
      ms' = MS (mkR q1' sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12
                   (wz (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)))
                   (wz (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)))
                   (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21' q22' q23 q24 q25' (wz (p + 16)) (wz (k + 1)) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
               F (wz 0x1addc) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12 (wz b) (wz a)
             (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21 q22 q23 q24 q25 (wz p) (wz k) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
        F (wz 0x1acd4) fc None m (seg_rom usegs)).
Proof.
  intros until k. intros Hk BY Hp Hl MI. cbv zeta.
  az_rd BY p 0. az_rd BY p 1. az_rd BY p 2. az_rd BY p 3. az_rd BY p 4. az_rd BY p 5. az_rd BY p 6. az_rd BY p 7.
  az_rd BY p 8. az_rd BY p 9. az_rd BY p 10. az_rd BY p 11. az_rd BY p 12. az_rd BY p 13. az_rd BY p 14. az_rd BY p 15.
  zs. br_false.
  do 15 (zs; br_false).
  do 50 zs. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 4 eexists. rewrite swrap_k1 by lia. zreg_eq.
Qed.

Lemma az_in16_k : forall (j : nat) (d : list byte)
    (q1 sp' gp tp q11 q12 q21 q22 q23 q24 q25 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b k : Z),
  k = - Z.of_nat j -> bytes_at usegs m p d -> (1 <= j <= 347)%nat -> 16 * Z.of_nat j <= Z.of_nat (length d) ->
  0 <= p -> p + Z.of_nat (length d) < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists q1' q21' q22' q25',
      ms' = MS (mkR q1' sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12
                   (wz (snd (adl_raw (bZ (firstn (j * 16) d)) a b))) (wz (fst (adl_raw (bZ (firstn (j * 16) d)) a b)))
                   (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21' q22' q23 q24 q25' (wz (p + 16 * Z.of_nat j)) (wz 0) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
               F (wz 0x1ade0) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12 (wz b) (wz a)
             (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21 q22 q23 q24 q25 (wz p) (wz k) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
        F (wz PC_AZ_IN16) fc None m (seg_rom usegs)).
Proof.
  induction j as [|j IH]; intros until k; intros Hk BY Hj Hlo Hp Hl MI.
  - lia.
  - destruct j as [|j'].
    + subst k.
      do 16 (destruct d as [|? d]; [cbn [length Z.of_nat] in Hlo; lia |]).
      rewrite firstn_blk, firstn_blk0, app_nil_r.
      eapply evt_cut.
      { eapply az_iblk16_ub; [lia | exact BY | lia | lia | exact MI]. }
      intros ms' (q1' & q21' & q22' & q25' & ->).
      zs. br_false.
      apply evt_done. do 4 eexists. zreg_eq.
    + do 16 (destruct d as [|? d]; [cbn [length Z.of_nat] in Hlo; lia |]).
      cbn [length] in Hk, Hlo, Hl. rewrite !Nat2Z.inj_succ in Hk, Hlo, Hl.
      rewrite firstn_blk, adl_raw_app_bZ.
      eapply evt_cut.
      { eapply az_iblk16_ub; [lia | exact BY | lia | lia | exact MI]. }
      intros ms' (q1' & q21' & q22' & q25' & ->).
      zs. br_true.
      eapply evt_mono.
      { eapply IH; [ lia | exact (bytes_rest16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY) | lia | lia | lia | lia | exact MI ]. }
      intros ms' H; cbv beta in H; destruct H as (x & y & z & w & E). exists x, y, z, w. rewrite E. zreg_eq.
Qed.

Lemma az_in16 : forall (j : nat) (d : list byte)
    (q1 sp' gp tp q11 q12 q21 q22 q23 q24 q25 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b : Z),
  bytes_at usegs m p d -> (1 <= j <= 347)%nat -> 16 * Z.of_nat j <= Z.of_nat (length d) ->
  0 <= p -> p + Z.of_nat (length d) < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists q1' q21' q22' q25',
      ms' = MS (mkR q1' sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12
                   (wz (snd (adl_raw (bZ (firstn (j * 16) d)) a b))) (wz (fst (adl_raw (bZ (firstn (j * 16) d)) a b)))
                   (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21' q22' q23 q24 q25' (wz (p + 16 * Z.of_nat j)) (wz 0) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
               F (wz 0x1ade0) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12 (wz b) (wz a)
             (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21 q22 q23 q24 q25 (wz p) (wz (- Z.of_nat j)) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
        F (wz PC_AZ_IN16) fc None m (seg_rom usegs)).
Proof.
  intros j d q1 sp' gp tp q11 q12 q21 q22 q23 q24 q25 F fc m p a b BY Hj Hlo Hp Hl MI.
  eapply az_in16_k with (k := - Z.of_nat j); [reflexivity | exact BY | exact Hj | exact Hlo | exact Hp | exact Hl | exact MI].
Qed.
