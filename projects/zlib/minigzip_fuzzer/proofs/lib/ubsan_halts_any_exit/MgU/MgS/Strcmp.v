(** * MgS.Strcmp —         (minigzip S2, 2026-11-03): musl's strcmp (0x2dff0, 14 insns) on the 0003 candidate: two
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    NUL-terminated strings readable in memory, the difference of the first pair of bytes that differ or where the
    first ends.  Ported from        's ClsA3/W/MgU.MgS.Strcmp.v (classifier A3; same 14 instruction words, addresses and
    names changed, the main Lib in place of ClsA3.K.Lib).  Its caller is the harness's file_uncompress (the suffix
    check against GZ_SUFFIX). *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation usegs := ImageU.usegs.

Definition MG_STRCMP : Z := (symaddr Symbols.Ubsan.s_strcmp).

(** the C result: the first byte of [s1] that is NUL or differs from [s2]'s, minus [s2]'s *)
Fixpoint mg_strcmp_m (s1 s2 : list Z) : Z :=
  match s1, s2 with
  | [], [] => 0
  | [], c2 :: _ => - c2
  | c1 :: _, [] => c1
  | c1 :: r1, c2 :: r2 => if c1 =? c2 then mg_strcmp_m r1 r2 else c1 - c2
  end.

Definition sc_zb (l : list Z) : list byte := map (Z_to_bv 8) l.

Lemma mg_strcmp_m_range : forall s1 s2, Forall (fun c => 0 < c < 256) s1 -> Forall (fun c => 0 < c < 256) s2 ->
  -256 < mg_strcmp_m s1 s2 < 256.
Proof.
  induction s1 as [|c1 r1 IH]; intros [|c2 r2] H1 H2; cbn [mg_strcmp_m]; try lia.
  - inversion H2; lia.
  - inversion H1; lia.
  - inversion H1; inversion H2; subst. destruct (c1 =? c2); [apply IH; assumption | lia].
Qed.

Definition mg_strcmp_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (bs1 bs2 : list Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (mg_strcmp_m bs1 bs2)) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom usegs).

(** byte [i] of a string with its NUL *)
Definition sc_sat (bs : list Z) (i : nat) : Z := nth i (bs ++ [0]) 0.

Lemma sc_firstn1_skipn : forall {A} (l : list A) (i : nat) (d : A), (i < length l)%nat ->
  firstn 1 (skipn i l) = [nth i l d].
Proof.
  induction l as [|x l IH]; intros i d H; cbn in H; [lia|].
  destruct i as [|i]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
Qed.

Lemma sc_rd1 : forall m P (bs : list Z) (i : nat),
  bytes_at usegs m P (sc_zb (bs ++ [0])) -> (i <= length bs)%nat ->
  ov_read_bytes usegs m (wa (P + Z.of_nat i)) 1 = Some [Z_to_bv 8 (sc_sat bs i)].
Proof.
  intros m P bs i H Hi.
  assert (L : length (sc_zb (bs ++ [0])) = (length bs + 1)%nat) by (unfold sc_zb; rewrite length_map, length_app; reflexivity).
  pose proof (bytes_at_read usegs m P _ (Z.of_nat i) 1 H ltac:(lia) ltac:(rewrite Nat2Z.id; lia)) as R.
  rewrite R. f_equal. rewrite Nat2Z.id. rewrite (sc_firstn1_skipn _ i (Z_to_bv 8 0)) by lia.
  unfold sc_sat, sc_zb. rewrite (map_nth (Z_to_bv 8) (bs ++ [0]) 0 i). reflexivity.
Qed.

Lemma sc_u8 : forall c, 0 <= c < 256 -> bv_unsigned (Z_to_bv 8 c) = c.
Proof. intros c Hc. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.

Lemma sc_sat_range : forall bs i, Forall (fun c => 0 < c < 256) bs -> 0 <= sc_sat bs i < 256.
Proof.
  intros bs i H. unfold sc_sat. destruct (Nat.ltb_spec i (length bs)) as [L|L].
  - rewrite app_nth1 by lia. rewrite Forall_forall in H. pose proof (H (nth i bs 0) (nth_In bs 0 L)). lia.
  - rewrite app_nth2 by lia. destruct (i - length bs)%nat as [|[|k]]; cbn; lia.
Qed.

Lemma sc_sat_in : forall bs i, Forall (fun c => 0 < c < 256) bs -> (i < length bs)%nat ->
  0 < sc_sat bs i /\ skipn i bs = sc_sat bs i :: skipn (S i) bs.
Proof.
  intros bs i H L. unfold sc_sat. rewrite app_nth1 by lia. split.
  - rewrite Forall_forall in H. pose proof (H (nth i bs 0) (nth_In bs 0 L)). lia.
  - clear H. revert i L. induction bs as [|x bs IH]; intros i L; cbn in L; [lia|].
    destruct i as [|i]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
Qed.

Lemma sc_sat_end : forall bs i, i = length bs -> sc_sat bs i = 0 /\ skipn i bs = [].
Proof.
  intros bs i ->. unfold sc_sat. rewrite app_nth2 by lia. rewrite Nat.sub_diag. split; [reflexivity|].
  apply skipn_all.
Qed.

(** one comparison of the loop, from byte [i] on *)
Lemma mg_strcmp_step : forall bs1 bs2 i, Forall (fun c => 0 < c < 256) bs1 -> Forall (fun c => 0 < c < 256) bs2 ->
  (i <= length bs1)%nat -> (i <= length bs2)%nat ->
  mg_strcmp_m (skipn i bs1) (skipn i bs2) =
    if sc_sat bs1 i =? 0 then sc_sat bs1 i - sc_sat bs2 i
    else if sc_sat bs1 i =? sc_sat bs2 i then mg_strcmp_m (skipn (S i) bs1) (skipn (S i) bs2)
    else sc_sat bs1 i - sc_sat bs2 i.
Proof.
  intros bs1 bs2 i H1 H2 L1 L2.
  destruct (Nat.eq_dec i (length bs1)) as [E1|E1].
  - destruct (sc_sat_end bs1 i E1) as [S1 K1]. rewrite S1, K1. cbn [Z.eqb].
    destruct (Nat.eq_dec i (length bs2)) as [E2|E2].
    + destruct (sc_sat_end bs2 i E2) as [S2 K2]. rewrite S2, K2. reflexivity.
    + destruct (sc_sat_in bs2 i H2 ltac:(lia)) as [P2 K2]. rewrite K2. cbn. lia.
  - destruct (sc_sat_in bs1 i H1 ltac:(lia)) as [P1 K1]. rewrite K1.
    replace (sc_sat bs1 i =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    destruct (Nat.eq_dec i (length bs2)) as [E2|E2].
    + destruct (sc_sat_end bs2 i E2) as [S2 K2]. rewrite S2, K2.
      replace (sc_sat bs1 i =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn. lia.
    + destruct (sc_sat_in bs2 i H2 ltac:(lia)) as [P2 K2]. rewrite K2. cbn [mg_strcmp_m]. reflexivity.
Qed.

Section Strcmp.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
  Variables (m : word -> option byte) (P1 P2 : Z) (bs1 bs2 : list Z).
  Hypothesis B1 : bytes_at usegs m P1 (sc_zb (bs1 ++ [0])).
  Hypothesis B2 : bytes_at usegs m P2 (sc_zb (bs2 ++ [0])).
  Hypothesis C1 : Forall (fun c => 0 < c < 256) bs1.
  Hypothesis C2 : Forall (fun c => 0 < c < 256) bs2.

  Notation POST := (mg_strcmp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc bs1 bs2 m).

  (** the end (0x2e020): a0 = a2 - a3 *)
  Lemma mg_strcmp_end : forall i t0 t1 t2 a0 a1 a4 a5 a6 a7 t3 t4 t5 t6,
    mg_strcmp_m bs1 bs2 = sc_sat bs1 i - sc_sat bs2 i ->
    evt usegs POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 (sc_sat bs1 i)) (Z_to_bv 64 (sc_sat bs2 i)) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_strcmp + 0x30)%Z)) fc None m (seg_rom usegs)).
  Proof.
    intros i t0 t1 t2 a0 a1 a4 a5 a6 a7 t3 t4 t5 t6 E.
    pose proof (sc_sat_range bs1 i C1). pose proof (sc_sat_range bs2 i C2).
    zstep. zstep. apply evt_done. unfold mg_strcmp_post. do 14 eexists.
    rewrite E. try rewrite !unsigned_lit by lia. cbv delta [mkR]. reflexivity.
  Qed.

  Lemma sc_bounds : 0 <= P1 /\ P1 + Z.of_nat (length bs1) + 1 <= 2 ^ 64 /\ 0 <= P2 /\ P2 + Z.of_nat (length bs2) + 1 <= 2 ^ 64.
  Proof.
    pose proof (bytes_at_bound _ _ _ _ B1) as X1. pose proof (bytes_at_bound _ _ _ _ B2) as X2.
    unfold sc_zb in X1, X2. rewrite length_map, length_app in X1, X2. cbn [length] in X1, X2. lia.
  Qed.

  (** the loop (0x2e008) at byte [i] *)
  Lemma mg_strcmp_loop : forall k i t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    (k = length bs1 - i)%nat -> (i <= length bs1)%nat -> (i <= length bs2)%nat ->
    mg_strcmp_m bs1 bs2 = mg_strcmp_m (skipn i bs1) (skipn i bs2) ->
    evt usegs POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (P1 + Z.of_nat i)) (Z_to_bv 64 (P2 + Z.of_nat i)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_strcmp + 0x18)%Z)) fc None m (seg_rom usegs)).
  Proof.
    induction k as [|k IH]; intros i t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hk L1 L2 E;
      pose proof sc_bounds as BD;
      pose proof (sc_rd1 m P1 bs1 i B1 L1) as R1; pose proof (sc_rd1 m P2 bs2 i B2 L2) as R2;
      pose proof (sc_sat_range bs1 i C1) as G1; pose proof (sc_sat_range bs2 i C2) as G2;
      rewrite (mg_strcmp_step bs1 bs2 i C1 C2 L1 L2) in E.
    - (* i = length bs1: the NUL *)
      destruct (sc_sat_end bs1 i ltac:(lia)) as [S1 _].
      zstep. zstep. rewrite !sc_u8 by lia. zstep. if_cases K; zify_cond K; [|exfalso; lia].
      replace (sc_sat bs1 i =? 0) with true in E by (rewrite S1; reflexivity). apply (mg_strcmp_end i). exact E.
    - zstep. zstep. rewrite !sc_u8 by lia. zstep. if_cases K; zify_cond K.
      + replace (sc_sat bs1 i =? 0) with true in E by (symmetry; apply Z.eqb_eq; lia). apply (mg_strcmp_end i). exact E.
      + replace (sc_sat bs1 i =? 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
        zstep. zstep. zstep. if_cases K2; zify_cond K2.
        * replace (sc_sat bs1 i =? sc_sat bs2 i) with true in E by (symmetry; apply Z.eqb_eq; lia).
          assert (I1 : (i < length bs1)%nat).
          { destruct (Nat.eq_dec i (length bs1)) as [Q|Q]; [|lia]. destruct (sc_sat_end bs1 i Q). lia. }
          assert (I2 : (i < length bs2)%nat).
          { destruct (Nat.eq_dec i (length bs2)) as [Q|Q]; [|lia]. destruct (sc_sat_end bs2 i Q). lia. }
          replace (P1 + Z.of_nat i + 1) with (P1 + Z.of_nat (S i)) by lia.
          replace (P2 + Z.of_nat i + 1) with (P2 + Z.of_nat (S i)) by lia.
          apply (IH (S i)); [lia | lia | lia | exact E].
        * replace (sc_sat bs1 i =? sc_sat bs2 i) with false in E by (symmetry; apply Z.eqb_neq; lia).
          apply (mg_strcmp_end i). exact E.
  Qed.

  Lemma mg_strcmp_spec : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    evt usegs POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P1) (Z_to_bv 64 P2) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) F (Z_to_bv 64 MG_STRCMP) fc None m (seg_rom usegs)).
  Proof.
    intros. unfold MG_STRCMP. pose proof sc_bounds as BD.
    pose proof (sc_rd1 m P1 bs1 0 B1 ltac:(lia)) as R1. pose proof (sc_rd1 m P2 bs2 0 B2 ltac:(lia)) as R2.
    rewrite Z.add_0_r in R1, R2.
    pose proof (sc_sat_range bs1 0 C1) as G1. pose proof (sc_sat_range bs2 0 C2) as G2.
    assert (E : mg_strcmp_m bs1 bs2 = mg_strcmp_m (skipn 0 bs1) (skipn 0 bs2)) by reflexivity.
    rewrite (mg_strcmp_step bs1 bs2 0 C1 C2 ltac:(lia) ltac:(lia)) in E.
    zstep. zstep. rewrite !sc_u8 by lia. zstep. if_cases K; zify_cond K.
    - replace (sc_sat bs1 0 =? 0) with true in E by (symmetry; apply Z.eqb_eq; lia). apply (mg_strcmp_end 0). exact E.
    - replace (sc_sat bs1 0 =? 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
      zstep. if_cases K2; zify_cond K2.
      + replace (sc_sat bs1 0 =? sc_sat bs2 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
        apply (mg_strcmp_end 0). exact E.
      + replace (sc_sat bs1 0 =? sc_sat bs2 0) with true in E by (symmetry; apply Z.eqb_eq; lia).
        assert (I1 : (0 < length bs1)%nat).
        { destruct (Nat.eq_dec 0 (length bs1)) as [Q|Q]; [|lia]. destruct (sc_sat_end bs1 0 Q). lia. }
        assert (I2 : (0 < length bs2)%nat).
        { destruct (Nat.eq_dec 0 (length bs2)) as [Q|Q]; [|lia]. destruct (sc_sat_end bs2 0 Q). lia. }
        zstep. zstep.
        replace (P1 + 1) with (P1 + Z.of_nat 1) by lia. replace (P2 + 1) with (P2 + Z.of_nat 1) by lia.
        apply (mg_strcmp_loop (length bs1 - 1) 1); [lia | lia | lia | exact E].
  Qed.
End Strcmp.
