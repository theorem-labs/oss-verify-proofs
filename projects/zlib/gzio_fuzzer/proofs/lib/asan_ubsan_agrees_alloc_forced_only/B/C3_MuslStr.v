(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_m2s I_consts I_qck D_kit I_strnlenw I_strlen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* ------------------------------------------------------------------------- *)
(* memrchr                                                                   *)
(* ------------------------------------------------------------------------- *)

Definition memrchr_entryA := 0xc1edc%Z.

(** [r] is what memrchr(P0, c, |bs|) returns: NULL when [c] is not in [bs], else the last place it is. *)
Definition memrchr_resA (P0 : Z) (bs : list byte) (c : byte) (r : word) : Prop :=
  (r = Z_to_bv 64 0 /\ ~ In c bs)
  \/ (exists k, (k < length bs)%nat /\ r = Z_to_bv 64 (P0 + Z.of_nat k) /\ nth_error bs k = Some c
              /\ forall j, (k < j < length bs)%nat -> nth_error bs j <> Some c).

Definition memrchr_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P0 : Z) (bs : list byte) (c : byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ memrchr_resA P0 bs c r.

Section Memrchr.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (P0 : Z) (bs : list byte) (c : byte).
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis SRC : bytes_at bsegs m P0 bs.
  Hypothesis LEN : (Z.of_nat (length bs) < 2^63)%Z.
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono bsegs m m := wmono_refl bsegs m.

  Notation POST := (memrchr_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P0 bs c m).
  Notation ST pc x10 x11 x12 x13 x14 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 x10 x11 x12 x13 x14 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom bsegs)).

  Lemma memrchr_loopA : forall (k : nat) (x10 x14 : word),
    (k <= length bs)%nat ->
    (forall j, (k <= j < length bs)%nat -> nth_error bs j <> Some c) ->
    evt bsegs POST (ST 0xc1ee8 x10 (Z_to_bv 64 (bv_unsigned c)) (Z_to_bv 64 (P0 + Z.of_nat k))
                      (Z_to_bv 64 (- Z.of_nat k)) x14).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ SRC) as AB.
    induction k as [|k IH]; intros x10 x14 Hk Hinv.
    - do 1 zstep. if_true. do 2 zstep. finish. left. split; [reflexivity|].
      intros Hin. apply In_nth_error in Hin as [j Hj]. apply (Hinv j); [|exact Hj].
      split; [lia|]. apply nth_error_Some. congruence.
    - destruct (nth_error bs k) as [b|] eqn:Hb; [|apply nth_error_None in Hb; lia].
      pose proof (u8ro_read bsegs m P0 bs (Z.of_nat k) b _ SRC ltac:(rewrite Nat2Z.id; exact Hb) ltac:(lia) eq_refl) as RD.
      do 1 zstep. if_cases Kz; zify_cond Kz.
      { exfalso. assert (Hx : (0 < Z.of_nat (Datatypes.S k) < 18446744073709551616)%Z) by lia.
        rewrite Z.mod_opp_l_nz in Kz by (rewrite ?Z.mod_small by lia; lia). rewrite Z.mod_small in Kz by lia. lia. }
      do 4 zstep.
      replace (P0 + Z.of_nat (Datatypes.S k) + -1)%Z with (P0 + Z.of_nat k)%Z by lia.
      replace (- Z.of_nat (Datatypes.S k) + 1)%Z with (- Z.of_nat k)%Z by lia.
      zstep. if_cases Kc; zify_cond Kc.
      + apply IH; [lia|]. intros j Hj. destruct (Nat.eq_dec j k) as [->|Hne]; [|apply Hinv; lia].
        rewrite Hb. intros E. injection E as E. apply Kc. rewrite E. reflexivity.
      + zstep. finish. right. exists k. split; [lia|]. split; [reflexivity|].
        split; [rewrite Hb; f_equal; apply bv_eq; exact Kc|]. intros j Hj. apply Hinv. lia.
  Qed.

  Lemma memrchr_spec_secA : forall (x10 x11 x13 x14 : word),
    x10 = Z_to_bv 64 P0 -> Z.land (bv_unsigned x11) 255 = bv_unsigned c ->
    evt bsegs POST (ST 0xc1edc x10 x11 (Z_to_bv 64 (Z.of_nat (length bs))) x13 x14).
  Proof.
    intros x10 x11 x13 x14 -> Hc. pose proof (bytes_at_bound _ _ _ _ SRC) as AB.
    do 3 zstep. rewrite Hc. replace (0 - Z.of_nat (length bs))%Z with (- Z.of_nat (length bs))%Z by lia.
    apply memrchr_loopA; [lia|]. intros j Hj. lia.
  Qed.
End Memrchr.

Lemma memrchr_specA : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (P0 : Z) (bs : list byte) (c : byte),
  mem_inv bsegs m -> bytes_at bsegs m P0 bs -> (Z.of_nat (length bs) < 2^63)%Z ->
  bv_unsigned a0 = P0 -> Z.land (bv_unsigned a1) 255 = bv_unsigned c -> bv_unsigned a2 = Z.of_nat (length bs) ->
  evt bsegs (memrchr_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P0 bs c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xc1edc) fc None m (seg_rom bsegs)).
Proof.
  intros until c. intros MI SRC LEN H0 Hc H2.
  rewrite <- (Z_to_bv_lit_self a2), H2.
  exact (memrchr_spec_secA ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m P0 bs c
           MI SRC LEN a0 a1 a3 a4 ltac:(rewrite <- H0; symmetry; apply Z_to_bv_lit_self) Hc).
Qed.

(* ------------------------------------------------------------------------- *)
(* strrchr                                                                   *)
(* ------------------------------------------------------------------------- *)

(** strrchr(s, c) = memrchr(s, c, strlen(s) + 1), so a NUL [c] finds the terminator.  Its 32-byte frame and, below
    it, the strlen interceptor's 2224 bytes are what it writes. *)
Definition STRRCHR_DEPTHA : Z := 32 + ISTRLEN_DEPTH.

Definition strrchr_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo P0 : Z) (str : list byte) (c : byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - STRRCHR_DEPTHA, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ memrchr_resA P0 (str ++ [Z_to_bv 8 0]) c r.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(** strrchr's strlen call: the trampoline's jump, then the interceptor ([istrlen_spec]), with the caller's sp as a
    plain number so the interceptor's frame is one too. *)
Definition strlen_post_rr (ra : word) (usp : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (r lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(usp - ISTRLEN_DEPTH, usp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp.

Lemma strlen_call_rr : forall ra (usp : Z) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : Z) (str slack : list byte) (lo : Z),
  a0 = Z_to_bv 64 s -> (0 <= usp < 2^63)%Z ->
  stk bsegs m lo usp -> (lo <= usp - ISTRLEN_DEPTH)%Z -> (kHighShadowEnd + 8 <= lo)%Z ->
  (0 < s <= 2^47)%Z -> (Z.of_nat (length str) < 2^40)%Z -> (s + Z.of_nat (length str) + 1 <= 2^47)%Z ->
  bytes_at bsegs m s (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str ->
  ((- (s + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  (s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo \/ usp <= s)%Z ->
  chk_ok m s (Z.of_nat (length str) + 1) -> m2s_cells m -> icells_sn m -> icells_sl m -> mem_inv bsegs m ->
  evt bsegs (strlen_post_rr ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z.of_nat (length str)) lo m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x47384) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros Ea0 USP ST LO LOLO S0 L40 SH BUF NZ PAD SEPS CS M2S IC ISL MI.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep.
  eapply evt_mono.
  { eapply (istrlen_spec RIP ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m s str slack lo); rewrite ?EU.
    all: first [exact Ea0 | exact ST | exact BUF | exact NZ | exact PAD | exact CS | exact M2S | exact IC | exact ISL
               | exact MI | lia]. }
  cbv beta. intros ms' PS. unfold istrlen_post in PS. rewrite !EU in PS.
  destruct PS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU' & WM' & MI'
                  & ST').
  unfold strlen_post_rr. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. exact ST'.
Qed.

Lemma strrchr_specA : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (str slack : list byte) (c : byte) (lo : Z),
  stk bsegs m lo (bv_unsigned sp) ->
  bytes_at bsegs m (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack) ->
  ~ In (Z_to_bv 8 0) str ->
  ((- (bv_unsigned a0 + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  (Z.of_nat (length str) < 2^40)%Z ->
  Z.land (bv_unsigned a1) 255 = bv_unsigned c ->
  (lo <= bv_unsigned sp - STRRCHR_DEPTHA)%Z -> (kHighShadowEnd + 8 <= lo)%Z -> (bv_unsigned sp < 2^63)%Z ->
  (0 < bv_unsigned a0)%Z -> (bv_unsigned a0 + Z.of_nat (length str) + 1 <= 2^47)%Z ->
  (bv_unsigned a0 + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  chk_ok m (bv_unsigned a0) (Z.of_nat (length str) + 1) -> m2s_cells m -> icells_sn m -> icells_sl m ->
  mem_inv bsegs m ->
  evt bsegs (strrchr_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo (bv_unsigned a0) str c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xc23d8) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros ST STR NONUL PAD SMALL Hc LO LOLO SPH A0 AH SEP CS M2S ICS ISL MI.
  unfold STRRCHR_DEPTHA in *.
  (* the stack lies above the shadow, so above every static cell *)
  unfold kHighShadowEnd in LOLO.
  (* the runtime's cells, as cells, so the frame's stores carry them *)
  destruct M2S as (M2a & M2b & M2c).
  destruct ICS as (IC1 & IC2 & IC3 & IC4 & IC5 & IC6 & IC7).
  unfold icells_sl in ISL.
  pose proof (munch_refl [(bv_unsigned sp - (32 + ISTRLEN_DEPTH), bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
  carve_frame 32%nat ST.
  do 7 step.
  (* the string's shadow is apart from the frame *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CS1 : chk_ok mm (bv_unsigned a0) (Z.of_nat (length str) + 1))
      by (apply (chk_ok_agree m mm _ _ CS ltac:(lia) ltac:(lia));
          apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn [outside]; unfold kHighShadowEnd in *;
          split; [lia | exact I])
  end.
  (* the strlen interceptor's trampoline, then the interceptor *)
  call strlen_call_rr; [symmetry; apply Z_to_bv_bv_unsigned | lia | exact ST | lia | exact LOLO | lia | exact SMALL | lia
                       | eassumption | exact NONUL | exact PAD | lia | exact CS1
                       | split; [assumption | split; assumption]
                       | unfold icells_sn; repeat (split; [assumption|]); assumption | exact ISL
                       | assumption | ].
  (* the interceptor's post gives the stack back below the frame *)
  try clear ST.
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned sp + -32) |- _ => rename H into ST end.
  do 7 step. release_frame FR ST (bv_unsigned sp). step.
  lazymatch goal with
  | H : bytes_at ?sg ?mm ?A (str ++ Z_to_bv 8 0 :: slack) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (B1 : bytes_at sg mm A (str ++ [Z_to_bv 8 0]));
      [ refine (proj1 (proj1 (bytes_at_app sg mm A (str ++ [Z_to_bv 8 0]) slack) _)); rewrite <- app_assoc; exact H | ]
  end.
  call memrchr_specA; [assumption | exact B1 | rewrite length_app; cbn [length]; lia | reflexivity | exact Hc
                      | rewrite length_app; cbn [length]; repeat rewrite unsigned_lit by lia; lia | ].
  finish.
Qed.

End WithRIP.
