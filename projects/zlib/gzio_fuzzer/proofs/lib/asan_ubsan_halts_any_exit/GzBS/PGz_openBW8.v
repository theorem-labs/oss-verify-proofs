(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBW8 — gz_open's machine stretch from malloc(248)'s return to its next call

    [goA_head]: PGz_openBW1's [goA_w1], AW3's [goA_w2], AW2's [goA_loop] and AW4's [goA_exit] in sequence, from
    malloc(248)'s return to the free of the state (0x87ccc: '+', or a mode gz_open rejects, the empty mode
    included) or to strlen(path)'s call (0x87a18), by [parse_mode mode mode0].  The mode string (above sp) and its
    shadow bytes survive the frame's and the state block's stores; the frame survives the state block's. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzLib GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import PGz_openBW1 PGz_openBW2 PGz_openBW3 PGz_openBW4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** An accessible range across stores that miss its shadow bytes. *)
Lemma goH_acc_tr : forall W (m m' : mem) a n, acc bsegs m a n -> munch W m m' ->
  (forall i, 0 <= i < n -> disjoint_from W (shad (a + i)) 1) -> acc bsegs m' a n.
Proof.
  intros W m m' a n ACC MU HD i Hi. destruct (ACC i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
  apply (bytes_at_transport bsegs W m m' _ _ Hb MU). exact (HD i Hi).
Qed.

Section Head.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (lo usp P Mo A : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word).
Variables (F : bvmap 5 word) (fc : bv 32).

Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LO : lo <= usp - 176.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

Local Notation fr1 := (goA_fr1 A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11).
Local Notation fq := (goA_fq lo usp A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp F fc).
Local Notation sq := (goA_sq lo usp P A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp F fc).

(** Where the stretch ends, by the parsed mode. *)
Definition goA_head_post (mode : list Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists j0 : list byte,
    match parse_mode mode mode0 with
    | None => fq j0 m ms'
    | Some pm => if goA_rej pm then fq j0 m ms' else sq j0 pm m ms'
    end.

(** The state block lies off the shadow region (A/F_achk's SHADOW_LO / SHADOW_HI, GzA/ArtIsn's [rta_live_shadow] at
    RTA). *)
Hypothesis AOFF : A + 248 <= 0x7fff8000 \/ 0x10007fff8007 <= A.

(** The shadow of a byte below 2^47 lies off the frame and the state block. *)
Lemma goH_shad_off : forall x, 0 <= x < 2 ^ 47 -> disjoint_from [(usp - 176, usp); (A, A + 248)] (shad x) 1.
Proof.
  intros x Hx. unfold shad, SHB. pose proof (Z.div_le_mono x (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_pos x 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
  cbn [disjoint_from]. split; [lia|]. split; [lia| exact I].
Qed.

(** [fq] relative to an earlier memory. *)
Lemma goH_fq_back : forall j0 (m m1 : mem) ms, munch [(usp - 176, usp); (A, A + 248)] m m1 -> wmono bsegs m m1 ->
  fq j0 m1 ms -> fq j0 m ms.
Proof.
  intros j0 m m1 ms MU WM H. unfold goA_fq in *.
  repeat match type of H with ex _ => let x := fresh "x" in destruct H as [x H] end.
  destruct H as (E & Hs0 & FR & HB & ST & MU' & WM' & MI).
  do 43 eexists. split; [exact E|]. split; [exact Hs0|]. split; [exact FR|]. split; [exact HB|].
  split; [exact ST|].
  split; [exact (munch_trans _ _ _ _ MU MU')|]. split; [eapply wmono_trans; eassumption| exact MI].
Qed.

Lemma goH_sq_back : forall j0 p (m m1 : mem) ms, munch [(usp - 176, usp); (A, A + 248)] m m1 -> wmono bsegs m m1 ->
  sq j0 p m1 ms -> sq j0 p m ms.
Proof.
  intros j0 p m m1 ms MU WM H. unfold goA_sq in *.
  repeat match type of H with ex _ => let x := fresh "x" in destruct H as [x H] end.
  destruct H as (E & FR & HB & ST & MU' & WM' & MI).
  do 31 eexists. split; [exact E|]. split; [exact FR|]. split; [exact HB|]. split; [exact ST|].
  split; [exact (munch_trans _ _ _ _ MU MU')|]. split; [eapply wmono_trans; eassumption| exact MI].
Qed.

Lemma goH_art : forall (Σ : rts RT) (m m' : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  munch [(usp - 176, usp); (A, A + 248)] m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof.
  intros Σ m m' HA LOW IN MU WM. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU WM).
  apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]; intros x Hx;
    [left; unfold USTACK_TOP in *; lia| right; right; left; exists A, 248; split; [exact IN| lia]].
Qed.

Lemma goH_munchA : forall (m m' : mem), munch [(A, A + 248)] m m' -> munch [(usp - 176, usp); (A, A + 248)] m m'.
Proof.
  intros m m' MU. eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
  destruct Hx as (_ & Hx & _). split; [exact Hx| exact I].
Qed.

(** malloc(248)'s return to the free of the state or to strlen's call. *)
Lemma goA_head : forall (Σ : rts RT) (mode : list Z) (bs j0 j8 j16 j24 j32 j40 j48 j56 j64 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -176)
    (goA_fr0 cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 j0 j8 j16 j24 j32 j40 j48 j56 j64) ->
  stk bsegs m lo (usp + -176) -> rw_cells bsegs m A [CB 248 bs] -> 0 < A -> A + 248 <= lo -> A mod 16 = 0 ->
  Forall (fun x => 0 < x < 256) mode -> usp <= Mo -> Mo + zlen mode + 1 < 2 ^ 47 ->
  bytes_at bsegs m Mo (gz_bytes (mode ++ [0])) -> acc bsegs m Mo (zlen mode + 1) -> mem_inv bsegs m ->
  evt bsegs (goA_head_post mode m)
    (MS (mkR (wz GOA_M1) (wz (usp + -176)) gp tp t0 t1 t2 cs0 cs1 (wz A) a1 a2 a3 a4 a5 a6 a7 cs2 (wz (-1)) (wz P)
             (wz Mo) cs6 cs7 (wz SHB) cs9 cs10 cs11 t3 t4 t5 t6)
        F (wz GOA_M1) fc None m (seg_rom bsegs)).
Proof using AF AOFF LOS LO SPH.
  intros Σ mode bs j0 j8 j16 j24 j32 j40 j48 j56 j64 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m HA LOW IN FR ST HB
    HA0 HAlo HA16 Hr HMo HMh Hb Hacc MI.
  assert (Hzl : 0 <= zlen mode) by (unfold zlen; lia).
  eapply evt_cut.
  { eapply goA_w1; eassumption. }
  intros ms3 (u0 & u1 & u2 & ua1 & ua4 & u3 & u4 & u5 & u6 & m3 & i0 & i8 & i16 & i24 & i32 & b0 & b1 & b2 & b3 & b4 &
              b4b & b5 & -> & FR3 & HB3 & ST3 & MU3 & WM3 & MI3).
  assert (HA3 : ART RT Σ m3) by exact (goH_art Σ m m3 HA LOW IN MU3 WM3).
  assert (Hb3 : bytes_at bsegs m3 Mo (gz_bytes (mode ++ [0]))).
  { apply (bytes_at_transport bsegs _ m m3 _ _ Hb MU3). rewrite goA_len. cbn [disjoint_from].
    split; [lia|]. split; [lia| exact I]. }
  assert (Hacc3 : acc bsegs m3 Mo (zlen mode + 1)).
  { apply (goH_acc_tr _ m m3 _ _ Hacc MU3). intros i Hi. apply goH_shad_off. lia. }
  eapply evt_cut.
  { eapply goA_w2; try eassumption; lia. }
  intros ms4 Hp4. unfold goA_w2_post in Hp4. destruct mode as [|c rest].
  { (* the empty mode: rejected *)
    apply evt_done. exists i0. cbn [parse_mode]. cbv [goA_rej mode0 pm_mode pm_direct GZ_NONE Z.eqb orb].
    exact (goH_fq_back i0 m m3 ms4 MU3 WM3 Hp4). }
  apply Forall_cons_iff in Hr. destruct Hr as [Hc Hr].
  destruct Hp4 as (vra & va1 & vs6 & m4 & k0 & k8 & k16 & k24 & k32 & -> & FR4 & H64 & HB4 & ST4 & MU4 & WM4 & MI4).
  pose proof (munch_trans _ _ _ _ MU3 MU4) as MU34.
  assert (WM34 : wmono bsegs m m4) by (eapply wmono_trans; eassumption).
  assert (HA4 : ART RT Σ m4) by exact (goH_art Σ m m4 HA LOW IN MU34 WM34).
  assert (Hz : zlen (c :: rest) = zlen rest + 1) by (unfold zlen; cbn [length]; lia).
  rewrite Hz in HMh, Hacc.
  assert (Hb4 : bytes_at bsegs m4 (Mo + 1) (gz_bytes (rest ++ [0]))).
  { assert (Hb4' : bytes_at bsegs m4 Mo (gz_bytes ((c :: rest) ++ [0]))).
    { apply (bytes_at_transport bsegs _ m m4 _ _ Hb MU34). rewrite goA_len, Hz. cbn [disjoint_from].
      split; [lia|]. split; [lia| exact I]. }
    cbn [gz_bytes app map] in Hb4'.
    apply (proj1 (bytes_at_app bsegs m4 Mo [Z_to_bv 8 c] _)) in Hb4'. destruct Hb4' as [_ Hb4'].
    cbn [length Z.of_nat Pos.of_succ_nat] in Hb4'. exact Hb4'. }
  assert (Hacc4 : acc bsegs m4 (Mo + 1) (zlen rest + 1)).
  { apply (acc_sub bsegs m4 Mo (zlen rest + 1 + 1)); [| lia| lia].
    apply (goH_acc_tr _ m m4 _ _ Hacc MU34). intros i Hi. apply goH_shad_off. unfold zlen in *. lia. }
  assert (Hzr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hshd : shad (Mo + 1 + zlen rest) + 1 <= A \/ A + 248 <= shad (Mo + 1)).
  { pose proof (goA_shad_mono (Mo + 1) (Mo + 1 + zlen rest) ltac:(lia)).
    unfold shad, SHB in *. destruct AOFF as [HO|HO]; [right| left];
      pose proof (Z.div_le_mono (Mo + 1 + zlen rest) (2 ^ 47) 8 ltac:(lia) ltac:(lia));
      pose proof (Z.div_pos (Mo + 1) 8 ltac:(lia) ltac:(lia)); change (2 ^ 47 / 8) with 17592186044416 in *; lia. }
  eapply evt_cut.
  { eapply (goA_loop RT AF lo usp P A gp tp F fc rest Σ c mode0 Mo vra va1 vs6 b0 b1 b2 b3 b4 b4b b5 m4 HA4 LOW IN
             HA0 HA16 HAlo ltac:(unfold USTACK_TOP in *; lia) Hc Hr ltac:(lia) ltac:(lia) Hb4 Hacc4 ltac:(right; lia)
             Hshd HB4 ltac:(lia) H64 MI4). }
  intros ms5 Hp5. unfold goA_loop_post in Hp5. unfold goA_head_post.
  destruct (parse_mode (c :: rest) mode0) as [p'|] eqn:Ep.
  - destruct Hp5 as (a' & va1' & vs6' & m5 & -> & HB5 & MU5 & WM5 & MI5).
    pose proof (munch_trans _ _ _ _ MU34 (goH_munchA _ _ MU5)) as MU35.
    assert (WM35 : wmono bsegs m m5) by (eapply wmono_trans; eassumption).
    assert (HA5 : ART RT Σ m5) by exact (goH_art Σ m m5 HA LOW IN MU35 WM35).
    assert (FR5 : rw_cells bsegs m5 (usp + -176) (fr1 k0 k8 k16 k24 k32)).
    { eapply (rw_cells_transport bsegs _ m4 m5); [exact FR4| exact MU5| exact WM5|].
      cbn [cells_size csize Nat.add Z.of_nat disjoint_from goA_fr1]. split; [lia| exact I]. }
    assert (ST5 : stk bsegs m5 lo (usp + -176)).
    { eapply (stk_transport_disjoint bsegs); [exact ST4| exact MU5| exact WM5|]. cbn [disjoint_from].
      split; [lia| exact I]. }
    eapply evt_cut.
    { eapply goA_exit; try eassumption.
      exact (goA_parse_ok (c :: rest) mode0 p' Ep ltac:(split; [left; reflexivity| left; reflexivity])). }
    intros ms6 Hp6. apply evt_done. exists k0. destruct (goA_rej p').
    + exact (goH_fq_back k0 m m5 ms6 MU35 WM35 Hp6).
    + exact (goH_sq_back k0 p' m m5 ms6 MU35 WM35 Hp6).
  - destruct Hp5 as (p'' & a' & va1' & vs6' & vt6' & m5 & -> & HB5 & MU5 & WM5 & MI5).
    pose proof (munch_trans _ _ _ _ MU34 (goH_munchA _ _ MU5)) as MU35.
    assert (WM35 : wmono bsegs m m5) by (eapply wmono_trans; eassumption).
    assert (FR5 : rw_cells bsegs m5 (usp + -176) (fr1 k0 k8 k16 k24 k32)).
    { eapply (rw_cells_transport bsegs _ m4 m5); [exact FR4| exact MU5| exact WM5|].
      cbn [cells_size csize Nat.add Z.of_nat disjoint_from goA_fr1]. split; [lia| exact I]. }
    assert (ST5 : stk bsegs m5 lo (usp + -176)).
    { eapply (stk_transport_disjoint bsegs); [exact ST4| exact MU5| exact WM5|]. cbn [disjoint_from].
      split; [lia| exact I]. }
    apply evt_done. exists k0. unfold goA_fq, goA_lms.
    do 43 eexists. split; [reflexivity|].
    split; [apply goA3_s0; unfold USTACK_TOP in *; lia|].
    split; [exact FR5|].
    split; [unfold goA_lcells in HB5; exact HB5|]. split; [exact ST5|].
    split; [exact MU35|]. split; [exact WM35| exact MI5].
Qed.

End Head.
