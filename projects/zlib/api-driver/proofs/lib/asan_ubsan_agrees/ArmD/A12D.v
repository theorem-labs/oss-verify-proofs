(* [comment removed for export]



 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface Deflate InflateHead.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD ZHooksD ZArmsD VmRep ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section A12D.
  Context {St : Type}.
  #[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
  #[local] Abbreviation MDS := (MD St bptr DslZlib.zt DslZlib.zobj).
  Implicit Types (d : DS) (st : St).

  Ltac mrun := unfold bindD, pureD, retD, getD, modify, mbind, mret; cbn [ITree.ebind ITree.bind fst snd].

  (** dsl_flag: refill the reservoir from one program byte when empty, then shift one bit out *)
  Definition flag_fill d : DS := if d_nbits d =? 0 then (let '(b, d1) := u8D d in sd_nbits (sd_bits d1 b) 8) else d.
  Definition flagD d : bool * DS :=
    let d1 := flag_fill d in (Z.odd (d_bits d1), sd_nbits (sd_bits d1 (Z.shiftr (d_bits d1) 1)) (d_nbits d1 - 1)).
  Lemma dsl_flag_run : forall d st, (DslPrimD.dsl_flag : MDS bool) d st = mret (flagD d) st.
  Proof.
    intros. unfold DslPrimD.dsl_flag, flagD, flag_fill, DslPrimD.dsl_u8.
    change (pureD (fun d0 : DS => if d_fe d0 <=? d_pc d0 then (0, d0) else (znth (d_prog d0) (d_pc d0), sd_pc d0 (d_pc d0 + 1))))
      with (pureD (T:=DslZlib.zt) (H:=DslZlib.zobj) (St:=St) u8D).
    mrun. destruct (d_nbits d =? 0); mrun; [destruct (u8D d) as [b d1]; mrun|]; reflexivity.
  Qed.

  (** the fields dsl_flag leaves alone / moves *)
  Lemma flag_fill_same : forall d,
    d_prog (flag_fill d) = d_prog d /\ d_cfg (flag_fill d) = d_cfg d /\ d_fe (flag_fill d) = d_fe d /\ d_h (flag_fill d) = d_h d
    /\ d_t (flag_fill d) = d_t d /\ d_arena (flag_fill d) = d_arena d /\ d_blocks (flag_fill d) = d_blocks d
    /\ d_sched32 (flag_fill d) = d_sched32 d /\ d_alloc_n (flag_fill d) = d_alloc_n d /\ d_out_bytes (flag_fill d) = d_out_bytes d
    /\ d_out_written (flag_fill d) = d_out_written d /\ d_digest (flag_fill d) = d_digest d /\ d_terse (flag_fill d) = d_terse d
    /\ d_rng (flag_fill d) = d_rng d /\ d_live (flag_fill d) = d_live d /\ d_out (flag_fill d) = d_out d
    /\ d_arena_calls (flag_fill d) = d_arena_calls d /\ d_pc d <= d_pc (flag_fill d) <= Z.max (d_pc d) (d_fe d).
  Proof.
    intros d. unfold flag_fill, u8D. destruct (d_nbits d =? 0); [| repeat split; try reflexivity; lia].
    destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct d; cbn in *; repeat split; try reflexivity; lia.
  Qed.

  (** "dlen = dsl_flag(V) ? bound : dsl_bounded(V, SC_OUT)" as one state function *)
  Definition dlenD (f1 : bool) (bound : Z) d : Z * DS :=
    if f1 then (bound, d) else let '(b, d1) := boundedD SC_OUT d in (Z.of_N b, d1).
  Lemma dlen_branch_run : forall (f1 : bool) bound d st,
    ((if f1 then ret bound else bindD (DslPrimD.dsl_bounded Lz SC_OUT) (fun b => ret (Z.of_N b))) : MDS Z) d st = mret (dlenD f1 bound d) st.
  Proof.
    intros. unfold dlenD. destruct f1; [reflexivity|].
    unfold bindD, retD, mbind. rewrite dsl_bounded_run. unfold mret. cbn [ITree.ebind ITree.bind fst snd].
    destruct (boundedD SC_OUT d) as [b d1]. reflexivity.
  Qed.

  (** the tick-only change of a balanced library call: fields, well-formedness, cell relation *)
  Lemma sd_alloc_n_same : forall d n,
    d_arena (sd_alloc_n d n) = d_arena d /\ d_h (sd_alloc_n d n) = d_h d /\ d_t (sd_alloc_n d n) = d_t d /\ d_blocks (sd_alloc_n d n) = d_blocks d
    /\ d_prog (sd_alloc_n d n) = d_prog d /\ d_cfg (sd_alloc_n d n) = d_cfg d /\ d_pc (sd_alloc_n d n) = d_pc d /\ d_fe (sd_alloc_n d n) = d_fe d
    /\ d_out_bytes (sd_alloc_n d n) = d_out_bytes d /\ d_terse (sd_alloc_n d n) = d_terse d /\ d_out_written (sd_alloc_n d n) = d_out_written d
    /\ d_sched32 (sd_alloc_n d n) = d_sched32 d /\ d_live (sd_alloc_n d n) = d_live d /\ d_alloc_n (sd_alloc_n d n) = n.
  Proof. intros d n. destruct d; repeat split; reflexivity. Qed.
  Lemma sd_alloc_n_wf : forall d n, vm_wf d -> 0 <= n < 2^31 -> vm_wf (sd_alloc_n d n).
  Proof. intros d n W Hn. destruct W; destruct d; constructor; cbn in *; try assumption. Qed.
  Lemma sd_alloc_n_rel : forall hp PAY CFG d (c : VmCells.vmc) n, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_alloc_n d n) c.
  Proof. intros hp PAY CFG d c n R. unfold vm_rel in *. destruct d; cbn in *. exact R. Qed.

  (** the tick-only change of a balanced library call keeps [dinv] and is a k-graded frame *)
  Lemma tick_dinv : forall d n, dinv d -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n d n).
  Proof.
    intros d n [W L A H0 HB HI] Hn. constructor; try (destruct d; cbn in *; assumption).
    - destruct W; destruct d; constructor; cbn in *; try assumption. lia.
    - destruct d; cbn in *. eapply ids_ok_mono; [exact HI| lia].
  Qed.
  Lemma tick_mf : forall k d n, d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k -> 0 <= k -> mf k d (sd_alloc_n d n).
  Proof.
    intros k d n Hpc Hn Hk. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
  Qed.

  (** dsl_flag keeps [dinv] and is a 0-graded frame *)
  Lemma flagD_dinv : forall d, dinv d -> d_pc d <= d_fe d -> dinv (snd (flagD d)).
  Proof.
    intros d [W L A H0 HB HI] Hpc. unfold flagD, flag_fill, u8D.
    assert (GEN : forall d1 b nb, dinv d1 -> 0 <= b < 256 -> 0 <= nb <= 8 -> dinv (sd_nbits (sd_bits d1 b) nb)).
    { intros d1 b nb [W1 L1 A1 H1 B1 I1] Hb Hnb. constructor; try (destruct d1; cbn in *; assumption).
      destruct W1; destruct d1; constructor; cbn in *; try assumption. }
    pose proof (vw_bits _ W) as RB. pose proof (vw_nbits _ W) as RN. pose proof (vw_prog _ W) as FB. pose proof (vw_cur _ W) as CUR.
    destruct (Z.eqb_spec (d_nbits d) 0) as [N0|N1].
    - destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT]; cbn [fst snd].
      + assert (E : d_bits (sd_nbits (sd_bits d 0) 8) = 0 /\ d_nbits (sd_nbits (sd_bits d 0) 8) = 8) by (destruct d; split; reflexivity).
        destruct E as [E1 E2]. rewrite E1, E2. change (Z.shiftr 0 1) with 0.
        apply GEN; [apply GEN; [constructor; assumption| lia| lia]| lia| lia].
      + assert (E : d_bits (sd_nbits (sd_bits (sd_pc d (d_pc d + 1)) (znth (d_prog d) (d_pc d))) 8) = znth (d_prog d) (d_pc d)
                    /\ d_nbits (sd_nbits (sd_bits (sd_pc d (d_pc d + 1)) (znth (d_prog d) (d_pc d))) 8) = 8) by (destruct d; split; reflexivity).
        destruct E as [E1 E2]. rewrite E1, E2.
        assert (RZ : 0 <= znth (d_prog d) (d_pc d) < 256).
        { unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
          destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) as [b|] eqn:EN.
          - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (List.Forall_forall _ _) FB b (nth_error_In _ _ EN)).
          - apply nth_error_None in EN. rewrite nth_overflow by lia. lia. }
        apply GEN; [apply GEN; [| exact RZ| lia]| | lia].
        * constructor; try (destruct d; cbn in *; assumption). destruct W; destruct d; constructor; cbn in *; try assumption. lia.
        * split; [apply Z.shiftr_nonneg; lia| rewrite Z.shiftr_div_pow2 by lia; apply Z.div_lt_upper_bound; lia].
    - cbn [fst snd]. apply GEN; [constructor; assumption| | lia].
      split; [apply Z.shiftr_nonneg; lia| rewrite Z.shiftr_div_pow2 by lia; apply Z.div_lt_upper_bound; lia].
  Qed.
  Lemma mf_bits : forall k d (d1 : DS) b nb, mf k d d1 -> mf k d (sd_nbits (sd_bits d1 b) nb).
  Proof. intros k d d1 b nb M. destruct M; destruct d1; constructor; cbn in *; assumption. Qed.
  Lemma flag_fill_mf : forall d, d_pc d <= d_fe d -> mf 0 d (flag_fill d).
  Proof.
    intros d Hpc. unfold flag_fill, u8D. destruct (d_nbits d =? 0); [| apply mf_refl; lia].
    destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [fst snd].
    - apply (mf_bits 0 d d). apply mf_refl; lia.
    - apply (mf_bits 0 d). destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
  Qed.
  Lemma flagD_mf : forall d, d_pc d <= d_fe d -> mf 0 d (snd (flagD d)).
  Proof. intros d Hpc. unfold flagD. cbn [snd]. apply mf_bits. apply flag_fill_mf. exact Hpc. Qed.
End A12D.
