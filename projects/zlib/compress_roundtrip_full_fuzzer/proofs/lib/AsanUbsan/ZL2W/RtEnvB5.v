(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtEnvB5.v from live ZL2W/RtEnvA5.v, md5                                  *)
(** * ZL2W.RtEnvB5 — g-residue            (asan r5's lock condition,          ;                   conditions 2-3):
      the minimal round-trip ASan instance grown to EVERY r5 law at once, on the round-trip ASan image.

    RtEnvB0 (r3/r4) proved env_laws and client_laws only; r3 waived the ASan laws even there.  Here one instance
    meets env_laws, client_laws (law_client_stack among them), LA1 (r5), LA1b, LA2-LA5, LA6 and LF1-LF3.
    - [envA5]: RtEnvB0's env, plus the image's ASan constants ([sha_cellsA5], the flag cell inside the image),
      [rtb_shadow_dyn + 8 <= lo], the shadow of user space below [lo] ([SHTOP <= lo]), [lo] 8-aligned, the stack top
      inside user space ([UTOP], where Lib.Mem.mem_inv keeps every byte), every owned block addressable, owned blocks
      and caller chunks apart from the shadow region.
    - [frameA5]: RtEnvB0's kept bytes plus the shadow region (a step keeps every shadow byte of user space outside
      its footprint: LA2 and LA1b).
    - [clientA5]: RtEnvB0's client, inside user space.
    - [ffrA5]: no fake frame is handed out (LF1-LF3 hold vacuously; the clashing state is on the real arm).
    The model state [St] is free.  The witness at the clashing state is ZzEnvA5Witness. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtMemsetB AsanUbsan.ZL2W.RtSetShB AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB
  AsanUbsan.ZL2W.RtM2KitB3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtEnvB0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_run_end.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).

(** the top of the shadow region: the shadow of user space [0, UTOP) is [shad 0, SHTOP); memory holds bytes only
    below UTOP (Lib.Mem.mem_inv), so the stack, the client and the owned blocks all live there *)
Definition SHTOP : Z := shad UTOP.
Definition sha_regionA (a : Z) : Prop := shad 0 <= a < SHTOP.
Definition apart_shA (iv : Z * Z) : Prop := snd iv <= shad 0 \/ SHTOP <= fst iv.
Definition img_apartA (iv : Z * Z) : Prop := snd iv <= 0x10000 \/ RTA_SEGTOP <= fst iv.

(** the image's ASan constants, the use-after-return flag inside the image, and (r6) the three image tables
    addressable *)
Definition sha_cellsA5 (m : mem) : Prop :=
  UB_rt_cur.rtb_shadow_cells m
  /\ (exists FA : Z, ro_cells psegs m rta_flag_got [C8 (wz FA)] /\ ro_cells psegs m FA [C4 (wz 1)]
                     /\ 0x10000 <= FA /\ FA + 4 <= RTA_SEGTOP)
  /\ sha_tables m.

(** the tables' shadow bytes lie in [shad rta_dflush_tbl, shad (rta_strategy_tbl + 19) + 1) *)
Definition tbl_apartA (iv : Z * Z) : Prop :=
  snd iv <= shad rta_dflush_tbl \/ shad (rta_strategy_tbl + 19) + 1 <= fst iv.

Lemma shad_lt_top : forall x, 0 <= x < UTOP -> shad 0 <= shad x /\ shad x + 1 <= SHTOP.
Proof. intros x H. unfold SHTOP, shad, UTOP in *. Z.div_mod_to_equations. lia. Qed.

Lemma shad_range : forall x, 0 <= x < UTOP -> 0 <= shad x < 2 ^ 64.
Proof. intros x H. unfold shad, SHB, UTOP in *. Z.div_mod_to_equations. lia. Qed.

Lemma sha_cells_consts : forall m, sha_cellsA5 m -> sha_consts m.
Proof.
  intros m (S & (FA & G & F & B1 & B2) & T). split; [exact S|]. split; [| exact T]. exists FA.
  split; [exact G|]. split; [exact F|]. unfold RTA_SEGTOP, rta_img_lo, rta_img_hi in *. lia.
Qed.

(** a write apart from the shadow region misses the tables' shadow *)
Lemma sh_tbl : forall W, Forall apart_shA W -> Forall tbl_apartA W.
Proof.
  intros W H. eapply Forall_impl; [| exact H]. intros iv Hiv. unfold apart_shA, tbl_apartA in *.
  assert (A : shad 0 <= shad rta_dflush_tbl) by (unfold shad, rta_dflush_tbl; Z.div_mod_to_equations; lia).
  assert (B : shad (rta_strategy_tbl + 19) + 1 <= SHTOP)
    by (unfold SHTOP, shad, rta_strategy_tbl, UTOP; Z.div_mod_to_equations; lia).
  lia.
Qed.

(** [acc] of a table across a write that misses its shadow *)
Lemma tbl_acc_munch : forall W (m m' : mem) T, munch W m m' -> Forall tbl_apartA W ->
  rta_dflush_tbl <= T -> T + 20 <= rta_strategy_tbl + 20 -> acc psegs m T 20 -> acc psegs m' T 20.
Proof.
  intros W m m' T MU HW H1 H2 H. eapply acc_munch; [exact MU| | exact H].
  intros i Hi. apply dj_of_ForallA0. eapply Forall_impl; [| exact HW]. intros iv Hiv. unfold tbl_apartA in Hiv.
  assert (S1 : shad rta_dflush_tbl <= shad (T + i)) by (unfold shad; apply Z.add_le_mono_r; apply Z.div_le_mono; lia).
  assert (S2 : shad (T + i) <= shad (rta_strategy_tbl + 19)) by (unfold shad; apply Z.add_le_mono_r; apply Z.div_le_mono; lia).
  lia.
Qed.

Lemma dj_img : forall W A n, Forall img_apartA W -> 0x10000 <= A -> A + n <= RTA_SEGTOP -> disjoint_from W A n.
Proof.
  intros W A n H H1 H2. apply dj_of_ForallA0. eapply Forall_impl; [| exact H].
  intros iv Hiv. unfold img_apartA in Hiv. lia.
Qed.

Lemma dj_sha : forall W x, Forall apart_shA W -> 0 <= x < UTOP -> disjoint_from W (shad x) 1.
Proof.
  intros W x H Hx. pose proof (shad_lt_top x Hx) as (S1 & S2). apply dj_of_ForallA0. eapply Forall_impl; [| exact H].
  intros iv Hiv. unfold apart_shA in Hiv. lia.
Qed.

Lemma sha_cells_munch : forall W m m', sha_cellsA5 m -> munch W m m' -> Forall img_apartA W ->
  Forall tbl_apartA W -> sha_cellsA5 m'.
Proof.
  intros W m m' ((G & D) & (FA & CG & CF & B1 & B2) & (T1 & T2 & T3)) MU HW HT.
  split; [split|]; [| | split].
  - eapply ro_cells_transport; [exact G| exact MU|].
    apply dj_img; [exact HW| unfold rtb_got_shadow; lia| cbn; unfold rtb_got_shadow, RTA_SEGTOP; lia].
  - eapply ro_cells_transport; [exact D| exact MU|].
    apply dj_img; [exact HW| unfold rtb_shadow_dyn; lia| cbn; unfold rtb_shadow_dyn, RTA_SEGTOP; lia].
  - exists FA. split; [| split; [| split; [exact B1| exact B2]]].
    + eapply ro_cells_transport; [exact CG| exact MU|].
      apply dj_img; [exact HW| unfold rta_flag_got; lia| cbn; unfold rta_flag_got, RTA_SEGTOP; lia].
    + eapply ro_cells_transport; [exact CF| exact MU|].
      apply dj_img; [exact HW| lia| cbn; lia].
  - split; [| split].
    + apply (tbl_acc_munch W m m' _ MU HT); [unfold rta_strategy_tbl, rta_dflush_tbl; lia| lia| exact T1].
    + apply (tbl_acc_munch W m m' _ MU HT); [lia| unfold rta_strategy_tbl, rta_dflush_tbl; lia| exact T2].
    + apply (tbl_acc_munch W m m' _ MU HT); [unfold rta_iflush_tbl, rta_dflush_tbl; lia|
                                              unfold rta_iflush_tbl, rta_strategy_tbl; lia| exact T3].
Qed.

Lemma outside_apart : forall W a, Forall (fun iv => a < fst iv \/ snd iv <= a) W -> outside W a.
Proof.
  intros W a H. apply outside_of_forallA0. intros iv Hiv. rewrite Forall_forall in H.
  pose proof (H iv Hiv). lia.
Qed.

Section Inst5.
Context {St : Type}.

Definition envA5 (c : rcA) (s : St) (m : mem) (O : list (Z * Z)) (sp tp : word) (lo : Z) : Prop :=
  envA0 c s m O sp tp lo
  /\ sha_cellsA5 m /\ rtb_shadow_dyn + 8 <= lo /\ SHTOP <= lo /\ lo mod 8 = 0 /\ rcA_b c <= UTOP
  /\ Forall (fun pn => acc psegs m (raddrA (fst pn)) (snd pn)) O
  /\ Forall apart_shA (fp_of raddrA O)
  /\ Forall (fun pn => apart_shA (chunkA pn)) (rcA_live c).

Definition keptA5 (c : rcA) (sp a : Z) : Prop := keptA0 c sp a \/ sha_regionA a.

Definition frameA5 (c : rcA) (s s' : St) (m m' : mem) (sp : word) (X : list (Z * Z)) : Prop :=
  forall a, 0 <= a < 2 ^ 64 -> keptA5 c (bv_unsigned sp) a -> outside X a ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

Definition clientA5 (c : rcA) (s : St) (sp : word) (A n : Z) : Prop :=
  clientA0 c s sp A n /\ 0 <= A /\ A + n <= UTOP.

Definition ffrA5 (c : rcA) (s : St) (FF : Z) : Prop := False.

(* ------------------------------------------------------------------------- *)
(* Facts                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma envA5_0 : forall c s m O sp tp lo, envA5 c s m O sp tp lo -> envA0 c s m O sp tp lo.
Proof. intros c s m O sp tp lo (E & _). exact E. Qed.

(** the free stack and the owned blocks miss the image and the shadow region *)
Lemma own_img : forall c s m O sp tp lo, envA5 c s m O sp tp lo ->
  Forall img_apartA ((lo, bv_unsigned sp) :: fp_of raddrA O).
Proof.
  intros c s m O sp tp lo ((_ & LOSP & LOI & _ & _ & OW & _) & _).
  constructor; [unfold img_apartA; cbn [fst snd]; right; exact LOI|].
  eapply Forall_impl; [| exact OW]. intros iv (_ & _ & _ & H). exact H.
Qed.

Lemma own_sh : forall c s m O sp tp lo, envA5 c s m O sp tp lo ->
  Forall apart_shA ((lo, bv_unsigned sp) :: fp_of raddrA O).
Proof.
  intros c s m O sp tp lo (_ & _ & _ & TOP & _ & _ & _ & OSH & _).
  constructor; [unfold apart_shA; cbn [fst snd]; right; exact TOP| exact OSH].
Qed.

(** an owned block's bytes lie inside the address space, below lo *)
Lemma owned_range : forall c s m O sp tp lo p n, envA5 c s m O sp tp lo -> In (p, n) O ->
  forall i, 0 <= i < n -> 0 <= raddrA p + i < lo.
Proof.
  intros c s m O sp tp lo p n ((_ & _ & _ & _ & _ & OW & _) & _) Hin i Hi.
  rewrite Forall_forall in OW. assert (IN : In (raddrA p, raddrA p + n) (fp_of raddrA O)).
  { unfold fp_of. apply in_map_iff. exists (p, n). split; [reflexivity| exact Hin]. }
  pose proof (OW _ IN) as (W0 & W1 & W2 & _). cbn [fst snd] in *. lia.
Qed.

(** a write apart from the shadow region keeps every owned block addressable *)
Lemma acc_owned_munch : forall c s m m' O sp tp lo W, envA5 c s m O sp tp lo -> munch W m m' ->
  Forall apart_shA W -> Forall (fun pn => acc psegs m' (raddrA (fst pn)) (snd pn)) O.
Proof.
  intros c s m m' O sp tp lo W E MU HW. pose proof E as (_ & _ & _ & _ & _ & _ & ACC & _).
  rewrite Forall_forall in ACC |- *. intros [p n] Hin. cbn [fst snd].
  eapply acc_munch; [exact MU| | exact (ACC _ Hin)].
  intros i Hi. pose proof (owned_range c s m O sp tp lo p n E Hin i Hi) as R.
  pose proof E as ((_ & LOSP & _ & SPB & _) & _ & _ & _ & _ & RB & _).
  apply dj_sha; [exact HW| lia].
Qed.

(** RtEnvB0's env, then the new conjuncts, across a write apart from the image and the shadow region *)
Lemma envA5_munch : forall c s m m' O sp tp lo W, envA5 c s m O sp tp lo -> envA0 c s m' O sp tp lo ->
  munch W m m' -> Forall img_apartA W -> Forall apart_shA W -> envA5 c s m' O sp tp lo.
Proof.
  intros c s m m' O sp tp lo W E E0' MU HI HS. pose proof E as (_ & SC & DYN & TOP & AL & RB & _ & OSH & CSH).
  split; [exact E0'|]. split; [exact (sha_cells_munch W m m' SC MU HI (sh_tbl W HS))|].
  split; [exact DYN|]. split; [exact TOP|]. split; [exact AL|]. split; [exact RB|].
  split; [exact (acc_owned_munch c s m m' O sp tp lo W E MU HS)|]. split; [exact OSH| exact CSH].
Qed.

(** a kept byte of RtEnvB0's kind below [sp] lies below [lo], outside the owned blocks; a shadow byte is outside
    the free stack and the owned blocks *)
Lemma keptA5_out_own : forall c s m O sp tp lo a, envA5 c s m O sp tp lo -> keptA5 c (bv_unsigned sp) a ->
  outside ((lo, bv_unsigned sp) :: fp_of raddrA O) a.
Proof.
  intros c s m O sp tp lo a E [Hk|Hs].
  - pose proof (envA5_0 _ _ _ _ _ _ _ E) as E0. cbn [outside]. split.
    + intros [H1 H2]. pose proof (keptA0_below c s m O sp tp lo a E0 Hk H2). lia.
    + exact (keptA0_owned c s m O sp tp lo a E0 Hk).
  - apply outside_apart. pose proof (own_sh c s m O sp tp lo E) as H. eapply Forall_impl; [| exact H].
    intros iv Hiv. unfold apart_shA in Hiv. unfold sha_regionA in Hs. lia.
Qed.

Lemma clientA5_img : forall c s m O sp tp lo E n, envA5 c s m O sp tp lo -> clientA5 c s sp E n ->
  Forall img_apartA [(E, E + n)] /\ Forall apart_shA [(E, E + n)].
Proof.
  intros c s m O sp tp lo E n ((_ & LOSP & LOI & _ & _ & _ & CL & _) & _ & _ & TOP & _ & _ & _ & _ & CSH) (Hc & _ & _).
  assert (IMG : img_apartA (E, E + n) /\ apart_shA (E, E + n)).
  { unfold img_apartA, apart_shA; cbn [fst snd].
    destruct Hc as [[H1 H2]|(p & k & Hin & H1 & H2)].
    - split; right; lia.
    - rewrite Forall_forall in CL, CSH. destruct (CL (p, k) Hin) as (_ & Hi & _). pose proof (CSH (p, k) Hin) as Hs.
      unfold img_outA, chunkA, apart_shA in Hi, Hs. cbn [fst snd] in Hi, Hs. split; lia. }
  destruct IMG as [I1 I2]. split; constructor; (assumption || constructor).
Qed.

(* ------------------------------------------------------------------------- *)
(* Frame and client laws                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma A5_frame_refl : law_frame_refl frameA5.
Proof. intros c s m sp X a _ _ _. split; [reflexivity | exact (fun H => H)]. Qed.

Lemma A5_frame_trans : law_frame_trans frameA5.
Proof.
  intros c s1 s2 s3 m1 m2 m3 sp X F1 F2 a Ha Hk Ho.
  destruct (F1 a Ha Hk Ho) as [E1 W1]. destruct (F2 a Ha Hk Ho) as [E2 W2]. split; [congruence | auto].
Qed.

Lemma A5_frame_mono : law_frame_mono frameA5.
Proof.
  intros c s s' m m' sp sp' X X' F Hsp HX a Ha Hk Ho. apply F; [exact Ha | | apply HX; exact Ho].
  destruct Hk as [[H|H]|H]; [left; left; lia | left; right; exact H| right; exact H].
Qed.

Lemma A5_frame_above : law_frame_above frameA5.
Proof.
  intros c s s' m m' sp X x F Hsp Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) ltac:(left; left; exact Hsp) Ho) as [E _].
  rewrite wa_unsigned_idA0 in E. exact E.
Qed.

Lemma A5_frame_local : law_frame_local psegs envA5 frameA5.
Proof.
  intros c s m m' sp X lo' MU WM (O & tp & lo & E & Hlo) a Ha Hk Ho. split.
  - apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    pose proof (keptA5_out_own c s m O sp tp lo a E Hk) as OUT. cbn [outside] in OUT. destruct OUT as [OUT _].
    intros [H1 H2]. apply OUT. lia.
  - apply WM.
Qed.

Lemma clientA5_kept : forall c s sp E n x, clientA5 c s sp E n -> E <= x < E + n -> keptA5 c (bv_unsigned sp) x.
Proof. intros c s sp E n x (Hc & _) Hx. left. exact (clientA0_kept c s sp E n x Hc Hx). Qed.

Lemma A5_client_frame : law_client_frame frameA5 clientA5.
Proof. intros c s s' m m' sp X E n _ (Hc & H1 & H2). split; [| split; assumption]. destruct Hc as [H|H]; [left; exact H | right; exact H]. Qed.

Lemma A5_client_keep : law_client_keep frameA5 clientA5.
Proof.
  intros c s s' m m' sp X E n x F Hc Hx Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) (clientA5_kept c s sp E n _ Hc Hx) Ho) as [Ex _].
  rewrite wa_unsigned_idA0 in Ex. exact Ex.
Qed.

Lemma A5_client_stack : law_client_stack envA5 clientA5.
Proof.
  intros c s m O sp tp lo E n Henv (Hc & _). exact (A0_client_stack c s m O sp tp lo E n (envA5_0 _ _ _ _ _ _ _ Henv) Hc).
Qed.

Lemma A5_client_laws : client_laws envA5 frameA5 clientA5.
Proof. split; [exact A5_client_frame | split; [exact A5_client_keep | exact A5_client_stack]]. Qed.

(* ------------------------------------------------------------------------- *)
(* Env laws                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma A5_mem_inv : law_mem_inv psegs envA5.
Proof. intros c s m O sp tp lo E. exact (A0_mem_inv c s m O sp tp lo (envA5_0 _ _ _ _ _ _ _ E)). Qed.

Lemma A5_stk : law_stk psegs envA5.
Proof. intros c s m O sp tp lo E. exact (A0_stk c s m O sp tp lo (envA5_0 _ _ _ _ _ _ _ E)). Qed.

Lemma A5_stack_sep : law_stack_sep raddrA envA5.
Proof. intros c s m O sp tp lo E. exact (A0_stack_sep c s m O sp tp lo (envA5_0 _ _ _ _ _ _ _ E)). Qed.

Lemma A5_perm : law_perm envA5.
Proof.
  intros c s m O O' sp tp lo P (E0 & SC & DYN & TOP & AL & RB & ACC & OSH & CSH).
  assert (PF : Permutation (fp_of raddrA O) (fp_of raddrA O')) by (unfold fp_of; apply Permutation_map; exact P).
  split; [exact (A0_perm c s m O O' sp tp lo P E0)|]. split; [exact SC|]. split; [exact DYN|]. split; [exact TOP|].
  split; [exact AL|]. split; [exact RB|]. split; [exact (Permutation_Forall P ACC)|].
  split; [exact (Permutation_Forall PF OSH)| exact CSH].
Qed.

Lemma A5_own_write : law_own_write psegs raddrA envA5 frameA5.
Proof.
  intros c s m m' O sp tp lo E MU WM MI'.
  destruct (A0_own_write c s m m' O sp tp lo (envA5_0 _ _ _ _ _ _ _ E) MU WM MI') as [E0' _].
  split; [exact (envA5_munch c s m m' O sp tp lo _ E E0' MU (own_img c s m O sp tp lo E) (own_sh c s m O sp tp lo E))|].
  intros a Ha Hk _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia.
  exact (keptA5_out_own c s m O sp tp lo a E Hk).
Qed.

Lemma A5_push : law_push psegs raddrA envA5.
Proof.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI'.
  pose proof (A0_push c s m m' O sp sp' tp lo (envA5_0 _ _ _ _ _ _ _ E) Hsp MU WM MI') as E0'.
  pose proof E as (_ & SC & DYN & TOP & AL & RB & _ & OSH & CSH).
  split; [exact E0'|].
  split; [exact (sha_cells_munch _ m m' SC MU (own_img c s m O sp tp lo E) (sh_tbl _ (own_sh c s m O sp tp lo E)))|].
  split; [exact DYN|]. split; [exact TOP|]. split; [exact AL|]. split; [exact RB|].
  split; [exact (acc_owned_munch c s m m' O sp tp lo _ E MU (own_sh c s m O sp tp lo E))|].
  split; [exact OSH| exact CSH].
Qed.

Lemma A5_pop : law_pop psegs envA5.
Proof.
  intros c s m O sp sp' tp lo s0 m0 O0 (E0 & REST) (E00 & _) Hsp STK.
  split; [exact (A0_pop c s m O sp sp' tp lo s0 m0 O0 E0 E00 Hsp STK)| exact REST].
Qed.

Lemma A5_client_sep : law_client_sep raddrA envA5 clientA5.
Proof.
  intros c s m O sp tp lo E n Henv (Hc & _). exact (A0_client_sep c s m O sp tp lo E n (envA5_0 _ _ _ _ _ _ _ Henv) Hc).
Qed.

Lemma A5_client_write : law_client_write psegs envA5 frameA5 clientA5.
Proof.
  intros c s m m' O sp tp lo E n Henv Hc MU WM MI'.
  pose proof Hc as (Hc0 & _).
  destruct (A0_client_write c s m m' O sp tp lo E n (envA5_0 _ _ _ _ _ _ _ Henv) Hc0 MU WM MI') as [E0' _].
  destruct (clientA5_img c s m O sp tp lo E n Henv Hc) as [HI HS].
  split; [exact (envA5_munch c s m m' O sp tp lo _ Henv E0' MU HI HS)|].
  intros a Ha Hk Ho. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact Ho.
Qed.

Lemma A5_env_laws : env_laws psegs raddrA envA5 frameA5 clientA5.
Proof.
  exact (conj A5_mem_inv (conj A5_stk (conj A5_stack_sep (conj A5_perm (conj A5_own_write (conj A5_push
           (conj A5_pop (conj A5_frame_local (conj A5_frame_refl (conj A5_frame_trans (conj A5_frame_mono
           (conj A5_frame_above (conj A5_client_sep A5_client_write))))))))))))).
Qed.

(* ------------------------------------------------------------------------- *)
(* The ASan laws (r5)                                                        *)
(* ------------------------------------------------------------------------- *)

(** (LA1) *)
Lemma A5_sha_env : law_sha_env envA5.
Proof.
  intros c s m O sp tp lo (_ & SC & DYN & _). split; [exact (sha_cells_consts m SC)| exact DYN].
Qed.

(** (LA1b) *)
Lemma A5_sha_free : law_sha_free envA5 frameA5.
Proof.
  intros c s s' m m' O sp tp lo X a Henv F Lo Asp A8 Ho Z.
  pose proof Henv as ((_ & LOSP & _ & SPB & _) & _ & _ & TOP & _ & RB & _).
  assert (SL : 0 <= SHTOP) by (unfold SHTOP, shad, SHB, UTOP; Z.div_mod_to_equations; lia).
  assert (AU : 0 <= a < UTOP) by lia.
  pose proof (shad_lt_top a AU) as (S1 & S2).
  apply (zshR1_keep m m' a 1 a); [| lia| exact Z].
  intros y Hy. replace y with a by lia.
  destruct (F (shad a) (shad_range a AU) ltac:(right; unfold sha_regionA; lia) Ho) as [E _]. exact E.
Qed.

(** (LA2) *)
Lemma A5_sha_frame : law_sha_frame frameA5 clientA5.
Proof.
  intros c s s' m m' sp X a n x F (_ & H0 & H1) Hx Ho.
  assert (XU : 0 <= x < UTOP) by lia.
  pose proof (shad_lt_top x XU) as (S1 & S2).
  destruct (F (shad x) (shad_range x XU) ltac:(right; unfold sha_regionA; lia) Ho) as [E _]. exact E.
Qed.

(** (LA3) *)
Lemma A5_sha_owned : law_sha_owned raddrA envA5.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & ACC & _). exact ACC. Qed.

(** (LA4) *)
Lemma A5_sha_place : law_sha_place envA5 clientA5.
Proof.
  intros c s m O sp tp lo a n x (_ & _ & _ & TOP & _) (_ & H0 & H1) Hx.
  pose proof (shad_lt_top x ltac:(lia)) as (S1 & S2). lia.
Qed.

(** (LA5) *)
Lemma A5_sha_apart : law_sha_apart envA5 clientA5.
Proof.
  intros c s m O sp tp lo a n b k x Henv (_ & Ha0 & Ha1) (Hb & Hb0 & Hb1) Hx Hs.
  pose proof (shad_lt_top x ltac:(lia)) as (S1 & S2).
  pose proof Henv as ((_ & LOSP & _ & _ & _ & _ & _ & _) & _ & _ & TOP & _ & _ & _ & _ & CSH).
  destruct Hb as [[H1 H2]|(p & q & Hin & H1 & H2)].
  - lia.
  - rewrite Forall_forall in CSH. pose proof (CSH (p, q) Hin) as HS. unfold apart_shA, chunkA in HS. cbn in HS. lia.
Qed.

(** (LA7, r7) client memory lies below UTOP, so its shadow lies in the shadow region, which every owned block misses *)
Lemma A5_sha_own_apart : law_sha_own_apart raddrA envA5 clientA5.
Proof.
  intros c s m O sp tp lo a n x Henv (_ & Ha0 & Ha1) Hx.
  pose proof (shad_lt_top x ltac:(lia)) as (S1 & S2).
  pose proof Henv as (_ & _ & _ & _ & _ & _ & _ & OSH & _).
  assert (S0 : shad 0 <= shad x) by (unfold shad; Z.div_mod_to_equations; lia).
  eapply Forall_impl; [| exact OSH]. intros [l h] HS. unfold apart_shA in HS. cbn [fst snd] in HS |- *. lia.
Qed.

(** (LA6) *)
Lemma A5_sha_own : law_sha_own envA5 frameA5 ffrA5.
Proof.
  intros c s m m' O sp tp lo A n W Henv N0 [(HA1 & HA2)|(F & _)] MU SUB WM MI'; [| exfalso; exact F].
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof Henv as ((ST & LOSP & LOI & SPB & MI & OW & CL & CE) & SC & DYN & TOP & AL & RB & ACC & OSH & CSH).
  assert (L0 : RTA_SEGTOP <= lo) by exact LOI. unfold RTA_SEGTOP in L0.
  assert (MU1 : munch [sha_of A n] m m') by (eapply munch_weaken; [exact SUB| exact MU]).
  unfold sha_of in MU1.
  assert (SA : 0x5ff000 <= shad A) by (clear - HA1 L0; unfold shad, SHB; Z.div_mod_to_equations; lia).
  assert (HIMG : Forall img_apartA [(shad A, shad (A + n - 1) + 1)]).
  { constructor; [| constructor]. unfold img_apartA, RTA_SEGTOP; cbn [fst snd]. right. exact SA. }
  assert (HTBL : Forall tbl_apartA [(shad A, shad (A + n - 1) + 1)]).
  { constructor; [| constructor]. unfold tbl_apartA; cbn [fst snd]. right.
    clear - HA1 TOP. unfold SHTOP, shad, SHB, rta_strategy_tbl, UTOP in *. Z.div_mod_to_equations. lia. }
  split.
  - split.
    + split; [exact (stk_wmonoA0 _ _ _ _ ST WM)|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPB|].
      split; [exact MI'|]. split; [exact OW|]. split; [exact CL|].
      apply (cells_munchA0 m m' _ CE MU1 WM). constructor; [| constructor]. cbn [fst snd]. left. lia.
    + split; [exact (sha_cells_munch _ m m' SC MU1 HIMG HTBL)|]. split; [exact DYN|]. split; [exact TOP|].
      split; [exact AL|]. split; [exact RB|]. split; [| split; [exact OSH| exact CSH]].
      rewrite Forall_forall in ACC |- *. intros [p k] Hin. cbn [fst snd].
      eapply acc_munch; [exact MU1| | exact (ACC _ Hin)].
      intros i Hi. pose proof (owned_range c s m O sp tp lo p k Henv Hin i Hi) as RR.
      apply dj_of_ForallA0. constructor; [| constructor]. cbn [fst snd]. left.
      (* the owned byte lies below lo <= A, lo 8-aligned: its granule is below A's *)
      clear - RR HA1 AL. unfold shad. Z.div_mod_to_equations. lia.
  - intros a Ha Hk Ho. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact Ho.
Qed.

(** (LF1-LF3) no fake frame is handed out at this instance *)
Lemma A5_ff_place : law_ff_place envA5 ffrA5.
Proof. intros c s m O sp tp lo FF _ F. exfalso. exact F. Qed.

Lemma A5_ff_client : law_ff_client clientA5 ffrA5.
Proof. intros c s sp FF A n F. exfalso. exact F. Qed.

Lemma A5_ff_frame : law_ff_frame frameA5 ffrA5.
Proof. intros c s s' m m' sp X FF _ F. exfalso. exact F. Qed.

(** every r5 law at once, at this instance *)
(** (r6) the image lies below lo (GzEnvLaws.law_lo_img at the image's end) *)
Lemma A5_lo_img : law_lo_img envA5 rta_img_hi.
Proof.
  intros c s m O sp tp lo ((_ & _ & LOI & _) & _). unfold RTA_SEGTOP in LOI. unfold rta_img_hi. lia.
Qed.

Theorem A5_all_laws :
  env_laws psegs raddrA envA5 frameA5 clientA5 /\ client_laws envA5 frameA5 clientA5
  /\ law_sha_env envA5 /\ law_sha_free envA5 frameA5 /\ law_sha_frame frameA5 clientA5
  /\ law_sha_owned raddrA envA5 /\ law_sha_place envA5 clientA5 /\ law_sha_apart envA5 clientA5
  /\ law_sha_own envA5 frameA5 ffrA5
  /\ law_ff_place envA5 ffrA5 /\ law_ff_client clientA5 ffrA5 /\ law_ff_frame frameA5 ffrA5
  /\ law_lo_img envA5 rta_img_hi.
Proof.
  exact (conj A5_env_laws (conj A5_client_laws (conj A5_sha_env (conj A5_sha_free (conj A5_sha_frame
           (conj A5_sha_owned (conj A5_sha_place (conj A5_sha_apart (conj A5_sha_own
           (conj A5_ff_place (conj A5_ff_client (conj A5_ff_frame A5_lo_img)))))))))))).
Qed.

End Inst5.
