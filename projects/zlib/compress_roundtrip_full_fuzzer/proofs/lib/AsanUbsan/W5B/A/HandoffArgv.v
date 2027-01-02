(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/HandoffArgv.v, from W5A md5                                  *)
(* w5a-carry (       ,             's tool): A/HandoffArgv.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs StackLayout.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3Sound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymRun3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanSound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.CatExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.FileSim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.RefLayout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AgentLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.StepTac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Arr Asan.Lib.RzCPS Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Definition hs_argv_ok (ch : acs) : bool :=
  (existsb (kentry_eqb (KWord (SA e_sp0 8) 8 e_str0)) (kn ch)
   && (existsb (kentry_eqb (kw_argv1 e_str1)) (kn ch) || existsb (kentry_eqb (kw_argv1 e_argv1w)) (kn ch)
       || match xhi (kn ch) (EVar V_ARGC) with Some h => Z.leb h 1 | None => false end))%bool.

Fixpoint ev_only (e : expr) : bool :=
  match e with
  | ELit _ | EVar _ => true
  | EAlu _ a b | EAluw _ a b | EMd _ a b | EMdw _ a b => (ev_only a && ev_only b)%bool
  | EExt _ _ _ a => ev_only a
  | EBlob _ _ _ _ => false
  end.

Lemma edenot_agree_ev : forall b E E' e, (forall n, (n < b)%nat -> ev E n = ev E' n) ->
  expr_vars_lt b e = true -> ev_only e = true -> edenot E e = edenot E' e.
Proof.
  intros b E E' e Hv. induction e; cbn [expr_vars_lt edenot ev_only]; intros H Ho;
    repeat match goal with
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
      end;
    try reflexivity;
    try (rewrite IHe1, IHe2 by assumption; reflexivity);
    try (rewrite IHe by assumption; reflexivity);
    try discriminate.
  apply Nat.ltb_lt in H. apply Hv. exact H.
Qed.

Lemma e_sp0_vars : expr_vars_lt NX0 e_sp0 = true /\ ev_only e_sp0 = true. Proof. split; reflexivity. Qed.
Lemma e_str0_vars : expr_vars_lt NX0 e_str0 = true /\ ev_only e_str0 = true. Proof. split; reflexivity. Qed.
Lemma e_str1_vars : expr_vars_lt NX0 e_str1 = true /\ ev_only e_str1 = true. Proof. split; reflexivity. Qed.

Lemma argc_vars : expr_vars_lt NX0 (EVar V_ARGC) = true /\ ev_only (EVar V_ARGC) = true. Proof. split; reflexivity. Qed.

(*           (               )           , lps           the hand-off's argv facts on the 7706 launch block, over the
   round trip's W5A/AS/AsanInit (SINV0 / argH0 / E0 / FULL0 of the Section's inp and draw; the strings read through
   AsanInit.pieces and AsanInit.img_bytes, the block of W5A/AS/AsanInitMem). On this block the strings end 8 bytes
   under the stack top, after the exec name (one byte or more) and its NUL, and the top may be USTACK_TOP itself
   (Run.valid_stack_top_va), so an argv string ends at USTACK_TOP - 10 at most and its 8-byte slack at USTACK_TOP - 8:
   [argv_rep_v6] is D_defs.argv_rep with those two bounds (D_defs states -16, which the block does not give). *)

Lemma ha_execfn_len : forall fn, valid_execfn fn -> (1 <= length fn)%nat.
Proof.
  intros fn [[H _]|[(ds & -> & _)|(ds & rest & -> & _)]].
  - lia.
  - rewrite length_app. unfold dev_fd_prefix. cbn [length]. lia.
  - rewrite length_app. unfold dev_fd_prefix. cbn [length]. lia.
Qed.

Lemma ha_flat0 : forall l : list (list byte), (0 < length l)%nat ->
  exists r, flatten_strings l = (nth 0 l [] ++ [Z_to_bv 8 0]) ++ r.
Proof. intros [|s l] H; [cbn in H; lia|]. exists (flatten_strings l). reflexivity. Qed.

Lemma ha_flat1 : forall l : list (list byte), (1 < length l)%nat ->
  exists r, flatten_strings l = (nth 0 l [] ++ [Z_to_bv 8 0]) ++ ((nth 1 l [] ++ [Z_to_bv 8 0]) ++ r).
Proof. intros [|s0 [|s1 l]] H; cbn [length] in H; try lia. exists (flatten_strings l). reflexivity. Qed.

Lemma ha_tot1 : forall l : list (list byte), (1 < length l)%nat ->
  Z.of_nat (length (nth 0 l [])) + 1 + Z.of_nat (length (nth 1 l [])) + 1 <= total_arg_bytes l.
Proof.
  intros [|s0 [|s1 l]] H; cbn [length] in H; try lia.
  rewrite !Asan.W5A.AS.AsanInitMem.total_arg_bytes_cons. pose proof (Asan.W5A.AS.AsanInitMem.total_arg_bytes_nonneg l).
    cbn [nth]. lia.
Qed.

Lemma ha_tot0 : forall l : list (list byte), (0 < length l)%nat ->
  Z.of_nat (length (nth 0 l [])) + 1 <= total_arg_bytes l.
Proof.
  intros [|s0 l] H; cbn [length] in H; try lia.
  rewrite Asan.W5A.AS.AsanInitMem.total_arg_bytes_cons. pose proof (Asan.W5A.AS.AsanInitMem.total_arg_bytes_nonneg l).
    cbn [nth]. lia.
Qed.

(* ha_feed H: discharge every leading non-dependent premise of H from the context *)
Ltac ha_feed H := repeat match type of H with ?P -> _ => let h := fresh "hf" in assert (h : P) by assumption; specialize (H h); clear h end.

Definition argv_rep_v6 (argvb : list (list byte)) (m : mem) (ap : Z) : Prop :=
  exists ptrs : list word, u64arr asegs m ap ptrs /\ length ptrs = Nat.min 2 (length argvb)
    /\ (forall i s p, nth_error argvb i = Some s -> nth_error ptrs i = Some p ->
         bytes_at asegs m (bv_unsigned p) (s ++ [Z_to_bv 8 0])
         /\ ap + 8 * Z.of_nat (length argvb) <= bv_unsigned p /\ bv_unsigned p + Z.of_nat (length s) + 1 <= USTACK_TOP - 10)
    /\ (forall i s p, nth_error argvb i = Some s -> nth_error ptrs i = Some p ->
         exists slack, bytes_at asegs m (bv_unsigned p + Z.of_nat (length s) + 1) slack
           /\ (- (bv_unsigned p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack)
           /\ bv_unsigned p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= USTACK_TOP - 8).

Local Instance ha_fx : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Common.PropExec.FPState :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Common.PropExec.fx0.

(* injection would reduce the pointer expression's denotation (           it does not stop); this lemma does not *)
Lemma ha_some_eq : forall {T : Type} (a b : T), Some a = Some b -> a = b.
Proof. intros T a b H. injection H. intros E. exact E. Qed.

Section Argv.
Variables (A : atable) (nx0 : nat) (LIMIT : Z) (FS0 : Fs.Fs).
Variables (ph : PhdrInfo) (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
Local Notation argv := (in_argv inp).
Local Notation envp := (in_envp inp).
Local Notation execfn := (in_execfn inp).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv argv.
Hypothesis Hve : valid_envp envp.
Hypothesis VLAUNCH : valid_launch inp.
Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.

#[local] Notation SINV := (SINV0 A ph sp brk0 mbase inp draw).
#[local] Notation argH := (argH0 sp inp draw).
#[local] Notation E0 := (AsanInit.E0 A ph sp brk0 mbase inp draw).
#[local] Notation FULL0 := (AsanInit.FULL0 A ph sp mbase inp draw).
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation TOP := (bv_unsigned (ed_top draw)).
#[local] Notation SB := (Asan.W5A.AS.AsanInitMem.str_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp)).
#[local] Notation L0 := (Z.of_nat (length (nth 0 (in_argv inp) []))).

Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.
Hypothesis HT : hs_argv_ok ch = true.

#[local] Notation m := (mH FULL model A').

Let dHS : nat -> option acs := fun _ => None.
Let dXN : nat -> list expr -> acs -> option acs := fun _ _ _ => None.
Let dXE : nat -> list expr -> acs -> option (Z * list spiece * acs) := fun _ _ _ => None.
Let dXB : nat -> list expr -> acs -> option (acs * acs) := fun _ _ _ => None.

Lemma ha_argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Proof. intros E1 a H. eapply argH0_high; eassumption. Qed.

Lemma ha_vars : forall e, expr_vars_lt NX0 e = true -> ev_only e = true -> edenot E e = edenot E0 e.
Proof.
  intros e H1 H2. destruct (APS.co_sinv _ _ _ _ _ _ _ _ _ _ _ _ HC) as [Hv _].
  exact (edenot_agree_ev NX0 E E0 e Hv H1 H2).
Qed.

Lemma ha_u : forall e, expr_vars_lt NX0 e = true -> ev_only e = true -> APS.uE E e = APS.uE E0 e.
Proof. intros e H1 H2. unfold APS.uE. rewrite (ha_vars e H1 H2). reflexivity. Qed.

Lemma ha_block : forall a : word, argH E a = true -> FULL a = FULL0 a.
Proof. intros a Ha. destruct (APS.co_sinv _ _ _ _ _ _ _ _ _ _ _ _ HC) as [_ Hm]. exact (Hm a Ha). Qed.

Lemma ha_visible : forall a : word, alloc_top (m_vmmaps model) <= bv_unsigned a < 2 ^ 47 -> m a = FULL a.
Proof.
  intros a [Ha1 Ha2]. unfold mH, mrestrict.
  assert (Hh : HID A' model a = false).
  { unfold HID, mkH. apply orb_false_iff. split; [|apply Z.leb_gt; exact Ha2].
    destruct (page_in_ranges (page_base a) (m_vm_lazy model)) eqn:Hl; [|reflexivity]. exfalso.
    destruct (APS.page_in_ranges_in dHS dXN dXE dXB O a _ Hl) as (iv & Hin & Hr).
    pose proof (proj1 (Forall_forall _ _) (APS.co_lazyb _ _ _ _ _ _ _ _ _ _ _ _ HC) iv Hin) as [L1 L2]. lia. }
  rewrite Hh. reflexivity.
Qed.

Lemma ha_sp0 : APS.uE E e_sp0 = usp.
Proof.
  rewrite (ha_u e_sp0 (proj1 e_sp0_vars) (proj2 e_sp0_vars)).
  eapply u_e_sp0; eassumption.
Qed.

Lemma ha_argc : APS.uE E (EVar V_ARGC) = Z.of_nat (length argv).
Proof.
  rewrite (ha_u (EVar V_ARGC) (proj1 argc_vars) (proj2 argc_vars)).
  pose proof (uE0 A ph sp brk0 mbase inp draw) as F. ha_feed F. destruct F as (_ & _ & U & _). exact U.
Qed.

Lemma ha_lens : 1 <= Z.of_nat (length argv) /\ 0 <= Z.of_nat (length envp) <= 256
  /\ sp_window_lo <= usp <= sp_window_hi.
Proof.
  assert (H1 : 1 <= Z.of_nat (length argv)) by (destruct Hva as [[? ?] _]; lia).
  assert (H2 : 0 <= Z.of_nat (length envp) <= 256) by (eapply len_ev; eassumption).
  destruct Hsp as (S1 & S2 & _). repeat split; assumption || lia.
Qed.

(* the block's geometry, as this file reads it *)
Lemma ha_lay : usp + 8 * Z.of_nat (length argv) + 8 * Z.of_nat (length envp) + 472 <= SB
  /\ SB + total_arg_bytes argv + 10 <= TOP /\ TOP <= 2 ^ 47 /\ TOP mod 8 = 0
  /\ Z.of_nat (length (entry_stack_image inp mbase ph (entry0 A) sp draw)) = TOP - usp.
Proof.
  assert (S1 : usp + 8 * Z.of_nat (length argv) + 8 * Z.of_nat (length envp) + 472 <= SB).
  { pose proof (Asan.W5A.AS.AsanInitMem.str_base_ge (kb_rseq (in_kernel inp)) sp (ed_top draw) argv envp execfn
                  (Asan.W5A.AS.AsanInitMem.geom_of_launch Sv48 inp sp brk0 mbase draw LOK)) as G.
    pose proof (Asan.W5A.AS.AsanInitMem.head_len_ge (kb_rseq (in_kernel inp)) argv envp) as HG.
    assert (HA : 432 <= Z.of_nat (auxv_size (kb_rseq (in_kernel inp))))
      by (unfold auxv_size, auxv_count; generalize (kb_rseq (in_kernel inp)); intros []; cbn; lia).
    unfold Asan.W5A.AS.AsanInitMem.argc, Asan.W5A.AS.AsanInitMem.envc in HG. lia. }
  assert (S2 : SB + total_arg_bytes argv + 10 <= TOP).
  { pose proof (Asan.W5A.AS.AsanInitMem.lsb_eq argv envp execfn). pose proof
    (Asan.W5A.AS.AsanInitMem.total_arg_bytes_nonneg envp).
    destruct VLAUNCH as [Hx _]. pose proof (ha_execfn_len _ Hx). unfold Asan.W5A.AS.AsanInitMem.str_base. lia. }
  assert (S3 : TOP <= 2 ^ 47).
  { pose proof (Asan.W5A.AS.AsanInitMem.top_of_launch inp sp brk0 mbase draw LOK) as T. unfold sp_window_hi in T. lia. }
  assert (S4 : TOP mod 8 = 0).
  { destruct LOK as ((Hpg & _ & _) & _ & _). unfold page_size in Hpg.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  assert (S5 : Z.of_nat (length (entry_stack_image inp mbase ph (entry0 A) sp draw)) = TOP - usp)
    by (eapply img_len; eassumption).
  repeat split; assumption.
Qed.

Lemma ha_ptr0 : bv_unsigned (edenot E e_str0) = SB.
Proof.
  pose proof (ha_u e_str0 (proj1 e_str0_vars) (proj2 e_str0_vars)) as U. unfold APS.uE in U. rewrite U.
  assert (U0 : APS.uE E0 e_str0 = SB) by (eapply u_e_str0; eassumption). unfold APS.uE in U0. exact U0.
Qed.

Lemma ha_ptr1 : bv_unsigned (edenot E e_str1) = SB + L0 + 1.
Proof.
  pose proof (ha_u e_str1 (proj1 e_str1_vars) (proj2 e_str1_vars)) as U. unfold APS.uE in U. rewrite U.
  assert (U0 : APS.uE E0 e_str1 = SB + L0 + 1) by (eapply u_e_str1; eassumption). unfold APS.uE in U0. exact U0.
Qed.

Lemma ha_word1 : (1 < length argv)%nat ->
  exists v, In (KWord (SA e_sp0 16) 8 v) (kn ch) /\ edenot E v = edenot E e_str1.
Proof.
  intros Hk. unfold hs_argv_ok in HT. apply andb_prop in HT as [_ H2].
  apply orb_prop in H2 as [H2|H2]; [apply orb_prop in H2 as [H2|H2]|].
  - apply existsb_exists in H2 as (K & Hin & Heq). apply APS.kentry_eqb_eq in Heq. subst K.
    exists e_str1. split; [exact Hin | reflexivity].
  - apply existsb_exists in H2 as (K & Hin & Heq). apply APS.kentry_eqb_eq in Heq. subst K.
    exists e_argv1w. split; [exact Hin|].
    unfold e_argv1w. cbn [edenot]. apply bv_eq.
    pose proof ha_argc as U. unfold APS.uE in U. cbn [edenot] in U.
    rewrite u_mul64, u_sltu64, u64_lit, U by lia.
    replace (1 <? Z.of_nat (length argv)) with true by (symmetry; apply Z.ltb_lt; lia).
    pose proof (u64_range (edenot E e_str1)). rewrite Z.mul_1_l, Z.mod_small by lia. reflexivity.
  - exfalso. destruct (xhi (kn ch) (EVar V_ARGC)) as [h|] eqn:Hx; [|discriminate]. apply Z.leb_le in H2.
    pose proof (xhi_sound asegs E _ (kn ch) (EVar V_ARGC) h (APS.co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) Hx) as Hb.
    pose proof ha_argc as U. unfold APS.uE in U. rewrite U in Hb. lia.
Qed.

Lemma ha_isp : alloc_top (m_vmmaps model) <= usp.
Proof.
  destruct (APS.cs_isp _ _ _ _ _ _ _ _ _ _ _ _ HC) as [I1 _]. unfold alloc_top, stack_max_size. rewrite I1, ha_sp0. lia.
Qed.

(* a piece of the block at or above the strings reads the same in the hand-off's memory *)
Lemma ha_tr : forall off bs, SB <= off -> off + Z.of_nat (length bs) <= TOP ->
  Mem.bytes_at asegs FULL0 off bs -> bytes_at asegs m off bs.
Proof.
  intros off bs H1 H2 B.
  pose proof (full_of_bytes asegs A ph sp brk0 mbase inp draw) as F. ha_feed F.
  pose proof ha_lay as (Y1 & Y2 & Y3 & Y4 & Y5). pose proof ha_isp as Hisp.
  pose proof ha_lens as (L1 & L2 & S1 & S2). unfold sp_window_lo, sp_window_hi in S1, S2.
  pose proof B as (B1 & B2 & B3). split; [exact B1|]. split; [exact B2|]. intros i Hi.
  specialize (F off bs ltac:(lia) H2 B i Hi).
  unfold mrd.
  rewrite (ha_visible (wa (off + Z.of_nat i))) by (rewrite wa_unsigned by lia; lia).
  rewrite ha_block.
  - unfold wa. rewrite F. symmetry. apply nth_error_nth'. exact Hi.
  - unfold argH0. cbv zeta. apply orb_true_iff. right. apply andb_true_iff.
    rewrite wa_unsigned by lia. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma ha_str0 : bytes_at asegs m (bv_unsigned (edenot E e_str0)) (nth 0 argv [] ++ [Z_to_bv 8 0])
  /\ usp + 8 + 8 * Z.of_nat (length argv) <= bv_unsigned (edenot E e_str0)
  /\ bv_unsigned (edenot E e_str0) + L0 + 1 <= USTACK_TOP - 10.
Proof.
  pose proof ha_lay as (Y1 & Y2 & Y3 & Y4 & Y5). pose proof ha_lens as (L1 & L2 & S1 & S2).
  pose proof (ha_tot0 argv ltac:(lia)) as T0. rewrite ha_ptr0.
  pose proof (pieces asegs A ph sp brk0 mbase inp draw) as PC. ha_feed PC.
  destruct PC as (_ & _ & _ & _ & _ & P5 & _).
  destruct (ha_flat0 argv ltac:(lia)) as [r Hf]. rewrite Hf in P5.
  apply Mem.bytes_at_app in P5. destruct P5 as [P5 _].
  split; [|split; [lia | unfold USTACK_TOP; lia]].
  apply ha_tr; [lia | rewrite length_app; cbn [length]; lia | exact P5].
Qed.

Lemma ha_str1 : (1 < length argv)%nat ->
  bytes_at asegs m (bv_unsigned (edenot E e_str1)) (nth 1 argv [] ++ [Z_to_bv 8 0])
  /\ usp + 8 + 8 * Z.of_nat (length argv) <= bv_unsigned (edenot E e_str1)
  /\ bv_unsigned (edenot E e_str1) + Z.of_nat (length (nth 1 argv [])) + 1 <= USTACK_TOP - 10.
Proof.
  intros Hk. pose proof ha_lay as (Y1 & Y2 & Y3 & Y4 & Y5). pose proof ha_lens as (L1 & L2 & S1 & S2).
  pose proof (ha_tot1 argv Hk) as T1. rewrite ha_ptr1.
  pose proof (pieces asegs A ph sp brk0 mbase inp draw) as PC. ha_feed PC.
  destruct PC as (_ & _ & _ & _ & _ & P5 & _).
  destruct (ha_flat1 argv Hk) as [r Hf]. rewrite Hf in P5.
  apply Mem.bytes_at_app in P5. destruct P5 as [_ P5]. apply Mem.bytes_at_app in P5. destruct P5 as [P5 _].
  rewrite length_app in P5. cbn [length] in P5.
  assert (Hq : SB + Z.of_nat (length (nth 0 argv []) + 1) = SB + L0 + 1) by lia. rewrite Hq in P5.
  split; [|split; [lia | unfold USTACK_TOP; lia]].
  apply ha_tr; [lia | rewrite length_app; cbn [length]; lia | exact P5].
Qed.

(* the slack after a string: the block's next bytes up to the next multiple of 8 *)
Lemma ha_slack_at : forall q, SB <= q <= TOP - 10 ->
  exists slack, bytes_at asegs m q slack /\ (- q) mod 8 <= Z.of_nat (length slack)
    /\ q + Z.of_nat (length slack) <= USTACK_TOP - 8.
Proof.
  intros q Hq. pose proof ha_lay as (Y1 & Y2 & Y3 & Y4 & Y5).
  set (r := (- q) mod 8).
  assert (Hr : 0 <= r < 8) by (unfold r; apply Z.mod_pos_bound; lia).
  assert (Hend : q + r <= TOP - 8).
  { unfold r. Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  pose proof (AsanInit.img_bytes asegs A ph sp brk0 mbase inp draw) as IB. ha_feed IB.
  set (img := entry_stack_image inp mbase ph (entry0 A) sp draw) in *.
  set (off := Z.to_nat (q - usp)).
  assert (Hoff : usp + Z.of_nat off = q) by (unfold off; lia).
  pose proof (Asan.W5A.AS.AsanInitMem.bytes_at_slice asegs FULL0 usp img off (Z.to_nat r) IB ltac:(unfold off; lia)) as
    S.
  rewrite Hoff in S.
  set (slack := firstn (Z.to_nat r) (skipn off img)) in *.
  assert (Hsl : length slack = Z.to_nat r) by (unfold slack; rewrite firstn_length, skipn_length; unfold off; lia).
  exists slack. split; [|split; [rewrite Hsl; lia | rewrite Hsl; unfold USTACK_TOP; lia]].
  apply ha_tr; [lia | rewrite Hsl; lia | exact S].
Qed.

Lemma ha_word0 : In (KWord (SA e_sp0 8) 8 e_str0) (kn ch).
Proof.
  unfold hs_argv_ok in HT. apply andb_prop in HT as [H1 _]. apply existsb_exists in H1 as (K & Hin & Heq).
  apply APS.kentry_eqb_eq in Heq. subst K. exact Hin.
Qed.

Lemma ha_kw : forall o v, In (KWord (SA e_sp0 o) 8 v) (kn ch) -> 0 <= o <= 16 ->
  bytes_at asegs m (usp + o) (le8 (edenot E v)).
Proof.
  intros o v Hin Ho.
  pose proof (hk_kword asegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok ha_argH_high E ch R FULL model HC A' HA'
                (SA e_sp0 o) 8 v Hin) as K.
  pose proof ha_sp0 as U. unfold APS.uE in U. unfold AX2S.estart in K. cbn [a_base a_off] in K. rewrite U in K.
  apply K. assert (UH : usp + 480 <= 2 ^ 47) by (eapply usp_hi; eassumption). lia.
Qed.

Lemma ha_wr : forall a bs, bytes_at asegs m a bs -> CEIL <= a -> a + Z.of_nat (length bs) <= 2 ^ 47 ->
  wr_at asegs m a (Z.of_nat (length bs)).
Proof.
  intros a bs (B1 & B2 & B3) Ha Hb. split; [lia|]. split; [lia|]. intros i Hi.
  assert (Hi' : (Z.to_nat i < length bs)%nat) by lia.
  pose proof (B3 (Z.to_nat i) Hi') as Hr. rewrite Z2Nat.id in Hr by lia.
  destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:Hn; [|apply nth_error_None in Hn; lia].
  pose proof HULL_ok as (H0 & H1 & H2 & H3).
  assert (Hseg : find_segment asegs (bv_unsigned (wa (a + i))) 1 = None).
  { apply SEGS_in_hull. unfold APS.in_hull. rewrite wa_unsigned by lia. apply andb_false_iff. right. apply Z.ltb_ge.
    unfold KHI, CEIL in *. lia. }
  unfold mrd in Hr. unfold wview. destruct (m (wa (a + i))) as [b'|] eqn:Hm; [discriminate|].
  exfalso. unfold ubsan_halts.Common.PropExec.seg_rom, memory_read in Hr. cbn [Z.of_N] in Hr. rewrite Hseg in Hr.
    discriminate.
Qed.

Theorem hi_argv_v6 : argv_rep_v6 argv m (usp + 8).
Proof.
  pose proof ha_lens as (L1 & L2 & S1 & S2). pose proof ha_lay as (Y1 & Y2 & Y3 & Y4 & Y5).
  unfold sp_window_lo, sp_window_hi, CEIL in *.
  pose proof (ha_kw 8 e_str0 ha_word0 ltac:(lia)) as K0.
  pose proof ha_str0 as (Q1 & Q2 & Q3). pose proof ha_ptr0 as P0.
  pose proof (ha_tot0 argv ltac:(lia)) as T0.
  unfold argv_rep_v6.
  destruct (Nat.ltb_spec 1 (length argv)) as [H2|H1].
  - destruct (ha_word1 H2) as (v & Hin & Hv).
    pose proof (ha_kw 16 v Hin ltac:(lia)) as K1.
    pose proof (ha_str1 H2) as (Q4 & Q5 & Q6). pose proof ha_ptr1 as P1. pose proof (ha_tot1 argv H2) as T1.
    exists [edenot E e_str0; edenot E v].
    assert (B : bytes_at asegs m (usp + 8) (le8 (edenot E e_str0) ++ le8 (edenot E v))).
    { apply bytes_at_app. split; [exact K0|]. rewrite length_le8. replace (usp + 8 + Z.of_nat 8) with (usp + 16) by lia. exact K1. }
    split; [|split; [|split]].
    + unfold u64arr. cbn [u64s]. rewrite app_nil_r. split; [exact B|].
      pose proof (ha_wr _ _ B ltac:(unfold CEIL; lia) ltac:(rewrite length_app, !length_le8; lia)) as W.
      rewrite length_app, !length_le8 in W. cbn [length]. exact W.
    + cbn [length]. lia.
    + intros i s0 p Hs Hp. destruct i as [|[|i]]; cbn [nth_error] in Hp; [| |destruct i; discriminate].
      * apply ha_some_eq in Hp. subst p. rewrite <- (nth_error_nth argv 0 [] Hs). split; [exact Q1|]. lia.
      * apply ha_some_eq in Hp. subst p. rewrite Hv. rewrite <- (nth_error_nth argv 1 [] Hs). split; [exact Q4|]. lia.
    + intros i s0 p Hs Hp. destruct i as [|[|i]]; cbn [nth_error] in Hp; [| |destruct i; discriminate].
      * apply ha_some_eq in Hp. subst p. rewrite <- (nth_error_nth argv 0 [] Hs). apply ha_slack_at. lia.
      * apply ha_some_eq in Hp. subst p. rewrite Hv. rewrite <- (nth_error_nth argv 1 [] Hs). apply ha_slack_at. lia.
  - exists [edenot E e_str0].
    split; [|split; [|split]].
    + unfold u64arr. cbn [u64s]. rewrite app_nil_r. split; [exact K0|].
      pose proof (ha_wr _ _ K0 ltac:(unfold CEIL; lia) ltac:(rewrite length_le8; lia)) as W.
      rewrite length_le8 in W. cbn [length]. exact W.
    + cbn [length]. lia.
    + intros i s0 p Hs Hp. destruct i as [|i]; cbn [nth_error] in Hp; [|destruct i; discriminate].
      apply ha_some_eq in Hp. subst p. rewrite <- (nth_error_nth argv 0 [] Hs). split; [exact Q1|]. lia.
    + intros i s0 p Hs Hp. destruct i as [|i]; cbn [nth_error] in Hp; [|destruct i; discriminate].
      apply ha_some_eq in Hp. subst p. rewrite <- (nth_error_nth argv 0 [] Hs). apply ha_slack_at. lia.
Qed.

(*                      D_defs          (        ,     item 3) states argv_rep with argv_rep_v6's bounds *)
Theorem hi_argv : argv_rep argv m (usp + 8).
Proof. exact hi_argv_v6. Qed.

End Argv.
