(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2PcbB — NEW (          ,           ; the RT-both re-chains Whole / Mem / File): the image-generic cell,
      shadow and memory lemmas the A re-chains import from UA_rt_plan_chainA (its pca lemmas), copied word for word
      from it (live md5                                   l.173-193, l.211-212, l.1624-1704) with the [psegs] notation
      bound to RtImageB.rtb_psegs and the prefix pca to pcb; pcb_stk_wmono is RtEnvB0's stk_wmonoA0 (the same proof at
      image B).  Kept apart from
             's UB_rt_plan_chain B texts so that the re-chains do not wait on them. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtEnvB0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition pcb_stk_wmono := RtEnvB0.stk_wmonoA0.

Lemma pcb_shad_add8 : forall x k, shad (x + 8 * k) = shad x + k.
Proof. intros x k. unfold shad. rewrite (Z.mul_comm 8 k), Z.div_add by lia. lia. Qed.

Lemma pcb_shad_mono : forall x y, x <= y -> shad x <= shad y.
Proof. intros x y H. unfold shad. pose proof (Z.div_le_mono x y 8 ltac:(lia) H). lia. Qed.

Lemma pcb_shad_lt : forall x y, x + 8 <= y -> shad x + 1 <= shad y.
Proof. intros x y H. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma pcb_land32 : forall x, Z.land x (-32) = x - x mod 32.
Proof.
  intros x.
  assert (E : Z.land x (-32) = x - Z.land x 31).
  { replace (-32) with (Z.lnot 31) by reflexivity. rewrite <- Z.sub_land_same_l. reflexivity. }
  assert (L : Z.land x 31 = x mod 32).
  { replace 31 with (Z.ones 5) by reflexivity. rewrite Z.land_ones by lia. reflexivity. }
  rewrite E, L. reflexivity.
Qed.

Lemma pcb_cs_c1 : forall l, cells_size (map C1 l) = length l.
Proof. induction l as [|b l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma pcb_roc_nil : forall (m : mem) A, 0 <= A <= 2 ^ 64 -> ro_cells psegs m A [].
Proof. intros m A H. split; [exact I|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

Lemma pcb_outside_app : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H1 H2; cbn in *; [exact H2|].
  destruct H1 as [A B]. split; [exact A| exact (IH W2 x B H2)].
Qed.

Fixpoint pcb_inb (W : list (Z * Z)) (a : Z) : bool :=
  match W with [] => false | (l, h) :: W' => ((l <=? a) && (a <? h)) || pcb_inb W' a end.

Lemma pcb_inb_outside : forall W a, pcb_inb W a = false -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; cbn in *; [exact I|].
  apply orb_false_iff in H. destruct H as [H1 H2]. split; [| exact (IH a H2)].
  destruct (Z.leb_spec l a); destruct (Z.ltb_spec a h); cbn in H1; try discriminate; lia.
Qed.

Lemma pcb_inb_inside : forall W a, pcb_inb W a = true -> ~ outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; cbn in *; [discriminate|].
  intros [Ho1 Ho2]. apply orb_true_iff in H. destruct H as [H|H].
  - apply andb_true_iff in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Ho1. lia.
  - exact (IH a H Ho2).
Qed.

Lemma pcb_wview_eq : forall (m m' : mem) x, m' x = m x -> wview psegs m' x = wview psegs m x.
Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Lemma pcb_mem_ok_eq : forall (m m' : mem) x, m' x = m x -> mem_ok_at psegs m' x = mem_ok_at psegs m x.
Proof. intros m m' x E. unfold mem_ok_at. rewrite E. reflexivity. Qed.

(** a write of [W1 ++ W2] seen as a write of [W1] then one of [W2] *)
Lemma pcb_munch_split : forall W1 W2 (m m'' : mem), munch (W1 ++ W2) m m'' -> wmono psegs m m'' ->
  mem_inv psegs m -> mem_inv psegs m'' ->
  exists m' : mem, munch W1 m m' /\ munch W2 m' m'' /\ wmono psegs m m' /\ wmono psegs m' m'' /\ mem_inv psegs m'.
Proof.
  intros W1 W2 m m'' MU WM MI MI''.
  set (m' := fun x : word => if pcb_inb W1 (bv_unsigned x) then m'' x else m x).
  assert (EQ1 : forall x, pcb_inb W1 (bv_unsigned x) = true -> m' x = m'' x)
    by (intros x E; unfold m'; rewrite E; reflexivity).
  assert (EQ2 : forall x, pcb_inb W1 (bv_unsigned x) = false -> m' x = m x)
    by (intros x E; unfold m'; rewrite E; reflexivity).
  exists m'. split; [|split; [|split; [|split]]].
  - intros x Hx. destruct (pcb_inb W1 (bv_unsigned x)) eqn:E.
    + exfalso. exact (pcb_inb_inside W1 _ E Hx).
    + exact (EQ2 x E).
  - intros x Hx. destruct (pcb_inb W1 (bv_unsigned x)) eqn:E.
    + symmetry. exact (EQ1 x E).
    + rewrite (EQ2 x E). apply MU. apply pcb_outside_app; [exact (pcb_inb_outside W1 _ E)| exact Hx].
  - intros x Hx. destruct (pcb_inb W1 (bv_unsigned x)) eqn:E.
    + rewrite (pcb_wview_eq m'' m' x (EQ1 x E)). exact (WM x Hx).
    + rewrite (pcb_wview_eq m m' x (EQ2 x E)). exact Hx.
  - intros x Hx. destruct (pcb_inb W1 (bv_unsigned x)) eqn:E.
    + rewrite <- (pcb_wview_eq m'' m' x (EQ1 x E)). exact Hx.
    + rewrite (pcb_wview_eq m m' x (EQ2 x E)) in Hx. exact (WM x Hx).
  - intros a. destruct (pcb_inb W1 (bv_unsigned a)) eqn:E.
    + rewrite (pcb_mem_ok_eq m'' m' a (EQ1 a E)). exact (MI'' a).
    + rewrite (pcb_mem_ok_eq m m' a (EQ2 a E)). exact (MI a).
Qed.

(** the bytes and words a frame relation keeps above its stack pointer *)
Lemma pcb_rw_agree : forall (m m' : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m' (wa (A + i)) = m (wa (A + i))) ->
  rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs E [[W (B0 & B1 & B2)] (R0 & R1 & R2)].
  pose proof (cells_bytes_length cs W) as L.
  split; [split; [exact W|]|].
  - split; [exact B0|]. split; [exact B1|]. intros i Hi. specialize (B2 i Hi). unfold mrd in *. rewrite E by lia.
    exact B2.
  - split; [exact R0|]. split; [exact R1|]. intros i Hi. rewrite (pcb_wview_eq m m' _ (E i Hi)). exact (R2 i Hi).
Qed.

Lemma pcb_ro_agree : forall (m m' : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m' (wa (A + i)) = m (wa (A + i))) ->
  ro_cells psegs m A cs -> ro_cells psegs m' A cs.
Proof.
  intros m m' A cs E [W (B0 & B1 & B2)].
  pose proof (cells_bytes_length cs W) as L.
  split; [exact W|]. split; [exact B0|]. split; [exact B1|]. intros i Hi. specialize (B2 i Hi). unfold mrd in *.
  rewrite E by lia. exact B2.
Qed.

(** byte blocks as single-byte cells (UA_rt_entry_plan l.249-273, lfa_ to pcb_) *)
Lemma pcb_c1_bytes : forall bs, cells_bytes (map C1 bs) = bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma pcb_c1_size : forall bs, cells_size (map C1 bs) = length bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma pcb_c1_wf : forall bs, cells_wf (map C1 bs).
Proof. induction bs as [|b bs IH]; cbn; [exact I|]. split; [exact I|exact IH]. Qed.
Lemma pcb_cb_to_c1 : forall segs m A n bs, rw_cells segs m A [CB n bs] ->
  length bs = n /\ rw_cells segs m A (map C1 bs).
Proof.
  intros segs m A n bs [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  cbn [cells_bytes cbytes cells_size csize] in Hb, Hw. rewrite app_nil_r in Hb. rewrite Nat.add_0_r in Hw.
  split; [exact Hl|]. split; [split|].
  - apply pcb_c1_wf.
  - rewrite pcb_c1_bytes. exact Hb.
  - rewrite pcb_c1_size, Hl. exact Hw.
Qed.
Lemma pcb_c1_to_cb : forall segs m A bs, rw_cells segs m A (map C1 bs) -> rw_cells segs m A [CB (length bs) bs].
Proof.
  intros segs m A bs [[_ Hb] Hw]. rewrite pcb_c1_bytes in Hb. rewrite pcb_c1_size in Hw.
  split; [split|].
  - cbn. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Hw.
Qed.
