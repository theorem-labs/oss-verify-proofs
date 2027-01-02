(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_plan_chainB — NEW (       ,           ; the RT-both harness chain merge,           s1): the plan
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
      part of LLVMFuzzerTestOneInput on the both-sanitizer round-trip image (RtImageB), the B twin of
      UA_rt_plan_chainA merged with UU_rt_plan_chainA.

    - [pcb_tail]: from rt_settings_decode's call (the state segments 2b / 2a leave) to the mode dispatch, on either
      arm (UB_rt_plan_chainB1-B4: one FK-parametric chain over UB_rt_entry_plan.lfb_ctx).
    - Section PCB (the laws and contracts of RtM2ShB / RtM2FsB, as UA_rt_plan_chainA's Section PCA):
      [pcb_real], the real arm (__asan_stack_malloc declined: segment 2a, then the tail) to RtM3DefsPB.plan_postB;
      [pcb_fake_obl], the fake arm as an obligation (proved in UB_rt_plan_fakeB); [pcb_chain], the entry, segment 1,
      the fake-stack call and the two arms: RtM3DefsPB.plan_chain_stmtB.

    The image-generic helpers of UA_rt_plan_chainA's sections 3 and 13 are copied word for word (they are proofs over
    the [psegs] notation, here RtImageB.rtb_psegs); the one image constant among them, the image's top         , is
    image B's         . *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 AsanUbsan.ZL2W.UB_rt_cur
  AsanUbsan.ZL2W.UB_rt_alloc AsanUbsan.ZL2W.UB_rt_piece AsanUbsan.ZL2W.UB_rt_entry_plan AsanUbsan.ZL2W.RtM2ShB
  AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.UB_rt_plan_chainB0 AsanUbsan.ZL2W.UB_rt_plan_chainB1
  AsanUbsan.ZL2W.UB_rt_plan_chainB2 AsanUbsan.ZL2W.UB_rt_plan_chainB3 AsanUbsan.ZL2W.UB_rt_plan_chainB4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain
  AsanUbsan.ZL2W.UB_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

                                                              
Lemma pca_land32 : forall x, Z.land x (-32) = x - x mod 32.
Proof.
  intros x.
  assert (E : Z.land x (-32) = x - Z.land x 31).
  { replace (-32) with (Z.lnot 31) by reflexivity. rewrite <- Z.sub_land_same_l. reflexivity. }
  assert (L : Z.land x 31 = x mod 32).
  { replace 31 with (Z.ones 5) by reflexivity. rewrite Z.land_ones by lia. reflexivity. }
  rewrite E, L. reflexivity.
Qed.

Lemma pca_cs_c1 : forall l, cells_size (map C1 l) = length l.
Proof. induction l as [|b l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma pca_roc_split : forall (m : mem) P (l : list byte) k,
  ro_cells psegs m P (map C1 l) ->
  ro_cells psegs m P (map C1 (firstn k l))
  /\ ro_cells psegs m (P + Z.of_nat (length (firstn k l))) (map C1 (skipn k l)).
Proof.
  intros m P l k H. rewrite <- (firstn_skipn k l) in H. rewrite map_app in H. apply roc_app in H.
  rewrite pca_cs_c1 in H. exact H.
Qed.

Lemma pca_ro_c1 : forall (m : mem) a b bs,
  ro_cells psegs m a (map C1 (b :: bs)) -> ro_cells psegs m a [C1 b] /\ ro_cells psegs m (a + 1) (map C1 bs).
Proof.
  intros m a b bs H. change (map C1 (b :: bs)) with ([C1 b] ++ map C1 bs) in H. apply roc_app in H.
  destruct H as [H1 H2]. split; [exact H1| exact H2].
Qed.

Lemma pca_roc_nil : forall (m : mem) A, 0 <= A <= 2 ^ 64 -> ro_cells psegs m A [].
Proof. intros m A H. split; [exact I|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

(** the bytes left after rt_piece moved the cursor over (at most) three of them *)
Lemma pca_move3 : forall (m : mem) P N (rest : list byte),
  ro_cells psegs m P (map C1 rest) -> length rest = Z.to_nat N -> 0 <= N ->
  ro_cells psegs m P (map C1 (firstn 3 rest))
  /\ ro_cells psegs m (P + Z.min N 3) (map C1 (skipn 3 rest))
  /\ length (skipn 3 rest) = Z.to_nat (N - Z.min N 3)
  /\ length (firstn 3 rest) = Z.to_nat (Z.min N 3).
Proof.
  intros m P N rest H L HN. destruct (pca_roc_split m P rest 3 H) as [H1 H2].
  rewrite length_firstn in H2. rewrite length_firstn, length_skipn.
  split; [exact H1|]. split; [eapply roc_eq; [exact H2| lia]|]. split; lia.
Qed.

(** any bytes of the free stack, as a block, a word, a half-word, a step slot *)
Lemma pca_stk_cb : forall (m : mem) lo hi A (n : nat), stk psegs m lo hi -> lo <= A -> A + Z.of_nat n <= hi ->
  exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m lo hi A n S H1 H2.
  destruct (stk_split psegs m lo (A + Z.of_nat n) hi S ltac:(lia)) as [S1 _].
  destruct (stk_carve psegs m lo (A + Z.of_nat n) n S1 ltac:(lia)) as [_ [bs B]].
  exists bs. replace A with (A + Z.of_nat n - Z.of_nat n) by lia. exact B.
Qed.

Lemma pca_stk_c8 : forall (m : mem) lo hi A, stk psegs m lo hi -> lo <= A -> A + 8 <= hi ->
  exists w : word, rw_cells psegs m A [C8 w].
Proof.
  intros m lo hi A S H1 H2. destruct (pca_stk_cb m lo hi A 8 S H1 ltac:(lia)) as [bs B].
  exists (le_bytes_to_word bs). exact (U_cells_conv.cc_cb8 psegs m A [] [] bs B).
Qed.

Lemma pca_stk_c4 : forall (m : mem) lo hi A, stk psegs m lo hi -> lo <= A -> A + 4 <= hi ->
  exists w : word, rw_cells psegs m A [C4 w].
Proof.
  intros m lo hi A S H1 H2. destruct (pca_stk_cb m lo hi A 4 S H1 ltac:(lia)) as [bs B].
  exists (le_bytes_to_word bs). exact (U_cells_conv.cc_cb4 psegs m A [] [] bs B).
Qed.

Lemma pca_stk_slot : forall (m : mem) lo hi A, stk psegs m lo hi -> lo <= A -> A + 20 <= hi ->
  exists a b c : word, rw_cells psegs m A [C8 a] /\ rw_cells psegs m (A + 8) [C8 b; C4 c].
Proof.
  intros m lo hi A S H1 H2.
  destruct (pca_stk_c8 m lo hi A S H1 ltac:(lia)) as [a Ha].
  destruct (pca_stk_c8 m lo hi (A + 8) S ltac:(lia) ltac:(lia)) as [b Hb].
  destruct (pca_stk_c4 m lo hi (A + 16) S ltac:(lia) ltac:(lia)) as [c Hc].
  exists a, b, c. split; [exact Ha|].
  change [C8 b; C4 c] with ([C8 b] ++ [C4 c]).
  eapply rwc_join; [exact Hb| exact Hc| cbn [cells_size csize]; lia].
Qed.

(*                                 (md5         ) l.1541-1590; image top          ->          *)
Lemma pca_find_segment_bounds : forall segs a n seg, find_segment segs a n = Some seg ->
  In seg segs /\ Z.of_N (seg_base seg) <= a /\ a + n <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg).
Proof.
  induction segs as [|s0 segs IH]; intros a n seg H; cbn in H; [discriminate|].
  destruct (_ && _) eqn:E.
  - injection H as <-. apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
    split; [left; reflexivity| lia].
  - destruct (IH a n seg H) as (I & B). split; [right; exact I| exact B].
Qed.

Lemma pca_seg_top : forallb (fun seg => Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? 0x5ff000) psegs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma pca_find_none : forall x, 0x5ff000 <= x -> find_segment psegs x 1 = None.
Proof.
  intros x H. destruct (find_segment psegs x 1) as [seg|] eqn:F; [| reflexivity].
  destruct (pca_find_segment_bounds _ _ _ _ F) as (I & B1 & B2).
  pose proof pca_seg_top as T. rewrite forallb_forall in T. specialize (T seg I). apply Z.leb_le in T. lia.
Qed.

(** a byte the memory holds above the image is writable *)
Lemma pca_rw_high : forall (m : mem) A bs, 0x5ff000 <= A -> bytes_at psegs m A bs ->
  rw_cells psegs m A [CB (length bs) bs].
Proof.
  intros m A bs HA B. pose proof B as (B0 & B1 & B2).
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. specialize (B2 (Z.to_nat i) ltac:(lia)).
    replace (A + Z.of_nat (Z.to_nat i)) with (A + i) in B2 by lia.
    destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:E; [| apply nth_error_None in E; lia].
    unfold wview. destruct (m (wa (A + i))) as [b'|] eqn:EM; [discriminate|].
    exfalso. unfold mrd in B2. rewrite EM in B2.
    unfold seg_rom, memory_read in B2. change (Z.of_N 1) with 1 in B2.
    rewrite wa_unsigned in B2 by lia. rewrite (pca_find_none (A + i) ltac:(lia)) in B2. discriminate.
Qed.

(** a zero shadow run from its granules *)
Lemma pca_zsh_run : forall (m : mem) A (k : nat), A mod 8 = 0 -> 0 <= A -> shad A + Z.of_nat k <= 2 ^ 64 ->
  (forall i, 0 <= i < Z.of_nat k -> zshR psegs m (A + 8 * i) 1) -> zshR psegs m A k.
Proof.
  intros m A k HA HA0 HB H. unfold zshR. split; [unfold shad, SHB; Z.div_mod_to_equations; lia|].
  split; [rewrite repeat_length; exact HB|].
  intros i Hi. rewrite repeat_length in Hi.
  destruct (H (Z.of_nat i) ltac:(lia)) as (_ & _ & Hb). specialize (Hb 0%nat ltac:(cbn; lia)).
  rewrite pca_shad_add8 in Hb. cbn [nth_error] in Hb.
  replace (shad A + Z.of_nat i + Z.of_nat 0) with (shad A + Z.of_nat i) in Hb by lia.
  rewrite Hb. symmetry. apply nth_error_repeat. exact Hi.
Qed.

                                                                
Lemma pca_outside_app : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H1 H2; cbn in *; [exact H2|].
  destruct H1 as [A B]. split; [exact A| exact (IH W2 x B H2)].
Qed.

Fixpoint pca_inb (W : list (Z * Z)) (a : Z) : bool :=
  match W with [] => false | (l, h) :: W' => ((l <=? a) && (a <? h)) || pca_inb W' a end.

Lemma pca_inb_outside : forall W a, pca_inb W a = false -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; cbn in *; [exact I|].
  apply orb_false_iff in H. destruct H as [H1 H2]. split; [| exact (IH a H2)].
  destruct (Z.leb_spec l a); destruct (Z.ltb_spec a h); cbn in H1; try discriminate; lia.
Qed.

Lemma pca_inb_inside : forall W a, pca_inb W a = true -> ~ outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; cbn in *; [discriminate|].
  intros [Ho1 Ho2]. apply orb_true_iff in H. destruct H as [H|H].
  - apply andb_true_iff in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Ho1. lia.
  - exact (IH a H Ho2).
Qed.

Lemma pca_wview_eq : forall (m m' : mem) x, m' x = m x -> wview psegs m' x = wview psegs m x.
Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Lemma pca_mem_ok_eq : forall (m m' : mem) x, m' x = m x -> mem_ok_at psegs m' x = mem_ok_at psegs m x.
Proof. intros m m' x E. unfold mem_ok_at. rewrite E. reflexivity. Qed.

(** a write of [W1 ++ W2] seen as a write of [W1] then one of [W2] *)
Lemma pca_munch_split : forall W1 W2 (m m'' : mem), munch (W1 ++ W2) m m'' -> wmono psegs m m'' ->
  mem_inv psegs m -> mem_inv psegs m'' ->
  exists m' : mem, munch W1 m m' /\ munch W2 m' m'' /\ wmono psegs m m' /\ wmono psegs m' m'' /\ mem_inv psegs m'.
Proof.
  intros W1 W2 m m'' MU WM MI MI''.
  set (m' := fun x : word => if pca_inb W1 (bv_unsigned x) then m'' x else m x).
  assert (EQ1 : forall x, pca_inb W1 (bv_unsigned x) = true -> m' x = m'' x)
    by (intros x E; unfold m'; rewrite E; reflexivity).
  assert (EQ2 : forall x, pca_inb W1 (bv_unsigned x) = false -> m' x = m x)
    by (intros x E; unfold m'; rewrite E; reflexivity).
  exists m'. split; [|split; [|split; [|split]]].
  - intros x Hx. destruct (pca_inb W1 (bv_unsigned x)) eqn:E.
    + exfalso. exact (pca_inb_inside W1 _ E Hx).
    + exact (EQ2 x E).
  - intros x Hx. destruct (pca_inb W1 (bv_unsigned x)) eqn:E.
    + symmetry. exact (EQ1 x E).
    + rewrite (EQ2 x E). apply MU. apply pca_outside_app; [exact (pca_inb_outside W1 _ E)| exact Hx].
  - intros x Hx. destruct (pca_inb W1 (bv_unsigned x)) eqn:E.
    + rewrite (pca_wview_eq m'' m' x (EQ1 x E)). exact (WM x Hx).
    + rewrite (pca_wview_eq m m' x (EQ2 x E)). exact Hx.
  - intros x Hx. destruct (pca_inb W1 (bv_unsigned x)) eqn:E.
    + rewrite <- (pca_wview_eq m'' m' x (EQ1 x E)). exact Hx.
    + rewrite (pca_wview_eq m m' x (EQ2 x E)) in Hx. exact (WM x Hx).
  - intros a. destruct (pca_inb W1 (bv_unsigned a)) eqn:E.
    + rewrite (pca_mem_ok_eq m'' m' a (EQ1 a E)). exact (MI'' a).
    + rewrite (pca_mem_ok_eq m m' a (EQ2 a E)). exact (MI a).
Qed.

(** the bytes and words a frame relation keeps above its stack pointer *)
Lemma pca_rw_agree : forall (m m' : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m' (wa (A + i)) = m (wa (A + i))) ->
  rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs E [[W (B0 & B1 & B2)] (R0 & R1 & R2)].
  pose proof (cells_bytes_length cs W) as L.
  split; [split; [exact W|]|].
  - split; [exact B0|]. split; [exact B1|]. intros i Hi. specialize (B2 i Hi). unfold mrd in *. rewrite E by lia.
    exact B2.
  - split; [exact R0|]. split; [exact R1|]. intros i Hi. rewrite (pca_wview_eq m m' _ (E i Hi)). exact (R2 i Hi).
Qed.

Lemma pca_ro_agree : forall (m m' : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m' (wa (A + i)) = m (wa (A + i))) ->
  ro_cells psegs m A cs -> ro_cells psegs m' A cs.
Proof.
  intros m m' A cs E [W (B0 & B1 & B2)].
  pose proof (cells_bytes_length cs W) as L.
  split; [exact W|]. split; [exact B0|]. split; [exact B1|]. intros i Hi. specialize (B2 i Hi). unfold mrd in *.
  rewrite E by lia. exact B2.
Qed.

Lemma pca_stk_agree : forall (m m' : mem) lo hi,
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a)) -> stk psegs m lo hi -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi E (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw (b & Hb)]. split.
  - rewrite (pca_wview_eq m m' _ (E a Ha)). exact Hw.
  - exists b. unfold mrd in *. rewrite (E a Ha). exact Hb.
Qed.

Lemma pca_zshR_agree : forall (m m' : mem) A k,
  (forall i, 0 <= i < Z.of_nat k -> m' (wa (shad A + i)) = m (wa (shad A + i))) ->
  zshR psegs m A k -> zshR psegs m' A k.
Proof.
  intros m m' A k E Z. unfold zshR, bytes_at in *. destruct Z as (B0 & B1 & B2). rewrite repeat_length in *.
  split; [exact B0|]. split; [exact B1|]. intros i Hi. specialize (B2 i Hi). unfold mrd in *.
  rewrite E by lia. exact B2.
Qed.

Lemma pca_acc_agree : forall (m m' : mem) a n,
  (forall x, a <= x < a + n -> m' (wa (shad x)) = m (wa (shad x))) -> acc psegs m a n -> acc psegs m' a n.
Proof.
  intros m m' a n E H i Hi. destruct (H i Hi) as [b [B OK]]. exists b. split; [| exact OK].
  unfold bytes_at in *. destruct B as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|].
  intros j Hj. specialize (B2 j Hj). cbn [length] in Hj. replace j with 0%nat in * by lia.
  unfold mrd in *. replace (shad (a + i) + Z.of_nat 0) with (shad (a + i)) in * by lia.
  rewrite (E (a + i)) by lia. exact B2.
Qed.

(** ** The tail: rt_settings_decode's call to the mode dispatch, on either arm *)
Theorem pcb_tail : forall (gp tp t0 t1 t2 a2 a4 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word)
    (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP D SZ : Z) (bs jk j64 j96 j128 : list byte),
  (SP <= FB + 1072 \/ rtb_settings_decode_stmtF) ->
  keepB m lo SP0 S1 FB FK SP D SZ bs ->
  rw_cells psegs m FB [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk] ->
  rw_cells psegs m (shad FB) [CB 196 lfb_sh1] ->
  rw_cells psegs m (S1 + 24) (lfb_loc FB FK D SZ j64 j96 j128) ->
  evt psegs (dpostB gp tp (wz (FB + 512)) (wz (FB + 448)) Fr fc lo SP0 S1 FB FK SP D SZ m bs)
    (MS (mkR (wz lfb_ret_sd) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz (FB + 1072)) a2
             (wz rtb_entry_entry) a4 (wz FK) a6 a7 (wz (FB + 512)) (wz (shad FB)) s4 s5 s6 (wz SHB) (wz SZ) (wz D) (wz (FB + 448)) (wz FB) t3 t4 t5 t6)
        Fr (wz rtb_settings_decode_entry) fc None m (seg_rom psegs)).
Proof.
  intros until j128. intros SDX K FRH FSH LOC.
  destruct (loc_split m S1 FB FK D SZ j64 j96 j128 LOC) as (_ & _ & _ & L80 & _ & _ & _).
  assert (L88 : rw_cells psegs m (S1 + 88) [C8 (wz (FB + 1072))]).
  { change [C8 (wz (FB + 32)); C8 (wz (FB + 1072))] with ([C8 (wz (FB + 32))] ++ [C8 (wz (FB + 1072))]) in L80.
    apply rwc_app in L80. destruct L80 as [_ L80]. eapply rwc_eq; [exact L80| cbn [cells_size csize]; lia]. }
  assert (DL : forall n ms, (n <= 7)%nat -> dinvB gp tp (wz (FB + 512)) (wz (FB + 448)) Fr fc lo SP0 S1 FB FK SP D SZ m bs (7 - n) ms ->
                 evt psegs (dinvB gp tp (wz (FB + 512)) (wz (FB + 448)) Fr fc lo SP0 S1 FB FK SP D SZ m bs 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply (pcb_dloop gp tp (wz (FB + 512)) (wz (FB + 448)) Fr fc lo SP0 S1 FB FK SP D SZ m bs (7 - S n)); [exact K| lia| exact H]|].
      intros ms' H'. apply IH; [lia|]. replace (7 - n)%nat with (S (7 - S n)) by lia. exact H'. }
  assert (IL : forall n ms, (n <= 7)%nat -> iinvB gp tp (wz (FB + 512)) (wz (FB + 448)) Fr fc lo SP0 S1 FB FK SP D SZ m bs (7 - n) ms ->
                 evt psegs (iinvB gp tp (wz (FB + 512)) (wz (FB + 448)) Fr fc lo SP0 S1 FB FK SP D SZ m bs 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply (pcb_iloop gp tp (wz (FB + 512)) (wz (FB + 448)) Fr fc lo SP0 S1 FB FK SP D SZ m bs (7 - S n)); [exact K| lia| exact H]|].
      intros ms' H'. apply IH; [lia|]. replace (7 - n)%nat with (S (7 - S n)) by lia. exact H'. }
  eapply evt_cut; [eapply pcb_prefix; [exact SDX| exact K| exact FRH| exact FSH| exact LOC]|]. intros ms0 H0.
  eapply evt_cut; [apply (DL 7%nat); [lia| exact H0]|]. intros ms1 H1.
  eapply evt_cut; [eapply pcb_dlast; [exact K| exact L88| exact H1]|]. intros ms2 H2.
  eapply evt_cut; [apply (IL 7%nat); [lia| exact H2]|]. intros ms3 H3.
  eapply pcb_ilast; [exact K| exact H3].
Qed.

(** the frame's 1568 bytes: its shadow bytes' range *)
Lemma pcb_sha_of : forall FB, FB mod 8 = 0 -> sha_of FB 1568 = (shad FB, shad FB + 196).
Proof. intros FB H. unfold sha_of, shad. f_equal. Z.div_mod_to_equations. lia. Qed.

(** the spill slots as the plan part leaves them, from their parts *)
Lemma pcb_loc_join : forall m S1 FB FK P N j96,
  rw_cells psegs m (S1 + 24) [C8 (wz (FB + 688))] ->
  rw_cells psegs m (S1 + 32) [C8 (wz (FB + 528)); C8 (wz (FB + 480)); C8 (wz (FB + 416)); C8 (wz FK)] ->
  rw_cells psegs m (S1 + 64) [C8 (wz (-1 - (FB + 1120))); C8 (wz (FB + 1120))] ->
  rw_cells psegs m (S1 + 80) [C8 (wz (FB + 32)); C8 (wz (FB + 1072))] ->
  rw_cells psegs m (S1 + 96) [CB 24 j96; C8 (wz FB)] ->
  rw_cells psegs m (S1 + 128) [C8 (wz P)] ->
  rw_cells psegs m (S1 + 136) [C8 (wz (P + N)); C8 (wz 0)] ->
  rw_cells psegs m (S1 + 24) (m3b_loc FB FK P N j96).
Proof.
  intros m S1 FB FK P N j96 L1 L2 L3 L4 L5 L6 L7. unfold m3b_loc.
  change [C8 (wz (FB + 688)); C8 (wz (FB + 528)); C8 (wz (FB + 480)); C8 (wz (FB + 416)); C8 (wz FK);
          C8 (wz (-1 - (FB + 1120))); C8 (wz (FB + 1120)); C8 (wz (FB + 32)); C8 (wz (FB + 1072)); CB 24 j96; C8 (wz FB);
          C8 (wz P); C8 (wz (P + N)); C8 (wz 0)]
    with ([C8 (wz (FB + 688))] ++ [C8 (wz (FB + 528)); C8 (wz (FB + 480)); C8 (wz (FB + 416)); C8 (wz FK)]
          ++ [C8 (wz (-1 - (FB + 1120))); C8 (wz (FB + 1120))] ++ [C8 (wz (FB + 32)); C8 (wz (FB + 1072))]
          ++ [CB 24 j96; C8 (wz FB)] ++ [C8 (wz P)] ++ [C8 (wz (P + N)); C8 (wz 0)]).
  apply (rwc_join _ _ (S1 + 32)); [exact L1| | cbn [cells_size csize]; lia].
  apply (rwc_join _ _ (S1 + 64)); [exact L2| | cbn [cells_size csize]; lia].
  apply (rwc_join _ _ (S1 + 80)); [exact L3| | cbn [cells_size csize]; lia].
  apply (rwc_join _ _ (S1 + 96)); [exact L4| | cbn [cells_size csize]; lia].
  apply (rwc_join _ _ (S1 + 128)); [exact L5| | cbn [cells_size csize]; lia].
  apply (rwc_join _ _ (S1 + 136)); [exact L6| exact L7| cbn [cells_size csize]; lia].
Qed.

(** ** The composition, under the laws *)

Section PCB.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis LSE : law_sha_env env.
Hypothesis LIMG : law_lo_img env rta_img_hi.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSA : law_sha_apart env client.
Hypothesis LSFREE : law_sha_free env frame.
Hypothesis LSOWN : law_sha_own env frame ffr.
Hypothesis FSM : rta_fsm_spec env frame client ffr fsstk ffresh ffrel ffcells ffheld.
Hypothesis L_fkeep : law_frame_keeps frame.
Hypothesis L_fresh : law_ff_fresh env ffresh.

Lemma pcb_implM_tt : forall {B} (c : @M St B) s Q ms,
  implM psegs (mbind (mret tt) (fun _ => c)) s Q ms -> implM psegs c s Q ms.
Proof. intros B c s Q ms H. exact H. Qed.

(** the shadow of every address below sp lies below lo (UA_rt_plan_chainA.pca_shl_env) *)
Lemma pcb_shl_env : forall c s m (sp tp : word) lo, env c s m [] sp tp lo -> 0 <= lo < bv_unsigned sp ->
  forall x, 0 <= x < bv_unsigned sp -> shad x < lo.
Proof.
  intros c s m sp tp lo E HL x Hx.
  pose proof LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
  assert (EL : env c s m [] (wz lo) tp lo).
  { eapply L_push; [exact E| rewrite UL; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E]. }
  assert (CL : client c s (wz lo) lo (bv_unsigned sp - lo)) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
  destruct (Z_lt_ge_dec x lo) as [Hl|Hl].
  - pose proof (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) lo EL CL ltac:(lia)) as H.
    pose proof (pca_shad_mono x lo ltac:(lia)). lia.
  - exact (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) x EL CL ltac:(lia)).
Qed.

(** The real arm, from the fake-stack call's return with a0 = 0: segment 2a, then the tail, to the plan's post *)
Theorem pcb_real : forall {A : Type} (k : rt_plan -> list Z -> @M St A) (Q : A -> St -> machine_state -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (c : Cl) (s : St) (lo D SZ : Z)
    (bs jx : list byte) (m1 : mem) (s' : St) (m2 : mem)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m [] sp tp lo -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 -> 0 <= lo ->
  lo + 4384 <= bv_unsigned sp ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (forall s'' ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest) ->
     plan_postB env frame client ffr ffrel ffcells ffheld c s m sp gp tp lo bs
       (lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) pl rest s'' ms' ->
     implM psegs (k pl (map (fun b => bv_unsigned b) rest)) s'' Q ms') ->
  rw_cells psegs m1 (bv_unsigned sp - 256) ([C8 (wz 0); CB 144 jx] ++ lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  munch [(bv_unsigned sp - 256, bv_unsigned sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
  frm0 fc -> env c s' m2 [] (wz (Z.land (bv_unsigned sp - 256) (-32))) tp lo ->
  frame c s s' m1 m2 (wz (Z.land (bv_unsigned sp - 256) (-32))) [] ->
  (forall s1 m1, ffrel s1 m1) ->
  implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s' Q
    (MS (mkR (wz lfb_ret_f) (wz (Z.land (bv_unsigned sp - 256) (-32))) gp tp t0 t1 t2 (wz (bv_unsigned sp))
             (wz (Z.land (bv_unsigned sp - 256) (-32))) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) (wz SZ) (wz D)
             s10 s11 t3 t4 t5 t6) F (wz lfb_ret_f) fc None m2 (seg_rom psegs)).
Proof.
  intros A k Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo D SZ bs jx m1 s' m2
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc E0 SPA SPB LO0 LOSP HD HSZ HDL DAT LEN CLI AC ZF K TOPI MU1 WM1 MI1
    FRM E2 FR2 REL.
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (pcb_shl_env c s m sp tp lo E0 ltac:(lia)) as SHL.
  set (SP0 := bv_unsigned sp) in *.
  set (S1 := Z.land (SP0 - 256) (-32)) in *.
  set (FB := S1 - 1568).
  assert (ES1 : S1 = Z.land (SP0 - 256) (-32)) by reflexivity.
  assert (EFB : FB = S1 - 1568) by reflexivity.
  pose proof (lfb_land32 (SP0 - 256)) as PB. rewrite <- ES1 in PB.
  assert (S1R : SP0 - 287 <= S1 <= SP0 - 256 /\ S1 mod 32 = 0).
  { rewrite PB. pose proof (Z.mod_pos_bound (SP0 - 256) 32 ltac:(lia)). pose proof (Z.div_mod (SP0 - 256) 32 ltac:(lia)).
    split; [lia|]. rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity. }
  destruct S1R as [S1R S1M].
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (FBM : FB mod 32 = 0) by (rewrite EFB; Z.div_mod_to_equations; lia).
  assert (F8 : FB mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SHF : shad FB + 196 <= lo).
  { pose proof (SHL (FB + 8 * 195) ltac:(lia)) as H. rewrite pca_shad_add8 in H. lia. }
  assert (SHO : shad (S1 + 128) + 3 <= lo).
  { pose proof (SHL (S1 + 128 + 8 * 2) ltac:(lia)) as H. rewrite pca_shad_add8 in H. lia. }
  assert (SHFS : shad FB + 196 <= shad (S1 + 128)).
  { replace FB with (S1 - 8 * 196) by lia.
    pose proof (pca_shad_add8 (S1 - 8 * 196) 196) as H. replace (S1 - 8 * 196 + 8 * 196) with S1 in H by lia.
    pose proof (pca_shad_mono S1 (S1 + 128) ltac:(lia)). lia. }
  destruct (LSE _ _ _ _ _ _ _ E2) as ((SC2 & _ & TB2) & DYN).
  assert (SHBF : 2147450880 <= shad FB) by (unfold shad, SHB; pose proof (Z.div_pos FB 8 ltac:(lia) ltac:(lia)); lia).
  (* segment 1's writes keep env at sp; env at S1 *)
  assert (MU1' : munch ((lo, SP0) :: fp_of addr []) m m1) by (eapply munch_weaken; [| exact MU1]; sfp).
  destruct (L_own c s m m1 [] sp tp lo E0 MU1' WM1 MI1) as [E1 F01].
  assert (E1S : env c s m1 [] (wz S1) tp lo)
    by (eapply L_push; [exact E0| rewrite US1; lia| exact MU1'| exact WM1| exact MI1]).
  (* the stack above S1 survives the call *)
  assert (STM : stk psegs m lo SP0) by exact (L_stk _ _ _ _ _ _ _ E0).
  assert (STU1 : stk psegs m1 S1 SP0).
  { pose proof (pca_stk_wmono m m1 lo SP0 STM WM1) as H. exact (proj2 (stk_split psegs m1 lo S1 SP0 H ltac:(lia))). }
  assert (AB : forall a, S1 <= a < SP0 -> m2 (wa a) = m1 (wa a)).
  { intros a Ha. apply (L_above c s s' m1 m2 (wz S1) [] (wa a) FR2); [rewrite US1, wa_unsigned by lia; lia| exact I]. }
  assert (STU2 : stk psegs m2 S1 SP0) by exact (pca_stk_agree m1 m2 S1 SP0 AB STU1).
  assert (E2' : env c s' m2 [] sp tp lo)
    by (eapply L_pop; [exact E2| exact E0| rewrite US1; lia| rewrite US1; exact STU2]).
  set (XF := [sha_of FB 1568; (FB, FB + 1568)]).
  assert (FRC : frame c s s' m1 m2 sp XF) by (eapply L_fmono; [exact FR2| rewrite US1; lia| intros x _; exact I]).
  assert (STK2 : stk psegs m2 lo S1) by (pose proof (L_stk _ _ _ _ _ _ _ E2) as H; rewrite US1 in H; exact H).
  pose proof (L_mi _ _ _ _ _ _ _ E2) as MI2.
  (* the frame's shadow is zero at the call's return *)
  assert (ZG : forall i, 0 <= i < Z.of_nat 196 -> zshR psegs m2 (FB + 8 * i) 1).
  { intros i Hi. change (Z.of_nat 196) with 196 in Hi.
    assert (A8 : (FB + 8 * i) mod 8 = 0) by (Z.div_mod_to_equations; lia).
    pose proof (ZF (FB + 8 * i) ltac:(lia) ltac:(lia) A8) as Z0.
    pose proof (SHL (FB + 8 * i) ltac:(lia)) as SHi.
    assert (Z1 : zshR psegs m1 (FB + 8 * i) 1).
    { eapply zshR_munch; [exact Z0| exact MU1|]. cbn [disjoint_from]. split; [|exact I].
      change (Z.of_nat 1) with 1. lia. }
    eapply (LSFREE c s s' m1 m2 [] (wz S1) tp lo [] (FB + 8 * i));
      [exact E1S| exact FR2| lia| rewrite US1; lia| exact A8| exact I| exact Z1]. }
  assert (SHZ : zshR psegs m2 FB 196).
  { apply pca_zsh_run; [exact F8| lia| | exact ZG]. change (Z.of_nat 196) with 196. lia. }
  assert (SHRW : rw_cells psegs m2 (shad FB) [CB 196 (repeat z8 196)]).
  { pose proof (pca_rw_high m2 (shad FB) (repeat z8 196) ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia) SHZ)
      as H. rewrite repeat_length in H. exact H. }
  destruct (pca_stk_cb m2 S1 SP0 (S1 + 24) 128 STU2 ltac:(lia) ltac:(lia)) as [jl JL].
  assert (P0 : lfb_p0 D = D) by (unfold lfb_p0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
  assert (N0 : lfb_n0 D SZ = SZ) by (unfold lfb_n0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
  assert (EFBl : FB = Z.land (S1 - 1568) (-32)) by (rewrite lfb_land32, EFB; Z.div_mod_to_equations; lia).
  (* the input and its shadow, at m2 *)
  assert (DSH : SZ = 0 \/ shad FB + 196 <= D \/ D + SZ <= shad FB).
  { destruct (Z.eq_dec SZ 0) as [Z0|Z0]; [left; exact Z0| right].
    assert (UFB : bv_unsigned (wz FB) = FB) by (apply unsigned_lit; lia).
    assert (EFBe : env c s m [] (wz FB) tp lo)
      by (eapply L_push; [exact E0| rewrite UFB; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E0]).
    assert (CA : client c s (wz FB) FB 1568) by (eapply L_cown; [exact E0| rewrite UFB; lia| lia]).
    assert (CB : client c s (wz FB) D SZ) by (eapply L_cmono; [exact CLI| rewrite UFB; lia]).
    destruct (sha_apart_iv env client c s m [] (wz FB) tp lo FB 1568 D SZ LSA EFBe CA CB ltac:(lia) ltac:(lia))
      as [H|H]; [left| right; exact H].
    replace (FB + 1568 - 1) with (FB + 8 * 195 + 7) in H by lia.
    assert (E7 : shad (FB + 8 * 195 + 7) = shad FB + 195) by (unfold shad; Z.div_mod_to_equations; lia).
    lia. }
  assert (DAT2 : ro_cells psegs m2 D (map C1 bs)).
  { assert (DAT1 : ro_cells psegs m1 D (map C1 bs))
      by (eapply ro_cells_transport; [exact DAT| exact MU1| rewrite pca_cs_c1, LEN, Z2Nat.id by lia; dj]).
    apply (pca_ro_agree m1 m2 D _); [| exact DAT1]. intros i Hi. rewrite pca_cs_c1, LEN, Z2Nat.id in Hi by lia.
    eapply (L_ckeep c s s' m1 m2 (wz S1) [] D SZ (wa (D + i)) FR2);
      [eapply L_cmono; [exact CLI| rewrite US1; lia]| rewrite wa_unsigned by lia; lia| exact I]. }
  assert (AC2 : acc psegs m2 D SZ).
  { assert (AC1 : acc psegs m1 D SZ).
    { eapply acc_munch_lo; [exact MU1| | | exact AC]; [intros x Hx; apply SHL; lia| repeat constructor; cbn; lia]. }
    apply (pca_acc_agree m1 m2 D SZ); [| exact AC1]. intros x Hx.
    apply (LSF c s s' m1 m2 (wz S1) [] D SZ x FR2); [eapply L_cmono; [exact CLI| rewrite US1; lia]| lia| exact I]. }
  (* the take-out slot's and the cursor's shadow (S1 + 128 .. S1 + 152), zero at m2 *)
  assert (ZO2 : zshR psegs m2 (S1 + 128) 3).
  { assert (Z0 : zshR psegs m (S1 + 128) 3).
    { apply pca_zsh_run; [Z.div_mod_to_equations; lia| lia| change (Z.of_nat 3) with 3; lia|].
      intros i Hi. change (Z.of_nat 3) with 3 in Hi. apply ZF; [lia| lia| Z.div_mod_to_equations; lia]. }
    assert (Z1 : zshR psegs m1 (S1 + 128) 3).
    { eapply zshR_munch; [exact Z0| exact MU1|]. change (Z.of_nat 3) with 3. dj. }
    apply (pca_zshR_agree m1 m2 (S1 + 128) 3); [| exact Z1]. intros i Hi. change (Z.of_nat 3) with 3 in Hi.
    rewrite <- (pca_shad_add8 (S1 + 128) i).
    apply (LSF c s s' m1 m2 (wz S1) [] (S1 + 128) 24 (S1 + 128 + 8 * i) FR2);
      [eapply L_cown; [exact E0| rewrite US1; lia| lia]| lia| exact I]. }
  (* segment 2a, then the tail, as one evt *)
  eapply (implM_evt psegs _ s' Q (fun ms4 => exists (jk j64 j96 j128 : list byte) (m3 : mem),
      rw_cells psegs m3 (shad FB) [CB 196 lfb_sh1]
      /\ rw_cells psegs m3 FB [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk]
      /\ rw_cells psegs m3 (S1 + 24) (lfb_loc FB 0 D SZ j64 j96 j128)
      /\ stk psegs m3 lo FB
      /\ munch [(S1 - 4096, S1); (S1 + 24, S1 + 152); (shad FB, shad FB + 196)] m2 m3
      /\ wmono psegs m2 m3 /\ mem_inv psegs m3 /\ keepB m3 lo SP0 S1 FB 0 FB D SZ bs
      /\ dpostB gp tp (wz (FB + 512)) (wz (FB + 448)) F fc lo SP0 S1 FB 0 FB D SZ m3 bs ms4)).
  { eapply evt_cut.
    { apply (lfb_s2a_proof gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6 F fc m2 lo SP0 S1 FB
               D SZ (repeat z8 196) jl);
        first [exact STK2| exact ES1| exact EFBl| exact SHRW| exact JL| exact SC2| exact MI2| exact DYN| assumption
              | lia]. }
    intros ms3 (jk & j64 & j96 & j128 & a2x & a4x & m3 & -> & HD3 & SH3 & LOC3 & ST3 & MU3 & WM3 & MI3).
    rewrite P0, N0 in *.
    (* the facts the tail keeps, at m3 *)
    assert (MD3 : forall a n, a + n <= lo -> a + n <= shad FB \/ shad FB + 196 <= a ->
                    disjoint_from [(S1 - 4096, S1); (S1 + 24, S1 + 152); (shad FB, shad FB + 196)] a n).
    { intros a n H1 H2. cbn [disjoint_from]. repeat split; lia. }
    assert (KP3 : keepB m3 lo SP0 S1 FB 0 FB D SZ bs).
    { split; [|split; [exact SHL|split; [exact LOSP|]]].
      - unfold lfb_ctx. split; [lia|]. split; [lia|]. split; [exact SPA|]. split; [exact ES1|]. split; [lia|].
        split; [intros _; split; [exact EFBl| reflexivity]|]. split; [intros E; exfalso; apply E; reflexivity|].
        split; [exact ST3|]. split; [lia|]. split; [exact DYN|]. split; [exact SHF|]. split; [exact SHO|].
        split; [left; exact SHFS|].
        split; [|split; [eapply zshR_munch; [exact ZO2| exact MU3|]; change (Z.of_nat 3) with 3; cbn [disjoint_from];
                          repeat split; lia| exact MI3]].
        unfold UB_rt_cur.rtb_shadow_cells in SC2 |- *. destruct SC2 as [G1 G2].
        split; [eapply ro_cells_transport; [exact G1| exact MU3|]| eapply ro_cells_transport; [exact G2| exact MU3|]];
          apply MD3; unfold rtb_got_shadow, rtb_shadow_dyn in *; cbn [cells_size csize]; try lia;
          left; unfold rtb_got_shadow, rtb_shadow_dyn; lia.
      - destruct TB2 as (T1 & T2 & T3).
        assert (TK : forall tbl, 0 <= tbl -> tbl + 28 <= FB -> acc psegs m2 tbl 20 -> acc psegs m3 tbl 20).
        { intros tbl H0 H1 HA. eapply acc_munch; [exact MU3| | exact HA]. intros i Hi.
          pose proof (SHL (tbl + i) ltac:(lia)) as K1. pose proof (pca_shad_lt (tbl + i) FB ltac:(lia)) as K2.
          cbn [disjoint_from]. repeat split; lia. }
        split; [apply TK; [unfold lfb_dtab; lia| unfold lfb_dtab, rtb_shadow_dyn in *; lia| exact T2]|].
        split; [apply TK; [unfold lfb_itab; lia| unfold lfb_itab, rtb_shadow_dyn in *; lia| exact T3]|].
        split; [apply TK; [unfold UB_rt_settings_decode.rtb_strategy_table; lia
                          | unfold UB_rt_settings_decode.rtb_strategy_table, rtb_shadow_dyn in *; lia| exact T1]|].
        split.
        { destruct DSH as [Z0| DSH].
          - subst SZ. destruct bs; [| cbn in LEN; lia]. apply pca_roc_nil. lia.
          - eapply ro_cells_transport; [exact DAT2| exact MU3|]. rewrite pca_cs_c1, LEN, Z2Nat.id by lia.
            apply MD3; lia. }
        split; [exact LEN|]. split; [exact HD|]. split; [exact HSZ|]. split; [exact HDL|].
        split.
        { eapply acc_munch; [exact MU3| | exact AC2]. intros i Hi.
          pose proof (SHL (D + i) ltac:(lia)) as H1.
          pose proof (pca_shad_lt (D + i) FB ltac:(lia)) as H2.
          cbn [disjoint_from]. repeat split; lia. }
        intros E; exfalso; apply E; reflexivity. }
    eapply evt_mono.
    { apply (pcb_tail gp tp t0 t1 t2 a2x a4x a6 a7 s4 s5 s6 t3 t4 t5 t6 F fc m3 lo SP0 S1 FB 0 FB D SZ bs jk
               j64 j96 j128); [left; lia| exact KP3| exact HD3| exact SH3| exact LOC3]. }
    intros ms4 H4. exists jk, j64, j96, j128, m3.
    split; [exact SH3|]. split; [exact HD3|]. split; [exact LOC3|]. split; [exact ST3|]. split; [exact MU3|].
    split; [exact WM3|]. split; [exact MI3|]. split; [exact KP3| exact H4]. }
  intros ms4 (jk & j64 & j96 & j128 & m3 & SH3 & HD3 & LOC3 & ST3 & MU3 & WM3 & MI3 & KP3 & DP).
  destruct DP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m4 & P & N & rest &
                  pl & -> & EPD & DAT4 & LEN4 & HDP4 & HPN4 & HP4 & HN4 & OUT4 & CUR4 & PLC & C64 & MU4 & WM4 & MI4).
  (* env and frame across segment 2a (its frame's shadow by LA6, the rest as stack) and the tail (stack) *)
  assert (SOF : sha_of FB 1568 = (shad FB, shad FB + 196)) by exact (pcb_sha_of FB F8).
  assert (MU3s : munch ([(shad FB, shad FB + 196)] ++ [(S1 - 4096, S1); (S1 + 24, S1 + 152)]) m2 m3)
    by (eapply munch_weaken; [| exact MU3]; cbn [app]; sfp).
  destruct (pca_munch_split _ _ m2 m3 MU3s WM3 MI2 MI3) as (mx & MUa & MUb & WMa & WMb & MIx).
  assert (OWNR : (lo <= FB /\ FB + 1568 <= SP0) \/ (ffr c s' FB /\ 1568 = rta_ff_size)) by (left; split; lia).
  destruct (LSOWN c s' m2 mx [] sp tp lo FB 1568 [(shad FB, shad FB + 196)] E2' ltac:(lia) OWNR
              MUa ltac:(rewrite SOF; sfp) WMa MIx) as [Ex Fx].
  destruct (L_own c s' mx m3 [] sp tp lo Ex ltac:(eapply munch_weaken; [| exact MUb]; sfp) WMb MI3) as [E3 F3].
  destruct (L_own c s' m3 m4 [] sp tp lo E3 ltac:(eapply munch_weaken; [| exact MU4]; unfold WRB; sfp) WM4 MI4)
    as [E4 F4].
  assert (FALL : frame c s s' m m4 sp XF).
  { assert (G01 : frame c s s m m1 sp XF) by (eapply L_fmono; [exact F01| lia| intros x _; exact I]).
    assert (Gx : frame c s' s' m2 mx sp XF).
    { eapply L_fmono; [exact Fx| lia|]. intros x Hx. unfold XF in Hx. rewrite SOF in Hx. cbn [outside] in *.
      split; [exact (proj1 Hx)| exact I]. }
    assert (G3 : frame c s' s' mx m3 sp XF) by (eapply L_fmono; [exact F3| lia| intros x _; exact I]).
    assert (G4 : frame c s' s' m3 m4 sp XF) by (eapply L_fmono; [exact F4| lia| intros x _; exact I]).
    eapply L_ftr; [eapply L_ftr; [eapply L_ftr; [eapply L_ftr; [exact G01| exact FRC]| exact Gx]| exact G3]| exact G4]. }
  (* the free stack's shadow below FB stays zero *)
  assert (ZF4 : zfree m4 lo FB).
  { intros a Ha1 Ha2 Ha3.
    pose proof (SHL a ltac:(lia)) as H1.
    pose proof (pca_shad_lt a FB ltac:(lia)) as H2.
    assert (Z1 : zshR psegs m1 a 1).
    { eapply zshR_munch; [exact (ZF a ltac:(lia) ltac:(lia) Ha3)| exact MU1|]. change (Z.of_nat 1) with 1. dj. }
    assert (Z2 : zshR psegs m2 a 1).
    { eapply (LSFREE c s s' m1 m2 [] (wz S1) tp lo [] a); [exact E1S| exact FR2| lia| rewrite US1; lia| exact Ha3|
                                                          exact I| exact Z1]. }
    assert (Z3 : zshR psegs m3 a 1) by (eapply zshR_munch; [exact Z2| exact MU3| change (Z.of_nat 1) with 1; dj]).
    eapply zshR_munch; [exact Z3| exact MU4|]. unfold WRB. change (Z.of_nat 1) with 1. dj. }
  (* the post at the dispatch *)
  rewrite EPD.
  apply (K s' _ pl rest EPD).
  destruct (loc_split m3 S1 FB 0 D SZ j64 j96 j128 LOC3) as (L24 & L32 & _ & L80 & L96 & _ & _).
  assert (XW : forall A cs, rw_cells psegs m3 A cs -> disjoint_from (WRB S1 FB FB) A (Z.of_nat (cells_size cs)) ->
                 rw_cells psegs m4 A cs)
    by (intros A0 cs H Dj; eapply rw_cells_transport; [exact H| exact MU4| exact WM4| exact Dj]).
  change [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk]
    with ([C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry)] ++ [CB 1544 jk]) in HD3.
  apply rwc_app in HD3. destruct HD3 as [HH HB]. cbn [cells_size csize] in HB.
  assert (HB' : rw_cells psegs m3 (FB + 24) [CB 1544 jk]) by (eapply rwc_eq; [exact HB| lia]).
  destruct (fb_rest m3 FB jk HB') as [HJF HJT].
  (* the saves at sp0 - 104, from segment 1's cells, untouched since *)
  assert (SV1 : rw_cells psegs m1 (SP0 - 104) (lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { apply rwc_app in TOPI. destruct TOPI as [_ T]. cbn [cells_size csize] in T. eapply rwc_eq; [exact T| lia]. }
  assert (SV2 : rw_cells psegs m2 (SP0 - 104) (lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { apply (pca_rw_agree m1 m2 (SP0 - 104) _); [| exact SV1]. intros i Hi. unfold lfb_saved in Hi.
    cbn [cells_size csize] in Hi. apply AB. lia. }
  (* r2 (          's fit): the strip's junk above S1, from the stack's writability *)
  assert (STU4 : stk psegs m4 S1 SP0)
    by exact (pca_stk_wmono m2 m4 S1 SP0 STU2 (wmono_trans psegs m2 m3 m4 WM3 WM4)).
  destruct (pca_stk_cb m4 S1 SP0 S1 24 STU4 ltac:(lia) ltac:(lia)) as [j0 J0].
  destruct (pca_stk_cb m4 S1 SP0 (S1 + 152) (Z.to_nat (SP0 - 104 - (S1 + 152))) STU4 ltac:(lia) ltac:(lia))
    as [jg JG].
  unfold plan_postB.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', (wz (FB + 1328 + 24 * 7 + 24)), (wz 0),
    (wz 205), (wz lfb_itab), (wz (-1 - lfb_itab)), t3', t4', t5', t6', F, fc, m4, S1, FB, 0, P, N,
    j96, (firstn 1048 jk), (firstn 64 (skipn 1480 jk)), j0, jg.
  replace (lfb_sp 0 S1) with FB by (unfold lfb_sp; rewrite Z.eqb_refl; rewrite <- EFBl; reflexivity).
  split; [unfold SP0; rewrite Z_to_bv_bv_unsigned; reflexivity|].
  split; [exact FRM|]. split; [exact EPD|].
  split; [destruct (keep_now m3 m4 lo SP0 S1 FB 0 FB D SZ bs KP3 MU4 WM4 MI4) as (CX4 & _); exact CX4|].
  split; [lia|]. split; [lia|].
  split; [left; split; [reflexivity| exact REL]|].
  split.
  { apply pcb_loc_join; [| | exact C64| | | exact OUT4| exact CUR4].
    - apply XW; [exact L24|
                 unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia].
    - apply XW; [exact L32| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia].
    - apply XW; [exact L80| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia].
    - apply XW; [exact L96| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia]. }
  split; [exact J0|]. split; [exact JG|].
  split.
  { apply XW; [eapply rw_cells_transport; [exact SV2| exact MU3| exact WM3|];
               unfold lfb_saved; cbn [disjoint_from cells_size csize]; repeat split; lia|
               unfold WRB, lfb_saved; cbn [disjoint_from cells_size csize]; repeat split; lia]. }
  split.
  { unfold m3b_hdr. apply (rwc_join _ _ (FB + 24)); [| | cbn [cells_size csize]; lia].
    - apply XW; [exact HH| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia].
    - apply XW; [eapply rwc_eq; [exact HJF| lia]| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia]. }
  split; [exact PLC|].
  split; [apply XW; [exact HJT| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia]|].
  split; [apply XW; [exact SH3| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia]|].
  split; [exact DAT4|]. split; [exact LEN4|]. split; [exact HP4|]. split; [lia|]. split; [lia|].
  split.
  { destruct (keep_now m3 m4 lo SP0 S1 FB 0 FB D SZ bs KP3 MU4 WM4 MI4) as (_ & _ & _ & _ & _ & AC4).
    eapply acc_sub; [exact AC4| lia| lia]. }
  split.
  { eapply L_csub; [exact (L_cfr _ _ _ _ _ _ _ _ _ FALL CLI)| lia| lia| lia]. }
  split; [exact E4|]. split; [exact FALL|].
  split; [exact ZF4| left; reflexivity].
Qed.

(** The fake arm (the runtime handed out a fake frame FF), as an obligation: segment 2b and the tail on the fake
    frame (UB_rt_plan_fakeB proves it).  UA_rt_plan_chainA.pca_fake_obl at the both image: the state segment 1 and
    __asan_stack_malloc's hand-out leave, with r6's facts on FF *)
Definition pcb_fake_obl : Prop :=
  forall (A : Type) (k : rt_plan -> list Z -> @M St A) (Q : A -> St -> machine_state -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (c : Cl) (s : St) (lo D SZ : Z)
    (bs jx : list byte) (m1 : mem) (s' : St) (m2 : mem) (FF : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m [] sp tp lo -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 -> 0 <= lo ->
  lo + 4384 <= bv_unsigned sp ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (forall s'' ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest) ->
     plan_postB env frame client ffr ffrel ffcells ffheld c s m sp gp tp lo bs
       (lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) pl rest s'' ms' ->
     implM psegs (k pl (map (fun b => bv_unsigned b) rest)) s'' Q ms') ->
  rw_cells psegs m1 (bv_unsigned sp - 256) ([C8 (wz 0); CB 144 jx] ++ lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  munch [(bv_unsigned sp - 256, bv_unsigned sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
  frm0 fc -> env c s' m2 [] (wz (Z.land (bv_unsigned sp - 256) (-32))) tp lo ->
  frame c s s' m1 m2 (wz (Z.land (bv_unsigned sp - 256) (-32)))
    ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcells c FF) ->
  0 < FF -> FF + rta_ff_size <= 2 ^ 64 -> FF mod 32 = 0 -> ffr c s' FF ->
  (exists jf : list byte, rw_cells psegs m2 FF [CB 1568 jf]) ->
  (exists jsh : list byte, rw_cells psegs m2 (shad FF) [CB 196 jsh]) ->
  (D + SZ <= FF \/ FF + rta_ff_size <= D) ->
  (D + SZ <= shad FF \/ shad FF + rta_ff_sh <= D) ->
  (FF + rta_ff_size <= rta_img_lo \/ rta_img_hi <= FF) ->
  (FF + rta_ff_size <= shad 0 \/ shad UTOP <= FF) ->
  ffheld c s' m2 FF ->
  implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s' Q
    (MS (mkR (wz lfb_ret_f) (wz (Z.land (bv_unsigned sp - 256) (-32))) gp tp t0 t1 t2 (wz (bv_unsigned sp))
             (wz (Z.land (bv_unsigned sp - 256) (-32))) (wz FF) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) (wz SZ) (wz D)
             s10 s11 t3 t4 t5 t6) F (wz lfb_ret_f) fc None m2 (seg_rom psegs)).

(** The plan part: segment 1, the fake-stack call, then the real arm (proved here) or the fake arm (the obligation) *)
Theorem pcb_chain : pcb_fake_obl -> plan_chain_stmtB env frame client fsstk ffr ffresh ffrel ffcells ffheld.
Proof.
  intros FAKE. unfold plan_chain_stmtB.
  intros A k Q ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m c s lo
    D SZ bs E0 FRM AL SPB LO0 LOSP [FS0 FS1] HD HSZ HDL DAT LEN CLI AC ZF (FFs & FRESH & SEP1 & SEP2) K.
  pose proof LAWS as (L_mi & L_stk & _ & _ & L_own & L_push & _).
  set (S1 := Z.land (bv_unsigned sp - 256) (-32)).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (lfb_land32 (bv_unsigned sp - 256)) as PB. fold S1 in PB.
  assert (S1R : bv_unsigned sp - 287 <= S1 <= bv_unsigned sp - 256 /\ S1 mod 32 = 0).
  { rewrite PB. pose proof (Z.mod_pos_bound (bv_unsigned sp - 256) 32 ltac:(lia)).
    pose proof (Z.div_mod (bv_unsigned sp - 256) 32 ltac:(lia)).
    split; [lia|]. rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity. }
  destruct S1R as [S1R S1M].
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (S1A : S1 mod 16 = 0) by (Z.div_mod_to_equations; lia).
  destruct (LSE _ _ _ _ _ _ _ E0) as ((SC & (FA & GFA & FA1 & FAlo & FAhi) & TB) & DYN).
  pose proof (LIMG _ _ _ _ _ _ _ E0) as IMG.
  unfold rta_img_lo, rta_img_hi in FAlo, FAhi, IMG.
  apply pcb_implM_tt.
  eapply (implM_bind psegs (mret tt) (fun _ => _) s
            (fun _ s' ms' => implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest)
                               s' Q ms') Q); [| intros [] s' ms' H; exact H].
  (* segment 1 *)
  eapply implM_evt.
  { apply (lfb_s1_proof ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m
             lo D SZ S1 FA);
      first [exact (L_stk _ _ _ _ _ _ _ E0)| exact (L_mi _ _ _ _ _ _ _ E0)| reflexivity| assumption| lia]. }
  intros ms1 (jx & m1 & -> & TOPI & STK1 & MU1 & WM1 & MI1).
  (* the fake-stack call *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr []) m m1) by (eapply munch_weaken; [| exact MU1]; sfp).
  assert (E1S : env c s m1 [] (wz S1) tp lo)
    by (eapply L_push; [exact E0| rewrite US1; lia| exact MU1'| exact WM1| exact MI1]).
  assert (MU1l : munch [(lo, bv_unsigned sp)] m m1).
  { eapply munch_weaken; [| exact MU1]. intros x [Hx _]. split; [| exact I]. intros [H1 H2]. apply Hx. lia. }
  pose proof (L_fresh c s m m1 [] sp tp lo FFs E0 FRESH MU1l WM1 MI1) as FRESH1.
  eapply implM_mono.
  { apply (FSM c [] D SZ FFs m1 (wz lfb_ret_f) (wz S1) gp tp t0 t1 t2 (wz (bv_unsigned sp)) (wz S1) (wz 1568)
             (wz rtb_shadow_dyn) (wz 1) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) (wz SZ) (wz D) s10 s11 t3 t4 t5 t6
             Fr fc m1 c s lo);
      [exact E1S| split; [reflexivity| split; [reflexivity| split; [eapply L_cmono; [exact CLI| rewrite US1; lia]|
         split; [reflexivity| split; [exact FRESH1| split; [exact SEP1| exact SEP2]]]]]]| rewrite US1; lia|
       rewrite US1; exact S1A| exact FRM]. }
  intros [] s' ms2 GP.
  destruct GP as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' &
                  m2 & -> & FRM2 & E2 & FR2 & KP2 & RR).
  cbn beta in RR.
  destruct RR as (FF & EA0 & FFR & [(FFz & KX & REL)| (FFP & FFB & FFM & FFR2 & FFC & FFS & FFE & FFa & FFd & FFb & FFc & HLD)]);
    subst a0'; rewrite ret_pc_even by (unfold lfb_ret_f; first [lia| reflexivity]).
  - subst FF.
    exact (pcb_real k Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo D SZ bs jx m1 s' m2 t0' t1' t2' a1' a2'
             a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' E0 AL SPB LO0 LOSP HD HSZ HDL DAT LEN CLI AC ZF K TOPI MU1 WM1 MI1
             FRM2 E2 (L_fkeep _ _ _ _ _ _ _ FR2 KX) REL).
  - subst FFs. exact (FAKE A k Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo D SZ bs jx m1 s' m2 FF t0' t1' t2'
             a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' E0 AL SPB LO0 LOSP HD HSZ HDL DAT LEN CLI AC ZF K TOPI MU1
             WM1 MI1 FRM2 E2 FR2 FFP FFB FFM FFR2 FFC FFS FFa FFd FFb FFc HLD).
Qed.

End PCB.
