(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate F_tramp_sys_fcntl to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ADepotKit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition fcntl_body (s : sysS) (e fd cmd arg : Z) : Z * Z * sysS :=
  match desc_of s fd with
  | None => (-1, EBADF, s)
  | Some d =>
    if cmd =? F_GETFL then (getfl_of d, e, s)
    else if cmd =? F_GETFD then (if d_cloexec d =? 0 then 0 else FD_CLOEXEC, e, s)
    else if cmd =? F_SETFL then
      (0, e, set_slot s (fd - FD_BASE) (mkDesc (d_used d) (d_acc d) (Z.land arg SETFL_BITS) (d_cloexec d) (d_off d)))
    else if cmd =? F_SETFD then
      (0, e, set_slot s (fd - FD_BASE)
               (mkDesc (d_used d) (d_acc d) (d_status d) (b2z (negb (Z.land arg FD_CLOEXEC =? 0))) (d_off d)))
    else (-1, EINVAL, s)
  end.

Lemma sys_fcntl_body : forall s e fd cmd arg,
  sys_fcntl s e fd cmd arg = fcntl_body (ticked s K_FCNTL) e fd cmd arg.
Proof. intros. unfold sys_fcntl. rewrite tick_split. reflexivity. Qed.

 
Lemma fcntl_int_zero : forall u, - 2 ^ 31 <= u < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 u)) = 0 -> u = 0.
Proof.
  intros u Hu H. unfold sx32 in H. rewrite Z_to_bv_unsigned, Z_to_bv_unsigned in H.
  rewrite swrap32_eqL in H. unfold bv_wrap, bv_modulus in H. change (2 ^ Z.of_N 64) with (2 ^ 64) in H.
  Z.div_mod_to_equations. lia.
Qed.



Definition fcntl_rest_P (X : sysS -> Z -> Z -> word -> Prop) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv : word) (fd cmd lo : Z)
    (j0 : list byte) (v2 v3 v4 v5 v6 v7 : word),
  X s fd cmd v2 ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp + -64) -> (lo <= bv_unsigned sp + -64)%Z ->
  rw_cells psegsUS m (bv_unsigned sp + -64) [CB 8 j0; C8 ra; C8 v2; C8 v3; C8 v4; C8 v5; C8 v6; C8 v7] ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 cmd -> (- 2 ^ 31 <= cmd < 2 ^ 31)%Z ->
  a2 = Z_to_bv 64 AddrUS.d_fabsent ->
  a5 = Z_to_bv 64 (bv_swrap 32 (Z.land fd 18446744073709551615 + -67)) ->
  a6 = Z_to_bv 64 (-64) ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 64 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  let '(r, e', s') := fcntl_body s (bv_unsigned errv) fd cmd (int_of v2) in
  evt psegsUS (sys_post psegsUS AddrUS.d_fabsent 64 [errno_ivl tp]
              (fun m' => sys_cells psegsUS AddrUS.d_fabsent m' s' /\ rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_fcntl + 0x48))) fc None m (seg_rom psegsUS)).

 
Ltac fcntl_leaf_err FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3 :=
  release_frame FR ST (bv_unsigned sp);
  apply evt_done; unfold sys_post;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split; [| exact ERR];
  apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MUA WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.

 
Ltac fcntl_dead K :=
  exfalso; clear - K; first [ lia | vm_compute in K; first [ discriminate K | exact K | apply K; reflexivity ] ].

 
Ltac fcntl_leaf_get FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3 :=
  release_frame FR ST (bv_unsigned sp);
  apply evt_done; unfold sys_post;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split;
  [| try rewrite Z_to_bv_unsigned_id; exact ERR];
  apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MUA WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.

 
Lemma fcntl_snez : forall u, - 2 ^ 31 <= u < 2 ^ 31 ->
  Z.b2z (0 <? bv_unsigned (sx32 (Z_to_bv 64 u))) = (if u =? 0 then 0 else FD_CLOEXEC).
Proof.
  intros u Hu. pose proof (fcntl_int_zero u Hu) as HZ.
  assert (HN : 0 <= bv_unsigned (sx32 (Z_to_bv 64 u))).
  { unfold sx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
    exact (proj1 (Z.mod_pos_bound _ (2 ^ 64) ltac:(lia))). }
  destruct (Z.eqb_spec u 0) as [-> | NE].
  - vm_compute. reflexivity.
  - replace (0 <? bv_unsigned (sx32 (Z_to_bv 64 u))) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

 
Lemma fcntl_sx32_int : forall a, - 2 ^ 31 <= a < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 a)) = a mod 2 ^ 64.
Proof.
  intros a Ha. unfold sx32. rewrite Z_to_bv_unsigned, Z_to_bv_unsigned. rewrite swrap32_eqL.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma fcntl_getfl_val : forall a b, - 2 ^ 31 <= a < 2 ^ 31 -> - 2 ^ 31 <= b < 2 ^ 31 ->
  Z_to_bv 64 (Z.lor (Z.lor (bv_unsigned (sx32 (Z_to_bv 64 a))) (bv_unsigned (sx32 (Z_to_bv 64 b)))) 32768)
  = Z_to_bv 64 (Z.lor (Z.lor a b) O_LARGEFILE).
Proof.
  intros a b Ha Hb. rewrite (fcntl_sx32_int a Ha), (fcntl_sx32_int b Hb).
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  unfold O_LARGEFILE.
  rewrite <- !Z.land_ones by lia.
  rewrite !Z.land_lor_distr_l. rewrite <- !Z.land_assoc. rewrite !Z.land_diag. reflexivity.
Qed.

 
Ltac fcntl_cmd_dead K cmd CMD c XC K3 :=
  exfalso;
  let E := fresh "E" in
  pose proof (land_ones_eq_small cmd c CMD ltac:(lia)) as E;
  clear - K E XC K3; lia.



Lemma fcntl_bytes_eq_unsigned : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|b1 l1 IH]; intros [|b2 l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as H1 H2. f_equal; [apply bv_eq; exact H1 | apply IH; exact H2].
Qed.

Lemma fcntl_recell_mid : forall segs m A pre mid post mid',
  rw_cells segs m A (pre ++ mid ++ post) -> cells_wf mid' ->
  map bv_unsigned (cells_bytes mid') = map bv_unsigned (cells_bytes mid) ->
  rw_cells segs m A (pre ++ mid' ++ post).
Proof.
  intros segs m A pre mid post mid' RW WF E.
  apply fcntl_bytes_eq_unsigned in E.
  destruct RW as [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [W1 W23]. apply cells_wf_app in W23. destruct W23 as [W2 W3].
  assert (SZ : cells_size mid' = cells_size mid).
  { rewrite <- (cells_bytes_length mid' WF), <- (cells_bytes_length mid W2), E. reflexivity. }
  split; [split|].
  - apply cells_wf_app. split; [exact W1|]. apply cells_wf_app. split; assumption.
  - rewrite !cells_bytes_app in *. rewrite E. exact Hb.
  - rewrite !cells_size_app in *. rewrite SZ. exact Hw.
Qed.

Lemma fcntl_le_bytes_add : forall a b z,
  Z_to_le_bytes (a + b) z = Z_to_le_bytes a z ++ Z_to_le_bytes b (Z.shiftr z (8 * Z.of_nat a)).
Proof.
  induction a as [|a IH]; intros b z; cbn [Z_to_le_bytes Nat.add app].
  - rewrite Z.shiftr_0_r. reflexivity.
  - f_equal. rewrite IH. f_equal. f_equal. rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.



Lemma fcntl_frame_int : forall m A c0 c1 (x : word) post,
  rw_cells psegsUS m A (C8 c0 :: C8 c1 :: C8 x :: post) ->
  rw_cells psegsUS m A (C8 c0 :: C8 c1 :: C4 x :: C4 (Z_to_bv 64 (Z.shiftr (bv_unsigned x) 32)) :: post).
Proof.
  intros m A c0 c1 x post R.
  change (C8 c0 :: C8 c1 :: C4 x :: C4 (Z_to_bv 64 (Z.shiftr (bv_unsigned x) 32)) :: post)
    with ([C8 c0; C8 c1] ++ [C4 x; C4 (Z_to_bv 64 (Z.shiftr (bv_unsigned x) 32))] ++ post).
  eapply fcntl_recell_mid with (mid := [C8 x]); [exact R | cbn [cells_wf cell_wf]; tauto |].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. f_equal.
  unfold Mem.le8, Mem.le4, word_to_le_bytes.
  change 8%nat with (4 + 4)%nat. rewrite fcntl_le_bytes_add. f_equal.
  change (8 * Z.of_nat 4) with 32.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply (Mem.Z_to_le_bytes_mod 4 _ 64). lia.
Qed.

 
Lemma fcntl_sx32_word : forall v : word, bv_unsigned (sx32 v) = int_of v mod 2 ^ 64.
Proof.
  intros v. unfold sx32, int_of. rewrite Z_to_bv_unsigned, swrap32_eqL. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). f_equal. cbv zeta.
  destruct (Z.ltb_spec (bv_unsigned v mod 2 ^ 32) (2 ^ 31)); cbv beta iota; Z.div_mod_to_equations; lia.
Qed.

 
Lemma fcntl_land_int : forall (v : word) M, 0 <= M < 2 ^ 64 -> Z.land (bv_unsigned (sx32 v)) M = Z.land (int_of v) M.
Proof.
  intros v M HM. rewrite fcntl_sx32_word. rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc. f_equal.
  rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. exact HM.
Qed.

 
Lemma fcntl_setfd_val : forall y, Z.land y 1 = b2z (negb (Z.land y FD_CLOEXEC =? 0)).
Proof.
  intros y. unfold FD_CLOEXEC.
  assert (E : Z.land y 1 = y mod 2) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; reflexivity).
  rewrite E. pose proof (Z.mod_pos_bound y 2 ltac:(lia)) as B.
  destruct (Z.eqb_spec (y mod 2) 0) as [E0 | E0]; cbn [negb b2z]; lia.
Qed.



Ltac fcntl_leaf_set FR ST sp m MU MUB WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD s fd :=
  release_frame FR ST (bv_unsigned sp);
  apply evt_done; unfold sys_post;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split;
  [| try rewrite Z_to_bv_unsigned_id; exact ERR];
  unfold FD_BASE;
  lazymatch type of MUB with munch ?W3 m ?m1 =>
    refine (sys_cells_set_slot psegsUS AddrUS.d_fabsent _ m m1 s (fd - 3) _ WF Hi _
              (magree_of_munch psegsUS W3 m m1 MUB WM) _ (proj1 SCK) _)
  end;
  [ unfold desc_ok; cbn [d_used d_acc d_status d_cloexec d_off];
    let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in let O4 := fresh "O" in let O5 := fresh "O" in
    destruct OKD as (O1 & O2 & O3 & O4 & O5); repeat split; lia
  | let a := fresh "a" in let Ha := fresh "Ha" in let Hn := fresh "Hn" in
    intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
  | unfold desc_cells; cbn [d_used d_acc d_status d_cloexec d_off]; refine (rwc_at _ _ _ _ _ _ CD); lia ].

 
Lemma fcntl_rest_range : fcntl_rest_P (fun s fd _ _ => ~ (3 <= fd < 67)).
Proof.
  unfold fcntl_rest_P. intros until v7. intros FOUT SC ERR ST LO FR -> FD -> CMD -> -> -> MI SEP1 SEP2 SEP3 TP.
  pose proof (conj SC I) as SCK. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (fcntl_body s (bv_unsigned errv) fd cmd (int_of v2)) as [[r e'] s'] eqn:MODEL.
  unfold fcntl_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with true in MODEL
    by (symmetry; apply Bool.orb_true_iff; destruct (Z_lt_le_dec fd 3); [left; apply Z.ltb_lt; lia |
        right; rewrite Z.geb_leb; apply Z.leb_le; lia]).
  injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MUA.
  lstep. if_cases K; zify_cond K.
  2: { exfalso. apply FOUT. first [exact (proj1 (fd_range_test fd FD) K) | exact (proj1 (fd_range_test' fd FD) K)]. }
  repeat lstep.
  fcntl_leaf_err FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

Lemma fcntl_rest_free : fcntl_rest_P (fun s fd _ _ => 3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) = 0).
Proof.
  unfold fcntl_rest_P. intros until v7. intros XP SC ERR ST LO FR -> FD -> CMD -> -> -> MI SEP1 SEP2 SEP3 TP.
  destruct XP as (FIN & XU).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (fcntl_body s (bv_unsigned errv) fd cmd (int_of v2)) as [[r e'] s'] eqn:MODEL.
  unfold fcntl_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD, XU, MODEL.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  rewrite XU in MODEL. cbn [Z.eqb] in MODEL.
  injection MODEL as <- <- <-.
  lstep. if_cases K; zify_cond K.
  1: { exfalso.
       first [ exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test' fd FD) FIN) K)
             | exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test fd FD) FIN) K) ]. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  2: { exfalso. apply K2. subst du. reflexivity. }
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MUA.
  repeat lstep.
  fcntl_leaf_err FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

Lemma fcntl_rest_getfd : fcntl_rest_P (fun s fd cmd _ => 3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) <> 0 /\ cmd = 1).
Proof.
  unfold fcntl_rest_P. intros until v7. intros XP SC ERR ST LO FR -> FD -> CMD -> -> -> MI SEP1 SEP2 SEP3 TP.
  destruct XP as (FIN & XU & XC).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (fcntl_body s (bv_unsigned errv) fd cmd (int_of v2)) as [[r e'] s'] eqn:MODEL.
  unfold fcntl_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  replace (d_used (fd_slot s (fd - 3)) =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact XU).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD, XU, MODEL.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  lstep. if_cases K; zify_cond K.
  1: { exfalso.
       first [ exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test' fd FD) FIN) K)
             | exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test fd FD) FIN) K) ]. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. apply XU. destruct OKD as (O1 & _). exact (fcntl_int_zero du O1 K2). }
  subst cmd. unfold F_GETFL, F_GETFD, F_SETFL, F_SETFD in MODEL. cbn [Z.eqb Pos.eqb] in MODEL.
  injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MUA.
  lstep. lstep. if_cases K3; zify_cond K3.
  1: fcntl_dead K3.
  lstep. lstep. if_cases K4; zify_cond K4.
  2: fcntl_dead K4.
  repeat lstep.
  destruct OKD as (O1 & O2 & O3 & O4 & O5).
  rewrite (fcntl_snez dcx O4).
  fcntl_leaf_get FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

Lemma fcntl_rest_setfd : fcntl_rest_P (fun s fd cmd _ => 3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) <> 0 /\ cmd = 2).
Proof.
  unfold fcntl_rest_P. intros until v7. intros XP SC ERR ST LO FR -> FD -> CMD -> -> -> MI SEP1 SEP2 SEP3 TP.
  destruct XP as (FIN & XU & XC).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (fcntl_body s (bv_unsigned errv) fd cmd (int_of v2)) as [[r e'] s'] eqn:MODEL.
  unfold fcntl_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  replace (d_used (fd_slot s (fd - 3)) =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact XU).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD, XU, MODEL.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  lstep. if_cases K; zify_cond K.
  1: { exfalso.
       first [ exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test' fd FD) FIN) K)
             | exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test fd FD) FIN) K) ]. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. apply XU. destruct OKD as (O1 & _). exact (fcntl_int_zero du O1 K2). }
  subst cmd. unfold F_GETFL, F_GETFD, F_SETFL, F_SETFD in MODEL. cbn [Z.eqb Pos.eqb] in MODEL.
  injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp);
                          (AddrUS.d_fabsent + 24 * (fd - 3) + 88, AddrUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MUB.
  lstep. lstep. if_cases K3; zify_cond K3.
  1: fcntl_dead K3.
  lstep. lstep. if_cases K4; zify_cond K4.
  1: fcntl_dead K4.
  lstep. lstep. if_cases K5; zify_cond K5.
  2: fcntl_dead K5.
  lstep. lstep. apply fcntl_frame_int in FR. lstep.
  lstep. lstep. if_cases K6; zify_cond K6.
  2: fcntl_dead K6.
  repeat lstep.
  rewrite (fcntl_land_int v2 1 ltac:(lia)) in CD. rewrite (fcntl_setfd_val (int_of v2)) in CD.
  pose proof (b2z_range (negb (Z.land (int_of v2) FD_CLOEXEC =? 0))) as RB.
  fcntl_leaf_set FR ST sp m MU MUB WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD s fd.
Qed.

Lemma fcntl_rest_getfl : fcntl_rest_P (fun s fd cmd _ => 3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) <> 0 /\ cmd = 3).
Proof.
  unfold fcntl_rest_P. intros until v7. intros XP SC ERR ST LO FR -> FD -> CMD -> -> -> MI SEP1 SEP2 SEP3 TP.
  destruct XP as (FIN & XU & XC).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (fcntl_body s (bv_unsigned errv) fd cmd (int_of v2)) as [[r e'] s'] eqn:MODEL.
  unfold fcntl_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  replace (d_used (fd_slot s (fd - 3)) =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact XU).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD, XU, MODEL.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  lstep. if_cases K; zify_cond K.
  1: { exfalso.
       first [ exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test' fd FD) FIN) K)
             | exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test fd FD) FIN) K) ]. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. apply XU. destruct OKD as (O1 & _). exact (fcntl_int_zero du O1 K2). }
  subst cmd. unfold F_GETFL, F_GETFD, F_SETFL, F_SETFD in MODEL. cbn [Z.eqb Pos.eqb] in MODEL.
  unfold getfl_of in MODEL. cbn [d_acc d_status] in MODEL.
  injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MUA.
  lstep. lstep. if_cases K3; zify_cond K3.
  2: fcntl_dead K3.
  lstep. lstep. if_cases K4; zify_cond K4.
  1: fcntl_dead K4.
  lstep. lstep. if_cases K5; zify_cond K5.
  1: fcntl_dead K5.
  repeat lstep.
  destruct OKD as (O1 & O2 & O3 & O4 & O5).
  rewrite (fcntl_getfl_val da dst O2 O3).
  fcntl_leaf_get FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

Lemma fcntl_rest_setfl : fcntl_rest_P (fun s fd cmd _ => 3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) <> 0 /\ cmd = 4).
Proof.
  unfold fcntl_rest_P. intros until v7. intros XP SC ERR ST LO FR -> FD -> CMD -> -> -> MI SEP1 SEP2 SEP3 TP.
  destruct XP as (FIN & XU & XC).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (fcntl_body s (bv_unsigned errv) fd cmd (int_of v2)) as [[r e'] s'] eqn:MODEL.
  unfold fcntl_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  replace (d_used (fd_slot s (fd - 3)) =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact XU).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD, XU, MODEL.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  lstep. if_cases K; zify_cond K.
  1: { exfalso.
       first [ exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test' fd FD) FIN) K)
             | exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test fd FD) FIN) K) ]. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. apply XU. destruct OKD as (O1 & _). exact (fcntl_int_zero du O1 K2). }
  subst cmd. unfold F_GETFL, F_GETFD, F_SETFL, F_SETFD in MODEL. cbn [Z.eqb Pos.eqb] in MODEL.
  injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp);
                          (AddrUS.d_fabsent + 24 * (fd - 3) + 88, AddrUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MUB.
  lstep. lstep. if_cases K3; zify_cond K3.
  2: fcntl_dead K3.
  lstep. lstep. if_cases K4; zify_cond K4.
  2: fcntl_dead K4.
  lstep. lstep. apply fcntl_frame_int in FR. lstep.
  lstep. lstep. if_cases K5; zify_cond K5.
  1: fcntl_dead K5.
  lstep. lstep. if_cases K6; zify_cond K6.
  1: fcntl_dead K6.
  repeat lstep.
  match type of CD with context [Z.land (bv_unsigned (sx32 v2)) ?c] => change c with SETFL_BITS in CD end.
  rewrite (fcntl_land_int v2 SETFL_BITS ltac:(split; vm_compute; [discriminate | reflexivity])) in CD.
  pose proof (land_mask_range (int_of v2) SETFL_BITS ltac:(split; vm_compute; [discriminate | reflexivity])) as RB.
  fcntl_leaf_set FR ST sp m MU MUB WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD s fd.
Qed.

Lemma fcntl_rest_other : fcntl_rest_P (fun s fd cmd _ => 3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) <> 0 /\ (cmd < 1 \/ 4 < cmd)).
Proof.
  unfold fcntl_rest_P. intros until v7. intros XP SC ERR ST LO FR -> FD -> CMD -> -> -> MI SEP1 SEP2 SEP3 TP.
  destruct XP as (FIN & XU & XC).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (fcntl_body s (bv_unsigned errv) fd cmd (int_of v2)) as [[r e'] s'] eqn:MODEL.
  unfold fcntl_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  replace (d_used (fd_slot s (fd - 3)) =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact XU).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD, XU, MODEL.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  lstep. if_cases K; zify_cond K.
  1: { exfalso.
       first [ exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test' fd FD) FIN) K)
             | exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test fd FD) FIN) K) ]. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. apply XU. destruct OKD as (O1 & _). exact (fcntl_int_zero du O1 K2). }
  replace (cmd =? F_GETFL) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold F_GETFL; lia).
  replace (cmd =? F_GETFD) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold F_GETFD; lia).
  replace (cmd =? F_SETFL) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold F_SETFL; lia).
  replace (cmd =? F_SETFD) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold F_SETFD; lia).
  injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MUA.
  lstep. lstep. if_cases K3; zify_cond K3.
  -  
    lstep. lstep. if_cases K4; zify_cond K4.
    1: fcntl_cmd_dead K4 cmd CMD 4 XC K3.
    lstep. lstep. if_cases K5; zify_cond K5.
    2: fcntl_cmd_dead K5 cmd CMD 3 XC K3.
    repeat lstep.
    fcntl_leaf_err FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3.
  -  
    lstep. lstep. if_cases K4; zify_cond K4.
    1: fcntl_cmd_dead K4 cmd CMD 1 XC K3.
    lstep. lstep. if_cases K5; zify_cond K5.
    1: fcntl_cmd_dead K5 cmd CMD 2 XC K3.
    repeat lstep.
    fcntl_leaf_err FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 
Lemma fcntl_rest : fcntl_rest_P (fun _ _ _ _ => True).
Proof.
  unfold fcntl_rest_P. intros until v7. intros _.
  destruct (Z_lt_le_dec fd 3) as [L3 | L3].
  1: { assert (NR : ~ (3 <= fd < 67)) by lia.
       exact (fcntl_rest_range ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd cmd lo j0 v2 v3 v4 v5 v6 v7 NR). }
  destruct (Z_lt_le_dec fd 67) as [L67 | L67].
  2: { assert (NR : ~ (3 <= fd < 67)) by lia.
       exact (fcntl_rest_range ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd cmd lo j0 v2 v3 v4 v5 v6 v7 NR). }
  assert (FIN : 3 <= fd < 67) by lia.
  destruct (Z.eq_dec (d_used (fd_slot s (fd - 3))) 0) as [U0 | U0].
  1: exact (fcntl_rest_free ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd cmd lo j0 v2 v3 v4 v5 v6 v7 (conj FIN U0)).
  destruct (Z.eq_dec cmd 1) as [C1 | C1].
  1: exact (fcntl_rest_getfd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd cmd lo j0 v2 v3 v4 v5 v6 v7 (conj FIN (conj U0 C1))).
  destruct (Z.eq_dec cmd 2) as [C2 | C2].
  1: exact (fcntl_rest_setfd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd cmd lo j0 v2 v3 v4 v5 v6 v7 (conj FIN (conj U0 C2))).
  destruct (Z.eq_dec cmd 3) as [C3 | C3].
  1: exact (fcntl_rest_getfl ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd cmd lo j0 v2 v3 v4 v5 v6 v7 (conj FIN (conj U0 C3))).
  destruct (Z.eq_dec cmd 4) as [C4' | C4'].
  1: exact (fcntl_rest_setfl ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd cmd lo j0 v2 v3 v4 v5 v6 v7 (conj FIN (conj U0 C4'))).
  assert (CO : cmd < 1 \/ 4 < cmd) by lia.
  exact (fcntl_rest_other ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd cmd lo j0 v2 v3 v4 v5 v6 v7 (conj FIN (conj U0 CO))).
Qed.

 
Lemma fcntl_rest_eq : forall (s : sysS) (errv : word) (fd cmd lo r e' : Z) (s' : sysS) (v2 : word),
  fcntl_body s (bv_unsigned errv) fd cmd (int_of v2) = (r, e', s') ->
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (j0 : list byte) (v3 v4 v5 v6 v7 : word),
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp + -64) -> (lo <= bv_unsigned sp + -64)%Z ->
  rw_cells psegsUS m (bv_unsigned sp + -64) [CB 8 j0; C8 ra; C8 v2; C8 v3; C8 v4; C8 v5; C8 v6; C8 v7] ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 cmd -> (- 2 ^ 31 <= cmd < 2 ^ 31)%Z ->
  a2 = Z_to_bv 64 AddrUS.d_fabsent ->
  a5 = Z_to_bv 64 (bv_swrap 32 (Z.land fd 18446744073709551615 + -67)) ->
  a6 = Z_to_bv 64 (-64) ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 64 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  evt psegsUS (sys_post psegsUS AddrUS.d_fabsent 64 [errno_ivl tp]
              (fun m' => sys_cells psegsUS AddrUS.d_fabsent m' s' /\ rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_fcntl + 0x48))) fc None m (seg_rom psegsUS)).
Proof.
  intros s errv fd cmd lo r e' s' v2 MODEL.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m j0 v3 v4 v5 v6 v7.
  pose proof (fcntl_rest ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv fd cmd lo j0 v2 v3 v4 v5 v6 v7 I) as R.
  rewrite MODEL in R. exact R.
Qed.

 
Lemma tramp_sys_fcntlSU_spec :
  TrampSysStmtSU.tramp_sys_fcntlSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sys_fcntlSU_stmt, tramp_sys_fcntl_stmt.
  intros until lo. intros PRE EPRE -> FD -> CMD.
  destruct PRE as (SC & ST & LO & MI & SEP2 & TP). destruct EPRE as (ERR & SEP1 & SEP3).
  rewrite sys_fcntl_body.
  pose proof (conj SC I) as SCK.
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  pose proof WF as WF0. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  destruct (list6 _ LP) as (p0 & p1 & p2 & p3 & p4 & p5 & EP).
  destruct (list6 _ LC) as (c0 & c1 & c2 & c3 & c4 & c5 & EC).
  assert (Rp5 : 0 <= p5 < 2 ^ 32) by (rewrite EP in RP; apply (proj1 (Forall_forall _ _) RP); cbn; tauto).
  assert (Rc5 : 0 <= c5 < 2 ^ 32) by (rewrite EC in RC; apply (proj1 (Forall_forall _ _) RC); cbn; tauto).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (AddrUS.d_fabsent + 40), addr! (AddrUS.d_fabsent + 88))]%Z m) as MUt.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF0 H0)) in SC0.
  destruct SC0 as (_ & _ & _ & CP & CC & _).
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  rewrite EP in CP. rewrite EC in CC. cbn [map] in CP, CC.
  match type of CP with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 40)) in CP by reflexivity end.
  match type of CC with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 64)) in CC by reflexivity end.
  clear C0 C1 C2 C3 C4.
  destruct (fcntl_body (ticked s K_FCNTL) (bv_unsigned errv) fd cmd (int_of a2)) as [[r e'] s'] eqn:MODEL.
  unfold entry_ms.
  carve_frame 64%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3); C4 (Z_to_bv 64 p4)]
           [] _ (m32 (p5 + 1)) (tick_low p5 Rp5)) in CP.
  apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C4 (Z_to_bv 64 c3); C4 (Z_to_bv 64 c4)]
           [] _ (m32 (c5 + 1)) (tick_low c5 Rc5)) in CC.
  pose proof (sys_wf_ticked s K_FCNTL ltac:(unfold K_FCNTL; lia) WF0) as WFt.
  rewrite ticked_eq, EP, EC in WFt, MODEL.
  change (nthz [p0; p1; p2; p3; p4; p5] K_FCNTL) with p5 in WFt, MODEL.
  change (nthz [c0; c1; c2; c3; c4; c5] K_FCNTL) with c5 in WFt, MODEL.
  change (setz [p0; p1; p2; p3; p4; p5] K_FCNTL (m32 (p5 + 1))) with [p0; p1; p2; p3; p4; m32 (p5 + 1)] in WFt, MODEL.
  change (setz [c0; c1; c2; c3; c4; c5] K_FCNTL (m32 (c5 + 1))) with [c0; c1; c2; c3; c4; m32 (c5 + 1)] in WFt, MODEL.
  match type of MUt with munch ?Wt m ?m1 =>
    pose proof (sys_cells_counts psegsUS AddrUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsUS Wt m m1 MUt WM)
                  ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I;
                        destruct SEP2; lia)
                  (proj1 SCK) CP CC) as SC1
  end.
  eapply evt_mono.
  + eapply (fcntl_rest_eq _ errv fd cmd lo r e' s' a2 MODEL).
    * exact SC1.
    * exact ERR.
    * exact ST.
    * exact LO.
    * exact FR.
    * reflexivity.
    * exact FD.
    * reflexivity.
    * exact CMD.
    * reflexivity.
    * reflexivity.
    * reflexivity.
    * exact MI.
    * exact SEP1.
    * exact SEP2.
    * exact SEP3.
    * exact TP.
  + intros ms' HP. unfold sys_post in HP |- *.
    destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                    EQ & MU' & WM' & MI' & ST' & SC' & ER').
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
    split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
    exact (conj MI' (conj ST' (conj SC' ER'))).
Qed.
