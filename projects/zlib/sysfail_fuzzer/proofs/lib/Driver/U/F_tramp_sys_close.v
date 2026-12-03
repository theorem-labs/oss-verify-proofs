(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma sx32_int_zero : forall u, - 2 ^ 31 <= u < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 u)) = 0 -> u = 0.
Proof.
  intros u Hu H. unfold sx32 in H. rewrite Z_to_bv_unsigned, Z_to_bv_unsigned in H.
  rewrite swrap32_eqL in H. unfold bv_wrap, bv_modulus in H. change (2 ^ Z.of_N 64) with (2 ^ 64) in H.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma land_en_neg : forall en, (en = -1 \/ 0 <= en < 256) ->
  (9223372036854775808 <= Z.land en 18446744073709551615 <-> en < 0).
Proof.
  intros en H. destruct H as [-> | H]; [vm_compute; split; intro; [reflexivity | discriminate] |].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
Qed.



Local Ltac cls3_fix KC en EN' :=
  let X := lazymatch type of KC with
           | ?X = _ => X | ?X <> _ => X | ~ (?X = _) => X
           end in
  let g := eval pattern en in X in
  lazymatch g with
  | ?f en =>
    let H := fresh "H" in
    assert (H : forallb (fun x => Z.eqb (f (Z.of_nat x)) (Z.of_nat x mod 3)) (seq 0 256) = true)
      by (vm_compute; reflexivity);
    rewrite forallb_forall in H;
    specialize (H (Z.to_nat en) ltac:(apply in_seq; lia));
    rewrite Z2Nat.id in H by lia;
    apply Z.eqb_eq in H; cbv beta in H;
    rewrite H in KC; clear H
  end.

 
Definition close_body (s : sysS) (e fd en : Z) : Z * Z * sysS :=
  match desc_of s fd with
  | None => (-1, EBADF, s)
  | Some d =>
    let s := set_slot s (fd - FD_BASE) (mkDesc 0 (d_acc d) (d_status d) (d_cloexec d) (d_off d)) in
    if entry_class K_CLOSE en =? 1 then (-1, EIO, s) else (0, e, s)
  end.

Lemma sys_close_body : forall s e fd,
  sys_close s e fd = close_body (ticked s K_CLOSE) e fd (entry_of s K_CLOSE).
Proof. intros. unfold sys_close. rewrite tick_split. reflexivity. Qed.

 
Definition close_rest_P (X : sysS -> Z -> Prop) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv : word) (fd en lo : Z),
  X s fd ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 AddrUS.d_fabsent ->
  a2 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 16 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  let '(r, e', s') := close_body s (bv_unsigned errv) fd en in
  evt psegsUS (sys_post psegsUS AddrUS.d_fabsent 16 [errno_ivl tp]
                (fun m' => sys_cells psegsUS AddrUS.d_fabsent m' s' /\ rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
                ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_close + 0x48))) fc None m (seg_rom psegsUS)).

 
Local Ltac close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 :=
  release_frame FR ST (bv_unsigned sp);
  apply evt_done; unfold sys_post;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split; [| exact ERR];
  apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.



Local Ltac close_slot FR ST sp m MU MU3 WM MI SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd ERR :=
  release_frame FR ST (bv_unsigned sp);
  apply evt_done; unfold sys_post;
  do 15 eexists; split; [rewrite ?Z_to_bv_land_ones; reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |];
  split; [| first [exact ERR | rewrite Z_to_bv_unsigned_id; exact ERR]];
  unfold FD_BASE;
  lazymatch type of MU3 with munch ?W3 m ?m1 =>
    refine (sys_cells_set_slot psegsUS AddrUS.d_fabsent _ m m1 s (fd - 3) _ WF Hi _
              (magree_of_munch psegsUS W3 m m1 MU3 WM) _ (proj1 SCK) _)
  end;
  [ unfold desc_ok; cbn [d_used d_acc d_status d_cloexec d_off];
    let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in let O4 := fresh "O" in let O5 := fresh "O" in
    destruct OKD as (O1 & O2 & O3 & O4 & O5); repeat split; lia
  | let a := fresh "a" in let Ha := fresh "Ha" in let Hn := fresh "Hn" in
    intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
  | unfold desc_cells; cbn [d_used d_acc d_status d_cloexec d_off]; refine (rwc_at _ _ _ _ _ _ CD'); lia ].

 
Lemma close_rest_out : close_rest_P (fun s fd => ~ (3 <= fd < 67)).
Proof.
  unfold close_rest_P. intros until lo. intros FOUT SC ERR ST LO -> FD -> -> EN MI SEP1 SEP2 SEP3 TP.
  pose proof (conj SC I) as SCK.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  destruct (close_body s (bv_unsigned errv) fd en) as [[r e'] s'] eqn:MODEL.
  unfold close_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with true in MODEL
    by (symmetry; apply Bool.orb_true_iff; destruct (Z_lt_le_dec fd 3); [left; apply Z.ltb_lt; lia |
        right; rewrite Z.geb_leb; apply Z.leb_le; lia]).
  injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
  2: { exfalso. apply FOUT. first [exact (proj1 (fd_range_test fd FD) K) | exact (proj1 (fd_range_test' fd FD) K)]. }
  repeat lstep.
  close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 
Lemma close_rest_in : close_rest_P (fun s fd => 3 <= fd < 67).
Proof.
  unfold close_rest_P. intros until lo. intros FIN SC ERR ST LO -> FD -> -> EN MI SEP1 SEP2 SEP3 TP.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  destruct (close_body s (bv_unsigned errv) fd en) as [[r e'] s'] eqn:MODEL.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  pose proof (conj CD I) as CDK. clear CD.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (AddrUS.d_fabsent + 24 * (fd - 3) + 88, AddrUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  match type of MU2 with munch ?W2 m ?mc =>
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) (proj1 CDK)) as CD';
    assert (CDR : forall a, AddrUS.d_fabsent + 88 + 24 * (fd - 3) <= a < AddrUS.d_fabsent + 88 + 24 * (fd - 3) + 24 -> outside W2 a)
      by (intros a Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia);
    specialize (CD' CDR)
  end.
  rewrite (slot_off_eq fd FIN).
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD' by lia.
  lstep.
  lstep. if_cases K2; zify_cond K2.
  1: {  
    assert (DUZ : du = 0) by (destruct OKD as (O1 & _); exact (sx32_int_zero du O1 K2)).
    unfold close_body, desc_of, FD_BASE, NFD in MODEL.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS in MODEL. cbn [d_used] in MODEL. rewrite DUZ in MODEL. cbn [Z.eqb] in MODEL.
    injection MODEL as <- <- <-.
    clear MU3.
    repeat lstep.
    close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3. }
  assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
  unfold close_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  rewrite <- DS in MODEL. cbn [d_used d_acc d_status d_cloexec d_off] in MODEL.
  replace (du =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact DUN).
  cbv beta iota zeta in MODEL. unfold entry_class in MODEL. change (nclass K_CLOSE) with 3 in MODEL.
  clear MU2.
  lstep. lstep. lstep. if_cases K3; zify_cond K3.
  1: {  
    apply (proj1 (land_en_neg en EN)) in K3.
    replace (en <? 0) with true in MODEL by (symmetry; apply Z.ltb_lt; exact K3).
    cbv iota in MODEL. change (0 =? 1) with false in MODEL. cbv iota in MODEL.
    injection MODEL as <- <- <-.
    lstep. lstep. lstep. lstep.
    close_slot FR ST sp m MU MU3 WM MI SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd ERR. }
   
  assert (EN' : 0 <= en < 256).
  { destruct EN as [E1 | E1]; [subst en; exfalso; vm_compute in K3; discriminate K3 | exact E1]. }
  replace (en <? 0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia). cbv iota in MODEL.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  if_cases KC; zify_cond KC.
  -  
    cls3_fix KC en EN'.
    replace (en mod 3 =? 1) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KC).
    cbv iota in MODEL. injection MODEL as <- <- <-.
    lstep. lstep. lstep. lstep.
    close_slot FR ST sp m MU MU3 WM MI SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd ERR.
  -  
    cls3_fix KC en EN'.
    replace (en mod 3 =? 1) with true in MODEL by (symmetry; apply Z.eqb_eq; exact KC).
    cbv iota in MODEL. injection MODEL as <- <- <-.
    repeat lstep.
    close_slot FR ST sp m MU MU3 WM MI SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd ERR.
Qed.

Lemma close_rest : close_rest_P (fun _ _ => True).
Proof.
  unfold close_rest_P. intros until lo. intros _.
  destruct (Z_lt_le_dec fd 3) as [L1 | L1]; [| destruct (Z_lt_le_dec fd 67) as [L2 | L2]].
  - exact (close_rest_out ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s errv fd en lo ltac:(cbv beta; lia)).
  - exact (close_rest_in ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s errv fd en lo (conj L1 L2)).
  - exact (close_rest_out ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s errv fd en lo ltac:(cbv beta; lia)).
Qed.

 
Lemma close_rest_eq : forall (s : sysS) (errv : word) (fd en lo r e' : Z) (s' : sysS),
  close_body s (bv_unsigned errv) fd en = (r, e', s') ->
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 AddrUS.d_fabsent ->
  a2 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 16 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  evt psegsUS (sys_post psegsUS AddrUS.d_fabsent 16 [errno_ivl tp]
                (fun m' => sys_cells psegsUS AddrUS.d_fabsent m' s' /\ rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
                ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_close + 0x48))) fc None m (seg_rom psegsUS)).
Proof.
  intros s errv fd en lo r e' s' MODEL.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m.
  pose proof (close_rest ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv fd en lo I) as R.
  rewrite MODEL in R. exact R.
Qed.

Theorem tramp_sys_closeSU_spec :
  TrampSysStmtSU.tramp_sys_closeSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sys_closeSU_stmt, tramp_sys_close_stmt.
  intros until lo. intros PRE EPRE -> FD.
  destruct PRE as (SC & ST & LO & MI & SEP2 & TP).
  destruct EPRE as (ERR & SEP1 & SEP3).
  rewrite sys_close_body.
  pose proof (conj SC I) as SCK.
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  pose proof WF as WF0. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  destruct (list6 _ LL) as (l0 & l1 & l2 & l3 & l4 & l5 & EL).
  destruct (list6 _ LP) as (p0 & p1 & p2 & p3 & p4 & p5 & EP).
  destruct (list6 _ LC) as (c0 & c1 & c2 & c3 & c4 & c5 & EC).
  assert (Rl4 : 0 <= l4 <= PLAN_MAX) by (rewrite EL in RL; apply (proj1 (Forall_forall _ _) RL); cbn; tauto).
  assert (Rp4 : 0 <= p4 < 2 ^ 32) by (rewrite EP in RP; apply (proj1 (Forall_forall _ _) RP); cbn; tauto).
  assert (Rc4 : 0 <= c4 < 2 ^ 32) by (rewrite EC in RC; apply (proj1 (Forall_forall _ _) RC); cbn; tauto).
  unfold PLAN_MAX in Rl4.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 40), addr! (AddrUS.d_fabsent + 88))]%Z m) as MUt.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF0 H0)) in SC0.
  destruct SC0 as (_ & _ & CL & CP & CC & _ & _ & _ & CT & _ & _ & _).
  pose proof (conj CT I) as CTK. clear CT.
  pose proof (conj ERR I) as ERRK. clear ERR.
  rewrite EL in CL. rewrite EP in CP. rewrite EC in CC. cbn [map] in CL, CP, CC.
  match type of CL with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 16)) in CL by reflexivity end.
  match type of CP with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 40)) in CP by reflexivity end.
  match type of CC with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 64)) in CC by reflexivity end.
  clear C0 C1 C2 C3 C4.
  destruct (close_body (ticked s K_CLOSE) (bv_unsigned errv) fd (entry_of s K_CLOSE)) as [[r e'] s'] eqn:MODEL.
  unfold entry_ms.
  lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep.
  lstep. if_cases K; zify_cond K.
  -  
    lstep.
    assert (KP : l4 <= p4).
    { apply Z.nlt_ge. intro KL. apply (proj2 (sx32_u32_lt p4 l4 Rp4 ltac:(lia))) in KL.
      exact (proj1 (Z.le_ngt _ _) K KL). }
    assert (EN1 : entry_of s K_CLOSE = -1).
    { rewrite entry_of_eq, EP, EL. change (nthz [p0; p1; p2; p3; p4; p5] K_CLOSE) with p4.
      change (nthz [l0; l1; l2; l3; l4; l5] K_CLOSE) with l4.
      replace (p4 <? l4) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    rewrite EN1 in MODEL.
    apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3)]
             [C4 (Z_to_bv 64 p5)] _ (m32 (p4 + 1)) (tick_low p4 Rp4)) in CP.
    apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C4 (Z_to_bv 64 c3)]
             [C4 (Z_to_bv 64 c5)] _ (m32 (c4 + 1)) (tick_low c4 Rc4)) in CC.
    pose proof (sys_wf_ticked s K_CLOSE ltac:(unfold K_CLOSE; lia) WF0) as WFt.
    rewrite ticked_eq, EP, EC in WFt, MODEL.
    change (nthz [p0; p1; p2; p3; p4; p5] K_CLOSE) with p4 in WFt, MODEL.
    change (nthz [c0; c1; c2; c3; c4; c5] K_CLOSE) with c4 in WFt, MODEL.
    change (setz [p0; p1; p2; p3; p4; p5] K_CLOSE (m32 (p4 + 1))) with [p0; p1; p2; p3; m32 (p4 + 1); p5] in WFt, MODEL.
    change (setz [c0; c1; c2; c3; c4; c5] K_CLOSE (m32 (c4 + 1))) with [c0; c1; c2; c3; m32 (c4 + 1); c5] in WFt, MODEL.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (sys_cells_counts psegsUS AddrUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsUS Wt m m1 MUt WM)
                    ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; lia)
                    (proj1 SCK) CP CC) as SC1
    end.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS Wt m m1 MUt WM) (proj1 ERRK)) as ERR;
      assert (ERRR : forall a, errno_addr tp <= a < errno_addr tp + Z.of_nat (cells_size [C4 errv]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; unfold SYS_END, PLAN_TAB in SEP3;
            repeat split; try exact I; lia);
      specialize (ERR ERRR); clear ERRR
    end.
    eapply evt_mono.
    + eapply (close_rest_eq _ errv fd (-1) lo r e' s' MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * exact LO.
      * reflexivity.
      * exact FD.
      * reflexivity.
      * reflexivity.
      * left. reflexivity.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact TP.
    + intros ms' HP. unfold sys_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & Q').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' Q')).
  -  
    lstep. lstep. lstep. lstep. lstep.
    apply (proj1 (sx32_u32_lt p4 l4 Rp4 ltac:(lia))) in K.
    rewrite (sx32_u32_low p4 Rp4).
     
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS Wt m m1 MUt WM) (proj1 CTK)) as CT1;
      assert (CTR : forall a, PLAN_TAB AddrUS.d_fabsent <= a <
                      PLAN_TAB AddrUS.d_fabsent + Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; unfold PLAN_TAB in Ha; cbn [outside]; repeat split; try exact I; lia);
      specialize (CT1 CTR); clear CTR
    end.
    pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
    assert (HP4 : (Z.to_nat p4 < 256)%nat) by lia.
    pose proof (rw_cells_split_CB psegsUS _ (PLAN_TAB AddrUS.d_fabsent) [] 1536 _ []
                  [(256 * 4 + Z.to_nat p4)%nat; 1%nat; (511 - Z.to_nat p4)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
    clear CT1. cbn [app mk_CB_cells] in CT3.
    match type of CT3 with rw_cells _ ?mm ?A [?c1; ?c2; ?c3] =>
      apply (proj1 (rw_cells_app psegsUS mm A [c1] [c2; c3])) in CT3; destruct CT3 as [_ CT3];
      apply (proj1 (rw_cells_app psegsUS mm _ [c2] [c3])) in CT3; destruct CT3 as [TB _]
    end.
    rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab s))) (256 * 4 + Z.to_nat p4)%nat (Z_to_bv 8 0)
               ltac:(rewrite CW; lia)) in TB.
    rewrite (map_nth (Z_to_bv 8) (concat (s_tab s)) 0) in TB.
    assert (FTL : Forall (fun t => length t = 256%nat) (s_tab s)).
    { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
    rewrite (nth_concat_rows (s_tab s) 4 (Z.to_nat p4) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP4) in TB.
    apply rw_cells_CB1_C1 in TB.
    match type of TB with rw_cells _ _ ?A _ =>
      replace A with (addr! (AddrUS.d_fabsent - 1054208) + p4 + 1024) in TB
        by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
    end.
    lstep. lstep.
    assert (ENB : entry_of s K_CLOSE = nth (Z.to_nat p4) (nth 4 (s_tab s) []) 0).
    { rewrite entry_of_eq, EP, EL. change (nthz [p0; p1; p2; p3; p4; p5] K_CLOSE) with p4.
      change (nthz [l0; l1; l2; l3; l4; l5] K_CLOSE) with l4.
      replace (p4 <? l4) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    assert (XR : 0 <= nth (Z.to_nat p4) (nth 4 (s_tab s) []) 0 < 256).
    { assert (R4 : In (nth 4 (s_tab s) []) (s_tab s)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
      destruct (proj1 (Forall_forall _ _) FT _ R4) as [RL4 RB4].
      apply (proj1 (Forall_forall _ _) RB4). apply nth_In. rewrite RL4. unfold PLAN_MAX. lia. }
    rewrite ENB in MODEL.
    apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3)]
             [C4 (Z_to_bv 64 p5)] _ (m32 (p4 + 1)) (tick_low p4 Rp4)) in CP.
    apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C4 (Z_to_bv 64 c3)]
             [C4 (Z_to_bv 64 c5)] _ (m32 (c4 + 1)) (tick_low c4 Rc4)) in CC.
    pose proof (sys_wf_ticked s K_CLOSE ltac:(unfold K_CLOSE; lia) WF0) as WFt.
    rewrite ticked_eq, EP, EC in WFt, MODEL.
    change (nthz [p0; p1; p2; p3; p4; p5] K_CLOSE) with p4 in WFt, MODEL.
    change (nthz [c0; c1; c2; c3; c4; c5] K_CLOSE) with c4 in WFt, MODEL.
    change (setz [p0; p1; p2; p3; p4; p5] K_CLOSE (m32 (p4 + 1))) with [p0; p1; p2; p3; m32 (p4 + 1); p5] in WFt, MODEL.
    change (setz [c0; c1; c2; c3; c4; c5] K_CLOSE (m32 (c4 + 1))) with [c0; c1; c2; c3; m32 (c4 + 1); c5] in WFt, MODEL.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (sys_cells_counts psegsUS AddrUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsUS Wt m m1 MUt WM)
                    ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; lia)
                    (proj1 SCK) CP CC) as SC1
    end.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS Wt m m1 MUt WM) (proj1 ERRK)) as ERR;
      assert (ERRR : forall a, errno_addr tp <= a < errno_addr tp + Z.of_nat (cells_size [C4 errv]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; unfold SYS_END, PLAN_TAB in SEP3;
            repeat split; try exact I; lia);
      specialize (ERR ERRR); clear ERRR
    end.
    eapply evt_mono.
    + eapply (close_rest_eq _ errv fd (nth (Z.to_nat p4) (nth 4 (s_tab s) []) 0) lo r e' s' MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * exact LO.
      * reflexivity.
      * exact FD.
      * reflexivity.
      * cbv beta. apply zext_byte. exact XR.
      * right. exact XR.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact TP.
    + intros ms' HP. unfold sys_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & Q').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' Q')).
Qed.
