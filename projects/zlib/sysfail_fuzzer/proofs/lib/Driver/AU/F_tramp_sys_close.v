(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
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

 
Lemma close_int_zero : forall u, - 2 ^ 31 <= u < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 u)) = 0 -> u = 0.
Proof.
  intros u Hu H. unfold sx32 in H. rewrite Z_to_bv_unsigned, Z_to_bv_unsigned in H.
  rewrite swrap32_eqL in H. unfold bv_wrap, bv_modulus in H. change (2 ^ Z.of_N 64) with (2 ^ 64) in H.
  Z.div_mod_to_equations. lia.
Qed.



Definition close_rest_P (X : sysS -> Z -> Z -> Prop) : Prop :=
  forall (RNG : footprint) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv : word) (fd en lo : Z),
  X s fd en ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a2 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a1 = Z_to_bv 64 AddrAUS.d_fabsent ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - 16 \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := close_body s (bv_unsigned errv) fd en in
  evtF psegsAUS RNG (sys_post psegsAUS AddrAUS.d_fabsent 16 [errno_ivl tp]
              (fun m' => sys_cells psegsAUS AddrAUS.d_fabsent m' s' /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_close + 0x48))) fc None m (seg_rom psegsAUS)).

 
Ltac close_leaf_bad FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3 :=
  release_frame FR ST (bv_unsigned sp);
  apply evtF_done; unfold sys_post;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split; [| exact ERR];
  apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUA WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.

 
Lemma close_rest_range : close_rest_P (fun s fd _ => ~ (3 <= fd < 67)).
Proof.
  unfold close_rest_P. intros until lo. intros FOUT SC ERR ST LO -> FD -> EN -> MI SEP1 SEP2 SEP3 TP. intros RIMG RSTK RERR.
  pose proof (conj SC I) as SCK. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (close_body s (bv_unsigned errv) fd en) as [[r e'] s'] eqn:MODEL.
  unfold close_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with true in MODEL
    by (symmetry; apply Bool.orb_true_iff; destruct (Z_lt_le_dec fd 3); [left; apply Z.ltb_lt; lia |
        right; rewrite Z.geb_leb; apply Z.leb_le; lia]).
  injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MUA.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep.
  lstep. if_cases K; zify_cond K.
  2: { exfalso. apply FOUT. first [exact (proj1 (fd_range_test fd FD) K) | exact (proj1 (fd_range_test' fd FD) K)]. }
  repeat lstep.
  close_leaf_bad FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 
Lemma close_rest_free : close_rest_P (fun s fd _ => 3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) = 0).
Proof.
  unfold close_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> EN -> MI SEP1 SEP2 SEP3 TP. intros RIMG RSTK RERR.
  destruct XP as (FIN & XU).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (close_body s (bv_unsigned errv) fd en) as [[r e'] s'] eqn:MODEL.
  unfold close_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  rewrite XU in MODEL. cbn [Z.eqb] in MODEL.
  injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MUA.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD, XU.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep.
  lstep. if_cases K; zify_cond K.
  1: { exfalso.
       first [ exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test' fd FD) FIN) K)
             | exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test fd FD) FIN) K) ]. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  2: { exfalso. apply K2. subst du. reflexivity. }
  repeat lstep.
  close_leaf_bad FR ST sp m MU MUA WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.



Ltac cls_mod3 K en XE :=
  let go L :=
    let f := eval pattern en in L in
    lazymatch f with
    | ?F en =>
        let CL := fresh "CL" in
        assert (CL : forall x, 0 <= x < 256 -> F x = x mod 3)
          by (let H := fresh "H" in let x := fresh "x" in let Hx := fresh "Hx" in
              assert (H : forallb (fun x => Z.eqb (F (Z.of_nat x)) (Z.of_nat x mod 3)) (seq 0 256) = true)
                by (vm_compute; reflexivity);
              intros x Hx; rewrite forallb_forall in H; specialize (H (Z.to_nat x) ltac:(apply in_seq; lia));
              rewrite Z2Nat.id in H by lia; apply Z.eqb_eq; exact H);
        let CE := fresh "CE" in
        pose proof (CL en XE) as CE; cbv beta in CE; rewrite CE in K; clear CL CE
    end in
  lazymatch type of K with
  | ?L = _ => go L
  | ?L <> _ => go L
  end.

 
Lemma close_class_byte : forall en, 0 <= en < 256 -> entry_class K_CLOSE en = en mod 3.
Proof.
  intros en H. unfold entry_class. replace (en <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

 
Ltac close_leaf_ok FR ST sp m MU MUB WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD s fd :=
  release_frame FR ST (bv_unsigned sp);
  apply evtF_done; unfold sys_post;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split;
  [| try rewrite Z_to_bv_unsigned_id; exact ERR];
  unfold FD_BASE;
  lazymatch type of MUB with munch ?W3 m ?m1 =>
    refine (sys_cells_set_slot psegsAUS AddrAUS.d_fabsent _ m m1 s (fd - 3) _ WF Hi _
              (magree_of_munch psegsAUS W3 m m1 MUB WM) _ (proj1 SCK) _)
  end;
  [ unfold desc_ok; cbn [d_used d_acc d_status d_cloexec d_off];
    let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in let O4 := fresh "O" in let O5 := fresh "O" in
    destruct OKD as (O1 & O2 & O3 & O4 & O5); repeat split; lia
  | let a := fresh "a" in let Ha := fresh "Ha" in let Hn := fresh "Hn" in
    intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
  | unfold desc_cells; cbn [d_used d_acc d_status d_cloexec d_off]; refine (rwc_at _ _ _ _ _ _ CD); lia ].

 
Ltac close_leaf_eio FR ST sp m MU MUC WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD s fd :=
  release_frame FR ST (bv_unsigned sp);
  apply evtF_done; unfold sys_post;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split; [| exact ERR];
  unfold FD_BASE;
  lazymatch type of MUC with munch ?W3 m ?m1 =>
    refine (sys_cells_set_slot psegsAUS AddrAUS.d_fabsent _ m m1 s (fd - 3) _ WF Hi _
              (magree_of_munch psegsAUS W3 m m1 MUC WM) _ (proj1 SCK) _)
  end;
  [ unfold desc_ok; cbn [d_used d_acc d_status d_cloexec d_off];
    let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in let O4 := fresh "O" in let O5 := fresh "O" in
    destruct OKD as (O1 & O2 & O3 & O4 & O5); repeat split; lia
  | let a := fresh "a" in let Ha := fresh "Ha" in let Hn := fresh "Hn" in
    intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
  | unfold desc_cells; cbn [d_used d_acc d_status d_cloexec d_off]; refine (rwc_at _ _ _ _ _ _ CD); lia ].

 
Lemma close_rest_byte : close_rest_P (fun s fd en => 3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) <> 0 /\ 0 <= en < 256).
Proof.
  unfold close_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> EN -> MI SEP1 SEP2 SEP3 TP. intros RIMG RSTK RERR.
  destruct XP as (FIN & XU & XE).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (close_body s (bv_unsigned errv) fd en) as [[r e'] s'] eqn:MODEL.
  unfold close_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  replace (d_used (fd_slot s (fd - 3)) =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact XU).
  rewrite (close_class_byte en XE) in MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp);
                          (AddrAUS.d_fabsent + 24 * (fd - 3) + 88, AddrAUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MUB.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp);
                          (AddrAUS.d_fabsent + 24 * (fd - 3) + 88, AddrAUS.d_fabsent + 24 * (fd - 3) + 112);
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MUC.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD, XU, MODEL.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep.
  lstep. if_cases K; zify_cond K.
  1: { exfalso.
       first [ exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test' fd FD) FIN) K)
             | exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test fd FD) FIN) K) ]. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. apply XU. destruct OKD as (O1 & _). exact (close_int_zero du O1 K2). }
  lstep. lstep.
  lstep. if_cases K3; zify_cond K3.
  1: { exfalso. clear - K3 XE. lia. }
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  lstep. if_cases K4; zify_cond K4; cls_mod3 K4 en XE.
  -  
    replace (en mod 3 =? 1) with false in MODEL by (symmetry; apply Z.eqb_neq; exact K4).
    injection MODEL as <- <- <-. clear MUC.
    lstep. lstep. lstep. lstep.
    close_leaf_ok FR ST sp m MU MUB WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD s fd.
  -  
    replace (en mod 3 =? 1) with true in MODEL by (symmetry; apply Z.eqb_eq; exact K4).
    injection MODEL as <- <- <-. clear MUB.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    repeat lstep.
    close_leaf_eio FR ST sp m MU MUC WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD s fd.
Qed.

 
Lemma close_rest_neg : close_rest_P (fun s fd en => 3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) <> 0 /\ en = -1).
Proof.
  unfold close_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> EN -> MI SEP1 SEP2 SEP3 TP. intros RIMG RSTK RERR.
  destruct XP as (FIN & XU & XE). subst en.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF. clear SC.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  destruct (close_body s (bv_unsigned errv) fd (-1)) as [[r e'] s'] eqn:MODEL.
  unfold close_body, desc_of, FD_BASE, NFD in MODEL.
  replace ((fd <? 3) || (fd >=? 3 + 64)) with false in MODEL
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
  replace (d_used (fd_slot s (fd - 3)) =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact XU).
  change (entry_class K_CLOSE (-1) =? 1) with false in MODEL. cbv iota in MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp);
                          (AddrAUS.d_fabsent + 24 * (fd - 3) + 88, AddrAUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MUB.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_ok in OKD. cbn [d_used d_acc d_status d_cloexec d_off] in OKD, XU, MODEL.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  injection MODEL as <- <- <-.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep.
  lstep. if_cases K; zify_cond K.
  1: { exfalso.
       first [ exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test' fd FD) FIN) K)
             | exact (proj1 (Z.le_ngt _ _) (proj2 (fd_range_test fd FD) FIN) K) ]. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. apply XU. destruct OKD as (O1 & _). exact (close_int_zero du O1 K2). }
  lstep. lstep.
  lstep. if_cases K3; zify_cond K3.
  2: { exfalso. clear - K3. vm_compute in K3. discriminate K3. }
  repeat lstep.
  close_leaf_ok FR ST sp m MU MUB WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD s fd.
Qed.

 
Lemma close_rest : close_rest_P (fun _ _ _ => True).
Proof.
  unfold close_rest_P. intros until lo. intros _ SC ERR ST LO E0 FD E2 EN.
  destruct (Z_lt_le_dec fd 3) as [L3 | L3].
  1: { assert (NR : ~ (3 <= fd < 67)) by lia.
       exact (close_rest_range RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd en lo NR SC ERR ST LO E0 FD E2 EN). }
  destruct (Z_lt_le_dec fd 67) as [L67 | L67].
  2: { assert (NR : ~ (3 <= fd < 67)) by lia.
       exact (close_rest_range RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd en lo NR SC ERR ST LO E0 FD E2 EN). }
  assert (FIN : 3 <= fd < 67) by lia.
  destruct (Z.eq_dec (d_used (fd_slot s (fd - 3))) 0) as [U0 | U0].
  1: exact (close_rest_free RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd en lo (conj FIN U0) SC ERR ST LO E0 FD E2 EN).
  destruct EN as [EM | EB].
  1: exact (close_rest_neg RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd en lo (conj FIN (conj U0 EM)) SC ERR ST LO E0 FD E2 (or_introl EM)).
  exact (close_rest_byte RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd en lo (conj FIN (conj U0 EB)) SC ERR ST LO E0 FD E2 (or_intror EB)).
Qed.

 
Lemma close_rest_eq : forall (RNG : footprint) (s : sysS) (errv : word) (fd en lo r e' : Z) (s' : sysS),
  close_body s (bv_unsigned errv) fd en = (r, e', s') ->
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a2 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a1 = Z_to_bv 64 AddrAUS.d_fabsent ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - 16 \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (sys_post psegsAUS AddrAUS.d_fabsent 16 [errno_ivl tp]
              (fun m' => sys_cells psegsAUS AddrAUS.d_fabsent m' s' /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_close + 0x48))) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG s errv fd en lo r e' s' MODEL.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m.
  pose proof (close_rest RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv fd en lo I) as R.
  rewrite MODEL in R. exact R.
Qed.

Lemma tramp_sys_closeSAU_spec :
  TrampSysStmtSAU.tramp_sys_closeSAU_stmt.
Proof.
  unfold TrampSysStmtSAU.tramp_sys_closeSAU_stmt, TrampSysStmtF.tramp_sys_close_stmtF.
  intros until lo. intros PRE EPRE -> FD. intros RIMG RSTK RERR.
  destruct PRE as (SC & ST & LO & MI & SEP2 & TP). destruct EPRE as (ERR & SEP1 & SEP3).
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
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
   
  pose proof (munch_refl [(addr! (AddrAUS.d_fabsent + 40), addr! (AddrAUS.d_fabsent + 88))]%Z m) as MUt.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s 0 WF0 H0)) in SC0.
  destruct SC0 as (_ & _ & CL & CP & CC & _ & _ & _ & CT & _ & _ & _).
  pose proof (conj CT I) as CTK. clear CT.
  pose proof (conj ERR I) as ERRK. clear ERR.
  rewrite EL in CL. rewrite EP in CP. rewrite EC in CC. cbn [map] in CL, CP, CC.
  match type of CL with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 16)) in CL by reflexivity end.
  match type of CP with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 40)) in CP by reflexivity end.
  match type of CC with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 64)) in CC by reflexivity end.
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
    apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3)]
             [C4 (Z_to_bv 64 p5)] _ (m32 (p4 + 1)) (tick_low p4 Rp4)) in CP.
    apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C4 (Z_to_bv 64 c3)]
             [C4 (Z_to_bv 64 c5)] _ (m32 (c4 + 1)) (tick_low c4 Rc4)) in CC.
    pose proof (sys_wf_ticked s K_CLOSE ltac:(unfold K_CLOSE; lia) WF0) as WFt.
    rewrite ticked_eq, EP, EC in WFt, MODEL.
    change (nthz [p0; p1; p2; p3; p4; p5] K_CLOSE) with p4 in WFt, MODEL.
    change (nthz [c0; c1; c2; c3; c4; c5] K_CLOSE) with c4 in WFt, MODEL.
    change (setz [p0; p1; p2; p3; p4; p5] K_CLOSE (m32 (p4 + 1))) with [p0; p1; p2; p3; m32 (p4 + 1); p5] in WFt, MODEL.
    change (setz [c0; c1; c2; c3; c4; c5] K_CLOSE (m32 (c4 + 1))) with [c0; c1; c2; c3; m32 (c4 + 1); c5] in WFt, MODEL.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (sys_cells_counts psegsAUS AddrAUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsAUS Wt m m1 MUt WM)
                    ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; lia)
                    (proj1 SCK) CP CC) as SC1
    end.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS Wt m m1 MUt WM) (proj1 ERRK)) as ERR;
      assert (ERRR : forall a, errno_addr tp <= a < errno_addr tp + Z.of_nat (cells_size [C4 errv]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; unfold SYS_END, PLAN_TAB in SEP3;
            repeat split; try exact I; lia);
      specialize (ERR ERRR); clear ERRR
    end.
    eapply evtF_mono.
    + eapply (close_rest_eq RNG _ errv fd (-1) lo r e' s' MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * exact LO.
      * reflexivity.
      * exact FD.
      * reflexivity.
      * left. reflexivity.
      * reflexivity.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact TP.
      * exact RIMG.
      * exact RSTK.
      * exact RERR.
    + intros ms' HP. unfold sys_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
  -  
    lstep. lstep. lstep. lstep. lstep.
    apply (proj1 (sx32_u32_lt p4 l4 Rp4 ltac:(lia))) in K.
    rewrite (sx32_u32_low p4 Rp4).
     
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS Wt m m1 MUt WM) (proj1 CTK)) as CT1;
      assert (CTR : forall a, PLAN_TAB AddrAUS.d_fabsent <= a <
                      PLAN_TAB AddrAUS.d_fabsent + Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; unfold PLAN_TAB in Ha; cbn [outside]; repeat split; try exact I; lia);
      specialize (CT1 CTR); clear CTR
    end.
    pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
    assert (HP2 : (Z.to_nat p4 < 256)%nat) by lia.
    pose proof (rw_cells_split_CB psegsAUS _ (PLAN_TAB AddrAUS.d_fabsent) [] 1536 _ []
                  [(256 * 4 + Z.to_nat p4)%nat; 1%nat; (511 - Z.to_nat p4)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
    clear CT1. cbn [app mk_CB_cells] in CT3.
    match type of CT3 with rw_cells _ ?mm ?A [?c1; ?c2; ?c3] =>
      apply (proj1 (rw_cells_app psegsAUS mm A [c1] [c2; c3])) in CT3; destruct CT3 as [_ CT3];
      apply (proj1 (rw_cells_app psegsAUS mm _ [c2] [c3])) in CT3; destruct CT3 as [TB _]
    end.
    rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab s))) (256 * 4 + Z.to_nat p4)%nat (Z_to_bv 8 0)
               ltac:(rewrite CW; lia)) in TB.
    rewrite (map_nth (Z_to_bv 8) (concat (s_tab s)) 0) in TB.
    assert (FTL : Forall (fun t => length t = 256%nat) (s_tab s)).
    { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
    rewrite (nth_concat_rows (s_tab s) 4 (Z.to_nat p4) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP2) in TB.
    apply rw_cells_CB1_C1 in TB.
    match type of TB with rw_cells _ _ ?A _ =>
      replace A with (addr! (AddrAUS.d_fabsent - 1054208) + p4 + 1024) in TB
        by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
    end.
    lstep. lstep.
    assert (ENB : entry_of s K_CLOSE = nth (Z.to_nat p4) (nth 4 (s_tab s) []) 0).
    { rewrite entry_of_eq, EP, EL. change (nthz [p0; p1; p2; p3; p4; p5] K_CLOSE) with p4.
      change (nthz [l0; l1; l2; l3; l4; l5] K_CLOSE) with l4.
      replace (p4 <? l4) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    assert (XR : 0 <= nth (Z.to_nat p4) (nth 4 (s_tab s) []) 0 < 256).
    { assert (R2 : In (nth 4 (s_tab s) []) (s_tab s)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
      destruct (proj1 (Forall_forall _ _) FT _ R2) as [RL2 RB2].
      apply (proj1 (Forall_forall _ _) RB2). apply nth_In. rewrite RL2. unfold PLAN_MAX. lia. }
    rewrite ENB in MODEL.
    apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3)]
             [C4 (Z_to_bv 64 p5)] _ (m32 (p4 + 1)) (tick_low p4 Rp4)) in CP.
    apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C4 (Z_to_bv 64 c3)]
             [C4 (Z_to_bv 64 c5)] _ (m32 (c4 + 1)) (tick_low c4 Rc4)) in CC.
    pose proof (sys_wf_ticked s K_CLOSE ltac:(unfold K_CLOSE; lia) WF0) as WFt.
    rewrite ticked_eq, EP, EC in WFt, MODEL.
    change (nthz [p0; p1; p2; p3; p4; p5] K_CLOSE) with p4 in WFt, MODEL.
    change (nthz [c0; c1; c2; c3; c4; c5] K_CLOSE) with c4 in WFt, MODEL.
    change (setz [p0; p1; p2; p3; p4; p5] K_CLOSE (m32 (p4 + 1))) with [p0; p1; p2; p3; m32 (p4 + 1); p5] in WFt, MODEL.
    change (setz [c0; c1; c2; c3; c4; c5] K_CLOSE (m32 (c4 + 1))) with [c0; c1; c2; c3; m32 (c4 + 1); c5] in WFt, MODEL.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (sys_cells_counts psegsAUS AddrAUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsAUS Wt m m1 MUt WM)
                    ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; lia)
                    (proj1 SCK) CP CC) as SC1
    end.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS Wt m m1 MUt WM) (proj1 ERRK)) as ERR;
      assert (ERRR : forall a, errno_addr tp <= a < errno_addr tp + Z.of_nat (cells_size [C4 errv]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; unfold SYS_END, PLAN_TAB in SEP3;
            repeat split; try exact I; lia);
      specialize (ERR ERRR); clear ERRR
    end.
    eapply evtF_mono.
    + eapply (close_rest_eq RNG _ errv fd (nth (Z.to_nat p4) (nth 4 (s_tab s) []) 0) lo r e' s' MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * exact LO.
      * reflexivity.
      * exact FD.
      * cbv beta. apply zext_byte. exact XR.
      * right. exact XR.
      * reflexivity.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact TP.
      * exact RIMG.
      * exact RSTK.
      * exact RERR.
    + intros ms' HP. unfold sys_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
Qed.
