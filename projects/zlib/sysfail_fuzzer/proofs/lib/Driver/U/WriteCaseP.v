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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Definition whid (P : Prop) : Prop := P.
Ltac whide H := let T := type of H in change (whid T) in H.

 
Local Ltac werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 :=
  release_frame FR ST (bv_unsigned sp);
  try (replace (bv_unsigned sp - 80 + 80) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp));
  apply evt_done; unfold tramp_sys_write_post, WRITE_DEPTH;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split; [| exact ERR];
  apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.

 
Lemma write_rest_bad : write_rest_P (fun s fd _ _ _ => ~ wopen s fd).
Proof.
  unfold write_rest_P. intros until fj. intros XP SC ERR ST LO FR -> FD -> EN -> NR SRC MI SEP1 SEP2 SEP3 SEP4 TP.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  assert (MB : write_body s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned buf =? 0) en = (-1, EBADF, s)).
  { unfold write_body, desc_of, FD_BASE, NFD. destruct ((fd <? 3) || (fd >=? 3 + 64)) eqn:E1; [reflexivity |].
    destruct (d_used (fd_slot s (fd - 3)) =? 0) eqn:E2; [reflexivity |].
    replace (d_acc (fd_slot s (fd - 3)) =? O_RDONLY) with true; [reflexivity |].
    symmetry. apply Z.eqb_eq. unfold O_RDONLY.
    destruct (Z.eq_dec (d_acc (fd_slot s (fd - 3))) 0) as [A | A]; [exact A |]. exfalso. apply XP.
    apply Bool.orb_false_iff in E1. destruct E1 as [E1a E1b]. apply Z.ltb_ge in E1a. rewrite Z.geb_leb in E1b.
    apply Z.leb_gt in E1b. apply Z.eqb_neq in E2. unfold wopen. lia. }
  rewrite MB. cbv iota.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  assert (FR3 : (3 <= fd < 67) \/ ~ (3 <= fd < 67)) by lia.
  destruct FR3 as [FIN | FOUT].
  2: { lstep. lstep. lstep. if_cases K; zify_cond K.
       2: { exfalso. apply FOUT. first [exact (proj1 (fd_range_test fd FD) K) | exact (proj1 (fd_range_test' fd FD) K)]. }
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  unfold wopen in XP. rewrite <- DS in XP. cbn [d_used d_acc] in XP.
  lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  lstep. lstep. if_cases K2; zify_cond K2.
  -  
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
  - lstep. lstep. lstep. if_cases K3; zify_cond K3.
    +  
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
    + exfalso. apply XP. split; [exact FIN |].
      split; intro E; subst; [apply K2 | apply K3]; reflexivity.
Qed.

 
Local Ltac zero_model_ok MODEL :=
  change (0 =? 2) with false in MODEL; change (0 =? 3) with false in MODEL; change (0 =? 4) with false in MODEL;
  change (0 =? 5) with false in MODEL; cbn [andb] in MODEL; cbv iota in MODEL; injection MODEL as <- <- <-.

 
Local Ltac wok_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 :=
  release_frame FR ST (bv_unsigned sp);
  try (replace (bv_unsigned sp - 80 + 80) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp));
  apply evt_done; unfold tramp_sys_write_post, WRITE_DEPTH;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split;
  [| rewrite Z_to_bv_unsigned_id; exact ERR];
  apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.

 
Local Ltac fold_cls6 en EN' :=
  repeat match goal with
  | |- context [Z.land (Z.land (en + ?X) 18446744073709551615) 255] =>
      first [change (Z.land (Z.land (en + X) 18446744073709551615) 255) with (cls6_core en);
             rewrite (cls6_ok en EN')
            | change (Z.land (Z.land (en + X) 18446744073709551615) 255) with (cls6_core2 en);
              rewrite (cls6_ok2 en EN')]
  | H : context [Z.land (Z.land (en + ?X) 18446744073709551615) 255] |- _ =>
      first [change (Z.land (Z.land (en + X) 18446744073709551615) 255) with (cls6_core en) in H;
             rewrite (cls6_ok en EN') in H
            | change (Z.land (Z.land (en + X) 18446744073709551615) 255) with (cls6_core2 en) in H;
              rewrite (cls6_ok2 en EN') in H]
  end.

 

 
Lemma write_rest_efault_n : write_rest_P (fun s fd n _ _ => wopen s fd /\ n > SSIZE_MAX).
Proof.
  unfold write_rest_P. intros until fj. intros XP SC ERR ST LO FR -> FD -> EN -> NR SRC MI SEP1 SEP2 SEP3 SEP4 TP.
  destruct XP as [XO XQ]. destruct XO as (FIN & XU & XA).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  try rewrite <- DS in XU. try rewrite <- DS in XA. cbn [d_used d_acc] in XU, XA.
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact XU). reflexivity. }
  unfold write_body. rewrite DS2. cbv beta iota. cbn [d_used d_acc d_status d_cloexec d_off].
  replace (da =? O_RDONLY) with false by (symmetry; apply Z.eqb_neq; unfold O_RDONLY; exact XA). cbv iota.
   
  replace (n >? SSIZE_MAX) with true by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_lt; lia). cbv iota.
  whide XU. whide XA. whide EN. whide SEP1. whide SEP2. whide SEP3. whide SEP4. whide SRC.
  lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. unfold whid in XU. apply XU. apply (sx32_zero du ltac:(lia) K2). }
  clear K K2.
  lstep. lstep. lstep. if_cases K3; zify_cond K3.
  1: { exfalso. unfold whid in XA. apply XA. apply (sx32_zero da ltac:(lia) K3). }
  clear K3.
  lstep. if_cases K4; zify_cond K4.
  2: { exfalso. unfold SSIZE_MAX in XQ. lia. }
  unfold whid in SEP1, SEP2, SEP3.
  try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
  werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

Lemma write_rest_einval : write_rest_P (fun s fd n _ _ => wopen s fd /\ (n <= SSIZE_MAX /\ rw_overflows (d_off (fd_slot s (fd - 3))) n = true)).
Proof.
  unfold write_rest_P. intros until fj. intros XP SC ERR ST LO FR -> FD -> EN -> NR SRC MI SEP1 SEP2 SEP3 SEP4 TP.
  destruct XP as [XO XQ]. destruct XO as (FIN & XU & XA).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  try rewrite <- DS in XU. try rewrite <- DS in XA. cbn [d_used d_acc] in XU, XA.
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact XU). reflexivity. }
  unfold write_body. rewrite DS2. cbv beta iota. cbn [d_used d_acc d_status d_cloexec d_off].
  replace (da =? O_RDONLY) with false by (symmetry; apply Z.eqb_neq; unfold O_RDONLY; exact XA). cbv iota.
   
  cbn [d_off] in XQ. destruct XQ as [XQ1 XQ2].
  replace (n >? SSIZE_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia). cbv iota.
  rewrite XQ2. cbv iota.
  whide XU. whide XA. whide EN. whide SEP1. whide SEP2. whide SEP3. whide SEP4. whide SRC.
  lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. unfold whid in XU. apply XU. apply (sx32_zero du ltac:(lia) K2). }
  clear K K2.
  lstep. lstep. lstep. if_cases K3; zify_cond K3.
  1: { exfalso. unfold whid in XA. apply XA. apply (sx32_zero da ltac:(lia) K3). }
  clear K3.
  lstep. if_cases K4; zify_cond K4.
  1: { exfalso. unfold SSIZE_MAX in XQ1. lia. }
  lstep. lstep. lstep. if_cases K5; zify_cond K5.
  2: { exfalso. rewrite rw_ov_land in XQ2. apply Z.leb_le in XQ2. lia. }
  unfold whid in SEP1, SEP2, SEP3.
  try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
  werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.



Lemma write_rest_zero : write_rest_P (fun s fd n _ _ => wopen s fd /\ (n = 0 /\ rw_overflows (d_off (fd_slot s (fd - 3))) n = false)).
Proof.
  unfold write_rest_P. intros until fj. intros XP SC ERR ST LO FR -> FD -> EN -> NR SRC MI SEP1 SEP2 SEP3 SEP4 TP.
  destruct XP as [XO XQ]. destruct XO as (FIN & XU & XA).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  try rewrite <- DS in XU. try rewrite <- DS in XA. cbn [d_used d_acc] in XU, XA.
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact XU). reflexivity. }
  destruct (write_body s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned buf =? 0) en) as [[r e'] s'] eqn:MODEL.
  unfold write_body in MODEL. rewrite DS2 in MODEL. cbv beta iota in MODEL.
  cbn [d_used d_acc d_status d_cloexec d_off] in MODEL.
  replace (da =? O_RDONLY) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold O_RDONLY; exact XA).
  cbv iota in MODEL.
   
  cbn [d_off] in XQ. destruct XQ as [XQ1 XQ2].
  replace (n >? SSIZE_MAX) with false in MODEL by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold SSIZE_MAX; lia).
  cbv iota in MODEL.
  rewrite XQ2 in MODEL. cbv iota in MODEL.
  replace (n =? 0) with true in MODEL by (symmetry; apply Z.eqb_eq; exact XQ1). cbv iota in MODEL.
  unfold entry_class in MODEL. change (nclass K_WRITE) with 6 in MODEL.
  whide XU. whide XA. whide EN. whide SEP1. whide SEP2. whide SEP3. whide SEP4. whide SRC.
  lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. unfold whid in XU. apply XU. apply (sx32_zero du ltac:(lia) K2). }
  clear K K2.
  lstep. lstep. lstep. if_cases K3; zify_cond K3.
  1: { exfalso. unfold whid in XA. apply XA. apply (sx32_zero da ltac:(lia) K3). }
  clear K3.
  lstep. if_cases K4; zify_cond K4.
  1: { exfalso. lia. }
  lstep. lstep. lstep. if_cases K5; zify_cond K5.
  1: { exfalso. rewrite rw_ov_land in XQ2. apply Z.leb_gt in XQ2. lia. }
  lstep. if_cases K6; zify_cond K6.
  2: { exfalso. apply K6. exact XQ1. }
  lstep. if_cases KZ1; zify_cond KZ1.
  -  
    apply (proj1 (land_en_neg' en EN)) in KZ1.
    replace (en <? 0) with true in MODEL by (symmetry; apply Z.ltb_lt; exact KZ1). cbv iota in MODEL.
    zero_model_ok MODEL.
    unfold whid in SEP1, SEP2, SEP3.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    wok_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
  - assert (EN' : 0 <= en < 256)
      by (unfold whid in EN; destruct EN as [E1 | E1]; [subst en; exfalso; vm_compute in KZ1; discriminate KZ1 | exact E1]).
    replace (en <? 0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia). cbv iota in MODEL.
    pose proof (Z.mod_pos_bound en 6 ltac:(lia)) as M6.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_cases KZ2; zify_cond KZ2.
    + fold_cls6 en EN'. rewrite bv_signed_byte in KZ2 by lia.
      lstep. lstep. if_cases KZ3; zify_cond KZ3.
      *  
        fold_cls6 en EN'. rewrite KZ3 in MODEL.
        change (4 =? 2) with false in MODEL. change (4 =? 3) with false in MODEL. change (4 =? 4) with true in MODEL.
        cbv iota in MODEL. injection MODEL as <- <- <-.
        unfold whid in SEP1, SEP2, SEP3.
        try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
        werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
      * fold_cls6 en EN'.
        lstep. lstep. if_cases KZ4; zify_cond KZ4.
        -- exfalso. fold_cls6 en EN'. lia.
        --  
           fold_cls6 en EN'. rewrite KZ4 in MODEL.
           change (5 =? 2) with false in MODEL. change (5 =? 3) with false in MODEL. change (5 =? 4) with false in MODEL.
           change (5 =? 5) with true in MODEL. cbv iota in MODEL. unfold nonblock in MODEL.
           cbn [d_status andb] in MODEL. rewrite <- nonblock_byte in MODEL.
           apply cd_status_split in CD.
           lstep. lstep. lstep. if_cases KNB; zify_cond KNB.
           ++ rewrite unsigned_byte_mod in KNB.
              replace (Z.land ((dst / 256) mod 256) 8 =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KNB).
              cbv iota in MODEL. injection MODEL as <- <- <-.
              clear CD KNB.
              unfold whid in SEP1, SEP2, SEP3.
              try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
              werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
           ++ rewrite unsigned_byte_mod in KNB.
              replace (Z.land ((dst / 256) mod 256) 8 =? 0) with true in MODEL by (symmetry; apply Z.eqb_eq; exact KNB).
              cbv iota in MODEL. injection MODEL as <- <- <-.
              clear CD KNB.
              unfold whid in SEP1, SEP2, SEP3.
              try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
              wok_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
    + fold_cls6 en EN'. rewrite bv_signed_byte in KZ2 by lia.
      lstep. lstep. if_cases KZ5; zify_cond KZ5.
      *  
        fold_cls6 en EN'. rewrite KZ5 in MODEL. change (2 =? 2) with true in MODEL. cbv iota in MODEL.
        injection MODEL as <- <- <-.
        unfold whid in SEP1, SEP2, SEP3.
        try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
        werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
      * fold_cls6 en EN'.
        lstep. lstep. if_cases KZ6; zify_cond KZ6.
        --  
           fold_cls6 en EN'.
           replace (en mod 6 =? 2) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KZ5).
           replace (en mod 6 =? 3) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KZ6).
           replace (en mod 6 =? 4) with false in MODEL by (symmetry; apply Z.eqb_neq; lia).
           replace (en mod 6 =? 5) with false in MODEL by (symmetry; apply Z.eqb_neq; lia).
           cbv iota in MODEL. cbn [andb] in MODEL. cbv iota in MODEL. injection MODEL as <- <- <-.
           unfold whid in SEP1, SEP2, SEP3.
           try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
           wok_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
        --  
           fold_cls6 en EN'. rewrite KZ6 in MODEL.
           change (3 =? 2) with false in MODEL. change (3 =? 3) with true in MODEL. cbv iota in MODEL.
           injection MODEL as <- <- <-.
           unfold whid in SEP1, SEP2, SEP3.
           try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
           werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 


 
Definition short_fix (w k0 : Z) : Z := let k := if k0 <? 1 then 1 else k0 in if k >? w - 1 then w - 1 else k.

 
Lemma write_at_2cc : forall ra sp gp tp t0 t1 t2 s2 s3 s4 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd w P lo k0 : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P -> 2 <= w -> P + w <= INT64_MAX -> w < 2 ^ 31 -> w <= Z.of_nat (length src) -> 0 <= k0 < 2 ^ 63 ->
  bytes_at psegsUS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  let k := short_fix w k0 in
  let s1 := file_copy_in s P (map bv_unsigned src) k in
  evt psegsUS (tramp_sys_write_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s1 then with_size s1 (P + k) else s1) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 k0) (Z_to_bv 64 (w + -1))
               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrUS.d_fabsent) (Z_to_bv 64 (AddrUS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_write + 0x2cc))) fc None m (seg_rom psegsUS)).
Proof.
  intros until d. intros FIN DS HP0 HW HPW HW31 HWL HK0 SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3 k s1.
  unfold INT64_MAX in HPW.
  assert (E1 : k0 + Z.b2z (k0 <? 1) = if k0 <? 1 then 1 else k0) by (destruct (Z.ltb_spec k0 1); cbn [Z.b2z]; lia).
  assert (R1 : 1 <= (if k0 <? 1 then 1 else k0) < 2 ^ 63) by (destruct (Z.ltb_spec k0 1); lia).
  lstep. lstep. lstep. rewrite E1. if_cases KM; zify_cond KM.
  -  
    try rewrite E1 in KM. try rewrite (land_ones_id (if k0 <? 1 then 1 else k0) ltac:(lia)) in KM.
    assert (EK : (if k0 <? 1 then 1 else k0) = k)
      by (unfold k, short_fix; replace ((if k0 <? 1 then 1 else k0) >? w - 1) with false
            by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia); reflexivity).
    rewrite EK.
    eapply write_copy with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1: exact HP0.
    1-4: unfold k, short_fix in *; destruct (Z.ltb_spec k0 1); destruct (Z.gtb_spec (if k0 <? 1 then 1 else k0) (w - 1));
         try (unfold INT64_MAX); lia.
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  -  
    try rewrite E1 in KM. try rewrite (land_ones_id (if k0 <? 1 then 1 else k0) ltac:(lia)) in KM.
    lstep.
    assert (EK : w + -1 = k)
      by (unfold k, short_fix; destruct (Z.gtb_spec (if k0 <? 1 then 1 else k0) (w - 1)); lia).
    rewrite EK.
    eapply write_copy with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1: exact HP0.
    1-4: unfold INT64_MAX; lia.
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
Qed.

 
Lemma write_tabk_0_10 : forall ra sp gp tp t0 t1 t2 s2 s3 s4 a1 a2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd w P lo idx : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  0 <= idx <= 10 ->
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P -> 2 <= w -> P + w <= INT64_MAX -> w < 2 ^ 31 -> w <= Z.of_nat (length src) ->
  bytes_at psegsUS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  let k := short_fix w (nthz short_tab idx) in
  let s1 := file_copy_in s P (map bv_unsigned src) k in
  evt psegsUS (tramp_sys_write_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s1 then with_size s1 (P + k) else s1) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 w) (Z_to_bv 64 (w + -1))
               a1 a2 (Z_to_bv 64 idx) a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrUS.d_fabsent) (Z_to_bv 64 (AddrUS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_write + 0x2b8))) fc None m (seg_rom psegsUS)).
Proof.
  intros until d. intros HI FIN DS HP0 HW HPW HW31 HWL SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3 k s1.
  unfold s1, k.
  assert (I : idx = 0 \/ idx = 1 \/ idx = 2 \/ idx = 3 \/ idx = 4 \/ idx = 5 \/ idx = 6 \/ idx = 7 \/ idx = 8 \/ idx = 9 \/ idx = 10) by lia.
  destruct I as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]].
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
Qed.

 
Lemma write_tabk_11_21 : forall ra sp gp tp t0 t1 t2 s2 s3 s4 a1 a2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd w P lo idx : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  11 <= idx <= 21 ->
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P -> 2 <= w -> P + w <= INT64_MAX -> w < 2 ^ 31 -> w <= Z.of_nat (length src) ->
  bytes_at psegsUS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  let k := short_fix w (nthz short_tab idx) in
  let s1 := file_copy_in s P (map bv_unsigned src) k in
  evt psegsUS (tramp_sys_write_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s1 then with_size s1 (P + k) else s1) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 w) (Z_to_bv 64 (w + -1))
               a1 a2 (Z_to_bv 64 idx) a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrUS.d_fabsent) (Z_to_bv 64 (AddrUS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_write + 0x2b8))) fc None m (seg_rom psegsUS)).
Proof.
  intros until d. intros HI FIN DS HP0 HW HPW HW31 HWL SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3 k s1.
  unfold s1, k.
  assert (I : idx = 11 \/ idx = 12 \/ idx = 13 \/ idx = 14 \/ idx = 15 \/ idx = 16 \/ idx = 17 \/ idx = 18 \/ idx = 19 \/ idx = 20 \/ idx = 21) by lia.
  destruct I as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]].
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  - lstep. lstep. lstep. lstep. lstep.
    eapply write_at_2cc with (src := src) (fj := fj).
    1: exact FIN.
    1: exact DS.
    1-5: first [exact HP0 | exact HW | exact HPW | exact HW31 | exact HWL].
    1: (unfold nthz; cbn; lia).
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
Qed.

 
Definition idx_core (en : Z) : Z :=
  Z.land
    (Z.shiftr (Z.land (Z.land (Z.land en 255) 255 * 171) 18446744073709551615) 10 +
     Z.land (Z.land (Z.b2z (Z.land en 255 <? 144) + -1) 18446744073709551615) 18446744073709551592)
    18446744073709551615.

Definition idx_core2 (en : Z) : Z :=
  Z.land
    (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 +
     Z.land (Z.land (Z.b2z (Z.land en 255 <? 144) + -1) 18446744073709551615) 18446744073709551592)
    18446744073709551615.

Lemma idx_ok2 : forall en, 0 <= en < 256 -> idx_core2 en = (en / 6) mod 24.
Proof.
  assert (H : forallb (fun x => Z.eqb (idx_core2 (Z.of_nat x)) ((Z.of_nat x / 6) mod 24)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  intros en Hen. rewrite forallb_forall in H. specialize (H (Z.to_nat en) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

Local Ltac fold_idx en EN' :=
  repeat match goal with
  | |- context [Z.land (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + ?Y) 18446744073709551615] =>
      change (Z.land (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + Y) 18446744073709551615)
        with (idx_core2 en);
      rewrite (idx_ok2 en EN')
  | H : context [Z.land (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + ?Y) 18446744073709551615] |- _ =>
      change (Z.land (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + Y) 18446744073709551615)
        with (idx_core2 en) in H;
      rewrite (idx_ok2 en EN') in H
  end.

Lemma lt_pow63_bit : forall y, 0 <= y < 2 ^ 64 -> (y < 2 ^ 63 <-> Z.testbit y 63 = false).
Proof.
  intros y Hy.
  replace (Z.testbit y 63) with (Z.testbit (y / 2 ^ 63) 0) by (rewrite Z.div_pow2_bits by lia; reflexivity).
  rewrite Z.bit0_odd.
  destruct (Z_lt_le_dec y (2 ^ 63)) as [L | L].
  - rewrite Z.div_small by lia. cbn. tauto.
  - assert (D : y / 2 ^ 63 = 1).
    { change (2 ^ 63) with 9223372036854775808 in *. change (2 ^ 64) with 18446744073709551616 in Hy.
      Z.div_mod_to_equations. lia. }
    rewrite D. cbn. split; intro H; [lia | discriminate H].
Qed.

 
Lemma nonblock_sll52 : forall dst,
  (Z.land (Z.shiftl (bv_unsigned (zx32 (Z_to_bv 64 dst))) 52) 18446744073709551615 < 9223372036854775808) <->
  (Z.land dst O_NONBLOCK = 0).
Proof.
  intros dst. unfold zx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change 9223372036854775808 with (2 ^ 63).
  rewrite lt_pow63_bit by (apply Z.mod_pos_bound; lia).
  rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftl_spec by lia. change (63 - 52) with 11.
  rewrite !Z.mod_pow2_bits_low by lia.
  unfold O_NONBLOCK. change 2048 with (2 ^ 11).
  pose proof (land_bit_div dst 11 ltac:(lia)) as LB.
  destruct (Z.testbit dst 11); cbn in LB.
  - apply Z.eqb_neq in LB. split; intro H; [discriminate H | contradiction].
  - apply Z.eqb_eq in LB. split; intro H; [exact LB | reflexivity].
Qed.

Lemma land255_id : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof. intros x Hx. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx. Qed.

Lemma short_count_fix : forall w arg, short_count w arg =
  short_fix w (if arg mod SHORT_N =? 22 then w / 2 else if arg mod SHORT_N =? 23 then w - 1 else nthz short_tab (arg mod SHORT_N)).
Proof. intros. reflexivity. Qed.

 
Lemma write_at_1a8 : forall ra sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s2 s3 s4 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd en lo w w2 P dst : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc) (r e' : Z) (s' : sysS),
  write_go s (bv_unsigned errv) fd (map bv_unsigned src) (bv_unsigned buf =? 0) en d P w = (r, e', s') ->
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> d_status d = dst -> - 2 ^ 31 <= dst < 2 ^ 31 ->
  (en = -1 \/ 0 <= en < 256) ->
  0 <= P -> 1 <= w -> P + w <= INT64_MAX -> w = (if w2 <? MAX_RW_COUNT then w2 else MAX_RW_COUNT) -> 1 <= w2 < 2 ^ 63 ->
  (bv_unsigned buf <> 0 -> bytes_at psegsUS m (bv_unsigned buf) src /\ w <= Z.of_nat (length src)) ->
  (bv_unsigned buf <> 0 ->
     bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  evt psegsUS (tramp_sys_write_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                r e' s')
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 w)
               (zx32 (Z_to_bv 64 dst)) (Z_to_bv 64 en) (Z_to_bv 64 w2) a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrUS.d_fabsent) (Z_to_bv 64 (AddrUS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_write + 0x1a8))) fc None m (seg_rom psegsUS)).
Proof.
  intros until s'. intros MODEL FIN DS DST DR EN HP0 HW1 HPW HWE HW2 SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3.
  unfold write_go in MODEL.
  pose proof (conj SC I) as SCK.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3, SEPS.
  assert (HWM : w <= 2147479552) by (rewrite HWE; unfold MAX_RW_COUNT; destruct (Z.ltb_spec w2 2147479552); lia).
  unfold INT64_MAX in HPW.
  lstep. if_cases K11; zify_cond K11.
  {  
    replace (bv_unsigned buf =? 0) with true in MODEL by (symmetry; apply Z.eqb_eq; exact K11). cbv iota in MODEL.
    injection MODEL as <- <- <-.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3. }
  replace (bv_unsigned buf =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact K11). cbv iota in MODEL.
  destruct (SRC K11) as [SRC' WL]. specialize (SEPS K11). clear SRC.
  unfold entry_class, entry_arg in MODEL. change (nclass K_WRITE) with 6 in MODEL.
  lstep. if_cases K12; zify_cond K12.
  {  
    apply (proj1 (land_en_neg' en EN)) in K12.
    replace (en <? 0) with true in MODEL by (symmetry; apply Z.ltb_lt; exact K12). cbv iota in MODEL.
    change (0 =? 1) with false in MODEL. change (0 =? 2) with false in MODEL. change (0 =? 3) with false in MODEL.
    change (0 =? 4) with false in MODEL. change (0 =? 5) with false in MODEL. cbn [andb] in MODEL. cbv iota in MODEL.
    injection MODEL as <- <- <-.
    eapply write_copy with (src := src) (fj := fj).
    all: first [exact FIN | exact DS | exact SRC' | exact SEPS | exact SC | exact ERR | exact ST | exact LO | exact FR
               | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | (unfold INT64_MAX; lia)]. }
  assert (EN' : 0 <= en < 256)
    by (destruct EN as [E1 | E1]; [subst en; exfalso; vm_compute in K12; discriminate K12 | exact E1]).
  replace (en <? 0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia). cbv iota in MODEL.
  pose proof (Z.mod_pos_bound en 6 ltac:(lia)) as M6.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_cases KD; zify_cond KD.
  {  
    fold_cls6 en EN'.
    assert (C0 : en mod 6 = 0).
    { destruct (Z.eq_dec (en mod 6) 0) as [E0 | E0]; [exact E0 |].
      rewrite (land_ones_id (en mod 6 + -1) ltac:(lia)) in KD. lia. }
    rewrite C0 in MODEL.
    change (0 =? 1) with false in MODEL. change (0 =? 2) with false in MODEL. change (0 =? 3) with false in MODEL.
    change (0 =? 4) with false in MODEL. change (0 =? 5) with false in MODEL. cbn [andb] in MODEL. cbv iota in MODEL.
    injection MODEL as <- <- <-.
    eapply write_copy with (src := src) (fj := fj).
    all: first [exact FIN | exact DS | exact SRC' | exact SEPS | exact SC | exact ERR | exact ST | exact LO | exact FR
               | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | (unfold INT64_MAX; lia)]. }
  fold_cls6 en EN'.
  assert (C : en mod 6 = 1 \/ en mod 6 = 2 \/ en mod 6 = 3 \/ en mod 6 = 4 \/ en mod 6 = 5).
  { destruct (Z.eq_dec (en mod 6) 0) as [E0 | E0].
    - exfalso. rewrite E0 in KD. vm_compute in KD. apply KD. reflexivity.
    - rewrite (land_ones_id (en mod 6 + -1) ltac:(lia)) in KD. lia. }
  destruct C as [C | [C | [C | [C | C]]]]; rewrite C; rewrite C in MODEL.
  -  
    change (1 =? 1) with true in MODEL. cbv iota in MODEL.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    lstep. lstep. if_cases KS1; zify_cond KS1.
    +  
      try rewrite (land_ones_id w2 ltac:(lia)) in KS1.
      assert (W1 : w = 1) by (clear - HWE KS1 HW2; rewrite HWE; unfold MAX_RW_COUNT; destruct (Z.ltb_spec w2 2147479552); lia).
      replace (w >=? 2) with false in MODEL by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia). cbv iota in MODEL.
      injection MODEL as <- <- <-.
      lstep. lstep.
      clear HWE. subst w.
      eapply write_copy with (src := src) (fj := fj).
      all: first [exact FIN | exact DS | exact SRC' | exact SEPS | exact SC | exact ERR | exact ST | exact LO | exact FR
                 | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | (unfold INT64_MAX; lia)].
    + try rewrite (land_ones_id w2 ltac:(lia)) in KS1.
      assert (W2 : 2 <= w) by (clear - HWE KS1 HW2; rewrite HWE; unfold MAX_RW_COUNT; destruct (Z.ltb_spec w2 2147479552); lia).
      replace (w >=? 2) with true in MODEL by (symmetry; rewrite Z.geb_leb; apply Z.leb_le; lia). cbv iota in MODEL.
      rewrite short_count_fix in MODEL. change SHORT_N with 24 in MODEL.
      pose proof (Z.mod_pos_bound (en / 6) 24 ltac:(lia)) as M24.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_cases KI; zify_cond KI.
      *  
        fold_idx en EN'.
        rewrite KI in MODEL. change (23 =? 22) with false in MODEL. change (23 =? 23) with true in MODEL.
        cbv iota in MODEL. injection MODEL as <- <- <-.
        lstep. lstep.
        eapply write_at_2cc with (src := src) (fj := fj).
        all: first [exact FIN | exact DS | exact SRC' | exact SEPS | exact SC | exact ERR | exact ST | exact LO | exact FR
                   | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | (unfold INT64_MAX; lia)].
      * fold_idx en EN'.
        lstep. lstep. lstep. if_cases KJ; zify_cond KJ.
        --  
           try fold_idx en EN'.
           try rewrite (land255_id ((en / 6) mod 24) ltac:(clear - M24; lia)) in KJ.
           replace ((en / 6) mod 24 =? 22) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KJ).
           replace ((en / 6) mod 24 =? 23) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KI).
           cbv iota in MODEL. injection MODEL as <- <- <-.
           match goal with |- context [Z_to_bv 64 (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + ?Y)] =>
             rewrite <- (Z_to_bv_land_ones (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + Y))
           end.
           fold_idx en EN'.
           destruct (Z_le_gt_dec ((en / 6) mod 24) 10) as [L10 | L10].
           ++ eapply write_tabk_0_10 with (src := src) (fj := fj).
              all: first [exact FIN | exact DS | exact SRC' | exact SEPS | exact SC | exact ERR | exact ST | exact LO
                         | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | (unfold INT64_MAX; lia)].
           ++ eapply write_tabk_11_21 with (src := src) (fj := fj).
              all: first [exact FIN | exact DS | exact SRC' | exact SEPS | exact SC | exact ERR | exact ST | exact LO
                         | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | (unfold INT64_MAX; lia)].
        --  
           try fold_idx en EN'.
           try rewrite (land255_id ((en / 6) mod 24) ltac:(clear - M24; lia)) in KJ.
           rewrite KJ in MODEL. change (22 =? 22) with true in MODEL. cbv iota in MODEL.
           injection MODEL as <- <- <-.
           lstep. lstep.
           rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
           eapply write_at_2cc with (src := src) (fj := fj).
           all: first [exact FIN | exact DS | exact SRC' | exact SEPS | exact SC | exact ERR | exact ST | exact LO | exact FR
                      | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | (unfold INT64_MAX; lia)].
  -  
    change (2 =? 1) with false in MODEL. change (2 =? 2) with true in MODEL. cbv iota in MODEL.
    injection MODEL as <- <- <-.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
  -  
    change (3 =? 1) with false in MODEL. change (3 =? 2) with false in MODEL. change (3 =? 3) with true in MODEL.
    cbv iota in MODEL. injection MODEL as <- <- <-.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
  -  
    change (4 =? 1) with false in MODEL. change (4 =? 2) with false in MODEL. change (4 =? 3) with false in MODEL.
    change (4 =? 4) with true in MODEL. cbv iota in MODEL. injection MODEL as <- <- <-.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
  -  
    change (5 =? 1) with false in MODEL. change (5 =? 2) with false in MODEL. change (5 =? 3) with false in MODEL.
    change (5 =? 4) with false in MODEL. change (5 =? 5) with true in MODEL. cbv iota in MODEL.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    lstep. lstep. if_cases KNB; zify_cond KNB.
    +  
      apply (proj1 (nonblock_sll52 dst)) in KNB.
      unfold nonblock in MODEL. rewrite DST in MODEL.
      replace (Z.land dst O_NONBLOCK =? 0) with true in MODEL by (symmetry; apply Z.eqb_eq; exact KNB).
      cbn [andb negb] in MODEL. cbv iota in MODEL. injection MODEL as <- <- <-.
      eapply write_copy with (src := src) (fj := fj).
      all: first [exact FIN | exact DS | exact SRC' | exact SEPS | exact SC | exact ERR | exact ST | exact LO | exact FR
                 | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | (unfold INT64_MAX; lia)].
    +  
      assert (NB : Z.land dst O_NONBLOCK <> 0) by (intro E; apply (proj2 (nonblock_sll52 dst)) in E; lia).
      unfold nonblock in MODEL. rewrite DST in MODEL.
      replace (Z.land dst O_NONBLOCK =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact NB).
      cbn [andb negb] in MODEL. cbv iota in MODEL. injection MODEL as <- <- <-.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

Lemma m64_land : forall x, m64 x = Z.land x 18446744073709551615.
Proof. intros x. unfold m64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma zx32_land1024 : forall dst,
  (Z.land (bv_unsigned (zx32 (Z_to_bv 64 dst))) 1024 = 0) <-> (Z.land dst O_APPEND = 0).
Proof.
  intros dst. unfold zx32, O_APPEND. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). change 1024 with (2 ^ 10).
  rewrite <- !(Z.eqb_eq _ 0). rewrite !land_bit_div by lia. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

 
Lemma write_w_min : forall n P, 0 <= P <= INT64_MAX -> 0 < n ->
  write_w n P = (let w2 := if n <? INT64_MAX - P then n else INT64_MAX - P in
                 if w2 <? MAX_RW_COUNT then w2 else MAX_RW_COUNT).
Proof.
  intros n P HP HN. unfold write_w. cbv zeta.
  assert (EL : forall a b, (if a <? b then a else b) = Z.min a b).
  { intros a b. destruct (Z.ltb_spec a b); lia. }
  assert (EG : forall a b, (if a >? b then b else a) = Z.min a b).
  { intros a b. rewrite Z.gtb_ltb. destruct (Z.ltb_spec b a); lia. }
  rewrite !EL, EG. clear EL EG. lia.
Qed.
