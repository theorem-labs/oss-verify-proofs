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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU TrampSysStmt3SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP ReadKitP F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import WriteKitA ReadKitA ReadGoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteCaseP ReadGoP ReadCaseP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section RtA.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Local Notation wk_ctx := (WriteKitA.wk_ctx RNG).
Local Notation wk_win := (WriteKitA.wk_win RNG).
Local Notation read_rest_A := (ReadKitA.read_rest_A RNG).
Local Notation read_at_118A := (ReadGoA.read_at_118A RNG RIMG).

 
Local Ltac wk_shz_close m MU CTX :=
  let ICP := fresh "ICP" in let SZF := fresh "SZF" in let S47E := fresh "S47E" in let AME := fresh "AME" in
  let HMLu := fresh "HMLu" in
  pose proof CTX as (ICP & SZF & S47E & _ & AME); pose proof ICP as (_ & _ & _ & HMLu & _);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HMLu; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AME;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZF |- *;
  lazymatch type of MU with munch ?W m ?m1 =>
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W m m1 _ _ _ _ _ _ SZF MU);
    [ lia | lia | lia
    | let x := fresh "x" in let Hx := fresh "Hx" in
      intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
      repeat split; try exact I; lia ]
  end.

 
Local Ltac rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEP4 CTX :=
  release_frame FR ST (bv_unsigned sp);
  try (replace (bv_unsigned sp - 48 + 48) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp));
  apply evtF_done; unfold tramp_sys_read_postA;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |];
  unfold whid in SEP1, SEP2, SEP3, SEP4, BUFK;
  split;
  [ apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
    let Ha := fresh "Ha" in
    intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
  | split; [exact ERR |]; split; [
    let HB := fresh "HB" in let S1 := fresh "S1" in let S2 := fresh "S2" in let S3 := fresh "S3" in
    intro HB; cbn [length map skipn]; rewrite Nat.sub_0_r; apply buf_nil_splitA;
    destruct (SEP4 HB) as (S1 & S2 & S3);
    refine (rw_cells_magree psegsAUS _ m _ _ _ (magree_of_munch psegsAUS _ m _ MU2 WM) (proj1 BUFK HB) _);
    let a := fresh "a" in let Ha := fresh "Ha" in
    intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct S2, S3; lia
    | wk_shz_close m MU2 CTX ] ].

 
Lemma read_rest_badA : read_rest_A (fun s fd _ _ _ => ~ ropen s fd).
Proof.
  unfold ReadKitA.read_rest_A. intros until junk. intros XP SC ERR ST LO FR -> FD -> EN -> NR BUF MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RTAC RSTK RERR.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  pose proof (conj BUF I) as BUFK. clear BUF.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  assert (MB : read_body s (bv_unsigned errv) fd n (bv_unsigned buf =? 0) en = (-1, EBADF, [], s)).
  { unfold read_body, desc_of, FD_BASE, NFD. destruct ((fd <? 3) || (fd >=? 3 + 64)) eqn:E1; [reflexivity |].
    destruct (d_used (fd_slot s (fd - 3)) =? 0) eqn:E2; [reflexivity |].
    replace (d_acc (fd_slot s (fd - 3)) =? O_WRONLY) with true; [reflexivity |].
    symmetry. apply Z.eqb_eq. unfold O_WRONLY.
    destruct (Z.eq_dec (d_acc (fd_slot s (fd - 3))) 1) as [A | A]; [exact A |]. exfalso. apply XP.
    apply Bool.orb_false_iff in E1. destruct E1 as [E1a E1b]. apply Z.ltb_ge in E1a. rewrite Z.geb_leb in E1b.
    apply Z.leb_gt in E1b. apply Z.eqb_neq in E2. unfold ropen. lia. }
  rewrite MB. cbv iota.
  pose proof (munch_refl [(bv_unsigned sp - READ_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (bv_unsigned buf, bv_unsigned buf + read_dst_len n); (errno_addr tp, errno_addr tp + 4);
                          stk_shadow_ivlA sp READ_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, READ_DEPTH_A, READ_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  whide EN. whide SEP1. whide SEP2. whide SEP3. whide SEP4. whide BUFK.
  assert (FR3 : (3 <= fd < 67) \/ ~ (3 <= fd < 67)) by lia.
  destruct FR3 as [FIN | FOUT].
  2: { lstep. lstep. lstep. if_cases K; zify_cond K.
       2: { exfalso. apply FOUT. first [exact (proj1 (fd_range_test fd FD) K) | exact (proj1 (fd_range_test' fd FD) K)]. }
       unfold whid in SEP1, SEP3.
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEP4 CTX. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj CA (conj CSZ (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS))))))))) as KEEP.
  clear CA CSZ CL CP CC CPRE CPOST CT CBY CS.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  unfold ropen in XP. rewrite <- DS in XP. cbn [d_used d_acc] in XP.
  lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  lstep. lstep. if_cases K2; zify_cond K2.
  -  
    unfold whid in SEP1, SEP3.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEP4 CTX.
  - lstep. lstep. lstep. if_cases K3; zify_cond K3.
    + exfalso. apply XP. split; [exact FIN |].
      split; intro E; subst; [apply K2 | apply K3]; reflexivity.
    +  
      unfold whid in SEP1, SEP3.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEP4 CTX.
Qed.

 
Lemma read_rest_efault_nA : read_rest_A (fun s fd n _ _ => ropen s fd /\ n > SSIZE_MAX).
Proof.
  unfold ReadKitA.read_rest_A. intros until junk. intros XP SC ERR ST LO FR -> FD -> EN -> NR BUF MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RTAC RSTK RERR.
  destruct XP as [XO XQ]. destruct XO as (FIN & XU & XA).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  pose proof (conj BUF I) as BUFK. clear BUF.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  pose proof (munch_refl [(bv_unsigned sp - READ_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (bv_unsigned buf, bv_unsigned buf + read_dst_len n); (errno_addr tp, errno_addr tp + 4);
                          stk_shadow_ivlA sp READ_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, READ_DEPTH_A, READ_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj CA (conj CSZ (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS))))))))) as KEEP.
  clear CA CSZ CL CP CC CPRE CPOST CT CBY CS.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  try rewrite <- DS in XU. try rewrite <- DS in XA. cbn [d_used d_acc] in XU, XA.
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact XU). reflexivity. }
  unfold read_body. rewrite DS2. cbv beta iota. cbn [d_used d_acc d_status d_cloexec d_off].
  replace (da =? O_WRONLY) with false by (symmetry; apply Z.eqb_neq; unfold O_WRONLY; exact XA). cbv iota.
  replace (n >? SSIZE_MAX) with true by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_lt; lia). cbv iota.
  whide XU. whide XA. whide EN. whide SEP1. whide SEP2. whide SEP3. whide SEP4. whide BUFK.
  lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. unfold whid in XU. apply XU. apply (sx32_zero du ltac:(lia) K2). }
  clear K K2.
  lstep. lstep. lstep. if_cases K3; zify_cond K3.
  2: { exfalso. unfold whid in XA. apply XA. apply (sx32_one da ltac:(lia) K3). }
  clear K3.
  lstep. if_cases K4; zify_cond K4.
  2: { exfalso. unfold SSIZE_MAX in XQ. lia. }
  unfold whid in SEP1, SEP3.
  try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
  try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
  try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
  rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEP4 CTX.
Qed.

 
Lemma read_rest_einvalA : read_rest_A (fun s fd n _ _ => ropen s fd /\
  (n <= SSIZE_MAX /\ rw_overflows (d_off (fd_slot s (fd - 3))) n = true)).
Proof.
  unfold ReadKitA.read_rest_A. intros until junk. intros XP SC ERR ST LO FR -> FD -> EN -> NR BUF MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RTAC RSTK RERR.
  destruct XP as [XO XQ]. destruct XO as (FIN & XU & XA).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  pose proof (conj BUF I) as BUFK. clear BUF.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  pose proof (munch_refl [(bv_unsigned sp - READ_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (bv_unsigned buf, bv_unsigned buf + read_dst_len n); (errno_addr tp, errno_addr tp + 4);
                          stk_shadow_ivlA sp READ_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, READ_DEPTH_A, READ_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj CA (conj CSZ (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS))))))))) as KEEP.
  clear CA CSZ CL CP CC CPRE CPOST CT CBY CS.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  try rewrite <- DS in XU. try rewrite <- DS in XA. cbn [d_used d_acc] in XU, XA.
  try rewrite <- DS in XQ. cbn [d_off] in XQ. destruct XQ as [XQ1 XQ2].
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact XU). reflexivity. }
  unfold read_body. rewrite DS2. cbv beta iota. cbn [d_used d_acc d_status d_cloexec d_off].
  replace (da =? O_WRONLY) with false by (symmetry; apply Z.eqb_neq; unfold O_WRONLY; exact XA). cbv iota.
  replace (n >? SSIZE_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia). cbv iota.
  rewrite XQ2. cbv iota.
  whide XU. whide XA. whide EN. whide SEP1. whide SEP2. whide SEP3. whide SEP4. whide BUFK.
  lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. unfold whid in XU. apply XU. apply (sx32_zero du ltac:(lia) K2). }
  clear K K2.
  lstep. lstep. lstep. if_cases K3; zify_cond K3.
  2: { exfalso. unfold whid in XA. apply XA. apply (sx32_one da ltac:(lia) K3). }
  clear K3.
  lstep. if_cases K4; zify_cond K4.
  1: { exfalso. unfold SSIZE_MAX in XQ1. lia. }
  lstep. lstep. lstep. if_cases K5; zify_cond K5.
  2: { exfalso. rewrite rw_ov_land in XQ2. apply Z.leb_le in XQ2. lia. }
  unfold whid in SEP1, SEP3.
  try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
  try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
  try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
  rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEP4 CTX.
Qed.

 
Lemma read_rest_goA : read_rest_A (fun s fd n _ _ => ropen s fd /\
  (n <= SSIZE_MAX /\ rw_overflows (d_off (fd_slot s (fd - 3))) n = false)).
Proof.
  unfold ReadKitA.read_rest_A. intros until junk. intros XP SC ERR ST LO FR -> FD -> EN -> NR BUF MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RTAC RSTK RERR.
  destruct XP as [XO XQ]. destruct XO as (FIN & XU & XA).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  pose proof WF as WF0. destruct WF0 as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 8)) in CSZ by reflexivity end.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  try rewrite <- DS in XU. try rewrite <- DS in XA. cbn [d_used d_acc] in XU, XA.
  try rewrite <- DS in XQ. cbn [d_off] in XQ. destruct XQ as [XQ1 XQ2].
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact XU). reflexivity. }
  rewrite (read_body_go s _ fd n _ en _ DS2 ltac:(cbn [d_acc]; unfold O_WRONLY; exact XA) XQ1 XQ2).
  rewrite read_m_m2. cbn [d_off].
  destruct (read_go s (bv_unsigned errv) fd (bv_unsigned buf =? 0) en
              {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}
              (if m2model (s_size s) doff n >? MAX_RW_COUNT then MAX_RW_COUNT else m2model (s_size s) doff n))
    as [[[r e'] bs] s'] eqn:MODEL.
  pose proof (m2model_range (s_size s) doff n SZ ltac:(lia)) as MR.
  assert (HDK : forall k, 0 <= k <= n -> (1 <= k -> 0 <= doff) -> doff + k < 2 ^ 63).
  { intros k Hk Hp. destruct (Z_lt_le_dec doff 0) as [DN | DP]; [lia |].
    pose proof (rw_ov_sum doff n ltac:(lia) ltac:(unfold SSIZE_MAX in XQ1; lia) XQ2). lia. }
  assert (HPOS : forall k, k <= m2model (s_size s) doff n -> (1 <= k -> 0 <= doff)).
  { intros k Hk H1. destruct (Z_lt_le_dec doff 0) as [DN | DP]; [| exact DP].
    rewrite (m2model_neg (s_size s) doff n DN ltac:(lia)) in Hk. lia. }
  assert (HL : read_dst_len n = zmin n MAX_RW_COUNT)
    by (unfold read_dst_len; replace (n >? SSIZE_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia);
        reflexivity).
  assert (HLM : read_dst_len n <= MAX_RW_COUNT)
    by (rewrite HL; unfold zmin; destruct (Z.ltb_spec n MAX_RW_COUNT); lia).
  whide XU. whide XA. whide EN. whide SEP1. whide SEP2. whide SEP3. whide SEP4. whide BUF.
  lstep. lstep. lstep. if_cases K; zify_cond K.
  1: { exfalso. apply (proj2 (fd_range_test' fd FD)) in FIN. apply (proj1 (Z.le_ngt _ _) FIN). exact K. }
  lstep. lstep. lstep. lstep. lstep.
  rewrite (slot_off_eq fd FIN).
  lstep. lstep. if_cases K2; zify_cond K2.
  1: { exfalso. unfold whid in XU. apply XU. apply (sx32_zero du ltac:(lia) K2). }
  clear K K2.
  lstep. lstep. lstep. if_cases K3; zify_cond K3.
  2: { exfalso. unfold whid in XA. apply XA. apply (sx32_one da ltac:(lia) K3). }
  clear K3.
  lstep. if_cases K4; zify_cond K4.
  1: { exfalso. unfold SSIZE_MAX in XQ1. lia. }
  lstep. lstep. lstep. if_cases K5; zify_cond K5.
  1: { exfalso. rewrite rw_ov_land in XQ2. apply Z.leb_gt in XQ2. lia. }
  clear K4 K5.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_cases K6; zify_cond K6.
  2: lstep.
  all: lstep; lstep; lstep; lstep; lstep.
  all: if_cases K7; zify_cond K7.
  all: try (fold (sgn_mask doff) in *).
  all: try (fold (mval_c (s_size s) doff) in *).
  all: first [rewrite (cnt1 (s_size s) doff n SZ ltac:(lia) ltac:(unfold SSIZE_MAX in XQ1; lia) K6) in *
             | rewrite (cnt2 (s_size s) doff n SZ ltac:(lia) ltac:(unfold SSIZE_MAX in XQ1; lia) K6) in *].
   
  1, 3: replace (m2model (s_size s) doff n >? MAX_RW_COUNT) with false in MODEL
          by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold MAX_RW_COUNT; lia);
        cbv iota in MODEL;
        eapply read_at_118A with (m2 := m2model (s_size s) doff n) (mm := m2model (s_size s) doff n)
          (d := {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}); [exact MODEL | ..];
        cbn [d_used d_acc d_status d_cloexec d_off];
        first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact (eq_sym DS) | reflexivity | exact EN | exact BUF | exact (proj1 SCK) | exact ERR
              | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3
              | (intro HB'; exact (SEP4 HB'))
              | (apply HPOS; lia) | (apply HDK; [lia | apply HPOS; lia])
              | (replace (m2model (s_size s) doff n <? MAX_RW_COUNT) with true
                   by (symmetry; apply Z.ltb_lt; unfold MAX_RW_COUNT; lia); reflexivity)
              | (rewrite HL; unfold zmin; destruct (Z.ltb_spec n MAX_RW_COUNT); unfold MAX_RW_COUNT in *; lia)
              | (unfold SSIZE_MAX in XQ1; lia) | lia].
  all: lstep.
  all: replace (if m2model (s_size s) doff n >? MAX_RW_COUNT then MAX_RW_COUNT else m2model (s_size s) doff n)
         with MAX_RW_COUNT in MODEL by (destruct (Z.gtb_spec (m2model (s_size s) doff n) MAX_RW_COUNT); unfold MAX_RW_COUNT in *; lia).
  all: eapply read_at_118A with (m2 := m2model (s_size s) doff n) (mm := MAX_RW_COUNT)
         (d := {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}); [exact MODEL | ..].
  all: cbn [d_used d_acc d_status d_cloexec d_off].
  all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact (eq_sym DS) | reflexivity | exact EN | exact BUF | exact (proj1 SCK) | exact ERR
             | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3
             | (intro HB'; exact (SEP4 HB'))
             | (apply HPOS; unfold MAX_RW_COUNT; lia) | (apply HDK; [unfold MAX_RW_COUNT; lia | apply HPOS; unfold MAX_RW_COUNT; lia])
             | (replace (m2model (s_size s) doff n <? MAX_RW_COUNT) with false
                  by (symmetry; apply Z.ltb_ge; unfold MAX_RW_COUNT; lia); reflexivity)
             | (rewrite HL; unfold zmin; destruct (Z.ltb_spec n MAX_RW_COUNT); unfold MAX_RW_COUNT in *; lia)
             | (unfold SSIZE_MAX in XQ1; lia) | (unfold MAX_RW_COUNT; lia) | lia].
Qed.

End RtA.
