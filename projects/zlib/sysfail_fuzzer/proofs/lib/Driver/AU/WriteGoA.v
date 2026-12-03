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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import WriteKitA WriteCaseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteCaseP WriteGoP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WgA.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Local Notation wk_ctx := (WriteKitA.wk_ctx RNG).
Local Notation wk_win := (WriteKitA.wk_win RNG).
Local Notation write_rest_A := (WriteKitA.write_rest_A RNG).
Local Notation write_at_1a8A := (WriteCaseA.write_at_1a8A RNG RIMG).
Local Notation write_rest_badA := (WriteCaseA.write_rest_badA RNG RIMG).
Local Notation write_rest_efault_nA := (WriteCaseA.write_rest_efault_nA RNG RIMG).
Local Notation write_rest_einvalA := (WriteCaseA.write_rest_einvalA RNG RIMG).
Local Notation write_rest_zeroA := (WriteCaseA.write_rest_zeroA RNG RIMG).

 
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



Local Ltac wb_close SRC BAS XQ1 :=
  let HB := fresh "HB" in let S2 := fresh "S2" in let Z0 := fresh "Z0" in let W := fresh "W" in let X := fresh "X" in
  intro HB; destruct (SRC HB) as [_ S2]; rewrite S2, Z2Nat.id by (apply wsl_nonneg; lia);
  destruct (BAS HB) as [Z0 | W]; [| exact W];
  exfalso; pose proof (src_len_ok _ 1 XQ1 ltac:(lia) ltac:(unfold MAX_RW_COUNT; lia)) as X;
  rewrite Z2Nat.id in X by (apply wsl_nonneg; lia); lia.

Local Ltac sepkb_close SRC SEP4 :=
  let HB := fresh "HB" in let S2 := fresh "S2" in
  intro HB; destruct (SRC HB) as [_ S2]; rewrite S2, Z2Nat.id by (apply wsl_nonneg; lia);
  exact (proj1 (proj2 (SEP4 HB))).

 
Local Ltac werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 CTX :=
  release_frame FR ST (bv_unsigned sp);
  try (replace (bv_unsigned sp - 80 + 80) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp));
  apply evtF_done; unfold tramp_sys_write_postA;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split; [| split; [exact ERR | wk_shz_close m MU2 CTX]];
  apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.

 
Local Ltac hwe_close := unfold MAX_RW_COUNT;
  match goal with |- _ = (if ?a <? ?b then _ else _) => destruct (Z.ltb_spec a b) end;
  first [reflexivity | (unfold INT64_MAX; lia)].

Local Ltac src_close SRC XQ1 :=
  let HB := fresh "HB" in let S1 := fresh "S1" in let S2 := fresh "S2" in
  intro HB; destruct (SRC HB) as [S1 S2]; split; [exact S1 |];
  rewrite S2; apply src_len_ok; [exact XQ1 | (unfold INT64_MAX in *; lia) | (unfold MAX_RW_COUNT; lia)].

Local Ltac seps_close SRC SEP4 :=
  let HB := fresh "HB" in let S2 := fresh "S2" in
  intro HB; destruct (SRC HB) as [_ S2]; rewrite S2, Z2Nat.id by (apply wsl_nonneg; lia); exact (proj1 (SEP4 HB)).

Local Ltac go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 CTX BAS RSTK RERR :=
  eapply write_at_1a8A;
  [ exact MODEL | exact FIN | exact (eq_sym DS) | reflexivity | lia | exact EN | lia | (unfold INT64_MAX, SSIZE_MAX in *; lia)
  | (unfold INT64_MAX, SSIZE_MAX in *; lia) | hwe_close | (unfold INT64_MAX, SSIZE_MAX in *; lia) | src_close SRC XQ1
  | seps_close SRC SEP4
  | exact (proj1 SCK) | exact ERR | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3
  | exact CTX | wb_close SRC BAS XQ1 | sepkb_close SRC SEP4 | exact RSTK | exact RERR ].

 
Lemma write_rest_go_noappA : write_rest_A (fun s fd n _ _ => wopen s fd /\
  (0 < n <= SSIZE_MAX /\ rw_overflows (d_off (fd_slot s (fd - 3))) n = false /\
   Z.land (d_status (fd_slot s (fd - 3))) O_APPEND = 0)).
Proof.
  unfold WriteKitA.write_rest_A. intros until fj. intros XP SC ERR ST LO FR -> FD -> EN -> NR SRC MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RSTK RERR.
  destruct XP as [XO XQ]. destruct XO as (FIN & XU & XA).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  pose proof (munch_refl [(bv_unsigned sp - WRITE_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4); stk_shadow_ivlA sp WRITE_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, WRITE_DEPTH_A, WRITE_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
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
  try rewrite <- DS in XQ. cbn [d_off d_status] in XQ.
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact XU). reflexivity. }
  assert (XA' : d_acc {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |} <> O_RDONLY)
    by (cbn [d_acc]; unfold O_RDONLY; exact XA).
  destruct XQ as (XQ1 & XQ2 & XQ3).
  whide XU. whide XA. whide XA'. whide XQ3. whide EN. whide SEP1. whide SEP2. whide SEP3. whide SEP4. whide SRC.
  destruct (write_body s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned buf =? 0) en) as [[r e'] s'] eqn:MODEL.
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
  1: { exfalso. rewrite rw_ov_land in XQ2. apply Z.leb_gt in XQ2. lia. }
  lstep. if_cases K6; zify_cond K6.
  1: { exfalso. lia. }
  clear K4 K5 K6.
  lstep. lstep. lstep. lstep. lstep. if_cases K7; zify_cond K7.
  2: { exfalso. apply K7. apply (proj2 (zx32_land1024 dst)). exact XQ3. }
  clear K7.
  lstep. lstep. lstep. lstep. if_cases K8; zify_cond K8.
  2: {  
       rewrite <- m64_land in K8.
       rewrite (write_body_efbig s _ fd _ n _ en _ DS2 XA' XQ1 XQ2
                  ltac:(rewrite write_pos_noapp by exact XQ3; cbn [d_off]; unfold INT64_MAX; lia)) in MODEL.
       injection MODEL as <- <- <-.
       unfold whid in SEP1, SEP2, SEP3.
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 CTX. }
  assert (D0 : 0 <= doff).
  { apply off_nonneg; [lia |]. pose proof (m64_land doff) as E. unfold m64 in E. rewrite E. exact K8. }
  rewrite (land_ones_id doff) in K8 by lia.
  assert (HPOS : write_pos s {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |} = doff)
    by (rewrite write_pos_noapp by exact XQ3; cbn [d_off]; apply m64_id; lia).
  rewrite (write_body_go s _ fd _ n _ en _ DS2 XA' XQ1 XQ2 ltac:(rewrite HPOS; unfold INT64_MAX; lia)) in MODEL.
  rewrite HPOS in MODEL.
  rewrite (write_w_min n doff ltac:(unfold INT64_MAX; lia) ltac:(lia)) in MODEL. cbv zeta in MODEL.
  lstep. lstep. if_cases K9; zify_cond K9.
  -  
    try rewrite (land_ones_id doff) in K9 by lia. rewrite (lxor_max63 doff) in K9 by lia.
    replace (n <? INT64_MAX - doff) with true in MODEL by (symmetry; apply Z.ltb_lt; unfold INT64_MAX; lia).
    cbv iota in MODEL.
    lstep. lstep. lstep. if_cases K10; zify_cond K10.
    + replace (n <? MAX_RW_COUNT) with true in MODEL by (symmetry; apply Z.ltb_lt; unfold MAX_RW_COUNT; lia).
      cbv iota in MODEL.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 CTX BAS RSTK RERR.
    + replace (n <? MAX_RW_COUNT) with false in MODEL by (symmetry; apply Z.ltb_ge; unfold MAX_RW_COUNT; lia).
      cbv iota in MODEL.
      lstep.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 CTX BAS RSTK RERR.
  -  
    try rewrite (land_ones_id doff) in K9 by lia. rewrite (lxor_max63 doff) in K9 by lia.
    replace (n <? INT64_MAX - doff) with false in MODEL by (symmetry; apply Z.ltb_ge; unfold INT64_MAX; lia).
    cbv iota in MODEL.
    lstep.
    try rewrite (land_ones_id doff) by lia. rewrite (lxor_max63 doff) by lia.
    lstep. lstep. lstep. if_cases K10; zify_cond K10.
    all: try rewrite (land_ones_id (9223372036854775807 - doff)) in K10 by lia.
    + replace (INT64_MAX - doff <? MAX_RW_COUNT) with true in MODEL
        by (symmetry; apply Z.ltb_lt; unfold MAX_RW_COUNT, INT64_MAX; lia).
      cbv iota in MODEL.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 CTX BAS RSTK RERR.
    + replace (INT64_MAX - doff <? MAX_RW_COUNT) with false in MODEL
        by (symmetry; apply Z.ltb_ge; unfold MAX_RW_COUNT, INT64_MAX; lia).
      cbv iota in MODEL.
      lstep.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 CTX BAS RSTK RERR.
Qed.

 
Lemma write_rest_go_appA : write_rest_A (fun s fd n _ _ => wopen s fd /\
  (0 < n <= SSIZE_MAX /\ rw_overflows (d_off (fd_slot s (fd - 3))) n = false /\
   Z.land (d_status (fd_slot s (fd - 3))) O_APPEND <> 0)).
Proof.
  unfold WriteKitA.write_rest_A. intros until fj. intros XP SC ERR ST LO FR -> FD -> EN -> NR SRC MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RSTK RERR.
  destruct XP as [XO XQ]. destruct XO as (FIN & XU & XA).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  pose proof WF as WF'. destruct WF' as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  pose proof (munch_refl [(bv_unsigned sp - WRITE_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4); stk_shadow_ivlA sp WRITE_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, WRITE_DEPTH_A, WRITE_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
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
  try rewrite <- DS in XQ. cbn [d_off d_status] in XQ.
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact XU). reflexivity. }
  assert (XA' : d_acc {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |} <> O_RDONLY)
    by (cbn [d_acc]; unfold O_RDONLY; exact XA).
  destruct XQ as (XQ1 & XQ2 & XQ3).
  whide XU. whide XA. whide XA'. whide XQ3. whide EN. whide SEP1. whide SEP2. whide SEP3. whide SEP4. whide SRC.
  destruct (write_body s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned buf =? 0) en) as [[r e'] s'] eqn:MODEL.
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
  1: { exfalso. rewrite rw_ov_land in XQ2. apply Z.leb_gt in XQ2. lia. }
  lstep. if_cases K6; zify_cond K6.
  1: { exfalso. lia. }
  clear K4 K5 K6.
  lstep. lstep. lstep. lstep. lstep. if_cases K7; zify_cond K7.
  1: { exfalso. unfold whid in XQ3. apply XQ3. apply (proj1 (zx32_land1024 dst)). exact K7. }
  clear K7.
  lstep. lstep. lstep. lstep. lstep. if_cases K8; zify_cond K8.
  all: try rewrite (land_ones_id (s_size s)) in K8 by lia.
  2: {  
       rewrite (write_body_efbig s _ fd _ n _ en _ DS2 XA' XQ1 XQ2
                  ltac:(rewrite write_pos_app by exact XQ3; unfold INT64_MAX; lia)) in MODEL.
       injection MODEL as <- <- <-.
       unfold whid in SEP1, SEP2, SEP3.
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
       werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 CTX. }
  assert (HPOS : write_pos s {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |} = s_size s)
    by (rewrite write_pos_app by exact XQ3; reflexivity).
  rewrite (write_body_go s _ fd _ n _ en _ DS2 XA' XQ1 XQ2 ltac:(rewrite HPOS; unfold INT64_MAX; lia)) in MODEL.
  rewrite HPOS in MODEL.
  rewrite (write_w_min n (s_size s) ltac:(unfold INT64_MAX; lia) ltac:(lia)) in MODEL. cbv zeta in MODEL.
  lstep. lstep. if_cases K9; zify_cond K9.
  -  
    try rewrite (land_ones_id (s_size s)) in K9 by lia. rewrite (lxor_max63 (s_size s)) in K9 by lia.
    replace (n <? INT64_MAX - s_size s) with true in MODEL by (symmetry; apply Z.ltb_lt; unfold INT64_MAX; lia).
    cbv iota in MODEL.
    lstep. lstep. lstep. if_cases K10; zify_cond K10.
    + replace (n <? MAX_RW_COUNT) with true in MODEL by (symmetry; apply Z.ltb_lt; unfold MAX_RW_COUNT; lia).
      cbv iota in MODEL.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 CTX BAS RSTK RERR.
    + replace (n <? MAX_RW_COUNT) with false in MODEL by (symmetry; apply Z.ltb_ge; unfold MAX_RW_COUNT; lia).
      cbv iota in MODEL.
      lstep.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 CTX BAS RSTK RERR.
  -  
    try rewrite (land_ones_id (s_size s)) in K9 by lia. rewrite (lxor_max63 (s_size s)) in K9 by lia.
    replace (n <? INT64_MAX - s_size s) with false in MODEL by (symmetry; apply Z.ltb_ge; unfold INT64_MAX; lia).
    cbv iota in MODEL.
    lstep.
    try rewrite (land_ones_id (s_size s)) by lia. rewrite (lxor_max63 (s_size s)) by lia.
    lstep. lstep. lstep. if_cases K10; zify_cond K10.
    all: try rewrite (land_ones_id (9223372036854775807 - s_size s)) in K10 by lia.
    + replace (INT64_MAX - s_size s <? MAX_RW_COUNT) with true in MODEL
        by (symmetry; apply Z.ltb_lt; unfold MAX_RW_COUNT, INT64_MAX; lia).
      cbv iota in MODEL.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 CTX BAS RSTK RERR.
    + replace (INT64_MAX - s_size s <? MAX_RW_COUNT) with false in MODEL
        by (symmetry; apply Z.ltb_ge; unfold MAX_RW_COUNT, INT64_MAX; lia).
      cbv iota in MODEL.
      lstep.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 CTX BAS RSTK RERR.
Qed.

 
Lemma write_restA : write_rest_A (fun _ _ _ _ _ => True).
Proof.
  unfold WriteKitA.write_rest_A. intros until fj. intros _ SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RSTK RERR.
  assert (DW : wopen s fd \/ ~ wopen s fd).
  { unfold wopen. destruct (Z_le_dec 3 fd); [| right; lia].
    destruct (Z_lt_dec fd 67); [| right; lia].
    destruct (Z.eq_dec (d_used (fd_slot s (fd - 3))) 0); [right; lia |].
    destruct (Z.eq_dec (d_acc (fd_slot s (fd - 3))) 0); [right; lia | left; lia]. }
  destruct DW as [WO | WN].
  2: exact (write_rest_badA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo src fj WN SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RSTK RERR).
  destruct (Z_lt_le_dec SSIZE_MAX n) as [N1 | N1].
  1: { assert (N1' : n > SSIZE_MAX) by lia.
       exact (write_rest_efault_nA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv buf fd n en lo src fj (conj WO N1') SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RSTK RERR). }
  destruct (rw_overflows (d_off (fd_slot s (fd - 3))) n) eqn:OV.
  1: exact (write_rest_einvalA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo src fj (conj WO (conj N1 OV)) SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RSTK RERR).
  destruct (Z.eq_dec n 0) as [N0 | N0].
  1: exact (write_rest_zeroA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo src fj (conj WO (conj N0 OV)) SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RSTK RERR).
  assert (N2 : 0 < n <= SSIZE_MAX) by lia.
  destruct (Z.eq_dec (Z.land (d_status (fd_slot s (fd - 3))) O_APPEND) 0) as [AP | AP].
  1: exact (write_rest_go_noappA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo src fj (conj WO (conj N2 (conj OV AP)))
              SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RSTK RERR).
  exact (write_rest_go_appA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m s errv buf fd n en lo src fj (conj WO (conj N2 (conj OV AP)))
           SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RSTK RERR).
Qed.

End WgA.
