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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP WriteCaseP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Local Ltac werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 :=
  release_frame FR ST (bv_unsigned sp);
  try (replace (bv_unsigned sp - 80 + 80) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp));
  apply evt_done; unfold tramp_sys_write_post, WRITE_DEPTH;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split; [| exact ERR];
  apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.

 
Lemma write_pos_noapp : forall s d, Z.land (d_status d) O_APPEND = 0 -> write_pos s d = m64 (d_off d).
Proof. intros s d H. unfold write_pos. rewrite H. reflexivity. Qed.

Lemma write_pos_app : forall s d, Z.land (d_status d) O_APPEND <> 0 -> write_pos s d = s_size s.
Proof. intros s d H. unfold write_pos. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma m64_id : forall x, 0 <= x < 2 ^ 64 -> m64 x = x.
Proof. intros x H. unfold m64. apply Z.mod_small. exact H. Qed.

 
Lemma off_nonneg : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> x mod 2 ^ 64 < 2 ^ 63 - 1 -> 0 <= x.
Proof.
  intros x H1 H2. destruct (Z_lt_le_dec x 0) as [L | L]; [| exact L].
  exfalso. rewrite <- (Z.mod_add x 1 (2 ^ 64)) in H2 by lia. rewrite Z.mod_small in H2 by lia. lia.
Qed.

 
Lemma write_body_efbig : forall s e fd src n bn en d,
  desc_of s fd = Some d -> d_acc d <> O_RDONLY -> 0 < n <= SSIZE_MAX -> rw_overflows (d_off d) n = false ->
  INT64_MAX <= write_pos s d ->
  write_body s e fd src n bn en = (-1, EFBIG, s).
Proof.
  intros s e fd src n bn en d DS DA HN OV HP. unfold write_body. rewrite DS.
  replace (d_acc d =? O_RDONLY) with false by (symmetry; apply Z.eqb_neq; exact DA).
  replace (n >? SSIZE_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  rewrite OV. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold write_pos in HP. replace ((if negb (Z.land (d_status d) O_APPEND =? 0) then s_size s else m64 (d_off d)) >=? INT64_MAX)
    with true by (symmetry; rewrite Z.geb_leb; apply Z.leb_le; exact HP).
  reflexivity.
Qed.

 
Lemma wsl_nonneg : forall n, 0 <= n -> 0 <= write_src_len n.
Proof.
  intros n H. unfold write_src_len, zmin, SSIZE_MAX, MAX_RW_COUNT.
  destruct (n >? 2 ^ 63 - 1); [lia |]. destruct (n <? 2147479552); lia.
Qed.

Lemma src_len_ok : forall n w, 0 < n <= SSIZE_MAX -> w <= n -> w <= MAX_RW_COUNT ->
  w <= Z.of_nat (Z.to_nat (write_src_len n)).
Proof.
  intros n w HN H1 H2. rewrite Z2Nat.id by (apply wsl_nonneg; lia).
  unfold write_src_len, zmin. replace (n >? SSIZE_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  destruct (Z.ltb_spec n MAX_RW_COUNT); lia.
Qed.

 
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

Local Ltac go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3 :=
  eapply write_at_1a8;
  [ exact MODEL | exact FIN | exact (eq_sym DS) | reflexivity | lia | exact EN | lia | (unfold INT64_MAX, SSIZE_MAX in *; lia)
  | (unfold INT64_MAX, SSIZE_MAX in *; lia) | hwe_close | (unfold INT64_MAX, SSIZE_MAX in *; lia) | src_close SRC XQ1
  | seps_close SRC SEP4
  | exact (proj1 SCK) | exact ERR | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 ].

 
Lemma write_rest_go_noapp : write_rest_P (fun s fd n _ _ => wopen s fd /\
  (0 < n <= SSIZE_MAX /\ rw_overflows (d_off (fd_slot s (fd - 3))) n = false /\
   Z.land (d_status (fd_slot s (fd - 3))) O_APPEND = 0)).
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
       werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3. }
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
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3.
    + replace (n <? MAX_RW_COUNT) with false in MODEL by (symmetry; apply Z.ltb_ge; unfold MAX_RW_COUNT; lia).
      cbv iota in MODEL.
      lstep.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3.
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
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3.
    + replace (INT64_MAX - doff <? MAX_RW_COUNT) with false in MODEL
        by (symmetry; apply Z.ltb_ge; unfold MAX_RW_COUNT, INT64_MAX; lia).
      cbv iota in MODEL.
      lstep.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3.
Qed.

 
Lemma write_rest_go_app : write_rest_P (fun s fd n _ _ => wopen s fd /\
  (0 < n <= SSIZE_MAX /\ rw_overflows (d_off (fd_slot s (fd - 3))) n = false /\
   Z.land (d_status (fd_slot s (fd - 3))) O_APPEND <> 0)).
Proof.
  unfold write_rest_P. intros until fj. intros XP SC ERR ST LO FR -> FD -> EN -> NR SRC MI SEP1 SEP2 SEP3 SEP4 TP.
  destruct XP as [XO XQ]. destruct XO as (FIN & XU & XA).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  pose proof WF as WF'. destruct WF' as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 8)) in CSZ by reflexivity end.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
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
       werr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3. }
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
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3.
    + replace (n <? MAX_RW_COUNT) with false in MODEL by (symmetry; apply Z.ltb_ge; unfold MAX_RW_COUNT; lia).
      cbv iota in MODEL.
      lstep.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3.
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
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3.
    + replace (INT64_MAX - s_size s <? MAX_RW_COUNT) with false in MODEL
        by (symmetry; apply Z.ltb_ge; unfold MAX_RW_COUNT, INT64_MAX; lia).
      cbv iota in MODEL.
      lstep.
      go_leaf MODEL FIN DS EN SRC XQ1 SEP4 SCK ERR ST LO FR MI SEP1 SEP2 SEP3.
Qed.

 
Lemma write_rest : write_rest_P (fun _ _ _ _ _ => True).
Proof.
  unfold write_rest_P. intros until fj. intros _ SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP.
  assert (DW : wopen s fd \/ ~ wopen s fd).
  { unfold wopen. destruct (Z_le_dec 3 fd); [| right; lia].
    destruct (Z_lt_dec fd 67); [| right; lia].
    destruct (Z.eq_dec (d_used (fd_slot s (fd - 3))) 0); [right; lia |].
    destruct (Z.eq_dec (d_acc (fd_slot s (fd - 3))) 0); [right; lia | left; lia]. }
  destruct DW as [WO | WN].
  2: exact (write_rest_bad ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo src fj WN SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP).
  destruct (Z_lt_le_dec SSIZE_MAX n) as [N1 | N1].
  1: { assert (N1' : n > SSIZE_MAX) by lia.
       exact (write_rest_efault_n ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv buf fd n en lo src fj (conj WO N1') SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP). }
  destruct (rw_overflows (d_off (fd_slot s (fd - 3))) n) eqn:OV.
  1: exact (write_rest_einval ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo src fj (conj WO (conj N1 OV)) SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP).
  destruct (Z.eq_dec n 0) as [N0 | N0].
  1: exact (write_rest_zero ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo src fj (conj WO (conj N0 OV)) SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP).
  assert (N2 : 0 < n <= SSIZE_MAX) by lia.
  destruct (Z.eq_dec (Z.land (d_status (fd_slot s (fd - 3))) O_APPEND) 0) as [AP | AP].
  1: exact (write_rest_go_noapp ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo src fj (conj WO (conj N2 (conj OV AP)))
              SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP).
  exact (write_rest_go_app ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m s errv buf fd n en lo src fj (conj WO (conj N2 (conj OV AP)))
           SC ERR ST LO FR A0 FD A1 EN A2 NR SRC MI SEP1 SEP2 SEP3 SEP4 TP).
Qed.
