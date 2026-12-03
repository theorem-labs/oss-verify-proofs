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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition cls3_expr (en : Z) : Z :=
  Z.land
    (Z.land
       (bv_swrap 32
          (Z.land
             (bv_swrap 32
                (Z.land en 18446744073709551615 -
                 Z.shiftr (Z.land (Z.land (Z.land en 18446744073709551615) 255 * 171) 18446744073709551615) 9))
             18446744073709551615 -
           Z.land (Z.shiftl (Z.shiftr (Z.land (Z.land (Z.land en 18446744073709551615) 255 * 171) 18446744073709551615) 9) 1)
             18446744073709551615))
       18446744073709551615)
    255.

Lemma cls3_expr_ok : forall en, 0 <= en < 256 -> cls3_expr en = en mod 3.
Proof.
  assert (H : forallb (fun x => Z.eqb (cls3_expr (Z.of_nat x)) (Z.of_nat x mod 3)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  intros en Hen. rewrite forallb_forall in H. specialize (H (Z.to_nat en) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Definition cls3_expr2 (en : Z) : Z :=
  Z.land
    (Z.land
       (bv_swrap 32
          (Z.land
             (bv_swrap 32 (en - Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 9))
             18446744073709551615 -
           Z.land (Z.shiftl (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 9) 1) 18446744073709551615))
       18446744073709551615)
    255.

Lemma cls3_expr2_ok : forall en, 0 <= en < 256 -> cls3_expr2 en = en mod 3.
Proof.
  assert (H : forallb (fun x => Z.eqb (cls3_expr2 (Z.of_nat x)) (Z.of_nat x mod 3)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  intros en Hen. rewrite forallb_forall in H. specialize (H (Z.to_nat en) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Local Ltac cls3_in K en EN' :=
  match type of K with
  | ?X = ?c => first [ change X with (cls3_expr en) in K; rewrite (cls3_expr_ok en EN') in K
                     | change X with (cls3_expr2 en) in K; rewrite (cls3_expr2_ok en EN') in K ]
  | ?X <> ?c => first [ change X with (cls3_expr en) in K; rewrite (cls3_expr_ok en EN') in K
                      | change X with (cls3_expr2 en) in K; rewrite (cls3_expr2_ok en EN') in K ]
  end.

 
Lemma s64_land : forall b off, 0 <= b < 2 ^ 64 ->
  s64 (b + m64 off) = (let L := Z.land (b + off) 18446744073709551615 in if L <? 2 ^ 63 then L else L - 2 ^ 64).
Proof.
  intros b off Hb. unfold s64, m64. cbv zeta. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Zplus_mod_idemp_r. reflexivity.
Qed.

 
Lemma s64_land2 : forall a off,
  s64 (m64 a + m64 off) = (let L := Z.land (a + off) 18446744073709551615 in if L <? 2 ^ 63 then L else L - 2 ^ 64).
Proof.
  intros a off. unfold s64, m64. cbv zeta. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. reflexivity.
Qed.

 
Lemma land_en_neg : forall en, (en = -1 \/ 0 <= en < 256) ->
  (9223372036854775808 <= Z.land en 18446744073709551615 <-> en < 0).
Proof.
  intros en H. destruct H as [-> | H]; [vm_compute; split; intro; [reflexivity | discriminate] |].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
Qed.

 
Local Ltac close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 :=
  release_frame FR ST (bv_unsigned sp);
  apply evt_done; unfold tramp_sys_lseek_post, LSEEK_DEPTH;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split; [| exact ERR];
  apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.

 
Local Ltac close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd :=
  release_frame FR ST (bv_unsigned sp);
  apply evt_done; unfold tramp_sys_lseek_post, LSEEK_DEPTH;
  do 15 eexists; split; [rewrite ?Z_to_bv_land_ones; reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split;
  [| rewrite Z_to_bv_unsigned_id; exact ERR];
  unfold FD_BASE;
  lazymatch type of MU3 with munch ?W3 m ?m1 =>
    refine (sys_cells_set_slot psegsUS AddrUS.d_fabsent _ m m1 s (fd - 3) _ WF Hi _
              (magree_of_munch psegsUS W3 m m1 MU3 WM) _ (proj1 SCK) _)
  end;
  [ unfold desc_ok, set_off; cbn [d_used d_acc d_status d_cloexec d_off];
    let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in let O4 := fresh "O" in let O5 := fresh "O" in
    destruct OKD as (O1 & O2 & O3 & O4 & O5);
    lazymatch goal with |- context [Z.land ?x 18446744073709551615] => pose proof (land_ones_range x) end;
    repeat split; lia
  | let a := fresh "a" in let Ha := fresh "Ha" in let Hn := fresh "Hn" in
    intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
  | unfold desc_cells, set_off; cbn [d_used d_acc d_status d_cloexec d_off]; rewrite Z_to_bv_land_ones;
    refine (rwc_at _ _ _ _ _ _ CD'); lia ].

 
Local Ltac t_neg X MODEL :=
  replace (Z.land X 18446744073709551615 <? 2 ^ 63) with false in MODEL by (symmetry; apply Z.ltb_ge; lia);
  replace (Z.land X 18446744073709551615 - 2 ^ 64 <? 0) with true in MODEL by (symmetry; apply Z.ltb_lt; lia);
  cbv iota in MODEL; injection MODEL as <- <- <-.

Local Ltac t_pos X MODEL :=
  replace (Z.land X 18446744073709551615 <? 2 ^ 63) with true in MODEL by (symmetry; apply Z.ltb_lt; lia);
  replace (Z.land X 18446744073709551615 <? 0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia);
  cbv iota in MODEL; unfold entry_class in MODEL; change (nclass K_LSEEK) with 3 in MODEL.

Local Ltac t_em1 en EN KE MODEL :=
  apply (proj1 (land_en_neg en EN)) in KE;
  replace (en <? 0) with true in MODEL by (symmetry; apply Z.ltb_lt; exact KE);
  cbv iota in MODEL; change (0 =? 1) with false in MODEL; change (0 =? 2) with false in MODEL; cbv iota in MODEL;
  injection MODEL as <- <- <-.

Local Ltac t_byte en EN KE EN' MODEL :=
  assert (EN' : 0 <= en < 256)
    by (let E1 := fresh "E1" in
        destruct EN as [E1 | E1]; [subst en; exfalso; vm_compute in KE; discriminate KE | exact E1]);
  replace (en <? 0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia); cbv iota in MODEL.

Local Ltac t_cls2 KC2 en EN' MODEL :=
  cls3_in KC2 en EN'; rewrite KC2 in MODEL; cbv iota in MODEL; injection MODEL as <- <- <-.

Local Ltac t_cls0 KC1 KC2 en EN' MODEL :=
  cls3_in KC1 en EN';
  replace (en mod 3 =? 1) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KC1);
  replace (en mod 3 =? 2) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KC2);
  cbv iota in MODEL; injection MODEL as <- <- <-.

Local Ltac t_cls1 KC1 en EN' MODEL :=
  cls3_in KC1 en EN'; rewrite KC1 in MODEL; cbv iota in MODEL; injection MODEL as <- <- <-.



Definition lseek_rest_P (X : sysS -> Z -> Z -> Prop) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv : word) (fd off whence en lo : Z),
  X s fd whence ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 off -> (- 2 ^ 63 <= off < 2 ^ 63)%Z ->
  a2 = Z_to_bv 64 whence -> (- 2 ^ 31 <= whence < 2 ^ 31)%Z ->
  a3 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a5 = Z_to_bv 64 AddrUS.d_fabsent ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 16 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  let '(r, e', s') := lseek_body s (bv_unsigned errv) fd off whence en in
  evt psegsUS (tramp_sys_lseek_post psegsUS AddrUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e' s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_lseek + 0x48))) fc None m (seg_rom psegsUS)).

 
Lemma lseek_rest_bad : lseek_rest_P (fun s fd _ => desc_of s fd = None).
Proof.
  unfold lseek_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> OFF -> WH -> EN -> MI SEP1 SEP2 SEP3 TP.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  destruct (lseek_body s (bv_unsigned errv) fd off whence en) as [[r e'] s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold lseek_body in MODEL. rewrite XP in MODEL. injection MODEL as <- <- <-.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  assert (FR : (3 <= fd < 67) \/ ~ (3 <= fd < 67)) by lia.
  destruct FR as [FIN | FOUT].
  2: {  
    carve_frame 16%nat ST.
    lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
    2: { exfalso. apply FOUT. first [exact (proj1 (fd_range_test fd FD) K) | exact (proj1 (fd_range_test' fd FD) K)]. }
    repeat lstep.
    close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  pose proof (conj CD I) as CDK. clear CD.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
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
  2: {  
    exfalso.
    assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
    unfold desc_of, FD_BASE, NFD in XP.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false in XP
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS in XP. cbn [d_used] in XP. replace (du =? 0) with false in XP by (symmetry; apply Z.eqb_neq; exact DUN).
    discriminate XP. }
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 

 
Lemma lseek_rest_set : lseek_rest_P (fun s fd w => desc_of s fd <> None /\ w = 0).
Proof.
  unfold lseek_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> OFF -> WH -> EN -> MI SEP1 SEP2 SEP3 TP.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  destruct (lseek_body s (bv_unsigned errv) fd off whence en) as [[r e'] s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  destruct XP as [XN XW].
  assert (FIN : 3 <= fd < 67).
  { destruct (desc_of s fd) as [d0|] eqn:E; [| congruence].
    destruct (desc_of_some s fd d0 E) as [R _]. unfold FD_BASE, NFD in R. lia. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 8)) in CSZ by reflexivity end.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  pose proof (conj CD I) as CDK. clear CD.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (AddrUS.d_fabsent + 24 * (fd - 3) + 104, AddrUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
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
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  lstep.
  lstep. if_cases K2; zify_cond K2.
  1: {  
    exfalso. apply XN.
    assert (DU0 : du = 0).
    { rewrite sx32_small in K2 by lia. rewrite unsigned_lit_wrap in K2.
      change (2 ^ 64) with 18446744073709551616 in K2. Z.div_mod_to_equations. lia. }
    unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. rewrite DU0. reflexivity. }
  assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact DUN). reflexivity. }
  lstep. if_cases KW0; zify_cond KW0.
  2: { exfalso. apply KW0. first [exact XW | apply (proj2 (land_ones_eq_small whence 0 WH ltac:(lia))); exact XW]. }
  first [apply (proj1 (land_ones_eq_small whence 0 WH ltac:(lia))) in KW0 | idtac]. subst whence.
  unfold lseek_body in MODEL. rewrite DS2 in MODEL. cbv beta iota zeta in MODEL.
  replace (0 =? SEEK_SET) with true in MODEL by reflexivity. cbv beta iota zeta in MODEL.
  rewrite (s64_land 0 off ltac:(lia)) in MODEL.
  lstep. lstep.
  pose proof (land_ones_range (0 + off)) as LR. cbv zeta in MODEL.
  if_cases KN; zify_cond KN.
  - t_neg (0 + off) MODEL.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
  - t_pos (0 + off) MODEL.
    lstep. if_cases KE; zify_cond KE.
    + t_em1 en EN KE MODEL.
      clear MU2.
      lstep. lstep. lstep. lstep. lstep.
      close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd.
    + t_byte en EN KE EN' MODEL.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
      if_cases KC2; zify_cond KC2.
      * t_cls2 KC2 en EN' MODEL.
        lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
        close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
      * cls3_in KC2 en EN'.
        lstep. lstep. if_cases KC1; zify_cond KC1.
        -- t_cls0 KC1 KC2 en EN' MODEL.
           clear MU2.
           lstep. lstep. lstep. lstep. lstep.
           close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd.
        -- t_cls1 KC1 en EN' MODEL.
           lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
           close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 
Lemma lseek_rest_end : lseek_rest_P (fun s fd w => desc_of s fd <> None /\ w = 2).
Proof.
  unfold lseek_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> OFF -> WH -> EN -> MI SEP1 SEP2 SEP3 TP.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  destruct (lseek_body s (bv_unsigned errv) fd off whence en) as [[r e'] s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  destruct XP as [XN XW].
  assert (FIN : 3 <= fd < 67).
  { destruct (desc_of s fd) as [d0|] eqn:E; [| congruence].
    destruct (desc_of_some s fd d0 E) as [R _]. unfold FD_BASE, NFD in R. lia. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 8)) in CSZ by reflexivity end.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  pose proof (conj CD I) as CDK. clear CD.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (AddrUS.d_fabsent + 24 * (fd - 3) + 104, AddrUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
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
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  lstep.
  lstep. if_cases K2; zify_cond K2.
  1: {  
    exfalso. apply XN.
    assert (DU0 : du = 0).
    { rewrite sx32_small in K2 by lia. rewrite unsigned_lit_wrap in K2.
      change (2 ^ 64) with 18446744073709551616 in K2. Z.div_mod_to_equations. lia. }
    unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. rewrite DU0. reflexivity. }
  assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact DUN). reflexivity. }
  lstep. if_cases KW0; zify_cond KW0.
  1: { exfalso. first [apply (proj1 (land_ones_eq_small whence 0 WH ltac:(lia))) in KW0 | idtac]. lia. }
  lstep. lstep. if_cases KW2; zify_cond KW2.
  2: { exfalso. apply KW2. first [exact XW | apply (proj2 (land_ones_eq_small whence 2 WH ltac:(lia))); exact XW]. }
  first [apply (proj1 (land_ones_eq_small whence 2 WH ltac:(lia))) in KW2 | idtac]. subst whence.
  unfold lseek_body in MODEL. rewrite DS2 in MODEL. cbv beta iota zeta in MODEL.
  replace (2 =? SEEK_SET) with false in MODEL by reflexivity.
  replace (2 =? SEEK_CUR) with false in MODEL by reflexivity.
  replace (2 =? SEEK_END) with true in MODEL by reflexivity. cbv beta iota zeta in MODEL.
  rewrite (s64_land (s_size s) off ltac:(pose proof WF as WFc; destruct WFc as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _); lia))
    in MODEL.
  repeat lstep.
  pose proof (land_ones_range (s_size s + off)) as LR. cbv zeta in MODEL.
  if_cases KN; zify_cond KN.
  - t_neg (s_size s + off) MODEL.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
  - t_pos (s_size s + off) MODEL.
    lstep. if_cases KE; zify_cond KE.
    + t_em1 en EN KE MODEL.
      clear MU2.
      lstep. lstep. lstep. lstep. lstep.
      close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd.
    + t_byte en EN KE EN' MODEL.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
      if_cases KC2; zify_cond KC2.
      * t_cls2 KC2 en EN' MODEL.
        lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
        close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
      * cls3_in KC2 en EN'.
        lstep. lstep. if_cases KC1; zify_cond KC1.
        -- t_cls0 KC1 KC2 en EN' MODEL.
           clear MU2.
           lstep. lstep. lstep. lstep. lstep.
           close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd.
        -- t_cls1 KC1 en EN' MODEL.
           lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
           close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 
Lemma lseek_rest_cur : lseek_rest_P (fun s fd w => desc_of s fd <> None /\ w = 1).
Proof.
  unfold lseek_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> OFF -> WH -> EN -> MI SEP1 SEP2 SEP3 TP.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  destruct (lseek_body s (bv_unsigned errv) fd off whence en) as [[r e'] s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  destruct XP as [XN XW].
  assert (FIN : 3 <= fd < 67).
  { destruct (desc_of s fd) as [d0|] eqn:E; [| congruence].
    destruct (desc_of_some s fd d0 E) as [R _]. unfold FD_BASE, NFD in R. lia. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 8)) in CSZ by reflexivity end.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  pose proof (conj CD I) as CDK. clear CD.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (AddrUS.d_fabsent + 24 * (fd - 3) + 104, AddrUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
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
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  lstep.
  lstep. if_cases K2; zify_cond K2.
  1: {  
    exfalso. apply XN.
    assert (DU0 : du = 0).
    { rewrite sx32_small in K2 by lia. rewrite unsigned_lit_wrap in K2.
      change (2 ^ 64) with 18446744073709551616 in K2. Z.div_mod_to_equations. lia. }
    unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. rewrite DU0. reflexivity. }
  assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact DUN). reflexivity. }
  lstep. if_cases KW0; zify_cond KW0.
  1: { exfalso. first [apply (proj1 (land_ones_eq_small whence 0 WH ltac:(lia))) in KW0 | idtac]. lia. }
  lstep. lstep. if_cases KW2; zify_cond KW2.
  1: { exfalso. first [apply (proj1 (land_ones_eq_small whence 2 WH ltac:(lia))) in KW2 | idtac]. lia. }
  lstep. lstep. if_cases KW1; zify_cond KW1.
  1: { exfalso. apply KW1. first [exact XW | apply (proj2 (land_ones_eq_small whence 1 WH ltac:(lia))); exact XW]. }
  first [apply (proj1 (land_ones_eq_small whence 1 WH ltac:(lia))) in KW1 | idtac]. subst whence.
  unfold lseek_body in MODEL. rewrite DS2 in MODEL. cbv beta iota zeta in MODEL.
  replace (1 =? SEEK_SET) with false in MODEL by reflexivity.
  replace (1 =? SEEK_CUR) with true in MODEL by reflexivity. cbv beta iota zeta in MODEL.
  cbn [d_off] in MODEL. rewrite (s64_land2 doff off) in MODEL.
  repeat lstep.
  pose proof (land_ones_range (doff + off)) as LR. cbv zeta in MODEL.
  if_cases KN; zify_cond KN.
  - t_neg (doff + off) MODEL.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
  - t_pos (doff + off) MODEL.
    lstep. if_cases KE; zify_cond KE.
    + t_em1 en EN KE MODEL.
      clear MU2.
      lstep. lstep. lstep. lstep. lstep.
      close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd.
    + t_byte en EN KE EN' MODEL.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
      if_cases KC2; zify_cond KC2.
      * t_cls2 KC2 en EN' MODEL.
        lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
        close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
      * cls3_in KC2 en EN'.
        lstep. lstep. if_cases KC1; zify_cond KC1.
        -- t_cls0 KC1 KC2 en EN' MODEL.
           clear MU2.
           lstep. lstep. lstep. lstep. lstep.
           close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd.
        -- t_cls1 KC1 en EN' MODEL.
           lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
           close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 
Lemma lseek_rest_inv : lseek_rest_P (fun s fd w => desc_of s fd <> None /\ w <> 0 /\ w <> 1 /\ w <> 2).
Proof.
  unfold lseek_rest_P. intros until lo. intros XP SC ERR ST LO -> FD -> OFF -> WH -> EN -> MI SEP1 SEP2 SEP3 TP.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  destruct (lseek_body s (bv_unsigned errv) fd off whence en) as [[r e'] s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  destruct XP as [XN XW].
  assert (FIN : 3 <= fd < 67).
  { destruct (desc_of s fd) as [d0|] eqn:E; [| congruence].
    destruct (desc_of_some s fd d0 E) as [R _]. unfold FD_BASE, NFD in R. lia. }
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in *.
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 8)) in CSZ by reflexivity end.
  remember (fd_slot s (fd - 3)) as dd eqn:DS. destruct dd as [du da dst dcx doff].
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  pose proof (conj CD I) as CDK. clear CD.
  pose proof (conj CA (conj CL (conj CP (conj CC (conj CPRE (conj CPOST (conj CT (conj CBY CS)))))))) as KEEP.
  clear CA CL CP CC CPRE CPOST CT CBY CS.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (AddrUS.d_fabsent + 24 * (fd - 3) + 104, AddrUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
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
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite <- DS in OKD. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  lstep.
  lstep. if_cases K2; zify_cond K2.
  1: {  
    exfalso. apply XN.
    assert (DU0 : du = 0).
    { rewrite sx32_small in K2 by lia. rewrite unsigned_lit_wrap in K2.
      change (2 ^ 64) with 18446744073709551616 in K2. Z.div_mod_to_equations. lia. }
    unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. rewrite DU0. reflexivity. }
  assert (DUN : du <> 0) by (intro E; subst du; apply K2; reflexivity).
  assert (DS2 : desc_of s fd = Some {| d_used := du; d_acc := da; d_status := dst; d_cloexec := dcx; d_off := doff |}).
  { unfold desc_of, FD_BASE, NFD.
    replace ((fd <? 3) || (fd >=? 3 + 64)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt]; lia).
    rewrite <- DS. cbn [d_used]. replace (du =? 0) with false by (symmetry; apply Z.eqb_neq; exact DUN). reflexivity. }
  lstep. if_cases KW0; zify_cond KW0.
  1: { exfalso. first [apply (proj1 (land_ones_eq_small whence 0 WH ltac:(lia))) in KW0 | idtac]. lia. }
  lstep. lstep. if_cases KW2; zify_cond KW2.
  1: { exfalso. first [apply (proj1 (land_ones_eq_small whence 2 WH ltac:(lia))) in KW2 | idtac]. lia. }
  lstep. lstep. if_cases KW1; zify_cond KW1.
  2: { exfalso. first [apply (proj1 (land_ones_eq_small whence 1 WH ltac:(lia))) in KW1 | idtac]. lia. }
  destruct XW as (W0 & W1 & W2).
  unfold lseek_body in MODEL. rewrite DS2 in MODEL. cbv beta iota zeta in MODEL.
  replace (whence =? SEEK_SET) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold SEEK_SET; lia).
  replace (whence =? SEEK_CUR) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold SEEK_CUR; lia).
  replace (whence =? SEEK_END) with false in MODEL by (symmetry; apply Z.eqb_neq; unfold SEEK_END; lia).
  injection MODEL as <- <- <-.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3.
Qed.

 
Lemma lseek_rest : lseek_rest_P (fun _ _ _ => True).
Proof.
  unfold lseek_rest_P. intros until lo. intros _.
  destruct (desc_of s fd) as [d|] eqn:E.
  2: exact (lseek_rest_bad ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo E).
  assert (N : desc_of s fd <> None) by congruence.
  destruct (Z.eq_dec whence 0) as [W0 | W0].
  1: exact (lseek_rest_set ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo (conj N W0)).
  destruct (Z.eq_dec whence 1) as [W1 | W1].
  1: exact (lseek_rest_cur ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo (conj N W1)).
  destruct (Z.eq_dec whence 2) as [W2 | W2].
  1: exact (lseek_rest_end ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo (conj N W2)).
  exact (lseek_rest_inv ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo (conj N (conj W0 (conj W1 W2)))).
Qed.

 
Lemma lseek_rest_eq : forall (s : sysS) (errv : word) (fd off whence en lo r e' : Z) (s' : sysS),
  lseek_body s (bv_unsigned errv) fd off whence en = (r, e', s') ->
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 off -> (- 2 ^ 63 <= off < 2 ^ 63)%Z ->
  a2 = Z_to_bv 64 whence -> (- 2 ^ 31 <= whence < 2 ^ 31)%Z ->
  a3 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a5 = Z_to_bv 64 AddrUS.d_fabsent ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 16 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  evt psegsUS (tramp_sys_lseek_post psegsUS AddrUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e' s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_lseek + 0x48))) fc None m (seg_rom psegsUS)).
Proof.
  intros s errv fd off whence en lo r e' s' MODEL.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m.
  pose proof (lseek_rest ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv fd off whence en lo I) as R.
  rewrite MODEL in R. exact R.
Qed.

Lemma tramp_sys_lseekSU_spec :
  TrampSysStmtSU.tramp_sys_lseekSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sys_lseekSU_stmt, tramp_sys_lseek_stmt.
  intros until lo. intros SC ERR ST LO -> FD -> OFF -> WH MI SEP1 SEP2 SEP3 TP.
  rewrite sys_lseek_body.
  pose proof (conj SC I) as SCK.
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  pose proof WF as WF0. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  destruct (list6 _ LL) as (l0 & l1 & l2 & l3 & l4 & l5 & EL).
  destruct (list6 _ LP) as (p0 & p1 & p2 & p3 & p4 & p5 & EP).
  destruct (list6 _ LC) as (c0 & c1 & c2 & c3 & c4 & c5 & EC).
  assert (Rl2 : 0 <= l2 <= PLAN_MAX) by (rewrite EL in RL; apply (proj1 (Forall_forall _ _) RL); cbn; tauto).
  assert (Rp2 : 0 <= p2 < 2 ^ 32) by (rewrite EP in RP; apply (proj1 (Forall_forall _ _) RP); cbn; tauto).
  assert (Rc2 : 0 <= c2 < 2 ^ 32) by (rewrite EC in RC; apply (proj1 (Forall_forall _ _) RC); cbn; tauto).
  unfold PLAN_MAX in Rl2.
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
  destruct (lseek_body (ticked s K_LSEEK) (bv_unsigned errv) fd off whence (entry_of s K_LSEEK)) as [[r e'] s'] eqn:MODEL.
  unfold entry_ms.
  lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep.
  lstep. if_cases K; zify_cond K.
  -  
    lstep.
    assert (KP : l2 <= p2).
    { apply Z.nlt_ge. intro KL. apply (proj2 (sx32_u32_lt p2 l2 Rp2 ltac:(lia))) in KL.
      exact (proj1 (Z.le_ngt _ _) K KL). }
    assert (EN1 : entry_of s K_LSEEK = -1).
    { rewrite entry_of_eq, EP, EL. change (nthz [p0; p1; p2; p3; p4; p5] K_LSEEK) with p2.
      change (nthz [l0; l1; l2; l3; l4; l5] K_LSEEK) with l2.
      replace (p2 <? l2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    rewrite EN1 in MODEL.
    apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1)]
             [C4 (Z_to_bv 64 p3); C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)] _ (m32 (p2 + 1)) (tick_low p2 Rp2)) in CP.
    apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1)]
             [C4 (Z_to_bv 64 c3); C4 (Z_to_bv 64 c4); C4 (Z_to_bv 64 c5)] _ (m32 (c2 + 1)) (tick_low c2 Rc2)) in CC.
    pose proof (sys_wf_ticked s K_LSEEK ltac:(unfold K_LSEEK; lia) WF0) as WFt.
    rewrite ticked_eq, EP, EC in WFt, MODEL.
    change (nthz [p0; p1; p2; p3; p4; p5] K_LSEEK) with p2 in WFt, MODEL.
    change (nthz [c0; c1; c2; c3; c4; c5] K_LSEEK) with c2 in WFt, MODEL.
    change (setz [p0; p1; p2; p3; p4; p5] K_LSEEK (m32 (p2 + 1))) with [p0; p1; m32 (p2 + 1); p3; p4; p5] in WFt, MODEL.
    change (setz [c0; c1; c2; c3; c4; c5] K_LSEEK (m32 (c2 + 1))) with [c0; c1; m32 (c2 + 1); c3; c4; c5] in WFt, MODEL.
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
    + eapply (lseek_rest_eq _ errv fd off whence (-1) lo r e' s' MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * unfold LSEEK_DEPTH in LO. exact LO.
      * reflexivity.
      * exact FD.
      * reflexivity.
      * exact OFF.
      * reflexivity.
      * exact WH.
      * reflexivity.
      * left. reflexivity.
      * reflexivity.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact TP.
    + intros ms' HP. unfold tramp_sys_lseek_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
  -  
    lstep. lstep. lstep. lstep. lstep.
    apply (proj1 (sx32_u32_lt p2 l2 Rp2 ltac:(lia))) in K.
    rewrite (sx32_u32_low p2 Rp2).
     
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS Wt m m1 MUt WM) (proj1 CTK)) as CT1;
      assert (CTR : forall a, PLAN_TAB AddrUS.d_fabsent <= a <
                      PLAN_TAB AddrUS.d_fabsent + Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; unfold PLAN_TAB in Ha; cbn [outside]; repeat split; try exact I; lia);
      specialize (CT1 CTR); clear CTR
    end.
    pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
    assert (HP2 : (Z.to_nat p2 < 256)%nat) by lia.
    pose proof (rw_cells_split_CB psegsUS _ (PLAN_TAB AddrUS.d_fabsent) [] 1536 _ []
                  [(256 * 2 + Z.to_nat p2)%nat; 1%nat; (1023 - Z.to_nat p2)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
    clear CT1. cbn [app mk_CB_cells] in CT3.
    match type of CT3 with rw_cells _ ?mm ?A [?c1; ?c2; ?c3] =>
      apply (proj1 (rw_cells_app psegsUS mm A [c1] [c2; c3])) in CT3; destruct CT3 as [_ CT3];
      apply (proj1 (rw_cells_app psegsUS mm _ [c2] [c3])) in CT3; destruct CT3 as [TB _]
    end.
    rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab s))) (256 * 2 + Z.to_nat p2)%nat (Z_to_bv 8 0)
               ltac:(rewrite CW; lia)) in TB.
    rewrite (map_nth (Z_to_bv 8) (concat (s_tab s)) 0) in TB.
    assert (FTL : Forall (fun t => length t = 256%nat) (s_tab s)).
    { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
    rewrite (nth_concat_rows (s_tab s) 2 (Z.to_nat p2) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP2) in TB.
    apply rw_cells_CB1_C1 in TB.
    match type of TB with rw_cells _ _ ?A _ =>
      replace A with (addr! (AddrUS.d_fabsent - 1054208) + p2 + 512) in TB
        by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
    end.
    lstep. lstep.
    assert (ENB : entry_of s K_LSEEK = nth (Z.to_nat p2) (nth 2 (s_tab s) []) 0).
    { rewrite entry_of_eq, EP, EL. change (nthz [p0; p1; p2; p3; p4; p5] K_LSEEK) with p2.
      change (nthz [l0; l1; l2; l3; l4; l5] K_LSEEK) with l2.
      replace (p2 <? l2) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    assert (XR : 0 <= nth (Z.to_nat p2) (nth 2 (s_tab s) []) 0 < 256).
    { assert (R2 : In (nth 2 (s_tab s) []) (s_tab s)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
      destruct (proj1 (Forall_forall _ _) FT _ R2) as [RL2 RB2].
      apply (proj1 (Forall_forall _ _) RB2). apply nth_In. rewrite RL2. unfold PLAN_MAX. lia. }
    rewrite ENB in MODEL.
    apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1)]
             [C4 (Z_to_bv 64 p3); C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)] _ (m32 (p2 + 1)) (tick_low p2 Rp2)) in CP.
    apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1)]
             [C4 (Z_to_bv 64 c3); C4 (Z_to_bv 64 c4); C4 (Z_to_bv 64 c5)] _ (m32 (c2 + 1)) (tick_low c2 Rc2)) in CC.
    pose proof (sys_wf_ticked s K_LSEEK ltac:(unfold K_LSEEK; lia) WF0) as WFt.
    rewrite ticked_eq, EP, EC in WFt, MODEL.
    change (nthz [p0; p1; p2; p3; p4; p5] K_LSEEK) with p2 in WFt, MODEL.
    change (nthz [c0; c1; c2; c3; c4; c5] K_LSEEK) with c2 in WFt, MODEL.
    change (setz [p0; p1; p2; p3; p4; p5] K_LSEEK (m32 (p2 + 1))) with [p0; p1; m32 (p2 + 1); p3; p4; p5] in WFt, MODEL.
    change (setz [c0; c1; c2; c3; c4; c5] K_LSEEK (m32 (c2 + 1))) with [c0; c1; m32 (c2 + 1); c3; c4; c5] in WFt, MODEL.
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
    + eapply (lseek_rest_eq _ errv fd off whence (nth (Z.to_nat p2) (nth 2 (s_tab s) []) 0) lo r e' s' MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * unfold LSEEK_DEPTH in LO. exact LO.
      * reflexivity.
      * exact FD.
      * reflexivity.
      * exact OFF.
      * reflexivity.
      * exact WH.
      * cbv beta. apply zext_byte. exact XR.
      * right. exact XR.
      * reflexivity.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact TP.
    + intros ms' HP. unfold tramp_sys_lseek_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
Qed.
