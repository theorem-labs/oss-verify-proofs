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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma cb_byte : forall segs m A N bs j d, (j < N)%nat -> length bs = N -> rw_cells segs m A [CB N bs] ->
  rw_cells segs m (A + Z.of_nat j) [C1 (nth j bs d)].
Proof.
  intros segs m A N bs j d Hj HL R.
  destruct (rw_cells_CB_split2 segs m A N bs j ltac:(lia) R) as [_ R2].
  destruct (rw_cells_CB_split2 segs m (A + Z.of_nat j) (N - j) (skipn j bs) 1 ltac:(lia) R2) as [R3 _].
  rewrite (firstn1_skipn bs j d) in R3 by lia.
  exact (rw_cells_CB1_C1 segs m _ _ R3).
Qed.

Lemma fd_byte_unsigned : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof.
  intros b Hb. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  apply Z.mod_small. lia.
Qed.

Lemma fd_m64 : forall x, Z_to_bv 64 (m64 x) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold m64, bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). apply Z.mod_mod. lia.
Qed.

Lemma fd_slice_S : forall (l : list Z) i k, 0 <= i -> (Z.to_nat i < length l)%nat ->
  slice l i (Z.of_nat (S k)) = nth (Z.to_nat i) l 0 :: slice l (i + 1) (Z.of_nat k).
Proof.
  intros l i k Hi HL. unfold slice. rewrite !Nat2Z.id.
  rewrite (skipn_nth_cons l (Z.to_nat i) 0 HL). cbn [firstn].
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. reflexivity.
Qed.

 
Section FP1.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Lemma fd_step : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (bs : list Z) (i N h : Z) (a5 : word),
  0 <= i < N -> N <= 1048576 -> 0 <= h < 2 ^ 64 ->
  length bs = 1048576%nat -> Forall (fun x => 0 <= x < 256) bs ->
  rw_cells psegsAUS m (addr! (AddrAUS.d_fabsent - 1052672)) [CB 1048576 (map (Z_to_bv 8) bs)] ->
  mem_inv psegsAUS m ->
  (forall a5', i + 1 < N ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (m64 (Z.lxor h (nth (Z.to_nat i) bs 0) * FNV_PRIME)))
                           (Z_to_bv 64 N) (Z_to_bv 64 (i + 1)) (Z_to_bv 64 (addr! (AddrAUS.d_fabsent - 1052672)))
                           (Z_to_bv 64 FNV_PRIME) a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_digest + 0x4c))) fc None m (seg_rom psegsAUS))) ->
  (forall a5', i + 1 = N ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (m64 (Z.lxor h (nth (Z.to_nat i) bs 0) * FNV_PRIME)))
                           (Z_to_bv 64 N) (Z_to_bv 64 (i + 1)) (Z_to_bv 64 (addr! (AddrAUS.d_fabsent - 1052672)))
                           (Z_to_bv 64 FNV_PRIME) a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_digest + 0x64))) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 h) (Z_to_bv 64 N) (Z_to_bv 64 i)
                        (Z_to_bv 64 (addr! (AddrAUS.d_fabsent - 1052672))) (Z_to_bv 64 FNV_PRIME) a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_digest + 0x4c))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until a5. intros HI HN HH LB BR CB MI K1 K2.
  assert (HL : Z.land h 18446744073709551615 = h)
    by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  assert (HJ : (Z.to_nat i < 1048576)%nat)
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite of_nat_1M; lia).
  assert (HB : 0 <= nth (Z.to_nat i) bs 0 < 256)
    by (apply (proj1 (Forall_nth _ bs) BR); rewrite LB; exact HJ).
  rewrite (fd_m64 (Z.lxor h (nth (Z.to_nat i) bs 0) * FNV_PRIME)) in K1, K2.
  unfold FNV_PRIME in *.
  lstep.
  pose proof (cb_byte psegsAUS m _ 1048576 (map (Z_to_bv 8) bs) (Z.to_nat i) (Z_to_bv 8 0) HJ
                ltac:(rewrite length_map; exact LB) CB) as CI.
  rewrite Z2Nat.id in CI by lia. rewrite map_nth in CI.
  match type of CI with rw_cells _ _ ?A _ => remember A as d eqn:Ed end.
  lstep. lstep. lstep. lstep.
  rewrite ?(fd_byte_unsigned _ HB), ?HL.
  lstep. if_cases KL; zify_cond KL.
  - apply K1. lia.
  - apply K2. lia.
Qed.

 
Lemma fd_loop : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (bs : list Z) (k : nat),
  forall (i N h : Z) (a5 : word),
  Z.of_nat (S k) + i = N -> 0 <= i -> N <= 1048576 -> 0 <= h < 2 ^ 64 ->
  length bs = 1048576%nat -> Forall (fun x => 0 <= x < 256) bs ->
  rw_cells psegsAUS m (addr! (AddrAUS.d_fabsent - 1052672)) [CB 1048576 (map (Z_to_bv 8) bs)] ->
  mem_inv psegsAUS m ->
  (forall a5',
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (fnv1a h (slice bs i (Z.of_nat (S k)))))
                           (Z_to_bv 64 N) (Z_to_bv 64 N) (Z_to_bv 64 (addr! (AddrAUS.d_fabsent - 1052672)))
                           (Z_to_bv 64 FNV_PRIME) a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_digest + 0x64))) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 h) (Z_to_bv 64 N) (Z_to_bv 64 i)
                        (Z_to_bv 64 (addr! (AddrAUS.d_fabsent - 1052672))) (Z_to_bv 64 FNV_PRIME) a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_digest + 0x4c))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m bs k.
  induction k as [| k IH]; intros i N h a5 HK HI HN HH LB BR CB MI K.
  - apply (fd_step Q ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m bs i N h a5);
      [lia | lia | lia | exact LB | exact BR | exact CB | exact MI | intros a5' H; exfalso; lia |].
    intros a5' H. rewrite H.
    rewrite (fd_slice_S bs i 0) in K by (try lia; rewrite LB; apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite of_nat_1M; lia).
    unfold slice in K. cbn [Z.of_nat Z.to_nat firstn fnv1a] in K.
    apply K.
  - apply (fd_step Q ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m bs i N h a5);
      [lia | lia | lia | exact LB | exact BR | exact CB | exact MI | | intros a5' H; exfalso; lia].
    intros a5' H.
    apply (IH (i + 1) N (m64 (Z.lxor h (nth (Z.to_nat i) bs 0) * FNV_PRIME)) a5');
      [lia | lia | lia | unfold m64; apply Z.mod_pos_bound; lia | exact LB | exact BR | exact CB | exact MI |].
    intros a5''.
    rewrite (fd_slice_S bs i (S k)) in K by (try lia; rewrite LB; apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite of_nat_1M; lia).
    cbn [fnv1a] in K.
    apply K.
Qed.

 
Local Ltac fd_done :=
  lstep; apply evtF_done; unfold sys_post; do 15 eexists; split; [reflexivity |];
  split; [apply munch_refl |]; split; [apply wmono_refl |];
  match goal with MI : mem_inv _ _, ST : stk _ _ _ _, SC0 : sys_cells _ _ _ _ |- _ =>
    split; [exact MI |]; split; [exact ST | exact SC0] end.

 
Lemma fd_tail : forall ra sp gp tp t0 t1 t2 s0 s1 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (lo nv : Z),
  sys_cells psegsAUS AddrAUS.d_fabsent m s -> stk psegsAUS m lo (bv_unsigned sp) -> mem_inv psegsAUS m ->
  nv = zmin (s_size s) FILE_MAX ->
  evtF psegsAUS RNG (sys_post psegsAUS AddrAUS.d_fabsent 0 [] (fun m' => sys_cells psegsAUS AddrAUS.d_fabsent m' s)
                ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (sysm_file_digest s))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1048576) (Z_to_bv 64 nv) (Z_to_bv 64 (s_size s)) a3
             (Z_to_bv 64 (bv_unsigned (Z_to_bv 8 (b2z (s_absent s))))) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_digest + 0x20))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until nv. intros SC0 ST MI EN.
  pose proof SC0 as SC.
  destruct SC as (_ & _ & _ & C3 & _ & WF).
  match type of C3 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in C3 end.
  pose proof WF as WF0. destruct WF0 as (LB & BR & _ & _ & _ & _ & _ & _ & SZR & _).
  assert (LB' : length (s_bytes s) = 1048576%nat) by (rewrite LB; unfold FILE_MAX; exact to_nat_1M).
  assert (HNR : 0 <= nv <= 1048576) by (rewrite EN; unfold zmin, FILE_MAX; destruct (s_size s <? 1048576) eqn:E;
                                       [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia).
  assert (SZL : Z.land (s_size s) 18446744073709551615 = s_size s)
    by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  lstep; lstep.
  lstep; if_cases KA; zify_cond KA.
  -  
    assert (EA : s_absent s = true) by (destruct (s_absent s); [reflexivity | exfalso; apply KA; reflexivity]).
    replace (Z_to_bv 64 1469598103934665603) with (Z_to_bv 64 (sysm_file_digest s))
      by (unfold sysm_file_digest; rewrite EA; reflexivity).
    fd_done.
  - assert (EA : s_absent s = false)
      by (destruct (s_absent s) eqn:E; [exfalso | reflexivity]; rewrite ?E in KA; vm_compute in KA; discriminate KA).
    lstep; if_cases KZ; zify_cond KZ; rewrite ?SZL in KZ.
    +  
      replace (Z_to_bv 64 1469598103934665603) with (Z_to_bv 64 (sysm_file_digest s))
        by (unfold sysm_file_digest; rewrite EA, KZ; reflexivity).
      fd_done.
    +  
      assert (HN1 : 1 <= nv)
        by (rewrite EN; unfold zmin, FILE_MAX; clear - KZ SZR; destruct (Z.ltb_spec (s_size s) 1048576); lia).
      lstep; lstep; lstep; lstep; lstep; lstep; lstep.
      change z64 with (Z_to_bv 64 0).
      change (Z_to_bv 64 1469598103934665603) with (Z_to_bv 64 FNV_OFFSET).
      change (Z_to_bv 64 1099511628211) with (Z_to_bv 64 FNV_PRIME).
      apply (fd_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (s_bytes s) (Z.to_nat nv - 1) 0 nv FNV_OFFSET);
        [lia | lia | lia | unfold FNV_OFFSET; lia | exact LB' | exact BR | exact C3 | exact MI |].
      intros a5'.
      replace (S (Z.to_nat nv - 1)) with (Z.to_nat nv) by lia. rewrite Z2Nat.id by lia.
      replace (Z_to_bv 64 (fnv1a FNV_OFFSET (slice (s_bytes s) 0 nv))) with (Z_to_bv 64 (sysm_file_digest s))
        by (unfold sysm_file_digest; rewrite EA, <- EN; reflexivity).
      fd_done.
Qed.

End FP1.

Theorem tramp_sysm_file_digestSAU_spec :
  TrampSysStmtSAU.tramp_sysm_file_digestSAU_stmt.
Proof.
  unfold TrampSysStmtSAU.tramp_sysm_file_digestSAU_stmt, TrampSysStmtF.tramp_sysm_file_digest_stmtF, TrampSysStmtF.sysm_getter_stmtF.
  intros until lo. intros PRE. intros RIMG.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  unfold entry_ms.
  pose proof (proj1 (rw_cells_app psegsAUS _ _ [C8 (Z_to_bv 64 (s_size s))] _) C1) as [HSZ _].
  match type of HSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 8)) in HSZ by reflexivity end.
  clear C1 C2 C3 C4.
  pose proof WF as WF0. destruct WF0 as (_ & _ & _ & _ & _ & _ & _ & _ & SZR & _).
  assert (SZL : Z.land (s_size s) 18446744073709551615 = s_size s)
    by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  if_cases K; zify_cond K; rewrite ?SZL in K.
  - eapply (fd_tail RNG RIMG) with (s := s) (nv := s_size s) (m := m) (lo := lo); [exact SC0 | exact ST | exact MI |].
    unfold zmin, FILE_MAX. replace (s_size s <? 1048576) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - lstep.
    eapply (fd_tail RNG RIMG) with (s := s) (nv := 1048576) (m := m) (lo := lo); [exact SC0 | exact ST | exact MI |].
    unfold zmin, FILE_MAX. replace (s_size s <? 1048576) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.
