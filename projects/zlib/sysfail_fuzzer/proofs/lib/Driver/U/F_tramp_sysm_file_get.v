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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memset F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP ReadKitP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
Lemma fg_n_eq : forall ab v, 0 <= v < 2 ^ 64 ->
  Z.land (Z.land (bv_unsigned (Z_to_bv 8 (b2z ab)) + -1) 18446744073709551615) (Z.land v 18446744073709551615) =
  if ab then 0 else v.
Proof.
  intros ab v Hv. change 18446744073709551615 with (Z.ones 64).
  destruct ab; cbn [b2z].
  - change (bv_unsigned (Z_to_bv 8 1)) with 1. replace (1 + -1) with 0 by lia. rewrite !Z.land_0_l. reflexivity.
  - change (bv_unsigned (Z_to_bv 8 0)) with 0. replace (0 + -1) with (-1) by lia.
    rewrite Z.land_m1_l, Z.land_comm, !Z.land_ones by lia. rewrite !Z.mod_small by lia. reflexivity.
Qed.

 
Lemma fg_model : forall s cap null,
  sysm_file_get s cap null =
  (if null then 0 else zmin (sysm_file_size s) cap,
   if null then [] else if zmin (sysm_file_size s) cap =? 0 then [] else file_copy_out s 0 (zmin (sysm_file_size s) cap)).
Proof.
  intros s cap null. unfold sysm_file_get, sysm_file_size, zmin.
  set (x := if s_absent s then 0 else s_size s).
  replace (if x >? cap then cap else x) with (if x <? cap then x else cap)
    by (rewrite Z.gtb_ltb; destruct (Z.ltb_spec x cap); destruct (Z.ltb_spec cap x); lia).
  destruct null; reflexivity.
Qed.

 
Lemma fg_bytes_small : forall s n, sys_wf s -> 0 <= n <= 1048576 ->
  map (Z_to_bv 8) (file_copy_out s 0 n) = firstn (Z.to_nat n) (map (Z_to_bv 8) (s_bytes s)).
Proof.
  intros s n WF Hn. unfold file_copy_out, slice, zmin, FILE_MAX.
  replace (0 <? 1048576) with true by reflexivity.
  replace (1048576 - 0 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Z.sub_diag. cbn [Z.to_nat repeat skipn]. rewrite app_nil_r, map_firstn'. reflexivity.
Qed.

Lemma fg_bytes_big : forall s n, sys_wf s -> 1048576 < n ->
  map (Z_to_bv 8) (file_copy_out s 0 n) =
  map (Z_to_bv 8) (s_bytes s) ++ repeat (Z_to_bv 8 0) (Z.to_nat (n - 1048576)).
Proof.
  intros s n WF Hn. destruct WF as (LB & _). unfold file_copy_out, slice, zmin, FILE_MAX.
  replace (0 <? 1048576) with true by reflexivity.
  replace (1048576 - 0 <? n) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (1048576 - 0) with 1048576 by reflexivity. change (Z.to_nat 0) with 0%nat. cbn [skipn].
  replace (skipn 0 (s_bytes s)) with (s_bytes s) by reflexivity.
  rewrite firstn_all2 by (rewrite LB; unfold FILE_MAX; apply Nat.le_refl).
  rewrite map_app, map_repeat. reflexivity.
Qed.

 
Lemma fg_zero_last : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s2 a0 a1 a2 a3 a4 a5 a6 a7
    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (zs : list byte) (k j : Z),
  k - j < 4096 -> 0 <= j < k -> bv_unsigned buf + k <= 2 ^ 64 -> k < 2 ^ 64 ->
  rw_cells psegsUS m (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) zs] ->
  mem_inv psegsUS m ->
  (forall ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch [(bv_unsigned buf + j, bv_unsigned buf + k)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) (repeat (Z_to_bv 8 0) (Z.to_nat (k - j)))] ->
     evt psegsUS Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2' (Z_to_bv 64 k) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_file_get + 0x98))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 j) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 (Z_to_bv 64 k) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_file_get + 0x70))) fc None m (seg_rom psegsUS)).
Proof.
  intros until j. intros KJ JK KB K64 ZS MI K.
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  all: repeat (rewrite land_ones_id in KC by lia).
  2: { exfalso. lia. }
  lstep. lstep. lstep. lstep.
  eapply (memset_ZnPS Q m F fc) with (D := bv_unsigned buf + j) (n := k - j) (junk := zs).
  1-2: lia.
  1: exact ZS.
  1: exact MI.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC.
  fix_ret.
  lstep. lstep. if_cases KX; zify_cond KX.
  all: repeat (rewrite land_ones_id in KX by lia).
  + exfalso. lia.
  + replace (k - j + j) with k by lia.
    replace (bv_unsigned buf + j + (k - j)) with (bv_unsigned buf + k) in MU' by lia.
    eapply K; [exact MU' | exact WM' | exact MI' | exact DC].
Qed.

Lemma fg_zero_loop : forall (Q : machine_state -> Prop) (nn : nat) ra sp gp tp t0 t1 t2 s2 a0 a1 a2 a3 a4 a5 a6 a7
    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (zs : list byte) (k j : Z),
  k - j < 4096 * Z.of_nat nn -> 0 <= j < k -> bv_unsigned buf + k <= 2 ^ 64 -> k < 2 ^ 64 ->
  rw_cells psegsUS m (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) zs] ->
  mem_inv psegsUS m ->
  (forall ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch [(bv_unsigned buf + j, bv_unsigned buf + k)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) (repeat (Z_to_bv 8 0) (Z.to_nat (k - j)))] ->
     evt psegsUS Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2' (Z_to_bv 64 k) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_file_get + 0x98))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 j) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 (Z_to_bv 64 k) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_file_get + 0x70))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q nn. induction nn as [| nn IH]; intros until j; intros KJ JK KB K64 ZS MI K.
  { exfalso. cbn [Z.of_nat] in KJ. lia. }
  destruct (Z_lt_le_dec (k - j) 4096) as [KL4 | KG4].
  { eapply fg_zero_last; [exact KL4 | exact JK | exact KB | exact K64 | exact ZS | exact MI | exact K]. }
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  all: repeat (rewrite land_ones_id in KC by lia).
  - exfalso. lia.
  -  
    lstep. lstep. lstep. lstep. lstep.
    destruct (rw_cells_CB_split2 psegsUS m (bv_unsigned buf + j) (Z.to_nat (k - j)) zs 4096 ltac:(lia) ZS) as [Z1 Z2].
    eapply (memset_ZnPS Q m F fc) with (D := bv_unsigned buf + j) (n := 4096) (junk := firstn 4096 zs).
    1-2: lia.
    1: exact Z1.
    1: exact MI.
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC.
    pose proof (rw_cells_magree psegsUS _ m m' _ _ (magree_of_munch psegsUS _ m m' MU' WM') Z2) as Z2'.
    specialize (Z2' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
    replace (bv_unsigned buf + j + Z.of_nat 4096) with (bv_unsigned buf + (4096 + j)) in Z2' by lia.
    replace (Z.to_nat (k - j) - 4096)%nat with (Z.to_nat (k - (4096 + j))) in Z2' by lia.
    assert (MUc : munch [(bv_unsigned buf + j, bv_unsigned buf + k)] m m').
    { refine (munch_weaken _ _ m m' _ MU'). intros x [Hx _]. cbn [outside]. split; [lia | exact I]. }
    clear MU' Z1 Z2 ZS.
    fix_ret.
    lstep. lstep. if_cases KX; zify_cond KX.
    all: repeat (rewrite land_ones_id in KX by lia).
    +  
      eapply IH with (j := 4096 + j) (zs := skipn 4096 zs).
      1: (rewrite Nat2Z.inj_succ in KJ; lia).
      1-3: lia.
      1: exact Z2'.
      1: exact MI'.
      intros ra'' t0'' t1'' t2'' s2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' MU'' WM'' MI'' ZZ.
      pose proof (rw_cells_magree psegsUS _ m' m'' _ _ (magree_of_munch psegsUS _ m' m'' MU'' WM'') DC) as DC'.
      specialize (DC' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
      replace (bv_unsigned buf + (4096 + j)) with (bv_unsigned buf + j + Z.of_nat 4096) in ZZ by lia.
      pose proof (rw_cells_CB_merge2 psegsUS m'' (bv_unsigned buf + j) _ _ _ _ DC' ZZ) as ZM.
      rewrite <- repeat_app in ZM.
      replace (Z.to_nat 4096 + Z.to_nat (k - (4096 + j)))%nat with (Z.to_nat (k - j)) in ZM by lia.
      eapply K; [| exact (wmono_trans psegsUS _ _ _ WM' WM'') | exact MI'' | exact ZM].
      refine (munch_trans _ _ _ _ MUc (munch_weaken _ _ m' m'' _ MU'')).
      intros x [Hx _]. cbn [outside]. split; [lia | exact I].
    + replace (4096 + j) with k by lia.
      replace (Z.to_nat (k - j)) with (Z.to_nat 4096) in K by lia.
      eapply K; [exact MUc | exact WM' | exact MI' | exact DC].
Qed.

Lemma fg_n_eq2 : forall ab v, 0 <= v < 2 ^ 64 ->
  Z.land (Z.land (bv_unsigned (Z_to_bv 8 (b2z ab)) + -1) 18446744073709551615) v = if ab then 0 else v.
Proof. intros ab v Hv. rewrite <- (fg_n_eq ab v Hv). rewrite (land_ones_id v Hv). reflexivity. Qed.

 
Lemma fg_res : forall d nv, 0 <= d -> 0 <= nv < 2 ^ 64 ->
  Z.land (Z.land (Z.b2z (d <? 1) + -1) 18446744073709551615) nv = if d =? 0 then 0 else nv.
Proof.
  intros d nv Hd Hn. destruct (Z.eqb_spec d 0) as [E | E].
  - subst d. reflexivity.
  - replace (d <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    replace (0 + -1) with (-1) by lia. change 18446744073709551615 with (Z.ones 64).
    rewrite Z.land_m1_l, Z.land_comm, Z.land_ones by lia. apply Z.mod_small; lia.
Qed.

Lemma fg_cb0 : forall segs m A (junk : list byte), rw_cells segs m A [CB 0 junk] -> rw_cells segs m A [CB 0 []].
Proof.
  intros segs m A junk R. pose proof R as W. destruct W as [[W _] _]. cbn [cells_wf cell_wf] in W.
  destruct junk as [| b junk]; [exact R | destruct W as [W _]; cbn in W; discriminate W].
Qed.

Theorem tramp_sysm_file_getSU_spec : TrampSysStmtSU.tramp_sysm_file_getSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sysm_file_getSU_stmt, tramp_sysm_file_get_stmt. intros until junk. intros PRE -> HCAP DSTP.
  destruct (sysm_file_get s cap (bv_unsigned a0 =? 0)) as [r bs] eqn:MODEL.
  rewrite fg_model in MODEL. injection MODEL as ER EBS. subst r bs.
  set (nv := zmin (sysm_file_size s) cap) in *.
  assert (EN : nv = zmin (sysm_file_size s) cap) by reflexivity.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0. pose proof (conj SC I) as SCK.
  destruct SC as (CA & C1 & CT & CBY & CS & WF).
  apply rw_cells_app in C1 as [CSZ _].
  pose proof WF as WF0. destruct WF0 as (LB & _ & _ & _ & _ & _ & _ & _ & SZR & _).
  assert (LB' : length (s_bytes s) = 1048576%nat) by (rewrite LB; unfold FILE_MAX; exact to_nat_1M).
  assert (HNV : 0 <= nv < 2 ^ 64)
    by (rewrite EN; unfold zmin, sysm_file_size; destruct (s_absent s); destruct (_ <? cap); lia).
  pose proof (conj CA (conj CSZ (conj CBY I))) as KEEP. clear CA CSZ CBY CT CS.
  unfold SYS_END, PLAN_TAB in SEP.
  set (lf := if bv_unsigned a0 =? 0 then 0 else nv).
  assert (ELF : lf = if bv_unsigned a0 =? 0 then 0 else nv) by reflexivity.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp);
                          (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (bv_unsigned a0, bv_unsigned a0 + nv)]%Z m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + lf)]%Z m) as MUf.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU2.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold entry_ms.
  carve_frame 48%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep.
   
  match type of MU2 with munch ?W2 m ?mc =>
    destruct KEEP as (CA & CSZ & CBY & _);
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CA) as CA';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CSZ) as CSZ';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CBY) as CBY';
    assert (DSTm : bv_unsigned a0 <> 0 -> rw_cells psegsUS mc (bv_unsigned a0) [CB (Z.to_nat nv) junk] /\
                     buf_apart AddrUS.d_fabsent 48 (bv_unsigned a0) nv sp tp)
      by (intros A0; destruct (DSTP A0) as (DS & BA); split; [| exact BA];
          refine (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) DS _);
          intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [| exact I];
          unfold buf_apart in BA; destruct BA as [B0 | (_ & B1 & _)]; [rewrite B0 in Hx; cbn in Hx; lia | lia])
  end.
  specialize (CA' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (CSZ' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  match type of CSZ' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CSZ' end.
  specialize (CBY' ltac:(intros a Ha;
                         change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha;
                         rewrite Nat.add_0_r, of_nat_1M in Ha; unfold FBYTES in Ha; cbn [outside];
                         repeat split; try exact I; destruct SEP; lia)).
  match type of CBY' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CBY' end.
  clear CA CSZ CBY DSTP MU2.
   
  match goal with |- evt _ ?Q _ => match type of FR with rw_cells _ _ ?FA ?FC =>
  assert (CONT98 : forall (ra' t0' t1' t2' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' : word)
                          (m2 : word -> option byte),
    munch [(bv_unsigned sp - 48, bv_unsigned sp);
           (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
           (bv_unsigned a0, bv_unsigned a0 + nv)] m m2 ->
    munch [(bv_unsigned sp - 48, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + lf)] m m2 ->
    wmono psegsUS m m2 -> mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp + -48) ->
    rw_cells psegsUS m2 FA FC ->
    (bv_unsigned a0 <> 0 -> rw_cells psegsUS m2 (bv_unsigned a0)
                              [CB (Z.to_nat nv) (map (Z_to_bv 8) (if nv =? 0 then [] else file_copy_out s 0 nv))]) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' a0 s1' a0' a1' a2' a3' a4' a5' a6' a7'
                          s2' (Z_to_bv 64 nv) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                     F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_file_get + 0x98))) fc None m2 (seg_rom psegsUS)))
  end end.
  { intros ra' t0' t1' t2' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' m2 MUt MUft WMt MI2 ST2 FR2 DSTC.
    pose proof (bv_unsigned_in_range 64 a0) as AR. unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    lstep. lstep. lstep.
    rewrite ?(land_ones_id nv HNV), (fg_res (bv_unsigned a0) nv ltac:(lia) HNV).
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    release_frame FR2 ST2 (bv_unsigned sp).
    apply evt_done. unfold sys_post.
    do 15 eexists. split; [reflexivity |].
    split; [exact MUt |]. split; [exact WMt |]. split; [exact MI2 |]. split; [exact ST2 |].
    split.
    - apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MUft WMt)); [| exact (proj1 SCK)].
      intros x Hx; unfold PLAN_TAB, SYS_END in Hx; cbn [outside]; split; [destruct SEP; lia | split; [| exact I]].
      rewrite ELF. destruct (Z.eqb_spec (bv_unsigned a0) 0) as [A0 | A0]; [lia |].
      destruct (DSTm A0) as (_ & BA). unfold buf_apart, PLAN_TAB, SYS_END in BA.
      destruct BA as [B0 | (B1 & _ & _)]; [rewrite B0; lia | lia].
    - intros A0. replace (bv_unsigned a0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A0). exact (DSTC A0). }
   
  match goal with |- evt _ ?Q (MS _ _ _ _ _ ?mm _) =>
  assert (CONT3c : forall a2' : word,
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 a0 s1 a0 (Z_to_bv 64 cap) a2'
                          (Z_to_bv 64 (bv_unsigned (Z_to_bv 8 (b2z (s_absent s))) + -1)) a4 a5 a6 a7
                          s2 (Z_to_bv 64 nv) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_file_get + 0x3c))) fc None mm (seg_rom psegsUS)))
  end.
  { intros a2'.
    lstep. if_cases KD; zify_cond KD.
    -  
      eapply CONT98; [exact MU | exact MUf | exact WM | exact MI | exact ST | exact FR |].
      intros A0; exfalso; exact (A0 KD).
    - lstep. if_cases KN; zify_cond KN; rewrite ?(land_ones_id nv HNV) in KN.
      +  
        eapply CONT98; [exact MU | exact MUf | exact WM | exact MI | exact ST | exact FR |].
        intros A0. rewrite KN. cbn [Z.eqb map Z.to_nat]. destruct (DSTm A0) as (DS & _). rewrite KN in DS.
        exact (fg_cb0 _ _ _ _ DS).
      +  
        destruct (DSTm KD) as (DS & BA).
        pose proof (rw_CB_bytes_at _ _ _ _ _ DS) as DB. pose proof (Mem.bytes_at_bound _ _ _ _ DB) as DBB.
        pose proof DS as DW. destruct DW as [[DW _] _]. cbn [cells_wf cell_wf] in DW. destruct DW as [DLEN _].
        rewrite DLEN, Z2Nat.id in DBB by lia.
        pose proof (bv_unsigned_in_range 64 a0) as AR. unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
        unfold buf_apart, PLAN_TAB, SYS_END in BA.
        assert (LFN : lf = nv) by (rewrite ELF; replace (bv_unsigned a0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KD); reflexivity).
        match goal with |- evt _ ?Q (MS _ _ _ _ _ ?mm _) =>
        assert (CONT54 : forall c, c = zmin nv 1048576 ->
          evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 a0 (Z_to_bv 64 c) a0 (Z_to_bv 64 cap) a2'
                                (Z_to_bv 64 (bv_unsigned (Z_to_bv 8 (b2z (s_absent s))) + -1)) a4 a5 a6 a7
                                (Z_to_bv 64 1048576) (Z_to_bv 64 nv) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_file_get + 0x54))) fc None mm (seg_rom psegsUS)))
        end.
        { intros c EC.
          assert (HC : 0 < c <= 1048576 /\ c <= nv) by (rewrite EC; unfold zmin; destruct (Z.ltb_spec nv 1048576); lia).
          destruct (rw_cells_CB_split2 psegsUS _ _ (Z.to_nat nv) junk (Z.to_nat c) ltac:(lia) DS) as [D1 D2].
          destruct (rw_cells_CB_split2 psegsUS _ _ 1048576 _ (Z.to_nat c) (nat_1M_le c ltac:(lia)) CBY') as [F1 _].
          pose proof (rw_CB_bytes_at _ _ _ _ _ F1) as SRC.
          lstep. lstep. lstep. lstep. lstep.
          rewrite <- (Z_to_bv_unsigned_id a0).
          eapply (memcpy_ZnPS _ _ F fc) with (D := bv_unsigned a0) (n := c)
            (src := firstn (Z.to_nat c) (map (Z_to_bv 8) (s_bytes s))) (junk := firstn (Z.to_nat c) junk);
            [ lia | lia | lia | lia | lia | exact SRC
            | rewrite firstn_length_le; [lia | rewrite length_map, LB'; apply nat_1M_le; lia]
            | exact D1 | destruct BA as [B0 | (B1 & _ & _)]; [lia | lia] | exact MI | ].
          intros t0' t1' t2' a1' a2'' a3' a4' a5' a6' a7' t3' t4' t5' t6' mcp MUm WMm MIm DC SB.
          fix_ret. rewrite Z_to_bv_unsigned_id.
          pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
          pose proof (rw_cells_magree psegsUS _ _ mcp _ _ MG FR) as FR3;
            specialize (FR3 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [| exact I];
                                  destruct BA as [B0 | (_ & B2 & _)]; [lia | lia])).
          pose proof (rw_cells_magree psegsUS _ _ mcp _ _ MG D2) as D22;
            specialize (D22 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [lia | exact I])).
          assert (ST3 : stk psegsUS mcp lo (bv_unsigned sp + -48))
            by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
                intros x Hx; destruct (Z_lt_le_dec x (bv_unsigned a0)) as [L1' | L1'];
                [left; cbn [outside]; split; [lia | exact I] |];
                destruct (Z_lt_le_dec x (bv_unsigned a0 + c)) as [L2 | L2];
                [right; apply (rw_cells_mrd mcp _ _ x DC); cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; lia |
                 left; cbn [outside]; split; [lia | exact I]]).
          match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
          end end.
          match type of MUf with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUfw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; rewrite ?LFN;
                   try (replace (bv_unsigned a0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KD));
                   repeat split; try exact I; lia)
          end end.
          pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
          pose proof (munch_trans _ _ _ _ MUf MUfw) as MUft.
          pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
          clear MUw MUfw MG.
          lstep. lstep. if_cases KL; zify_cond KL; rewrite ?(land_ones_id nv HNV) in KL.
          -  
            assert (ECN : c = nv) by (rewrite EC; unfold zmin; destruct (Z.ltb_spec nv 1048576); lia).
            eapply CONT98; [exact MUt | exact MUft | exact WMt | exact MIm | exact ST3 | exact FR3 |].
            intros _. replace (nv =? 0) with false by (symmetry; apply Z.eqb_neq; exact KN).
            rewrite (fg_bytes_small s nv WF ltac:(lia)). rewrite <- ECN. exact DC.
          -  
            assert (EC1 : c = 1048576) by (rewrite EC; unfold zmin; destruct (Z.ltb_spec nv 1048576); lia).
            replace (Z.to_nat nv - Z.to_nat c)%nat with (Z.to_nat (nv - c)) in D22 by lia.
            rewrite Z2Nat.id in D22 by lia.
            eapply (fg_zero_loop _ (Z.to_nat ((nv - c) / 4096 + 1))) with (buf := a0) (zs := skipn (Z.to_nat c) junk) (k := nv) (j := c).
            1: (rewrite Z2Nat.id by (apply Z.add_nonneg_nonneg; [apply Z.div_pos; lia | lia]); Z.div_mod_to_equations; lia).
            1-3: lia.
            1: exact D22.
            1: exact MIm.
            intros ra'' t0'' t1'' t2'' s2'' a0'' a1'' a2''' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' mz MUz WMz MIz ZZ.
            pose proof (magree_of_munch psegsUS _ _ _ MUz WMz) as MGz.
            pose proof (rw_cells_magree psegsUS _ _ mz _ _ MGz FR3) as FR4;
              specialize (FR4 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [| exact I];
                                    destruct BA as [B0 | (_ & B2 & _)]; [lia | lia])).
            pose proof (rw_cells_magree psegsUS _ _ mz _ _ MGz DC) as DC4;
              specialize (DC4 ltac:(intros x Hx; cbn [cells_size csize] in Hx; rewrite Nat.add_0_r, Z2Nat.id in Hx by lia;
                                    cbn [outside]; split; [lia | exact I])).
            assert (ST4 : stk psegsUS mz lo (bv_unsigned sp + -48))
              by (eapply stk_transport_mrd; [exact ST3 | exact MUz | exact WMz |];
                  intros x Hx; destruct (Z_lt_le_dec x (bv_unsigned a0 + c)) as [L1' | L1'];
                  [left; cbn [outside]; split; [lia | exact I] |];
                  destruct (Z_lt_le_dec x (bv_unsigned a0 + nv)) as [L2 | L2];
                  [right; apply (rw_cells_mrd mz _ _ x ZZ); cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; lia |
                   left; cbn [outside]; split; [lia | exact I]]).
            match type of MUt with munch ?W ?ma ?mb => match type of MUz with munch _ _ ?mc =>
              assert (MUw : munch W mb mc)
                by (refine (munch_weaken _ _ _ _ _ MUz); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
            end end.
            match type of MUft with munch ?W ?ma ?mb => match type of MUz with munch _ _ ?mc =>
              assert (MUfw : munch W mb mc)
                by (refine (munch_weaken _ _ _ _ _ MUz); intros x Hx; cbn [outside] in Hx |- *; rewrite ?LFN;
                   try (replace (bv_unsigned a0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KD));
                   repeat split; try exact I; lia)
            end end.
            eapply CONT98; [exact (munch_trans _ _ _ _ MUt MUw) | exact (munch_trans _ _ _ _ MUft MUfw)
                           | exact (wmono_trans psegsUS _ _ _ WMt WMz) | exact MIz | exact ST4 | exact FR4 |].
            intros _. replace (nv =? 0) with false by (symmetry; apply Z.eqb_neq; exact KN).
            rewrite (fg_bytes_big s nv WF ltac:(lia)).
            replace (bv_unsigned a0 + c) with (bv_unsigned a0 + Z.of_nat (Z.to_nat c)) in ZZ by (rewrite Z2Nat.id; lia).
            pose proof (rw_cells_CB_merge2 psegsUS mz _ _ _ _ _ DC4 ZZ) as ZM.
            rewrite EC1, to_nat_1M in ZM.
            rewrite (firstn_all2 (n := 1048576%nat) (map (Z_to_bv 8) (s_bytes s))) in ZM
              by (rewrite length_map, LB'; apply Nat.le_refl).
            replace (1048576 + Z.to_nat (nv - 1048576))%nat with (Z.to_nat nv) in ZM
              by (apply Nat2Z.inj; rewrite Nat2Z.inj_add, of_nat_1M, !Z2Nat.id by lia; lia).
            exact ZM. }
         
        lstep. lstep. lstep. if_cases KM; zify_cond KM; rewrite ?(land_ones_id nv HNV) in KM.
        * apply CONT54. unfold zmin. replace (nv <? 1048576) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
        * lstep. apply CONT54. unfold zmin. replace (nv <? 1048576) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
  lstep. lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
  - lstep. lstep.
    first [rewrite (fg_n_eq (s_absent s) (s_size s) SZR) | rewrite (fg_n_eq2 (s_absent s) (s_size s) SZR)].
    replace (if s_absent s then 0 else s_size s) with nv
      by (rewrite EN; unfold zmin, sysm_file_size; rewrite ?(land_ones_id _ SZR) in K;
          destruct (s_absent s); destruct (Z.ltb_spec 0 cap); destruct (Z.ltb_spec (s_size s) cap); lia).
    apply CONT3c.
  - lstep. lstep. lstep.
    first [rewrite (fg_n_eq2 (s_absent s) cap HCAP) | rewrite (fg_n_eq (s_absent s) cap HCAP)].
    replace (if s_absent s then 0 else cap) with nv
      by (rewrite EN; unfold zmin, sysm_file_size; rewrite ?(land_ones_id _ SZR) in K;
          destruct (s_absent s); destruct (Z.ltb_spec 0 cap); destruct (Z.ltb_spec (s_size s) cap); lia).
    apply CONT3c.
Qed.
