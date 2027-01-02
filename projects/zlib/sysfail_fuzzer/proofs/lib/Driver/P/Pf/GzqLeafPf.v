(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzqStmtPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP F_tramp_sys_lseek.
Open Scope Z_scope.



#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

 
 
 
 
Local Lemma sx32_int32 : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v H. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Theorem gzeof_stmtPS_proof : GzqStmtPS.gzeof_stmtPS.
Proof.
  unfold GzqStmtPS.gzeof_stmtPS. intros Q p mode past m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
    x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI HP K.
  destruct HP as [-> | (P0 & P1 & IM & IP & CM & CP)].
  -  
    zstep. br_t Br. zstep. exact (K x11 x12).
  -  
    zstep. br_f Br. zstep. zstep. zstep. zstep.
    rewrite (sx32_int32 mode IM).
    destruct (Z.eqb_spec mode 7247) as [E | E].
    +  
      br_f Br2. zstep. zstep. rewrite (sx32_int32 past IP).
      replace (Z_to_bv 64 past) with (Z_to_bv 64 (gzeof_val p mode past))
        by (unfold gzeof_val, GZ_READ; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite E; reflexivity).
      exact (K (Z_to_bv 64 mode) (Z_to_bv 64 7247)).
    +  
       
      br_t_by Br2 ltac:(unfold gz_s32 in IM; Z.div_mod_to_equations; lia).
      zstep. zstep.
      match goal with |- ?G => idtac "PROBE-OTHER-RET" G end.
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (gzeof_val p mode past))
        by (unfold gzeof_val, GZ_READ; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite (proj2 (Z.eqb_neq mode 7247)) by exact E;
            reflexivity).
      exact (K (Z_to_bv 64 mode) (Z_to_bv 64 7247)).
Qed.

 
 
 
 
Local Ltac brtac := unfold gz_s32 in *; Z.div_mod_to_equations; lia.

Theorem gzerror_stmtPS_proof : GzqStmtPS.gzerror_stmtPS.
Proof.
  unfold GzqStmtPS.gzerror_stmtPS. intros Q p q mode err msg m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19
    x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI HP HQ KN KS.
  destruct HP as [-> | (P0 & P1 & IM & IE & IG & CM & CE & CG)].
  {  
    zstep. br_t Br. zstep. exact (KN (Z_to_bv 64 q) x12 x13 eq_refl). }
   
  assert (J2 : forall (m1 : word -> option byte) (y13 : word),
      rw_cells psegsS m1 (p + 128) [C8 (Z_to_bv 64 msg)] -> gz_mode_ok mode = true ->
      (forall y11 y12 y13' : word,
         evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                                 (Z_to_bv 64 (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg)) y11 y12 y13'
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (ret_pc x1) fc None m1 (seg_rom psegsS))) ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 q) (Z_to_bv 64 err) y13
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrPS.f_gzerror + 0x2c))) fc None m1 (seg_rom psegsS))).
  { intros m1 y13 CG1 OK K'. zstep. zstep.
    destruct (Z.eqb_spec err (-4)) as [E4 | E4].
    -  
      br_f_by Br4 ltac:(brtac). zstep. zstep. zstep.
      assert (GR : gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg = AddrPS.a_gzerror_1)
        by (unfold gzerror_ret; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK, E4; reflexivity).
      rewrite GR in K'. exact (K' _ _ _).
    - br_t_by Br4 ltac:(brtac). zstep. zstep.
      destruct (Z.eqb_spec msg 0) as [M0 | M0].
      +  
        br_f_by Br5 ltac:(brtac). zstep. zstep. zstep.
        assert (GR : gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg = AddrPS.a_gzerror_2)
          by (unfold gzerror_ret; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK, M0;
              rewrite (proj2 (Z.eqb_neq err (-4))) by exact E4; reflexivity).
        rewrite GR in K'. exact (K' _ _ _).
      +  
        br_t_by Br5 ltac:(brtac). zstep.
        assert (GR : gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg = msg)
          by (unfold gzerror_ret; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK;
              rewrite (proj2 (Z.eqb_neq err (-4))) by exact E4; rewrite (proj2 (Z.eqb_neq msg 0)) by exact M0; reflexivity).
        rewrite GR in K'. exact (K' _ _ _). }
   
  assert (J : forall y13 : word, gz_mode_ok mode = true ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 q) (Z_to_bv 64 mode) y13
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrPS.f_gzerror + 0x20))) fc None m (seg_rom psegsS))).
  { intros y13 OK. zstep. rewrite (sx32_int32 err IE). zstep.
    destruct HQ as [-> | (Q0 & Q1 & (w & CQ) & QD)].
    -  
      br_t Br6. apply (J2 m y13 CG OK). intros y11 y12 y13'. apply KN.
      unfold gzerror_stores. rewrite OK. rewrite Bool.andb_true_r. cbn [negb Z.eqb]. apply Bool.andb_false_r.
    -  
      br_f_by Br6 ltac:(brtac).
      pose proof (munch_refl [(q, q + 4)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
      zstep.
      apply (J2 _ y13 CG OK). intros y11 y12 y13'. eapply KS; [| exact CQ | exact MU | exact WM | exact MI].
      unfold gzerror_stores. rewrite (proj2 (Z.eqb_neq p 0)) by lia. rewrite OK.
      rewrite (proj2 (Z.eqb_neq q 0)) by lia. reflexivity. }
   
  zstep. br_f_by Br ltac:(brtac). zstep. rewrite (sx32_int32 mode IM). zstep. zstep. zstep.
  destruct (Z.eqb_spec mode 31153) as [EW | EW].
  - br_t_by Br2 ltac:(brtac). apply J. unfold gz_mode_ok, GZ_READ, GZ_WRITE. rewrite EW. reflexivity.
  - br_f_by Br2 ltac:(brtac). zstep. zstep. zstep.
    destruct (Z.eqb_spec mode 7247) as [ER | ER].
    + br_f_by Br3 ltac:(brtac). apply J. unfold gz_mode_ok, GZ_READ, GZ_WRITE. rewrite ER. reflexivity.
    +  
      br_t_by Br3 ltac:(brtac). zstep. zstep.
      assert (NO : gz_mode_ok mode = false)
        by (unfold gz_mode_ok, GZ_READ, GZ_WRITE; rewrite (proj2 (Z.eqb_neq mode 7247)) by exact ER;
            rewrite (proj2 (Z.eqb_neq mode 31153)) by exact EW; reflexivity).
      assert (GR : gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg = 0)
        by (unfold gzerror_ret; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite NO; reflexivity).
      rewrite GR in KN. apply KN.
      unfold gzerror_stores. rewrite NO. rewrite Bool.andb_false_r. apply Bool.andb_false_l.
Qed.

 
 
 
Theorem gztell_stmtPS_proof : GzqStmtPS.gztell_stmtPS.
Proof.
  unfold GzqStmtPS.gztell_stmtPS. intros Q p mode past pos skip m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI HP K.
  destruct HP as [-> | (P0 & P1 & IM & IP & BP & BS & CP & CM & CA & CS)].
  {  
    zstep. zstep. br_t Br. zstep. zstep. exact (K _ x12 x13). }
   
  assert (J : forall y13 : word, gz_mode_ok mode = true ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) (Z_to_bv 64 mode) y13
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrPS.f_gztell + 0x24))) fc None m (seg_rom psegsS))).
  { intros y13 OK. zstep. rewrite (sx32_int32 past IP). zstep. zstep.
    destruct (Z.eqb_spec past 0) as [E0 | E0].
    -  
      br_t_by Br3 ltac:(brtac). zstep. zstep. zstep. zstep.
      replace (Z_to_bv 64 (skip + pos)) with (Z_to_bv 64 (gztell_val p mode past pos skip))
        by (f_equal; unfold gztell_val; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK, E0; cbn; lia).
      exact (K _ _ _).
    -  
      br_f_by Br3 ltac:(brtac). zstep. zstep. zstep. zstep. zstep.
      replace (Z_to_bv 64 (0 + pos)) with (Z_to_bv 64 (gztell_val p mode past pos skip))
        by (f_equal; unfold gztell_val; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK;
            rewrite (proj2 (Z.eqb_neq past 0)) by exact E0; cbn; lia).
      exact (K _ _ _). }
   
  zstep. zstep. br_f_by Br ltac:(brtac). zstep. rewrite (sx32_int32 mode IM). zstep. zstep. zstep.
  destruct (Z.eqb_spec mode 31153) as [EW | EW].
  - br_t_by Br2 ltac:(brtac). apply J. unfold gz_mode_ok, GZ_READ, GZ_WRITE. rewrite EW. reflexivity.
  - br_f_by Br2 ltac:(brtac). zstep. zstep. zstep.
    destruct (Z.eqb_spec mode 7247) as [ER | ER].
    + br_f_by Br3 ltac:(brtac). apply J. unfold gz_mode_ok, GZ_READ, GZ_WRITE. rewrite ER. reflexivity.
    +  
      br_t_by Br3 ltac:(brtac). zstep. zstep.
      assert (NO : gz_mode_ok mode = false)
        by (unfold gz_mode_ok, GZ_READ, GZ_WRITE; rewrite (proj2 (Z.eqb_neq mode 7247)) by exact ER;
            rewrite (proj2 (Z.eqb_neq mode 31153)) by exact EW; reflexivity).
      replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 (gztell_val p mode past pos skip))
        by (f_equal; unfold gztell_val; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite NO; reflexivity).
      exact (K _ _ _).
Qed.

 
 
 
 
Local Lemma zx32_u32 : forall v, 0 <= v < 2 ^ 32 -> bv_unsigned (zx32 (Z_to_bv 64 v)) = v.
Proof.
  intros v H. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.


 
Local Lemma disjoint_from_sub : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [| [lo hi] W IH]; cbn; [auto|]. intros a n a' n' [H1 H2] Ha Hb. split; [lia | eapply IH; eauto].
Qed.

Local Lemma cells_size_mapC4 : forall l : list Z, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat.
Proof. induction l as [| v l IH]; cbn [map cells_size csize length]; [reflexivity | rewrite IH; lia]. Qed.

Local Lemma cells_size_desc : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat.
Proof.
  induction l as [| d l IH]; cbn [map concat length]; [reflexivity |].
  rewrite cells_size_app, IH. unfold TrampSysStmt.desc_cells. cbn [cells_size csize]. lia.
Qed.

 
Local Lemma cells_size_CB1 : forall n bs, cells_size [CB n bs] = n.
Proof. intros n bs. cbn [cells_size csize]. lia. Qed.
Local Lemma Z_of_nat_1M : Z.of_nat 1048576 = 1048576.
Proof. vm_compute. reflexivity. Qed.
Local Lemma Z_of_nat_4K : Z.of_nat 4096 = 4096.
Proof. vm_compute. reflexivity. Qed.
Local Lemma Z_of_nat_1536 : Z.of_nat 1536 = 1536.
Proof. vm_compute. reflexivity. Qed.



Local Lemma sys_cells_munch : forall segs B W m m' s,
  TrampSysStmt.sys_cells segs B m s -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (TrampSysStmt.PLAN_TAB B) (TrampSysStmt.SYS_END B - TrampSysStmt.PLAN_TAB B) ->
  TrampSysStmt.sys_cells segs B m' s.
Proof.
  intros segs B W m m' s SC MU WM D.
  apply (SysCellsP.sys_cells_magree segs B _ m m' s (DrvAgree.magree_of_munch segs W m m' MU WM));
    [| exact SC].
  intros a Ha. exact (Frame.disjoint_outside W (TrampSysStmt.PLAN_TAB B)
    (TrampSysStmt.SYS_END B - TrampSysStmt.PLAN_TAB B) a D ltac:(lia)).
Qed.

Section W.
  Hypothesis LSEEK : TrampSysStmt.tramp_sys_lseek_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_lseek.

  Local Theorem gzoffset_walk : GzqStmtPS.gzoffset_stmtPS.
  Proof.
    unfold GzqStmtPS.gzoffset_stmtPS. intros Q p mode fd avail m F fc s errv lo x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16
      x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI HP SC ER ST SL TP S1 S2 S3 S4 KN KC.
    unfold GZOFF_DEPTH in *.
    pose proof ST as (LO0 & SPH & _).
     
    assert (C16 : lo <= bv_unsigned x2 - Z.of_nat 16) by (change (Z.of_nat 16) with 16; lia).
    destruct (stk_carve psegsS m lo (bv_unsigned x2) 16 ST C16) as [ST16 (junk & FRJ)].
    change (Z.of_nat 16) with 16 in ST16, FRJ.
    replace (bv_unsigned x2 - 16) with (bv_unsigned x2 + -16) in ST16, FRJ by lia.
    pose proof (rw_cells_split_CB psegsS m (bv_unsigned x2 + -16) [] 16 junk [] [8; 8]%nat FRJ ltac:(reflexivity)) as FR.
    cbn [mk_CB_cells app] in FR. clear FRJ.
    pose proof (munch_refl [(bv_unsigned x2 - 32, bv_unsigned x2); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent);
                            (errno_addr x4, errno_addr x4 + 4)] m) as MUC.
    pose proof (munch_refl [(bv_unsigned x2 - 16, bv_unsigned x2)] m) as MUN.
    pose proof (wmono_refl psegsS m) as WM.
    destruct HP as [-> | (P0 & P1 & IM & IF & IA & CM & CA)].
    {  
      zstep. zstep. zstep. zstep. zstep. zstep. br_t Br. zstep. zstep. zstep. zstep.
      eapply KN; [reflexivity | exact MUN | exact WM | exact MI | exact ST]. }
    

    zstep. zstep. zstep. zstep. zstep. zstep. br_f_by Br ltac:(brtac).
    match goal with |- evt _ _ (MS _ _ _ _ _ ?M _) => rename M into mf end.
    assert (SCf : TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent mf s).
    { eapply sys_cells_munch; [exact SC | exact MUN | exact WM |]. cbn. split; [| exact I]. lia. }
     
    assert (J : forall y11 y12 : word, gz_mode_ok mode = true ->
        evt psegsS Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2 + -16)) x3 x4 x5 x6 x7 (Z_to_bv 64 p) x9 (Z_to_bv 64 (-1)) y11 y12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (Z_to_bv 64 (addr! (AddrPS.f_gzoffset + 0x34))) fc None mf (seg_rom psegsS))).
    { intros y11 y12 OK. zstep. rewrite (sx32_int32 fd IF). zstep. zstep. zstep.
      destruct (SysState.sys_lseek s (bv_unsigned errv) fd 0 1) as [[r e'] s'] eqn:LS.
      pose proof (sys_lseek_r_range s (bv_unsigned errv) fd 0 1) as RR. rewrite LS in RR. cbn [fst] in RR.
      pose proof (LSEEK (Z_to_bv 64 (addr! (AddrPS.f_gzoffset + 0x44))) (Z_to_bv 64 (bv_unsigned x2 + -16)) x3 x4 x5 x6 x7
                    (Z_to_bv 64 p) x9 (Z_to_bv 64 fd) (Z_to_bv 64 0) (Z_to_bv 64 1) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                    x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc mf s errv fd 0 1 lo) as L1.
      rewrite LS in L1. cbv beta iota in L1.
      rewrite (unsigned_lit (bv_unsigned x2 + -16)) in L1 by lia.
      unfold TrampSysStmt.LSEEK_DEPTH in L1.
      eapply evt_cut.
      { apply L1; try reflexivity; try (unfold gz_s32 in *; lia); try assumption; lia. }
      intros ms' POST. unfold TrampSysStmt.tramp_sys_lseek_post in POST.
      destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 &
                        ST2 & SC' & ER').
      rewrite (unsigned_lit (bv_unsigned x2 + -16)) in MU2, ST2 by lia.
      rewrite (ret_pc_even (addr! (AddrPS.f_gzoffset + 0x44))) by lia.
      

      assert (EPT : TrampSysStmt.PLAN_TAB AddrPS.d_fabsent = AddrPS.d_fabsent - 1054208) by reflexivity.
      assert (ESE : TrampSysStmt.SYS_END AddrPS.d_fabsent = AddrPS.d_fabsent + 1624) by reflexivity.
      assert (ELD : TrampSysStmt.LSEEK_DEPTH = 16) by reflexivity.
       
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned x2 + -16) [C8 x8; C8 x1]).
      { eapply rw_cells_transport; [eassumption | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize]. lia. }
      assert (CM2 : rw_cells psegsS m2 (p + 24) [C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 fd)]).
      { eapply rw_cells_transport; [eassumption | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize]. lia. }
      assert (CA2 : rw_cells psegsS m2 (p + 144) [C4 (Z_to_bv 64 avail)]).
      { eapply rw_cells_transport; [eassumption | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize]. lia. }
      assert (MUT : munch [(bv_unsigned x2 - 32, bv_unsigned x2); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent);
                           (errno_addr x4, errno_addr x4 + 4)] m m2).
      { eapply munch_trans; [eassumption |]. eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn [outside].
        intros a Ha. lia. }
      assert (WMT : wmono psegsS m m2) by (eapply wmono_trans; eassumption).
      assert (STT : stk psegsS m2 lo (bv_unsigned x2)).
      { eapply stk_merge; [exact ST2 | | lia]. pose proof (stk_of_rw_cells psegsS m2 _ _ FR2) as SF.
        replace (bv_unsigned x2 + -16 + Z.of_nat (cells_size [C8 x8; C8 x1])) with (bv_unsigned x2) in SF
          by (cbn [cells_size csize]; lia).
        exact SF. }
      try rewrite LS in KC. cbv beta iota in KC.
      assert (CALLS : gzoffset_calls p mode = true)
        by (unfold gzoffset_calls; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK; reflexivity).
       
      zstep. zstep. zstep.
      destruct (Z.eqb_spec r (-1)) as [R1 | R1].
      - br_t_by Br4 ltac:(brtac). zstep. zstep. zstep. zstep.
        replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 (gzoffset_val p mode avail r))
          by (f_equal; unfold gzoffset_val; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK, R1; reflexivity).
        eapply KC; [exact CALLS | exact MUT | exact WMT | exact MI2 | exact STT | exact SC' | exact ER'].
      - br_f_by Br4 ltac:(brtac). zstep. rewrite (sx32_int32 mode IM). zstep. zstep. zstep. zstep.
        destruct (Z.eqb_spec mode 7247) as [ER7 | ER7].
        +  
          br_f_by Br5 ltac:(brtac). zstep. zstep. zstep. zstep. zstep. zstep.
          rewrite (zx32_u32 avail IA).
          replace (Z_to_bv 64 (r - avail)) with (Z_to_bv 64 (gzoffset_val p mode avail r))
            by (f_equal; unfold gzoffset_val; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK;
                rewrite (proj2 (Z.eqb_neq r (-1))) by exact R1; rewrite ER7; reflexivity).
          eapply KC; [exact CALLS | exact MUT | exact WMT | exact MI2 | exact STT | exact SC' | exact ER'].
        +  
          br_t_by Br5 ltac:(brtac). zstep. zstep. zstep. zstep.
          replace (Z_to_bv 64 r) with (Z_to_bv 64 (gzoffset_val p mode avail r))
            by (f_equal; unfold gzoffset_val; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK;
                rewrite (proj2 (Z.eqb_neq r (-1))) by exact R1; unfold GZ_READ;
                rewrite (proj2 (Z.eqb_neq mode 7247)) by exact ER7; reflexivity).
          eapply KC; [exact CALLS | exact MUT | exact WMT | exact MI2 | exact STT | exact SC' | exact ER']. }
     
    zstep. rewrite (sx32_int32 mode IM). zstep. zstep. zstep.
    destruct (Z.eqb_spec mode 31153) as [EW | EW].
    - br_t_by Br2 ltac:(brtac). apply J. unfold gz_mode_ok, GZ_READ, GZ_WRITE. rewrite EW. reflexivity.
    - br_f_by Br2 ltac:(brtac). zstep. zstep. zstep.
      destruct (Z.eqb_spec mode 7247) as [ER7 | ER7].
      + br_f_by Br3 ltac:(brtac). apply J. unfold gz_mode_ok, GZ_READ, GZ_WRITE. rewrite ER7. reflexivity.
      +  
        br_t_by Br3 ltac:(brtac). zstep. zstep. zstep. zstep.
        assert (NO : gz_mode_ok mode = false)
          by (unfold gz_mode_ok, GZ_READ, GZ_WRITE; rewrite (proj2 (Z.eqb_neq mode 7247)) by exact ER7;
              rewrite (proj2 (Z.eqb_neq mode 31153)) by exact EW; reflexivity).
        eapply KN; [unfold gzoffset_calls; rewrite NO; apply Bool.andb_false_r | exact MUN | exact WM | exact MI | exact ST].
  Qed.
End W.

Theorem gzoffset_stmtPS_proof : GzqStmtPS.gzoffset_stmtPS.
Proof. exact (gzoffset_walk F_tramp_sys_lseek.tramp_sys_lseek_spec). Qed.
