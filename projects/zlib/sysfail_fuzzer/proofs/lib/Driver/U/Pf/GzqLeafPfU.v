(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzqStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_tramp_sys_lseek.
Import ListNotations.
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

Local Ltac brtac := unfold gz_s32 in *; Z.div_mod_to_equations; lia.

 
 
 
Local Lemma land7_mod8U : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.
Local Lemma land3_mod4U : forall q, 0 <= q -> q mod 4 = 0 -> Z.land q 3 = 0.
Proof. intros q H0 H4. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H4. Qed.
 
Local Lemma lxs64 : forall a, - 2 ^ 63 <= a < 2 ^ 63 ->
  Z.lxor (a mod 18446744073709551616) 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a Ha. change 18446744073709551616 with (2 ^ 64). change 9223372036854775808 with (2 ^ 63).
  rewrite zb_lxor_sign by (apply Z.mod_pos_bound; lia). rewrite Zplus_mod_idemp_l. apply Z.mod_small. lia.
Qed.
Local Lemma lxs64p : forall a, 0 <= a < 2 ^ 63 -> Z.lxor a 9223372036854775808 = a + 9223372036854775808.
Proof. intros a Ha. change 9223372036854775808 with (2 ^ 63). apply zb_lxor_pow2_small; lia. Qed.
 
Local Lemma ovf_same64 : forall pos skip,
  (pos + skip + 9223372036854775808 <? pos + 9223372036854775808) = (skip + 9223372036854775808 <? 9223372036854775808).
Proof.
  intros pos skip. destruct (Z.ltb_spec (pos + skip + 9223372036854775808) (pos + 9223372036854775808));
    destruct (Z.ltb_spec (skip + 9223372036854775808) 9223372036854775808); lia.
Qed.
 
Local Lemma ovf_sub64 : forall r a,
  (9223372036854775808 <? a + 9223372036854775808) = (r + - a + 9223372036854775808 <? r + 9223372036854775808).
Proof.
  intros r a. destruct (Z.ltb_spec 9223372036854775808 (a + 9223372036854775808));
    destruct (Z.ltb_spec (r + - a + 9223372036854775808) (r + 9223372036854775808)); lia.
Qed.

 
 
 
Theorem gzeof_stmtSU_proof : GzqStmtSU.gzeof_stmtSU.
Proof.
  unfold GzqStmtSU.gzeof_stmtSU. intros Q p mode past m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19
    x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI PRE K.
  destruct PRE as [P0|((P1 & P2 & MO & PA & CM & CP) & PT1 & PT2)].
  -  
    subst p. zstep. br_t B0. try clear B0. zstep. exact (K x11 x12).
  - unfold gz_s32 in MO, PA.
     
    zstep. br_f B0. try clear B0.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    zstep. zstep. br_f B1. try clear B1.
     
    zstep. rewrite (sx32_small mode) by lia || idtac.
    zstep. zstep. zstep.
    destruct (Z.eq_dec mode GZ_READ) as [MR|MNR].
    + assert (GV : gzeof_val p mode past = past)
        by (unfold gzeof_val; destruct (Z.eqb_spec p 0); [lia|]; rewrite MR; reflexivity).
      rewrite GV in K. unfold GZ_READ in MR. br_f B2. try clear B2.
       
      zstep. rewrite (sx32_small past) by lia || idtac.
      zstep. apply K.
    + assert (GV : gzeof_val p mode past = 0)
        by (unfold gzeof_val; destruct (Z.eqb_spec p 0); [lia|]; destruct (Z.eqb_spec mode GZ_READ); [contradiction| reflexivity]).
      rewrite GV in K. unfold GZ_READ in MNR. br_t B2. try clear B2.
       
      zstep. zstep. apply K.
Qed.

 
 
 
Local Lemma gzt_v0 : forall p mode pos skip, p <> 0 -> gz_mode_ok mode = true -> gztell_val p mode 0 pos skip = pos + skip.
Proof. intros p mode pos skip H0 H1. unfold gztell_val. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1. reflexivity. Qed.
Local Lemma gzt_vp : forall p mode past pos skip, p <> 0 -> gz_mode_ok mode = true -> past <> 0 ->
  gztell_val p mode past pos skip = pos.
Proof.
  intros p mode past pos skip H0 H1 H2. unfold gztell_val. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1.
  destruct (Z.eqb_spec past 0); [lia|]. cbn. lia.
Qed.
Local Lemma gzt_vbad : forall p mode past pos skip, gz_mode_ok mode = false -> gztell_val p mode past pos skip = -1.
Proof. intros p mode past pos skip H. unfold gztell_val. rewrite H. destruct (p =? 0); reflexivity. Qed.

Theorem gztell_stmtSU_proof : GzqStmtSU.gztell_stmtSU.
Proof.
  unfold GzqStmtSU.gztell_stmtSU. intros Q p mode past pos skip m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI PRE K.
  destruct PRE as [P0|((P1 & P2 & MO & PA & POS & SKP & CPOS & CM & CP & CS) & (PT1 & PT2) & B1 & B2)].
  -  
    subst p. change (gztell_val 0 mode past pos skip) with (-1) in K.
    zstep. zstep. zstep. br_t B0. try clear B0. zstep. apply K.
  - unfold gz_s32 in MO, PA. unfold GzBoundS.GZ_OFF_MAX in B1.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    zstep. zstep. zstep. br_f B0. try clear B0.
     
    zstep. zstep. br_f B0. try clear B0.
     
    zstep. rewrite (sx32_small mode) by lia || idtac. zstep. zstep. zstep.
    destruct (Z.eq_dec mode GZ_WRITE) as [MW|MNW].
    + assert (MOK : gz_mode_ok mode = true) by (rewrite MW; reflexivity).
      unfold GZ_WRITE in MW. br_t B0. try clear B0.
       
      zstep. rewrite (sx32_small past) by lia || idtac. zstep. zstep.
      destruct (Z.eq_dec past 0) as [PZ|PNZ].
      * subst past. rewrite (gzt_v0 p mode pos skip) in K by (assumption || lia).
        br_t B0. try clear B0.
         
        zstep. zstep. zstep. zstep. zstep.
        rewrite !lxs64 by lia. rewrite ovf_same64.
        br_t B0. try clear B0. zstep. apply K.
      * rewrite (gzt_vp p mode past pos skip) in K by (assumption || lia).
        br_f B0. try clear B0.
         
        zstep. zstep. zstep. zstep.
        rewrite !Z.ltb_irrefl.
        br_f B0. try clear B0. zstep. apply K.
    + destruct (Z.eq_dec mode GZ_READ) as [MR|MNR].
      * assert (MOK : gz_mode_ok mode = true) by (rewrite MR; reflexivity).
        unfold GZ_WRITE in MNW. unfold GZ_READ in MR. br_f B0. try clear B0.
         
        zstep. zstep. zstep. br_f B0. try clear B0.
        zstep. rewrite (sx32_small past) by lia || idtac. zstep. zstep.
        destruct (Z.eq_dec past 0) as [PZ|PNZ].
        -- subst past. rewrite (gzt_v0 p mode pos skip) in K by (assumption || lia).
           br_t B0. try clear B0.
           zstep. zstep. zstep. zstep. zstep.
           rewrite !lxs64 by lia. rewrite ovf_same64.
           br_t B0. try clear B0. zstep. apply K.
        -- rewrite (gzt_vp p mode past pos skip) in K by (assumption || lia).
           br_f B0. try clear B0.
           zstep. zstep. zstep. zstep.
           rewrite !Z.ltb_irrefl.
           br_f B0. try clear B0. zstep. apply K.
      * assert (MOK : gz_mode_ok mode = false)
          by (unfold gz_mode_ok; destruct (Z.eqb_spec mode GZ_READ); [contradiction|];
              destruct (Z.eqb_spec mode GZ_WRITE); [contradiction|]; reflexivity).
        rewrite (gzt_vbad p mode past pos skip MOK) in K.
        unfold GZ_WRITE in MNW. unfold GZ_READ in MNR. br_f B0. try clear B0.
         
        zstep. zstep. zstep. br_t B0. try clear B0. zstep. apply K.
Qed.

 
 
 
Local Lemma gze_r4 : forall a b p mode err msg, p <> 0 -> gz_mode_ok mode = true -> err = -4 ->
  gzerror_ret a b p mode err msg = a.
Proof. intros a b p mode err msg H0 H1 H2. unfold gzerror_ret. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1, H2. reflexivity. Qed.
Local Lemma gze_r0 : forall a b p mode err msg, p <> 0 -> gz_mode_ok mode = true -> err <> -4 -> msg = 0 ->
  gzerror_ret a b p mode err msg = b.
Proof.
  intros a b p mode err msg H0 H1 H2 H3. unfold gzerror_ret. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1.
  destruct (Z.eqb_spec err (-4)); [lia|]. rewrite H3. reflexivity.
Qed.
Local Lemma gze_rm : forall a b p mode err msg, p <> 0 -> gz_mode_ok mode = true -> err <> -4 -> msg <> 0 ->
  gzerror_ret a b p mode err msg = msg.
Proof.
  intros a b p mode err msg H0 H1 H2 H3. unfold gzerror_ret. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1.
  destruct (Z.eqb_spec err (-4)); [lia|]. destruct (Z.eqb_spec msg 0); [lia|]. reflexivity.
Qed.
Local Lemma gze_rbad : forall a b p mode err msg, gz_mode_ok mode = false -> gzerror_ret a b p mode err msg = 0.
Proof. intros a b p mode err msg H. unfold gzerror_ret. rewrite H. destruct (p =? 0); reflexivity. Qed.

 
Local Lemma gzerror_tailU : forall (Q : machine_state -> Prop) (p mode err msg : Z) (M : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 a1 a2 a3 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  p <> 0 -> gz_mode_ok mode = true -> gz_s32 err -> 0 <= msg < 2 ^ 64 -> 0 < p -> p + 248 <= 2 ^ 64 ->
  rw_cells psegsUS M (p + 120) [C4 (Z_to_bv 64 err)] -> rw_cells psegsUS M (p + 128) [C8 (Z_to_bv 64 msg)] ->
  (forall y11 y12 y13 : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                          (Z_to_bv 64 (gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p mode err msg)) y11 y12 y13
                          x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None M (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) a1 a2 a3
                       x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gzerror + 0x3c))) fc None M (seg_rom psegsUS)).
Proof.
  intros Q p mode err msg M F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 a1 a2 a3 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 PN MOK ER MS0 P1 P2 CE CM K.
  unfold gz_s32 in ER.
  zstep. rewrite (sx32_small err) by lia || idtac. zstep. zstep.
  destruct (Z.eq_dec err (-4)) as [E4|NE4].
  - rewrite (gze_r4 _ _ p mode err msg PN MOK E4) in K. br_f B0. try clear B0.
    zstep. zstep. zstep. apply K.
  - br_t B0. try clear B0.
    zstep. zstep.
    destruct (Z.eq_dec msg 0) as [M0|MN0].
    + rewrite (gze_r0 _ _ p mode err msg PN MOK NE4 M0) in K. subst msg. br_f B0. try clear B0.
      zstep. zstep. zstep. apply K.
    + rewrite (gze_rm _ _ p mode err msg PN MOK NE4 MN0) in K. br_t B0. try clear B0.
      zstep. apply K.
Qed.

 
Local Lemma gzerror_midU : forall (Q : machine_state -> Prop) (p q mode err msg : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 a2 a3 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> gz_mode_ok mode = true ->
  gzerror_cells psegsUS m p mode err msg -> GzHandleSU.gz_ptrU p ->
  (q = 0 \/ (0 < q /\ q + 4 <= 2 ^ 64 /\ q mod 4 = 0 /\ (exists w, rw_cells psegsUS m q [C4 w])
             /\ (q + 4 <= p \/ p + 248 <= q))) ->
  (forall y11 y12 y13 : word, gzerror_stores p mode q = false ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                          (Z_to_bv 64 (gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p mode err msg)) y11 y12 y13
                          x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word), gzerror_stores p mode q = true ->
     rw_cells psegsUS m' q [C4 (Z_to_bv 64 err)] -> munch [(q, q + 4)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                          (Z_to_bv 64 (gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p mode err msg)) y11 y12 y13
                          x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 q) a2 a3
                       x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gzerror + 0x28))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q p q mode err msg m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 a2 a3 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 MI MOK (P1 & P2 & MO & ER & MS0 & CMO & CE & CM) (PT1 & PT2) PQ K1 K2.
  unfold gz_s32 in MO, ER.
  destruct PQ as [Q0|(Q1 & Q2 & Q4 & (w & CQ) & SEP)].
  -  
    subst q. zstep. br_t B0. try clear B0.
    eapply (gzerror_tailU Q p mode err msg); [lia| exact MOK| unfold gz_s32; lia| exact MS0| exact P1| exact P2| exact CE| exact CM|].
    intros y11 y12 y13. apply K1. unfold gzerror_stores. apply Bool.andb_false_r.
  - assert (L3 : Z.land q 3 = 0) by (apply land3_mod4U; lia).
     
    zstep. br_f B0. try clear B0. zstep. zstep. br_f B0. try clear B0.
     
    zstep. rewrite (sx32_small err) by lia || idtac.
    pose proof (munch_refl [(q, q + 4)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep.
    eapply (gzerror_tailU Q p mode err msg); [lia| exact MOK| unfold gz_s32; lia| exact MS0| exact P1| exact P2| exact CE| exact CM|].
    intros y11 y12 y13. eapply K2; [| exact CQ| exact MU| exact WM| exact MI].
    unfold gzerror_stores. rewrite MOK. destruct (Z.eqb_spec p 0); [lia|]. destruct (Z.eqb_spec q 0); [lia|]. reflexivity.
Qed.

Theorem gzerror_stmtSU_proof : GzqStmtSU.gzerror_stmtSU.
Proof.
  unfold GzqStmtSU.gzerror_stmtSU. intros Q p q mode err msg m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19
    x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI PP PQ K1 K2.
  destruct PP as [P0|(CC & PT)].
  -  
    subst p. change (gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 0 mode err msg) with 0 in K1.
    zstep. br_t B0. try clear B0. zstep. apply K1. reflexivity.
  - pose proof CC as CC0. destruct CC0 as (P1 & P2 & MO & ER & MS0 & CMO & CE & CM). pose proof PT as (PT1 & PT2).
    unfold gz_s32 in MO, ER.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
     
    zstep. br_f B0. try clear B0. zstep. zstep. br_f B0. try clear B0.
     
    zstep. rewrite (sx32_small mode) by lia || idtac. zstep. zstep. zstep.
    destruct (Z.eq_dec mode GZ_WRITE) as [MW|MNW].
    + assert (MOK : gz_mode_ok mode = true) by (rewrite MW; reflexivity).
      unfold GZ_WRITE in MW. br_t B0. try clear B0.
      eapply gzerror_midU; [exact MI| exact MOK| exact CC| exact PT| exact PQ| exact K1| exact K2].
    + destruct (Z.eq_dec mode GZ_READ) as [MR|MNR].
      * assert (MOK : gz_mode_ok mode = true) by (rewrite MR; reflexivity).
        unfold GZ_WRITE in MNW. unfold GZ_READ in MR. br_f B0. try clear B0.
         
        zstep. zstep. zstep. br_f B0. try clear B0.
        eapply gzerror_midU; [exact MI| exact MOK| exact CC| exact PT| exact PQ| exact K1| exact K2].
      * assert (MOK : gz_mode_ok mode = false)
          by (unfold gz_mode_ok; destruct (Z.eqb_spec mode GZ_READ); [contradiction|];
              destruct (Z.eqb_spec mode GZ_WRITE); [contradiction|]; reflexivity).
        rewrite (gze_rbad _ _ p mode err msg MOK) in K1.
        unfold GZ_WRITE in MNW. unfold GZ_READ in MNR. br_f B0. try clear B0.
         
        zstep. zstep. zstep. br_t B0. try clear B0. zstep. zstep. apply K1.
        unfold gzerror_stores. rewrite MOK. rewrite Bool.andb_false_r. reflexivity.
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
  intros segs B W m m' s SC MU WM D. unfold TrampSysStmt.sys_cells in *.
  destruct SC as (C1 & C2 & C3 & C4 & (j & C5) & WF).
  pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact C1 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | |]; cbn; lia.
  - eapply rw_cells_transport; [exact C2 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | |];
      rewrite ?cells_size_app; cbn [cells_size csize]; rewrite ?cells_size_app, ?cells_size_mapC4, ?cells_size_desc;
      rewrite ?L4, ?L5, ?L6, ?L2; unfold SysState.NFD; cbn; lia.
  - eapply rw_cells_transport; [exact C3 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | lia |].
    rewrite cells_size_CB1, Z_of_nat_1536. lia.
  - eapply rw_cells_transport; [exact C4 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | lia |].
    rewrite cells_size_CB1, Z_of_nat_1M. lia.
  - exists j. eapply rw_cells_transport; [exact C5 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | lia |].
    rewrite cells_size_CB1, Z_of_nat_4K. lia.
  - exact WF.
Qed.

Section W.
  Hypothesis LSEEK : TrampSysStmtSU.tramp_sys_lseekSU_stmt.

  Local Theorem gzoffset_walkU : GzqStmtSU.gzoffset_stmtSU.
  Proof.
    unfold TrampSysStmtSU.tramp_sys_lseekSU_stmt in LSEEK.
    unfold GzqStmtSU.gzoffset_stmtSU. intros Q p mode fd avail m F fc s errv lo x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI HP SC ER ST SL TP S1 S2 S3 S4 KN KC.
    unfold GZOFF_DEPTH in *.
    pose proof ST as (LO0 & SPH & _).
     
    assert (C16 : lo <= bv_unsigned x2 - Z.of_nat 16) by (change (Z.of_nat 16) with 16; lia).
    destruct (stk_carve psegsUS m lo (bv_unsigned x2) 16 ST C16) as [ST16 (junk & FRJ)].
    change (Z.of_nat 16) with 16 in ST16, FRJ.
    replace (bv_unsigned x2 - 16) with (bv_unsigned x2 + -16) in ST16, FRJ by lia.
    pose proof (rw_cells_split_CB psegsUS m (bv_unsigned x2 + -16) [] 16 junk [] [8; 8]%nat FRJ ltac:(reflexivity)) as FR.
    cbn [mk_CB_cells app] in FR. clear FRJ.
    pose proof (munch_refl [(bv_unsigned x2 - 32, bv_unsigned x2); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent);
                            (errno_addr x4, errno_addr x4 + 4)] m) as MUC.
    pose proof (munch_refl [(bv_unsigned x2 - 16, bv_unsigned x2)] m) as MUN.
    pose proof (wmono_refl psegsUS m) as WM.
    destruct HP as [-> | ((P0 & P1 & IM & IF & IA & CM & CA) & (PT1 & PT2))].
    {  
      zstep. zstep. zstep. zstep. zstep. zstep. br_t Br. zstep. zstep. zstep. zstep.
      eapply KN; [reflexivity | exact MUN | exact WM | exact MI | exact ST]. }
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
     
    zstep. zstep. zstep. zstep. zstep. zstep. br_f_by Br ltac:(brtac).
    zstep. zstep. br_f_by BrA ltac:(brtac).
    match goal with |- evt _ _ (MS _ _ _ _ _ ?M _) => rename M into mf end.
    assert (SCf : TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent mf s).
    { eapply sys_cells_munch; [exact SC | exact MUN | exact WM |]. cbn. split; [| exact I]. lia. }
     
    assert (J : forall y11 y12 : word, gz_mode_ok mode = true ->
        evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2 + -16)) x3 x4 x5 x6 x7 (Z_to_bv 64 p) x9 (Z_to_bv 64 (-1)) y11 y12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (Z_to_bv 64 (addr! (AddrUS.f_gzoffset + 0x3c))) fc None mf (seg_rom psegsUS))).
    { intros y11 y12 OK. zstep. rewrite (sx32_small fd) by (unfold gz_s32 in IF; lia). zstep. zstep. zstep.
      destruct (SysState.sys_lseek s (bv_unsigned errv) fd 0 1) as [[r e'] s'] eqn:LS.
      pose proof (sys_lseek_r_range s (bv_unsigned errv) fd 0 1) as RR. rewrite LS in RR. cbn [fst] in RR.
      pose proof (LSEEK (Z_to_bv 64 (addr! (AddrUS.f_gzoffset + 0x4c))) (Z_to_bv 64 (bv_unsigned x2 + -16)) x3 x4 x5 x6 x7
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
      rewrite (ret_pc_even (addr! (AddrUS.f_gzoffset + 0x4c))) by lia.
       
      assert (EPT : TrampSysStmt.PLAN_TAB AddrUS.d_fabsent = AddrUS.d_fabsent - 1054208) by reflexivity.
      assert (ESE : TrampSysStmt.SYS_END AddrUS.d_fabsent = AddrUS.d_fabsent + 1624) by reflexivity.
      assert (ELD : TrampSysStmt.LSEEK_DEPTH = 16) by reflexivity.
       
      assert (FR2 : rw_cells psegsUS m2 (bv_unsigned x2 + -16) [C8 x8; C8 x1]).
      { eapply rw_cells_transport; [eassumption | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize]. lia. }
      assert (CM2 : rw_cells psegsUS m2 (p + 24) [C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 fd)]).
      { eapply rw_cells_transport; [eassumption | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize]. lia. }
      assert (CA2 : rw_cells psegsUS m2 (p + 144) [C4 (Z_to_bv 64 avail)]).
      { eapply rw_cells_transport; [eassumption | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize]. lia. }
      assert (MUT : munch [(bv_unsigned x2 - 32, bv_unsigned x2); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent);
                           (errno_addr x4, errno_addr x4 + 4)] m m2).
      { eapply munch_trans; [eassumption |]. eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn [outside].
        intros a Ha. lia. }
      assert (WMT : wmono psegsUS m m2) by (eapply wmono_trans; eassumption).
      assert (STT : stk psegsUS m2 lo (bv_unsigned x2)).
      { eapply stk_merge; [exact ST2 | | lia]. pose proof (stk_of_rw_cells psegsUS m2 _ _ FR2) as SF.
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
      - br_f_by Br4 ltac:(brtac).
         
        zstep. rewrite (sx32_small mode) by (unfold gz_s32 in IM; lia). zstep. zstep. zstep. zstep.
        destruct (Z.eqb_spec mode 7247) as [ER7 | ER7].
        +  
          br_f_by Br5 ltac:(brtac). zstep. zstep. zstep. zstep. zstep.
          rewrite (zx32_u32 avail IA). rewrite (lxs64 (r + - avail)) by lia.
          rewrite (lxs64p r) by lia. rewrite (lxs64p avail) by lia. rewrite <- (ovf_sub64 r avail).
          br_f_by Br6 ltac:(brtac).
           
          zstep. zstep. zstep. zstep.
          replace (Z_to_bv 64 (r + - avail)) with (Z_to_bv 64 (gzoffset_val p mode avail r))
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
     
    zstep. rewrite (sx32_small mode) by (unfold gz_s32 in IM; lia). zstep. zstep. zstep.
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

 
Theorem gzoffset_stmtSU_of_lseek : TrampSysStmtSU.tramp_sys_lseekSU_stmt -> GzqStmtSU.gzoffset_stmtSU.
Proof. exact gzoffset_walkU. Qed.

 
Theorem gzoffset_stmtSU_proof : GzqStmtSU.gzoffset_stmtSU.
Proof. exact (gzoffset_stmtSU_of_lseek F_tramp_sys_lseek.tramp_sys_lseekSU_spec). Qed.
