(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require Import RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Port Require Import RehostU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).

Definition GZ_SKIP_R : Z := (addr! AddrUS.f_gz_skip).
 
Definition GRD_MSG_EOF : Z := (addr! (AddrUS.f_gz_skip - 90604)).
Definition PC_GSK_FRET : Z := (addr! (AddrUS.f_gz_skip + 0xc0)).
Definition PC_GSK_LOOP : Z := (addr! (AddrUS.f_gz_skip + 0x2c)).
Definition PC_GSK_TEST : Z := (addr! (AddrUS.f_gz_skip + 0x24)).
Definition PC_GSK_EOFERR : Z := (addr! (AddrUS.f_gz_skip + 0x124)).

Lemma gzl_land7 : forall x, x mod 8 = 0 -> Z.land x 7 = 0.
Proof. intros x H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.
Lemma grd_signed : forall x, 0 <= x < 2^63 -> bv_signed (wz x) = x.
Proof.
  intros x H. rewrite zb_signed, unsigned_lit by lia. destruct (Z.ltb_spec0 x (2^63)); lia.
Qed.
Lemma grd_lxor63p : forall x, 0 <= x < 2 ^ 63 -> Z.lxor x 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. symmetry. apply Z.add_nocarry_lxor. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0. change 9223372036854775808 with (2 ^ 63). rewrite Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 63 n) as [<-|N]; [|apply andb_false_r].
  rewrite andb_true_r. apply Z.testbit_false; [lia|]. rewrite Z.div_small by lia. reflexivity.
Qed.
Lemma grd_lxor63 : forall x, - 2 ^ 63 <= x < 2 ^ 63 ->
  Z.lxor (x mod 18446744073709551616) 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. destruct (Z_lt_le_dec x 0) as [N|P].
  - replace (x mod 18446744073709551616) with ((x + 9223372036854775808) + 9223372036854775808)
      by (apply Z.mod_unique with (-1); lia).
    rewrite <- (grd_lxor63p (x + 9223372036854775808)) by lia.
    rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
  - rewrite Z.mod_small by lia. apply grd_lxor63p. lia.
Qed.
Ltac grd_nz :=
  repeat match goal with
         | |- context [?x <? 1] => replace (x <? 1) with false by (symmetry; apply Z.ltb_ge; lia)
         | |- context [0 <? ?x] => replace (0 <? x) with true by (symmetry; apply Z.ltb_lt; lia)
         end;
  cbn [Z.b2z Z.lxor].

Definition gsk_frame (m : mem) (sp ra s0 s1 : word) : Prop :=
  exists j, rw_cells DUSImg.psegsUS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra].

Ltac gsk_cmp :=
  repeat match goal with |- context [?x mod 4294967296] => rewrite (Z.mod_small x 4294967296) by lia end;
  repeat match goal with
         | |- context [Z.lxor (?x mod 18446744073709551616) 9223372036854775808] => rewrite (grd_lxor63 x) by lia
         | |- context [Z.lxor ?x 9223372036854775808] => rewrite (grd_lxor63p x) by lia
         end;
  repeat match goal with
         | |- context [Z.b2z (?a <? ?b)] =>
             first [replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia)
                   | replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)]
         end;
  cbn [Z.b2z].

Ltac br_true_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?grd_signed in K by lia; [clear K | exfalso; lia].
Ltac br_false_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?grd_signed in K by lia; [exfalso; lia | clear K].

Section Skip.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti to : Z) (zp1 zp2 : list byte).

Local Notation hd have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).
Local Notation zpub ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrUS.img_hi <= lo.
Hypothesis HAal : A mod 8 = 0.

Local Notation SR ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

Definition gsk_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom DUSImg.psegsUS)
    /\ munch W m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m' /\ stk DUSImg.psegsUS m' lo (bv_unsigned sp) /\ P m'.

Lemma gsk_entry : forall
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk DUSImg.psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a0 m',
               ms' = MS (SR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GSK_LOOP) fc None m' (seg_rom DUSImg.psegsUS)
               /\ gsk_frame m' sp ra s0 s1 /\ stk DUSImg.psegsUS m' lo (bv_unsigned sp + -32)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_SKIP_R) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_SKIP_R, PC_GSK_LOOP. carve_frame 32%nat STK.
  do 7 zs. rewrite ?HAl7. br_false. do 2 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gsk_have_more : forall (have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  rw_cells DUSImg.psegsUS m A (hd have nxt pos eof past skip err) -> 0 < have < 2^31 -> have < skip < 2^63 ->
  0 < nxt -> nxt + have < 2^63 -> - 2^63 <= pos -> pos + have < 2^63 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GSK_LOOP) fc None m' (seg_rom DUSImg.psegsUS)
               /\ gsk_frame m' sp ra s0 s1
               /\ rw_cells DUSImg.psegsUS m' A (hd (have - have) (nxt + have) (pos + have) eof past (skip - have) err)
               /\ munch [(A, A + 136)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m')
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros [j FR] LO1 SP63 GH HH HL HN HN2 HP HP2 MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP.
  do 2 zs. br_false. do 3 zs. br_false_s. zs.
  do 7 zs. br_false.
  do 4 zs. grd_nz. br_false.
  do 6 zs. gsk_cmp. br_false.
  do 5 zs. gsk_cmp. br_false.
  do 2 zs. br_true.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [unfold gz_head; rewrite ?(Z.mod_small have 4294967296) in GH by lia;
          replace (have + nxt) with (nxt + have) in GH by lia; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gsk_have_done : forall (have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells DUSImg.psegsUS m A (hd have nxt pos eof past skip err) -> have < 2^31 -> 0 < skip <= have ->
  0 < nxt -> nxt + skip < 2^63 -> - 2^63 <= pos -> pos + skip < 2^63 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (gsk_ret 0 [(A, A + 136)]
               (fun m' => rw_cells DUSImg.psegsUS m' A (hd (have - skip) (nxt + skip) (pos + skip) eof past (skip - skip) err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros [j FR] STK LO1 SP63 GH HH HL HN HN2 HP HP2 MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP.
  do 2 zs. br_false. do 3 zs.
  destruct (Z_lt_le_dec skip have) as [E|E]; [br_true_s| br_false_s; zs; assert (Ee : have = skip) by lia; subst have].
  all: do 7 zs; br_false.
  all: do 4 zs; grd_nz; br_false.
  all: do 6 zs; gsk_cmp; br_false.
  all: do 5 zs; gsk_cmp; br_false.
  all: do 2 zs; br_false.
  all: zs.
  all: do 5 zs; release_frame FR STK (bv_unsigned sp); zs.
  all: apply evt_done; unfold gsk_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|].
  all: unfold gz_head; rewrite ?(Z.mod_small skip 4294967296) in GH by lia;
       replace (skip + nxt) with (nxt + skip) in GH by lia; exact GH.
Qed.

Lemma gsk_eof_skip : forall (nxt pos eof past skip err no ao : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells DUSImg.psegsUS m A (hd 0 nxt pos eof past skip err) -> rw_cells DUSImg.psegsUS m (A + 136) (zpub 0 no ao) ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> (how <> 2 \/ err <> 0) -> - 2^31 <= how < 2^31 -> - 2^31 <= err < 2^31 ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (gsk_ret 0 [(A, A + 136)] (fun m' => rw_cells DUSImg.psegsUS m' A (hd 0 nxt pos eof 1 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros [j FR] STK LO1 SP63 GH ZP HE HEr HC HWr Herr MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs.
  destruct (Z.eq_dec how 2) as [W2|W2];
    [br_false; assert (E0 : err <> 0) by (destruct HC as [HC|HC]; [contradiction| exact HC]); do 2 zs; br_true
    | br_true].
  all: do 8 zs; release_frame FR STK (bv_unsigned sp); zs.
  all: apply evt_done; unfold gsk_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK| unfold gz_head; exact GH].
Qed.

Lemma gsk_eof_err : forall (nxt pos eof past skip no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (hd 0 nxt pos eof past skip 0) -> rw_cells DUSImg.psegsUS m (A + 136) (zpub 0 no ao) ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> how = 2 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => ms' = MS (SR (wz PC_GSK_EOFERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-5))
                                     (wz GRD_MSG_EOF) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz GZ_ERROR_FN) fc None m (seg_rom DUSImg.psegsUS))
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros GH ZP HE HEr HW MI.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP, PC_GSK_EOFERR, GZ_ERROR_FN, GRD_MSG_EOF.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs. br_false. do 2 zs. br_false. do 5 zs.
  apply evt_done. reflexivity.
Qed.

Lemma gsk_eoferr_ret : forall (have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells DUSImg.psegsUS m A (hd have nxt pos eof past skip err) -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (gsk_ret 0 [(A, A + 136)] (fun m' => rw_cells DUSImg.psegsUS m' A (hd have nxt pos eof 1 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1' a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_EOFERR) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_EOFERR.
  do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

Lemma gsk_to_fetch : forall (nxt pos eof past skip err ain no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (hd 0 nxt pos eof past skip err) -> rw_cells DUSImg.psegsUS m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> - 2^31 <= eof < 2^31 -> 0 <= ain < 2^31 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a1',
               ms' = MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) a1'
                            a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom DUSImg.psegsUS))
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros GH ZP HE HEr HAr MI.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP, PC_GSK_FRET, GZ_FETCH.
  do 2 zs. br_true.
  destruct (Z.eq_dec eof 0) as [E0|E0];
    [subst eof; do 2 zs; br_true
    | destruct HE as [HE|HE]; [contradiction|]; do 2 zs; br_false; do 2 zs; br_false].
  all: do 2 zs.
  all: apply evt_done; eexists; reflexivity.
Qed.

Lemma gsk_fetch_ok : forall
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt DUSImg.psegsUS (fun ms' => ms' = MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz 0) a1 a2 a3
                                     a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz PC_GSK_TEST) fc None m (seg_rom DUSImg.psegsUS))
    (MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_FRET) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. unfold PC_GSK_FRET, PC_GSK_TEST. zs. br_true.
  apply evt_done. reflexivity.
Qed.

Lemma gsk_fetch_m1_have : forall (have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (hd have nxt pos eof past skip err) -> 0 < have < 2^31 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a0', ms' = MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0' a1 a2
                                                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                             F (wz PC_GSK_TEST) fc None m (seg_rom DUSImg.psegsUS))
    (MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_FRET) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros GH HH MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_FRET, PC_GSK_TEST. zs. br_false. do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

Lemma gsk_fetch_m1_none : forall (nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells DUSImg.psegsUS m A (hd 0 nxt pos eof past skip err) -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (gsk_ret (-1) [] (fun m' => rw_cells DUSImg.psegsUS m' A (hd 0 nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_FRET) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_FRET. zs. br_false. do 2 zs. br_false.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

Lemma gsk_test_more : forall (have nxt pos eof past skip err : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (hd have nxt pos eof past skip err) -> 0 < skip < 2^63 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a1', ms' = MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1' a2
                                                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                             F (wz PC_GSK_LOOP) fc None m (seg_rom DUSImg.psegsUS))
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_TEST) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros GH HS MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_TEST, PC_GSK_LOOP. do 2 zs. br_false.
  apply evt_done. eexists. reflexivity.
Qed.

Lemma gsk_test_done : forall (have nxt pos eof past err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells DUSImg.psegsUS m A (hd have nxt pos eof past 0 err) -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (gsk_ret 0 [] (fun m' => rw_cells DUSImg.psegsUS m' A (hd have nxt pos eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_TEST) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_TEST. do 2 zs. br_true.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

End Skip.
