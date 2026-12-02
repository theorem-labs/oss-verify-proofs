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

Definition GZ_FETCH_R : Z := (addr! AddrUS.f_gz_fetch).
Definition GZ_LOOK : Z := (addr! AddrUS.f_gz_look).
Definition PC_GFT_HEAD : Z := (addr! (AddrUS.f_gz_fetch + 0x38)).
Definition PC_GFT_DECOMP : Z := (addr! (AddrUS.f_gz_fetch + 0x60)).
Definition PC_GFT_LOOK : Z := (addr! (AddrUS.f_gz_fetch + 0x74)).
Definition PC_GFT_TEST : Z := (addr! (AddrUS.f_gz_fetch + 0x84)).
 
Definition PC_GFT_RET0 : Z := (addr! (AddrUS.f_gz_fetch + 0xb8)).
Definition PC_GFT_RET : Z := (addr! (AddrUS.f_gz_fetch + 0xa0)).

Lemma gzl_land7 : forall x, x mod 8 = 0 -> Z.land x 7 = 0.
Proof. intros x H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.

Definition glk_hd (have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy
                   reset skip err msg : Z) (pa pd pad1 : list byte) : list cell :=
  [C4 (wz have); CB 4 pa; C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); C4 (wz jk); C4 (wz how); C4 (wz ag);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 pd; C8 (wz msg)].

Section Fetch.
Variables (A lo : Z) (gp tp : word).
Variables (pos mode fd path size want inp outp direct ag start past level strategy reset skip err msg : Z).
Variables (pa pd pad1 : list byte) (ti to : Z) (zp1 zp2 : list byte).

Local Notation head have nxt jk how eof :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).
Local Notation zpub ni ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrUS.img_hi <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.
Hypothesis HAal : A mod 8 = 0.

Local Notation frm j s1 s0 ra := [CB 8 j; C8 s1; C8 s0; C8 ra].

Local Notation RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

Lemma gft_entry_m1 : forall (have nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk DUSImg.psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) ->
  err <> -5 -> err <> 0 -> ag = 0 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom DUSImg.psegsUS)
               /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m'
               /\ stk DUSImg.psegsUS m' lo (bv_unsigned sp) /\ rw_cells DUSImg.psegsUS m' A (head have nxt jk how eof))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH_R) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros STK LO1 SP63 GH Hm5 Hm0 Hag Herr MI. subst ag.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FETCH_R. carve_frame 32%nat STK.
  do 7 zs. rewrite ?HAl7. br_false. do 3 zs. br_false. zs. br_false. do 2 zs. br_true.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

Lemma gft_entry_go : forall (have nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk DUSImg.psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) ->
  (err = -5 \/ err = 0 \/ ag <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a0 a1 m' j,
               ms' = MS (RF ra (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                            s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m' (seg_rom DUSImg.psegsUS)
               /\ rw_cells DUSImg.psegsUS m' (bv_unsigned sp + -32) (frm j s1 s0 ra)
               /\ stk DUSImg.psegsUS m' lo (bv_unsigned sp + -32)
               /\ rw_cells DUSImg.psegsUS m' A (head have nxt jk how eof)
               /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH_R) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros STK LO1 SP63 GH Hgo Herr Hag MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FETCH_R, PC_GFT_HEAD. carve_frame 32%nat STK.
  do 7 zs. rewrite ?HAl7. br_false. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5].
  - br_true. zs.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. zs. destruct (Z.eq_dec err 0) as [E0|N0].
    + br_true. zs.
      apply evt_done. do 4 eexists. split; [reflexivity|].
      split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
      split; [exact MU|]. split; [exact WM| eassumption].
    + br_false. do 2 zs. assert (Hag0 : ag <> 0) by (destruct Hgo as [E|[E|E]]; [contradiction| contradiction| exact E]).
      br_false. zs.
      apply evt_done. do 4 eexists. split; [reflexivity|].
      split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
      split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gft_head_look : forall (have nxt jk eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head have nxt jk 0 eof) -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => ms' = MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 t3 t4 t5 t6) F (wz GZ_LOOK) fc None m (seg_rom DUSImg.psegsUS))
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc
        None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFT_LOOK, GZ_LOOK.
  do 2 zs. br_true. do 2 zs.
  apply evt_done. reflexivity.
Qed.

Lemma gft_head_gzip : forall (have nxt jk eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head have nxt jk 2 eof) -> rw_cells DUSImg.psegsUS m (A + 136) (zpub ni ain no ao) ->
  0 <= size < 2 ^ 30 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a1 m',
               ms' = MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                            t3 t4 t5 t6) F (wz GDC_DECOMP) fc None m' (seg_rom DUSImg.psegsUS)
               /\ rw_cells DUSImg.psegsUS m' A (head have nxt jk 2 eof)
               /\ rw_cells DUSImg.psegsUS m' (A + 136) (zpub ni ain outp (size * 2))
               /\ munch [(A + 136, A + 184)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m')
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc
        None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH ZP Hsz MI.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFT_DECOMP, GDC_DECOMP.
  do 2 zs. br_false. zs. br_false. do 7 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|].
  split; [unfold zs_head; rewrite Z.shiftl_mul_pow2 in ZP by lia; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gft_ret : forall (r have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom DUSImg.psegsUS)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m'
               /\ stk DUSImg.psegsUS m' lo (bv_unsigned sp) /\ rw_cells DUSImg.psegsUS m' A (head have nxt jk how eof))
    (MS (RF ra' (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
            t6) F (wz PC_GFT_RET) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_RET.
  do 5 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

Lemma gft_ret0 : forall (have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom DUSImg.psegsUS)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m'
               /\ stk DUSImg.psegsUS m' lo (bv_unsigned sp) /\ rw_cells DUSImg.psegsUS m' A (head have nxt jk how eof))
    (MS (RF ra' (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
            t6) F (wz PC_GFT_RET0) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_RET0.
  do 5 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

Lemma gft_look_m1 : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => ms' = MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_RET) fc None m (seg_rom DUSImg.psegsUS))
    (MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFT_LOOK) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros MI. unfold PC_GFT_LOOK, PC_GFT_RET.
  do 2 zs. br_true.
  apply evt_done. reflexivity.
Qed.

Lemma gft_look_look : forall (have nxt jk eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head have nxt jk 0 eof) -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a0 a1', ms' = MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                                    s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_RET0) fc None m
                                             (seg_rom DUSImg.psegsUS))
    (MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFT_LOOK) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_LOOK, PC_GFT_RET0.
  do 2 zs. br_false. do 2 zs. br_true.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

Lemma gft_look_go : forall (have nxt jk how eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) -> how <> 0 -> - 2 ^ 31 <= how < 2 ^ 31 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a0 a1', ms' = MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                                                    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc None m
                                             (seg_rom DUSImg.psegsUS))
    (MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFT_LOOK) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH Hh Hhr MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_LOOK, PC_GFT_TEST.
  do 2 zs. br_false. do 2 zs. br_false.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

Lemma gft_dc_m1 : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => ms' = MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_RET) fc None m (seg_rom DUSImg.psegsUS))
    (MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFT_DECOMP) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros MI. unfold PC_GFT_DECOMP, PC_GFT_RET.
  do 2 zs. br_false. zs.
  apply evt_done. reflexivity.
Qed.

Lemma gft_dc_go : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => ms' = MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc None m (seg_rom DUSImg.psegsUS))
    (MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFT_DECOMP) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros MI. unfold PC_GFT_DECOMP, PC_GFT_TEST.
  do 2 zs. br_true.
  apply evt_done. reflexivity.
Qed.

Lemma gft_test_ret_have : forall (have nxt jk how eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) ->
  have <> 0 -> - 2 ^ 31 <= have < 2 ^ 31 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a0, ms' = MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFT_RET0) fc None m (seg_rom DUSImg.psegsUS))
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc
        None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH Hc Hhv MI.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_TEST, PC_GFT_RET0.
  do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

Lemma gft_test_ret_eof : forall (nxt jk how eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head 0 nxt jk how eof) -> rw_cells DUSImg.psegsUS m (A + 136) (zpub ni ain no ao) ->
  eof <> 0 -> ain = 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a0, ms' = MS (RF ra' sp t0 t1 t2 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFT_RET) fc None m (seg_rom DUSImg.psegsUS))
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc
        None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH ZP He Ha Hef MI. subst ain.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_TEST, PC_GFT_RET.
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. zs.
  apply evt_done. eexists. reflexivity.
Qed.

Lemma gft_test_loop : forall (nxt jk how eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head 0 nxt jk how eof) -> rw_cells DUSImg.psegsUS m (A + 136) (zpub ni ain no ao) ->
  (eof = 0 \/ ain <> 0) -> - 2 ^ 31 <= eof < 2 ^ 31 -> 0 <= ain < 2 ^ 31 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a0, ms' = MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m (seg_rom DUSImg.psegsUS))
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc
        None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH ZP Hc Hef Hai MI.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_TEST, PC_GFT_HEAD.
  do 2 zs. br_false. do 2 zs. destruct (Z.eq_dec eof 0) as [E0|E0].
  - br_true. apply evt_done. eexists. reflexivity.
  - br_false. destruct Hc as [Hc|Hc]; [contradiction|]. do 2 zs. br_true.
    apply evt_done. eexists. reflexivity.
Qed.

Definition PC_GFT_LRET : Z := (addr! (AddrUS.f_gz_fetch + 0xf4)).
Definition PC_GFT_ERET : Z := (addr! (AddrUS.f_gz_fetch + 0x124)).
Definition GZ_LOAD_FN : Z := (addr! AddrUS.f_gz_load).
 
Definition GFT_MSG_CORRUPT : Z := (addr! (AddrUS.f_gz_fetch - 91916)).

Lemma gft_head_copy : forall (have nxt jk eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head have nxt jk 1 eof) ->
  0 <= size < 2 ^ 30 -> 0 <= outp < 2 ^ 64 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a2' m',
               ms' = MS (RF (wz PC_GFT_LRET) sp t0 t1 t2 (wz A) (wz outp) a2' (wz A) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                            s9 s10 s11 t3 t4 t5 t6) F (wz GZ_LOAD_FN) fc None m' (seg_rom DUSImg.psegsUS)
               /\ bv_unsigned a2' = 2 * size
               /\ rw_cells DUSImg.psegsUS m' A (head have outp jk 1 eof)
               /\ munch [(A, A + 136)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m')
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc
        None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH Hsz Hout MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFT_LRET, GZ_LOAD_FN.
  do 2 zs. br_false. zs. br_true. do 2 zs. br_false. do 7 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N];
          rewrite ?Z.shiftl_mul_pow2 by lia; change (2 ^ 1) with 2;
          rewrite ?bv_swrap32_id by lia; rewrite Z.mod_small by lia; lia|].
  split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gft_copy_ret : forall (r have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) -> (r = 0 \/ r = -1) ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom DUSImg.psegsUS)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m'
               /\ stk DUSImg.psegsUS m' lo (bv_unsigned sp) /\ rw_cells DUSImg.psegsUS m' A (head have nxt jk how eof))
    (MS (RF ra' (wz (bv_unsigned sp + -32)) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
            t6) F (wz PC_GFT_LRET) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros FRm STK LO1 SP63 GH Hr MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_LRET.
  destruct Hr as [-> | ->].
  all: do 6 zs; release_frame FRm STK (bv_unsigned sp); zs.
  all: repeat match goal with |- context [Z.b2z ?c + -1] =>
         let v := eval vm_compute in (Z.b2z c + -1) in change (Z.b2z c + -1) with v end.
  all: apply evt_done; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|]; unfold glk_hd; exact GH.
Qed.

Lemma gft_head_bad : forall (have nxt jk how eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) ->
  how <> 0 -> how <> 1 -> how <> 2 -> - 2 ^ 31 <= how < 2 ^ 31 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a0',
               ms' = MS (RF (wz PC_GFT_ERET) sp t0 t1 t2 (wz A) (wz (-2)) (wz GFT_MSG_CORRUPT) a3 a4 a5 a6 a7 s2 s3 s4 s5
                            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GZ_ERROR_FN) fc None m (seg_rom DUSImg.psegsUS)
               /\ a0' = a0)
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc
        None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH H0 H1 H2 Hr MI.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFT_ERET, GZ_ERROR_FN, GFT_MSG_CORRUPT.
  do 2 zs. br_false. zs. br_true. do 2 zs. br_true. do 5 zs.
  apply evt_done. eexists. split; [reflexivity| reflexivity].
Qed.

Lemma gft_bad_ret : forall (have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom DUSImg.psegsUS)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m'
               /\ stk DUSImg.psegsUS m' lo (bv_unsigned sp) /\ rw_cells DUSImg.psegsUS m' A (head have nxt jk how eof))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz PC_GFT_ERET) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_ERET.
  do 5 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

End Fetch.
