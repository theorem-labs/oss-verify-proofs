(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzReadSegP to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dkit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).



Definition gz_head (have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                    reset skip seek err msg : Z) (pad0 pad1 : list byte) : list cell :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); CB 4 (firstn 4 (skipn 8 pad0));
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].
Definition zs_head (ni ai ti no ao to : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz ni); C4 (wz ai); CB 4 pad1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 pad2; C8 (wz to)].
Definition GZ_STATE_SIZE : Z := 248.

 
Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma zx32_wz : forall v, 0 <= v < 2^32 -> zx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold zx32. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296 in *. rewrite (Z.mod_small v) by lia. apply Z.mod_small. lia.
Qed.
Lemma bv_swrap32_id : forall z, - 2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 31) with 2147483648 in Hz. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.
Lemma le8_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 8 z = le8 (wz z).
Proof. intros z Hz. unfold le8, word_to_le_bytes. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma le4_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 4 z = le4 (wz z).
Proof. intros z Hz. unfold le4. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma le2_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 2 z = le2 (wz z).
Proof. intros z Hz. unfold le2. rewrite unsigned_lit by lia. reflexivity. Qed.
Ltac fix_litstore :=
  match goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => rewrite (le8_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => rewrite (le4_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) => rewrite (le2_lit z) by lia
  end.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt); rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.
Lemma land_ones64 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Ltac br_norm K := zify_cond K; rewrite ?unsigned_lit in K by lia; rewrite ?land_ones64 in K by lia.
Ltac br_true := let K := fresh "K" in if_cases K; br_norm K; [clear K | exfalso; lia].
Ltac br_false := let K := fresh "K" in if_cases K; br_norm K; [exfalso; lia | clear K].

 
Definition GZ_FETCH : Z := (addr! AddrPS.f_gz_fetch).
Definition GZ_ERROR_FN : Z := (addr! AddrPS.f_gz_error).
Definition GDC_DECOMP : Z := (addr! AddrPS.f_gz_decomp).
 
Definition GDC_MSG_EOF : Z := (addr! (AddrPS.f_gz_read - 85764)).

Definition GZ_RD : Z := (addr! AddrPS.f_gz_read).
Definition PC_GRD_SKIP : Z := (addr! (AddrPS.f_gz_read + 0x8c)).     
Definition PC_GRD_SFETCH : Z := (addr! (AddrPS.f_gz_read + 0xbc)).   
Definition PC_GRD_SERR : Z := (addr! (AddrPS.f_gz_read + 0x104)).     
Definition PC_GRD_MAIN : Z := (addr! (AddrPS.f_gz_read + 0x124)).     
Definition PC_GRD_MCPY : Z := (addr! (AddrPS.f_gz_read + 0x15c)).     
Definition PC_GRD_MFETCH : Z := (addr! (AddrPS.f_gz_read + 0x1e8)).   
Definition PC_GRD_MDEC : Z := (addr! (AddrPS.f_gz_read + 0x268)).     
Definition PC_GRD_EXIT : Z := (addr! (AddrPS.f_gz_read + 0x2d8)).     
Definition GI_MEMCPY : Z := (addr! AddrPS.f_memcpy).

Lemma grd_signed : forall x, 0 <= x < 2^63 -> bv_signed (wz x) = x.
Proof.
  intros x H. rewrite zb_signed, unsigned_lit by lia. destruct (Z.ltb_spec0 x (2^63)); lia.
Qed.

 
Lemma grd_swrap_shl1 : forall s, 0 <= s -> 2 * s < 2^31 -> bv_swrap 32 (Z.shiftl s 1) = 2 * s.
Proof.
  intros s H1 H2. rewrite Z.shiftl_mul_pow2 by lia. replace (s * 2 ^ 1) with (2 * s) by lia.
  apply bv_swrap32_id. lia.
Qed.

 
Ltac br_true_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?grd_signed in K by lia; [clear K | exfalso; lia].
Ltac br_false_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?grd_signed in K by lia; [exfalso; lia | clear K].

 
Ltac b2z_fix :=
  repeat match goal with
  | |- context [Z.b2z (?x <? ?y)] =>
      first [ replace (Z.b2z (x <? y)) with 1
                by (destruct (Z.ltb_spec x y); [reflexivity| exfalso; Z.div_mod_to_equations; lia])
            | replace (Z.b2z (x <? y)) with 0
                by (destruct (Z.ltb_spec x y); [exfalso; Z.div_mod_to_equations; lia| reflexivity]) ]
  end.

Section Read.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti to : Z) (zp1 zp2 : list byte).

Local Notation hd have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).
Local Notation zpub no ao := (zs_head ni 0 ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrPS.img_hi <= lo.

 
Definition grd_frame (m : mem) (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
  exists j, rw_cells psegsS m (bv_unsigned sp + -112)
              [CB 8 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

 
Definition grd_main (len buf got : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
             F (wz PC_GRD_MAIN) fc None m' (seg_rom psegsS)
    /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\ stk psegsS m' lo (bv_unsigned sp + -112) /\ P m'
    /\ munch W m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'.

 
Definition grd_skip (len buf rem : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
                  (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             F (wz PC_GRD_SKIP) fc None m' (seg_rom psegsS)
    /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\ stk psegsS m' lo (bv_unsigned sp + -112) /\ P m'
    /\ munch W m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'.

 
Definition grd_exit (len buf got : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz buf) (wz got) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             F (wz PC_GRD_EXIT) fc None m' (seg_rom psegsS)
    /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\ stk psegsS m' lo (bv_unsigned sp + -112) /\ P m'
    /\ munch W m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'.

 
Definition grd_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch W m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ P m'.

 
 
 

Lemma grd_len0 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 -> mem_inv psegsS m ->
  evt psegsS (grd_ret 0 [(lo, bv_unsigned sp)] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold GZ_RD. carve_frame 112%nat STK.
  do 8 zs. do 7 zs. br_true. do 9 zs. do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

 
Lemma grd_noskip : forall (len buf have nxt pos eof past err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past 0 err) -> 0 < len < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_main len buf 0 [(lo, bv_unsigned sp)] (fun m' => rw_cells psegsS m' A (hd have nxt pos eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_RD. carve_frame 112%nat STK.
  do 8 zs. do 7 zs. br_false. do 5 zs. br_true. do 5 zs.
  apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma grd_toskip : forall (len buf have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past skip err) -> 0 < skip < 2^63 -> 0 < len < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_skip len buf skip [(lo, bv_unsigned sp)] (fun m' => rw_cells psegsS m' A (hd have nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_RD. carve_frame 112%nat STK.
  do 8 zs. do 7 zs. br_false. do 5 zs. br_false. do 2 zs.
  apply evt_done. unfold grd_skip. do 24 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
 
 

 
Lemma grs_done : forall (len buf rem have nxt pos eof past err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past rem err) -> 0 < have < 2^31 -> 0 < rem <= have ->
  0 <= nxt -> nxt + have < 2^64 -> - 2^63 <= pos -> pos + have < 2^63 -> mem_inv psegsS m ->
  evt psegsS (grd_main len buf 0 [(A, A + 136)]
               (fun m' => rw_cells psegsS m' A (hd (have - rem) (nxt + rem) (pos + rem) eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HH HR HN1 HN2 HP1 HP2 MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SKIP. do 2 zs. br_false. do 2 zs.
  destruct (Z.eq_dec rem have) as [E|E].
  - subst rem. br_false_s. do 8 zs. do 7 zs. br_true. do 5 zs.
    rewrite ?(Z.mod_small have 4294967296) in GH by lia. rewrite ?(Z.mod_small have 4294967296) by lia.
    rewrite ?Z.sub_diag in GH |- *.
    apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_true_s. do 7 zs. do 6 zs. br_true. do 5 zs.
    rewrite ?(Z.mod_small rem 4294967296) in GH by lia. rewrite ?(Z.mod_small rem 4294967296) by lia.
    rewrite ?Z.sub_diag in GH |- *.
    apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma grs_more : forall (len buf rem have nxt pos eof past err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past rem err) -> 0 < have < 2^31 -> have < rem < 2^63 ->
  0 <= nxt -> nxt + have < 2^64 -> - 2^63 <= pos -> pos + have < 2^63 -> mem_inv psegsS m ->
  evt psegsS (grd_skip len buf (rem - have) [(A, A + 136)]
               (fun m' => rw_cells psegsS m' A (hd (have - have) (nxt + have) (pos + have) eof past (rem - have) err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HH HR HN1 HN2 HP1 HP2 MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SKIP. do 2 zs. br_false. do 2 zs. br_false_s. do 8 zs. do 7 zs. br_false.
  rewrite ?(Z.mod_small have 4294967296) in GH by lia. rewrite ?(Z.mod_small have 4294967296) by lia.
  apply evt_done. unfold grd_skip. do 24 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.



Lemma grs_eof_err : forall (len buf rem nxt pos eof past skip no ao : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd 0 nxt pos eof past skip 0) -> rw_cells psegsS m (A + 136) (zpub no ao) ->
  how = 2 -> eof <> 0 -> - 2^31 <= eof < 2^31 ->
  evt psegsS (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GRD_SERR) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             (wz (-5)) (wz GDC_MSG_EOF) a3 a4 a5 a6 a7 (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27
                             t3 t4 t5 t6)
                        F (wz GZ_ERROR_FN) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH ZP Hw HE HEr. subst how.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SKIP, PC_GRD_SERR, GZ_ERROR_FN, GDC_MSG_EOF.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs. br_false. do 2 zs. br_false. do 5 zs.
  apply evt_done. do 12 eexists. reflexivity.
Qed.

 
Lemma grs_eof_skip : forall (len buf rem nxt pos eof past skip err no ao : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd 0 nxt pos eof past skip err) -> rw_cells psegsS m (A + 136) (zpub no ao) ->
  (how <> 2 \/ err <> 0) -> - 2^31 <= how < 2^31 -> - 2^31 <= err < 2^31 ->
  eof <> 0 -> - 2^31 <= eof < 2^31 ->
  evt psegsS (fun ms' => exists a0 a1,
               ms' = MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
                             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                        F (wz PC_GRD_SERR) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH ZP Hhe Hw Her HE HEr.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SKIP, PC_GRD_SERR.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs.
  destruct (Z.eq_dec how 2) as [E2|N2].
  - assert (Hr : err <> 0) by (destruct Hhe as [N|N]; [contradiction| exact N]). subst how.
    br_false. do 2 zs. br_true.
    apply evt_done. do 2 eexists. reflexivity.
  - br_true.
    apply evt_done. do 2 eexists. reflexivity.
Qed.

 
Lemma grs_past : forall (len buf have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past skip err) -> mem_inv psegsS m ->
  evt psegsS (grd_main len buf 0 [(A, A + 136)] (fun m' => rw_cells psegsS m' A (hd have nxt pos eof 1 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SERR) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SERR. do 8 zs.
  apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma grs_to_fetch : forall (len buf rem nxt pos past skip err : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd 0 nxt pos 0 past skip err) ->
  evt psegsS (fun ms' => exists a1,
               ms' = MS (mkR (wz PC_GRD_SFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SKIP, PC_GRD_SFETCH, GZ_FETCH. do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

 
Lemma grs_fetch_m1 : forall (len buf nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd 0 nxt pos eof past skip err) -> mem_inv psegsS m ->
  evt psegsS (grd_ret 0 [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_SFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SFETCH) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SFETCH. zs. br_false. do 2 zs. br_true. do 9 zs. do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

 
Lemma grs_fetch_loop : forall (len buf r have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past skip err) -> (r = 0 \/ (r = -1 /\ have <> 0)) ->
  0 <= have < 2^31 -> 0 < skip < 2^63 -> mem_inv psegsS m ->
  evt psegsS (grd_skip len buf skip [] (fun m' => rw_cells psegsS m' A (hd have nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_SFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SFETCH) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH Hr HH HS MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SFETCH, PC_GRD_SKIP.
  destruct Hr as [->|[-> Hh]].
  - zs. br_true. do 2 zs. br_true.
    apply evt_done. unfold grd_skip. do 24 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
    apply evt_done. unfold grd_skip. do 24 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma grs_fetch_main : forall (len buf r have nxt pos eof past err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past 0 err) -> (r = 0 \/ (r = -1 /\ have <> 0)) ->
  0 <= have < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_main len buf 0 [] (fun m' => rw_cells psegsS m' A (hd have nxt pos eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_SFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SFETCH) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH Hr HH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SFETCH, PC_GRD_MAIN.
  destruct Hr as [->|[-> Hh]].
  - zs. br_true. do 2 zs. br_false. do 6 zs.
    apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 6 zs.
    apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
 
 

 
Lemma grm_to_memcpy : forall (len buf got have nxt pos eof past skip err : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd have nxt pos eof past skip err) -> 0 < have < 2^31 -> 0 < len < 2^31 ->
  evt psegsS (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len)
                             (wz buf) (wz nxt) (wz (Z.min len have)) a3 a4 a5 a6 a7 (wz buf) (wz got)
                             (wz (Z.min len have)) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz (Z.min len have))
                             (wz len) x27 t3 t4 t5 t6)
                        F (wz GI_MEMCPY) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH HH HL.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_MCPY, GI_MEMCPY. do 2 zs. br_true. do 2 zs. br_false. do 2 zs.
  destruct (Z_lt_le_dec have len) as [E|E].
  - br_true. do 6 zs. rewrite ?(Z.mod_small have 4294967296) by lia. rewrite (Z.min_r len have) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - br_false. do 7 zs. rewrite ?(Z.mod_small len 4294967296) by lia. rewrite (Z.min_l len have) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

 
Lemma grm_cpy_more : forall (len buf got k have nxt pos eof past skip : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past skip 0) -> 0 < k <= have -> have < 2^31 -> k < len < 2^31 ->
  0 <= nxt -> nxt + have < 2^64 -> - 2^63 <= pos -> pos + have < 2^63 -> 0 <= buf -> buf + len < 2^64 ->
  0 <= got < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_main (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells psegsS m' A (hd (have - k) (nxt + k) (pos + k) eof past skip 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) (wz k) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz k) x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MCPY) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HH HL HN1 HN2 HP1 HP2 HB1 HB2 HG MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MCPY, PC_GRD_MAIN. do 9 zs. do 9 zs. br_false. zs. replace (Z.b2z (0 <? 1)) with 1 by reflexivity. br_true.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma grm_cpy_exit : forall (len buf got k have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past skip err) -> 0 < k <= have -> have < 2^31 -> k <= len < 2^31 ->
  (len - k = 0 \/ err <> 0) -> - 2^31 <= err < 2^31 ->
  0 <= nxt -> nxt + have < 2^64 -> - 2^63 <= pos -> pos + have < 2^63 -> 0 <= buf -> buf + len < 2^64 ->
  0 <= got < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_exit (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells psegsS m' A (hd (have - k) (nxt + k) (pos + k) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) (wz k) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz k) x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MCPY) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HH HL Hx Her HN1 HN2 HP1 HP2 HB1 HB2 HG MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MCPY, PC_GRD_EXIT. do 9 zs. do 9 zs.
  destruct (Z.eq_dec (len - k) 0) as [E0|N0].
  - br_true.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. unfold grd_exit. do 25 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - assert (He : err <> 0) by (destruct Hx as [E|E]; [contradiction| exact E]).
    br_false. zs.
    replace (Z.b2z (err mod 18446744073709551616 <? 1)) with 0
      by (destruct (Z.ltb_spec (err mod 18446744073709551616) 1); [exfalso; Z.div_mod_to_equations; lia| reflexivity]).
    br_false. zs.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. unfold grd_exit. do 25 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.



Lemma grm_eof_err : forall (len buf got nxt pos eof past skip no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd 0 nxt pos eof past skip 0) -> rw_cells psegsS m (A + 136) (zpub no ao) ->
  how = 2 -> eof <> 0 -> - 2^31 <= eof < 2^31 -> 0 < len < 2^31 ->
  evt psegsS (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GRD_EXIT) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             (wz (-5)) (wz GDC_MSG_EOF) a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1)
                             (wz 4294967295) (wz 11) (wz 0) (wz len) x27 t3 t4 t5 t6)
                        F (wz GZ_ERROR_FN) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH ZP Hw HE HEr HL. subst how.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_EXIT, GZ_ERROR_FN, GDC_MSG_EOF.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs. br_false. do 3 zs. br_true. do 2 zs. br_false. do 2 zs. br_false. do 5 zs.
  apply evt_done. do 12 eexists. reflexivity.
Qed.

 
Lemma grm_eof_skip : forall (len buf got nxt pos eof past skip err no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd 0 nxt pos eof past skip err) -> rw_cells psegsS m (A + 136) (zpub no ao) ->
  (how <> 2 \/ err <> 0) -> - 2^31 <= how < 2^31 -> - 2^31 <= err < 2^31 ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> 0 < len < 2^31 ->
  evt psegsS (fun ms' => exists a0 a1 x25 x26,
               ms' = MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
                             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
                        F (wz PC_GRD_EXIT) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH ZP Hhe Hw Her HE HEr HL.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_EXIT.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs. br_false. do 3 zs. br_true. do 2 zs.
  destruct (Z.eq_dec how 2) as [E2|N2].
  - assert (Hr : err <> 0) by (destruct Hhe as [N|N]; [contradiction| exact N]). subst how.
    br_false. do 2 zs. br_true.
    apply evt_done. do 4 eexists. reflexivity.
  - br_true.
    apply evt_done. do 4 eexists. reflexivity.
Qed.

 
Lemma grm_exit_past : forall (len buf got have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past skip err) -> 0 < len < 2^31 -> eof <> 0 -> - 2^31 <= eof < 2^31 ->
  0 <= got < 2^63 -> mem_inv psegsS m ->
  evt psegsS (grd_ret got [(A, A + 136)] (fun m' => rw_cells psegsS m' A (hd have nxt pos eof 1 skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HL HE HEr HG MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_EXIT. zs. br_false. do 2 zs. br_false. do 9 zs. do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

 
Lemma grm_exit_nopast : forall (len buf got have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past skip err) -> 0 <= len < 2^31 -> (len = 0 \/ eof = 0) ->
  - 2^31 <= eof < 2^31 -> 0 <= got < 2^63 -> mem_inv psegsS m ->
  evt psegsS (grd_ret got [] (fun m' => rw_cells psegsS m' A (hd have nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HL Hx HEr HG MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_EXIT. zs.
  destruct (Z.eq_dec len 0) as [E0|N0].
  - subst len. br_true. do 8 zs. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
  - assert (He : eof = 0) by (destruct Hx as [E|E]; [contradiction| exact E]). subst eof.
    br_false. do 2 zs. br_true. do 8 zs. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

 
Lemma grm_to_fetch : forall (len buf got nxt pos past skip err : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd 0 nxt pos 0 past skip err) -> (how = 0 \/ len < 2 * size) -> - 2^31 <= how < 2^31 ->
  0 <= size < 2^30 -> 0 < len < 2^31 ->
  evt psegsS (fun ms' => exists a1 x25 x26 x27,
               ms' = MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             x25 x26 x27 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH Hsm Hw Hsz HL.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_MFETCH, GZ_FETCH.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  destruct (Z.eq_dec how 0) as [E0|N0].
  - subst how. br_true. do 2 zs.
    apply evt_done. do 4 eexists. reflexivity.
  - assert (Hs : len < 2 * size) by (destruct Hsm as [E|E]; [contradiction| exact E]).
    br_false. do 4 zs. rewrite ?grd_swrap_shl1 by lia. br_false. do 2 zs.
    apply evt_done. do 4 eexists. reflexivity.
Qed.

 
Lemma grm_fetch_ok : forall (len buf got r have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd have nxt pos eof past skip err) -> (r = 0 \/ (r = -1 /\ have <> 0)) ->
  0 <= have < 2^31 -> 0 < len < 2^31 ->
  evt psegsS (fun ms' => exists a0,
               ms' = MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             x25 x26 x27 t3 t4 t5 t6)
                        F (wz PC_GRD_MAIN) fc None m (seg_rom psegsS))
    (MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MFETCH) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH Hr HH HL.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MFETCH, PC_GRD_MAIN.
  destruct Hr as [->|[-> Hh]].
  - zs. br_false. do 3 zs. br_false. zs. br_true.
    apply evt_done. eexists. reflexivity.
  - zs. br_true. do 5 zs. br_false. zs. b2z_fix. br_true.
    apply evt_done. eexists. reflexivity.
Qed.

 
Lemma grm_fetch_m1 : forall (len buf got nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd 0 nxt pos eof past skip err) -> 0 < len < 2^31 ->
  evt psegsS (fun ms' => exists a0,
               ms' = MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             x25 x26 x27 t3 t4 t5 t6)
                        F (wz PC_GRD_EXIT) fc None m (seg_rom psegsS))
    (MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6
             a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MFETCH) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH HL.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MFETCH, PC_GRD_EXIT.
  zs. br_true. do 5 zs. br_false. zs. b2z_fix. br_false. zs.
  apply evt_done. eexists. reflexivity.
Qed.

 
Lemma grm_to_gzip : forall (len buf got nxt pos past skip err no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd 0 nxt pos 0 past skip err) -> rw_cells psegsS m (A + 136) (zpub no ao) ->
  how <> 0 -> how <> 1 -> - 2^31 <= how < 2^31 -> 0 <= size < 2^30 -> 2 * size <= len < 2^31 ->
  0 <= buf < 2^64 -> mem_inv psegsS m ->
  evt psegsS (fun ms' => exists a1 m',
               ms' = MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz 0) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz GDC_DECOMP) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' A (hd 0 nxt pos 0 past skip err)
               /\ rw_cells psegsS m' (A + 136) (zpub buf len)
               /\ munch [(A + 136, A + 184)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH ZP Hw0 Hw1 Hw Hsz HL HB MI.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_MDEC, GDC_DECOMP.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs. br_true. do 2 zs. br_false. do 4 zs. rewrite ?grd_swrap_shl1 by lia.
  br_true. zs. br_true. do 4 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold gz_head; exact GH|].
  split; [unfold zs_head; rewrite ?(Z.mod_small len 4294967296) in ZP by lia; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.



Lemma grm_dec_more : forall (len buf got k nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd k nxt pos eof past skip err) -> 0 <= k < len -> len < 2^31 ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 <= buf -> buf + len < 2^64 -> 0 <= got < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_main (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells psegsS m' A (hd 0 nxt (pos + k) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MDEC) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL HP1 HP2 HB1 HB2 HG MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC, PC_GRD_MAIN. do 6 zs. do 6 zs. br_false. zs. br_true.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma grm_dec_exit : forall (len buf got k r nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd k nxt pos eof past skip err) -> 0 <= k <= len -> len < 2^31 ->
  (len - k = 0 \/ r <> 0) -> - 2^63 <= r < 2^63 ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 <= buf -> buf + len < 2^64 -> 0 <= got < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_exit (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells psegsS m' A (hd 0 nxt (pos + k) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MDEC) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL Hx Hr HP1 HP2 HB1 HB2 HG MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC, PC_GRD_EXIT. do 6 zs. do 6 zs.
  destruct (Z.eq_dec (len - k) 0) as [E0|N0].
  - br_true.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. unfold grd_exit. do 25 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - assert (Hr0 : r <> 0) by (destruct Hx as [E|E]; [contradiction| exact E]).
    br_false. zs. br_false. zs.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. unfold grd_exit. do 25 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

End Read.
