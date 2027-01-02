(** * DU/Zc/ZcU2TopU: uncompress2 on U, the straight-line walks around its inflate loop (mmap-port, ZC_U / ZC_P).

    uncompress2(dest, destLen, source, sourceLen) on the UBSan image (f_uncompress2,                                      ):
    a 176-byte frame (8 bytes at sp, the last of them the one-byte buffer used when *destLen = 0; the z_stream at sp + 8; s5
    .. s0 and ra above it), the two pointer traps, len = *sourceLen, left = *destLen (or 1 into the buffer), *destLen = 0,
    next_in = source, avail_in = 0, zalloc = zfree = opaque = 0, inflateInit_, then next_out = dest, avail_out = 0, the cap
    s5 = 2^32 - 1, the loop, and the tail (the stores to *sourceLen and *destLen, inflateEnd, the rc). The shapes follow unit-d's ZcC2TopU.
    This file: every straight-line walk outside the loop and the three calls. u2_pro (entry to inflateInit_), u2_epi,
    u2_fail / u2_ok0 (inflateInit_'s two returns), u2_exit (the loop's exit to inflateEnd, by dest), u2_tail1 / u2_tail2
    (inflateEnd's two returns to the rc and the epilogue; u2_rc0 is their common part). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma bv_eqb_lit0' : forall e, -2^63 <= e < 2^64 -> bv_eqb (Z_to_bv 64 e) (Z_to_bv 64 0) = (e =? 0).
Proof.
  intros e He. unfold bv_eqb. rewrite !unsigned_lit_wrap. change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec e 0) as [E|E].
  - subst e. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_lit : forall x, 0 <= x < 2^32 -> bv_unsigned (zx32 (Z_to_bv 64 x)) = x.
Proof. intros x H. unfold zx32. rewrite (unsigned_lit x) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. Qed.

Lemma bv_eqb_lits_u : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. rewrite !unsigned_lit by lia. reflexivity.
Qed.

(** the buffer path's left = 1 test: total_out <> 0 and err = Z_BUF_ERROR, as the four instructions compute it *)
Lemma u2_bufcond : forall err tot, -2^31 <= err < 2^31 -> 0 <= tot ->
  bv_eqb (Z_to_bv 64 (Z.land (Z.b2z ((err + 5) mod 18446744073709551616 <? 1)) (Z.b2z (0 <? tot)))) (Z_to_bv 64 0)
  = negb (negb (tot =? 0) && (err =? Z_BUF_ERROR)).
Proof.
  intros err tot E T.
  assert (E1 : ((err + 5) mod 18446744073709551616 <? 1) = (err =? Z_BUF_ERROR)).
  { unfold Z_BUF_ERROR. destruct (Z.eqb_spec err (-5)) as [->|NE]; [reflexivity|].
    apply Z.ltb_ge. Z.div_mod_to_equations. lia. }
  assert (E2 : (0 <? tot) = negb (tot =? 0)).
  { destruct (Z.eqb_spec tot 0) as [->|NE]; [reflexivity| apply Z.ltb_lt; lia]. }
  rewrite E1, E2. destruct (err =? Z_BUF_ERROR), (tot =? 0); reflexivity.
Qed.

Lemma bv_eqb_lits_s : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. rewrite !unsigned_lit_wrap. change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec a b) as [->|NE].
  - apply Z.eqb_refl.
  - apply Z.eqb_neq. intro E. apply NE. Z.div_mod_to_equations. lia.
Qed.

(** the rc's last test, beq s3,(-avail_out): left = -avail_out (mod 2^64) iff left + avail_out wraps to 0 *)
Lemma u2_negcond : forall lft ao, 0 <= lft < 2^64 -> 0 <= ao < 2^32 ->
  bv_eqb (Z_to_bv 64 lft) (Z_to_bv 64 (0 - ao)) = (wrap64 (lft + ao) =? 0).
Proof.
  intros lft ao L A. unfold bv_eqb. rewrite !unsigned_lit_wrap, ZIface.wrap64_mod.
  change (2^64)%Z with 18446744073709551616%Z. rewrite (Z.mod_small lft) by lia.
  destruct (Z.eqb_spec ((lft + ao) mod 18446744073709551616) 0) as [E|E].
  - apply Z.eqb_eq. Z.div_mod_to_equations. lia.
  - apply Z.eqb_neq. intro E'. apply E. Z.div_mod_to_equations. lia.
Qed.

(* ===================================================================================================================
   zlib 1.4 (      ,           ): RE-CUT for uncompress2_z on the UBSan image (__libc_start_main+0x30; uncompress2 and uncompress
   are wrappers). Generated by                       from the plain re-cut DP/Zc/ZcU2TopP.v: the UBSan code is the
   plain code plus the two alignment traps of the prologue (`andi a1,a3,7 ; bnez` and `andi a1,s0,7 ; bnez`, to the
   unimp at +0x198), so u2_pro takes `dlc mod 8 = 0` and `slc mod 8 = 0` and every later offset is the plain one +
   0x10: inflateInit_ returns to +0x8c, the output refill is +0xcc, the exit +0x118, inflateEnd returns to +0x14c,
   the epilogue is +0x178. The 1.3.1 Section Pro follows as commented-out text (its code is gone).
   =================================================================================================================== *)
Lemma u2_or_nz : forall a b, 0 < a < 2^63 -> 0 <= b < 2^64 -> bv_eqb (Z_to_bv 64 (Z.lor a b)) (Z_to_bv 64 0) = false.
Proof.
  intros a b Ha Hb.
  assert (N : Z.lor a b <> 0) by (intro E; apply ZBridge.zb_lor_eq0 in E; lia).
  assert (P : 0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  assert (R : Z.lor a b < 2 ^ 64).
  { apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
    apply Z.max_lub_lt; [apply Z.log2_lt_pow2; lia|].
    destruct (Z.eq_dec b 0) as [->|NB]; [cbn; lia| apply Z.log2_lt_pow2; lia]. }
  unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. exact N.
Qed.

(** the rc's last test, `xor a1,a0,-5 ; or a1,a1,s3 ; bnez a1`, when err is not Z_BUF_ERROR *)
Lemma u2_xor_or_nz : forall e l, -2^31 <= e < 2^31 -> e <> -5 -> 0 <= l < 2^64 ->
  bv_eqb (Z_to_bv 64 (Z.lor (Z.lxor (e mod 18446744073709551616) 18446744073709551611) l)) (Z_to_bv 64 0) = false.
Proof.
  intros e l He Ne Hl.
  assert (EM : 0 <= e mod 18446744073709551616 < 18446744073709551616) by (apply Z.mod_pos_bound; lia).
  set (a := Z.lxor (e mod 18446744073709551616) 18446744073709551611).
  assert (A0 : 0 <= a) by (unfold a; apply Z.lxor_nonneg; split; intros _; lia).
  assert (AN : a <> 0).
  { unfold a. intro E. apply Z.lxor_eq in E. Z.div_mod_to_equations. lia. }
  assert (AR : a < 2 ^ 64).
  { apply Z.log2_lt_pow2; [lia|]. unfold a.
    eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|]. apply Z.max_lub_lt.
    - destruct (Z.eq_dec (e mod 18446744073709551616) 0) as [->|NZ]; [cbn; lia|].
      apply Z.log2_lt_pow2; [lia| change (2 ^ 64) with 18446744073709551616; lia].
    - apply Z.log2_lt_pow2; [lia| change (2 ^ 64) with 18446744073709551616; lia]. }
  assert (N : Z.lor a l <> 0) by (intro E; apply ZBridge.zb_lor_eq0 in E; lia).
  assert (P : 0 <= Z.lor a l) by (apply Z.lor_nonneg; lia).
  assert (R : Z.lor a l < 2 ^ 64).
  { apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
    apply Z.max_lub_lt; [apply Z.log2_lt_pow2; lia|].
    destruct (Z.eq_dec l 0) as [->|NB]; [cbn; lia| apply Z.log2_lt_pow2; lia]. }
  unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. exact N.
Qed.

Section Pro14.
  Context {rc : runConstT}.

  (** the prologue, from uncompress2_z's entry to inflateInit_'s: the frame, the four argument checks, len and left
      read, next_in = source, avail_in = 0, the three hook words *)
  Lemma u2_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src slc dlen slen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32720 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) -> 0 <= dlen < 2^64 ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> 0 < slc -> slc mod 8 = 0 -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    0 <= slen < 2^63 -> 0 < dst < 2^63 -> 0 < src < 2^63 ->
    (forall (m1 : mem) (j1 j2 : list byte) (a3' : word),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -160) ->
       rw_cells psegs m1 (bv_unsigned sp + -160)
         [C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
          CB 24 j2; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 dlen)] -> rw_cells psegs m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -160, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -160)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 (bv_unsigned sp + -160)) (Z_to_bv 64 AddrU.d_lit_zlib_version)
                            (Z_to_bv 64 112) a3' a4 a5 a6 a7
                            (Z_to_bv 64 dst) (Z_to_bv 64 slen) (Z_to_bv 64 dlen) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateInit_) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc)
                         a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_uncompress2_z) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src slc dlen slen
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP DLR SLC S0 S8 SH SSEP DS SLR DSTR SRCR K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -160, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 160%nat ST.
    (* addi sp,sp,-160 ; sd ra / s0 .. s4 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* mv s2,a0 ; li a0,-2 ; beqz a3 (sourceLen's cell NULL) *)
    do 3 zstep. rewrite (bv_eqb_lit0' slc) by lia.
    replace (slc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s1,a3 ; mv s0,a1 ; andi a1,a3,7 ; bnez a1 (UBSan: a misaligned sourceLen cell traps) *)
    do 4 zstep. rewrite (land7_mod8 slc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* beqz s0 (destLen's cell NULL) *)
    zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* ld s3,0(s1) ; snez a1,s3 ; seqz a3,a2 ; and a1,a3,a1 ; bnez a1 (len > 0 with source NULL) *)
    do 5 zstep.
    first [ lazymatch goal with |- context [bv_eqb (Z_to_bv 64 ?e) (Z_to_bv 64 0)] =>
              replace e with 0
                by (symmetry;
                    repeat match goal with |- context [?a <? 1] =>
                             replace (a <? 1) with false
                               by (symmetry; apply Z.ltb_ge;
                                   first [ lia | rewrite Z.mod_small by lia; lia
                                         | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
                                           rewrite Z.mod_small by lia; lia ])
                           end; reflexivity)
            end
          | lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "S4-PROBE u2_pro pc after the source check:" pc end; fail 1 ].
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* andi a1,s0,7 ; bnez a1 (UBSan: a misaligned destLen cell traps) *)
    do 2 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld s4,0(s0) ; bnez s2 (dest non-NULL: taken, over the left > 0 check) *)
    do 2 zstep. rewrite (bv_eqb_lit0' dst) by lia.
    replace (dst =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota delta [negb].
    (* sd a2,0(sp) ; sw zero,8(sp) ; sd zero,64/72/80(sp) ; auipc ; mv a0,sp ; addi a1 ; li a2,112 ; jal inflateInit_ *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact (K _ _ _ _ MI ST FR DLC SLC MU WM).
  Qed.

  (** the epilogue (+0x168): the five saved registers and ra back, sp up 160, ret *)
  Lemma u2_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x178))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP FR SP0 SPH K.
    do 8 zstep.
    exact K.
  Qed.

  (** inflateInit_ failed (+0x7c, a0 = its code, nonzero): straight to the epilogue *)
  Lemma u2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP rcv : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= rcv < 2^31 -> rcv <> 0 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4'
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x8c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP rcv FR SP0 SPH RCR RC0 K.
    (* bnez a0 (taken) *)
    zstep. rewrite (bv_eqb_lit0' rcv) by lia.
    replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact RC0). cbv beta iota delta [negb].
    exact (u2_epi Q m F fc _ gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 ra s0 s1 s2 s3 s4 SP FR SP0 SPH K).
  Qed.

  (** inflateInit_ succeeded (+0x7c, a0 = 0), dest non-NULL: next_out = dest, avail_out = 0, the cap s2 = 2^32 - 1, then
      the output refill (+0xbc) *)
  Lemma u2_ok0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (no ao : word)
      (SP dlc slc dst len lf : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 24) [C8 no] -> rw_cells psegs m (SP + 32) [C4 ao] ->
    0 < dst < 2^63 -> 0 <= lf < 2^64 ->
    (forall (m' : mem) (a0' a1' : word), mem_inv psegs m' -> munch [(SP + 24, SP + 36)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (SP + 24) [C8 (Z_to_bv 64 dst)] -> rw_cells psegs m' (SP + 32) [C4 (Z_to_bv 64 0)] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a0' a1' a2 a3 a4 a5 a6 a7
                            (Z_to_bv 64 4294967295) (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0xcc))) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 dst) (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x8c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 no ao SP dlc slc dst len lf
           MI CNO CAO DSTR LFR K.
    pose proof (munch_refl [(SP + 24, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bnez a0 (not taken) *)
    zstep. replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* or a0,s2,s4 ; bnez a0 (taken: dest <> 0) *)
    do 2 zstep. rewrite (u2_or_nz dst lf DSTR LFR). cbv beta iota delta [negb].
    (* sd s2,24(sp) ; sw zero,32(sp) ; li a1,-1 ; srli s2,a1,32 ; beqz zero (taken) *)
    do 5 zstep.
    exact (K _ _ _ MI MU WM CNO CAO).
  Qed.
End Pro14.

Section Exit14.
  Context {rc : runConstT}.

  (** the loop's exit (+0x108, a0 = err): len += avail_in, *sourceLen -= len, *destLen -= left + avail_out, then
      inflateEnd(&stream) with s0 = err (returning to +0x13c). [s3'] is the register holding len + avail_in *)
  Lemma u2_exit : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SP dlc slc len lf err ai ao slen dl0 : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 8) [C4 (Z_to_bv 64 ai)] -> rw_cells psegs m (SP + 32) [C4 (Z_to_bv 64 ao)] ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> rw_cells psegs m dlc [C8 (Z_to_bv 64 dl0)] ->
    0 <= ai < 2^32 -> 0 <= ao < 2^32 -> 0 <= len < 2^64 -> 0 <= lf < 2^64 -> 0 <= slen < 2^64 -> 0 <= dl0 < 2^64 ->
    -2^31 <= err < 2^31 -> 0 <= SP -> SP + 160 <= 2^47 -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (forall (m' : mem) (a1' a2' a3' s3' : word), mem_inv psegs m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' slc [C8 (Z_to_bv 64 (slen - (len + ai)))] ->
       rw_cells psegs m' dlc [C8 (Z_to_bv 64 (dl0 - (lf + ao)))] ->
       s3' = Z_to_bv 64 (len + ai) ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x14c))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 err) (Z_to_bv 64 slc) (Z_to_bv 64 SP) a1' a2' a3' a4 a5 a6 a7
                            s2 s3' (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateEnd) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                         s2 (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x118))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           SP dlc slc len lf err ai ao slen dl0 MI CAI CAO SLC DLC AIR AOR LENR LFR SLR DLR ERR SP0 SPH DS K.
    pose proof (munch_refl [(slc, slc + 8); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* lwu a1,8(sp) ; ld a2,0(s1) ; lwu a3,32(sp) ; add s3,s3,a1 ; sub a1,a2,s3 ; sd a1,0(s1) ; ld a1,0(s0) ;
       add a3,s4,a3 ; sub a1,a1,a3 ; sd a1,0(s0) ; mv s0,a0 ; mv a0,sp ; jal inflateEnd *)
    do 13 zstep.
    rewrite ?(zx32_lit ai AIR), ?(zx32_lit ao AOR) in *.
    refine (K _ _ _ _ _ MI MU WM _ _ _).
    - first [ lazymatch type of SLC with rw_cells _ _ _ [C8 (Z_to_bv 64 ?e)] =>
                refine (eq_ind_r (fun w => rw_cells psegs _ slc [C8 w]) SLC _);
                apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
                change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
              end
            | lazymatch type of SLC with ?T => idtac "S4-PROBE u2_exit slc cell:" T end; fail 1 ].
    - first [ lazymatch type of DLC with rw_cells _ _ _ [C8 (Z_to_bv 64 ?e)] =>
                refine (eq_ind_r (fun w => rw_cells psegs _ dlc [C8 w]) DLC _);
                apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
                change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
              end
            | lazymatch type of DLC with ?T => idtac "S4-PROBE u2_exit dlc cell:" T end; fail 1 ].
    - first [ reflexivity
            | apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
              change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
            | lazymatch goal with |- ?G => idtac "S4-PROBE u2_exit s3:" G end; fail 1 ].
  Qed.

  (** the rc, after inflateEnd (+0x13c, s0 = err, s3 = len): Z_STREAM_END gives Z_OK, Z_NEED_DICT gives Z_DATA_ERROR,
      Z_BUF_ERROR with len = 0 gives Z_DATA_ERROR, any other err is returned; then the epilogue *)
  Lemma u2_rc : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP err ln : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= err < 2^31 -> 0 <= ln < 2^64 ->
    (forall a1' : word,
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1
                            (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK
                                         else if err =? Z_NEED_DICT then Z_DATA_ERROR
                                         else if (err =? Z_BUF_ERROR) && (ln =? 0) then Z_DATA_ERROR
                                         else err))
                            a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 err) s1' a0 a1 a2 a3 a4 a5 a6 a7
                         s2' (Z_to_bv 64 ln) s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x14c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP err ln FR SP0 SPH ERR LNR K.
    (* li a1,1 ; beq s0,a1 *)
    do 2 zstep. rewrite (bv_eqb_lits_s err 1) by lia.
    destruct (Z.eqb_spec err 1) as [E1|N1]; cbv beta iota.
    - (* Z_STREAM_END: li a0,0 ; the epilogue *)
      zstep. subst err.
      eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
    - (* mv a0,s0 ; li a1,2 ; beq s0,a1 *)
      do 3 zstep. rewrite (bv_eqb_lits_s err 2) by lia.
      destruct (Z.eqb_spec err 2) as [E2|N2]; cbv beta iota.
      + (* Z_NEED_DICT: li a0,-3 ; j epilogue *)
        do 2 zstep. subst err.
        eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
      + (* xor a1,a0,-5 ; or a1,a1,s3 ; bnez a1 *)
        do 3 zstep.
        replace (if err =? Z_STREAM_END then Z_OK else if err =? Z_NEED_DICT then Z_DATA_ERROR
                 else if (err =? Z_BUF_ERROR) && (ln =? 0) then Z_DATA_ERROR else err)
          with (if (err =? -5) && (ln =? 0) then -3 else err) in K
          by (unfold Z_STREAM_END, Z_NEED_DICT, Z_BUF_ERROR, Z_DATA_ERROR, Z_OK;
              replace (err =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1);
              replace (err =? 2) with false by (symmetry; apply Z.eqb_neq; exact N2); reflexivity).
        destruct (Z.eqb_spec err (-5)) as [E5|N5]; [destruct (Z.eqb_spec ln 0) as [L0|LN]|];
          cbv beta iota delta [negb andb] in K.
        * (* Z_BUF_ERROR, len = 0: not taken ; li a0,-3 ; j epilogue *)
          subst err. subst ln.
          lazymatch goal with |- context [bv_eqb ?x (Z_to_bv 64 0)] =>
            let b := eval vm_compute in (bv_eqb x (Z_to_bv 64 0)) in change (bv_eqb x (Z_to_bv 64 0)) with b end.
          cbv beta iota delta [negb]. do 2 zstep.
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
        * (* Z_BUF_ERROR, len <> 0: taken, err returned *)
          subst err.
          lazymatch goal with |- context [Z.lor ?x ln] => let v := eval vm_compute in x in change x with v end.
          rewrite Z.lor_0_l, (bv_eqb_lit0' ln) by lia.
          replace (ln =? 0) with false by (symmetry; apply Z.eqb_neq; exact LN).
          cbv beta iota delta [negb].
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
        * (* any other err: taken, err returned *)
          rewrite (u2_xor_or_nz err ln ERR N5 LNR). cbv beta iota delta [negb].
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
  Qed.
End Exit14.

Section Wrap14.
  Context {rc : runConstT}.

  (* zlib 1.4 (      ,           ): the two wrappers over uncompress2_z (NEW lemmas; the 1.3.1 image had uncompress2's
     body at uncompress2 and a 16-byte uncompress wrapper over it).
     uncompress2 (AddrU.f_uncompress2, a 48-byte frame: 8 junk bytes, the copy of *sourceLen at sp + 8, the copy of
     *destLen at sp + 16, s1, s0, ra): UBSan's checks of destLen and sourceLen (NULL, misaligned), both copies in,
     jal uncompress2_z with a1 = sp + 16 and a3 = sp + 8 (return +0x4c); then both copies out and the epilogue.
     uncompress (AddrU.f_uncompress, a 32-byte frame: sourceLen BY VALUE at sp + 0, the copy of *destLen at sp + 8,
     s0, ra): the checks of destLen, the copy in, jal uncompress2_z with a1 = sp + 8 and a3 = sp (return +0x34); then
     the copy of destLen out and the epilogue. *)
  Lemma u2w_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc slc dlen slen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> 0 < slc -> slc mod 8 = 0 -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) ->
    (forall (m1 : mem) (j0 : list byte),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -48) ->
       rw_cells psegs m1 (bv_unsigned sp + -48)
         [CB 8 j0; C8 (Z_to_bv 64 slen); C8 (Z_to_bv 64 dlen); C8 s1; C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 dlen)] -> rw_cells psegs m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x4c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                            (Z_to_bv 64 slc) (Z_to_bv 64 dlc) a0 (Z_to_bv 64 (bv_unsigned sp + -32)) a2
                            (Z_to_bv 64 (bv_unsigned sp + -40)) a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_uncompress2_z) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 (Z_to_bv 64 slc) a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_uncompress2) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo dlc slc dlen slen MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP SLC S0 S8 SH SSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 48%nat ST.
    (* addi sp,sp,-48 ; sd ra,40(sp) ; sd s0,32(sp) ; sd s1,24(sp) ; beqz a1 (destLen = NULL traps) *)
    do 5 zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s1,a1 ; andi a1,a1,7 ; bnez a1 (a misaligned destLen traps) *)
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* mv s0,a3 ; ld a1,0(s1) ; sd a1,16(sp) ; beqz a3 (sourceLen = NULL traps) *)
    do 4 zstep. rewrite (bv_eqb_lit0' slc) by lia.
    replace (slc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* andi a1,s0,7 ; bnez a1 (a misaligned sourceLen traps) *)
    do 2 zstep. rewrite (land7_mod8 slc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld a1,0(s0) ; sd a1,8(sp) ; addi a1,sp,16 ; addi a3,sp,8 ; jal uncompress2_z *)
    do 5 zstep.
    exact (K _ _ MI ST FR DLC SLC MU WM).
  Qed.

  Lemma u2w_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 oldd olds : word) (SP dlc slc dl' sl' : Z) (j0 : list byte),
    mem_inv psegs m ->
    rw_cells psegs m SP [CB 8 j0; C8 (Z_to_bv 64 sl'); C8 (Z_to_bv 64 dl'); C8 s1; C8 s0; C8 ra] ->
    rw_cells psegs m dlc [C8 oldd] -> rw_cells psegs m slc [C8 olds] ->
    0 <= SP -> SP + 48 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> 0 < slc -> slc + 8 <= 2^47 ->
    (SP + 48 <= dlc \/ dlc + 8 <= SP) -> (SP + 48 <= slc \/ slc + 8 <= SP) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (forall (m' : mem) (a1' a2' : word), mem_inv psegs m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' dlc [C8 (Z_to_bv 64 dl')] -> rw_cells psegs m' slc [C8 (Z_to_bv 64 sl')] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 48)) gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 slc) (Z_to_bv 64 dlc) a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x4c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 oldd olds SP dlc slc dl' sl' j0 MI FR DLC SLC SP0 SPH D0 DH S0 SH DSEP SSEP DS K.
    pose proof (munch_refl [(slc, slc + 8); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a1,8(sp) ; ld a2,16(sp) ; sd a1,0(s0) ; sd a2,0(s1) ; ld ra,40(sp) ; ld s0,32(sp) ; ld s1,24(sp) ;
       addi sp,sp,48 ; ret *)
    do 9 zstep.
    exact (K _ _ _ MI MU WM DLC SLC).
  Qed.

  Lemma uw_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen slen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    (forall (m1 : mem),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -32) ->
       rw_cells psegs m1 (bv_unsigned sp + -32) [C8 (Z_to_bv 64 slen); C8 (Z_to_bv 64 dlen); C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 dlen)] ->
       munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress + 0x34))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) s1 a0 (Z_to_bv 64 (bv_unsigned sp + -24)) a2
                            (Z_to_bv 64 (bv_unsigned sp + -32)) a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_uncompress2_z) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 (Z_to_bv 64 slen) a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_uncompress) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo dlc dlen slen MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 32%nat ST.
    (* addi sp,sp,-32 ; sd ra,24(sp) ; sd s0,16(sp) ; beqz a1 (destLen = NULL traps) *)
    do 4 zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s0,a1 ; andi a1,a1,7 ; bnez a1 (a misaligned destLen traps) *)
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld a1,0(s0) ; sd a1,8(sp) ; sd a3,0(sp) ; addi a1,sp,8 ; mv a3,sp ; jal uncompress2_z *)
    do 6 zstep.
    exact (K _ MI ST FR DLC MU WM).
  Qed.

  Lemma uw_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 old sl' : word) (SP dlc dl' : Z),
    mem_inv psegs m ->
    rw_cells psegs m SP [C8 sl'; C8 (Z_to_bv 64 dl'); C8 s0; C8 ra] -> rw_cells psegs m dlc [C8 old] ->
    0 <= SP -> SP + 32 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> (SP + 32 <= dlc \/ dlc + 8 <= SP) ->
    (forall (m' : mem) (a1' : word), mem_inv psegs m' -> munch [(dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' dlc [C8 (Z_to_bv 64 dl')] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) s1 a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress + 0x34))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 old sl' SP dlc dl' MI FR DLC SP0 SPH D0 DH DSEP K.
    pose proof (munch_refl [(dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a1,8(sp) ; sd a1,0(s0) ; ld ra,24(sp) ; ld s0,16(sp) ; addi sp,sp,32 ; ret *)
    do 6 zstep.
    exact (K _ _ MI MU WM DLC).
  Qed.
End Wrap14.

(* ---- zlib 1.4 (      ): from here to the end the 1.3.1 section, kept as commented-out text (its code is gone) ----
Section Pro.
  Context {rc : runConstT}.

  (** the prologue, from uncompress2's entry to inflateInit_'s: the frame, the traps (both pointers nonzero and aligned),
      len and left read, *destLen = 0 (or the buffer when it was 0), the stream's input fields and its three hook words *)
  Lemma u2_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src slc dlen slen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32768 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) -> 0 <= dlen < 2^64 ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> 0 < slc -> slc mod 8 = 0 -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (forall (m1 : mem) (j0 j1 j2 : list byte) (s2v s3v : Z),
       ((dlen = 0 /\ s2v = bv_unsigned sp + -169 /\ s3v = 1) \/ (dlen <> 0 /\ s2v = dst /\ s3v = dlen)) ->
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -176) ->
       rw_cells psegs m1 (bv_unsigned sp + -176)
         [CB 8 j0; C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
          CB 24 j2; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 0)] -> rw_cells psegs m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -176, bv_unsigned sp); (dlc, dlc + 8)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x88))) (Z_to_bv 64 (bv_unsigned sp + -176)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 (bv_unsigned sp + -168)) (Z_to_bv 64 AddrU.d_lit_zlib_version)
                            (Z_to_bv 64 112) (Z_to_bv 64 slc) a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 slen) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateInit_) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc)
                         a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_uncompress2) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src slc dlen slen
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP DLR SLC S0 S8 SH SSEP DS K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -176, bv_unsigned sp); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 176%nat ST.
    (* addi sp,sp,-176 ; sd ra / s0 .. s5 *)
    do 8 zstep.
    (* beqz a3 (sourceLen = NULL traps) *)
    zstep. rewrite (bv_eqb_lit0' slc) by lia.
    replace (slc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s1,a3 ; mv s2,a0 ; andi a0,a3,7 ; bnez a0 (misaligned sourceLen traps) *)
    zstep. zstep. zstep. zstep.
    rewrite (land7_mod8 slc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* mv s0,a1 ; beqz a1 (destLen = NULL traps) *)
    zstep. zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* andi a0,s0,7 ; bnez a0 (misaligned destLen traps) *)
    zstep. zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld s3,0(s0) ; ld s4,0(s1) ; beqz s3 *)
    zstep. zstep. zstep.
    rewrite (bv_eqb_lit0' dlen) by lia.
    destruct (Z.eqb_spec dlen 0) as [E0|NE0].
    - (* *destLen = 0: left = 1, dest = the byte at sp + 7. li s3,1 ; addi s2,sp,7 *)
      cbv beta iota. zstep. zstep.
      (* sd a2,8(sp) ; sw zero,16(sp) ; sd zero,72/80/88(sp) ; auipc ; addi a0,sp,8 ; addi a1 ; li a2,112 ; jal inflateInit_ *)
      do 10 zstep.
      subst dlen.
      exact (K _ _ _ _ (bv_unsigned sp + -169) 1 (or_introl (conj eq_refl (conj eq_refl eq_refl))) MI ST FR DLC SLC MU WM).
    - (* sd zero,0(s0) ; j *)
      cbv beta iota. zstep. zstep.
      do 10 zstep.
      exact (K _ _ _ _ dst dlen (or_intror (conj NE0 (conj eq_refl eq_refl))) MI ST FR DLC SLC MU WM).
  Qed.

  (** the epilogue (+0x8c): the six saved registers and ra back, sp up 176, ret *)
  Lemma u2_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP : Z),
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x8c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP FR SP0 SPH K.
    do 9 zstep.
    exact K.
  Qed.

  (** inflateInit_ failed (+0x88, a0 = its code, nonzero): straight to the epilogue *)
  Lemma u2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP rcv : Z),
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    -2^31 <= rcv < 2^31 -> rcv <> 0 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4'
                         s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x88))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP rcv FR SP0 SPH RCR RC0 K.
    zstep. rewrite (bv_eqb_lit0' rcv) by lia.
    replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact RC0). cbv beta iota.
    exact (u2_epi Q m F fc _ gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 SP FR SP0 SPH K).
  Qed.

  (** inflateInit_ succeeded (+0x88, a0 = 0): next_out = dest, avail_out = 0, the cap s5 = 2^32 - 1, then the output refill
      (+0xe0) *)
  Lemma u2_ok0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (no ao : word)
      (SP dlc slc s2v s3v len : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 32) [C8 no] -> rw_cells psegs m (SP + 40) [C4 ao] ->
    (forall (m' : mem) (a1' : word), mem_inv psegs m' -> munch [(SP + 32, SP + 44)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (SP + 32) [C8 (Z_to_bv 64 s2v)] -> rw_cells psegs m' (SP + 40) [C4 (Z_to_bv 64 0)] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1' a2 a3 a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) (Z_to_bv 64 4294967295) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0xe0))) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x88))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 no ao SP dlc slc s2v s3v len
           MI CNO CAO K.
    pose proof (munch_refl [(SP + 32, SP + 44)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz a0 (taken) *)
    zstep. replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota.
    (* sd s2,32(sp) ; sw zero,40(sp) ; li a1,-1 ; srli s5,a1,32 ; beqz a0 (taken) *)
    do 5 zstep.
    exact (K _ _ MI MU WM CNO CAO).
  Qed.

  (** the loop's exit (+0x12c, a0 = err): *sourceLen -= len + avail_in, then by dest: into the caller's buffer, *destLen =
      total_out and inflateEnd (returning to +0x15c); into the byte at sp + 7, left = 1 when total_out <> 0 and err =
      Z_BUF_ERROR, and inflateEnd (returning to +0x18c). s1 = err across inflateEnd *)
  Lemma u2_exit : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SP dlc slc s2v s3v len err ai slen tot : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 16) [C4 (Z_to_bv 64 ai)] -> rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] ->
    rw_cells psegs m (SP + 48) [C8 (Z_to_bv 64 tot)] -> rw_cells psegs m dlc [C8 (Z_to_bv 64 0)] ->
    0 <= ai < 2^32 -> 0 <= len < 2^64 -> 0 <= slen < 2^64 -> 0 <= tot < 2^64 -> -2^31 <= err < 2^31 ->
    0 <= s2v < 2^64 -> 0 <= SP -> SP + 176 <= 2^47 -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (s2v <> SP + 7 -> forall (m' : mem) (a1' a2' a3' : word), mem_inv psegs m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' slc [C8 (Z_to_bv 64 (slen - (len + ai)))] -> rw_cells psegs m' dlc [C8 (Z_to_bv 64 tot)] ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x15c))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 err) (Z_to_bv 64 (SP + 8)) a1' a2' a3' a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateEnd) fc None m' (seg_rom psegs))) ->
    (s2v = SP + 7 -> forall (m' : mem) (a1' a2' a3' : word), mem_inv psegs m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegs m m' -> rw_cells psegs m' dlc [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' slc [C8 (Z_to_bv 64 (slen - (len + ai)))] ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x18c))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 err) (Z_to_bv 64 (SP + 8)) a1' a2' a3' a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 (if negb (tot =? 0) && (err =? Z_BUF_ERROR) then 1 else s3v))
                            (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateEnd) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x12c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP dlc slc s2v s3v len err ai slen tot
           MI CAI SLC TOT DLC AIR LENR SLR TOTR ERR S2R SP0 SPH DS K1 K2.
    pose proof (munch_refl [(slc, slc + 8); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* lwu a2,16(sp) ; ld a3,0(s1) ; ld a1,48(sp) ; add a2,s4,a2 ; sub a3,a3,a2 ; addi a2,sp,7 ; sd a3,0(s1) ; beq s2,a2 *)
    do 8 zstep.
    rewrite (zx32_lit ai AIR) in SLC.
    rewrite (Z_to_bv_eqm (slen - (len + ai) mod 18446744073709551616) (slen - (len + ai))) in SLC
      by (change 18446744073709551616 with (2^64); apply Zminus_mod_idemp_r).
    rewrite (bv_eqb_lits_u s2v (SP + 7)) by lia.
    destruct (Z.eqb_spec s2v (SP + 7)) as [EB|NB].
    - (* the buffer: snez a1,a1 ; addi a2,a0,5 ; seqz a2,a2 ; and a1,a2,a1 ; beqz a1 *)
      cbv beta iota. do 5 zstep.
      rewrite (u2_bufcond err tot) by lia.
      destruct (negb (tot =? 0) && (err =? Z_BUF_ERROR)) eqn:C; cbv beta iota delta [negb].
      + (* li s3,1 ; mv s1,a0 ; addi a0,sp,8 ; jal inflateEnd *)
        do 4 zstep. apply (K2 EB _ _ _ _ MI MU WM DLC SLC).
      + (* mv s1,a0 ; addi a0,sp,8 ; jal inflateEnd *)
        do 3 zstep. apply (K2 EB _ _ _ _ MI MU WM DLC SLC).
    - (* the caller's buffer: mv s1,a0 ; sd a1,0(s0) ; addi a0,sp,8 ; jal inflateEnd *)
      cbv beta iota. do 4 zstep.
      apply (K1 NB _ _ _ _ MI MU WM SLC DLC).
  Qed.

  (** the rc, from +0x194 (s1 = err, s3 = left, err <> Z_NEED_DICT, the case +0x15c / +0x18c settle): Z_STREAM_END gives
      Z_OK, Z_BUF_ERROR with left + avail_out <> 0 (mod 2^64) gives Z_DATA_ERROR, any other err is returned; then the
      epilogue *)
  Lemma u2_rc0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP err lft ao : Z),
    rw_cells psegs m (SP + 40) [C4 (Z_to_bv 64 ao)] ->
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    -2^31 <= err < 2^31 -> err <> Z_NEED_DICT -> 0 <= lft < 2^64 -> 0 <= ao < 2^32 ->
    (forall a1' : word,
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1
                            (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK
                                         else if err =? Z_NEED_DICT then Z_DATA_ERROR
                                         else if (err =? Z_BUF_ERROR) && negb (wrap64 (lft + ao) =? 0) then Z_DATA_ERROR
                                         else err))
                            a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' (Z_to_bv 64 err) a0 a1 a2 a3 a4 a5 a6 a7
                         s2' (Z_to_bv 64 lft) s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x194))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR E2 LR AOR K.
    (* mv a0,s1 ; li a1,1 ; beq s1,a1 *)
    do 3 zstep. rewrite (bv_eqb_lits_s err 1) by lia.
    destruct (Z.eqb_spec err 1) as [E1|N1]; cbv beta iota.
    - (* Z_STREAM_END: li a0,0 ; j epilogue *)
      do 2 zstep. subst err.
      eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
    - (* li a1,-5 ; bne a0,a1 *)
      do 2 zstep. rewrite (bv_eqb_lits_s err (-5)) by lia.
      replace (if err =? Z_STREAM_END then Z_OK else if err =? Z_NEED_DICT then Z_DATA_ERROR
               else if (err =? Z_BUF_ERROR) && negb (wrap64 (lft + ao) =? 0) then Z_DATA_ERROR else err)
        with (if (err =? -5) && negb (wrap64 (lft + ao) =? 0) then -3 else err) in K
        by (unfold Z_STREAM_END, Z_NEED_DICT, Z_BUF_ERROR, Z_DATA_ERROR, Z_OK;
            replace (err =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1);
            replace (err =? 2) with false by (symmetry; apply Z.eqb_neq; exact E2); reflexivity).
      destruct (Z.eqb_spec err (-5)) as [E5|N5]; cbv beta iota delta [negb andb] in K |- *.
      + (* Z_BUF_ERROR: lwu a1,40(sp) ; neg a1,a1 ; beq s3,a1 *)
        do 3 zstep. rewrite (zx32_lit ao) by lia. rewrite (u2_negcond lft ao LR AOR).
        destruct (wrap64 (lft + ao) =? 0); cbv beta iota.
        * (* left + avail_out = 0: err returned *)
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
        * (* li a0,-3 ; j epilogue *)
          do 2 zstep. eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
      + (* any other err, returned *)
        eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
  Qed.

  (** after inflateEnd into the caller's buffer (+0x15c): Z_NEED_DICT gives Z_DATA_ERROR, else the rc at +0x194 *)
  Lemma u2_tail1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP err lft ao : Z),
    rw_cells psegs m (SP + 40) [C4 (Z_to_bv 64 ao)] ->
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    -2^31 <= err < 2^31 -> 0 <= lft < 2^64 -> 0 <= ao < 2^32 ->
    (forall a1' : word,
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1
                            (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK
                                         else if err =? Z_NEED_DICT then Z_DATA_ERROR
                                         else if (err =? Z_BUF_ERROR) && negb (wrap64 (lft + ao) =? 0) then Z_DATA_ERROR
                                         else err))
                            a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' (Z_to_bv 64 err) a0 a1 a2 a3 a4 a5 a6 a7
                         s2' (Z_to_bv 64 lft) s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x15c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR LR AOR K.
    (* li a1,2 ; bne s1,a1 *)
    do 2 zstep. rewrite (bv_eqb_lits_s err 2) by lia.
    destruct (Z.eqb_spec err 2) as [E2|N2]; cbv beta iota delta [negb].
    - (* Z_NEED_DICT: j ; li a0,-3 ; j epilogue *)
      do 3 zstep. subst err.
      eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
    - exact (u2_rc0 Q m F fc ra' gp tp t0 t1 t2 s0' a0 (Z_to_bv 64 2) a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7
                    s8 s9 s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR N2 LR AOR K).
  Qed.

  (** after inflateEnd into the byte at sp + 7 (+0x18c): the same *)
  Lemma u2_tail2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP err lft ao : Z),
    rw_cells psegs m (SP + 40) [C4 (Z_to_bv 64 ao)] ->
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    -2^31 <= err < 2^31 -> 0 <= lft < 2^64 -> 0 <= ao < 2^32 ->
    (forall a1' : word,
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1
                            (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK
                                         else if err =? Z_NEED_DICT then Z_DATA_ERROR
                                         else if (err =? Z_BUF_ERROR) && negb (wrap64 (lft + ao) =? 0) then Z_DATA_ERROR
                                         else err))
                            a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' (Z_to_bv 64 err) a0 a1 a2 a3 a4 a5 a6 a7
                         s2' (Z_to_bv 64 lft) s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x18c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR LR AOR K.
    (* li a1,2 ; beq s1,a1 *)
    do 2 zstep. rewrite (bv_eqb_lits_s err 2) by lia.
    destruct (Z.eqb_spec err 2) as [E2|N2]; cbv beta iota.
    - (* Z_NEED_DICT: li a0,-3 ; j epilogue *)
      do 2 zstep. subst err.
      eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
    - exact (u2_rc0 Q m F fc ra' gp tp t0 t1 t2 s0' a0 (Z_to_bv 64 2) a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7
                    s8 s9 s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR N2 LR AOR K).
  Qed.
End Pro.
---- end of the commented-out 1.3.1 section ---- *)
