(* zlib 1.4 (      ,           ): these walks are compress2_z's now (crc32_z+0x454; compress2 and compress are 32-byte
   wrappers over it, walked in ZcC2MainU). What changed against the 1.3.1 walk: the entry checks (destLen / source /
   dest non-NULL, destLen aligned), the saved registers (s0 = destLen's cell, s1 = dest, s2 = sourceLen, s3 = left,
   s4 = source and then the cap), the offsets, and the exit: *destLen = next_out - dest, not total_out. *)
(** * DU/Zc/ZcC2TopU: compress2 on U, the walk around its deflate loop (unit-d, ZC_U).

    compress2(dest, destLen, source, sourceLen, level) on the UBSan image: a 160-byte frame (the z_stream at sp, the
    five saved registers above it), the destLen checks, *destLen = 0, zalloc = zfree = opaque = 0, deflateInit_ (a
    7-instruction wrapper that jumps to deflateInit2_), the stream's cursors, the loop (ZcC2LoopU.c2_loop0), then
    *destLen = total_out, deflateEnd, rc = (err == Z_STREAM_END ? Z_OK : err) and the epilogue.
    This file: the straight-line walks around the calls (c2_pro to deflateInit2_'s entry; c2_fail and c2_ok0 after it;
    c2_exit from the loop's exit to deflateEnd's entry; c2_endpost and c2_epi after it). ZcC2MainU composes them. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState Deflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcC2LoopU.   (* the loop and its helpers: qualified *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the rc compress2 returns, as the four instructions after deflateEnd compute it (s0 = err, a C int) *)
Lemma c2_rc_val : forall err, -2^31 <= err < 2^31 ->
  Z.land (Z.land (bv_swrap 32 (Z.b2z (Z.land (err + -1) 18446744073709551615 <? 1) + -1)) 18446744073709551615)
         (Z.land err 18446744073709551615)
  = Z.land (if err =? 1 then 0 else err) 18446744073709551615.
Proof.
  intros err H. destruct (Z.eqb_spec err 1) as [E|E].
  - subst err. reflexivity.
  - assert (L : Z.land (err + -1) 18446744073709551615 <? 1 = false).
    { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.ltb_ge.
      pose proof (Z.div_mod (err + -1) (2^64) ltac:(lia)) as D. pose proof (Z.mod_pos_bound (err + -1) (2^64) ltac:(lia)) as P.
      destruct (Z.eq_dec ((err + -1) mod 2^64) 0) as [Z0|Z0]; [| lia].
      rewrite Z0 in D. exfalso. clear - D H E. lia. }
    rewrite L. replace (bv_swrap 32 (Z.b2z false + -1)) with (-1) by reflexivity.
    replace (Z.land (-1) 18446744073709551615) with 18446744073709551615 by reflexivity.
    rewrite Z.land_comm, <- Z.land_assoc, Z.land_diag. reflexivity.
Qed.

Section Pro.
  Context {rc : runConstT}.

  (** the prologue, from compress2's entry to deflateInit2_'s (through deflateInit_'s six moves and its j): the frame
      (the z_stream's junk around zalloc = zfree = opaque = 0, then s4 .. s0, ra), *destLen = 0, the destLen checks *)
  Lemma c2_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src sl dlen level : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32736 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    (* zlib 1.4: compress2_z's argument checks (dest and source non-NULL here; destLen non-NULL is 0 < dlc) *)
    0 < dst < 2^63 -> 0 < src < 2^63 -> 0 <= sl < 2^63 ->
    (forall (m1 : mem) (j0 j1 : list byte),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -160) ->
       rw_cells psegs m1 (bv_unsigned sp + -160)
         [CB 64 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j1; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 0)] ->
       munch [(bv_unsigned sp + -160, bv_unsigned sp); (dlc, dlc + 8)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -160)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 dst) (Z_to_bv 64 (bv_unsigned sp + -160)) (Z_to_bv 64 level)
                            (Z_to_bv 64 8) (Z_to_bv 64 15) (Z_to_bv 64 8) (Z_to_bv 64 0) (Z_to_bv 64 AddrU.d_lit_zlib_version)
                            (Z_to_bv 64 112) (Z_to_bv 64 sl) (Z_to_bv 64 dlen) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_deflateInit2_) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 sl)
                         (Z_to_bv 64 level) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_compress2_z) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src sl dlen level
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP DSTR SRCR SLR K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -160, bv_unsigned sp); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 160%nat ST.
    (* addi sp,sp,-160 ; sd ra / s0 .. s4 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* mv s1,a0 ; li a0,-2 ; beqz a1 (destLen = NULL returns Z_STREAM_ERROR) *)
    zstep. zstep. zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s2,a3 ; mv s0,a1 ; snez a1,a3 ; seqz a3,a2 ; and a1,a3,a1 ; bnez a1 (sourceLen > 0 with source = NULL) *)
    do 6 zstep.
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
          | lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "S4-PROBE c2_pro pc after the source check:" pc end; fail 1 ].
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* and a1,s0,7 ; bnez a1 (misaligned destLen traps) *)
    zstep. zstep.
    rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld s3,0(s0) ; bnez s1 (dest non-NULL: taken, over the *destLen > 0 check) *)
    zstep. zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 dst) by lia.
    replace (dst =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota delta [negb].
    (* sd zero,0(s0) ; sd zero,64/72/80(sp) ; auipc ; mv a0,sp ; addi a5 ; li a3,112 ; mv a1,a4 ; mv s4,a2 ; mv a2,a5 ;
       jal deflateInit_ ; deflateInit_'s six moves and its j deflateInit2_ *)
    do 19 zstep.
    exact (K _ _ _ MI ST FR DLC MU WM).
  Qed.

  (** the epilogue (+0x118): the five saved registers and ra back, sp up 160, ret *)
  Lemma c2_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x13c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP FR SP0 SPH K.
    do 8 zstep.
    exact K.
  Qed.

  (** deflateInit_ failed (+0x64, a0 = its code, nonzero): straight to the epilogue *)
  Lemma c2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP rcv : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= rcv < 2^31 -> rcv <> 0 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4'
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x84))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP rcv FR SP0 SPH RCR RC0 K.
    zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 rcv) by lia.
    replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact RC0). cbv beta iota delta [negb].
    exact (c2_epi Q m F fc _ gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 ra s0 s1 s2 s3 s4 SP FR SP0 SPH K).
  Qed.

  (** deflateInit_ succeeded (+0x64, a0 = 0): next_in = source, avail_in = 0, next_out = dest, avail_out = 0, s2 = the
      cursor cap, then the output refill (+0xa4) *)
  Lemma c2_ok0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (ni ai no ao : word)
      (SP dlc sl dst src dlen : Z),
    mem_inv psegs m -> ZdLawsU.zs_cur m SP ni ai no ao ->
    (forall (m' : mem) (a1' : word), mem_inv psegs m' -> munch [(SP, SP + 12); (SP + 24, SP + 36)] m m' -> wmono psegs m m' ->
       ZdStmt2DU.zs_cursors m' SP src 0 dst 0 ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) (Z_to_bv 64 0) a1' a2 a3 a4 a5 a6 a7
                            (Z_to_bv 64 sl) (Z_to_bv 64 dlen) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0xc4))) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 sl) (Z_to_bv 64 dlen) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x84))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ni ai no ao SP dlc sl dst src dlen
           MI (CNI & CAI & CNO & CAO) K.
    pose proof (munch_refl [(SP, SP + 12); (SP + 24, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bnez a0 (not taken) *)
    zstep. replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* zlib 1.4: sd s4,0(sp) ; sw zero,8(sp) ; sd s1,24(sp) ; sw zero,32(sp) ; li a1,-1 ; srli s4,a1,32 ; beqz a0 (taken) *)
    do 7 zstep.
    exact (K _ _ MI MU WM (conj CNI (conj CAI (conj CNO CAO)))).
  Qed.

  (** the loop's exit (zlib 1.4: +0x114, a0 = err): *destLen = next_out - dest (s1 = dest; 1.3.1 stored total_out), then
      deflateEnd(&stream) with s0 = err. [n] is the output written so far: the next_out cell holds dest + n *)
  Lemma c2_exit : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (SP dlc dst err n : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 24) [C8 (Z_to_bv 64 (dst + n))] -> rw_cells psegs m dlc [C8 (Z_to_bv 64 0)] ->
    (forall (m' : mem) (a1' : word), mem_inv psegs m' -> munch [(dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' dlc [C8 (Z_to_bv 64 n)] ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x12c))) (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 err)
                            (Z_to_bv 64 dst) (Z_to_bv 64 SP) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_deflateEnd) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x114))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP dlc dst err n
           MI NO DLC K.
    pose proof (munch_refl [(dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a1,24(sp) ; sub a1,a1,s1 ; sd a1,0(s0) ; mv s0,a0 ; mv a0,sp ; jal deflateEnd *)
    do 6 zstep.
    refine (K _ _ MI MU WM _).
    first [ lazymatch type of DLC with rw_cells _ _ _ [C8 (Z_to_bv 64 ?e)] =>
              refine (eq_ind_r (fun w => rw_cells psegs _ dlc [C8 w]) DLC _);
              apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
              change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
            end
          | lazymatch type of DLC with ?T => idtac "S4-PROBE c2_exit cell:" T end; fail 1 ].
  Qed.

  (** after deflateEnd (zlib 1.4: +0x12c, s0 = err): rc = (err == Z_STREAM_END ? Z_OK : err), then the epilogue *)
  Lemma c2_endpost : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP err : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= err < 2^31 ->
    (forall a0' : word, a0' = Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK else err) ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                            s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 err) s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4'
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x12c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP err FR SP0 SPH ER K.
    (* addi a0,s0,-1 ; seqz a0,a0 ; addiw a0,a0,-1 ; and a0,a0,s0 *)
    do 4 zstep.
    rewrite (c2_rc_val err ER), Z_to_bv_land64.
    exact (c2_epi Q m F fc ra' gp tp t0 t1 t2 (Z_to_bv 64 err) s1' (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK else err))
                  a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 SP FR SP0 SPH (K _ eq_refl)).
  Qed.

  (* zlib 1.4 (      ,           ): the two 32-byte wrappers over compress2_z. compress2 (crc32_z+0x5b4): the frame (8 junk
     bytes, the copy of *destLen at sp + 8, s0, ra), UBSan's two checks of destLen (NULL, misaligned), the copy in,
     jal compress2_z with a1 = sp + 8; then the copy out and the epilogue. compress (crc32_z+0x5fc) is the same with
     li a4,-1 before the call. NEW lemmas; they are the pieces compress2_stmtU / a compress statement need on top of
     the inner compress2_z statement (ZcC2MainU). *)
  Lemma c2w_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    (forall (m1 : mem) (j0 : list byte),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -32) ->
       rw_cells psegs m1 (bv_unsigned sp + -32) [CB 8 j0; C8 (Z_to_bv 64 dlen); C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 dlen)] ->
       munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_compress2 + 0x2c))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) s1 a0 (Z_to_bv 64 (bv_unsigned sp + -24)) a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_compress2_z) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_compress2) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 32%nat ST.
    (* addi sp,sp,-32 ; sd ra,24(sp) ; sd s0,16(sp) ; beqz a1 (destLen = NULL traps) *)
    do 4 zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s0,a1 ; andi a1,a1,7 ; bnez a1 (misaligned destLen traps) *)
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld a1,0(s0) ; sd a1,8(sp) ; addi a1,sp,8 ; jal compress2_z *)
    do 4 zstep.
    exact (K _ _ MI ST FR DLC MU WM).
  Qed.

  Lemma c2w_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 old : word) (SP dlc dl' : Z) (j0 : list byte),
    mem_inv psegs m ->
    rw_cells psegs m SP [CB 8 j0; C8 (Z_to_bv 64 dl'); C8 s0; C8 ra] -> rw_cells psegs m dlc [C8 old] ->
    0 <= SP -> SP + 32 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> (SP + 32 <= dlc \/ dlc + 8 <= SP) ->
    (forall (m' : mem) (a1' : word), mem_inv psegs m' -> munch [(dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' dlc [C8 (Z_to_bv 64 dl')] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) s1 a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2 + 0x2c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 old SP dlc dl' j0 MI FR DLC SP0 SPH D0 DH DSEP K.
    pose proof (munch_refl [(dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a1,8(sp) ; sd a1,0(s0) ; ld ra,24(sp) ; ld s0,16(sp) ; addi sp,sp,32 ; ret *)
    do 6 zstep.
    exact (K _ _ MI MU WM DLC).
  Qed.

  Lemma cw_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    (forall (m1 : mem) (j0 : list byte),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -32) ->
       rw_cells psegs m1 (bv_unsigned sp + -32) [CB 8 j0; C8 (Z_to_bv 64 dlen); C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 dlen)] ->
       munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_compress + 0x30))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) s1 a0 (Z_to_bv 64 (bv_unsigned sp + -24)) a2 a3 (Z_to_bv 64 (-1)) a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_compress2_z) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_compress) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 32%nat ST.
    do 4 zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld a1,0(s0) ; sd a1,8(sp) ; addi a1,sp,8 ; li a4,-1 ; jal compress2_z *)
    do 5 zstep.
    exact (K _ _ MI ST FR DLC MU WM).
  Qed.

  Lemma cw_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 old : word) (SP dlc dl' : Z) (j0 : list byte),
    mem_inv psegs m ->
    rw_cells psegs m SP [CB 8 j0; C8 (Z_to_bv 64 dl'); C8 s0; C8 ra] -> rw_cells psegs m dlc [C8 old] ->
    0 <= SP -> SP + 32 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> (SP + 32 <= dlc \/ dlc + 8 <= SP) ->
    (forall (m' : mem) (a1' : word), mem_inv psegs m' -> munch [(dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' dlc [C8 (Z_to_bv 64 dl')] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) s1 a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress + 0x30))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 old SP dlc dl' j0 MI FR DLC SP0 SPH D0 DH DSEP K.
    pose proof (munch_refl [(dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    do 6 zstep.
    exact (K _ _ MI MU WM DLC).
  Qed.
End Pro.
