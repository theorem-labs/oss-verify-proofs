(*         (Part D,           ): the raw entry of deflateEnd on the set-16 PLAIN image (AddrP f_deflateEnd, 76
   instructions, no trap), for KILL_DEF_P, the twin of                  The plain build checks strm, zalloc, zfree and
   strm->state for NULL BEFORE it opens its 32-byte frame (ra, s0, s1), then state->strm == strm and the status (the
   rodata bitmask for 57 .. 113; FINISH 666, then INIT 42, outside it). The walk reaches + 0x5c (ld pending_buf) with
   a0 = strm, a1 = the state, a2 = -2, a3 = strm->zfree, s0 = the status. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f, sx32_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image free: dstatus_ok (qualified only) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** on an accepted status, the walk reaches + 0x5c (ld pending_buf) with the frame stored and nothing else written;
    a0 = strm, a1 = the state, a2 = -2, a3 = strm->zfree, s0 = the status *)
Lemma dep_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ZdRawU.dstatus_ok st ->
  (forall (m0 : mem) (j : list byte) (a4' a5' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -32) ->
     rw_cells psegs m0 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 st) s1 (Z_to_bv 64 pv) (Z_to_bv 64 s)
                (Z_to_bv 64 (-2)) zf a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0x5c))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateEnd) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold ZdRawU.dstatus_ok in SOK; cbn in SOK; lia).
  (* li a2,-2 ; beqz strm ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz: before the frame *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  carve_frame 32%nat ST.
  (* addi sp ; sd ra ; sd s0 ; sd s1 *)
  do 4 zstep.
  (* ld a4,0(a1) ; bne a4,a0 (not taken) *)
  zstep. zstep. br_f B4. try clear B4.
  (* + 0x38: lw s0 = status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a4' a5' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 st) s1 (Z_to_bv 64 pv) (Z_to_bv 64 s)
                 (Z_to_bv 64 (-2)) zf a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0x5c))) fc None M0 (seg_rom psegs)))
      by (intros a4' a5'; eapply K; eassumption)
  end.
  unfold ZdRawU.dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range; not 666; is 42 *)
  1: { zstep. zstep. zstep. br_t B5. try clear B5. zstep. zstep. br_f B6. try clear B6.
       zstep. zstep. br_t B7. try clear B7. apply TAIL. }
  (* FINISH 666: out of the bitmask's range; is 666 *)
  7: { zstep. zstep. zstep. br_t B5. try clear B5. zstep. zstep. br_t B6. try clear B6. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B5; try clear B5;
       zstep; zstep; zstep; zstep; zstep; br_f B6; try clear B6; apply TAIL.
Qed.
