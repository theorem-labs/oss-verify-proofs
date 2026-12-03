(*              (Part D A-lib,           ): raw walks of deflatePrime on the {02, 13, 14} UBSan image, in ZdResetRawU's
   style. deflatePrime has an 80-byte frame (ra, s0 .. s8), the inline deflateStateCheck, the bits / room checks, and a
   loop that ors the next bits into bi_buf, adds them to bi_valid and calls _tr_flush_bits (left to the caller, which
   owns the representation: the walk stops at its entry and resumes at its return). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require BitsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdSmallRawU ZdResetRawU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Lemma swrap_id32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lts_lit : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit_wrap.
  destruct (Z.ltb_spec (a mod 2^64) (2^63)); destruct (Z.ltb_spec (b mod 2^64) (2^63));
  apply eq_true_iff_eq; rewrite !Z.ltb_lt; Z.div_mod_to_equations; lia.
Qed.

(** sllw / not / and: value & ((1 << put) - 1) *)
Lemma dp_mask : forall put value, 0 <= put <= 16 ->
  Z.land (Z.land value 18446744073709551615)
    (Z.lxor (Z.land (bv_swrap 32 (18446744073709551615 ≪ (put mod 32))) 18446744073709551615) 18446744073709551615)
  = Z.land value (2^put - 1).
Proof.
  intros put value Hp.
  assert (C : Z.lxor (Z.land (bv_swrap 32 (18446744073709551615 ≪ (put mod 32))) 18446744073709551615) 18446744073709551615
              = 2^put - 1).
  { assert (HIN : In put (map Z.of_nat (seq 0 17))) by (apply in_map_iff; exists (Z.to_nat put); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN. repeat destruct HIN as [<-|HIN]; try contradiction; vm_compute; reflexivity. }
  rewrite C, <- Z.land_assoc. f_equal. rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. apply Z.mod_small. split; [|apply (Z.lt_le_trans _ (2^put)); [lia | apply Z.pow_le_mono_r; lia]].
  pose proof (Z.pow_pos_nonneg 2 put ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma dp_mask_range : forall put value, 0 <= put -> 0 <= Z.land value (2^put - 1) < 2^put.
Proof.
  intros put value Hp. replace (2^put - 1) with (Z.ones put) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

(** the shift check: the masked bits shifted left by bi_valid stay inside the int (srlw by 31 - bi_valid is 0) *)
Lemma dp_shift_ok : forall M bv put, 0 <= bv <= 16 -> 0 <= put <= 16 - bv -> 0 <= M < 2^put ->
  bv_swrap 32 (bv_wrap 32 M ≫ (Z.lxor bv 18446744073709551615 mod 32)) = 0.
Proof.
  intros M bv put Hb Hp HM.
  assert (P16 : 2^put <= 2^16) by (apply Z.pow_le_mono_r; lia).
  assert (W : bv_wrap 32 M = M) by (unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 32) with (2^32); apply Z.mod_small; lia).
  rewrite W.
  assert (K : Z.lxor bv 18446744073709551615 mod 32 = 31 - bv).
  { assert (HIN : In bv (map Z.of_nat (seq 0 17))) by (apply in_map_iff; exists (Z.to_nat bv); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN. repeat destruct HIN as [<-|HIN]; try contradiction; reflexivity. }
  rewrite K, Z.shiftr_div_pow2 by lia. rewrite Z.div_small.
  - reflexivity.
  - split; [lia|]. apply (Z.lt_le_trans _ (2^put)); [lia | apply Z.pow_le_mono_r; lia].
Qed.

(** the frame: s8 .. s0, ra from the new sp up *)
Definition dp_frame (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 : word) : list cell :=
  [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* ===================================================================== *)
(** ** the entry, the frame and the state checks *)

(** on an accepted status, the walk reaches + 0x94 (li a1,16) with the frame stored and nothing else written *)
Lemma dp_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m0 : mem) (a2' a3' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m0 (bv_unsigned sp + -80) (dp_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8) ->
     munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
                (Z_to_bv 64 st) a2' a3' a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x94))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  carve_frame 80%nat ST.
  (* addi sp ; ten sd ; mv s1,a1 ; mv a1,a0 ; li a0,-2 (      two sentences) *)
  do 7 zstep. do 7 zstep.
  (* beqz strm ; mv s0,a2 ; andi ; bnez (trap) ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz ; andi ; bnez ;
     ld strm ; bne *)
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  zstep. zstep. br_f B6. try clear B6.
  (* + 0x70: lw status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a2' a3' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
                 (Z_to_bv 64 st) a2' a3' a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x94))) fc None M0 (seg_rom psegs)))
      by (intros a2' a3'; eapply K; eassumption)
  end.
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range; not 666, is 42 *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_t B9. try clear B9. apply TAIL. }
  (* FINISH 666 *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(** + 0x154: the epilogue returns a0 with the frame back *)
Lemma dp_epi : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6
     ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' : word) (lo rc : Z),
  stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (dp_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8) ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
                                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
             s2' s3' s4' s5' s6' s7' s8' s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x1b8))) fc None m (seg_rom psegs)).
Proof.
  intros until rc. intros ST LOSP FR. pose proof (proj1 ST) as LO0. unfold dp_frame in FR.
  do 12 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(** a rejected call: [rc] through the epilogue; only the frame was written *)
Definition dp_ret_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (lo rc : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rc) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp).

Ltac dp_ret_tac FR ST :=
  eapply evt_mono; [eapply dp_epi; [exact ST | lia | exact FR] |];
  let ms' := fresh "ms'" in let E := fresh "E" in let ST' := fresh "ST'" in
  intros ms' (E & ST');
  unfold dp_ret_post; do 15 eexists;
  split; [exact E|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; exact ST'.

(**     (            for       ,           ): deflateStateCheck's bitmask test for a status in 57 .. 113, as zstep leaves it
    (the rodata mask of the accepted statuses 57 69 73 91 103 113, shifted right by st - 57, bit 0): a status that is not
    accepted has the bit 0. Closed and proved in an empty context, so the walk keeps st symbolic (was: 57 cases). *)
Lemma dp_bad_bit : forall st, 57 <= st -> st <= 113 -> ~ dstatus_ok st ->
  Z.land (Z.land (72127979962044417 ≫ Z.land (st + -57) 63) 18446744073709551615) 1 = 0.
Proof.
  intros st L H NOK.
  assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 57)))
    by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try reflexivity; exfalso; apply NOK; cbn; tauto.
Qed.

Lemma dp_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 80%nat ST.
  do 14 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; cbn; tauto).
  assert (N666 : st <> 666) by (intros ->; apply NOK; cbn; tauto).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - (*     (            for       ): st stays symbolic; the rodata bitmask bit is 0 by dp_bad_bit (closed) *)
    br_f B7. try clear B7.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (dp_bad_bit st L57 H113 NOK).
    br_t B8. try clear B8.
    zstep. zstep. br_f B9. try clear B9. zstep. zstep. br_f B10. try clear B10.
    dp_ret_tac FR ST.
  - br_t B7. try clear B7.
    zstep. zstep. br_f B9. try clear B9. zstep. zstep. br_f B10. try clear B10.
    dp_ret_tac FR ST.
  - (* a negative difference: the unsigned compare takes the branch *)
    assert (C : bv_ltu (Z_to_bv 64 56) (Z_to_bv 64 (st + -57)) = true).
    { unfold bv_ltu. rewrite (unsigned_lit 56) by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
      change (2 ^ Z.of_N 64) with 18446744073709551616. apply Z.ltb_lt. Z.div_mod_to_equations. lia. }
    rewrite C. cbv beta iota.
    (* li a2,666 ; beq ; li a2,42 ; beq: the comparisons of a possibly negative status, by hand *)
    zstep. zstep. rewrite (bv_eqb_neq _ _ (lit_neq st 666 ltac:(lia) ltac:(lia) N666)). cbv beta iota.
    zstep. zstep. rewrite (bv_eqb_neq _ _ (lit_neq st 42 ltac:(lia) ltac:(lia) N42)). cbv beta iota.
    dp_ret_tac FR ST.
Qed.

(* ===================================================================== *)
(** ** + 0x94: the bits and the room checks *)

(** the frame and the state the checks start from (+ 0x94, after an accepted status) *)
Lemma dp_bits_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s bits value : Z),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (dp_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8) ->
  -2^31 <= bits < 2^31 -> (bits < 0 \/ 16 < bits) ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-5) m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x94))) fc None m (seg_rom psegs)).
Proof.
  intros until value. intros MI ST LOSP FR BR BB. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* li a1,16 ; li a0,-5 ; bltu a1,s1 (taken: bits is negative or above 16) *)
  zstep. zstep. zstep.
  assert (C : bv_ltu (Z_to_bv 64 16) (Z_to_bv 64 bits) = true).
  { unfold bv_ltu. rewrite (unsigned_lit 16) by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with 18446744073709551616. apply Z.ltb_lt. Z.div_mod_to_equations. lia. }
  rewrite C. cbv beta iota.
  dp_ret_tac FR ST.
Qed.

(* zlib 1.4 (                 ; read in the 1.4 UBSan ELF, deflatePrime at        ,                                  ;
   the model row is Api14.deflatePrime14_m). After the bits test 1.4 no longer compares pending_out + 2 with sym_buf:
   - + 0xa0 .. + 0xf4: the pending bytes are moved to the buffer's start (`if (pending_out != pending_buf) { byte loop
     over pending; pending_out = pending_buf }`, the model's pend_to_start);
   - + 0xf8 .. + 0x124: the room test `pending_buf_size - pending < (bi_valid + bits) >> 3` (with the UBSan trap on
     bi_valid + bits), then the loop's constants. s3 is s + 5936 (&bi_buf; `lui ; addw 1840 ; add`).
   The statement this walk serves (ZdStmt2DU.deflatePrime_stmtU) has pending = 0 on a checked state, so the byte loop
   is not entered and the room test cannot fail: 1.3.1's dp_room_bad (a walk of code that is gone) is removed, and
   dp_args_ok is now the pair dp_pend0 / dp_args_ok. STATEMENT CHANGES on 1.4 code facts. *)

(** + 0x94 with bits in [0, 16] and pending = 0: pending_out := pending_buf when they differ; on to + 0xf8 *)
Lemma dp_pend0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s bits value pb po : Z),
  mem_inv psegs m -> 0 <= bits <= 16 -> 0 < s -> s + 2^13 <= 2^64 -> 0 <= pb < 2^64 -> 0 <= po < 2^64 ->
  ro_cells psegs m (s + 16) [C8 (Z_to_bv 64 pb)] ->      (* pending_buf *)
  rw_cells psegs m (s + 32) [C8 (Z_to_bv 64 po)] ->      (* pending_out *)
  ro_cells psegs m (s + 40) [C8 (Z_to_bv 64 0)] ->       (* pending *)
  (forall (m1 : mem) (a1' a2' a3' : word),
     mem_inv psegs m1 -> munch [(s + 32, s + 40)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (s + 32) [C8 (Z_to_bv 64 pb)] ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-5)) a1' a2' a3' a4 a5 a6 a7
                (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0xf8))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x94))) fc None m (seg_rom psegs)).
Proof.
  intros until po. intros MI BR S0 SH PBR POR CPB CPO CPN K.
  pose proof (munch_refl [(s + 32, s + 40)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* li a1,16 ; li a0,-5 ; bltu a1,s1 *)
  zstep. zstep. zstep. br_f B0. try clear B0.
  (* ld pending_buf ; ld pending_out ; beq *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec po pb) as [E|NE].
  - br_t B1. try clear B1. subst po. eapply K; eassumption.
  - br_f B1. try clear B1.
    (* ld pending (= 0) ; beqz (taken) ; sd a1,32(s2) *)
    zstep. zstep. br_t B2. try clear B2. zstep.
    eapply K; eassumption.
Qed.

(** sraw by 3 of bi_valid + bits (at most 32), as the walker writes it, and its range *)
Lemma dp_sraw3 : forall v, 0 <= v <= 32 -> bv_swrap 32 (bv_swrap 32 v ≫ 3) = Z.shiftr v 3.
Proof.
  intros v Hv. rewrite (swrap_id32 v) by lia. rewrite Z.shiftr_div_pow2 by lia. apply swrap_id32.
  change (2^3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma dp_shr3_range : forall v, 0 <= v <= 32 -> 0 <= Z.shiftr v 3 <= 4.
Proof. intros v Hv. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. Qed.

(** + 0xf8: s3 = &bi_buf, the room test passes, the loop's constants: on to the loop's head + 0x138 *)
Lemma dp_args_ok : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s bits value bv pbs pn : Z),
  0 <= bits <= 16 -> 0 < s -> s + 2^13 <= 2^64 ->
  ro_cells psegs m (s + 5940) [C4 (Z_to_bv 64 bv)] -> 0 <= bv <= 16 ->     (* bi_valid *)
  ro_cells psegs m (s + 24) [C8 (Z_to_bv 64 pbs)] ->                       (* pending_buf_size *)
  ro_cells psegs m (s + 40) [C8 (Z_to_bv 64 pn)] ->                        (* pending *)
  0 <= pn -> pn <= pbs -> pbs < 2^63 -> Z.shiftr (bv + bits) 3 <= pbs - pn ->
  (forall a1' a2' a3' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-5)) a1' a2' a3' a4 a5 a6 a7
                (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x138))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-5))
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0xf8))) fc None m (seg_rom psegs)).
Proof.
  intros until pn. intros BR S0 SH CBV BVR CPS CPN PN0 PNL PSH RM K.
  (* lui ; addw s3 ; add s3,s2,s3 ; lw bi_valid ; add ; addw ; bne (the bi_valid + bits trap) *)
  zstep. zstep. zstep. zstep. rewrite (sx32_small bv) by lia. zstep. zstep. zstep.
  rewrite ?(swrap_id32 (bv + bits)) by lia.
  br_f B0. try clear B0.
  (* ld pending_buf_size ; ld pending ; sraw 3 ; sub ; bltu (not taken: the room is there) *)
  zstep. zstep. zstep. zstep. zstep.
  rewrite (dp_sraw3 (bv + bits)) by lia.
  pose proof (dp_shr3_range (bv + bits) ltac:(lia)) as SR3.
  br_f B1. try clear B1.
  (* li s4,16 ; li s5,30 ; li s6,-1 ; li s7,31 *)
  zstep. zstep. zstep. zstep.
  apply K.
Qed.

(* ===================================================================== *)
(** ** the loop: + 0x138 .. the call of _tr_flush_bits
       (zlib 1.4: the instructions are 1.3.1's; s3 = s + 5936 = &bi_buf, bi_valid at 4(s3); STATEMENT CHANGE: the
       register s3 and the write set's bi_valid range (s + 5940, s + 5944), which the offset map had widened) *)

(** the bi_buf store (lh ; sllw ; or ; sh): its low 16 bits are the model's [bi_buf | wrap16 (bits << bi_valid)] *)
Lemma dp_bb_store : forall bb bv put value, 0 <= bb < 2^16 -> 0 <= bv <= 16 -> 0 <= put <= 16 - bv ->
  le2 (Z_to_bv 64 (Z.lor (bv_unsigned (sx16 (Z_to_bv 64 bb)))
                         (Z.land (bv_swrap 32 (Z.land (Z.land value (2^put - 1)) 18446744073709551615 ≪ (bv mod 32)))
                                 18446744073709551615)))
  = le2 (Z_to_bv 64 (Z.lor bb (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) bv)))).
Proof.
  intros bb bv put value Hb Hv Hp.
  rewrite Z.shiftl_1_l.
  set (M := Z.land value (2^put - 1)).
  pose proof (dp_mask_range put value ltac:(lia)) as MR. fold M in MR.
  assert (P : 2^put * 2^bv <= 2^16) by (rewrite <- Z.pow_add_r by lia; apply Z.pow_le_mono_r; lia).
  assert (PB : 0 < 2^bv) by (apply Z.pow_pos_nonneg; lia).
  assert (SH : M ≪ bv = M * 2^bv) by (apply Z.shiftl_mul_pow2; lia).
  assert (SR : 0 <= M * 2^bv < 2^16) by nia.
  assert (E1 : Z.land (bv_swrap 32 (Z.land M 18446744073709551615 ≪ (bv mod 32))) 18446744073709551615 = M * 2^bv).
  { change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones M) by lia. rewrite (Z.mod_small M) by lia.
    rewrite (Z.mod_small bv 32) by lia. rewrite SH, swrap_id32 by lia. rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  assert (E2 : wrap16 (M ≪ bv) = M * 2^bv) by (rewrite BitsModel.wrap16_mod', SH; apply Z.mod_small; lia).
  rewrite E1, E2.
  unfold le2. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- (Z_to_le_bytes_mod 2 (_ mod 2^64) 16) by lia. rewrite <- (Z_to_le_bytes_mod 2 (Z.lor bb _ mod 2^64) 16) by lia.
  f_equal.
  (* (forward only: the backward rewrite makes new instances of its own pattern) *)
  rewrite !(Z.mod_mod_divide _ (2^64) (2^16)) by (exists (2^48); reflexivity).
  rewrite <- !(Z.land_ones _ 16) by lia. rewrite !Z.land_lor_distr_l. f_equal.
  rewrite !Z.land_ones by lia. unfold sx16. rewrite ?Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 16) with 65536. change (65536 / 2) with 32768.
  change (2^16) with 65536. change (2^64) with 18446744073709551616.
  Z.div_mod_to_equations. lia.
Qed.

(** a u16 cell's value only matters through its two bytes *)
Lemma rw_C2_le2 : forall (m : mem) a w1 w2, rw_cells psegs m a [C2 w1] -> le2 w1 = le2 w2 -> rw_cells psegs m a [C2 w2].
Proof.
  intros m a w1 w2 ((WF & B) & W) E. split; [split|].
  - first [exact WF | cbn in *; tauto].
  - cbn [cells_bytes cbytes] in *. rewrite <- E. exact B.
  - exact W.
Qed.

(** one trip of the loop, + 0xd4 .. the entry of _tr_flush_bits: put = min(16 - bi_valid, bits) (the model's form), the
    bits ored into bi_buf, bi_valid + put stored *)
Lemma dp_iter : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s bits value bv bb put : Z),
  mem_inv psegs m -> 0 <= bits <= 16 -> -2^31 <= value < 2^31 -> 0 < s -> s + 2^13 <= 2^64 ->
  0 <= bv <= 16 -> 0 <= bb < 2^16 -> put = (if bits <? 16 - bv then bits else 16 - bv) ->
  rw_cells psegs m (s + 5936) [C2 (Z_to_bv 64 bb)] ->
  rw_cells psegs m (s + 5940) [C4 (Z_to_bv 64 bv)] ->
  (forall (m1 : mem) (a1' a2' : word),
     mem_inv psegs m1 -> munch [(s + 5936, s + 5938); (s + 5940, s + 5944)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (s + 5936) [C2 (Z_to_bv 64 (Z.lor bb (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) bv))))] ->
     rw_cells psegs m1 (s + 5940) [C4 (Z_to_bv 64 (bv + put))] ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x194))) sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits)
                (Z_to_bv 64 s) a1' a2' a3 a4 a5 a6 a7
                (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31)
                (Z_to_bv 64 put) s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f__tr_flush_bits) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31)
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x138))) fc None m (seg_rom psegs)).
Proof.
  intros until put. intros MI BR VR S0 SH BVR BBR EP CBB CBV K.
  assert (PR : 0 <= put <= 16 - bv /\ put <= bits) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia).
  pose proof (munch_refl [(s + 5936, s + 5938); (s + 5940, s + 5944)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw bi_valid ; sub ; subw ; bne (overflow trap) *)
  zstep. rewrite (sx32_small bv) by lia. zstep. zstep. zstep.
  rewrite (swrap_id32 (16 - bv)) by lia. replace (16 + - bv) with (16 - bv) by lia.
  br_f B0. try clear B0.
  (* sext.w s8 ; blt s8,s1 ; [mv s8,s1] *)
  zstep. rewrite swrap_id32a by lia. zstep.
  rewrite (lts_lit (16 - bv) bits) by lia.
  (* + 0xf0 with s8 = put, for both outcomes of the blt *)
  assert (TAIL :
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 bv) (Z_to_bv 64 (16 - bv)) a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31)
               (Z_to_bv 64 put) s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x154))) fc None m (seg_rom psegs))).
  { (* bltu s5,s8 (trap) ; bltu s7,a0 (trap) ; sllw ; not ; and ; not ; srlw ; bnez (trap) *)
    zstep. br_f B2. try clear B2. zstep. br_f B3. try clear B3.
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (dp_mask put value) by lia.
    pose proof (dp_mask_range put value ltac:(lia)) as MR.
    rewrite (dp_shift_ok _ bv put) by lia.
    br_f B4. try clear B4.
    (* lh bi_buf ; sllw ; add ; or ; sh bi_buf ; sw bi_valid ; mv a0,s2 ; jal _tr_flush_bits *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply rw_C2_le2 in CBB; [| apply (dp_bb_store bb bv put value); lia].
    replace (put + bv) with (bv + put) in CBV by lia.
    eapply K; eassumption. }
  destruct (Z_lt_ge_dec (16 - bv) bits) as [PL|PG].
  - rewrite (proj2 (Z.ltb_lt _ _) PL). cbv beta iota.
    assert (EQ : put = 16 - bv) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia). rewrite EQ in TAIL. exact TAIL.
  - rewrite (proj2 (Z.ltb_ge (16 - bv) bits) ltac:(lia)). cbv beta iota.
    zstep.
    assert (EQ : put = bits) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia). rewrite EQ in TAIL. exact TAIL.
Qed.

(* ===================================================================== *)
(** ** + 0x130, back from _tr_flush_bits: bits -= put, value >>= put, loop or leave *)

(** sraw of an int by put *)
Lemma dp_sraw : forall value put, -2^31 <= value < 2^31 -> 0 <= put <= 16 ->
  bv_swrap 32 (bv_swrap 32 (Z.land value 18446744073709551615) ≫ (put mod 32)) = Z.shiftr value put.
Proof.
  intros value put Hv Hp.
  assert (E : bv_swrap 32 (Z.land value 18446744073709551615) = value).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
    change (4294967296 / 2) with 2147483648. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  rewrite E, (Z.mod_small put 32) by lia. rewrite Z.shiftr_div_pow2 by lia.
  assert (D : 1 <= 2^put) by (apply (Z.pow_le_mono_r 2 0 put); lia).
  apply swrap_id32. set (d := 2^put) in *. Z.div_mod_to_equations. nia.
Qed.

(** + 0x130 with bits - put <> 0: li a0,0 ; subw ; sraw ; bnez (taken): the loop's head again *)
Lemma dp_back_more : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) (s bits value put : Z),
  0 <= put <= bits -> bits <= 16 -> -2^31 <= value < 2^31 -> bits - put <> 0 ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (Z.shiftr value put)) (Z_to_bv 64 (bits - put)) (Z_to_bv 64 0)
             a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31)
             (Z_to_bv 64 put) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x138))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31)
             (Z_to_bv 64 put) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x194))) fc None m (seg_rom psegs)).
Proof.
  intros until put. intros PR BR VR NZ K.
  zstep. zstep. zstep. rewrite (swrap_id32 (bits - put)) by lia. rewrite (dp_sraw value put) by lia.
  zstep. br_t B0. try clear B0. exact K.
Qed.

(** + 0x130 with bits - put = 0: on to the epilogue *)
Lemma dp_back_done : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) (s bits value put : Z),
  0 <= put <= bits -> bits <= 16 -> -2^31 <= value < 2^31 -> bits - put = 0 ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (Z.shiftr value put)) (Z_to_bv 64 (bits - put)) (Z_to_bv 64 0)
             a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31)
             (Z_to_bv 64 put) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x1b8))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31)
             (Z_to_bv 64 put) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflatePrime + 0x194))) fc None m (seg_rom psegs)).
Proof.
  intros until put. intros PR BR VR Z0 K.
  zstep. zstep. zstep. rewrite (swrap_id32 (bits - put)) by lia. rewrite (dp_sraw value put) by lia.
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.
