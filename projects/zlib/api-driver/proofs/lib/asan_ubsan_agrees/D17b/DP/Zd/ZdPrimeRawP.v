(*         (Part D, ZD_P_SMALLS,           ): raw walks of deflatePrime on the set-16 PLAIN image, the twin of
   DU/Zd/ZdPrimeRawU (            's). The plain build has a 64-byte frame (ra, s0 .. s6), checks strm / zalloc / zfree /
   state / s->strm and the status (666 and 42 by `beq`, falling into the epilogue + 0x110), then the bits / room checks
   (+ 0x7c), and a loop whose head + 0xec computes put = min(16 - bi_valid, bits) (`lwu ; subw ; blt ; mv`), ors the
   masked bits into bi_buf (+ 0xb0, no UBSan shift checks), adds put to bi_valid and calls _tr_flush_bits (left to the
   caller: the walk stops at its entry and resumes at its return + 0xdc, which leaves on bits = 0). Loop registers:
   s0 = value, s1 = bits, s2 = s, s3 = s + 5936 (zlib 1.4: &bi_buf; the loop's head is + 0x130, its body + 0xf4, the
   return of _tr_flush_bits + 0x120, the epilogue + 0x154; the offsets in this header are set 16's), s4 = 16,
   s5 = -1, s6 = put (U: s4 .. s8 with 30 and 31 as well). The
   arithmetic lemmas are U's (dp_mask, dp_bb_store, dp_sraw), the image-free ones restated here. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f, sx32_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require BitsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU ZdPrimeRawU.   (* image-free names, imported by name *)
Import ZdRawU(dstatus_ok).
Import ZdPrimeRawU(swrap_id32, lts_lit, dp_mask, dp_mask_range, dp_bb_store, dp_sraw, dp_sraw3, dp_shr3_range).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdSmallRawP ZdResetRawP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac dst_in := unfold dstatus_ok; cbn [In]; solve [ repeat (first [ left; reflexivity | right ]) ].   (*           (G08 speed): decide dstatus_ok of a literal without tauto over the context *)
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Lemma zx32_small : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** the frame: s6 .. s0, ra from the new sp up *)
Definition dp_frame (ra s0 s1 s2 s3 s4 s5 s6 : word) : list cell :=
  [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* ===================================================================== *)
(** ** the entry, the frame and the state checks *)

(** on an accepted status, the walk reaches + 0x7c (li a1,16) with the frame stored and nothing else written *)
Lemma dp_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m0 : mem) (a2' a3' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -64) ->
     rw_cells psegs m0 (bv_unsigned sp + -64) (dp_frame ra s0 s1 s2 s3 s4 s5 s6) ->
     munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
                (Z_to_bv 64 st) a2' a3' a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x7c))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  carve_frame 64%nat ST.
  (* addi sp ; eight sd ; mv s1,a1 ; mv a1,a0 ; li a0,-2 *)
  do 12 zstep.
  (* beqz strm ; mv s0,a2 ; ld zalloc ; beqz ; ld zfree ; beqz ; ld s2 = state ; beqz ; ld strm ; bne *)
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  (* + 0x58: lw status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a2' a3' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
                 (Z_to_bv 64 st) a2' a3' a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x7c))) fc None M0 (seg_rom psegs)))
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

(** + 0x110: the epilogue returns a0 with the frame back *)
Lemma dp_epi : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6
     ra' s0' s1' s2' s3' s4' s5' s6' : word) (lo rc : Z),
  stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) (dp_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
                                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
             s2' s3' s4' s5' s6' s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x154))) fc None m (seg_rom psegs)).
Proof.
  intros until rc. intros ST LOSP FR. pose proof (proj1 ST) as LO0. unfold dp_frame in FR.
  do 10 zstep.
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
    /\ munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp).

Ltac dp_ret_tac FR ST :=
  eapply evt_mono; [eapply dp_epi; [exact ST | lia | exact FR] |];
  let ms' := fresh "ms'" in let E := fresh "E" in let ST' := fresh "ST'" in
  intros ms' (E & ST');
  unfold dp_ret_post; do 15 eexists;
  split; [exact E|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; exact ST'.

(*           (G08 speed, ENGINE-QED cut of dp_bad): dp_bad restated with ONE more premise, the status range, LAST
   (11 parts covering every st; p1 .. p10 split only their own range of the jump table);
   dp_bad itself keeps its statement and is proved from them below *)
Lemma dp_bad_p0 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  (st < 57 \/ 113 < st) ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - exfalso; clear - L57 H113 RNG; lia.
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

Lemma dp_bad_p1 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  57 <= st <= 63 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 7)))
      by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad_p2 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  64 <= st <= 69 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 64 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 64)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad_p3 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  70 <= st <= 75 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 70 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 70)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad_p4 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  76 <= st <= 81 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 76 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 76)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad_p5 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  82 <= st <= 87 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 82 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 82)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad_p6 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  88 <= st <= 93 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 88 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 88)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad_p7 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  94 <= st <= 99 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 94 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 94)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad_p8 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  100 <= st <= 105 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 100 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 100)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad_p9 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  106 <= st <= 109 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 106 + Z.of_nat k) (seq 0 4)))
      by (apply in_map_iff; exists (Z.to_nat (st - 106)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad_p10 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  110 <= st <= 113 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 64%nat ST.
  do 12 zstep.
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 110 + Z.of_nat k) (seq 0 4)))
      by (apply in_map_iff; exists (Z.to_nat (st - 110)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; dp_ret_tac FR ST.
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma dp_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflatePrime) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR.
  (*           (G08 speed, ENGINE-QED cut): the 11 status ranges, each its own part lemma *)
  assert (CS : (st < 57 \/ 113 < st) \/ (57 <= st <= 63) \/ (64 <= st <= 69) \/ (70 <= st <= 75) \/ (76 <= st <= 81) \/ (82 <= st <= 87) \/ (88 <= st <= 93) \/ (94 <= st <= 99) \/ (100 <= st <= 105) \/ (106 <= st <= 109) \/ (110 <= st <= 113)) by (clear - STR; lia).
  destruct CS as [C|[C|[C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]]]].
  - eapply dp_bad_p0; eassumption.
  - eapply dp_bad_p1; eassumption.
  - eapply dp_bad_p2; eassumption.
  - eapply dp_bad_p3; eassumption.
  - eapply dp_bad_p4; eassumption.
  - eapply dp_bad_p5; eassumption.
  - eapply dp_bad_p6; eassumption.
  - eapply dp_bad_p7; eassumption.
  - eapply dp_bad_p8; eassumption.
  - eapply dp_bad_p9; eassumption.
  - eapply dp_bad_p10; eassumption.
Qed.

(* ===================================================================== *)
(** ** + 0x7c: the bits and the room checks *)

Lemma dp_bits_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s bits value : Z),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) (dp_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  -2^31 <= bits < 2^31 -> (bits < 0 \/ 16 < bits) ->
  evt psegs (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-5) m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x7c))) fc None m (seg_rom psegs)).
Proof.
  intros until value. intros MI ST LOSP FR BR BB. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* li a1,16 ; li a0,-5 ; bltu a1,s1 (taken: bits is negative or above 16) *)
  zstep. zstep. zstep.
  assert (C : bv_ltu (Z_to_bv 64 16) (Z_to_bv 64 bits) = true).
  { unfold bv_ltu. rewrite (unsigned_lit 16) by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with 18446744073709551616. apply Z.ltb_lt. Z.div_mod_to_equations. lia. }
  rewrite C. cbv beta iota.
  dp_ret_tac FR ST.
Qed.

(* zlib 1.4 (                 ; read in the 1.4 plain ELF, deflatePrime at fill_window+0x12c,                            ; the
   model row is Api14.deflatePrime14_m). After the bits test 1.4 no longer compares pending_out + 2 with sym_buf:
   - + 0x88 .. + 0xc8: s3 := &bi_buf (s + 5936: `lui ; addw 1840 ; add`), and the pending bytes are moved to the
     buffer's start (`if (pending_out != pending_buf) { byte loop over pending; pending_out = pending_buf }`, the
     model's pend_to_start);
   - + 0xcc .. + 0xe4: the room test `pending_buf_size - pending < (bi_valid + bits) >> 3`, then the loop's constants.
   As on U (DU/Zd/ZdPrimeRawU) the statement this walk serves has pending = 0, so the byte loop is not entered:
   1.3.1's dp_room_bad (a walk of code that is gone) is removed, and dp_args_ok is now the pair dp_pend0 /
   dp_args_ok. STATEMENT CHANGES on 1.4 code facts. *)

(** + 0x7c with bits in [0, 16] and pending = 0: s3 = &bi_buf, pending_out := pending_buf when they differ; on to
    + 0xcc *)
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
                (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0xcc))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x7c))) fc None m (seg_rom psegs)).
Proof.
  intros until po. intros MI BR S0 SH PBR POR CPB CPO CPN K.
  pose proof (munch_refl [(s + 32, s + 40)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* li a1,16 ; li a0,-5 ; bltu a1,s1 *)
  zstep. zstep. zstep. br_f B0. try clear B0.
  (* ld pending_buf ; ld pending_out ; lui ; addw s3 ; add s3,s2,s3 ; beq *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec po pb) as [E|NE].
  - br_t B1. try clear B1. subst po. eapply K; eassumption.
  - br_f B1. try clear B1.
    (* ld pending (= 0) ; beqz (taken) ; sd a1,32(s2) *)
    zstep. zstep. br_t B2. try clear B2. zstep.
    eapply K; eassumption.
Qed.

(** + 0xcc: the room test passes, the loop's constants: on to the loop's head + 0x130 with s4 = 16, s5 = -1 *)
Lemma dp_args_ok : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s bits value bv pbs pn : Z),
  0 <= bits <= 16 -> 0 < s -> s + 2^13 <= 2^64 ->
  ro_cells psegs m (s + 5940) [C4 (Z_to_bv 64 bv)] -> 0 <= bv <= 16 ->     (* bi_valid *)
  ro_cells psegs m (s + 24) [C8 (Z_to_bv 64 pbs)] ->                       (* pending_buf_size *)
  ro_cells psegs m (s + 40) [C8 (Z_to_bv 64 pn)] ->                        (* pending *)
  0 <= pn -> pn <= pbs -> pbs < 2^63 -> Z.shiftr (bv + bits) 3 <= pbs - pn ->
  (forall a1' a2' a3' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-5)) a1' a2' a3' a4 a5 a6 a7
                (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x130))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-5))
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0xcc))) fc None m (seg_rom psegs)).
Proof.
  intros until pn. intros BR S0 SH CBV BVR CPS CPN PN0 PNL PSH RM K.
  (* lw bi_valid ; ld pending_buf_size ; ld pending ; add ; sraw 3 ; sub ; bltu (not taken: the room is there) *)
  zstep. rewrite (sx32_small bv) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite ?(dp_sraw3 (bv + bits)) by lia.
  pose proof (dp_shr3_range (bv + bits) ltac:(lia)) as SR3.
  br_f B1. try clear B1.
  (* li s4,16 ; li s5,-1 ; j + 0x130 *)
  zstep. zstep. zstep.
  apply K.
Qed.

(* ===================================================================== *)
(** ** the loop: + 0x130 .. the call of _tr_flush_bits
       (zlib 1.4: the instructions are 1.3.1's; s3 = s + 5936 = &bi_buf, bi_valid at 4(s3); STATEMENT CHANGE: the
       register s3 and the write set's bi_valid range (s + 5940, s + 5944), which the offset map had widened) *)

(** a u16 cell's value only matters through its two bytes *)
Lemma rw_C2_le2 : forall (m : mem) a w1 w2, rw_cells psegs m a [C2 w1] -> le2 w1 = le2 w2 -> rw_cells psegs m a [C2 w2].
Proof.
  intros m a w1 w2 ((WF & B) & W) E. split; [split|].
  - first [exact WF | cbn in *; tauto].
  - cbn [cells_bytes cbytes] in *. rewrite <- E. exact B.
  - exact W.
Qed.

(** one trip of the loop, + 0xec .. the entry of _tr_flush_bits: put = min(16 - bi_valid, bits) (the model's form), the
    bits ored into bi_buf, bi_valid + put stored *)
Lemma dp_iter : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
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
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x120))) sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits)
                (Z_to_bv 64 s) a1' a2' a3 a4 a5 a6 a7
                (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f__tr_flush_bits) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) s6 s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x130))) fc None m (seg_rom psegs)).
Proof.
  intros until put. intros MI BR VR S0 SH BVR BBR EP CBB CBV K.
  assert (PR : 0 <= put <= 16 - bv /\ put <= bits) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia).
  pose proof (munch_refl [(s + 5936, s + 5938); (s + 5940, s + 5944)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0xb0 with s6 = put, for both outcomes of the blt *)
  assert (TAIL :
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 bv) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0xf4))) fc None m (seg_rom psegs))).
  { (* sllw ; lh bi_buf ; not ; and *)
    zstep. zstep. zstep. zstep.
    rewrite (dp_mask put value) by lia.
    pose proof (dp_mask_range put value ltac:(lia)) as MR.
    (* sllw ; add ; or ; sh bi_buf ; sw bi_valid ; mv a0,s2 ; jal _tr_flush_bits *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply rw_C2_le2 in CBB; [| apply (dp_bb_store bb bv put value); lia].
    replace (put + bv) with (bv + put) in CBV by lia.
    eapply K; eassumption. }
  (* lwu bi_valid ; subw s6 = 16 - bi_valid ; blt s6,s1 ; [mv s6,s1 ; j] *)
  zstep. rewrite (zx32_small bv) by lia.
  zstep. try replace (16 + - bv) with (16 - bv) by lia. rewrite (swrap_id32 (16 - bv)) by lia.
  zstep.
  rewrite (lts_lit (16 - bv) bits) by lia.
  destruct (Z_lt_ge_dec (16 - bv) bits) as [PL|PG].
  - rewrite (proj2 (Z.ltb_lt _ _) PL). cbv beta iota.
    assert (EQ : put = 16 - bv) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia). rewrite EQ in TAIL. exact TAIL.
  - rewrite (proj2 (Z.ltb_ge (16 - bv) bits) ltac:(lia)). cbv beta iota.
    zstep. zstep.
    assert (EQ : put = bits) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia). rewrite EQ in TAIL. exact TAIL.
Qed.

(* ===================================================================== *)
(** ** + 0xdc, back from _tr_flush_bits: bits -= put, value >>= put, loop or leave *)

(** + 0xdc with bits - put <> 0: li a0,0 ; subw ; sraw ; beqz (not taken): the loop's head again *)
Lemma dp_back_more : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (s bits value put : Z),
  0 <= put <= bits -> bits <= 16 -> -2^31 <= value < 2^31 -> bits - put <> 0 ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (Z.shiftr value put)) (Z_to_bv 64 (bits - put)) (Z_to_bv 64 0)
             a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x130))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x120))) fc None m (seg_rom psegs)).
Proof.
  intros until put. intros PR BR VR NZ K.
  zstep. zstep. zstep. rewrite (swrap_id32 (bits - put)) by lia. rewrite (dp_sraw value put) by lia.
  zstep. br_f B0. try clear B0. exact K.
Qed.

(** + 0xdc with bits - put = 0: on to the epilogue *)
Lemma dp_back_done : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (s bits value put : Z),
  0 <= put <= bits -> bits <= 16 -> -2^31 <= value < 2^31 -> bits - put = 0 ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (Z.shiftr value put)) (Z_to_bv 64 (bits - put)) (Z_to_bv 64 0)
             a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x154))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x120))) fc None m (seg_rom psegs)).
Proof.
  intros until put. intros PR BR VR Z0 K.
  zstep. zstep. zstep. rewrite (swrap_id32 (bits - put)) by lia. rewrite (dp_sraw value put) by lia.
  zstep. br_t B0. try clear B0. exact K.
Qed.
