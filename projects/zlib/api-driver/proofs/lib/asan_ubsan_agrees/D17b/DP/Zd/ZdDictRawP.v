(*         (Part D, ZD_P_SMALLS,           ): raw walks of deflateGetDictionary on the set-16 PLAIN image, the twin of
   DU/Zd/ZdDictRawU (            's;                             ). The plain build checks strm / zalloc / zfree /
   state before it opens the 32-byte frame (ra, s0, s1), then s->strm and the status (666 then 42 by `beq`); len =
   min(strstart + lookahead, w_size) as on U; no pointer checks before memcpy(dictionary, window + strstart + lookahead
   - len, len) (DP/F_memcpy); *dictLength = len after `li a0, 0`. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(dstatus_ok).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdSmallRawP ZdResetRawP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac dst_in := unfold dstatus_ok; cbn [In]; solve [ repeat (first [ left; reflexivity | right ]) ].   (*           (G08 speed): decide dstatus_ok of a literal without tauto over the context *)
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the entry, the frame and the state checks *)

(** on an accepted status, the walk reaches + 0x60 (lwu strstart) with the frame stored and nothing else written *)
Lemma gd_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m0 : mem) (j : list byte) (a5' a6' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -32) ->
     rw_cells psegs m0 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp) (Z_to_bv 64 lp)
                (Z_to_bv 64 st) (Z_to_bv 64 s) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateGetDictionary + 0x60))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  carve_frame 32%nat ST.
  (* mv a3,a0 ; li a0,-2 ; beqz strm ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz *)
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  (* addi sp ; sd ra ; sd s0 ; sd s1 ; ld strm ; bne *)
  do 4 zstep.
  zstep. zstep. br_f B6. try clear B6.
  (* + 0x3c: lw status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a6' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp) (Z_to_bv 64 lp)
                 (Z_to_bv 64 st) (Z_to_bv 64 s) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_deflateGetDictionary + 0x60))) fc None M0 (seg_rom psegs)))
      by (intros a5' a6'; eapply K; eassumption)
  end.
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range; not 666, is 42 *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_t B9. try clear B9. apply TAIL. }
  (* FINISH 666: is 666 *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(** a rejected status: Z_STREAM_ERROR through the epilogue at + 0xbc; only the frame was written *)
Definition gd_bad_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (m : mem) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).

Ltac gd_ret_bad FR ST HI :=
  zstep; zstep; zstep; zstep; zstep;
  apply evt_done; unfold gd_bad_post; do 15 eexists;
  split; [reflexivity|];
  split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
  release_frame FR ST HI; exact ST.

(*           (G08 speed, ENGINE-QED cut of gd_bad): gd_bad restated with ONE more premise, the status range, LAST
   (11 parts covering every st; p1 .. p10 split only their own range of the jump table);
   gd_bad itself keeps its statement and is proved from them below *)
Lemma gd_bad_p0 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  (st < 57 \/ 113 < st) ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - exfalso; clear - L57 H113 RNG; lia.
  - br_t B7. try clear B7.
    zstep. zstep. br_f B9. try clear B9. zstep. zstep. br_f B10. try clear B10. zstep.
    gd_ret_bad FR ST (bv_unsigned sp).
  - (* a negative difference: the unsigned compare takes the branch *)
    assert (C : bv_ltu (Z_to_bv 64 56) (Z_to_bv 64 (st + -57)) = true).
    { unfold bv_ltu. rewrite (unsigned_lit 56) by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
      change (2 ^ Z.of_N 64) with 18446744073709551616. apply Z.ltb_lt. Z.div_mod_to_equations. lia. }
    rewrite C. cbv beta iota.
    (* li a5,666 ; beq ; li a5,42 ; beq ; j: the comparisons of a possibly negative status, by hand *)
    zstep. zstep. rewrite (bv_eqb_neq _ _ (lit_neq st 666 ltac:(lia) ltac:(lia) N666)). cbv beta iota.
    zstep. zstep. rewrite (bv_eqb_neq _ _ (lit_neq st 42 ltac:(lia) ltac:(lia) N42)). cbv beta iota. zstep.
    gd_ret_bad FR ST (bv_unsigned sp).
Qed.

Lemma gd_bad_p1 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  57 <= st <= 63 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad_p2 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  64 <= st <= 69 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad_p3 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  70 <= st <= 75 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad_p4 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  76 <= st <= 81 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad_p5 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  82 <= st <= 87 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad_p6 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  88 <= st <= 93 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad_p7 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  94 <= st <= 99 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad_p8 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  100 <= st <= 105 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad_p9 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  106 <= st <= 109 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad_p10 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  110 <= st <= 113 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  do 4 zstep.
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
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; gd_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma gd_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp lp : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegs (gd_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateGetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR.
  (*           (G08 speed, ENGINE-QED cut): the 11 status ranges, each its own part lemma *)
  assert (CS : (st < 57 \/ 113 < st) \/ (57 <= st <= 63) \/ (64 <= st <= 69) \/ (70 <= st <= 75) \/ (76 <= st <= 81) \/ (82 <= st <= 87) \/ (88 <= st <= 93) \/ (94 <= st <= 99) \/ (100 <= st <= 105) \/ (106 <= st <= 109) \/ (110 <= st <= 113)) by (clear - STR; lia).
  destruct CS as [C|[C|[C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]]]].
  - eapply gd_bad_p0; eassumption.
  - eapply gd_bad_p1; eassumption.
  - eapply gd_bad_p2; eassumption.
  - eapply gd_bad_p3; eassumption.
  - eapply gd_bad_p4; eassumption.
  - eapply gd_bad_p5; eassumption.
  - eapply gd_bad_p6; eassumption.
  - eapply gd_bad_p7; eassumption.
  - eapply gd_bad_p8; eassumption.
  - eapply gd_bad_p9; eassumption.
  - eapply gd_bad_p10; eassumption.
Qed.

(* ===================================================================== *)
(** ** + 0x60: len, the copy, *dictLength *)

(** ZdPrimeRawU.swrap_id32's text (U's file imports it from there) *)
Lemma swrap_id32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_small : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** + 0x60 .. + 0xb0: len = min(strstart + lookahead, w_size) in s0, and memcpy(dictionary, window + strstart + lookahead
    - len, len) when len <> 0 (the dictionary is non-NULL); the source bytes [srcb] are the caller's *)
Lemma gd_body : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s st dp lp ss la ws pw : Z) (srcb junk : list byte),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  0 <= ss -> 0 <= la -> ss + la <= 2 * ws -> 512 <= ws <= 32768 -> ((0 < pw /\ pw + 2 * ws <= AddrP.img_lo) \/ AddrP.img_hi <= pw) -> pw + 2 * ws <= 2^47 ->
  0 < dp -> dp + 32768 <= 2^64 -> 0 < lp < 2^64 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strstart) [C4 (Z_to_bv 64 ss)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__lookahead) [C4 (Z_to_bv 64 la)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__window) [C8 (Z_to_bv 64 pw)] ->
  let len := Z.min (ss + la) ws in
  bytes_at psegs m (pw + ss + la - len) srcb -> length srcb = Z.to_nat len ->
  rw_cells psegs m dp [CB (Z.to_nat len) junk] ->
  (pw + ss + la <= dp \/ dp + len <= pw + ss + la - len) ->
  (forall (m1 : mem) (ra' s1' t0' t1' t2' a0' a1' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 -> munch [(dp, dp + len)] m m1 -> wmono psegs m m1 ->
     (0 < len -> rw_cells psegs m1 dp [CB (Z.to_nat len) srcb]) ->
     evt psegs Q
       (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 len) s1' a0' a1' (Z_to_bv 64 lp) a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrP.f_deflateGetDictionary + 0xb0))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp) (Z_to_bv 64 lp)
             (Z_to_bv 64 st) (Z_to_bv 64 s) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateGetDictionary + 0x60))) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros MI S0 SH SSR LAR SLR WSR PW0 PWH DP0 DPH LP0 CSS CLA CWS CPW len SRC LEN DST SEP K.
  assert (LR : 0 <= len <= ws /\ len <= ss + la) by (unfold len; lia).
  pose proof (munch_refl [(dp, dp + len)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lwu strstart ; lwu lookahead ; lw w_size ; addw ; bltu ; [mv s0,a5] *)
  zstep. rewrite (zx32_small ss) by lia. zstep. rewrite (zx32_small la) by lia.
  zstep. rewrite (sx32_small ws) by lia. zstep. rewrite (swrap_id32 (la + ss)) by lia.
  zstep.
  (* + 0x78 with s0 = len, for both outcomes of the bltu *)
  assert (TAIL : evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 len) s1 (Z_to_bv 64 la) (Z_to_bv 64 dp) (Z_to_bv 64 lp)
             (Z_to_bv 64 ss) (Z_to_bv 64 s) (Z_to_bv 64 ws) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateGetDictionary + 0x78))) fc None m (seg_rom psegs))).
  { (* beqz dictionary ; beqz len *)
    zstep. br_f B0. try clear B0.
    zstep. destruct (Z.eq_dec len 0) as [L0|L0].
    - br_t B1. try clear B1.
      eapply K; [exact MI | exact MU | exact WM | intros; lia].
    - br_f B1. try clear B1.
      (* ld window ; add ; slli ; add ; srli (zext len) *)
      zstep. zstep. zstep. zstep. zstep.
      assert (ZL : Z.land len 4294967295 = len)
        by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
      rewrite ?ZL.
      (* sub ; mv a0,a1 ; mv a1,a4 ; mv s1,a2 ; mv a2,a3 ; jal memcpy *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      eapply evt_cut.
      { eapply F_memcpy.memcpy_spec;
          [ rewrite unsigned_lit by lia; exact SRC | rewrite unsigned_lit by lia; exact LEN
          | rewrite !unsigned_lit by lia; exact DST | rewrite !unsigned_lit by lia; lia | exact MI ]. }
      intros ms1 (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m1 & E1 & MU1 & WM1 & MI1
                  & DST1 & SRC1).
      subst ms1. rewrite !unsigned_lit in MU1, DST1 by lia.
      rewrite ret_pc_even by (first [lia | reflexivity]).
      (* + 0xac: mv a2,s1 *)
      zstep.
      eapply K; [exact MI1 | exact MU1 | exact WM1 | intros _; exact DST1]. }
  destruct (Z_lt_ge_dec (la + ss) ws) as [WL|WG].
  - br_t B9. try clear B9. assert (EQ : len = la + ss) by (unfold len; lia). rewrite EQ in TAIL. exact TAIL.
  - br_f B9. try clear B9. zstep. assert (EQ : len = ws) by (unfold len; lia). rewrite EQ in TAIL. exact TAIL.
Qed.

(** + 0xb0: li a0,0 ; *dictLength = len (dictLength is non-NULL), and the epilogue returns Z_OK *)
Lemma gd_tail : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' s1' a0 a1 a3 a4 a5 a6 a7 : word)
    (lo lp len : Z) (j : list byte) (jl : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  0 < lp -> lp + 4 <= 2^64 -> lp mod 4 = 0 -> bv_unsigned sp <= lp -> 0 <= len < 2^32 ->
  rw_cells psegs m lp [C4 jl] ->
  evt psegs (fun ms' => exists (a1' a2' : word) (m' : mem),
       ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (ret_pc ra) fc None m' (seg_rom psegs)
       /\ munch [(lp, lp + 4)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
       /\ rw_cells psegs m' lp [C4 (Z_to_bv 64 len)])
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 len) s1' a0 a1 (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateGetDictionary + 0xb0))) fc None m (seg_rom psegs)).
Proof.
  intros until jl. intros MI ST LOSP FR LP0 LPH LP4 LPS LNR CL.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(lp, lp + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LA : Z.land lp 3 = 0) by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; exact LP4).
  (* li a0,0 ; beqz dictLength ; sw len *)
  zstep. zstep. br_f B0. try clear B0.
  zstep.
  (* ld ra ; ld s0 ; ld s1 ; addi sp ; ret *)
  zstep. zstep. zstep. zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST | eassumption].
Qed.
