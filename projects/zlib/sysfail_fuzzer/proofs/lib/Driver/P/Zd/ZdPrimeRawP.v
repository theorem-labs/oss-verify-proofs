(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require BitsModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRawU ZdPrimeRawU.    
Import ZdRawU(dstatus_ok).
Import ZdPrimeRawU(swrap_id32, lts_lit, dp_mask, dp_mask_range, dp_bb_store, dp_sraw, dp_sraw3, dp_shr3_range).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdRawP ZdSmallRawP ZdResetRawP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac dst_in := unfold dstatus_ok; cbn [In]; solve [ repeat (first [ left; reflexivity | right ]) ].    
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Lemma zx32_small : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

 
Definition dp_frame (ra s0 s1 s2 s3 s4 s5 s6 : word) : list cell :=
  [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

 
 

 
Lemma dp_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m0 : mem) (a2' a3' : word),
     mem_inv psegsS m0 -> stk psegsS m0 lo (bv_unsigned sp + -64) ->
     rw_cells psegsS m0 (bv_unsigned sp + -64) (dp_frame ra s0 s1 s2 s3 s4 s5 s6) ->
     munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0 -> wmono psegsS m m0 ->
     evt psegsS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
                (Z_to_bv 64 st) a2' a3' a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x7c))) fc None m0 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  carve_frame 64%nat ST.
   
  do 12 zstep.
   
  zstep. br_f B0. try clear B0.
  zstep.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
   
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a2' a3' : word,
      evt psegsS Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
                 (Z_to_bv 64 st) a2' a3' a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x7c))) fc None M0 (seg_rom psegsS)))
      by (intros a2' a3'; eapply K; eassumption)
  end.
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
   
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_t B9. try clear B9. apply TAIL. }
   
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
   
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

 
Lemma dp_epi : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6
     ra' s0' s1' s2' s3' s4' s5' s6' : word) (lo rc : Z),
  stk psegsS m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -64) (dp_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  evt psegsS (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
                                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegsS) /\ stk psegsS m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
             s2' s3' s4' s5' s6' s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x154))) fc None m (seg_rom psegsS)).
Proof.
  intros until rc. intros ST LOSP FR. pose proof (proj1 ST) as LO0. unfold dp_frame in FR.
  do 10 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

 
Definition dp_ret_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (lo rc : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rc) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ stk psegsS m' lo (bv_unsigned sp).

Ltac dp_ret_tac FR ST :=
  eapply evt_mono; [eapply dp_epi; [exact ST | lia | exact FR] |];
  let ms' := fresh "ms'" in let E := fresh "E" in let ST' := fresh "ST'" in
  intros ms' (E & ST');
  unfold dp_ret_post; do 15 eexists;
  split; [exact E|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; exact ST'.



Lemma dp_bad_p0 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  (st < 57 \/ 113 < st) ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  -  
    assert (C : bv_ltu (Z_to_bv 64 56) (Z_to_bv 64 (st + -57)) = true).
    { unfold bv_ltu. rewrite (unsigned_lit 56) by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
      change (2 ^ Z.of_N 64) with 18446744073709551616. apply Z.ltb_lt. Z.div_mod_to_equations. lia. }
    rewrite C. cbv beta iota.
     
    zstep. zstep. rewrite (bv_eqb_neq _ _ (lit_neq st 666 ltac:(lia) ltac:(lia) N666)). cbv beta iota.
    zstep. zstep. rewrite (bv_eqb_neq _ _ (lit_neq st 42 ltac:(lia) ltac:(lia) N42)). cbv beta iota.
    dp_ret_tac FR ST.
Qed.

Lemma dp_bad_p1 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st bits value : Z) (za zf : word),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  57 <= st <= 63 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  64 <= st <= 69 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  70 <= st <= 75 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  76 <= st <= 81 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  82 <= st <= 87 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  88 <= st <= 93 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  94 <= st <= 99 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  100 <= st <= 105 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  106 <= st <= 109 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  110 <= st <= 113 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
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
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-2) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflatePrime) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR.
   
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

 
 

Lemma dp_bits_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s bits value : Z),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -64) (dp_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  -2^31 <= bits < 2^31 -> (bits < 0 \/ 16 < bits) ->
  evt psegsS (dp_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (-5) m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x7c))) fc None m (seg_rom psegsS)).
Proof.
  intros until value. intros MI ST LOSP FR BR BB. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep.
  assert (C : bv_ltu (Z_to_bv 64 16) (Z_to_bv 64 bits) = true).
  { unfold bv_ltu. rewrite (unsigned_lit 16) by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with 18446744073709551616. apply Z.ltb_lt. Z.div_mod_to_equations. lia. }
  rewrite C. cbv beta iota.
  dp_ret_tac FR ST.
Qed.






Lemma dp_pend0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s bits value pb po : Z),
  mem_inv psegsS m -> 0 <= bits <= 16 -> 0 < s -> s + 2^13 <= 2^64 -> 0 <= pb < 2^64 -> 0 <= po < 2^64 ->
  ro_cells psegsS m (s + 16) [C8 (Z_to_bv 64 pb)] ->       
  rw_cells psegsS m (s + 32) [C8 (Z_to_bv 64 po)] ->       
  ro_cells psegsS m (s + 40) [C8 (Z_to_bv 64 0)] ->        
  (forall (m1 : mem) (a1' a2' a3' : word),
     mem_inv psegsS m1 -> munch [(s + 32, s + 40)] m m1 -> wmono psegsS m m1 ->
     rw_cells psegsS m1 (s + 32) [C8 (Z_to_bv 64 pb)] ->
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-5)) a1' a2' a3' a4 a5 a6 a7
                (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0xcc))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-2))
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x7c))) fc None m (seg_rom psegsS)).
Proof.
  intros until po. intros MI BR S0 SH PBR POR CPB CPO CPN K.
  pose proof (munch_refl [(s + 32, s + 40)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. br_f B0. try clear B0.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec po pb) as [E|NE].
  - br_t B1. try clear B1. subst po. eapply K; eassumption.
  - br_f B1. try clear B1.
     
    zstep. zstep. br_t B2. try clear B2. zstep.
    eapply K; eassumption.
Qed.

 
Lemma dp_args_ok : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s bits value bv pbs pn : Z),
  0 <= bits <= 16 -> 0 < s -> s + 2^13 <= 2^64 ->
  ro_cells psegsS m (s + 5940) [C4 (Z_to_bv 64 bv)] -> 0 <= bv <= 16 ->      
  ro_cells psegsS m (s + 24) [C8 (Z_to_bv 64 pbs)] ->                        
  ro_cells psegsS m (s + 40) [C8 (Z_to_bv 64 pn)] ->                         
  0 <= pn -> pn <= pbs -> pbs < 2^63 -> Z.shiftr (bv + bits) 3 <= pbs - pn ->
  (forall a1' a2' a3' : word,
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-5)) a1' a2' a3' a4 a5 a6 a7
                (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x130))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 (-5))
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0xcc))) fc None m (seg_rom psegsS)).
Proof.
  intros until pn. intros BR S0 SH CBV BVR CPS CPN PN0 PNL PSH RM K.
   
  zstep. rewrite (sx32_small bv) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite ?(dp_sraw3 (bv + bits)) by lia.
  pose proof (dp_shr3_range (bv + bits) ltac:(lia)) as SR3.
  br_f B1. try clear B1.
   
  zstep. zstep. zstep.
  apply K.
Qed.

 



 
Lemma rw_C2_le2 : forall (m : mem) a w1 w2, rw_cells psegsS m a [C2 w1] -> le2 w1 = le2 w2 -> rw_cells psegsS m a [C2 w2].
Proof.
  intros m a w1 w2 ((WF & B) & W) E. split; [split|].
  - first [exact WF | cbn in *; tauto].
  - cbn [cells_bytes cbytes] in *. rewrite <- E. exact B.
  - exact W.
Qed.



Lemma dp_iter : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s bits value bv bb put : Z),
  mem_inv psegsS m -> 0 <= bits <= 16 -> -2^31 <= value < 2^31 -> 0 < s -> s + 2^13 <= 2^64 ->
  0 <= bv <= 16 -> 0 <= bb < 2^16 -> put = (if bits <? 16 - bv then bits else 16 - bv) ->
  rw_cells psegsS m (s + 5936) [C2 (Z_to_bv 64 bb)] ->
  rw_cells psegsS m (s + 5940) [C4 (Z_to_bv 64 bv)] ->
  (forall (m1 : mem) (a1' a2' : word),
     mem_inv psegsS m1 -> munch [(s + 5936, s + 5938); (s + 5940, s + 5944)] m m1 -> wmono psegsS m m1 ->
     rw_cells psegsS m1 (s + 5936) [C2 (Z_to_bv 64 (Z.lor bb (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) bv))))] ->
     rw_cells psegsS m1 (s + 5940) [C4 (Z_to_bv 64 (bv + put))] ->
     evt psegsS Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x120))) sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits)
                (Z_to_bv 64 s) a1' a2' a3 a4 a5 a6 a7
                (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f__tr_flush_bits) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) s6 s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x130))) fc None m (seg_rom psegsS)).
Proof.
  intros until put. intros MI BR VR S0 SH BVR BBR EP CBB CBV K.
  assert (PR : 0 <= put <= 16 - bv /\ put <= bits) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia).
  pose proof (munch_refl [(s + 5936, s + 5938); (s + 5940, s + 5944)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  assert (TAIL :
    evt psegsS Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) (Z_to_bv 64 bv) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0xf4))) fc None m (seg_rom psegsS))).
  {  
    zstep. zstep. zstep. zstep.
    rewrite (dp_mask put value) by lia.
    pose proof (dp_mask_range put value ltac:(lia)) as MR.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply rw_C2_le2 in CBB; [| apply (dp_bb_store bb bv put value); lia].
    replace (put + bv) with (bv + put) in CBV by lia.
    eapply K; eassumption. }
   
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

 
 

 
Lemma dp_back_more : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (s bits value put : Z),
  0 <= put <= bits -> bits <= 16 -> -2^31 <= value < 2^31 -> bits - put <> 0 ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (Z.shiftr value put)) (Z_to_bv 64 (bits - put)) (Z_to_bv 64 0)
             a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x130))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x120))) fc None m (seg_rom psegsS)).
Proof.
  intros until put. intros PR BR VR NZ K.
  zstep. zstep. zstep. rewrite (swrap_id32 (bits - put)) by lia. rewrite (dp_sraw value put) by lia.
  zstep. br_f B0. try clear B0. exact K.
Qed.

 
Lemma dp_back_done : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (s bits value put : Z),
  0 <= put <= bits -> bits <= 16 -> -2^31 <= value < 2^31 -> bits - put = 0 ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (Z.shiftr value put)) (Z_to_bv 64 (bits - put)) (Z_to_bv 64 0)
             a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x154))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 put) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflatePrime + 0x120))) fc None m (seg_rom psegsS)).
Proof.
  intros until put. intros PR BR VR Z0 K.
  zstep. zstep. zstep. rewrite (swrap_id32 (bits - put)) by lia. rewrite (dp_sraw value put) by lia.
  zstep. br_t B0. try clear B0. exact K.
Qed.
