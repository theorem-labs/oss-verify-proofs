(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.

#[local] Abbreviation mem := (word -> option byte).

 
 
 
Local Lemma fl_shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma fl_zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Ltac fvsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (fl_shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac fshz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (fl_zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Local Ltac fsx32s v := rewrite (sx32_small v) by lia || idtac.

 
Local Lemma fl_ltu4 : forall fl, -2^31 <= fl < 2^31 ->
  bv_ltu (Z_to_bv 64 4) (Z_to_bv 64 fl) = (fl <? 0) || (4 <? fl).
Proof.
  intros fl H. unfold bv_ltu. rewrite !unsigned_lit_wrap.
  change (4 mod 2 ^ 64) with 4.
  destruct (Z.ltb_spec fl 0) as [H0|H0].
  - replace (fl mod 2^64) with (fl + 2^64) by (apply (Z.mod_unique fl (2^64) (-1)); lia).
    cbn [orb]. apply Z.ltb_lt. lia.
  - rewrite Z.mod_small by lia. cbn [orb]. reflexivity.
Qed.

Section GzFlushWalkSAU.
  Context {rc : runConstT}.

   
  Local Ltac gzf_setup p :=
    lazymatch goal with
    | AL : p mod 8 = 0, SZ : shz0 _ _ p 248, FPS : rng _ (shadow_of p) _ |- _ =>
        pose proof (nshz_248 p ltac:(lia) AL) as N31;
        unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
        rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS
    end.

   
   
   
  Lemma gzf_refuseA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p mode err again : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= again < 2 ^ 31 ->
    mode <> GZ_WRITE \/ (err <> 0 /\ again = 0) ->
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 mode)] -> rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 again)] ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 err)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a2' a3' a4' : word) (m' : mem),
       munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) a1 a2' a3' a4' a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzflush) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until again. intros Ha0 Hp Hp2 HMr HEr HAr Hbad CM CA CE MI ST LO LOA FSTK FIMG (GOT & SHV)
      (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV. unfold GZ_WRITE in Hbad.
    gzf_setup p.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. brF_f B0. try clear B0.
    zstep. replace (Z.land p 7) with 0 by (symmetry;change 7 with (Z.ones 3);rewrite Z.land_ones by lia;exact AL). zstep. if_false.
     
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. fvsh p 24 SV ESV. fshz_rd SZ 3. zstep. zstep. if_false.
    zstep. fsx32s mode. zstep. zstep. zstep.
    destruct (Z.eq_dec mode 31153) as [MW|MNW].
    - destruct Hbad as [Hbad|(HE & HA)]; [exfalso; exact (Hbad MW)|].
      subst mode. brF_f B0. try clear B0.
       
      zstep. zstep. zstep. fvsh p 120 SV ESV. fshz_rd SZ 15. zstep. zstep. if_false.
      zstep. fsx32s err. zstep. brF_f B0. try clear B0.
       
      zstep. zstep. zstep. fvsh p 76 SV ESV. fshz_rd SZ 9. zstep. zstep. if_false.
      zstep. fsx32s again. subst again. zstep. brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST].
    - brF_t B0. try clear B0.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST].
  Qed.

   
  

   
  Lemma gzf_to_errorA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p err again : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= again < 2 ^ 31 -> (err = 0 \/ again <> 0) ->
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 GZ_WRITE)] -> rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 again)] ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 err)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a3' a4' : word) (m2 : mem),
       munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 -> wmono psegsAUS m m2 -> mem_inv psegsAUS m2 ->
       stk psegsAUS m2 lo (bv_unsigned sp - 48) ->
       rw_cells psegsAUS m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5 a6 a7
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) a1 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m2 (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzflush) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until again. intros Ha0 Hp Hp2 HEr HAr HOK CM CA CE MI ST LO LOA FSTK FIMG (GOT & SHV)
      (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV. unfold GZ_WRITE in CM.
    gzf_setup p.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. brF_f B0. try clear B0.
    zstep. replace (Z.land p 7) with 0 by (symmetry;change 7 with (Z.ones 3);rewrite Z.land_ones by lia;exact AL). zstep. if_false.
     
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. fvsh p 24 SV ESV. fshz_rd SZ 3. zstep. zstep. if_false.
    zstep. fsx32s 31153. zstep. zstep. zstep. brF_f B0. try clear B0.
     
    zstep. zstep. zstep. fvsh p 120 SV ESV. fshz_rd SZ 15. zstep. zstep. if_false.
    zstep. fsx32s err. zstep.
    destruct (Z.eq_dec err 0) as [E0|EN0].
    -  
      subst err. brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      unfold id in ESV. subst SV.
      replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) in ST by lia.
      eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR].
    -  
      destruct HOK as [HOK|HOK]; [contradiction|].
      brF_f B0. try clear B0.
      zstep. zstep. zstep. fvsh p 76 SV ESV. fshz_rd SZ 9. zstep. zstep. if_false.
      zstep. fsx32s again. zstep. brF_f B0. try clear B0.
      zstep. zstep. zstep. zstep. zstep. zstep.
      unfold id in ESV. subst SV.
      replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) in ST by lia.
      eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

   
  

   
   
  Lemma gzf_bad_flushA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 s00 s10' s20 s30 s40 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p fl : Z),
    -2 ^ 31 <= fl < 2 ^ 31 -> fl < 0 \/ 4 < fl ->
    rw_cells psegsAUS m (bv_unsigned sp + -48) [C8 s40; C8 s30; C8 s20; C8 s10'; C8 s00; C8 ra0] ->
    stk psegsAUS m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (stk psegsAUS m lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra0 sp gp tp t0 t1 t2 s00 s10' (Z_to_bv 64 (-2)) a1 (Z_to_bv 64 4) a3 a4 a5 a6 a7
                  s20 s30 s40 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p)
               a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 fl)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fl. intros Hfl Hbad FR ST LO LOA SPHI FSTK FIMG K.
    pose proof (@ATOP_lo rc) as ALO.
     
    zstep. zstep. zstep.
    rewrite (fl_ltu4 fl Hfl).
    replace ((fl <? 0) || (4 <? fl)) with true
      by (destruct Hbad as [B|B]; [rewrite (proj2 (Z.ltb_lt _ _) B)| rewrite (proj2 (Z.ltb_lt 4 fl) B), orb_true_r];
          reflexivity).
    cbv iota.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
    apply K. exact ST.
  Qed.

  

  Local Ltac gzf_skip_prefix p fl SV ESV SZ :=
    zstep; zstep; zstep;
    rewrite (fl_ltu4 fl ltac:(lia));
    (replace ((fl <? 0) || (4 <? fl)) with false
       by (rewrite (proj2 (Z.ltb_ge fl 0) ltac:(lia)), (proj2 (Z.ltb_ge 4 fl) ltac:(lia)); reflexivity));
    cbv iota;
    zstep; zstep; zstep; fvsh p 112 SV ESV; fshz_rd SZ 14; zstep; zstep; if_false;
    zstep; zstep; zstep; zstep.

   
  Lemma gzf_to_zeroA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p fl skip : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> 0 <= fl <= 4 -> 0 < skip < 2 ^ 63 ->
    rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 skip)] ->
    lo + 48 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall (a2' a3' : word),
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzflush + 232)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 fl) a2' a3' a4 a5 a6 a7
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 fl)
                  s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_zero) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p)
               a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 fl)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until skip. intros Hp Hp2 Hfl Hsk CS LO LOA SPHI FSTK FIMG (AL & SZ & RV) (FP & FPS) K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ.
    rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    gzf_skip_prefix p fl SV ESV SZ.
     
    brF_f B0. try clear B0. zstep. zstep.
    unfold id in ESV. subst SV. apply K.
  Qed.

   
  Lemma gzf_to_compA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p fl : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> 0 <= fl <= 4 ->
    rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 0)] ->
    lo + 48 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall (a2' a3' : word),
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzflush + 256)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 fl) a2' a3' a4 a5 a6 a7
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 fl)
                  s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p)
               a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 fl)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fl. intros Hp Hp2 Hfl CS LO LOA SPHI FSTK FIMG (AL & SZ & RV) (FP & FPS) K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ.
    rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    gzf_skip_prefix p fl SV ESV SZ.
     
    brF_t B0. try clear B0. zstep.
    unfold id in ESV. subst SV. apply K.
  Qed.

  

  Lemma gzf_zero_failA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p fl : Z),
    lo + 48 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p)
               (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) a4 a5 a6 a7
               (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 fl)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzflush + 256)) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p)
               (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB)
               (Z_to_bv 64 fl) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzflush + 232)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fl. intros LO LOA SPHI FSTK FIMG K.
    pose proof (@ATOP_lo rc) as ALO.
    zstep. zstep. zstep. zstep. zstep. brF_t B0. try clear B0.
    exact K.
  Qed.

   
  Lemma gzf_zero_okA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p fl r : Z),
    - 2 ^ 31 <= r < 2 ^ 31 -> r <> -1 ->
    lo + 48 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzflush + 256)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
               (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 r) (Z_to_bv 64 (-1))
               a4 a5 a6 a7 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 fl)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p)
               (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB)
               (Z_to_bv 64 fl) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzflush + 232)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until r. intros HR HN LO LOA SPHI FSTK FIMG K.
    pose proof (@ATOP_lo rc) as ALO.
    zstep. zstep. zstep. zstep. zstep. brF_f B0. try clear B0.
    zstep. exact K.
  Qed.

  

  Lemma gzf_tailA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (s4 : word)
      (ra0 s00 s10' s20 s30 s40 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p err : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> - 2 ^ 31 <= err < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 err)] ->
    rw_cells psegsAUS m (bv_unsigned sp + -48) [C8 s40; C8 s30; C8 s20; C8 s10'; C8 s00; C8 ra0] ->
    stk psegsAUS m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (stk psegsAUS m lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra0 sp gp tp t0 t1 t2 s00 s10' (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                  s20 s30 s40 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p)
               a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzflush + 256)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until err. intros Hp Hp2 HEr CE FR ST LO LOA SPHI FSTK FIMG (AL & SZ & RV) (FP & FPS) K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ.
    rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    fshz_rd SZ 15. zstep. zstep. if_false.
    zstep. fsx32s err.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
    apply K. exact ST.
  Qed.
End GzFlushWalkSAU.
