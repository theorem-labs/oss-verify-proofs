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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).

 
 
 
Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma shr3_field : forall x c k r, x mod 8 = 0 -> 0 <= x -> c = 8 * k + r -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + c) 3 = Z.shiftr x 3 + k.
Proof. intros x c k r Hm Hx Hc Hk Hr. subst c. apply shr3_off; lia. Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma wordE : forall (a : word) v, bv_unsigned a = v -> a = Z_to_bv 64 v.
Proof. intros a v H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

 
Local Lemma rwc4E : forall segs m A x y, x = y -> rw_cells segs m A [C4 (Z_to_bv 64 x)] ->
  rw_cells segs m A [C4 (Z_to_bv 64 y)].
Proof. intros segs m A x y E H. subst y. exact H. Qed.
Local Lemma rwc8E : forall segs m A x y, x = y -> rw_cells segs m A [C8 (Z_to_bv 64 x)] ->
  rw_cells segs m A [C8 (Z_to_bv 64 y)].
Proof. intros segs m A x y E H. subst y. exact H. Qed.



Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Local Ltac blk_shadow p AL SZ RV FPS :=
  let N31 := fresh "N31" in
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  assert (SVH : Z.shiftr p 3 + SHB + 31 <= 2 ^ 47)
    by (unfold amem_rng, SHB, HIGHMEM_LO in RV |- *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in RV |- *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).

 
Local Ltac sh_reg p c H :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  unfold shadow_of in H; rewrite (shr3_field p c k r) in H by lia;
  replace (Z.shiftr p 3 + k + SHB) with (Z.shiftr p 3 + SHB + k) in H by lia.

 
Local Ltac wvalA :=
  first [ reflexivity
        | rewrite unsigned_lit by lia; lia
        | rewrite unsigned_lit_wrap; rewrite Z.mod_small by lia; lia
        | rewrite unsigned_lit_wrap; reflexivity ].

Section GzVprintfWalkA4.
  Context {rc : runConstT}.

   
   
   
  Lemma gzv_after_stall_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z),
    0 < p -> p + 248 <= 2 ^ 64 ->
    bv_unsigned s4 = shadow_of (p + 120) ->
    mem_inv psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (forall a0' : word,
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x2c8)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until p. intros Hp Hp2 H8 MI (AL & SZ & RV) (FP & FPS) K.
    blk_shadow p AL SZ RV FPS.
    sh_reg p 120 H8.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    apply wordE in H8. subst s4.
     
    shz_rd SZ 15. zstep. zstep. if_true.
    apply K.
  Qed.

   
  

   
  Lemma gzv_after_vac0_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r e ag : Z),
    0 < p -> p + 248 <= 2 ^ 64 ->
    bv_unsigned a0 = 0 -> bv_unsigned s8 = p + 120 -> bv_unsigned s1 = p -> bv_unsigned s0 = r ->
    bv_unsigned s5 = shadow_of (p + 120) -> bv_unsigned s9 = SHB ->
    0 <= r < 2 ^ 31 -> - 2 ^ 31 <= e < 2 ^ 31 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 e)] -> rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)] ->
    mem_inv psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    ((e = 0 \/ ag <> 0) -> forall (a0' a1' a2' : word), bv_unsigned a0' = r ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x434)) fc None m (seg_rom psegsAUS))) ->
    (e <> 0 -> ag = 0 -> forall (a0' a1' a2' : word), bv_unsigned a0' = e mod 2 ^ 64 ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x434)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x4c8)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until ag. intros Hp Hp2 Ha0 Hs0 Hs1 Hs3 H8 H9 Rr Re Rag C120 C76 MI (AL & SZ & RV) (FP & FPS) K0 KE.
    blk_shadow p AL SZ RV FPS.
    sh_reg p 120 H8.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    apply wordE in Ha0, Hs0, Hs1, Hs3, H8, H9. subst a0 s8 s1 s0 s5 s9.
     
    zstep. if_true.
     
    shz_rd SZ 15. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small e) by lia || idtac. zstep.
    destruct (Z.eq_dec e 0) as [E0 | N0].
    -  
      brF_t B0. clear B0.
      zstep. zstep.
      eapply K0; [left; exact E0 | wvalA].
    - brF_f B0. clear B0.
       
      zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
      zstep. rewrite (sx32_small ag) by lia || idtac. zstep.
      destruct (Z.eq_dec ag 0) as [A0 | A1].
      + brF_t B1. clear B1.
        eapply (KE N0 A0). wvalA.
      + brF_f B1. clear B1.
        zstep. zstep.
        eapply K0; [right; exact A1 | wvalA].
  Qed.

   
  

   
  Lemma gzv_to_vacate_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r av ps : Z),
    0 < p -> p + 248 <= 2 ^ 64 ->
    bv_unsigned a0 = r -> bv_unsigned s1 = p -> bv_unsigned s9 = SHB -> bv_unsigned s4 = shadow_of (p + 144) ->
    0 < r < 2 ^ 31 -> 0 <= av -> av + r < 2 ^ 31 -> 0 <= ps -> ps + r < 2 ^ 63 ->
    rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 av)] -> rw_cells psegsAUS m (p + 16) [C8 (Z_to_bv 64 ps)] ->
    mem_inv psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (forall (a0' a1' s2' s3' s4' : word) (m' : mem),
       bv_unsigned a0' = p -> bv_unsigned s2' = p + 16 -> bv_unsigned s3' = r -> bv_unsigned s4' = shadow_of (p + 16) ->
       munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 (av + r))] -> rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (ps + r))] ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x4c8)) sp gp tp t0 t1 t2 s3' s1 a0' a1' (Z_to_bv 64 0) (Z_to_bv 64 0) a4 a5 a6 a7
                  s2' s4' s4 s0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_vacate) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x470)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until ps. intros Hp Hp2 Ha0 Hs1 H9 H11 Rr Rav Rav2 Rps Rps2 C144 C16 MI (AL & SZ & RV) (FP & FPS) K.
    blk_shadow p AL SZ RV FPS.
    sh_reg p 144 H11.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    apply wordE in Ha0, Hs1, H9, H11. subst a0 s1 s9 s4.
    pose proof (munch_refl [(p + 144, p + 148); (p + 16, p + 24)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
     
    shz_rd SZ 18. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small av) by lia || idtac.
    zstep. zstep. zstep. zstep. zstep.
     
    vsh p 16 SV ESV. shz_rd SZ 2. zstep. zstep. if_false.
     
    zstep. zstep. zstep. rewrite !zb_lxor_sign, !Z.mod_small by lia. match goal with |- context [?x <? ?y] => rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) end.
    zstep. rewrite !zb_lxor_sign, !Z.mod_small by lia. match goal with |- context [?x <? ?y] => rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)) end. zstep. if_false.
    zstep. zstep. shz_rd SZ 2. zstep. zstep. if_false. zstep. zstep. zstep.
    eapply K; [ wvalA | wvalA | wvalA
              | rewrite unsigned_lit by lia; unfold shadow_of; unfold id in ESV; rewrite ESV;
                rewrite (shr3_field p 16 2 0) by lia; lia
              | exact MU | exact WM | exact MI
              | eapply rwc4E; [| eassumption]; lia
              | eapply rwc8E; [| eassumption]; lia ].
  Qed.

   
  

   
  Lemma gzv_after_vac1_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r av ps ag : Z),
    0 < p -> p + 248 <= 2 ^ 64 ->
    bv_unsigned a0 <> 0 -> bv_unsigned s1 = p -> bv_unsigned s2 = p+16 -> bv_unsigned s0 = r -> bv_unsigned s3 = shadow_of (p + 16) ->
    rw_cells psegsAUS m (bv_unsigned sp + 16) [C8 (Z_to_bv 64 (p+144))] ->
    rng RNG (bv_unsigned sp + 16) 8 -> bv_unsigned sp + 24 <= 2^64 ->
    bv_unsigned s5 = shadow_of (p + 120) -> bv_unsigned s9 = SHB ->
    bv_unsigned s4 = shadow_of (p + 144) ->
    0 < r -> r <= av -> av < 2 ^ 31 -> r <= ps -> ps < 2 ^ 63 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 av)] -> rw_cells psegsAUS m (p + 16) [C8 (Z_to_bv 64 ps)] ->
    rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)] ->
    mem_inv psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (ag = 0 -> forall (a0' a1' : word) (m' : mem),
       munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 (av - r))] -> rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (ps - r))] ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' (Z_to_bv 64 1) a3 a4 a5 a6 a7 s2 s3 s5 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x2c8)) fc None m' (seg_rom psegsAUS))) ->
    (ag <> 0 -> forall (a0' a1' a2' : word) (m' : mem),
       bv_unsigned a0' = p -> bv_unsigned a1' = (- 5) mod 2 ^ 64 -> bv_unsigned a2' = AddrAUS.d_gzwrite____str__3 ->
       munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 (av - r))] -> rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (ps - r))] ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540)) sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7
                  s2 s3 s5 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x4c8)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until ag. intros Hp Hp2 Ha0 Hs1 Hpos Hs3 H4 SLOT FSLOT SLOTB H8 H9 H11 Rr0 Rr1 Rav Rps0 Rps Rag C144 C16 C76 MI
      (AL & SZ & RV) (FP & FPS) KZ KN.
    blk_shadow p AL SZ RV FPS.
    sh_reg p 16 H4. sh_reg p 120 H8. sh_reg p 144 H11.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    apply wordE in Hs1, Hpos, Hs3, H4, H8, H9, H11. subst s1 s2 s0 s3 s5 s9 s4.
    pose proof (munch_refl [(p + 144, p + 148); (p + 16, p + 24)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
     
    zstep. brF_f B0. clear B0.
     
    shz_rd SZ 18. zstep. zstep. if_false.
     
    zstep. zstep. rewrite (sx32_small av) by lia || idtac.
    zstep. rewrite (swrap32_small (av - r)) by lia || idtac. zstep.
     
    shz_rd SZ 2. zstep. zstep. if_false.
     
    zstep. zstep. rewrite !zb_lxor_sign, !Z.mod_small by lia. match goal with |- context [?x <? ?y] => rewrite (proj2 (Z.ltb_lt x y) ltac:(lia)) end.
    zstep. zstep. rewrite !zb_lxor_sign, !Z.mod_small by lia. match goal with |- context [?x <? ?y] => rewrite (proj2 (Z.ltb_lt x y) ltac:(lia)) end. zstep. if_false.
    shz_rd SZ 2. zstep. zstep. if_false. zstep. zstep. zstep.
     
    zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small ag) by lia || idtac. zstep.
    destruct (Z.eq_dec ag 0) as [A0 | A1].
    -  
      brF_t B1. clear B1.
      shz_rd SZ 15. zstep. zstep. if_true.
      eapply (KZ A0); [ exact MU | exact WM | exact MI
                      | eapply rwc4E; [| eassumption]; rewrite ?swrap32_small by lia; lia
                      | eapply rwc8E; [| eassumption]; lia ].
    - brF_f B1. clear B1.
       
      zstep. zstep. zstep. zstep. zstep.
      eapply (KN A1); [ wvalA | wvalA
                      | wvalA
                      | exact MU | exact WM | exact MI
                      | eapply rwc4E; [| eassumption]; rewrite ?swrap32_small by lia; lia
                      | eapply rwc8E; [| eassumption]; lia ].
  Qed.
End GzVprintfWalkA4.
