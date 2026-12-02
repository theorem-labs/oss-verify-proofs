(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation wz := (Z_to_bv 64).

Local Lemma shr3_offC : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthC : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

Local Ltac vshC x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offC x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

Local Ltac shz_rdC H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthC n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Local Ltac pgoal := match goal with |- ?G => idtac G end.
Local Ltac pctx :=
  match goal with H : rw_cells _ _ (_ + -192) _ |- _ => let T := type of H in idtac "FRAME:" T | _ => idtac "FRAME: none" end;
  match goal with H : munch _ _ _ |- _ => let T := type of H in idtac "MUNCH:" T | _ => idtac "MUNCH: none" end;
  match goal with H : u8ro _ _ _ _ |- _ => let T := type of H in idtac "SHZ:" T | _ => idtac "SHZ: none" end.

 
Definition gzua_frame1 (lo64 lo16 : list byte) (v64 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [CB 64 lo64; C8 v64; CB 16 lo16; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
   C8 ra].

Section GzUngetcWalkChkA.
  Context {rc : runConstT}.

  Lemma gzua_chk : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p er w76 sz : Z) (m : mem)
      (lo88 : list byte) (xra xs0 xs1 xs2 xs3 xs4 xs5 xs6 xs7 xs8 xs9 xs10 xs11 : word)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    0 <= spz < 2 ^ 64 -> 0 < p ->
    - 2 ^ 31 <= er < 2 ^ 31 -> 0 <= w76 < 2 ^ 31 -> 0 <= sz < 2 ^ 31 ->
    mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) ->
    rw_cells psegsAS m (spz + -192) [CB 88 lo88; C8 xs11; C8 xs10; C8 xs9; C8 xs8; C8 xs7; C8 xs6; C8 xs5; C8 xs4; C8 xs3;
                                     C8 xs2; C8 xs1; C8 xs0; C8 xra] ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz ->
    (p + 248 <= spz - 192 \/ spz <= p) ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 120) [C4 (wz er)] -> rw_cells psegsAS m (p + 76) [C4 (wz w76)] ->
    rw_cells psegsAS m (p + 40) [C4 (wz sz)] ->
     
    (er <> 0 -> er <> -5 -> w76 = 0 -> sz = 0 -> forall (m' : mem) (lo64 lo16 : list byte) (u1 u2 : word),
       munch [(spz + -192, spz)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (spz + -192) ->
       rw_cells psegsAS m' (spz + -192)
         (gzua_frame1 lo64 lo16 (wz (Z.shiftr p 3 + SHB + 15)) xra xs0 xs1 xs2 xs3 xs4 xs5 xs6 xs7 xs8 xs9 xs10 xs11) ->
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 (wz p) (wz (p + 76)) u1 u2 a3 (wz (p + 120)) a5 a6 a7 (wz SHB) s3
                  s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZUA_FAIL) fc None m' (seg_rom psegsAS))) ->
     
    ((er = 0 \/ er = -5 \/ w76 <> 0 \/ sz <> 0) -> forall (m' : mem) (lo64 lo16 : list byte) (u1 u2 : word),
       munch [(spz + -192, spz)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (spz + -192) ->
       rw_cells psegsAS m' (spz + -192)
         (gzua_frame1 lo64 lo16 (wz (Z.shiftr p 3 + SHB + 15)) xra xs0 xs1 xs2 xs3 xs4 xs5 xs6 xs7 xs8 xs9 xs10 xs11) ->
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 (wz p) (wz (p + 76)) u1 u2 a3 (wz (p + 120)) a5 a6 a7 (wz SHB) s3
                  s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZUA_ERRCLR) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz GZUA_RET_LOOK) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG spz lo p er w76 sz m lo88 xra xs0 xs1 xs2 xs3 xs4 xs5 xs6 xs7 xs8 xs9 xs10 xs11
           ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
           SPR P0 ERR W76R SZR MI ST FR GEO FP APART (GOT & SHV) (AL & SZ & RV) (FPB & FPS) CE C76 C40 KF KG.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz + -192, spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 192).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold HIGHMEM_LO in SPL. unfold GZUA_RET_LOOK, GZUA_FAIL, GZUA_ERRCLR, gzua_frame1 in *.
     
    zstep. zstep. zstep. vshC p 120 SV ESV. zstep.
    first [ shz_rdC SZ 15 | idtac "CHK_SHZ_LOST"; pctx; pgoal; fail 1 ].
     
    zstep. zstep. if_false.
    first [ zstep | idtac "CHK_ERR_READ"; pctx; pgoal; fail 1 ].
    rewrite (sx32_small er) by lia. zstep. zstep. zstep.
    destruct (Z.eq_dec er (-5)) as [E5|N5].
    { subst er. brF_t B1. try clear B1. unfold id in ESV. subst SV.
      first [ eapply (KG (or_intror (or_introl eq_refl))); [exact MU| exact WM| exact MI| exact ST| exact FR]
            | idtac "CHK_GO1"; pctx; pgoal; fail 1 ]. }
    brF_f_by B1 ltac:(first [ lia | (Z.div_mod_to_equations; lia)
                            | (change 18446744073709551615 with (Z.ones 64) in B1; rewrite Z.land_ones in B1 by lia;
                               change (2 ^ 64) with 18446744073709551616 in B1; Z.div_mod_to_equations; lia)
                            | (match type of B1 with ?T => idtac "CHK_B1" T end; fail 1) ]).
    try clear B1. zstep.
    destruct (Z.eq_dec er 0) as [E0|N0].
    { subst er. brF_t B2. try clear B2. unfold id in ESV. subst SV.
      first [ eapply (KG (or_introl eq_refl)); [exact MU| exact WM| exact MI| exact ST| exact FR]
            | idtac "CHK_GO2"; pctx; pgoal; fail 1 ]. }
    brF_f_by B2 ltac:(first [ lia | (Z.div_mod_to_equations; lia)
                            | (change 18446744073709551615 with (Z.ones 64) in B2; rewrite Z.land_ones in B2 by lia;
                               change (2 ^ 64) with 18446744073709551616 in B2; Z.div_mod_to_equations; lia)
                            | (match type of B2 with ?T => idtac "CHK_B2" T end; fail 1) ]).
    try clear B2.
     
    zstep. zstep. vshC p 76 SV ESV. shz_rdC SZ 9.
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small w76) by lia. zstep.
    destruct (Z.eq_dec w76 0) as [W0|WN].
    2: { brF_t B3. try clear B3. unfold id in ESV. subst SV.
         first [ eapply (KG (or_intror (or_intror (or_introl WN)))); [exact MU| exact WM| exact MI| exact ST| exact FR]
               | idtac "CHK_GO3"; pctx; pgoal; fail 1 ]. }
    subst w76. brF_f B3. try clear B3.
     
    zstep. zstep. zstep. vshC p 40 SV ESV. shz_rdC SZ 5.
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small sz) by lia. zstep.
    destruct (Z.eq_dec sz 0) as [S0|SN].
    - subst sz. brF_t B4. try clear B4. unfold id in ESV. subst SV.
      first [ eapply (KF N0 N5 eq_refl eq_refl); [exact MU| exact WM| exact MI| exact ST| exact FR]
            | idtac "CHK_FAIL"; pctx; pgoal; fail 1 ].
    - brF_f B4. try clear B4. unfold id in ESV. subst SV.
      first [ eapply (KG (or_intror (or_intror (or_intror SN)))); [exact MU| exact WM| exact MI| exact ST| exact FR]
            | idtac "CHK_GO4"; pctx; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkChkA.
