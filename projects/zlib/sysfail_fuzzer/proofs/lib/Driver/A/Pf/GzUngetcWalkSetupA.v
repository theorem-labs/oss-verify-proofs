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

Local Lemma shr3_offT : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma land7_offT : forall x k, x mod 8 = 0 -> 0 <= x -> 0 <= k -> Z.land (x + 8 * k) 7 = 0.
Proof.
  intros x k Hm Hx Hk. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Local Ltac pgoal := match goal with |- ?G => idtac G end.
Local Ltac pctx :=
  match goal with H : rw_cells _ _ (_ + -192) _ |- _ => let T := type of H in idtac "FRAME:" T | _ => idtac "FRAME: none" end;
  match goal with H : munch _ _ _ |- _ => let T := type of H in idtac "MUNCH:" T | _ => idtac "MUNCH: none" end.

 
Local Ltac shnT p c :=
  let k := eval vm_compute in (c / 8) in
  try (replace (Z.shiftr (p + c) 3) with (Z.shiftr p 3 + k) in *
         by (rewrite <- (shr3_offT p k 0) by lia; reflexivity));
  try (replace (Z.shiftr p 3 + k + SHB) with (Z.shiftr p 3 + SHB + k) in * by lia).

Section GzUngetcWalkSetupA.
  Context {rc : runConstT}.

  Lemma gzua_setup : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p : Z) (m : mem)
      (j0 j1 j2 j3 j4 j5 j6 j7 j9 : list byte) (xra xs0 xs1 xs2 xs3 xs4 xs5 xs6 xs7 xs8 xs9 xs10 xs11 : word)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    0 <= spz < 2 ^ 64 -> 0 < p ->
    mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) ->
    rw_cells psegsAS m (spz + -192)
      [CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; C8 (wz (Z.shiftr p 3 + SHB + 15));
       CB 8 j9; C8 (wz (p + 120));
       C8 xs11; C8 xs10; C8 xs9; C8 xs8; C8 xs7; C8 xs6; C8 xs5; C8 xs4; C8 xs3; C8 xs2; C8 xs1; C8 xs0; C8 xra] ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz ->
    gz_blkA m p ->
    (forall (m' : mem) (u0 u1 u2 : word),
       munch [(spz + -192, spz)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (spz + -192) ->
       rw_cells psegsAS m' (spz + -192)
         [CB 8 j0; C8 (wz 3); C8 (wz 3); C8 (wz 3); C8 (wz (Z.shiftr p 3 + SHB + 9)); C8 (wz (p + 72));
          C8 (wz (Z.shiftr p 3)); C8 s0; C8 (wz (Z.shiftr p 3 + SHB + 15)); C8 (wz SHB); C8 (wz (p + 120));
          C8 xs11; C8 xs10; C8 xs9; C8 xs8; C8 xs7; C8 xs6; C8 xs5; C8 xs4; C8 xs3; C8 xs2; C8 xs1; C8 xs0; C8 xra] ->
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 (wz (Z.shiftr p 3 + SHB + 1)) (wz p) u0 u1 u2 a3 a4 a5 a6 a7
                  (wz (Z.shiftr p 3 + SHB + 2)) (wz (Z.shiftr p 3 + SHB + 18)) (wz (p + 112)) (wz (p + 8)) (wz (p + 16))
                  (wz (p + 88)) (wz (p + 144)) (wz (Z.shiftr p 3 + SHB + 14)) (wz (Z.shiftr p 3 + SHB))
                  (wz (Z.shiftr p 3 + SHB + 11)) t3 t4 t5 t6)
             F (wz GZUA_SKIP_BODY) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (Z.shiftr p 3))
               (wz (p + 112)) (wz (p + 72)) (wz (Z.shiftr p 3 + SHB + 9)) s7 s8 (wz (Z.shiftr p 3 + SHB + 14)) s10 s11
               t3 t4 t5 t6)
          F (wz GZUA_SKIP_SETUP) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG spz lo p m j0 j1 j2 j3 j4 j5 j6 j7 j9 xra xs0 xs1 xs2 xs3 xs4 xs5 xs6 xs7 xs8 xs9 xs10 xs11
           ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s10 s11 t3 t4 t5 t6 F fc
           SPR P0 MI ST FR GEO FP (AL & SZ & RV) K.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz + -192, spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (P8 : p mod 8 = 0) by lia.
    pose proof (land7_offT p 0 P8 ltac:(lia) ltac:(lia)) as L0. replace (p + 8 * 0) with p in L0 by lia.
    pose proof (land7_offT p 11 P8 ltac:(lia) ltac:(lia)) as L88. change (8 * 11) with 88 in L88.
    pose proof (land7_offT p 18 P8 ltac:(lia) ltac:(lia)) as L144. change (8 * 18) with 144 in L144.
    unfold HIGHMEM_LO in SPL. unfold GZUA_SKIP_SETUP, GZUA_SKIP_BODY in *.
     
    first [ zstep | idtac "SETUP_SD32"; pctx; pgoal; fail 1 ].
    first [ zstep | idtac "SETUP_SD40"; pctx; pgoal; fail 1 ].
    first [ zstep | idtac "SETUP_SD56"; pctx; pgoal; fail 1 ].
     
    zstep. zstep. zstep. zstep.
    first [ zstep | idtac "SETUP_SD48"; pctx; pgoal; fail 1 ].
     
    zstep. zstep. zstep.
    first [ zstep | idtac "SETUP_SD24"; pctx; pgoal; fail 1 ].
    

    do 9 zstep.
    first [ zstep | idtac "SETUP_SD16"; pctx; pgoal; fail 1 ].
     
    zstep. zstep.
    first [ zstep | idtac "SETUP_SD8"; pctx; pgoal; fail 1 ].
    zstep.
    first [ zstep | idtac "SETUP_SD72"; pctx; pgoal; fail 1 ].
    zstep. zstep.
    rewrite ?L0, ?L88, ?L144 in *.
    change (0 + 3) with 3 in *.
    shnT p 8. shnT p 16. shnT p 88. shnT p 144.
    first [ eapply K; [exact MU| exact WM| exact MI| exact ST| exact FR]
          | idtac "SETUP_END"; pctx; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkSetupA.
