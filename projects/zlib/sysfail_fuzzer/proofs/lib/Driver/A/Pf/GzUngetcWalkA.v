(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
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

 
Definition gzua_frame0 (lo88 : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [CB 88 lo88; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section GzUngetcWalkA.
  Context {rc : runConstT}.

   
  Lemma gzua_enter : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p : Z) (m : mem)
      (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    0 <= spz < 2 ^ 64 -> 0 < p < 2 ^ 64 ->
    mem_inv psegsAS m -> stk psegsAS m lo spz ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz ->
    (forall (m' : mem) (lo88 : list byte),
       munch [(spz + -192, spz)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo (spz + -192) ->
       rw_cells psegsAS m' (spz + -192) (gzua_frame0 lo88 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 s1 a0 (wz p) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (wz GZUA_LOOKT) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (wz spz) gp tp t0 t1 t2 s0 s1 a0 (wz p) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz GZUA_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG spz lo p m ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc SPR PR MI ST GEO FP K.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz + -192, spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold HIGHMEM_LO in SPL. unfold GZUA_ENTRY, GZUA_LOOKT, gzua_frame0 in *.
     
    zstep. carve_frame 192%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. brF_f K0. try clear K0.
    first [ eapply K; [exact MU| exact WM| exact MI| exact ST| exact FR]
          | idtac "ENTERGOAL"; match goal with |- ?G => idtac G end;
            match goal with H : munch _ _ _ |- _ => let T := type of H in idtac "MU:" T end; fail 1 ].
  Qed.
End GzUngetcWalkA.
