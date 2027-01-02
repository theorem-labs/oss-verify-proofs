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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation wz := (Z_to_bv 64).

Local Ltac pgoal := match goal with |- ?G => idtac G end.
Local Ltac ppc :=
  match goal with |- context [MS _ _ ?PC _ _ _ _] => idtac PC | _ => idtac "no machine state" end.
Local Ltac phandle p :=
  match goal with H : rw_cells _ _ p ?cs |- _ => idtac cs | _ => idtac "no handle cells" end.

Section GzUngetcWalkRetcA.
  Context {rc : runConstT}.

  Lemma gzua_retc : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p c : Z) (g : gzst) (m : mem)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (fb : list byte)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 : word)
      (F : bvmap 5 word) (fc : bv 32),
    0 <= spz < 2 ^ 64 -> 0 < p ->
    mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) -> rw_cells psegsAS m (spz + -192) [CB 192 fb] ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz -> (p + 248 <= spz - 192 \/ spz <= p) ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    (forall (m' : mem),
       munch [(p + 92, p + 96)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (spz + -192) ->
       rw_cells psegsAS m' (spz + -192) [CB 192 fb] ->
       rw_cells psegsAS m' p (gz_cells (gz_set_past 0 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz c) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 (wz c))
             F (wz GZUA_EPI) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (p + 92)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
               (wz c))
          F (wz GZUA_RETC) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG spz lo p c g m pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 fb
           ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 F fc
           SPR P0 MI ST FR GEO FP APART (AL & SZ & RV) (FPB & FPS) Hc K.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(p + 92, p + 96)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    unfold HIGHMEM_LO in SPL. unfold GZUA_RETC, GZUA_EPI in *.
    unfold gz_cells, c4, c8 in Hc.
     
    first [ zstep | idtac "RETC_SW"; ppc; phandle p; fail 1 ].
    zstep. zstep.
    first [ eapply K; [exact MU| exact WM| exact MI| exact ST| exact FR| unfold gz_cells, c4, c8; exact Hc]
          | idtac "RETC_END"; phandle p; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkRetcA.
