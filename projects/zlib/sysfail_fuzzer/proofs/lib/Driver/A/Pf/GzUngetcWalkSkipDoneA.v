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

Local Ltac pgoal := match goal with |- ?G => idtac G end.

Section GzUngetcWalkSkipDoneA.
  Context {rc : runConstT}.

  Lemma gzua_skipdone : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p c : Z) (m : mem)
      (j0 : list byte) (w8 w16 w24 w32 w40 w64 w80 : word)
      (xra xs0 xs1 xs2 xs3 xs4 xs5 xs6 xs7 xs8 xs9 xs10 xs11 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    0 <= spz < 2 ^ 64 -> - 2 ^ 31 <= c < 2 ^ 31 ->
    mem_inv psegsAS m ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz ->
    rw_cells psegsAS m (spz + -192)
      [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40; C8 (wz (Z.shiftr p 3)); C8 (wz c); C8 w64; C8 (wz SHB); C8 w80;
       C8 xs11; C8 xs10; C8 xs9; C8 xs8; C8 xs7; C8 xs6; C8 xs5; C8 xs4; C8 xs3; C8 xs2; C8 xs1; C8 xs0; C8 xra] ->
    (0 <= c ->
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (Z.shiftr p 3)) s4 s5 s6
                  s7 s8 s9 s10 s11 t3 t4 t5 (wz c))
             F (wz GZUA_MAIN) fc None m (seg_rom psegsAS))) ->
    (c < 0 ->
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (Z.shiftr p 3)) s4 s5 s6
                  s7 s8 s9 s10 s11 t3 t4 t5 (wz c))
             F (wz GZUA_FAIL) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz GZUA_SKIP_DONE) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG spz lo p c m j0 w8 w16 w24 w32 w40 w64 w80 xra xs0 xs1 xs2 xs3 xs4 xs5 xs6 xs7 xs8 xs9 xs10 xs11
           ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
           SPR CR MI GEO FP FR KM KF.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    unfold HIGHMEM_LO in SPL. unfold GZUA_SKIP_DONE, GZUA_MAIN, GZUA_FAIL in *.
     
    first [ zstep | idtac "SKD_LD56"; pgoal; fail 1 ].
    first [ zstep | idtac "SKD_LD72"; pgoal; fail 1 ].
    first [ zstep | idtac "SKD_LD48"; pgoal; fail 1 ].
    zstep.
    destruct (Z.ltb_spec c 0) as [NEG|POS].
    - brF_t_by B ltac:(first [ lia | (Z.div_mod_to_equations; lia)
                             | (change 18446744073709551615 with (Z.ones 64) in B; rewrite Z.land_ones in B by lia;
                                change (2 ^ 64) with 18446744073709551616 in B; Z.div_mod_to_equations; lia)
                             | (match type of B with ?T => idtac "SKD_BT" T end; fail 1) ]).
      try clear B.
      first [ exact (KF NEG) | idtac "SKD_FAIL"; pgoal; fail 1 ].
    - brF_f_by B ltac:(first [ lia | (Z.div_mod_to_equations; lia)
                             | (change 18446744073709551615 with (Z.ones 64) in B; rewrite Z.land_ones in B by lia;
                                change (2 ^ 64) with 18446744073709551616 in B; Z.div_mod_to_equations; lia)
                             | (match type of B with ?T => idtac "SKD_BF" T end; fail 1) ]).
      try clear B.
      first [ exact (KM POS) | idtac "SKD_MAIN"; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkSkipDoneA.
