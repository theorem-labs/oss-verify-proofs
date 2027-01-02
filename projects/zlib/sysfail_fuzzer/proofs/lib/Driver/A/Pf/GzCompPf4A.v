(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA GzCompPf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma lor_lt_pow2 : forall a b n, 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n -> 0 < n -> 0 <= Z.lor a b < 2 ^ n.
Proof.
  intros a b n Ha Hb Hn.
  assert (N0 : 0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  split; [exact N0|].
  destruct (Z.eq_dec (Z.lor a b) 0) as [E | NE]; [rewrite E; lia|].
  apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
  apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [-> | A0]; [cbn; lia | apply Z.log2_lt_pow2; lia].
  - destruct (Z.eq_dec b 0) as [-> | B0]; [cbn; lia | apply Z.log2_lt_pow2; lia].
Qed.

Lemma lor_nonzero : forall a b, (a <> 0 \/ b <> 0) -> Z.lor a b <> 0.
Proof. intros a b H E. apply Z.lor_eq_0_iff in E. lia. Qed.

Section GzCompPf4A.
  Context {rc : runConstT}.

  

  Lemma gzc_p608A : forall (RNG : footprint) (Q : machine_state -> Prop) (p reset avail flush sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 104) [C4 (wz reset)] -> 0 <= reset < 2 ^ 31 ->
    rw_cells psegsAS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    0 <= flush <= 5 ->
    (reset = 0 -> forall y10 : word, evtF psegsAS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 p (wz flush) y10 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13))
          s3 s5 s8 s11 t3 t4 t5 t6 F GZC_688 fc m)) ->
    (reset <> 0 -> avail = 0 -> flush = 0 -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 p (wz flush) y10 y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13))
          s3 s5 s8 s11 t3 t4 t5 t6 F GZC_1708 fc m)) ->
    (reset <> 0 -> (avail <> 0 \/ flush <> 0) -> forall y11 : word, evtF psegsAS RNG Q
       (gzc_ms1 (wz GZC_676) sp gp tp t0 t1 t2 (wz (p + 104)) s1 p (wz flush) s1 y11 a2 a3 a4 a5 a6 a7
          (wz (shadow_of p + 13)) s3 s5 s8 s11 t3 t4 t5 t6 F AddrAS.f_deflateReset fc m)) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
         F GZC_608 fc m).
  Proof.
    intros RNG Q p reset avail flush sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11
      t3 t4 t5 t6 RIMG P0 (AL & SZ & RV) (FP & FPS) CRS RSR CAV AVR FLR K0 KZ KR.
    unfold gzc_ms1, gzc_any, GZC_608, GZC_676, GZC_688, GZC_1708 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, KZ, KR |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 104 SV ESV. shz_rd SZ 13. zstep. zstep. if_false.
    zstep. rewrite (sx32_small reset) by lia. zstep.
    destruct (Z.eq_dec reset 0) as [R0 | R0].
    - brF_t B0. clear B0. exact (K0 R0 _).
    - brF_f B0. clear B0.
       
      zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
      zstep. rewrite (sx32_small avail) by lia. zstep. zstep.
      destruct (Z.eq_dec avail 0) as [A0 | A0]; [destruct (Z.eq_dec flush 0) as [F0 | F0] |].
      + subst avail flush. if_true. exact (KZ R0 eq_refl eq_refl _ _).
      + pose proof (lor_lt_pow2 avail flush 31 ltac:(lia) ltac:(lia) ltac:(lia)) as LB.
        pose proof (lor_nonzero avail flush (or_intror F0)) as LN.
        set (L := Z.lor avail flush) in *.
         
        brF_f B0. clear B0. zstep. zstep. exact (KR R0 (or_intror F0) _).
      + pose proof (lor_lt_pow2 avail flush 31 ltac:(lia) ltac:(lia) ltac:(lia)) as LB.
        pose proof (lor_nonzero avail flush (or_introl A0)) as LN.
        set (L := Z.lor avail flush) in *.
        brF_f B0. clear B0. zstep. zstep. exact (KR R0 (or_introl A0) _).
  Qed.

End GzCompPf4A.
