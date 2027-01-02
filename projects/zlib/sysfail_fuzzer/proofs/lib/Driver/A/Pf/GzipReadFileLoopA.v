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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.


Lemma signed_litL : forall a, - 2 ^ 63 <= a < 2 ^ 63 -> bv_signed (Z_to_bv 64 a) = a.
Proof.
  intros a Ha. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  Z.div_mod_to_equations. lia.
Qed.

Lemma lts_litL : forall a b, - 2 ^ 63 <= a < 2 ^ 63 -> - 2 ^ 63 <= b < 2 ^ 63 ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_lts. rewrite !signed_litL by lia. reflexivity. Qed.

 

Ltac decide_lts b :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with b
        by (symmetry; rewrite ?lts_litL by lia;
            repeat match goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y) end;
            cbn [negb]; first [reflexivity | exfalso; lia]);
      cbv iota
  end.

Definition grd_loop_preA (p fd n got : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  0 <= got /\ got <= n /\ n < 2 ^ 31 /\ - 2 ^ 31 <= fd < 2 ^ 31
  /\ rw_cells psegsAS m (p + 28) [C4 (Z_to_bv 64 fd)] /\ gz_blkA m p
  /\ nrl_fpA RNG 272 SP /\ gz_fpA RNG p.

Lemma gz_read_read_call_walkA :
  forall (s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n buf fd got : Z) (RNG : footprint) (SP : Z),
    grd_loop_preA p fd n got m RNG SP ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A AddrAS.f_tramp_sys_read p (Z_to_bv 64 n) (Z_to_bv 64 buf) (Z_to_bv 64 n) s5 s8
                          (Z_to_bv 64 got) (Z_to_bv 64 (AddrAS.f_gz_read + 1308)) gp tp t0 t1 t2
                          (Z_to_bv 64 fd) (Z_to_bv 64 (buf + got)) (Z_to_bv 64 (Z.min (n - got) (2 ^ 30)))
                          a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1256) p (Z_to_bv 64 n) (Z_to_bv 64 buf) (Z_to_bv 64 n) s5 s8
                (Z_to_bv 64 got) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n buf fd got RNG SP
         (G0 & GW & WS & FDR & CFD & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)).
  unfold grd_ms2A.
  gr_sv p AL SZ RV FPS.
   
  zstep. rewrite (swrap32_smallL (n - got)) by lia.
  zstep. zstep.
  destruct (Z_lt_le_dec (n - got) (2 ^ 30)) as [LT | GE]; [brF_t BC | brF_f BC; zstep].
  all: clear BC.
   
  all: zstep.
  all: zstep.
  all: vsh p 28 SV ESV.
  all: shz_rd SZ 3.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: rewrite (sx32_small fd) by lia.
  all: zstep.
  all: zstep.
  all: zstep.
  all: zstep.
   
  all: match goal with
       | |- context [Z.land ?g ?k] =>
           replace (Z.land g k) with g
             by (change k with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia)
       end.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold grd_ms2A, grd_ms0A, shadow_of.
  1: rewrite Z.min_l by lia.
  2: rewrite Z.min_r by lia.
  all: reflexivity.
Qed.

Lemma gz_read_read_more_walkA :
  forall (s3 s5 s8 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n got r : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 272 SP -> 0 <= got -> 0 < r -> got + r < n -> n < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1256) p (Z_to_bv 64 n) s3 (Z_to_bv 64 n) s5 s8
                          (Z_to_bv 64 (got + r)) ra gp tp t0 t1 t2 (Z_to_bv 64 r) (Z_to_bv 64 r) a2 a3 a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1308) p (Z_to_bv 64 n) s3 (Z_to_bv 64 n) s5 s8 (Z_to_bv 64 got) ra gp tp
                t0 t1 t2 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s5 s8 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n got r RNG SP
         (RIMG & RSTK) G0 R0 GR WS.
  unfold grd_ms2A, grd_ms0A.
   
  zstep. replace (r + 0) with r by lia. rewrite (swrap32_smallL r) by lia.
  zstep.
  decide_lts false.
  zstep. rewrite (swrap32_smallL (got + r)) by lia.
  zstep. brF_t BM. clear BM.
  apply evtF_done. reflexivity.
Qed.

Lemma gz_read_read_enough_walkA :
  forall (s3 s5 s8 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n got r : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 272 SP -> 0 <= got -> 0 < r -> n <= got + r -> got + r < 2 ^ 31 -> 0 <= n ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1000) p (Z_to_bv 64 n) s3 (Z_to_bv 64 n) s5 s8
                          (Z_to_bv 64 (got + r)) ra gp tp t0 t1 t2 (Z_to_bv 64 0) (Z_to_bv 64 r) a2 a3 a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1308) p (Z_to_bv 64 n) s3 (Z_to_bv 64 n) s5 s8 (Z_to_bv 64 got) ra gp tp
                t0 t1 t2 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s5 s8 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n got r RNG SP
         (RIMG & RSTK) G0 R0 GR GS WS.
  unfold grd_ms2A, grd_ms0A.
   
  zstep. replace (r + 0) with r by lia. rewrite (swrap32_smallL r) by lia.
  zstep. decide_lts false.
  zstep. rewrite (swrap32_smallL (got + r)) by lia.
  zstep. brF_f BM. clear BM.
  zstep. zstep. zstep.
  apply evtF_done. reflexivity.
Qed.
