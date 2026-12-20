(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DecodeTable Require Spec.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Callee6ia. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Callee6iaF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require It6a_26.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Lemma sh_al : forall RNG P L, 0 <= P -> P mod 8 = 0 -> 0 < L -> L mod 8 = 0 ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P L)) -> rng RNG (P / 2 ^ 3 + 2147450880) (L / 8).
Proof using.
  intros RNG P L H0 H8 H1 H2 H. rewrite ShadowSym.shadow_of_div in H.
  assert (E : Z.of_nat (nshz P L) = L / 8).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.to_euclidean_division_equations; lia). Z.to_euclidean_division_equations; lia. }
  rewrite E in H. exact H.
Qed.

Theorem itable_run6aF_ok : forall AHEAPa CI,
  FrameHeapA.aheap_frame_a AHEAPa CI -> BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 2 -> fake_release_a AHEAPa ->
  CalleeFk6a.asan_memset_run6aFk -> itable_run6aF AHEAPa.
Proof using.
  intros AHEAPa CI HFH HSM HFR HMS. unfold itable_run6aF, DecodeTable.Spec.call.
  intros L RNG st LB M R ty S lo codes nx bits pb usp ra lens tbl work
         G10 G11 G12 G13 G14 G15 G2 G1 GRET Gpb GS0 GS1 GS16 GoS GmS Grod Gtp Gu0 Gu1 Gu16 GSu Gms Gheap Grt Gmi GzS Gzk Gwk
         GaS Gak Gtlb Gtle Gtdb Gtde Glb Gfk GSb GSf Gll Glt Glw Gcl Gct Gcw Gcn Gcp Gbl Gbt Gbw Glo0 Gloc Gc GL15 GtyC GtyD
         Gbits Gnx0 Groom FpI FpK FpU FsU FpS FsS FsT.
  cbv zeta.
  pose proof (@ATOP_range rc) as HAT. unfold ATOP_MIN in HAT.
  assert (HK : ITSTK_a = 4528) by (unfold ITSTK_a, ITFR_a, Callee6a.AM_STK; reflexivity).
  pose proof (sh_al RNG (usp - ITSTK_a) ITSTK_a ltac:(rewrite HK in *; lia)
                ltac:(rewrite HK in *; Z.to_euclidean_division_equations; lia) ltac:(rewrite HK; lia)
                ltac:(rewrite HK; reflexivity) FsU) as FpUs.
  pose proof (sh_al RNG S 7176 ltac:(lia) ltac:(Z.to_euclidean_division_equations; lia) ltac:(lia) ltac:(reflexivity) FsS)
    as FpSs.
  change (7176 / 8) with 897 in FpSs.    
  pose proof (sh_al RNG AddrAUS.d_inflate_table__lbase 352 ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(reflexivity) FsT) as FpT.
  change (352 / 8) with 44 in FpT.
  destruct (It6a_26.main3 AHEAPa CI HFH Gpb GS0 GS16 Gu0 Gu16 GSu Gak Glb Gfk GSb GSf Gms GmS GaS Gzk Gcl Gct Gcw Gcn Gcp
              Gll Glt Glw Gbl Gbt Gbw (conj Glo0 (conj Gloc Gc)) GL15 HMS G1 GRET G2 GtyC GtyD Gbits (conj Gnx0 Groom) Gwk HFR
              FpI FpK FpU FpUs FpS FpSs FpT
              G10 G11 G12 G13 G14 G15 GS1 Grod Gtp Gu1 Gheap Grt Gmi GzS Gtlb Gtle Gtdb Gtde HSM)
    as (R' & M' & Ms & HP).
  destruct HP as (Ret & Status & Sp & Regs & Lens & Codes & Work & Next & Bits &
                  CodeSize & WorkSize & CodeRange & WorkRange & Success & Growth & Same & Runtime).
  exists R', M'. split; [exact Ms|].
  split; [exact Ret|]. split; [exact Status|]. split; [exact Sp|]. split; [exact Regs|].
  split; [exact Lens|]. split; [exact Codes|]. split; [exact Work|].
  split; [exact Next|]. split; [exact Bits|]. split; [exact CodeSize|]. split; [exact WorkSize|].
  split; [exact CodeRange|]. split; [exact WorkRange|]. split; [exact Success|]. split; [exact Growth|].
  split; [apply DecodeTable.Spec.from_ranges; exact Same|exact Runtime].
Qed.

End FXG.
