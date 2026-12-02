(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 a278d3ddfa5fa5ac253ff0e3467dd8eb *)
(* b1 (                ), seat of             ,             Itab6aF on the both image (ASan + UBSan): b2's both
   contract Both/J6A/Callee6iaF.itable_run6aF from the both walk It6a_1 .. It6a_26. Two numbers differ from the ASan
   text: the stack window ITSTK_a (b2's both value, 256 + 16 + 160 + 4096) and the address of the first static table
   (lbase on the both image; the four tables span 352 bytes on both images). *)
(* I6AF (       ,           ,          ;        's fit word       ): ASan inflate_table's contract in the footprint
   form, J6A/Callee6iaF.itable_run6aF, proved for any heap predicate AHEAPa with the heap's frame rule
   (D6A/FrameHeapA.aheap_frame_a), from the footprint-form callees BtFrameFk6a.stack_malloc_run6aPFk 2 and
   CalleeFk6a.asan_memset_run6aFk, and fake_release_a. The walk is        's I6A/Itab6a (       ) replayed through
   E1/SymEx2F (I6AF/It6a_1 .. It6a_26, the composition It6a_26.main3). The statement gives each shadow fact in the
   layer's form (shadow_of / nshz); main3 takes them in the `P / 2 ^ 3 + SHB` form the walks place shadow bytes in,
   so they are converted here (sh_al). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6ia. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6iaF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require It6a_26.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** a shadow fact in the layer's form, at an 8-aligned object of 8-aligned length, in the walks' form *)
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
  intros AHEAPa CI HFH HSM HFR HMS. unfold itable_run6aF.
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
  change (7176 / 8) with 897 in FpSs.   (*                    the 1.4 state is 7176 bytes, 897 shadow bytes *)
  pose proof (sh_al RNG AddrAU.d_inflate_table__lbase 352 ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(reflexivity) FsT) as FpT.
  change (352 / 8) with 44 in FpT.
  destruct (It6a_26.main3 AHEAPa CI HFH Gpb GS0 GS16 Gu0 Gu16 GSu Gak Glb Gfk GSb GSf Gms GmS GaS Gzk Gcl Gct Gcw Gcn Gcp
              Gll Glt Glw Gbl Gbt Gbw (conj Glo0 (conj Gloc Gc)) GL15 HMS G1 GRET G2 GtyC GtyD Gbits (conj Gnx0 Groom) Gwk HFR
              FpI FpK FpU FpUs FpS FpSs FpT
              G10 G11 G12 G13 G14 G15 GS1 Grod Gtp Gu1 Gheap Grt Gmi GzS Gtlb Gtle Gtdb Gtde HSM)
    as (R' & M' & Ms & HP).
  exists R', M'. split; [exact Ms | exact HP].
Qed.

End FXG.
