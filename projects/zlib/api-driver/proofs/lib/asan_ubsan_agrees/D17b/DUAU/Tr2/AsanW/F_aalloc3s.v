(*                      (                       , helper of owner          ;                                   ):
   D17b/DUAU/Tr2/AsanW/F_aalloc3s.v =               of                           (TOOLS 2646537a; its output is byte-identical
   to r10's, r12's and r13's) of the DUA r2 text
   D17b/DUA/Tr2/AsanW/F_aalloc3s.v md5                                  (replay 0); names and statements kept; AU r2 pin 82286177.
   - REVIEW-GOTREL: each `AddrAU.sec_got_lo + off` cell read on the AU ELF (                ): sec_got_lo = the AU
     .got start, and the AU .got holds the same word at the same offset (+0x40 PageSizeCached, +0x48
     SecondaryAllocatorName, +0x50 .. +0x78 common_flags_dont_use, asan_flags_dont_use_directly,
     __asan_shadow_memory_dynamic_address, kMidMemBeg, kMidMemEnd, kHighMemEnd, +0x80 real_memset, +0xcb8 the value
     0x10): kept.
   - REVIEW-DEC (r12): every decimal the scan flags is a SIZE or COUNT that only lies inside the image range by its
     value (1048576, 131072, 65536; 65537 = the primary size-class limit + 1 in needed_size bounds;       = the
     secondary map size floor): kept, as in the placed DUA text. Symbol + offset only. THE ASan r2 HEADER FOLLOWS. *)
(*                               (                     ,           's W8-mallocS bundle,                           ; api r2 ASan):
   D17b/DUA/Tr2/AsanW/F_aalloc3s.v =           's               +              of the 11-15         D17b/AsanW/F_aalloc3s.v (replay 0),
   names and statements kept (relabelled). r2 fixes (tools in                              ):
   - data-address sums wrapped in addr! (               the steppers match cell addresses as literals);
   - image words relabel left unmapped named by symbol + offset (          +                       .got slots as AddrAU.sec_got_lo + offset, the r2 .got being the 11-15 .got moved as a block; TLS and .rodata words);
   - speed (      ): allocD_sec's Qed split: its proof from the K3 test on is the new lemma allocD_sec_tail over the context printed there (                    );
   Symbol plus offset only. *)
(* reloc14 9ebc297e856917f342f0c710100c9a6a *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import APrimFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_memsetZ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aunwind. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc_s. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_acache3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aclass2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc3g.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


(* [comment removed for export] *)
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read asegs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok asegs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write asegs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

Section CANSEC1. Context {rc : runConstT}.
(*             (speed,     ): the proof from the K3 test (after the memset call) on, as its own lemma over the context printed there (Qed split;
   literal addresses written back as symbol + offset;                     ). *)
Lemma allocD_sec_tail : forall
    (L : alayout)
    (RNG : footprint)
    (sp gp tp : word)
    (F : bvmap 5 word)
    (fc : bv 32)
    (m : amem)
    (n t AB UB lo b0 b1m id S : Z)
    (sj : list word)
    (uj : list byte)
    (j1 j2 : word)
    (fr0 : list byte)
    (raX ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0x s6x s9x t3 t4 t5 t6 : word)
    (CEIL : ATOP <= lo)
    (LO : lo <= bv_unsigned sp + -128 - 32)
    (TP : tp = Z_to_bv 64 ATP)
    (N : 1 <= n <= 2 ^ 29 - 2 ^ 16)
    (PRIM : is_primary n = false)
    (HUB : UB = AB + rz_size n)
    (ABLO : ablk AB (UB + n))
    (UBHI : UB + n <= ATOP)
    (AB16 : AB mod 16 = 0)
    (DJT : boxed (t + 4096 <= AB \/ UB + n <= t))
    (m1 m2 : amem)
    (FR : rw_cells asegs m2 (bv_unsigned sp + -128) [CB 8 fr0; C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 16); C8 s11v; C8 s10v; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra0])
    (LSJ : length sj = 46%nat)
    (TI : rw_cells asegs m2 (AddrAU.d__ZN6__asanL14tsd_key_initedE) [C1 (Z_to_bv 8 1)])
    (TK : rw_cells asegs m2 (AddrAU.d__ZN6__asanL7tsd_keyE) [C4 (Z_to_bv 64 0)])
    (T88 : rw_cells asegs m2 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 (AddrAU.d___pthread_tsd_main))])
    (TSD : rw_cells asegs m2 (AddrAU.d___pthread_tsd_main) [C8 (Z_to_bv 64 (al_ctx L))])
    (CX0 : 0 < al_ctx L)
    (CX1 : al_ctx L + 4096 <= ATOP)
    (T0 : 4096 <= t /\ (t + 4096 <= AddrAU.img_lo \/ AddrAU.img_hi <= t))
    (T1 : t + 4096 <= ATOP)
    (FLG : rw_cells asegs m2 (addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c)) [C4 (Z_to_bv 64 4096); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 190)])
    (GOT : rw_cells asegs m2 (addr! (AddrAU.sec_got_lo + 0x50)) [C8 (Z_to_bv 64 (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE)); C8 (Z_to_bv 64 (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE)); C8 (Z_to_bv 64 (AddrAU.d___asan_shadow_memory_dynamic_address)); C8 (Z_to_bv 64 (AddrAU.d__ZN6__asan10kMidMemBegE)); C8 (Z_to_bv 64 (AddrAU.d__ZN6__asan10kMidMemEndE)); C8 (Z_to_bv 64 (AddrAU.d__ZN6__asan11kHighMemEndE))])
    (GOT80 : rw_cells asegs m2 (addr! (AddrAU.sec_got_lo + 0x80)) [C8 (Z_to_bv 64 (AddrAU.d__ZN14__interception11real_memsetE))])
    (REAL : rw_cells asegs m2 (AddrAU.d__ZN14__interception11real_memcpyE) [C8 (Z_to_bv 64 (AddrAU.f_memcpy)); C8 (Z_to_bv 64 (AddrAU.f_memset))])
    (LS1 : rw_cells asegs m2 (addr! (AddrAU.sec_got_lo + 0xcb8)) [C8 (Z_to_bv 64 16)])
    (LS2 : rw_cells asegs m2 (addr! (AddrAU.d_builtin_tls + 0xd8)) [C4 (Z_to_bv 64 0)])
    (HK : rw_cells asegs m2 (AddrAU.d__ZN11__sanitizerL7MFHooksE) [C8 (Z_to_bv 64 0)])
    (B1M : 0 <= b1m < 256)
    (IDR : 0 < id < 2 ^ 31)
    (RIMG : rng_aimg RNG)
    (RSTK : rng RNG lo (bv_unsigned sp - lo))
    (RCTX : rng RNG (al_ctx L) 4096)
    (RT : rng RNG t 4096)
    (RU : rng RNG (UB - 16) (n + 16))
    (RAB : rng RNG AB 16)
    (AL1 : AddrAU.img_hi <= AB)
    (AL2 : 0 <= AB)
    (AL3 : UB + n <= ATOP)
    (AL4 : UB + n + 8 <= 2 ^ 47)
    (NB : 64512 < n)
    (RZ2 : rz_size n = 2048)
    (RSE : rounded_size n = (n + 7) / 8 * 8)
    (RSR : n <= rounded_size n <= n + 7)
    (RSM : rounded_size n mod 8 = 0)
    (NSE : needed_size n = rounded_size n + 4096)
    (MSE : sec_map_size n = (needed_size n + 4095) / 4096 * 4096 + 4096)
    (MSR : needed_size n + 4096 <= sec_map_size n <= needed_size n + 8191)
    (MSM : sec_map_size n mod 4096 = 0)
    (MSB : 73728 <= sec_map_size n <= 536821760)
    (SPR : 0 <= bv_unsigned sp < 2 ^ 64)
    (MU : munch [(bv_unsigned sp + -128 - 32, bv_unsigned sp + -128); (t + 2800, t + 3168); (UB - 16, UB + n); (AB, AB + 16)] m m2)
    (WM : wmono asegs m m2)
    (x : word)
    (ST : stk asegs m2 lo (bv_unsigned sp + -128))
    (K0 : 65537 <= needed_size n)
    (STATS : boxed (u64arr asegs m1 (t + 2800) (upd (upd (upd (upd sj (Z.to_nat 0) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 0) sj (Z_to_bv 64 0)) + 1))) (Z.to_nat 1) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 1) sj (Z_to_bv 64 0)) + n))) (Z.to_nat 2) (Z_to_bv 64 (needed_size n - n + bv_unsigned (nth (Z.to_nat 2) sj (Z_to_bv 64 0))))) (Z.to_nat 13) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 13) (upd (upd (upd sj (Z.to_nat 0) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 0) sj (Z_to_bv 64 0)) + 1))) (Z.to_nat 1) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 1) sj (Z_to_bv 64 0)) + n))) (Z.to_nat 2) (Z_to_bv 64 (needed_size n - n + bv_unsigned (nth (Z.to_nat 2) sj (Z_to_bv 64 0))))) (Z_to_bv 64 0)) + 1)))))
    (MUc : munch [(UB - 16, UB + n); (AB, AB + 16); (bv_unsigned sp + -128 - 32, bv_unsigned sp + -128)] m1 m2)
    (WMc : wmono asegs m1 m2)
    (fl : Z := n `min` 4096)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : word)
    (MI : mem_inv asegs m2)
    (UF : rw_cells asegs m2 UB [CB (Z.to_nat n) (repeat (Z_to_bv 8 190) (Z.to_nat fl) ++ skipn (Z.to_nat fl) uj)])
    (HDR : rw_cells asegs m2 (UB + -16) [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 (Z.lor (Z.land b1m 243) 0)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)])
    (LH : 16 < rz_size n -> rw_cells asegs m2 AB [C8 j1; C8 j2])
    (RZC : boxed (rz_size n = 16 \/ rz_size n = 32 \/ rz_size n = 64 \/ rz_size n = 128 \/ rz_size n = 256 \/ rz_size n = 512 \/ rz_size n = 1024 \/ rz_size n = 2048))
  , evtF asegs RNG (allocD_postG sp gp tp F fc n t AB UB lo b1m id ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v uj m) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x13) TEmpty) (Some x7) TEmpty) (Some x2) (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 (needed_size n))) TEmpty) (Some (Z_to_bv 64 2)) (TNode TEmpty (Some (Z_to_bv 64 1)) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x6e4)))) (TNode (TNode (TNode TEmpty (Some x9) TEmpty) (Some (Z_to_bv 64 n)) (TNode TEmpty (Some s9x) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some (Z_to_bv 64 (UB + -16))) TEmpty) (Some x5) (TNode TEmpty (Some x11) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x8) TEmpty) (Some s0x) (TNode TEmpty (Some (Z_to_bv 64 0)) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 UB)) TEmpty) (Some x4) (TNode TEmpty (Some x10) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -128))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AB)) TEmpty) (Some (Z_to_bv 64 (Z.lor (Z.land b1m 243) 0))) (TNode TEmpty (Some (Z_to_bv 64 t)) TEmpty)) (Some x1) (TNode (TNode TEmpty (Some s6x) TEmpty) (Some x6) (TNode TEmpty (Some x12) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x708))) fc None m2 (seg_rom asegs)).
Proof.
  intros L RNG sp gp tp F fc m n t AB UB lo b0 b1m id S sj uj j1 j2 fr0 raX ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0x s6x s9x t3 t4 t5 t6 CEIL LO TP N PRIM HUB ABLO UBHI AB16 DJT m1 m2 FR LSJ TI TK T88 TSD CX0 CX1 T0 T1 FLG GOT GOT80 REAL LS1 LS2 HK B1M IDR RIMG RSTK RCTX RT RU RAB AL1 AL2 AL3 AL4 NB RZ2 RSE RSR RSM NSE MSE MSR MSM MSB SPR MU WM x ST K0 STATS MUc WMc fl x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 MI UF HDR LH RZC.
  step. if_cases K3; zify_cond K3. { exfalso. clear -K3 RZ2 HUB; lia. }   (* [comment removed for export] *)
  - (* [comment removed for export] *)
    specialize (LH ltac:(rewrite RZ2; lia)).
    zstep. step. if_cases K4; zify_cond K4. { exfalso. clear -K4 RZ2 HUB; lia. }   (* [comment removed for export] *)
    step. step.                                                  (* [comment removed for export] *)
    step. step. step.                                            (* [comment removed for export] *)
    step. step. step. call_sp (run_malloc_hooks_spec RNG).
    all: try lazymatch goal with
         | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
         | |- stk _ _ _ _ => eassumption
         | |- mem_inv _ _ => assumption
         | |- rw_cells _ _ _ _ => exact HK
         | |- rng _ _ _ => solve_rng
         | |- _ => atop_facts; lia
         end.
    rename POST into ST.
    step. step. step. step. step. step. step. step. step. step. step. step. step. step. step. step.
    release_frame FR ST (bv_unsigned sp).
    carry STATS MUc WMc ltac:(with_box DJT lia).
    apply evtF_done. unfold allocD_post. do 16 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    split; [exact STATS|]. split; [rewrite !upd_length; exact LSJ|]. split; [exact UF|]. split; [exact HDR|].
    intros _. exact LH.
Qed.

Lemma allocD_sec : forall (L : alayout) RNG sp gp tp (F : bvmap 5 word) fc (m : amem)
    (n t AB UB lo b0 b1m id S : Z) (sj : list word) (uj : list byte) (j1 j2 : word)
    (fr0 : list byte) (raX ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0x s6x s9x t3 t4 t5 t6 : word),
  stk asegs m lo (bv_unsigned sp + -128) -> ATOP <= lo -> lo <= bv_unsigned sp + -128 - 32 ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  1 <= n <= AREQMAX -> is_primary n = false ->
  UB = AB + rz_size n -> ablk AB (UB + n) -> UB + n <= ATOP -> AB mod 16 = 0 ->
  (t + 4096 <= AB \/ UB + n <= t) ->
  (* [comment removed for export] *)
  rw_cells asegs m (bv_unsigned sp + -128)
     [CB 8 fr0; C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 16); C8 s11v; C8 s10v; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v;
      C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra0] ->
  (* [comment removed for export] *)
  u64arr asegs m (t + 2800) sj -> length sj = 46%nat ->
  rw_cells asegs m AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] -> rw_cells asegs m AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 (al_ctx L))] ->
  rw_cells asegs m (al_ctx L + 152) [C8 (Z_to_bv 64 t)] ->
  0 < al_ctx L -> al_ctx L + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  (* [comment removed for export] *)
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c)) [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)] ->
  rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0x50)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address);
                             C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)] ->
  rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0x80)) [C8 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE)] ->
  rw_cells asegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy); C8 (Z_to_bv 64 AddrAU.f_memset)] ->
  rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0xcb8)) [C8 (Z_to_bv 64 0x10)] -> rw_cells asegs m (addr! (AddrAU.d_builtin_tls + 0xd8)) [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m AddrAU.d__ZN11__sanitizerL7MFHooksE [C8 (Z_to_bv 64 0)] ->
  (* [comment removed for export] *)
  rw_cells asegs m UB [CB (Z.to_nat n) uj] ->
  rw_cells asegs m (UB + -16) [C1 (Z_to_bv 8 b0); C1 (Z_to_bv 8 b1m); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)] ->
  0 <= b1m < 256 -> 0 < id < 2^31 ->
  (16 < rz_size n -> rw_cells asegs m AB [C8 j1; C8 j2]) ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG t 4096 ->
  rng RNG (UB - 16) (n + 16) -> rng RNG AB 16 ->
  evtF asegs RNG (allocD_postG sp gp tp F fc n t AB UB lo b1m id ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v uj m)
    (MS (mkR raX (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
              s0x (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 AB) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 UB) (Z_to_bv 64 (UB + -16)) s6x
              (Z_to_bv 64 S) (Z_to_bv 64 0) s9x (Z_to_bv 64 t) (Z_to_bv 64 1)
              t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x54c)) fc None m (seg_rom asegs)).
Proof.
  intros until t6.
  intros ST CEIL LO MI TP N PRIM HUB ABLO UBHI AB16 DJT FR STATS LSJ TI TK T88 TSD CT CX0 CX1 T0 T1
         FLG GOT GOT80 REAL LS1 LS2 HK UJ HDR B1M IDR LH RIMG RSTK RCTX RT RU RAB. band_lin.   (* [comment removed for export] *)
  pose proof (ablk_lin _ _ ABLO) as (AL1 & AL2 & AL3 & AL4).   (* [comment removed for export] *)
  unfold AIMG_HI, ATP88, ATSD, AREQMAX in *.
  pose proof (sec_facts n ltac:(unfold AREQMAX; lia) PRIM) as (NB & RZ2 & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp + -128 - 32, bv_unsigned sp + -128); (t + 2800, t + 3168); (UB - 16, UB + n); (AB, AB + 16)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  (* [comment removed for export] *)
  box DJT. box LH.
  snapshot [(bv_unsigned sp + -128 - 32, bv_unsigned sp + -128); (t + 2800, t + 3168)]%Z MUs WMs.
  box UJ. box HDR.
  step. call_sp (thread_stats_spec RNG (al_ctx L) t lo).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- rw_cells _ _ (_ + 152) _ => exact CT
       | |- rw_cells _ _ _ _ => assumption
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- rng _ _ _ => solve_rng
       | |- _ => unfold AIMG_HI; lia
       end.
  rename POST into ST.
  aload STATS 2 (t + 2800 + 16).                                 (* [comment removed for export] *)
  aload STATS 0 (t + 2800 + 0).                                  (* [comment removed for export] *)
  aload STATS 1 (t + 2800 + 8).                                  (* [comment removed for export] *)
  zstep. zstep. step. zstep. zstep. zstep.                       (* [comment removed for export] *)
  astore STATS 0.                                                (* [comment removed for export] *)
  astore STATS 1.                                                (* [comment removed for export] *)
  astore STATS 2.                                                (* [comment removed for export] *)
  step. if_cases K0; zify_cond K0. { exfalso. lia. }             (* [comment removed for export] *)
  aload STATS 13 (t + 2800 + 104).                               (* [comment removed for export] *)
  zstep.                                                         (* [comment removed for export] *)
  astore STATS 13.                                               (* [comment removed for export] *)
  step. step. if_lit.                                            (* [comment removed for export] *)
  (* [comment removed for export] *)
  carry UJ MUs WMs ltac:(with_box DJT lia). carry HDR MUs WMs ltac:(with_box DJT lia).
  unbox LH.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (LH' : 16 < rz_size n -> rw_cells asegs mm AB [C8 j1; C8 j2]) end.
  { intros RZ. specialize (LH RZ). box LH. carry LH MUs WMs ltac:(with_box DJT lia). exact LH. }
  clear LH MUs WMs. box LH'. box STATS.
  snapshot [(UB - 16, UB + n); (AB, AB + 16); (bv_unsigned sp + -128 - 32, bv_unsigned sp + -128)]%Z MUc WMc.
  snapshot [(UB - 16, UB + n); (bv_unsigned sp + -128 - 32, bv_unsigned sp + -128)]%Z MUl WMl.
  (* [comment removed for export] *)
  step. step. lstep. step. if_lit.                               (* [comment removed for export] *)
  eapply evtF_cut; [eapply (fill_len_spec RNG); [lia | exact RIMG] |]. cbv beta. intros msF ->.   (* [comment removed for export] *)
  set (fl := Z.min n 4096) in *.
  destruct (cb_take _ _ n fl uj UJ ltac:(subst fl; lia)) as [UJ1 UJ2]. clear UJ.
  step. step. step. lstep. step.                                 (* [comment removed for export] *)
  step. call (memset_specZ RNG UB 0xbe fl (firstn (Z.to_nat fl) uj)).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ _ [CB _ _] => exact UJ1
       | |- rng _ _ _ => eapply rng_sub'; [exact RU|]; subst fl; lia
       | |- _ => subst fl; atop_facts; lia
       end.
  rename POST into UF1.
  (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (UF : rw_cells asegs mm UB [CB (Z.to_nat n) (repeat (Z_to_bv 8 0xbe) (Z.to_nat fl) ++ skipn (Z.to_nat fl) uj)]) end.
  { replace (Z.to_nat n) with (Z.to_nat fl + Z.to_nat (n - fl))%nat by (subst fl; lia).
    apply cb_app2; [exact UF1|]. rewrite Z2Nat.id by (subst fl; lia). exact UJ2. }
  clear UF1 UJ2.
  (* [comment removed for export] *)
  step. callp lsan_disabled_spec; [exact TP | exact LS1 | exact LS2 |].
  lstep. zstep. zstep. zstep. zstep. step.                       (* [comment removed for export] *)
  sstep. step. step.                                             (* [comment removed for export] *)
  (* [comment removed for export] *)
  unbox LH'.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (LH : 16 < rz_size n -> rw_cells asegs mm AB [C8 j1; C8 j2]) end.
  { intros RZ. specialize (LH' RZ). box LH'. carry LH' MUl WMl ltac:(lia). exact LH'. }
  clear LH' MUl WMl.
  pose proof (rz_size_cases n) as RZC. box RZC.
  exact (allocD_sec_tail L RNG sp gp tp F fc m n t AB UB lo b0 b1m id S sj uj j1 j2 fr0 raX ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0x s6x s9x t3 t4 t5 t6 CEIL LO TP N PRIM HUB ABLO UBHI AB16 DJT m1 m2 FR LSJ TI TK T88 TSD CX0 CX1 T0 T1 FLG GOT GOT80 REAL LS1 LS2 HK B1M IDR RIMG RSTK RCTX RT RU RAB AL1 AL2 AL3 AL4 NB RZ2 RSE RSR RSM NSE MSE MSR MSM MSB SPR MU WM x ST K0 STATS MUc WMc x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 MI UF HDR LH RZC).
Qed.
End CANSEC1.
(* [comment removed for export] *)
