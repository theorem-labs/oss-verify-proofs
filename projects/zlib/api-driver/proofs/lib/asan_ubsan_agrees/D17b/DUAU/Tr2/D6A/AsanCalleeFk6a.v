(*                      (                  helper line;                          ): D17b/DUAU/Tr2/D6A/AsanCalleeFk6a.v, the AU port by the 11-15 Both route: the Both text D17b/Both/D6A/AsanCalleeFk6a.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: none. *)
(*            (shared C5               , rules                ):                                   ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* mmap-port (A-RT, ASan line,           ): the proofs of D6A/CalleeFk6a, from D6A/AsanCalleeF6a's evtF contracts
   over the kit's machine state. The kit run from MS (mkR (reg_get regs 1) ..) is carried to a footprint run from
   mkst regs by mstepsF_eqv0F (       's AUB21/RegsEqv0.mstepsF_eqv0, keeping the footprint: equivalent states make
   the same accesses), as D6A/AsanMemcpy6a does for msteps. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step Mem Frame Arr MState PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeI6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module AI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.
Module RE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21.RegsEqv0.
Module XF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Module MS6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanMemset6a.
Module CF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeF6a.

(* a footprint run from ms1 gives a footprint run from any ms2 equivalent to it *)
Lemma mstepsF_eqv0F : forall segs RNG ms1 ms1', XF.mstepsF segs RNG ms1 ms1' ->
  forall ms2, RE.ms_eqv0 ms1 ms2 -> exists ms2', XF.mstepsF segs RNG ms2 ms2' /\ RE.ms_eqv0 ms1' ms2'.
Proof.
  intros segs RNG ms1 ms1' H. induction H as [x0 | x x1 x2 [Hsvc (accs & Hst & HF)] _ IH]; intros y E.
  - exists y. split; [constructor | exact E].
  - pose proof (RE.step_accesses_eqv0 segs x y E) as K. rewrite Hst in K.
    destruct (RiscvSemantics.step_accesses segs y) as [[b baccs]| |] eqn:Hst'; cbn [RE.res_eqv0] in K; try contradiction.
    destruct K as [K KA]. cbn [access_value accessed_ranges] in K, KA.
    destruct (IH b K) as (y2 & R & E2).
    exists y2. split; [|exact E2].
    pose proof E as (_ & _ & _ & Hsvc' & _). rewrite Hsvc in Hsvc'.
    eapply XF.mstepsF_cons; [| exact R]. split; [symmetry; exact Hsvc'|].
    exists baccs. split; [exact Hst'|]. rewrite <- KA. exact HF.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : runConstT}.

Theorem asan_memcpy_run6aFk_ok : asan_memcpy_run6aFk.
Proof.
  intros RNG mem regs dst src n bs ra sp Hrd H0 Hdn Hs0 Hsn Hdisj MAPD SHZW RTC MI SPLO SPHI SZ0 MAPS SEPD SEPS Hra
    R1 R2 R10 R11 R12 RIMG RSTK RS RD RWIN.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp)
    by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; unfold HIGHMEM_LO, AM_STK in SPLO; lia).
  pose proof (CF.asan_memcpy_run6aF_ok RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@fp_regs fx) (@fp_csr fx) mem dst src n bs) as K.
  rewrite BSP in K.
  specialize (K Hrd H0 Hdn Hs0 Hsn Hdisj MAPD SHZW RTC MI SPLO SPHI SZ0 MAPS SEPD SEPS R10 R11 R12 RIMG RSTK RS RD RWIN).
  destruct K as (ms2 & RUN & Q).
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 A6A_ASAN_MEMCPY) mem
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs)) as E0.
  destruct (mstepsF_eqv0F _ _ _ _ RUN _ E0) as (ms2' & RUN' & E1).
  unfold asan_memcpyF_post in Q.
  destruct Q as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & AG & SZ0' & GROW & MI').
  rewrite BSP in AG, SZ0'.
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2' E1) as EQ.
  destruct E1 as (ER & _).
  rewrite MS6.am_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
  exists (ms_regs ms2'), m'.
  split.
  { replace (zw A6A_ASAN_MEMCPY) with (Z_to_bv 64 A6A_ASAN_MEMCPY) by reflexivity.
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs).
    change s6a_segs with AI.asegs. rewrite <- EQ. exact RUN'. }
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !MS6.am_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  split; [exact AG|].
  split; [exact SZ0'|].
  split; [exact GROW|].
  exact MI'.
Qed.

Theorem asan_memset_run6aFk_ok : asan_memset_run6aFk.
Proof.
  intros RNG mem regs dst c n ra sp H0 Hn Hdn Hc MAPD SHZW RTC MI SPLO SPHI SZ0 MAPS SEP Hra R1 R2 R10 R11 R12
    RIMG RSTK RD RWIN.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp)
    by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; unfold HIGHMEM_LO, AM_STK in SPLO; lia).
  pose proof (CF.asan_memset_run6aF_ok RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@fp_regs fx) (@fp_csr fx) mem dst c n) as K.
  rewrite BSP in K.
  specialize (K H0 Hn Hdn Hc MAPD SHZW RTC MI SPLO SPHI SZ0 MAPS SEP R10 R11 R12 RIMG RSTK RD RWIN).
  destruct K as (ms2 & RUN & Q).
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 A6A_ASAN_MEMSET) mem
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs)) as E0.
  destruct (mstepsF_eqv0F _ _ _ _ RUN _ E0) as (ms2' & RUN' & E1).
  unfold asan_memsetF_post in Q.
  destruct Q as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & FIL & AG & SZ0' & GROW & MI').
  rewrite BSP in AG, SZ0'.
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2' E1) as EQ.
  destruct E1 as (ER & _).
  rewrite MS6.am_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
  exists (ms_regs ms2'), m'.
  split.
  { replace (zw A6A_ASAN_MEMSET) with (Z_to_bv 64 A6A_ASAN_MEMSET) by reflexivity.
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs).
    change s6a_segs with AI.asegs. rewrite <- EQ. exact RUN'. }
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !MS6.am_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  split; [exact FIL|].
  split; [exact AG|].
  split; [exact SZ0'|].
  split; [exact GROW|].
  exact MI'.
Qed.

Theorem strlen_run6aFk_ok : strlen_run6aFk.
Proof.
  intros RNG mem regs s str slack ra sp Hrd NONUL PAD Hs0 Hs1 SHZ WIN RTC RRS MI SPLO SPHI SZ0 MAPS SEP Hra R1 R2 R10
    RIMG RSTK RS RW.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp)
    by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; unfold HIGHMEM_LO, AM_STK in SPLO; lia).
  pose proof (CF.strlen_run6aF_ok RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@fp_regs fx) (@fp_csr fx) mem s str slack) as K.
  rewrite BSP in K.
  specialize (K Hrd NONUL PAD Hs0 Hs1 SHZ WIN RTC RRS MI SPLO SPHI SZ0 MAPS SEP R10 RIMG RSTK RS RW).
  destruct K as (ms2 & RUN & Q).
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 A6A_STRLEN_TR) mem
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs)) as E0.
  destruct (mstepsF_eqv0F _ _ _ _ RUN _ E0) as (ms2' & RUN' & E1).
  unfold strlenF_post in Q.
  destruct Q as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & AG & SZ0' & GROW & MI').
  rewrite BSP in AG, SZ0'.
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2' E1) as EQ.
  destruct E1 as (ER & _).
  rewrite MS6.am_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
  exists (ms_regs ms2'), m'.
  split.
  { replace (zw A6A_STRLEN_TR) with (Z_to_bv 64 A6A_STRLEN_TR) by reflexivity.
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs).
    change s6a_segs with AI.asegs. rewrite <- EQ. exact RUN'. }
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !MS6.am_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  split; [exact AG|].
  split; [exact SZ0'|].
  split; [exact GROW|].
  exact MI'.
Qed.

End FXG.
