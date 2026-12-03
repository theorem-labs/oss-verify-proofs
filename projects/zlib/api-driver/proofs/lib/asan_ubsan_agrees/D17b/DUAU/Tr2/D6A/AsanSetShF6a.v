(*                        (api r2         , ASAN+UBSAN pin         , lps         ),              D17b/DUAU/Tr2/D6A/AsanSetShF6a, ported
   from the 11-15 ASan+UBSan text D17b/Both/D6A/AsanSetShF6a.v (            unreplayed edition, md5                                 ) by                    
   module paths (                       path rule) and 1 image addresses relabelled to D17b/DUAU/AddrAU symbol +
   offset (the walked runtime functions are BYTECMP-equal to the 11-15 build). *)
(* reloc14 e88ec119672ffede5bfc0690ee0c88a1 *)
(* mmap-port (A-RT, ASan line,           ;           's ask        item 1): the proofs of D6A/CalleeSF6a's
   set_shadow_run6aF for __asan_set_shadow_00 / f5 / f8. Each is its six instructions (a2 := size, the .got slot and
   REAL(memset) loaded, a1 := v, jr) walked by the kit, then the u2h-s16 tree's musl memset walk AsanW/F_memset at the
   caller's footprint; the memory's growth comes from the footprint run itself (IK/MstepsGrows). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells Step Frame MState CellBridge PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeSF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module CBr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.
Module MG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.MstepsGrows.
Module RE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21.RegsEqv0.
Module MS6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanMemset6a.
Module FM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_memset.

Lemma shf_eqv0_self : forall ms, RE.ms_eqv0 ms ms.
Proof. intros ms. split; [apply RE.regs_eqv0_refl|]. repeat split. Qed.

Section CANSEC1. Context {rc : runConstT}.

(* REAL(memset) = musl's memset (AddrAU.f_memset), entered with a0 = dst, a1 = v, a2 = n: set_shadow's post *)
Lemma setsh_tail : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (dst n v : Z),
  0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 ->
  MemRel.mapped mem dst n -> Mem.mem_inv asegs mem ->
  a0 = Z_to_bv 64 dst -> bv_unsigned a2 = n -> bv_unsigned a1 = v ->
  rng RNG dst n ->
  evtF asegs RNG (set_shadowF_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem dst n v)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 AddrAU.f_memset) fc None mem (seg_rom asegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
    dst n v H0 Hn Hdn MAPD MI A0 BN BV RD.
  assert (BD : bv_unsigned a0 = dst) by (subst a0; apply MState.unsigned_lit; lia).
  destruct (MS6.am_rwc_of_mapped mem dst n MAPD H0 Hn ltac:(lia)) as (junk & DST).
  pose proof (FM.memset_spec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc mem junk ltac:(rewrite BD, BN; exact DST) MI ltac:(rewrite BD, BN; exact RD)) as K.
  destruct K as (ms2 & RUN & Q).
  (* the memory grows along the run (through        's register-form bridge, onto Part D's msteps) *)
  destruct (RE.mstepsF_eqv0 asegs RNG _ _ RUN _ (shf_eqv0_self _)) as (ms2' & R2 & E2).
  pose proof (MG.msteps_mem_grows _ _ _ R2) as GROW.
  destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
  exists ms2. split; [exact RUN|].
  unfold FM.memset_post in Q.
  destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & RW').
  cbn [ms_mem MS] in GROW.
  unfold set_shadowF_post. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [subst a0; reflexivity|].
  rewrite BD, BN in MUB, RW'. rewrite BV in RW'.
  split.
  { (* filled *)
    intros x Hx. destruct RW' as [[_ (_ & _ & BA)] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
    specialize (BA (Z.to_nat (bv_unsigned x - dst))). rewrite repeat_length in BA.
    specialize (BA ltac:(lia)). rewrite nth_error_repeat in BA by lia.
    replace (dst + Z.of_nat (Z.to_nat (bv_unsigned x - dst))) with (bv_unsigned x) in BA by lia.
    rewrite MState.Z_to_bv_bv_unsigned in BA.
    assert (Hm : m' x <> None) by (apply GROW, MAPD; exact Hx).
    unfold Mem.mrd in BA. destruct (m' x) as [b|]; [|contradiction]. rewrite BA. reflexivity. }
  split.
  { (* only the range changes *)
    intros x Hx. apply MUB. cbn [Frame.outside]. split; [exact Hx | exact I]. }
  split; [exact GROW|].
  exact MI'.
Qed.

Theorem set_shadow_00_run6aF : set_shadow_run6aF A6A_SETSH00 0.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
    dst n H0 Hn Hdn MAPD RTM MI A0 A1 RIMG RD.
  destruct RTM as (RM1 & RM2).
  pose proof (CBr.cell_ro_cells_C8 asegs mem _ _ RM1 ltac:(lia) ltac:(lia)) as GOT.
  pose proof (CBr.cell_ro_cells_C8 asegs mem _ _ RM2 ltac:(lia) ltac:(lia)) as REAL.
  change s6a_segs with asegs in *.
  assert (BN : bv_unsigned a1 = n) by (subst a1; apply MState.unsigned_lit; lia).
  do 6 zstep.
  eapply setsh_tail; eauto.
Qed.

Theorem set_shadow_f5_run6aF : set_shadow_run6aF A6A_SETSHF5 0xf5.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
    dst n H0 Hn Hdn MAPD RTM MI A0 A1 RIMG RD.
  destruct RTM as (RM1 & RM2).
  pose proof (CBr.cell_ro_cells_C8 asegs mem _ _ RM1 ltac:(lia) ltac:(lia)) as GOT.
  pose proof (CBr.cell_ro_cells_C8 asegs mem _ _ RM2 ltac:(lia) ltac:(lia)) as REAL.
  change s6a_segs with asegs in *.
  assert (BN : bv_unsigned a1 = n) by (subst a1; apply MState.unsigned_lit; lia).
  do 6 zstep.
  eapply setsh_tail; eauto.
Qed.

Theorem set_shadow_f8_run6aF : set_shadow_run6aF A6A_SETSHF8 0xf8.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
    dst n H0 Hn Hdn MAPD RTM MI A0 A1 RIMG RD.
  destruct RTM as (RM1 & RM2).
  pose proof (CBr.cell_ro_cells_C8 asegs mem _ _ RM1 ltac:(lia) ltac:(lia)) as GOT.
  pose proof (CBr.cell_ro_cells_C8 asegs mem _ _ RM2 ltac:(lia) ltac:(lia)) as REAL.
  change s6a_segs with asegs in *.
  assert (BN : bv_unsigned a1 = n) by (subst a1; apply MState.unsigned_lit; lia).
  do 6 zstep.
  eapply setsh_tail; eauto.
Qed.

End CANSEC1.
