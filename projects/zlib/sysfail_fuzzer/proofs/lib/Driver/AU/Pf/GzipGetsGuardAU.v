(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsKNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Module ByteRead := GzRdOpsKNrLeafPfAU.
Local Notation frame_size := 144 (only parsing).
Definition returned (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (a2 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (b1 b3 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) b1 a2 b3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ (forall x : word, ~ (bv_unsigned sp - frame_size <= bv_unsigned x < bv_unsigned sp) -> m' x = m x)
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp) /\ wmono psegsAUS m m'.

Local Ltac restore_return frame stack spz address changed valid writable :=
  do 14 zstep; release_frame frame stack spz; zstep; apply evtF_done;
  unfold returned; do 3 eexists; split; [reflexivity|];
  rewrite <- address; split;
  [intros x away; apply (ByteRead.munch_frame_postA _ _ _ _ changed x); lia
  |exact (conj valid (conj stack writable))].

Section Gets.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  Lemma invalid_args :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (RNG : footprint) (lo : Z),
      (bv_unsigned a0 = 0 \/ bv_unsigned a1 = 0 \/ bv_signed a2 <= 0) ->
      mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) ->
      GzRdOpsNrLeafPfAU.nrl_geoA frame_size (bv_unsigned sp) lo -> GzRdOpsNrLeafPfAU.nrl_fpA RNG frame_size (bv_unsigned sp) ->
      evtF psegsAUS RNG
        (returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a2 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m RNG lo invalid MI ST GEO FP.
    pose proof (ByteRead.word_rangeA sp _ eq_refl) as SPR. pose proof (ByteRead.word_of_unsignedA sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz - frame_size, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold HIGHMEM_LO in SPL.
    zstep. carve_frame 144%nat ST. do 13 zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (bv_unsigned a0) 0) as [file_null|file_valid].
    { brF_t K0. restore_return FR ST spz Espz MU MI WM. }
    brF_f K0. clear K0. zstep. zstep.
    destruct (Z.eq_dec (bv_unsigned a1) 0) as [buf_null|buf_valid].
    { brF_t K1. restore_return FR ST spz Espz MU MI WM. }
    brF_f K1. clear K1. zstep. unfold bv_lts. change (bv_signed (Z_to_bv 64 0)) with 0.
    rewrite (proj2 (Z.ltb_ge 0 (bv_signed a2)) ltac:(lia)). cbn [negb].
    restore_return FR ST spz Espz MU MI WM.
  Qed.
  Lemma wrong_mode :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst)
           (RNG : footprint) (lo : Z),
      bv_unsigned a0 = p -> p <> 0 -> bv_unsigned a1 <> 0 -> 0 < bv_signed a2 ->
      gz_mode g <> GZ_READ ->
      GzStateAU.gzrepA gz_defrep gz_infrep m L p g ->
      mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) ->
      GzRdOpsNrLeafPfAU.nrl_geoA frame_size (bv_unsigned sp) lo -> GzRdOpsNrLeafPfAU.nrl_fpA RNG frame_size (bv_unsigned sp) ->
      (p + 248 <= bv_unsigned sp - frame_size \/ bv_unsigned sp <= p) ->
      shbase_ok psegsAUS m -> gz_fpA RNG p ->
      evtF psegsAUS RNG
        (returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a2 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m L p g RNG lo Ha P0 BUF LEN Hmd HR MI ST GEO FP APART (GOT & SHV) (FPB & FPS).
    pose proof (ByteRead.word_rangeA a0 p Ha) as PR. pose proof (ByteRead.word_of_unsignedA a0 p Ha) as A0. subst a0.
    pose proof (ByteRead.word_rangeA sp _ eq_refl) as SPR. pose proof (ByteRead.word_of_unsignedA sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz - frame_size, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    destruct (GzRdOpsNrLeafPfAU.gzrepA_mode_cellA gz_defrep gz_infrep m L p g HR) as (CM & MD & (AL & SZ & RV)).
    assert (MO : gz_mode g = GZ_WRITE) by (destruct MD as [E | E]; [contradiction | exact E]).
    rewrite MO in CM. unfold GZ_WRITE in CM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - frame_size).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold HIGHMEM_LO in SPL.
    zstep. carve_frame 144%nat ST. do 13 zstep.
    zstep. zstep. zstep. brF_f K0. clear K0.
    zstep. zstep. brF_f K1. clear K1.
    zstep. unfold bv_lts. change (bv_signed (Z_to_bv 64 0)) with 0.
    rewrite (proj2 (Z.ltb_lt 0 (bv_signed a2)) LEN). cbn [negb].
    zstep. replace (Z.land p 7) with 0 by
      (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact (eq_sym AL)).
    zstep. brF_f align. clear align. zstep.
    do 6 zstep. 
    replace (Z.shiftr (p + 24) 3) with (Z.shiftr p 3 + 3) by
      (rewrite <- (ByteRead.shr3_off p 3 0) by lia; reflexivity).
    replace (Z.shiftr p 3 + 3 + SHB) with (SV + 3) by (unfold id in ESV; lia).
    pose proof (u8ro_read psegsAUS _ _ _ 3 (Z_to_bv 8 0) (wa (SV + 3)) SZ
                  (ByteRead.zeros_nth 31 3 ltac:(lia)) ltac:(lia) eq_refl) as shadow_mode.
    zstep. zstep. if_false.
    zstep. rewrite sx32_small by lia. zstep. zstep. zstep. brF_t Bm. clear Bm.
    zstep. zstep. restore_return FR ST spz Espz MU MI WM.
  Qed.
End Gets.
