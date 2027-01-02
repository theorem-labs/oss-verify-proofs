(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzCloseM GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafKeepAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCloseFullSAU GzCloseCalleeSAU ZliftSKitA GzFreeStepSAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCloseKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzCloseCallee2SAU GzWriteAtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzWrite_m GzWriteRun GzRunFacts GzCompRunPf GzWriteRunPf GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroModelL GzZeroLiftF GzOwnKeepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRclientLawsAU GzFpKeepSAU GzPostFoldAU.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Local Lemma land7_al8 : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a Ha H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.

Section WMachA.
  Context {rc : runConstT}.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

 


 
Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Local Ltac sv_setup p AL SZ FPS SV ESV :=
  let N31 := fresh "N31" in
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  set (SV := Z.shiftr p 3 + SHB) in *;
  assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV.

  Lemma gzw_m_outA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p oa : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB ->
    rw_cells psegsAUS m (p + 56) [C8 (Z_to_bv 64 oa)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x154)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 oa) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x138)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p oa Hp Hp2 HS1 COA MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7. zstep. zstep. if_false.
    zstep. zstep.
    apply K.
  Qed.
  Lemma gzw_m_inA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ia : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB ->
    rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 ia)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x170)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 ia) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x154)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p ia Hp Hp2 HS1 CIA MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
    zstep. zstep.
    apply K.
  Qed.
  Lemma gzw_m_pathA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p pa : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB ->
    rw_cells psegsAUS m (p + 32) [C8 (Z_to_bv 64 pa)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x19c)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 pa) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x180)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p pa Hp Hp2 HS1 CPA MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. zstep. vsh p 32 SV ESV. shz_rd SZ 4. zstep. zstep. if_false.
    zstep. zstep.
    apply K.
  Qed.
  Lemma gzw_m_closeA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p fd : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB -> - 2 ^ 31 <= fd < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 28) [C4 (Z_to_bv 64 fd)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x1b8)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 fd) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_tramp_sys_close) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x19c)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p fd Hp Hp2 HS1 Hfd CFD MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. zstep. vsh p 28 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
    zstep. rewrite (sx32_small fd) by lia || idtac. zstep.
    apply K.
  Qed.
   
  Lemma gzw_m_gerrA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x180)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x170)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p FIMG K.
     
    zstep. zstep. zstep. zstep.
    exact K.
  Qed.
   
  Lemma gzw_m_comp0A : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x94)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 p) (Z_to_bv 64 4) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x84)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p FIMG K.
     
    zstep. zstep. zstep. zstep.
    exact K.
  Qed.
   
  Lemma gzw_m_zretA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (r : Z),
    - 2 ^ 31 <= r < 2 ^ 31 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall a1' : word, r = -1 -> evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0xb4)) fc None m (seg_rom psegsAUS))) ->
    (forall a1' : word, r <> -1 -> evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x84)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x7c)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m r Hr FIMG KT KF.
     
    zstep. zstep.
    destruct (Z.eq_dec r (-1)) as [E | NE].
    - subst r. brF_t B0. clear B0. apply KT. reflexivity.
    - brF_f B0. clear B0. apply KF. exact NE.
  Qed.
   
  Lemma gzw_m_cret0A : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Z),
    - 2 ^ 31 <= c < 2 ^ 31 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall a1' : word, c = -1 -> evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0xe0)) fc None m (seg_rom psegsAUS))) ->
    (forall a1' : word, c <> -1 -> evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x9c)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x94)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m c Hc FIMG KT KF.
     
    zstep. zstep.
    destruct (Z.eq_dec c (-1)) as [E | NE].
    - subst c. brF_t B0. clear B0. apply KT. reflexivity.
    - brF_f B0. clear B0. apply KF. exact NE.
  Qed.
  

  Lemma gzw_m_cret1A : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Z),
    - 2 ^ 31 <= c < 2 ^ 31 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall a1' : word, c = -1 -> evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0xe0)) fc None m (seg_rom psegsAUS))) ->
    (forall a1' : word, c <> -1 -> evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x9c)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0xd8)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m c Hc FIMG KT KF.
     
    zstep. zstep.
    destruct (Z.eq_dec c (-1)) as [E | NE].
    - subst c. brF_f B0. clear B0. apply KT. reflexivity.
    - brF_t B0. clear B0. apply KF. exact NE.
  Qed.
   
  Lemma gzw_m_zerrA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB -> - 2 ^ 31 <= err < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 err)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0xd8)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 p) (Z_to_bv 64 4) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 err) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0xb4)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p err Hp Hp2 HS1 He C120 MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small err) by lia || idtac. zstep. zstep. zstep.
    exact K.
  Qed.
  

  Lemma gzw_m_cerrA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB -> - 2 ^ 31 <= err < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 err)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (p + 40)) a1' a2 a3 a4 a5 a6 a7 (Z_to_bv 64 err)
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x10c)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0xe0)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p err Hp Hp2 HS1 He C120 MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
    zstep. rewrite (sx32_small err) by lia || idtac.
     
    zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. if_false.
    apply K.
  Qed.
  

  Lemma gzw_m_sz94A : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (p + 40)) a1' a2 a3 a4 a5 a6 a7 s2
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x10c)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x9c)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p Hp Hp2 HS1 MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. brF_t B0. clear B0.
    apply K.
  Qed.
  

  Lemma gzw_m_retA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp s0 s1 s2 : word)
      (rac t0 t1 t2 s0c s1c a0 a1 a2 a3 a4 a5 a6 a7 s2c s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    rw_cells psegsAUS m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegsAUS m lo (bv_unsigned sp + -32) ->
    lo + 32 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (stk psegsAUS m lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 s1c a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR rac (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0c s1c a0 a1 a2 a3 a4 a5 a6 a7
               s2c s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x1cc)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp s0 s1 s2 rac t0 t1 t2 s0c s1c a0 a1 a2 a3 a4 a5 a6 a7 s2c s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 F fc m lo FR ST LO LOA SPHI FSTK FIMG K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by lia; lia).
     
    zstep.
     
    zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
    apply K. exact ST.
  Qed.
  

  Lemma gzw_m_sizeA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sz dr : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB -> 0 <= sz < 2 ^ 32 -> (dr = 0 \/ dr = 1) ->
    rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 sz)] -> rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 dr)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a0' a1' : word, sz = 0 -> evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x170)) fc None m (seg_rom psegsAUS))) ->
    (forall a0' a1' : word, sz <> 0 -> dr <> 0 -> evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x154)) fc None m (seg_rom psegsAUS))) ->
    (forall a1' : word, sz <> 0 -> dr = 0 -> evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x138)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (p + 136))
               a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_deflateEnd) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (p + 40)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x10c)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p sz dr Hp Hp2 HS1 Hsz Hdr CSZ CDR MI FIMG (AL & SZ & RV) (FP & FPS) K0 K1 K2.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    zstep.
     
    assert (SXV : exists v, sx32 (Z_to_bv 64 sz) = Z_to_bv 64 v /\ (sz = 0 -> v = 0) /\ (sz <> 0 -> 0 < v < 2 ^ 64)).
    { destruct (Z_lt_dec sz (2 ^ 31)).
      - exists sz. split; [apply sx32_small; lia | lia].
      - exists (sz - 2 ^ 32 + 2 ^ 64). split; [| lia].
        rewrite GzCloseKitP.sx32_big by lia. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
        change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite <- (Z.mod_add (sz - 2 ^ 32) 1 (2 ^ 64)) by lia. f_equal; lia. }
    destruct SXV as (v & SXE & SX0 & SXN). rewrite SXE.
     
    zstep.
    destruct (Z.eq_dec sz 0) as [Z0 | NZ].
    - subst sz. rewrite (SX0 eq_refl) in *. brF_t B0. clear B0. apply K0. reflexivity.
    - pose proof (SXN NZ) as VR. brF_f B0. clear B0.
       
      zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8. zstep. zstep. if_false.
      zstep. rewrite (sx32_small dr) by lia || idtac.
       
      zstep.
      destruct Hdr as [D0 | D1].
      + subst dr. brF_f B0. clear B0.
         
        zstep. zstep.
        apply K2; lia.
      + subst dr. brF_t B0. clear B0. apply K1; lia.
  Qed.
  

  Lemma gzw_m_entryA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p sk : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> 0 <= sk < 2 ^ 64 ->
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 GZ_WRITE)] -> rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 sk)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) ->
    (forall (m1 : mem) (a0' a1' a2' : word),
       munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
       stk psegsAUS m1 lo (bv_unsigned sp - 32) ->
       rw_cells psegsAUS m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
       (sk <> 0 ->
        evtF psegsAUS RNG Q
          (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x7c)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                   (Z_to_bv 64 p) (Z_to_bv 64 SHB) (Z_to_bv 64 p) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                   s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 AddrAUS.f_gz_zero) fc None m1 (seg_rom psegsAUS)))
       /\ (sk = 0 ->
           evtF psegsAUS RNG Q
             (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 SHB) a0' a1'
                      a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x84)) fc None m1 (seg_rom psegsAUS)))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclose_w) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m lo p sk Ha0 Hp Hp2 Hsk CMD CSK MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 32).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    unfold GZ_WRITE in CMD.
     
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
     
    zstep. rewrite (land7_al8 p ltac:(lia) AL). zstep. brF_f Bal. clear Bal.
     
    zstep. zstep. zstep. zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. rewrite sx32_small by lia. zstep. zstep. zstep. brF_f B0. clear B0.
     
    zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false.
    zstep. zstep.
    unfold id in ESV. subst SV.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in ST by lia.
    destruct (Z.eq_dec sk 0) as [Z0 | NZ].
    - subst sk. brF_t B0. clear B0.
      edestruct K as [_ K0]; [exact MU | exact WM | exact MI | | exact FR |].
      + replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in ST by lia. exact ST.
      + exact (K0 eq_refl).
    - assert (VR : 0 < sk < 2 ^ 64) by lia. brF_f B0. clear B0.
       
      zstep. zstep.
      replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in ST by lia.
      exact (proj1 (K _ (Z_to_bv 64 0) _ _ MU WM MI ST FR) NZ).
  Qed.
  

  Lemma res_wordW : forall r ret1, (r = 0 \/ r = -1) ->
    Z_to_bv 64 (Z.lor (bv_swrap 32 (Z.b2z (r mod 18446744073709551616 <? 18446744073709551615) + -1)
                         mod 18446744073709551616) (ret1 mod 18446744073709551616))
    = Z_to_bv 64 (if r =? -1 then -1 else ret1).
  Proof.
    intros r ret1 [-> | ->].
    - change (bv_swrap 32 (Z.b2z (0 mod 18446744073709551616 <? 18446744073709551615) + -1) mod 18446744073709551616)
        with 0.
      rewrite Z.lor_0_l. cbn [Z.eqb]. exact (Z_to_bv_mod64 ret1).
    - change (bv_swrap 32 (Z.b2z ((-1) mod 18446744073709551616 <? 18446744073709551615) + -1) mod 18446744073709551616)
        with 18446744073709551615.
      assert (E : Z.lor 18446744073709551615 (ret1 mod 18446744073709551616) = 18446744073709551615).
      { change 18446744073709551615 with (Z.ones 64). apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec.
        destruct (Z.lt_ge_cases n 64) as [L|L].
        - rewrite Z.ones_spec_low by lia. reflexivity.
        - rewrite Z.ones_spec_high by lia. change 18446744073709551616 with (2 ^ 64).
          rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
      rewrite E. cbn [Z.eqb Pos.eqb]. rewrite <- (Z_to_bv_mod64 (-1)). reflexivity.
  Qed.

   
  Lemma gzw_m_selfA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r ret1 : Z),
    (r = 0 \/ r = -1) -> - 2 ^ 31 <= ret1 < 2 ^ 31 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall s1' : word, s1' = Z_to_bv 64 (if r =? -1 then -1 else ret1) ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x1cc)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1'
                  (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 ret1)
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_w + 0x1b8)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p r ret1 Hr Hret FIMG K.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply K. exact (res_wordW r ret1 Hr).
  Qed.
End WMachA.

 

 
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).
Definition gzw_res (r ret1 : Z) : Z := if r =? -1 then -1 else ret1.
Definition gzw_k7 (g : gzst) (r ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk (gz_self g)) (fun _ => ZIface.sret (gzw_res r ret1)).
Definition gzw_k5 (g : gzst) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_close hk (gz_fd g)) (fun r => gzw_k7 g r ret1 hk).
Definition gzw_k4 (g : gzst) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk (gz_path_blk g)) (fun _ => gzw_k5 g ret1 hk).
Definition gzw_k3 (g : gzst) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => gzw_k4 g ret1 hk).

Section RunsW.
  Variables (t sc : Z) (cf : list Z) (sy : SysState.sysS) (e : Z) (l : list ZHooksD.zev).
  Variables (g : gzst) (ret1 r e' : Z) (sy' : SysState.sysS).
  Hypothesis SC : SysState.sys_close sy e (gz_fd g) = (r, e', sy').
  Lemma runw_k7 : forall r0, gzw_k7 g r0 ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
        (gzw_res r0 ret1, ZHooksS.mkGS t sc cf sy e ([ZHooksD.ZF (gz_self g)] ++ l)).
  Proof using. intros r0. reflexivity. Qed.
  Lemma runw_k5 : gzw_k5 g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
        (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e' ([ZHooksD.ZF (gz_self g)] ++ l)).
  Proof using SC. unfold gzw_k5, gzw_k7. cbn -[SysState.sys_close]. unfold ZHooksS.sys_step. rewrite SC. reflexivity. Qed.
  Lemma runw_k4 : gzw_k4 g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
        (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e' ([ZHooksD.ZF (gz_self g); ZHooksD.ZF (gz_path_blk g)] ++ l)).
  Proof using SC. unfold gzw_k4, gzw_k5, gzw_k7. cbn -[SysState.sys_close]. unfold ZHooksS.sys_step. rewrite SC. reflexivity. Qed.
End RunsW.

 
Lemma gzw_bmap_lookupA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) (k : ablk3),
  LibBlkMapA.bmapA bl LBL b = Some k -> ZHooksD.blk_lookup b bl <> None.
Proof.
  induction bl as [| [b' e] bl IH]; intros [| k0 LBL] b k H; cbn in H; try discriminate H.
  cbn [ZHooksD.blk_lookup]. destruct (b' =? b)%N; [discriminate | exact (IH _ _ _ H)].
Qed.



Lemma gzw_sys_close_eA : forall (s : SysState.sysS) (e fd r e' : Z) (s' : SysState.sysS),
  SysState.sys_close s e fd = (r, e', s') ->
  SysState.sys_close s (bv_unsigned (Z_to_bv 64 e)) fd
  = (r, (if r =? 0 then bv_unsigned (Z_to_bv 64 e) else e'), s')
  /\ Z_to_bv 64 (if r =? 0 then bv_unsigned (Z_to_bv 64 e) else e') = Z_to_bv 64 e'.
Proof.
  intros s e fd r e' s' H. unfold SysState.sys_close in *.
  destruct (SysState.tick s SysState.K_CLOSE) as [en s1].
  destruct (SysState.desc_of s1 fd) as [dd |].
  - destruct (SysState.entry_class SysState.K_CLOSE en =? 1); cbv beta iota zeta in H; injection H as <- <- <-.
    + split; reflexivity.
    + split; [reflexivity|]. replace (0 =? 0) with true by reflexivity. apply Z_to_bv_bv_unsigned.
  - cbv beta iota zeta in H. injection H as <- <- <-. split; reflexivity.
Qed.

Definition gzw_k2 (g : gzst) (bi : N) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk bi) (fun _ => gzw_k3 g ret1 hk).
Definition gzw_k1 (g : gzst) (bo bi : N) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk bo) (fun _ => gzw_k2 g bi ret1 hk).
Definition gzw_prog (g : gzst) (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (bo bi : N) (ret1 : Z)
  : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (GzCloseM.gzc_strm_end hk (GzDef z ds)) (fun _ => gzw_k1 g bo bi ret1 hk).
Definition gzw_sizeblk (g : gzst) (hk : GH) : ZIface.SM ZHooksS.zgS unit :=
  if gz_size g =? 0 then ZIface.sret tt
  else ZIface.sbind (if gz_direct g =? 0
                     then ZIface.sbind (GzCloseM.gzc_strm_end hk (gz_strm g)) (fun _ => GzCloseM.gzc_free_buf hk (gz_out g))
                     else ZIface.sret tt)
                    (fun _ => GzCloseM.gzc_free_buf hk (gz_in g)).
Definition gzw_tail_m (g : gzst) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (gzw_sizeblk g hk) (fun _ => gzw_k3 g ret1 hk).

 
Lemma run_dendW : forall t sc cf sy e l z ds, Deflate.deflateStateCheck ds = false ->
  GzCloseM.gzc_strm_end HK0 (GzDef z ds) (ZHooksS.mkGS t sc cf sy e l)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
      (tt, ZHooksS.mkGS t sc cf sy e (map ZHooksD.ZF (gz_def_blks ds) ++ l)).
Proof.
  intros t sc cf sy e l z ds ISC. unfold GzCloseM.gzc_strm_end, Deflate.deflateEnd_m, Deflate.deflateEnd_core,
    Deflate.try_free, gz_def_blks, gz_oblk. rewrite ISC.
  destruct (DeflateState.ds_window_blk ds), (DeflateState.ds_prev_blk ds), (DeflateState.ds_head_blk ds),
    (DeflateState.ds_pending_buf_blk ds); reflexivity.
Qed.

Section RunsW2.
  Variables (t sc : Z) (cf : list Z) (sy : SysState.sysS) (e : Z) (l : list ZHooksD.zev).
  Variables (g : gzst) (ret1 r e' : Z) (sy' : SysState.sysS).
  Hypothesis SC : SysState.sys_close sy e (gz_fd g) = (r, e', sy').
  Lemma runw_k3 : gzw_k3 g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
        (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e'
                           ((ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseKitP.msglog g) ++ l)).
  Proof using SC.
    unfold gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzErrorS.gz_msg_free_h, GzCloseKitP.msglog.
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
  Lemma runw_k2 : forall bi, gzw_k2 g bi ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
        (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e'
                           ((ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseKitP.msglog g
                             ++ [ZHooksD.ZF bi]) ++ l)).
  Proof using SC.
    intros bi. unfold gzw_k2, gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzErrorS.gz_msg_free_h, GzCloseKitP.msglog.
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
  Lemma runw_k1 : forall bo bi, gzw_k1 g bo bi ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
        (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e'
                           ((ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseKitP.msglog g
                             ++ [ZHooksD.ZF bi; ZHooksD.ZF bo]) ++ l)).
  Proof using SC.
    intros bo bi. unfold gzw_k1, gzw_k2, gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzErrorS.gz_msg_free_h, GzCloseKitP.msglog.
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
   
  Lemma runw_prog_eq : forall z ds bi si bo so, gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
    Deflate.deflateStateCheck ds = false -> gz_in g = Some (bi, si) -> gz_out g = Some (bo, so) ->
    gzw_tail_m g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l) = gzw_prog g z ds bo bi ret1 HK0 (ZHooksS.mkGS t sc cf sy e l).
  Proof using SC.
    intros z ds bi si bo so SZ D0 EST ISC EIN EOUT.
    unfold gzw_tail_m, gzw_sizeblk, gzw_prog, GzCloseM.gzc_free_buf.
    rewrite EST, EIN, EOUT. replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact SZ).
    rewrite D0. cbn [Z.eqb].
    unfold ZIface.sbind. cbv beta.
    rewrite !(run_dendW t sc cf sy e l z ds ISC).
    cbn -[gzw_k3]. reflexivity.
  Qed.
  Lemma runw_prog_d1 : forall bi si, gz_size g <> 0 -> gz_direct g <> 0 -> gz_in g = Some (bi, si) ->
    gzw_tail_m g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l) = gzw_k2 g bi ret1 HK0 (ZHooksS.mkGS t sc cf sy e l).
  Proof using SC.
    intros bi si SZ D1 EIN.
    unfold gzw_tail_m, gzw_sizeblk, gzw_k2, gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzCloseM.gzc_free_buf, GzErrorS.gz_msg_free_h.
    rewrite EIN. replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact SZ).
    replace (gz_direct g =? 0) with false by (symmetry; apply Z.eqb_neq; exact D1).
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
  Lemma runw_prog0 : gz_size g = 0 ->
    gzw_tail_m g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l) = gzw_k3 g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l).
  Proof using SC.
    intros SZ. unfold gzw_tail_m, gzw_sizeblk, gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzErrorS.gz_msg_free_h.
    rewrite SZ. cbn [Z.eqb].
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
End RunsW2.
 
Lemma gzw_rfieldsA : forall dr ir (m : mem) (L : N -> option ablk3) p g, GzLeafStateAU.gzrepA dr ir m L p g ->
  exists pa ma ia oa : Z,
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
    /\ rw_cells psegsAUS m (p + 28) [C4 (Z_to_bv 64 (gz_fd g))]
    /\ rw_cells psegsAUS m (p + 32) [C8 (Z_to_bv 64 pa)]
    /\ rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
    /\ rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 ia)]
    /\ rw_cells psegsAUS m (p + 56) [C8 (Z_to_bv 64 oa)]
    /\ rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
    /\ rw_cells psegsAUS m (p + 128) [C8 (Z_to_bv 64 ma)]
    /\ GzLeafStateAU.gzrestA dr ir m L p g pa ma ia oa
    /\ GzStateBlkA.blk_isA L (gz_self g) p 248 /\ gz_ranges g /\ GzStateBlkA.gz_apartA L g p
    /\ (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
    /\ gz_blkA m p.
Proof.
  intros dr ir m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP & GB).
  exists pa, ma, ia, oa.
  unfold GzStateP.gz_cells in CL.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m p
           [GzStateP.c4 (gz_have g); CB 4 pad1;
            GzStateP.c8 (if GzStateP.gz_next_live g then oa + gz_next g else nx); GzStateP.c8 (gz_pos g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 24)
           [GzStateP.c4 (gz_mode g); GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g)] _)) in CL.
  destruct CL as [C24 CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 24 + Z.of_nat (4 + (4 + (8 + (4 + 0))))) with (p + 44) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 44) [GzStateP.c4 (gz_want g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 44 + Z.of_nat (4 + 0)) with (p + 48) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 48) [GzStateP.c8 ia; GzStateP.c8 oa] _)) in CL.
  destruct CL as [C48 CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 48 + Z.of_nat (8 + (8 + 0))) with (p + 64) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 64)
           [GzStateP.c4 (gz_direct g); GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw); GzStateP.c4 (gz_again g);
            GzStateP.c8 (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef); GzStateP.c4 (gz_past g);
            GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn); GzStateP.c8 (gz_skip g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 64 + Z.of_nat (4 + (4 + (4 + (4 + (8 + (4 + (4 + (4 + (4 + (4 + (4 + (8 + 0)))))))))))))
    with (p + 120) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 120) [GzStateP.c4 (gz_err g)] _)) in CL.
  destruct CL as [C120 CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 120 + Z.of_nat (4 + 0)) with (p + 124) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 124) [CB 4 pad2] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 124 + Z.of_nat (4 + 0)) with (p + 128) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 128) [GzStateP.c8 ma] _)) in CL.
  destruct CL as [C128 _].
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 24) [GzStateP.c4 (gz_mode g)]
                  [GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g)])) in C24.
  destruct C24 as [CMD C24]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in C24.
  replace (p + 24 + Z.of_nat (4 + 0)) with (p + 28) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 28) [GzStateP.c4 (gz_fd g)]
                  [GzStateP.c8 pa; GzStateP.c4 (gz_size g)])) in C24.
  destruct C24 as [CFD C24]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in C24.
  replace (p + 28 + Z.of_nat (4 + 0)) with (p + 32) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 32) [GzStateP.c8 pa] [GzStateP.c4 (gz_size g)])) in C24.
  destruct C24 as [CPA C24]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in C24.
  replace (p + 32 + Z.of_nat (8 + 0)) with (p + 40) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 48) [GzStateP.c8 ia] [GzStateP.c8 oa])) in C48.
  destruct C48 as [CIA C48]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in C48.
  replace (p + 48 + Z.of_nat (8 + 0)) with (p + 56) in C48 by lia.
  exact (conj CMD (conj CFD (conj CPA (conj C24 (conj CIA (conj C48 (conj C120 (conj C128
           (conj RS (conj BS (conj RG (conj AP (conj BF GB))))))))))))).
Qed.



Lemma gzw_wfieldsA : forall dr ir (m : mem) (L : N -> option ablk3) p g, GzLeafStateAU.gzrepA dr ir m L p g ->
  rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]
  /\ rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 (gz_skip g))].
Proof.
  intros dr ir m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP & GB).
  unfold GzStateP.gz_cells in CL.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m p
           [GzStateP.c4 (gz_have g); CB 4 pad1;
            GzStateP.c8 (if GzStateP.gz_next_live g then oa + gz_next g else nx); GzStateP.c8 (gz_pos g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 24)
           [GzStateP.c4 (gz_mode g); GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 24 + Z.of_nat (4 + (4 + (8 + (4 + 0))))) with (p + 44) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 44) [GzStateP.c4 (gz_want g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 44 + Z.of_nat (4 + 0)) with (p + 48) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 48) [GzStateP.c8 ia; GzStateP.c8 oa] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 48 + Z.of_nat (8 + (8 + 0))) with (p + 64) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 64)
           [GzStateP.c4 (gz_direct g); GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw); GzStateP.c4 (gz_again g);
            GzStateP.c8 (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef); GzStateP.c4 (gz_past g);
            GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn); GzStateP.c8 (gz_skip g)] _)) in CL.
  destruct CL as [C64 _].
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 64) [GzStateP.c4 (gz_direct g)]
           [GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw); GzStateP.c4 (gz_again g);
            GzStateP.c8 (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef); GzStateP.c4 (gz_past g);
            GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn); GzStateP.c8 (gz_skip g)])) in C64.
  destruct C64 as [CDI C64]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CDI, C64.
  replace (p + 64 + Z.of_nat (4 + 0)) with (p + 68) in C64 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 68)
           [GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw); GzStateP.c4 (gz_again g);
            GzStateP.c8 (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef); GzStateP.c4 (gz_past g);
            GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn)]
           [GzStateP.c8 (gz_skip g)])) in C64.
  destruct C64 as [_ CSK]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CSK.
  replace (p + 68 + Z.of_nat (4 + (4 + (4 + (8 + (4 + (4 + (4 + (4 + (4 + (4 + 0))))))))))) with (p + 112) in CSK
    by lia.
  exact (conj CDI CSK).
Qed.
 
Lemma nodup_app_neqW : forall (l1 l2 : list N) (x y : N), stdpp.base.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  induction l1 as [| a l1 IH]; intros l2 x y ND H1 H2 E; [destruct H1|].
  cbn [app] in ND. pose proof (GzCloseKitP.nodup_cons_notin _ _ ND) as NA.
  destruct H1 as [Ha | H1].
  - apply NA. apply in_or_app. right. rewrite Ha, E. exact H2.
  - inversion ND as [| a' l' Ha' ND']. exact (IH l2 x y ND' H1 H2 E).
Qed.

Lemma nodup_app_rW : forall (l1 l2 : list N), stdpp.base.NoDup (l1 ++ l2) -> stdpp.base.NoDup l2.
Proof.
  induction l1 as [| a l1 IH]; intros l2 ND; [exact ND|].
  cbn [app] in ND. inversion ND as [| a' l' Ha' ND']. exact (IH l2 ND').
Qed.
 
 
 
 
Lemma tail_run_allA : forall g2 ret1 t sc cf sy e r e' sy',
  SysState.sys_close sy e (gz_fd g2) = (r, e', sy') -> GzWriteRun.gz_wokw g2 ->
  exists lg, forall l, gzw_tail_m g2 ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
                       = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
                           (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e' (lg ++ l)).
Proof.
  intros g2 ret1 t sc cf sy e r e' sy' SC [WK WX].
  pose proof WK as (_ & _ & _ & HD & _ & _ & _ & _ & _ & H1).
  pose proof WX as (_ & XB & _).
  destruct (Z.eq_dec (gz_size g2) 0) as [SZ|SZ].
  - exists (ZHooksD.ZF (gz_self g2) :: ZHooksD.ZF (gz_path_blk g2) :: GzCloseKitP.msglog g2). intros l.
    rewrite (runw_prog0 t sc cf sy e l g2 ret1 r e' sy' SC SZ). exact (runw_k3 t sc cf sy e l g2 ret1 r e' sy' SC).
  - destruct (H1 SZ) as (_ & (bi & bs & EIN & _) & _ & _ & HD0).
    destruct HD as [D0|D1].
    + destruct (HD0 D0) as (bo & os & z & ds & q & EOUT & _ & _ & EST & _).
      assert (ISC : Deflate.deflateStateCheck ds = false) by exact (proj1 (XB z ds EST)).
      exists ((ZHooksD.ZF (gz_self g2) :: ZHooksD.ZF (gz_path_blk g2) :: GzCloseKitP.msglog g2
                ++ [ZHooksD.ZF bi; ZHooksD.ZF bo]) ++ map ZHooksD.ZF (gz_def_blks ds)). intros l.
      rewrite (runw_prog_eq t sc cf sy e l g2 ret1 r e' sy' SC z ds bi bs bo os SZ D0 EST ISC EIN EOUT).
      unfold gzw_prog, ZIface.sbind. rewrite (run_dendW t sc cf sy e l z ds ISC).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind].
      rewrite (runw_k1 t sc cf sy e (map ZHooksD.ZF (gz_def_blks ds) ++ l) g2 ret1 r e' sy' SC bo bi).
      rewrite <- app_assoc. reflexivity.
    + exists (ZHooksD.ZF (gz_self g2) :: ZHooksD.ZF (gz_path_blk g2) :: GzCloseKitP.msglog g2 ++ [ZHooksD.ZF bi]).
      intros l. assert (DN : gz_direct g2 <> 0) by lia.
      rewrite (runw_prog_d1 t sc cf sy e l g2 ret1 r e' sy' SC bi bs SZ DN EIN).
      exact (runw_k2 t sc cf sy e l g2 ret1 r e' sy' SC bi).
Qed.

 
Lemma granted_geA : forall es t gr own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own gr es -> In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
Proof.
  induction es as [|e es IH]; intros t gr own b Ht Hb EV Hin; [cbn in Hin; contradiction|].
  destruct e as [b' n'|i|b']; cbn [GzRunS.gz_granted GzRunS.gz_events_ok GzRunS.gz_ntick] in Hb, EV, Hin.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [Eb EV]. rewrite E1 in EV. destruct Hin as [Hin|Hin].
    + subst b b'. rewrite Z2N.id by lia. lia.
    + pose proof (IH (t + Z.of_nat 1) (b' :: gr) own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [_ EV]. rewrite E1 in EV. pose proof (IH (t + Z.of_nat 1) gr own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - destruct EV as [_ EV]. exact (IH t gr own b Ht ltac:(lia) EV Hin).
Qed.

 
Lemma kept_freshA : forall es t own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own [] es -> In b (GzRunS.gz_kept own es) -> In b own \/ t <= Z.of_N b.
Proof.
  intros es t own b Ht Hb EV Hin.
  destruct (GzRunFacts.gz_kept_incl es own b Hin) as [H|H]; [left; exact H|].
  right. exact (granted_geA es t [] own b Ht Hb EV H).
Qed.

 
Definition mw_tailA (c : Z) (g2 : gzst) (ret0 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => gzw_tail_m g2 (if c =? -1 then gz_err g2 else ret0) hk.
Definition mw_ckA (ret0 : Z) (x : Z * gzst * list Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => let '(c, g2, _) := x in mw_tailA c g2 ret0 hk.
Definition mw_zkA (rz : Z * gzst) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (GzCloseM.gzc_comp hk (snd rz) 4)
              (fun rc2 => let '(c, g2) := rc2 in mw_tailA c g2 (if fst rz =? -1 then gz_err (snd rz) else 0) hk).
#[local] Notation compxA g := (fun hk : GH => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] 4).
#[local] Notation zeromA g := (fun hk : GH => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).

 
Lemma mw_skip0_eqA : forall g gh x gh', gz_skip g = 0 ->
  compxA g HK0 gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (x, gh') ->
  GzCloseM.gzclose_w_m HK0 g gh = mw_ckA 0 x HK0 gh'.
Proof.
  intros g gh [[c g2] e] gh' SK E. cbv beta in E. unfold GzCloseM.gzclose_w_m. rewrite SK. cbn [Z.eqb].
  unfold GzCloseM.gzc_comp, GzWrite_m.gz_comp_m, ZIface.sbind, ZIface.sret.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd].
  rewrite E. reflexivity.
Qed.
Lemma mw_skip0_formA : forall g gh x gh',
  compxA g HK0 gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (x, gh') ->
  ZIface.sbind (compxA g HK0) (fun a => mw_ckA 0 a HK0) gh = mw_ckA 0 x HK0 gh'.
Proof. intros g gh x gh' E. cbv beta in E |- *. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

 
Lemma mw_skip1_eqA : forall g gh rz gh', gz_skip g <> 0 ->
  zeromA g HK0 gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (rz, gh') ->
  GzCloseM.gzclose_w_m HK0 g gh = mw_zkA rz HK0 gh'.
Proof.
  intros g gh [r g1] gh' SK E. cbv beta in E. unfold GzCloseM.gzclose_w_m.
  replace (gz_skip g =? 0) with false by (symmetry; apply Z.eqb_neq; exact SK).
  unfold GzCloseM.gzc_zero, ZIface.sbind, ZIface.sret.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd].
  rewrite E. reflexivity.
Qed.
Lemma mw_skip1_formA : forall g gh rz gh',
  zeromA g HK0 gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (rz, gh') ->
  ZIface.sbind (zeromA g HK0) (fun a => mw_zkA a HK0) gh = mw_zkA rz HK0 gh'.
Proof. intros g gh rz gh' E. cbv beta in E |- *. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

 
Lemma mw_zk_eqA : forall rz gh x gh',
  compxA (snd rz) HK0 gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (x, gh') ->
  mw_zkA rz HK0 gh = mw_ckA (if fst rz =? -1 then gz_err (snd rz) else 0) x HK0 gh'.
Proof.
  intros [r g1] gh [[c g2] e] gh' E. cbv beta in E. cbn [fst snd] in E.
  unfold mw_zkA, GzCloseM.gzc_comp, GzWrite_m.gz_comp_m, ZIface.sbind, ZIface.sret.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd]. rewrite E. reflexivity.
Qed.
Lemma mw_ck_formA : forall g1 ret0 gh x gh',
  compxA g1 HK0 gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (x, gh') ->
  ZIface.sbind (compxA g1 HK0) (fun a => mw_ckA ret0 a HK0) gh = mw_ckA ret0 x HK0 gh'.
Proof. intros g1 ret0 gh x gh' E. cbv beta in E |- *. unfold ZIface.sbind. rewrite E. reflexivity. Qed.
 

 


Lemma comp_x_full_rA : forall g flush, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0
    (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) (gz_blks g)
    (fun r kept => GzWriteRun.wrel g (fst (fst r), snd (fst r)) kept /\ (fst (fst r) = 0 \/ fst (fst r) = -1)).
Proof.
  intros g flush WW FL. destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  2: { apply (GzRunFacts.gz_runL_of_runLd GzCompRunPf.ntk 8 8);
         [intros r; pose proof (GzCompRunPf.ntk_le1 r); lia|].
       eapply GzCompRunPf.runLd_weaken_rel with (j := 1);
         [lia | | apply GzCompRunPf.comp_x_nz; [exact WW | exact FL | exact NZ | apply Permutation.Permutation_refl]].
       intros r kept (W & P & C & _ & D). split; [lia|]. split.
       - unfold GzWriteRun.wrel. cbn [snd]. split; [exact W|].
         split; [exact P | split; [exact (proj1 C) | exact (GzCompRunPf.cr_s32 _ _ C)]].
       - destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D]. }
  assert (E : (gz_size g =? 0) = true) by (apply Z.eqb_eq; exact SZ).
  unfold GzWrite_m.gz_comp_x. rewrite E. cbv beta iota.
  apply (GzRunFacts.gz_runL_weaken (7 + 1) (7 + 1) 8 8 _ _ _ _ _ ltac:(lia) ltac:(lia) (fun a kept H => H)).
  eapply (GzRunFacts.gz_runL_bind 7 7 1 1);
    [lia | apply GzCompRunPf.init_runL6; [exact WW | exact SZ] |].
  intros [r0 g1] kept (WR & RS & SK & PS & HV). unfold GzWriteRun.wrel in WR. cbn [fst snd] in WR, RS, SK, PS, HV.
  destruct WR as (W1 & P1 & S1 & E1).
  destruct RS as [(R0 & SZ1)|(R0 & NZ1)]; subst r0.
  - cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota.
    apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [| right; reflexivity].
    unfold GzWriteRun.wrel. cbn [fst snd]. split; [exact W1|].
    split; [exact P1 | split; [exact S1 | exact E1]].
  - apply (GzRunFacts.gz_runL_of_runLd GzCompRunPf.ntk 1 1); [exact GzCompRunPf.ntk_le1|].
    eapply GzCompRunPf.runLd_weaken_rel;
      [apply Z.le_refl | | exact (GzCompRunPf.comp_k_runLd g1 flush kept W1 FL P1)].
    intros r k' (W & P & C & _ & D). split; [lia|]. split.
    + unfold GzWriteRun.wrel. cbn [snd]. split; [exact W|]. split; [exact P|].
      split; [rewrite (proj1 C); exact S1 | intros H; exact (GzCompRunPf.cr_s32 _ _ C (E1 H))].
    + destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D].
Qed.



Lemma comp_run_atA : forall g (d : DSA), GzWriteRun.gz_wokw g ->
  SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d)) ->
  exists x gh' es,
    GzWrite_m.gz_comp_x HK0 (GzErrorS.gz_error_h HK0) StrError.strerror_m g [] 4 (ZHooksS.gs0 d)
      = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (x, gh')
    /\ ZHooksS.gs_log gh' = rev es
    /\ ZHooksS.gs_sched32 gh' = DState.d_sched32 d /\ ZHooksS.gs_cfg gh' = DState.d_cfg d
    /\ GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es
    /\ ZHooksS.gs_tick gh' = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
    /\ Z.of_nat (GzRunS.gz_ntick es) <= (if gz_size g =? 0 then 8 else 1)
    /\ SysState.sys_wf (ZHooksS.gs_sys gh')
    /\ GzWriteRun.wrel g (fst (fst x), snd (fst x)) (GzRunS.gz_kept (gz_blks g) es)
    /\ (fst (fst x) = 0 \/ fst (fst x) = -1).
Proof.
  intros g d WW SW. destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  - destruct (comp_x_full_rA g 4 WW ltac:(lia) (ZHooksS.gs0 d) SW)
      as (x & gh' & es & E & L & S & C & EV & T & N & _ & _ & SW' & R & RR).
    cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L, S, C, EV, T.
    rewrite app_nil_r in L. rewrite SZ. cbn [Z.eqb].
    exists x, gh', es. repeat (split; [assumption|]). exact RR.
  - destruct (GzCompRunPf.comp_x_nz g 4 (gz_blks g) WW ltac:(lia) NZ (Permutation.Permutation_refl _) (ZHooksS.gs0 d) SW)
      as (x & gh' & es & E & L & S & C & EV & T & N & _ & _ & SW' & (W & P & Cr & _ & D)).
    cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L, S, C, EV, T.
    rewrite app_nil_r in L. replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ).
    exists x, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
    split; [exact T|]. split; [pose proof (GzCompRunPf.ntk_le1 x); lia|]. split; [exact SW'|]. split.
    + unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P | split; [exact (proj1 Cr) | exact (GzCompRunPf.cr_s32 _ _ Cr)]].
    + destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D].
Qed.



Lemma zero_fine_rA : forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
  GzRunFacts.gz_runLd (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
    (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g)
    (fun r kept => GzWriteRun.wrel g r kept /\ (fst r = 0 \/ fst r = -1)).
Proof.
  intros g WW SKP. unfold GzWrite_m.gz_zero_m.
  destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  - assert (E : (gz_size g =? 0) = true) by (apply Z.eqb_eq; exact SZ). rewrite E. cbv beta iota.
    eapply (GzCompRunPf.runLd_bind_add (fun _ => 7) 7 (fun a b => (if gz_size (snd b) =? 0 then 7 else 8) - 7) 1);
      [lia | intros; cbv beta; lia
      | apply GzRunFacts.gz_runLd_of_runL; apply GzCompRunPf.init_runL6; [exact WW | exact SZ] |].
    intros [r0 g1] kept (WR & RS & SK1 & PS1 & HV1). unfold GzWriteRun.wrel in WR. cbn [fst snd] in WR, RS, SK1, PS1, HV1.
    destruct WR as (W1 & P1 & S1 & ES1).
    destruct RS as [(R0 & SZ1)|(R0 & NZ1)]; subst r0.
    + cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota.
      apply GzCompRunPf.runLd_ret; [cbn [snd]; rewrite SZ1, Z.eqb_refl; lia | lia |].
      split; [| right; reflexivity]. unfold GzWriteRun.wrel. cbn [snd]. split; [exact W1|].
      split; [exact P1 | split; [exact S1 | exact ES1]].
    + cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply GzCompRunPf.runLd_weaken_rel with (j := 1);
        [lia | | apply GzCompRunPf.zero_rest; [exact W1 | exact NZ1 | exact P1]].
      intros r k' (W & P' & S & Z & ER & BN & D). cbv beta. split.
      * rewrite Z. destruct (gz_size g1 =? 0) eqn:E1; [apply Z.eqb_eq in E1; contradiction|].
        pose proof (GzCompRunPf.ntz_le1 r); lia.
      * split.
        -- unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P'|].
           split; [rewrite S; exact S1 | intros H; exact (ER (ES1 H))].
        -- destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D].
  - assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ). rewrite E. cbv beta iota.
    eapply (GzCompRunPf.runLd_bind_add (fun _ => 0) 0 (fun a b => if gz_size (snd b) =? 0 then 7 else 8) 8);
      [lia | intros; cbv beta; lia
      | apply GzCompRunPf.runLd_ret with (R := fun a kept => a = (0, g) /\ kept = gz_blks g);
        [lia | lia | split; reflexivity] |].
    intros a kept (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    eapply GzCompRunPf.runLd_weaken_rel with (j := 1);
      [lia | | apply GzCompRunPf.zero_rest; [exact WW | exact NZ | apply Permutation.Permutation_refl]].
    intros r k' (W & P' & S & Z & ER & BN & D). cbv beta. split.
    + pose proof (GzCompRunPf.ntz_le1 r). destruct (gz_size (snd r) =? 0); lia.
    + split.
      * unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P' | split; [exact S | exact ER]].
      * destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D].
Qed.

 
 
 

Lemma bmapA_lookup_eqA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (x : N) (k : ablk3),
  LibBlkMapA.lbl_relA bl LBL -> LibBlkMapA.bmapA bl LBL x = Some k ->
  exists e, ZHooksD.blk_lookup x bl = Some e /\ fst e = fst (fst k).
Proof.
  intros bl LBL x k R H. exists (fst (fst k), LibBlkMapA.ab3_size k).
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapKeepA.bmapA_lookup bl LBL x k R H) | reflexivity].
Qed.

Lemma lookup_bmapW : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (x : N) (e : aptrA * Z),
  LibBlkMapA.lbl_relA bl LBL -> ZHooksD.blk_lookup x bl = Some e ->
  exists k, LibBlkMapA.bmapA bl LBL x = Some k /\ fst (fst k) = fst e.
Proof.
  intros bl LBL x e R H.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapKeepA.lookup_bmapA bl LBL x e R H) as (k & B & P & _).
  exists k. exact (conj B P).
Qed.

 
Lemma bmapA_keepA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (x : N) (e : aptrA * Z) (k : ablk3),
  LibBlkMapA.lbl_relA bl LBL -> List.NoDup (map (fun k0 : ablk3 => fst (fst k0)) LBL) ->
  ZHooksD.blk_lookup x bl = Some e -> fst e = fst (fst k) -> In k LBL ->
  LibBlkMapA.bmapA bl LBL x = Some k.
Proof.
  induction bl as [| [b' [p n]] bl IH]; intros [| k0 LBL] x e k R ND H E I;
    cbn [ZHooksD.blk_lookup LibBlkMapA.bmapA LibBlkMapA.lbl_relA] in R, H |- *; try discriminate H; try contradiction.
  destruct R as (Rp & Rn & R). cbn [map] in ND. apply List.NoDup_cons_iff in ND as [NI ND'].
  destruct (b' =? x)%N.
  - injection H as <-. cbn [fst] in E.
    destruct I as [<- | I]; [reflexivity |].
    exfalso. apply NI. rewrite Rp, E. exact (in_map (fun k2 : ablk3 => fst (fst k2)) LBL k I).
  - destruct I as [<- | I].
    + exfalso. destruct (lookup_bmapW bl LBL x e R H) as (k1 & B1 & P1). apply NI.
      rewrite <- E, <- P1. exact (in_map (fun k2 : ablk3 => fst (fst k2)) LBL k1 (LibBlkMapA.bmapA_In _ _ _ _ B1)).
    + exact (IH LBL x e k R ND' H E I).
Qed.

 
Definition gz_ownkeepA (own : list N) (d d' : DSA) : Prop :=
  forall x e, ~ In x own -> ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d') = Some e.


Lemma gzw_posboundAU : forall dr ir (m : mem) (L : N -> option ablk3) p g, GzLeafStateAU.gzrepA dr ir m L p g ->
  gz_pos g + gz_skip g + gz_have g <= GZ_OFF_MAX.
Proof.
  intros dr ir m L p g H.
  destruct (gzw_rfieldsA dr ir m L p g H) as (pa & ma & ia & oa & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG & _).
  unfold gz_ranges, gz_posbound in RG. tauto.
Qed.
