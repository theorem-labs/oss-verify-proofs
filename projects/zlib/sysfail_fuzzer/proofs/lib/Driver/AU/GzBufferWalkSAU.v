(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzBufferS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzBufferSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Local Lemma sx32_hiA : forall v, 2 ^ 31 <= v < 2 ^ 32 -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 (v - 2 ^ 32).
Proof.
  intros v H. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (Z.of_N 32) with 32. change (Z.of_N 64) with 64.
  Z.div_mod_to_equations. lia.
Qed.

Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma nshz_248 : forall p, 0 <= p -> p mod 8 = 0 -> nshz p 248 = 31%nat.
Proof.
  intros p H0 H8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((p + 248 - 1) / 8 - p / 8 + 1) with 31 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

 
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

 
Local Ltac brtac := unfold GzStateS.gz_s32, GzStateS.gz_u32, GzStateS.GZ_WRITE, GzStateS.GZ_READ in *; Z.div_mod_to_equations; lia.

 
Local Ltac gzb_refuse p mode size sz FR ST x2 KN MU WM MI GR :=
  zstep; release_frame FR ST (bv_unsigned x2); zstep; zstep;
  replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 (GzBufferStmtP.gzbuffer_ret p mode size sz)) by (rewrite GR; reflexivity);
  eapply KN; [unfold GzBufferStmtP.gzbuffer_stores; rewrite GR; reflexivity | exact MU | exact WM | exact MI | exact ST].

Section GzBufferWalkSAU.
  Context {rc : runConstT}.

  Theorem gzbuffer_walkAU : GzBufferSAU.gzbuffer_stmtSAU.
  Proof.
    unfold GzBufferSAU.gzbuffer_stmtSAU. intros RNG Q p mode size sz lo m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI ST LO LOA FSTK FIMG SZR PRE KN KS.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned x2 - 16, bv_unsigned x2)] m) as MU.
    pose proof (munch_refl [(p + 44, p + 48); (bv_unsigned x2 - 16, bv_unsigned x2)] m) as MUS.
    pose proof (wmono_refl psegsAUS m) as WM.
    destruct PRE as [P0|((P1 & P2 & IM & IS & CM & CS & (w & CW)) & (GOT & SHV) & (AL & SZ & RV) & (FP & FPS) & SEP)].
    -  
      subst p. clear MUS.
      assert (GR : GzBufferStmtP.gzbuffer_ret 0 mode size sz = -1) by reflexivity.
      zstep. carve_frame 16%nat ST. zstep. zstep. zstep. zstep. if_true.
      gzb_refuse 0 mode size sz FR ST x2 KN MU WM MI GR.
    - unfold A_SHGOT, A_SHVAR in GOT, SHV.
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned x2 - 16).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
       
      zstep. carve_frame 16%nat ST. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
       
      zstep. rewrite (land7_mod8 p ltac:(lia) AL). zstep. first [ if_false | brF_f Bal; clear Bal ].
       
      zstep. zstep. zstep.
       
      zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small mode ltac:(unfold GzStateS.gz_s32 in IM; lia)).
       
       
      lazymatch goal with
      | |- evtF ?segs ?RNG0 ?Q0 (MS ?R ?F0 _ ?fc0 ?rv ?mc ?ro) =>
          lazymatch eval pattern (sxb (Z_to_bv 8 0)) in R with
          | ?RF _ =>
              assert (J : forall y15 : word,
                        ((mode =? GzStateS.GZ_WRITE) || (mode =? GzStateS.GZ_READ))%bool = true ->
                        evtF segs RNG0 Q0
                          (MS (RF y15) F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzbuffer + 88))) fc0 rv mc ro))
          end
      end.
      { intros y15 OK. cbv beta.
         
        zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. if_false.
        destruct (Z.ltb_spec sz (2 ^ 31)) as [SL | SH].
        2: {  
          rewrite (sx32_hiA sz ltac:(lia)). zstep. brF_t_by B4 ltac:(brtac). clear B4.
          assert (GR : GzBufferStmtP.gzbuffer_ret p mode size sz = -1).
          { unfold GzBufferStmtP.gzbuffer_ret, GzBufferS.gzbuffer_rc. rewrite (proj2 (Z.eqb_neq p 0)) by lia.
            rewrite OK. cbn [negb]. rewrite (proj2 (Z.leb_le (2 ^ 31) sz)) by lia. reflexivity. }
          gzb_refuse p mode size sz FR ST x2 KN MU WM MI GR. }
        rewrite (sx32_small sz ltac:(lia)). zstep. brF_f_by B4 ltac:(brtac). clear B4.
         
        zstep.
        destruct (Z.eqb_spec size 0) as [S0 | S1].
        2: {  
          assert (GR : GzBufferStmtP.gzbuffer_ret p mode size sz = -1).
          { unfold GzBufferStmtP.gzbuffer_ret, GzBufferS.gzbuffer_rc. rewrite (proj2 (Z.eqb_neq p 0)) by lia.
            rewrite OK. cbn [negb]. rewrite (proj2 (Z.leb_gt (2 ^ 31) sz)) by lia.
            rewrite (proj2 (Z.eqb_neq size 0)) by exact S1. reflexivity. }
          destruct (Z.ltb_spec size (2 ^ 31)) as [SZL | SZH].
          { rewrite (sx32_small size ltac:(unfold GzStateS.gz_u32 in IS; lia)).
            zstep. brF_t_by B5 ltac:(brtac). clear B5.
            gzb_refuse p mode size sz FR ST x2 KN MU WM MI GR. }
          { rewrite (sx32_hiA size ltac:(unfold GzStateS.gz_u32 in IS; lia)).
            zstep. brF_t_by B5 ltac:(brtac). clear B5.
            gzb_refuse p mode size sz FR ST x2 KN MU WM MI GR. } }
        subst size. rewrite (sx32_small 0 ltac:(lia)). zstep. brF_f_by B5 ltac:(brtac). clear B5.
        assert (STO : GzBufferStmtP.gzbuffer_stores p mode 0 sz = true).
        { unfold GzBufferStmtP.gzbuffer_stores, GzBufferStmtP.gzbuffer_ret, GzBufferS.gzbuffer_rc.
          rewrite (proj2 (Z.eqb_neq p 0)) by lia. rewrite OK. cbn [negb].
          rewrite (proj2 (Z.leb_gt (2 ^ 31) sz)) by lia. reflexivity. }
         
        zstep. zstep. zstep.
        destruct (Z.ltb_spec 8 sz) as [G8 | L8].
        { brF_t_by B6 ltac:(brtac). clear B6.
          assert (EWA : GzBufferS.gzbuffer_want sz = sz)
            by (unfold GzBufferS.gzbuffer_want; rewrite (proj2 (Z.ltb_lt 8 sz) G8); reflexivity).
          rewrite EWA in KS.
           
          zstep. zstep. vsh p 44 SV ESV. shz_rd SZ 5. zstep. zstep. if_false.
           
          clear MU. zstep. zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
          eapply KS; [exact STO | eassumption | exact MUS | exact WM | exact MI | exact ST]. }
        { brF_f_by B6 ltac:(brtac). clear B6.
          assert (EWA : GzBufferS.gzbuffer_want sz = 8)
            by (unfold GzBufferS.gzbuffer_want; rewrite (proj2 (Z.ltb_ge 8 sz) L8); reflexivity).
          rewrite EWA in KS.
           
          zstep. zstep. zstep. vsh p 44 SV ESV. shz_rd SZ 5. zstep. zstep. if_false.
          clear MU. zstep. zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
          eapply KS; [exact STO | eassumption | exact MUS | exact WM | exact MI | exact ST]. }
      }
      cbv beta in J.
       
      zstep. zstep. zstep.
      destruct (Z.eqb_spec mode GzStateS.GZ_WRITE) as [EW | EW].
      + brF_t_by Br2 ltac:(brtac). clear Br2. apply J. first [ rewrite EW; reflexivity | reflexivity ].
      + brF_f_by Br2 ltac:(brtac). clear Br2.
         
        zstep. zstep. zstep.
        destruct (Z.eqb_spec mode GzStateS.GZ_READ) as [ER | ER].
        * brF_f_by Br3 ltac:(brtac). clear Br3. apply J. first [ rewrite ER; reflexivity | reflexivity ].
        *  
          brF_t_by Br3 ltac:(brtac). clear Br3.
          assert (GR : GzBufferStmtP.gzbuffer_ret p mode size sz = -1).
          { unfold GzBufferStmtP.gzbuffer_ret, GzBufferS.gzbuffer_rc. rewrite (proj2 (Z.eqb_neq p 0)) by lia.
            rewrite (proj2 (Z.eqb_neq mode GzStateS.GZ_WRITE)) by exact EW.
            rewrite (proj2 (Z.eqb_neq mode GzStateS.GZ_READ)) by exact ER. reflexivity. }
          gzb_refuse p mode size sz FR ST x2 KN MU WM MI GR.
  Qed.
End GzBufferWalkSAU.
