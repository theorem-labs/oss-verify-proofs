(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzBufferS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzBufferStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import GzBufferSU.
Open Scope Z_scope.

 
Lemma sx32_hiU : forall v, 2 ^ 31 <= v < 2 ^ 32 -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 (v - 2 ^ 32).
Proof.
  intros v H. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Ltac brtac := unfold GzStateS.gz_s32, GzStateS.gz_u32 in *; Z.div_mod_to_equations; lia.

Theorem gzbuffer_walkU : gzbuffer_stmtSU psegsUS AddrUS.f_gzbuffer.
Proof.
  unfold gzbuffer_stmtSU. intros Q p mode size sz m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19
    x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI SZR HP HAL KN KS.
   
  assert (RET : forall (y10 y11 y13 y14 : word), gzbuffer_ret p mode size sz = -1 -> y10 = Z_to_bv 64 (-1) ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 (Z_to_bv 64 p) y13 y14
                            x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (Z_to_bv 64 (addr! (AddrUS.f_gzbuffer + 0x50))) fc None m (seg_rom psegsUS))).
  { intros y10 y11 y13 y14 GR E10. subst y10. zstep.
    replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 (gzbuffer_ret p mode size sz)) by (rewrite GR; reflexivity).
    apply KN. unfold gzbuffer_stores. rewrite GR. reflexivity. }
   
  zstep. zstep. zstep.
  destruct HP as [-> | (P0 & P1 & IM & IS & CM & CS & (w & CW))].
  {  
    br_t Br. eapply RET; [ reflexivity | reflexivity ]. }
  br_f_by Br ltac:(brtac).
   
  destruct HAL as [HZ | (_ & HA)]; [lia|].
  zstep.
  assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HA).
  rewrite L7. zstep. br_f_by Bal ltac:(brtac).
   
  assert (J : forall (y13 y14 : word), ((mode =? GzStateS.GZ_WRITE) || (mode =? GzStateS.GZ_READ))%bool = true ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-1)) (sx32 (Z_to_bv 64 sz)) (Z_to_bv 64 p) y13 y14
                            x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (Z_to_bv 64 (addr! (AddrUS.f_gzbuffer + 0x30))) fc None m (seg_rom psegsUS))).
  { intros y13 y14 OK.
    destruct (Z.ltb_spec sz (2 ^ 31)) as [SL | SH].
    2: {  
      rewrite (sx32_hiU sz ltac:(lia)). zstep. br_t_by B4 ltac:(brtac).
      eapply RET; [| reflexivity].
      unfold gzbuffer_ret, GzBufferS.gzbuffer_rc. rewrite (proj2 (Z.eqb_neq p 0)) by lia. rewrite OK. cbn [negb].
      rewrite (proj2 (Z.leb_le (2 ^ 31) sz)) by lia. reflexivity. }
    rewrite (sx32_small sz ltac:(lia)). zstep. br_f_by B4 ltac:(brtac).
     
    zstep.
    destruct (Z.eqb_spec size 0) as [S0 | S1].
    2: {  
      destruct (Z.ltb_spec size (2 ^ 31)) as [SZL | SZH];
        [ rewrite (sx32_small size ltac:(unfold GzStateS.gz_u32 in IS; lia))
        | rewrite (sx32_hiU size ltac:(unfold GzStateS.gz_u32 in IS; lia)) ];
        zstep; br_t_by B5 ltac:(brtac);
        (eapply RET; [| reflexivity];
         unfold gzbuffer_ret, GzBufferS.gzbuffer_rc; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK; cbn [negb];
         rewrite (proj2 (Z.leb_gt (2 ^ 31) sz)) by lia; rewrite (proj2 (Z.eqb_neq size 0)) by exact S1; reflexivity). }
    subst size. rewrite (sx32_small 0 ltac:(lia)). zstep. br_f_by B5 ltac:(brtac).
     
    assert (ST : gzbuffer_stores p mode 0 sz = true).
    { unfold gzbuffer_stores, gzbuffer_ret, GzBufferS.gzbuffer_rc. rewrite (proj2 (Z.eqb_neq p 0)) by lia. rewrite OK.
      cbn [negb]. rewrite (proj2 (Z.leb_gt (2 ^ 31) sz)) by lia. reflexivity. }
    pose proof (munch_refl [(p + 44, p + 48)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. zstep.
    destruct (Z.ltb_spec 8 sz) as [G8 | L8].
    - br_t_by B6 ltac:(brtac).
      assert (EW : GzBufferS.gzbuffer_want sz = sz)
        by (unfold GzBufferS.gzbuffer_want; rewrite (proj2 (Z.ltb_lt 8 sz) G8); reflexivity).
      rewrite EW in KS.
      zstep. zstep. zstep.
      eapply KS; [exact ST | exact CW | exact MU | exact WM | exact MI].
    - br_f_by B6 ltac:(brtac).
      assert (EW : GzBufferS.gzbuffer_want sz = 8)
        by (unfold GzBufferS.gzbuffer_want; rewrite (proj2 (Z.ltb_ge 8 sz) L8); reflexivity).
      rewrite EW in KS.
      zstep. zstep. zstep. zstep.
      eapply KS; [exact ST | exact CW | exact MU | exact WM | exact MI]. }
   
  zstep. rewrite (sx32_small mode IM). zstep. zstep. zstep.
  destruct (Z.eqb_spec mode 31153) as [EW | EW].
  - br_t_by Br2 ltac:(brtac). apply J. unfold GzStateS.GZ_WRITE. rewrite EW. reflexivity.
  - br_f_by Br2 ltac:(brtac). zstep. zstep. zstep.
    destruct (Z.eqb_spec mode 7247) as [ER | ER].
    + br_f_by Br3 ltac:(brtac). apply J. unfold GzStateS.GZ_WRITE, GzStateS.GZ_READ. rewrite ER. reflexivity.
    +  
      br_t_by Br3 ltac:(brtac). eapply RET; [| reflexivity].
      unfold gzbuffer_ret, GzBufferS.gzbuffer_rc, GzStateS.GZ_WRITE, GzStateS.GZ_READ.
      rewrite (proj2 (Z.eqb_neq p 0)) by lia. rewrite (proj2 (Z.eqb_neq mode 31153)) by exact EW.
      rewrite (proj2 (Z.eqb_neq mode 7247)) by exact ER. reflexivity.
Qed.
