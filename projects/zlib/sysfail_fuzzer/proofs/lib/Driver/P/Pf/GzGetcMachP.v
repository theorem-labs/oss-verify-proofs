(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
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

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PS := DPSImg.psegsS.

 
Lemma gzgetc_frame_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> gz_mode g = GZ_READ -> (gz_again g = 0 \/ gz_again g = 1) ->
  rw_cells PS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk PS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo -> mem_inv PS m ->
  (forall (m1 : mem) (j : list byte) (a1' : word),
     munch [(q - 32, q)] m m1 -> wmono PS m m1 -> mem_inv PS m1 -> stk PS m1 lo (q - 32) ->
     rw_cells PS m1 (q - 32) [CB 16 j; C8 s0; C8 ra] ->
     rw_cells PS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (Z_to_bv 64 (if gz_again g =? 0 then AddrPS.f_gzgetc + 96 else AddrPS.f_gzgetc + 76)) fc None m1
           (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                    s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (AddrPS.f_gzgetc + 56)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Ha0 Hmode Hag Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  pose proof (rdk_word_range a0 p Ha0) as PR. pose proof (rdk_word_of_unsigned a0 p Ha0) as A0. subst a0.
  pose proof (munch_refl [(q - 32, q)] m) as MU. pose proof (wmono_refl PS m) as WM.
  zstep. carve_frame 32%nat ST. zstep. zstep.
  destruct Hag as [Ag|Ag]; rewrite Ag in Hc.
  - replace (gz_again g =? 0) with true in HP by (rewrite Ag; reflexivity).
    zstep. zstep. rdk_brc.
    replace (q + -32) with (q - 32) in * by lia.
    apply evt_done. eapply HP; try eassumption.
    unfold gz_cells, c4, c8. rewrite Hmode, Ag. unfold GZ_READ. exact Hc.
  - replace (gz_again g =? 0) with false in HP by (rewrite Ag; reflexivity).
    zstep. zstep. rdk_brc.
    replace (q + -32) with (q - 32) in * by lia.
    apply evt_done. eapply HP; try eassumption.
    unfold gz_cells, c4, c8. rewrite Hmode, Ag. unfold GZ_READ. exact Hc.
Qed.



Lemma gzgetc_fast60_machine : forall (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (bt : byte) (j : list byte) (s0f raf : word) (P : machine_state -> Prop),
  0 <= p -> gz_mode g = GZ_READ -> 0 < gz_have g < 2^31 ->
  rw_cells PS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_next_live g = true ->
  rw_cells PS m (oa + gz_next g) [C1 bt] -> 0 <= oa + gz_next g ->
  (oa + gz_next g + 1 <= p \/ p + 248 <= oa + gz_next g) ->
  rw_cells PS m (q - 32) [CB 16 j; C8 s0f; C8 raf] ->
  stk PS m lo (q - 32) -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo -> oa + gz_next g + 1 <= lo ->
  mem_inv PS m ->
  (forall (m' : mem) (a1' a2' a3' a4' : word),
     munch [(q - 32, q); (p, p + 24)] m m' -> wmono PS m m' -> mem_inv PS m' ->
     stk PS m' lo q ->
     rw_cells PS m' p [C4 (Z_to_bv 64 (bv_swrap 32 (gz_have g) + -1))] ->
     rw_cells PS m' (p + 4) [CB 4 pad1; C8 (Z_to_bv 64 (oa + gz_next g + 1))] ->
     rw_cells PS m' (p + 16) [C8 (Z_to_bv 64 (gz_pos g + 1))] ->
     rw_cells PS m' (p + 24) (skipn 4 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) ->
     rw_cells PS m' (oa + gz_next g) [C1 bt] ->
     P (MS (mkR raf (Z_to_bv 64 q) gp tp t0 t1 t2 s0f s1 (Z_to_bv 64 (bv_unsigned bt)) a1' a2' a3' a4' a5 a6 a7 s2 s3 s4
              s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc raf) fc None m' (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                    s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (AddrPS.f_gzgetc + 96)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Hp Hmode Hhv Hc L1 L2 L3 L4 HNL Hbt HB0 Hap FR ST LOq Q64 HAP HBL MI HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode, HNL in Hc. unfold GZ_READ in Hc.
  remember (oa + gz_next g) as nxa eqn:ENX.
  replace (q - 32) with (q + -32) in * by lia.
  pose proof (munch_refl [(q + -32, q); (p, p + 24)] m) as MU. pose proof (wmono_refl PS m) as WM.
   
  zstep. zstep. rewrite (rdk_eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) ltac:(lia)). cbv iota.
   
  zstep. zstep. zstep. zstep. zstep.
   
  rdk_split_groups Hc [1; 2; 1; 28]%nat.
  zstep. zstep. zstep.
   
  zstep.
  zstep. zstep. zstep. zstep. release_frame FR ST q.
  zstep. zstep.
  apply evt_done. subst nxa. eapply HP; try eassumption.
  unfold gz_cells, c4, c8. rewrite Hmode, HNL. unfold GZ_READ. cbn [skipn]. exact R.
Qed.
