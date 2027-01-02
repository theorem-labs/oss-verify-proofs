(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdPendingA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require ZdPrimeKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit3A.    
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.

Definition A_DPR : Z := AddrAUS.f_deflatePrime.
 
Definition A_DPR_RA : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x374.

 
Definition aprA_frame (sp : Z) (m : mem) (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 128)
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 24 j; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x27; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x26; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x25; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1].



Definition aprA_geo (sp lo pv S : Z) : Prop :=
  lo + 128 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= sp - 128
  /\ 0 < pv /\ pv mod 8 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= lo.

 
Definition aprA_fp (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (sp pv S : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 128) 128 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of pv) 14
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 746.

 
Lemma ltu16A : forall bits, -2 ^ 63 <= bits < 2 ^ 63 ->
  bv_ltu (Z_to_bv 64 16) (Z_to_bv 64 bits) = true <-> (bits < 0 \/ 16 < bits).
Proof.
  intros bits H. unfold bv_ltu. rewrite !unsigned_lit_wrap, Z.ltb_lt.
  change (16 mod 2 ^ 64) with 16. Z.div_mod_to_equations. lia.
Qed.

Lemma ltu_litA : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.



Lemma dp_bb_storeA : forall bb bv put value, 0 <= bb < 2 ^ 16 -> 0 <= bv <= 16 -> 0 <= put <= 16 - bv ->
  le2 (Z_to_bv 64 (Z.lor (bv_unsigned (sx16 (Z_to_bv 64 bb)))
                         (Z.land (bv_swrap 32 (Z.land value (2 ^ put - 1) ≪ (bv mod 32))) 18446744073709551615)))
  = le2 (Z_to_bv 64 (Z.lor bb (ZIface.wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) bv)))).
Proof.
  intros bb bv put value Hb Hv Hp.
  rewrite <- (ZdPrimeKitA.dp_bb_store bb bv put value Hb Hv Hp).
  pose proof (ZdPrimeKitA.dp_mask_range put value ltac:(lia)) as MR.
  assert (P16 : 2 ^ put <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  replace (Z.land (Z.land value (2 ^ put - 1)) 18446744073709551615) with (Z.land value (2 ^ put - 1)); [reflexivity|].
  change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones (Z.land value (2 ^ put - 1)) 64) by lia.
  symmetry. apply Z.mod_small. lia.
Qed.



Lemma dp_maskM : forall put value, 0 <= put <= 16 ->
  Z.land (value mod 18446744073709551616)
    (Z.lxor (bv_swrap 32 (18446744073709551615 ≪ (put mod 32)) mod 18446744073709551616) 18446744073709551615)
  = Z.land value (2 ^ put - 1).
Proof.
  intros put value Hp. rewrite <- (ZdPrimeKitA.dp_mask put value Hp).
  change 18446744073709551616 with (2 ^ 64). rewrite <- !(Z.land_ones _ 64) by lia. reflexivity.
Qed.

Lemma dp_bb_storeM : forall bb bv put value, 0 <= bb < 2 ^ 16 -> 0 <= bv <= 16 -> 0 <= put <= 16 - bv ->
  le2 (Z_to_bv 64 (Z.lor (bv_unsigned (sx16 (Z_to_bv 64 bb)))
                         (bv_swrap 32 (Z.land value (2 ^ put - 1) ≪ (bv mod 32)) mod 18446744073709551616)))
  = le2 (Z_to_bv 64 (Z.lor bb (ZIface.wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) bv)))).
Proof.
  intros bb bv put value Hb Hv Hp. rewrite <- (dp_bb_storeA bb bv put value Hb Hv Hp).
  change 18446744073709551616 with (2 ^ 64). rewrite <- (Z.land_ones _ 64) by lia. reflexivity.
Qed.

Lemma dp_srawM : forall value put, -2 ^ 31 <= value < 2 ^ 31 -> 0 <= put <= 16 ->
  bv_swrap 32 (bv_swrap 32 (value mod 18446744073709551616) ≫ (put mod 32)) = Z.shiftr value put.
Proof.
  intros value put Hv Hp. rewrite <- (ZdPrimeKitA.dp_sraw value put Hv Hp).
  change 18446744073709551616 with (2 ^ 64). rewrite <- (Z.land_ones _ 64) by lia. reflexivity.
Qed.

 
Lemma rw_C2_le2A : forall (m : mem) a w1 w2, rw_cells psegsAUS m a [C2 w1] -> le2 w1 = le2 w2 -> rw_cells psegsAUS m a [C2 w2].
Proof.
  intros m a w1 w2 ((WF & B) & W) E. split; [split|].
  - first [exact WF | cbn in *; tauto].
  - cbn [cells_bytes cbytes] in *. rewrite <- E. exact B.
  - exact W.
Qed.

 
Lemma sraiw3A : forall v, -2 ^ 31 <= v < 2 ^ 31 -> bv_swrap 32 (bv_swrap 32 v ≫ 3) = Z.shiftr v 3.
Proof.
  intros v Hv. rewrite (ZdPrimeKitA.swrap_id32 v Hv). apply ZdPrimeKitA.swrap_id32.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
 
Local Ltac sh_rd0 H :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) 1) =>
    let RD := fresh "RD" in let RD' := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) 1) 0 (Z_to_bv 8 0) (wa B) H eq_refl ltac:(lia)
                  ltac:(rewrite Z.add_0_r; reflexivity)) as RD;
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) 1) 0 (Z_to_bv 8 0) (wa (B + 0)) H eq_refl ltac:(lia)
                  eq_refl) as RD'
  end.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
 
Local Ltac showst tag := lazymatch goal with |- evtF _ _ _ (MS ?R _ ?pc _ _ _ _) => idtac "DPRDBG" tag pc R end.

 
Lemma sh_offA : forall S SVS off k, 0 < S -> S mod 8 = 0 -> SVS = Z.shiftr S 3 + 2147450880 -> 0 <= off ->
  k = off / 8 -> Z.shiftr (S + off) 3 + 2147450880 = SVS + k.
Proof.
  intros S SVS off k S0 S8 E O K. subst SVS k. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.
