(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hgetA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_walk.
Definition entry : Z := 0x8d40c.
Definition second : Z := 0x8f638.
Definition after : Z := 0x8f79c.
Local Ltac byte_cases v P LT K :=
  let EU:=fresh in assert (EU:u8_val v P=zbyte_at P (mv_pc v))
    by (unfold u8_val;rewrite (proj2 (Z.ltb_lt _ _) LT);reflexivity);
  rewrite EU in K.
Local Ltac byte_end v P K :=
  let EU:=fresh in assert (EU:u8_val v P=0) by (unfold u8_val;rewrite (proj2 (Z.ltb_ge _ _)) by lia;reflexivity);
  let EPC:=fresh in assert (EPC:set_pc v (u8_pc v)=v)
   by (unfold u8_pc;rewrite (proj2 (Z.ltb_ge _ _)) by lia;destruct v;reflexivity);
  rewrite EU,EPC in K.

Lemma first_read (Q:machine_state->Prop) (RNG:footprint) (vA:Z) (v:vmc) (P:list byte) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
 VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
 shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) -> amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
 rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
 rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
 (forall (mx:mem) (y11 y14 y15:word), VAT psegsAS mx vA (set_pc v (u8_pc v)) -> u8ro psegsAS mx (mv_prog v) P -> mem_inv psegsAS mx ->
 shz0 psegsAS mx vA VSIZE -> shz psegsAS mx (mv_prog v) (mv_prog_len v) -> munch [(vA+16,vA+24)] m mx -> wmono psegsAS m mx ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (vA+16)) y11 (wz (shadow_of (vA+16))) (wz (mv_frame_end v)) y14 y15 x16 x17 x18 x19 (wz vA) (wz (u8_val v P mod 3)) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31) FR (wz second) fc None mx (seg_rom psegsAS))) ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31) FR (wz entry) fc None m (seg_rom psegsAS)).
Proof.
 intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K.
 u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
 pose proof (munch_refl [(vA+16,vA+24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
 unfold entry. do 3 zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. do 2 zstep. brlit.
 do 3 zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. do 2 zstep. brlit.
 vat_open V. do 3 zstep.
 destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
 - brF_t H;clear H.
   assert (EPC:u8_pc v=mv_pc v+1) by (unfold u8_pc;rewrite (proj2 (Z.ltb_lt _ _) LT);reflexivity).
   byte_cases v P LT K. rewrite EPC in K.
   do 2 zstep. replace (Z.shiftr vA 3+SHB) with SV by (unfold id in ESV;lia).
   shz_rd SZV' 0. fix0. do 2 zstep. brlit. do 2 zstep. brlit.
   do 6 zstep. u8_opnd v r LAST EPB SZU NB NBR SPB. zstep.
   destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NTH & ZB).
   pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v+mv_pc v)) PB NTH ltac:(lia) eq_refl) as RB.
   pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2^Z.of_N 8) with 256 in BR.
   rewrite ZB in K. unfold id in ESV. subst SV.
   destruct (Z.eq_dec ks 0) as [->|NK];[zstep;brlit|
     assert (KR:1<=ks<=7) by (destruct AOK as [A0|(A1 & A2)];lia);rewrite (sxb_small ks) by lia;
     zstep;brF_f NOPART;clear NOPART;do 3 zstep;rewrite (lts_land7 (mv_prog v+mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]);lia);brlit;zstep].
   all: do 9 zstep; SU_A33_walk.byte_mod33 (bv_unsigned b) 3 BR; unfold shadow_of in K;
      replace (Z.shiftr (vA+16) 3+SHB) with (Z.shiftr vA 3+SHB+2) in K by (rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia);
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
 - brF_f H;clear H. byte_end v P K. unfold id in ESV. subst SV.
   do 2 zstep. unfold shadow_of in K. replace (Z.shiftr (vA+16) 3+SHB) with (Z.shiftr vA 3+SHB+2) in K
     by (rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
   u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
Qed.

Lemma second_read (Q:machine_state->Prop) (RNG:footprint) (vA:Z) (v:vmc) (P:list byte) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
 VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
 shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) -> amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
 rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
 rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
 (forall (mx:mem) (y10 y11 y12 y13 y14 y15:word), VAT psegsAS mx vA (set_pc v (u8_pc v)) -> u8ro psegsAS mx (mv_prog v) P -> mem_inv psegsAS mx ->
 shz0 psegsAS mx vA VSIZE -> shz psegsAS mx (mv_prog v) (mv_prog_len v) -> munch [(vA+16,vA+24)] m mx -> wmono psegsAS m mx ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 y15 x16 x17 x18 x19 (wz vA) x21 x22 x23 (wz (u8_val v P)) x25 x26 (wz SHB) x28 x29 x30 x31) FR (wz after) fc None mx (seg_rom psegsAS))) ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (vA+16)) x11 (wz (shadow_of (vA+16))) (wz (mv_frame_end v)) x14 x15 x16 x17 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31) FR (wz second) fc None m (seg_rom psegsAS)).
Proof.
 intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K.
 u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
 pose proof (munch_refl [(vA+16,vA+24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
 unfold second,shadow_of. vsh vA 16 SV ESV. shz_rd SZV' 2. do 2 zstep. brlit. vat_open V. do 2 zstep.
 destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
 - brF_f H;clear H.
   assert (EPC:u8_pc v=mv_pc v+1) by (unfold u8_pc;rewrite (proj2 (Z.ltb_lt _ _) LT);reflexivity).
   byte_cases v P LT K. rewrite EPC in K.
   do 2 zstep. replace (Z.shiftr vA 3+SHB) with SV by (unfold id in ESV;lia).
   shz_rd SZV' 0. fix0. do 2 zstep. brlit. do 2 zstep. brlit.
   do 6 zstep. u8_opnd v r LAST EPB SZU NB NBR SPB. zstep.
   destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NTH & ZB).
   pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v+mv_pc v)) PB NTH ltac:(lia) eq_refl) as RB.
   pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2^Z.of_N 8) with 256 in BR.
   rewrite ZB in K. unfold id in ESV. subst SV.
   destruct (Z.eq_dec ks 0) as [->|NK];[zstep;brlit|
     assert (KR:1<=ks<=7) by (destruct AOK as [A0|(A1 & A2)];lia);rewrite (sxb_small ks) by lia;
     zstep;brF_f NOPART;clear NOPART;do 3 zstep;rewrite (lts_land7 (mv_prog v+mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]);lia);brlit;zstep].
   all: zstep;zstep;u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
 - brF_t H;clear H. byte_end v P K. unfold id in ESV. subst SV.
   zstep;u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
Qed.
