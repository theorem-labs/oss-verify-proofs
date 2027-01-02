(* SPDX-License-Identifier: MIT *)
From Stdlib Require Export ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Export AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Export BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Export Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Export Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Export Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Export DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Export USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Export U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Export ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Export FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Ltac next_byte vA v P K SV ESV SZV' PB r LAST EPB SZU NB NBR SPB :=
  assert (EPC1 : u8_pc v = mv_pc v + 1)
  by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity);
  do 2 zstep;
  replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia);
  shz_rd SZV' 0;
  fix0;
  do 2 zstep;
  brlit;
  do 2 zstep;
  brlit;
  do 6 zstep;
  u8_opnd v r LAST EPB SZU NB NBR SPB;
  zstep;
  assert (EU : u8_val v P = zbyte_at P (mv_pc v))
  by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity);
  rewrite EU, EPC1 in K;
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB);
  pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB;
  pose proof (bv_unsigned_in_range 8 b) as BR;
  unfold bv_modulus in BR;
  change (2 ^ Z.of_N 8) with 256 in BR;
  rewrite ZB in K;
  unfold id in ESV;
  subst SV.

Ltac partial_shadow v ks AOK :=
  let K3 := fresh in
  assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
  rewrite (sxb_small ks) by lia;
  zstep;
  brF_f K3;
  clear K3;
  do 3 zstep;
  rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia);
  brlit;
  zstep.

Ltac end_of_input v P K V PB MI MU WM N81 SZV' ESV SV r LAST EPB SZU :=
  assert (EU : u8_val v P = 0)
  by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity);
  assert (EPC : set_pc v (u8_pc v) = v) by
   (unfold u8_pc;
  replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); destruct v; reflexivity);
   rewrite EU, EPC in K;
  unfold id in ESV;
  subst SV;
  u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
