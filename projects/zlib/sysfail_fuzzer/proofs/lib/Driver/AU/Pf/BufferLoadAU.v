(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_wdefs.
Import ListNotations. Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A37_walk_tab.
Lemma load_size {rc : runConstT} (Q : machine_state -> Prop) (RNG : footprint) (p ta tv ks : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x27 x28 x29 x30 x31 : word) :
  mem_inv psegsAUS m -> 0<ta -> ta+4<=2^47 ->
  ro_cells psegsAUS m ta [C4 (wz tv)] -> rng RNG ta 4 ->
  mrd psegsAUS m (wa (shadow_of ta))=Some (Z_to_bv 8 ks) ->
  (ks=0 \/ (1<=ks<=7 /\ ta mod 8+3<ks)) -> rng RNG (shadow_of ta) 1 ->
  evtF psegsAUS RNG Q (MS (mkR (wz SA37_RET_GZB) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) (sx32 (wz tv)) x12 x13 x14 x15 x16 x17 x18 x19 x20 (sx32 (wz tv)) (wz p) x23 (wz ta) x25 (wz SHB) x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzbuffer) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz p) x23 (wz ta) x25 (wz SHB) x27 x28 x29 x30 x31) FR (wz SA37_LOAD) fc None m (seg_rom psegsAUS)).
Proof.
  intros MI T0 T1 RO RT RDS AOK RSH K. unfold SA37_LOAD, SA37_RET_GZB in *.
  do 2 zstep. unfold shadow_of in RDS,RSH.
  set (QS:=Z.shiftr ta 3+SHB) in *.
  assert (RDQ : ov_read_bytes psegsAUS m (wa QS) 1 = Some [Z_to_bv 8 ks])
    by (rewrite ov_rdn, rdn_unfold, RDS; reflexivity).
  assert (QS0 : 0<=QS) by (unfold QS,SHB;rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations;lia).
  zstep. destruct (Z.eqb_spec ks 0) as [->|NZ].
  - zstep. brlit. do 4 zstep. exact K.
  - destruct AOK as [Z0|(KR & KA)]; [lia|]. rewrite (sxb_small ks) by lia.
    zstep. brF_f K3. do 4 zstep. rewrite (lts_land7p3_20 ta ks) by lia. brlit. zstep. do 4 zstep. exact K.
Qed.
