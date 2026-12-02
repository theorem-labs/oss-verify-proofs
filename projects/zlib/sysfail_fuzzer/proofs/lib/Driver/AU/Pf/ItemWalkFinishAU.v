(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition res45 (rcz f zf ni : Z) : Z :=
  if (rcz =? 0) && ((f =? 1) || ((zf =? 0) && negb (ni =? 0))) then 1 else 0.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_wdsegA.
Lemma finish {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (sp f r z ni:Z) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4
  x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x28 x29 x30 x31:word)  :
0<=sp<2^47 -> sp mod 8=0 -> 0<=f<=1 -> 0<=r<2^64 -> 0<=z<=1 -> 0<=ni<2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sp+80) [C8
  (wz z)] -> rng RNG (sp+80) 8 -> (forall b0 b1:word, evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) b0 b1 x12 x13
  x14 x15 x16 x17 x18 x19 x20 (wz (res45 r f z ni)) (wz ni) x23 (wz f) x25 (wz r) (wz (Z.lor f r)) x28 x29 x30 x31) FR (wz
  SAU_DEPI) fc None m (seg_rom psegsAUS))) -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) x10 x11 x12 x13 x14 x15
  x16 x17 x18 x19 x20 x21 (wz ni) x23 (wz f) x25 (wz r) (wz (Z.lor f r)) x28 x29 x30 x31) FR (wz (addr!
  (AddrAUS.f_dsl_step+0x3344))) fc None m (seg_rom psegsAUS)). Proof.
intros S AL F R Z N MI CE RF K.
pose proof (PropExec.Z_lor_range f r ltac:(lia) R) as B.
assert (fo:f=0 \/ f=1) by lia. assert (zo:z=0 \/ z=1) by lia.
unfold res45 in K. zstep.
rewrite (snez_u64A (Z.lor f r)) by lia.
destruct (Z.eq_dec r 0) as [->|RN].
- destruct fo as [->| ->];destruct zo as [->| ->];cbn [Z.lor Z.eqb Z.b2z orb andb] in *;do 3 zstep;brlit.
  all:try solve [do 4 zstep;apply K].
  do 2 zstep. rewrite (snez_u64A ni) by lia. destruct (ni =? 0); apply K.
- rewrite (proj2 (Z.eqb_neq _ _) RN) in K.
  assert (O:Z.lor f r<>0) by (intro E;apply Z.lor_eq_0_iff in E;tauto).
  rewrite (proj2 (Z.eqb_neq _ _) O). destruct fo as [->| ->];destruct zo as [->| ->];do 3 zstep;brlit;do 4 zstep.
  all:rewrite (proj2 (Z.ltb_ge r 1)) by lia;apply K.
Qed.
