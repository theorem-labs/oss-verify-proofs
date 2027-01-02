(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Tactic Notation "dbgP" string(tag) := idtac tag; match goal with |- ?G => idtac G end.
Definition SA18_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x1b34)).
Definition SA18_RET_WI : Z := (addr! (AddrAS.f_dsl_step + 0x1b44)).
Definition SA18_RET_ZA1 : Z := (addr! (AddrAS.f_dsl_step + 0x1b60)).
Definition SA18_RET_U1 : Z := (addr! (AddrAS.f_dsl_step + 0x1b74)).
Definition SA18_RET_U2 : Z := (addr! (AddrAS.f_dsl_step + 0x1ba0)).
Definition SA18_RET_U3 : Z := (addr! (AddrAS.f_dsl_step + 0x1bc4)).
Definition SA18_RET_ZE : Z := (addr! (AddrAS.f_dsl_step + 0x1be8)).
Definition SA18_EJ : Z := (addr! (AddrAS.f_dsl_step + 0x414c)).
Definition SA18_RET_ZN : Z := (addr! (AddrAS.f_dsl_step + 0x4164)).
Definition SA18_CJ : Z := (addr! (AddrAS.f_dsl_step + 0x4170)).
Definition SA18_RET_ZC : Z := (addr! (AddrAS.f_dsl_step + 0x4180)).
Definition SA18_HJ : Z := (addr! (AddrAS.f_dsl_step + 0x418c)).
Definition SA18_RET_IGH : Z := (addr! (AddrAS.f_dsl_step + 0x4270)).
Definition SA18_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x429c)).
Definition SA18_FMT : Z := AddrAS.d___str__60.
Definition max18A (p v : Z) : Z := if p =? 0 then 0 else v.
Lemma max18A_range : forall p v, 0 <= v < 2^31 -> 0 <= max18A p v < 2^31.
Proof. intros p v H. unfold max18A. destruct (p =? 0); lia. Qed.
Ltac regs18 k :=
  lazymatch goal with
  | |- evtF _ _ _ (MS (mkR ?r1 ?r2 ?r3 ?r4 ?r5 ?r6 ?r7 ?r8 ?r9 ?r10 ?r11 ?r12 ?r13 ?r14 ?r15 ?r16 ?r17 ?r18 ?r19 ?r20
                            ?r21 ?r22 ?r23 ?r24 ?r25 ?r26 ?r27 ?r28 ?r29 ?r30 ?r31) _ _ _ _ _ _) =>
      k r21 r24 r25 r26
  end.
Ltac bf_e18 r x tgt :=
  lazymatch r with
  | Z_to_bv 64 ?e =>
      let f := eval pattern x in e in
      let t := eval pattern x in tgt in
      lazymatch f with
      | ?g _ =>
          lazymatch t with
          | ?h _ =>
              replace e with tgt
                by (first [ apply Z.eqb_eq;
                            exact (chk_rangeA_ok (fun y => Z.eqb (h y) (g y)) (Z.to_nat 65536) 0
                                     ltac:(vm_compute; reflexivity) x ltac:(lia))
                          | symmetry; apply Z.eqb_eq;
                            exact (chk_rangeA_ok (fun y => Z.eqb (h y) (g y)) (Z.to_nat 65536) 0
                                     ltac:(vm_compute; reflexivity) x ltac:(lia)) ])
          end
      end
  end.
