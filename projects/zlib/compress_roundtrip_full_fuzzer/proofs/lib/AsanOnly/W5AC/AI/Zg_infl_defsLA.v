(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6a]                     NEW. The A inflate loop's header-phase arm statements, the A twins of W5N/P/Zg_infl_defs
   arm_stmtgL / arm_stmtz and of the header window 0's arm statement (W5N/P/Zn_infl_a_head0), over the A arm entry
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_defsA.arm_entry) and the plain
     invariants at ixP X: LINV (PATG, PATG0 or PATGz) is the loop's invariant.
   - arm_stmtgLA: an arm at PATG whose post is LINV (HEAD: the gzip magic goes to FLAGS, PATGz);
   - arm_stmtzA: an arm at a gzip header (PATGz: FLAGS..HCRC, or BAD there), post LINV;
   - arm_stmt0A: an arm at the header window 0 (PATG0: HEAD or BAD with wbits 0), post LINV. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateArmLib ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

(** the header modes' arm entries in the RT ASan image: the mode jump table at A_IJUMPTAB         (seg_000), entries
    1..8 (read by                           ; entries 0 / 9 / 10 / 26 / 27 / 29 / 30 agree with PC_HEAD / PC_DICTID /
    PC_DICT / PC_CHECK / PC_LENGTH / PC_BAD / PC_MEM of Z_infl_defsA) *)
Definition PC_FLAGS : Z := 0x9f944.
Definition PC_TIME : Z := 0x9f9b0.
Definition PC_OS : Z := 0x9f7fc.
Definition PC_EXLEN : Z := 0x9fbfc.
Definition PC_EXTRA : Z := 0xa10fc.
Definition PC_NAME : Z := 0xa1814.
Definition PC_COMMENT : Z := 0xa1a84.
Definition PC_HCRC : Z := 0xa1cdc.

Notation LINV X w := (Zg_infl_defs.LINV (ixP X) w).
Notation PATGz X w := (Zg_infl_defs.PATGz (ixP X) w).
Notation PATG0 X w := (Zg_infl_defs.PATG0 (ixP X) w).

Section StatesL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition arm_stmtgLA (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt asegs (fun ms' => IPOST RT X Σ (arm w) ms' /\ LINV X (wof (arm w))) ms.

(* [N6a] r2 (                  ,             's slot-504 catch): the header arms' and the header window 0's posts are
   J-level, IPOSTJ (ARun -> IHEAD, whose frame quantifies slot 504); their leave is ILEAVE, whose frame (iframeL) does
   too since Z_infl_defsA r-v504 *)
Definition arm_stmtzA (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATGz X w -> is_mode (w_s w) = M ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm w) ms' /\ LINV X (wof (arm w))) ms.

Definition arm_stmt0A (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG0 X w -> is_mode (w_s w) = M ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm w) ms' /\ LINV X (wof (arm w))) ms.

(** an arm at PATG with post PATG is one with post LINV *)
Lemma arm_stmtgLA_of_stmtg : forall flush M PC arm, arm_stmtg RT flush M PC arm -> arm_stmtgLA flush M PC arm.
Proof.
  intros flush M PC arm H X w Σ x11 x12 ms EF HL XO HS HW HT HP HM.
  eapply evt_mono; [exact (H X w Σ x11 x12 ms EF HL XO HS HW HT HP HM)|].
  intros ms' (H1 & H2). split; [exact H1| left; exact H2].
Qed.
End StatesL.
