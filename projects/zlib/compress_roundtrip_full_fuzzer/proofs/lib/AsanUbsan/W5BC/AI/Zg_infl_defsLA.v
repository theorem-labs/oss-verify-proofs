(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                          md5                                  *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N6a]         P4             NEW W5B text, hand carried from
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.v (md5 in its
            ee59c493) to RT-both: W5A -> W5B modules, asegs -> bsegs, the header arm entries read from RT-both's mode
   jump table (W5B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_defsA.A_IJUMPTAB
     in Tgt_compress_roundtrip_full_fuzzer_both seg_000, entries 1..8;
   entries 0 / 9 / 26 / 27 / 29 / 30 agree with W5B PC_HEAD / PC_DICTID / PC_CHECK / PC_LENGTH / PC_BAD / PC_MEM), and
   the both lineage's bk_ok carried by every disjunct of LINV (W5B's own PATG already holds it as its 13th conjunct).
   The A inflate loop's header-phase arm statements over the A arm entry, at RT-both:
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.   (* bk_ok *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation bsegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

(** the header modes' arm entries in the RT-both image: the mode jump table at A_IJUMPTAB         (seg_000), entries
    1..8 (read by                           ) *)
Definition PC_FLAGS : Z := 0xa1564.
Definition PC_TIME : Z := 0xa15ec.
Definition PC_OS : Z := 0xa13f0.
Definition PC_EXLEN : Z := 0xa18f0.
Definition PC_EXTRA : Z := 0xa3214.
Definition PC_NAME : Z := 0xa3a30.
Definition PC_COMMENT : Z := 0xa3d14.
Definition PC_HCRC : Z := 0xa3fd0.

(** the plain header-phase invariants at ixP X, each with the both lineage's bk_ok *)
Definition PATGz (X : ictx) (w : iw) : Prop := Zg_infl_defs.PATGz (ixP X) w /\ bk_ok (w_s w).
Definition PATG0 (X : ictx) (w : iw) : Prop := Zg_infl_defs.PATG0 (ixP X) w /\ bk_ok (w_s w).
Definition LINV (X : ictx) (w : iw) : Prop := PATG X w \/ PATG0 X w \/ PATGz X w.

Lemma LINV_P : forall X w, LINV X w -> Zg_infl_defs.LINV (ixP X) w.
Proof. intros X w [H|[[H _]|[H _]]]; [left; exact (PATG_P X w H)| right; left; exact H| right; right; exact H]. Qed.
Lemma LINV_bk : forall X w, LINV X w -> bk_ok (w_s w).
Proof. intros X [s c r] [H|[[_ H]|[_ H]]]; [exact (PATG_bk X s c r H)| exact H| exact H]. Qed.

Section StatesL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition arm_stmtgLA (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm w) ms' /\ LINV X (wof (arm w))) ms.

(* the header arms' and the header window 0's posts are J-level, IPOSTJ (ARun -> IHEAD, whose frame quantifies the
   slot); their leave is ILEAVE *)
Definition arm_stmtzA (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATGz X w -> is_mode (w_s w) = M ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm w) ms' /\ LINV X (wof (arm w))) ms.

Definition arm_stmt0A (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG0 X w -> is_mode (w_s w) = M ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm w) ms' /\ LINV X (wof (arm w))) ms.

(** an arm at PATG with post PATG is one with post LINV *)
Lemma arm_stmtgLA_of_stmtg : forall flush M PC arm, arm_stmtg RT flush M PC arm -> arm_stmtgLA flush M PC arm.
Proof.
  intros flush M PC arm H X w Σ x11 x12 ms EF HL XO HS HW HT HP HM.
  eapply evt_mono; [exact (H X w Σ x11 x12 ms EF HL XO HS HW HT HP HM)|].
  intros ms' (H1 & H2). split; [exact H1| left; exact H2].
Qed.
End StatesL.
