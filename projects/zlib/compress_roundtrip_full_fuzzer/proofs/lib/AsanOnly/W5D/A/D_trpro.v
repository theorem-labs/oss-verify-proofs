(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*        cap29 (          ,           s2): the round trip's input cap 2^29 (srl 0x1d at        ) in place of gzio-asan's 2^26 *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/D_trpro.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 5f470ac62ac2c6934f867cbaaf7242dd *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Import ListNotations.
Open Scope Z_scope.

Definition e_target_run : Z := (symaddr Symbols.Asan.s_target_run).
Definition e_emit : Z := (symaddr Symbols.Asan.s_emit_printf).

Notation TR_MAINPATH := (symaddr (Symbols.Asan.s_target_run + 0x48)%Z)%Z (only parsing).
Notation TR_LOOP := (symaddr (Symbols.Asan.s_target_run + 0xb8)%Z)%Z (only parsing).
Notation RET_MALLOC := (symaddr (Symbols.Asan.s_target_run + 0x64)%Z)%Z (only parsing).
Notation RET_MEMCPY := (symaddr (Symbols.Asan.s_target_run + 0x78)%Z)%Z (only parsing).
Notation RET_FUZZ := (symaddr (Symbols.Asan.s_target_run + 0xcc)%Z)%Z (only parsing).
Notation RET_EMIT := (symaddr (Symbols.Asan.s_target_run + 0xdc)%Z)%Z (only parsing).
Notation RET_FREE := (symaddr (Symbols.Asan.s_target_run + 0xf8)%Z)%Z (only parsing).
Notation RET_VPRINTF := (symaddr (Symbols.Asan.s_emit_printf + 0x3c)%Z)%Z (only parsing).
Notation RET_TR := (symaddr (Symbols.Asan.s_main + 0x174)%Z)%Z (only parsing).

Notation W_M2 := (-2)%Z (only parsing).

Definition tr_calls (L : Z) (c0 : byte) : Z := if L =? 0 then 1 else Z.land (bv_unsigned c0) 3 + 1.

Definition tr_frame (m : word -> option byte) (sp : Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : Prop :=
  exists junk, rw_cells asegs m (sp - 80) [CB 8 junk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition atx2 (m : mem) : Prop := exists (fin : byte) (p1 p2 : list byte), atx_tab AXP2 m fin p1 p2.
Lemma atx2_agree : forall m m', atx2 m -> agree_on (in_ranges ATX_FP) m m' -> atx2 m'.
Proof.
  intros m m' (fin & p1 & p2 & H) AG. exists fin, p1, p2. apply (atx_tab_agree AXP2 m m' fin p1 p2 H).
  intros lo hi a Hin Ha. apply AG. exists lo, hi. split; [exact Hin| exact Ha].
Qed.

Section TrX.
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).

Definition trinit_post (sp lo cp L pp plen : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (ra' a0' a1' a2' a3' : word) (m' : mem),
    ms' = MS (mkR ra' (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) a0' a1' a2' a3' a4 a5 a6 a7
                  (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 TR_MAINPATH) fc None m' (seg_rom asegs)
    /\ munch ((sp - 128, sp) :: XENV_FP) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ tr_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 /\ stk asegs m' lo (sp - 80) /\ XENV m' /\ atx2 m'.

Definition trinit_contract : Prop :=
  (forall (sp lo cp L pp plen : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  stk asegs m lo sp -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  0 < cp < 2^47 -> 0 <= L < 32768 -> 0 < pp < 2^47 -> 0 <= plen < 2^29 ->
  XENV m -> ro_cells asegs m GOT_LLVMINIT [C8 (Z_to_bv 64 0)] -> mem_inv asegs m ->
  evt asegs (trinit_post sp lo cp L pp plen ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
    (entry_st ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen)
       a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_target_run m))
  /\ (forall x, in_ranges ATX_FP x -> in_ranges XENV_FP x).

Definition tr_xenv : Prop :=
  trinit_contract
  /\ (forall m, XENV m -> rw_cells asegs m IN_CB [C1 (Z_to_bv 8 0)])
  /\ (forall m m', XENV m -> agree_on (fun x => in_ranges XENV_FP x /\ x <> IN_CB) m m' ->
                   rw_cells asegs m' IN_CB [C1 (Z_to_bv 8 0)] -> XENV m')
  /\ in_ranges XENV_FP IN_CB.
End TrX.

Lemma tr_pro_copy : forall (sp cp L pp plen : Z) (c0 : byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (m : word -> option byte),
  0 < cp < 2^47 -> 0 <= L < 32768 -> 0 < plen < 2^29 -> (SEGTOP_A <= cp \/ cp + 1 <= 0x10000) ->
  (0 < L -> bytes_at asegs m cp [c0]) -> mem_inv asegs m ->
  evt asegs (fun ms' => ms' = entry_st (Z_to_bv 64 RET_MALLOC) (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 pp)
                                (Z_to_bv 64 plen) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH)
                                (Z_to_bv 64 (tr_calls L c0)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m)
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 TR_MAINPATH) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hcp HL Hpl Hcseg HC0 MI.
  unfold SEGTOP_A in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EL : bv_unsigned (Z_to_bv 64 L) = L) by (apply unsigned_lit; lia).
  assert (EP : bv_unsigned (Z_to_bv 64 plen) = plen) by (apply unsigned_lit; lia).
  assert (ZX : forall b : byte, bv_unsigned (zxb b) = bv_unsigned b)
    by (intros b; unfold zxb; apply unsigned_lit; pose proof (bv_unsigned_in_range 8 b) as R; unfold bv_modulus in R; cbn in R; lia).
  destruct (Z.eq_dec L 0) as [LZ|LNZ]; [clear HC0| specialize (HC0 ltac:(lia))].
  -
    step. if_true. step. step. if_true. step. step.
    apply evt_done. unfold entry_st, tr_calls. rewrite (proj2 (Z.eqb_eq L 0) LZ). reflexivity.
  -
    step. if_false.
    pose proof (u8ro_read asegs m _ _ 0 c0 (wa (cp + 0)) HC0 eq_refl ltac:(lia) eq_refl) as R0.
    step. clear R0. step. step. step. if_false. step. step.
    apply evt_done. unfold entry_st, tr_calls. rewrite (proj2 (Z.eqb_neq L 0) LNZ). rewrite ZX. reflexivity.
Qed.

Lemma tr_pro_empty : forall (sp cp L pp : Z) (c0 : byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (m : word -> option byte),
  0 < cp < 2^47 -> 0 <= L < 32768 -> (SEGTOP_A <= cp \/ cp + 1 <= 0x10000) ->
  (0 < L -> bytes_at asegs m cp [c0]) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a0' : word,
                           ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 0) (Z_to_bv 64 TR_EMPTY) a0' a1 a2 a3 a4 a5 a6 a7
                                       (Z_to_bv 64 0) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0))
                                       (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom asegs))
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 0) (Z_to_bv 64 pp) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 TR_MAINPATH) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hcp HL Hcseg HC0 MI.
  unfold TR_LATCH, TR_EMPTY, SEGTOP_A in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EL : bv_unsigned (Z_to_bv 64 L) = L) by (apply unsigned_lit; lia).
  assert (ZX : forall b : byte, bv_unsigned (zxb b) = bv_unsigned b)
    by (intros b; unfold zxb; apply unsigned_lit; pose proof (bv_unsigned_in_range 8 b) as R; unfold bv_modulus in R; cbn in R; lia).
  destruct (Z.eq_dec L 0) as [LZ|LNZ]; [clear HC0| specialize (HC0 ltac:(lia))].
  - step. if_true. step. step. if_false. step. step. step. step.
    apply evt_done. eexists. unfold tr_calls. rewrite (proj2 (Z.eqb_eq L 0) LZ). reflexivity.
  - step. if_false.
    pose proof (u8ro_read asegs m _ _ 0 c0 (wa (cp + 0)) HC0 eq_refl ltac:(lia) eq_refl) as R0.
    step. clear R0. step. step. step. if_true. step. step. step. step.
    apply evt_done. eexists. unfold tr_calls. rewrite (proj2 (Z.eqb_neq L 0) LNZ). rewrite ZX. reflexivity.
Qed.
