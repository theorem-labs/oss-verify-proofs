(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                         (the widening, free half): Put's pass-through branch. Header                      lines 6-114. *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Walk ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocKit_AB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_setshadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_asan_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_qput.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac arith_goal := lazymatch goal with
  | |- @eq Z _ _ => idtac | |- @eq nat _ _ => idtac | |- Z.le _ _ => idtac | |- Z.lt _ _ => idtac | |- Z.ge _ _ => idtac
  | |- Z.gt _ _ => idtac | |- le _ _ => idtac | |- lt _ _ => idtac | |- _ /\ _ => idtac | |- _ \/ _ => idtac | |- ~ _ => idtac
  | |- False => idtac end.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_begin_rw sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_nspZ H A q := lazymatch A with context [q] => fail | _ => zidle1 H end.
Local Ltac zidle_beginZ q n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(q - n, q)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u8arr segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u32arr segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u64arr segs m ?A _ |- _ => zidle_nspZ H A q
    | H : bytes_at segs m ?A _ |- _ => zidle_nspZ H A q
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Open Scope bv_scope.
Notation mem := (word -> option byte).
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

(**                         (the widening, free half): Quarantine::Put's PASS-THROUGH branch (qput_entry        ).
    Put enqueues only when n <= max_size (the q_max cell, 2^28); for a larger chunk outside the primary space it calls
    QuarantineCallback::Recycle (       , R_qdorec.qcbrec_entry) at once, with this = Put's own frame (cache, stack)
    and the chunk M.  This spec runs Put's prologue and the branch, up to Recycle's entry. *)
Definition qpass_recycle_entry : Z := (symaddr Symbols.Asan.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE).

Definition qpass_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (c cache stack M n lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a2' a3' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 0x3a054) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 QUAR) (Z_to_bv 64 c)
                  (Z_to_bv 64 (bv_unsigned sp + -80)) (Z_to_bv 64 M) a2' a3' (Z_to_bv 64 M) a5' a6' a7'
                  s2 s3 s4 s5 (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 qpass_recycle_entry) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ qput_frame m' (bv_unsigned sp - 80) (Z_to_bv 64 cache) (Z_to_bv 64 stack) ra s0 s1 s2 s3 s4 s5 s6
    /\ stk asegs m' lo (bv_unsigned sp - 80).

Lemma qput_pass_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (c cache stack M n SB lo : Z),
  (0 <= M < 2^64)%Z -> (0x10000000 < n < 2^32)%Z -> (0 <= SB)%Z -> (SB + 2^37 < 2^64)%Z ->
  (M < SB \/ SB + 2^37 <= M)%Z ->
  rw_cells asegs m i_spacebeg [C8 (Z_to_bv 64 SB)] ->
  rw_cells asegs m q_max [C8 (Z_to_bv 64 0x10000000)] -> rw_cells asegs m q_cmax [C8 (Z_to_bv 64 0x100000)] ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 80)%Z -> (0x5fc000 <= lo)%Z ->
  mem_inv asegs m ->
  evt asegs (qpass_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc c cache stack M n lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 QUAR) (Z_to_bv 64 c) (Z_to_bv 64 cache) (Z_to_bv 64 stack) (Z_to_bv 64 M)
             (Z_to_bv 64 n) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 qput_entry) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros HM Hn HSB0 HSB1 HMSB SBC QM QC ST HLO HIMG MI.
  unfold qput_entry, qpass_recycle_entry in *.
  assert (SBC' : rw_cells asegs m 802616 [C8 (Z_to_bv 64 SB)]) by (unfold i_spacebeg in SBC; exact SBC).
  clear SBC. rename SBC' into SBC.
  move SBC at bottom. move QM at bottom. move QC at bottom.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 64%nat ST. carve_frame 16%nat ST.
  zhide.
  zidle_begin_rw sp 80%Z MUz WMz.
  do 9 zstep.
  zidle_end MUz WMz.
  do 5 zstep. zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep.
  destruct HMSB as [HML|HMH].
  - zstep. ifT.
    do 3 zstep.
    apply evt_done. unfold qpass_post.
    do 13 eexists. split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [| qexact_addr].
    unfold qput_frame. apply (proj2 (rwc_app asegs _ _ [C8 (Z_to_bv 64 cache); C8 (Z_to_bv 64 stack)]
                                    [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])).
    split; [qexact_addr|]. cbn [cells_size csize Nat.add]. qexact_addr.
  - zstep. ifF.
    do 3 zstep. zstep. ifT.
    do 3 zstep.
    apply evt_done. unfold qpass_post.
    do 13 eexists. split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [| qexact_addr].
    unfold qput_frame. apply (proj2 (rwc_app asegs _ _ [C8 (Z_to_bv 64 cache); C8 (Z_to_bv 64 stack)]
                                    [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])).
    split; [qexact_addr|]. cbn [cells_size csize Nat.add]. qexact_addr.
Qed.

(** Put's tail after the pass-through's Recycle returns (       ): the cache is at most max_cache_size, so no Drain;
    Put's epilogue (qput_C_spec) returns to the caller.  As qput_B_ret_spec, from the other return point. *)
Lemma qput_pass_ret_spec : forall ra sp gp tp t0 t1 t2 s2' s3' s4' s5' a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6
    ra0 s0 s1 s2 s3 s4 s5 s6 cache stack (F : bvmap 5 word) fc (m : mem) (c bytes lo : Z) (w0 w1 w2 : word),
  rw_cells asegs m c [C8 w0; C8 w1; C8 w2; C8 (Z_to_bv 64 bytes)] -> (0 <= bytes <= 0x100000)%Z ->
  qput_frame m (bv_unsigned sp - 80) cache stack ra s0 s1 s2 s3 s4 s5 s6 ->
  stk asegs m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z -> (0x5fc000 <= lo)%Z ->
  mem_inv asegs m ->
  evt asegs (qput_ret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra0 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 QUAR) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7
             s2' s3' s4' s5' (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3a054) fc None m (seg_rom asegs)).
Proof.
  intros until w2. intros QC HB FR ST HLO HIMG MI.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  zhide.
  zstep. zstep. ifT.
  eapply evt_mono; [eapply qput_C_spec; eassumption|].
  intros ms' P. exact P.
Qed.
