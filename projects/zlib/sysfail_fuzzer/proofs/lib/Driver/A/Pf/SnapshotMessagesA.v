(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V2_SUB0_walk.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SnapshotModelA SnapshotNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SnapshotReport.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA A_minvA.
Module PL := A_nsiteS.PL.
Module FM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module LN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module LENS := SnapshotReport.
Module MD := SnapshotModelA.
Module W := SA_V2_SUB0_walk.
Module N := SnapshotNoteA.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Section Reports.
Context {rc : runConstT}.
Definition slot_post F K SPE R0 frame slots sv m0 i ob (r : unit * DS) (st : PStateA) R ms : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 R /\ exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m,
    ms = MS (N.regs F SPE (ac_sp F) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz W.SA_STR_TRUNC_S) (wz i) (wz (V_A F+192+24*i)) (wz W.SA_STR_EMPTY_S) t3 t4 t5 t6)
      fr (wz W.SA_WS_NEXT) fc None m (seg_rom psegsAS) /\ frm0 fc /\ MemInvA LR HP AI F R (snd r) st m /\
    sprivSA F SPE frame slots sv m /\ presFA AI F (winFSA F SPE) m0 m /\ dconstSA K (snd r) /\ dinv (snd r) /\ d_out_bytes (snd r) <= ob+239.

Lemma note F K SPE RNG d st c m frame slots sv m0 i A fmt args line ret
    x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F RNG -> MemInvAc LR HP AI F RNG d st m c -> sprivSA F SPE frame slots sv m ->
  presFA AI F (winFSA F SPE) m0 m -> dconstSA K d -> dinv d -> d_out_bytes d + 239 < 2^63 -> frm0 fc ->
  ret = W.SA_WS_NEXT \/ ret = W.SA_WS_R_NOSER ->
  A_nsiteS.fmt_staticA A fmt = true -> A_nsiteS.args_staticA [x12;x13;x14;x15;x16;x17] args ->
  LN.renders fmt args line -> PL.fp_calls (List.length fmt) fmt args = [] ->
  1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line d) st
    (slot_post F K SPE RNG frame slots sv m0 i (d_out_bytes d))
    (MS (N.regs F SPE (ac_sp F) (wz ret) x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 (wz W.SA_STR_TRUNC_S) (wz i) (wz (V_A F+192+24*i)) (wz W.SA_STR_EMPTY_S) x28 x29 x30 x31)
        FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC SPR PRES DC DI OB FRM RET FMT ARGS RENDER CALLS LEN CH.
  close_ctxSA F K SPE SP. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA at 1. eapply SysStepF.implF_epost_evtF.
  - eapply (N.note F K SPE RNG d st c m frame slots sv (ac_sp F) A fmt args line []); try eassumption.
    + lia.
    + unfold ARM_STACK_A in ALS. Z.div_mod_to_equations; lia.
    + reflexivity || (unfold zlength; cbn; lia).
    + apply Mem.bytes_at_nil. destruct CS; unfold ARM_STACK_A in ALS; lia.
  - intros [[[] d'] st'] R' ms' (keep & ED & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc' & m' & -> & FCTL & MI & PRIV & FRAM).
    cbn [fst snd] in ED, MI |- *. subst d'.
    pose proof (MD.note_invariants F R' K d st' m' line DC DI MI) as (DC' & DI' & OB').
    rewrite ret_pc_even by (destruct RET as [-> | ->]; vm_compute; first [split;congruence|reflexivity]).
    assert (P : slot_post F K SPE RNG frame slots sv m0 i (d_out_bytes d) (tt,A_nsiteS.vnote_dA false line d) st' R'
      (MS (N.regs F SPE (ac_sp F) (wz ret) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz W.SA_STR_TRUNC_S) (wz i) (wz (V_A F+192+24*i)) (wz W.SA_STR_EMPTY_S) t3 t4 t5 t6)
          fr (wz W.SA_WS_NEXT) fc' None m' (seg_rom psegsAS))).
    { split; [exact keep|]. do 19 eexists. split; [reflexivity|]. cbn [snd].
      split; [exact FCTL|]. split; [exact MI|]. split; [exact PRIV|].
      split; [eapply presFA_trans; eassumption|]. repeat first [assumption|split|lia]. }
    destruct RET as [-> | ->]; [|eapply W.trSA_S5]; apply evtF_done; exact P.
Qed.
Lemma failed i kd a b c e :
  0 <= i < 16 -> 0 <= kd <= 64 ->
  let fmt := FM.FMT_snap_slot_noser in let line := MD.refused i kd in let args := [PL.PA_i (Z.of_N (Z.to_N i));PL.PA_i kd] in
  A_nsiteS.fmt_staticA AddrAS.d___str__33 fmt = true /\
  A_nsiteS.args_staticA [wz i;wz kd;a;b;c;e] args /\ LN.renders fmt args line /\ PL.fp_calls (List.length fmt) fmt args = [] /\
  1 <= zlength line <= 239 /\ Forall (fun ch => 0 <= ch < 256) line.
Proof.
  intros IR KR fmt line args. split; [vm_compute;reflexivity|].
  split; [cbn [args A_nsiteS.args_staticA A_nsiteS.arg_staticA]; rewrite Z2N.id, !unsigned_lit by lia; repeat split; lia|].
  unfold line, MD.refused, MD.position. repeat rewrite <- app_assoc.
  split; [apply LN.line_snap_slot_noser;lia|]. split; [apply LENS.fpc_snap_noserV|].
  split; [apply LENS.snap_noser_lenA|]. repeat first [apply KitFacts.bytes_ok_app | apply KitFacts.bytes_ok_s | apply KitFacts.bytes_ok_udecN | apply KitFacts.bytes_ok_sdecZ | apply KitFacts.bytes_ok_cons; [lia|] | apply KitFacts.bytes_ok_nil].
Qed.
Lemma success i kd stream extra :
  0 <= i < 16 -> 0 <= kd <= 64 ->
  let fmt := FM.FMT_snap_slot in let line := MD.message i kd stream in
  let n := N.of_nat (List.length (MD.accepted stream)) in let h := MD.closed stream in
  let sfx := if MD.truncated stream then s " trunc"%string else [] in
  let args := [PL.PA_i (Z.of_N (Z.to_N i));PL.PA_i kd;PL.PA_lu (Z.of_N n);PL.PA_lu h;PL.PA_s sfx] in
  A_nsiteS.fmt_staticA AddrAS.d___str__34 fmt = true /\
  A_nsiteS.args_staticA [wz i;wz kd;wz (zlength (MD.accepted stream));wz h;wz (W.sfx_strSA (negb (MD.bit stream =? 0)));extra] args /\
  LN.renders fmt args line /\ PL.fp_calls (List.length fmt) fmt args = [] /\ 1 <= zlength line <= 239 /\ Forall (fun ch => 0 <= ch < 256) line.
Proof.
  intros IR KR fmt line n h sfx args.
  assert (N : Z.of_N n = zlength (MD.accepted stream)) by (unfold n,zlength;lia).
  assert (NR : 0 <= Z.of_N n <= 4194304) by (rewrite N;unfold zlength,MD.accepted;rewrite length_firstn;lia).
  assert (HR : 0 <= h < 2^64) by (unfold h,MD.closed,W.ser_hSA;apply Z.mod_pos_bound;lia).
  assert (F : A_nsiteS.strs_hasA (bv_unsigned (wz (W.sfx_strSA (negb (MD.bit stream =? 0))))) sfx = true)
    by (unfold sfx, MD.bit, MD.truncated;destruct (zlength stream <=? 4194304);vm_compute;reflexivity).
  assert (S : zlength sfx <= 16) by (unfold sfx;destruct (MD.truncated stream);vm_compute;discriminate).
  split; [vm_compute;reflexivity|]. split.
  - cbn [args A_nsiteS.args_staticA A_nsiteS.arg_staticA]. rewrite Z2N.id by lia. repeat split; try assumption; rewrite ?unsigned_lit by lia; lia.
  - unfold line, MD.message, MD.reported, MD.position. fold n h sfx. repeat rewrite <- app_assoc.
    split; [apply LN.line_snap_slot;lia|]. split; [apply LENS.fpc_snapV|]. split; [apply LENS.snap_line_lenA|apply LENS.snap_line_bytesA].
Qed.
End Reports.
