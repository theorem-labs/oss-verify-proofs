(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrSnapshotFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotWalkAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotModelAU DriverAstrSnapshotNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SnapshotReport.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA.
Module PL := SAU_VNoteSite.PL.
Module FM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module LN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module LENS := SnapshotReport.
Module MD := SnapshotModelAU.
Module W := SnapshotWalkAU.
Module N := DriverAstrSnapshotNoteAU.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Section Reports.
Context {rc : runConstT}.
Definition slot_post F K SPE R0 slots sv m0 i ob (r : unit * DS) (st : PStateA) R ms : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R /\ exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 extra t3 t4 t5 t6 fr fc m,
    ms = MS (N.regs F SPE (ac_sp F) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz i) (wz (V_A F+192+24*i)) extra t3 t4 t5 t6)
      fr (wz W.AU_TR_VSNX) fc None m (seg_rom psegsAUS) /\ frm0 fc /\ MemInvA DriverAstrRepAU.rep HP AI F R (snd r) st m /\
    sprivSAU F SPE slots sv m /\ presFA AI F (winFSAU F SPE) m0 m /\ dconstSAU K (snd r) /\ dinv (snd r) /\ d_out_bytes (snd r) <= ob+239.

Lemma note F K SPE RNG d st c m slots sv m0 i A fmt args line ret
    x5 x6 x7 x12 x13 x14 x15 x16 x17 extra x28 x29 x30 x31 FR fc :
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc DriverAstrRepAU.rep HP AI F RNG d st m c -> sprivSAU F SPE slots sv m ->
  presFA AI F (winFSAU F SPE) m0 m -> dconstSAU K d -> dinv d -> d_out_bytes d + 239 < 2^63 -> frm0 fc ->
  ret = W.AU_TR_VSNX \/ ret = W.AU_TR_VSNU ->
  SAU_VNoteSite.vnote_fmtSAU A fmt = true -> SAU_VNoteSite.vnote_argsSAU [x12;x13;x14;x15;x16;x17] args ->
  LN.renders fmt args line -> PL.fp_calls (List.length fmt) fmt args = [] ->
  1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line d) st
    (slot_post F K SPE RNG slots sv m0 i (d_out_bytes d))
    (MS (N.regs F SPE (ac_sp F) (wz ret) x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 (wz i) (wz (V_A F+192+24*i)) extra x28 x29 x30 x31)
        FR (wz SAU_DSL_VNOTE) fc None m (seg_rom psegsAUS)).
Proof.
  intros SP FP MC SPR PRES DC DI OB FRM RET FMT ARGS RENDER CALLS LEN CH.
  close_ctxSAU F K SPE SP. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA at 1. eapply SysStepF.implF_epost_evtF.
  - eapply (N.note F K SPE RNG d st c m slots sv (ac_sp F) A fmt args line []); try eassumption.
    + lia.
    + unfold ARM_STACK_A in ALS. Z.div_mod_to_equations; lia.
    + reflexivity || (unfold zlength; cbn; lia).
    + apply Mem.bytes_at_nil. destruct CS; unfold ARM_STACK_A in ALS; lia.
  - intros [[[] d'] st'] R' ms' (keep & ED & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc' & m' & -> & FCTL & MI & PRIV & FRAM).
    cbn [fst snd] in ED, MI |- *. subst d'.
    pose proof (DriverAstrSnapshotFactsAU.note_invariants F R' K d st' m' line DC DI MI) as (DC' & DI' & OB').
    rewrite ret_pc_even by (destruct RET as [-> | ->]; vm_compute; first [split;congruence|reflexivity]).
    assert (P : slot_post F K SPE RNG slots sv m0 i (d_out_bytes d) (tt,SAU_VNoteSite.vnote_dSAU false line d) st' R'
      (MS (N.regs F SPE (ac_sp F) (wz ret) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz i) (wz (V_A F+192+24*i)) extra t3 t4 t5 t6)
          fr (wz W.AU_TR_VSNX) fc' None m' (seg_rom psegsAUS))).
    { split; [exact keep|]. do 20 eexists. split; [reflexivity|]. cbn [snd].
      split; [exact FCTL|]. split; [exact MI|]. split; [exact PRIV|].
      split; [eapply presFA_trans; eassumption|]. repeat first [assumption|split|lia]. }
    destruct RET as [-> | ->]; [|eapply W.AU_tr_VSNJ]; apply evtF_done; exact P.
Qed.
Lemma failed i kd a b c e :
  0 <= i < 16 -> 0 <= kd <= 64 ->
  let fmt := FM.FMT_snap_slot_noser in let line := MD.refused i kd in let args := [PL.PA_i (Z.of_N (Z.to_N i));PL.PA_i kd] in
  SAU_VNoteSite.vnote_fmtSAU AddrAUS.d___str__33 fmt = true /\
  SAU_VNoteSite.vnote_argsSAU [wz i;wz kd;a;b;c;e] args /\ LN.renders fmt args line /\ PL.fp_calls (List.length fmt) fmt args = [] /\
  1 <= zlength line <= 239 /\ Forall (fun ch => 0 <= ch < 256) line.
Proof.
  intros IR KR fmt line args. split; [vm_compute;reflexivity|].
  split; [cbn [args SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU]; rewrite Z2N.id, !unsigned_lit by lia; repeat split; lia|].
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
  SAU_VNoteSite.vnote_fmtSAU AddrAUS.d___str__34 fmt = true /\
  SAU_VNoteSite.vnote_argsSAU [wz i;wz kd;wz (zlength (MD.accepted stream));wz h;wz (W.au_sfx_str (MD.bit stream));extra] args /\
  LN.renders fmt args line /\ PL.fp_calls (List.length fmt) fmt args = [] /\ 1 <= zlength line <= 239 /\ Forall (fun ch => 0 <= ch < 256) line.
Proof.
  intros IR KR fmt line n h sfx args.
  assert (N : Z.of_N n = zlength (MD.accepted stream)) by (unfold n,zlength;lia).
  assert (NR : 0 <= Z.of_N n <= 4194304) by (rewrite N;unfold zlength,MD.accepted;rewrite length_firstn;lia).
  assert (HR : 0 <= h < 2^64) by (unfold h,MD.closed,W.obj_closeA;apply Z.mod_pos_bound;lia).
  assert (F : SAU_VNoteSite.vnote_strSAU (bv_unsigned (wz (W.au_sfx_str (MD.bit stream)))) sfx = true)
    by (unfold sfx, MD.bit, MD.truncated;destruct (zlength stream <=? 4194304);vm_compute;reflexivity).
  assert (S : zlength sfx <= 16) by (unfold sfx;destruct (MD.truncated stream);vm_compute;discriminate).
  split; [vm_compute;reflexivity|]. split.
  - cbn [args SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU]. rewrite Z2N.id by lia. repeat split; try assumption; rewrite ?unsigned_lit by lia; lia.
  - unfold line, MD.message, MD.reported, MD.position. fold n h sfx. repeat rewrite <- app_assoc.
    split; [apply LN.line_snap_slot;lia|]. split; [apply LENS.fpc_snapV|]. split; [apply LENS.snap_line_lenA|apply LENS.snap_line_bytesA].
Qed.
End Reports.
