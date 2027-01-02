(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SnapshotModelA SnapshotNoteA SA_Vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import ListNotations.
Local Open Scope Z_scope.
Module N := SnapshotNoteA.
Module W := SA_V_stmts.
Module PL := A_nsiteS.PL.
Section Note.
Context {rc:runConstT}.
Definition post F K SPE R k s sv m0 (r:bool*DS) st R' ms' :=
  W.chk_midSA LR HP AI F SPE R k s sv m0 r st R' ms' /\ dconstSA K (snd r).
Definition report (d:DS) (line:list Z) (ok:bool) :=
  DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line) (fun _=>DslMonad.retD ok) d.
Lemma note F K SPE R d st c m k s sv m0 sp A fmt args line stw (ok:bool) ra
    x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x20 x27 x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F R -> MemInvAc LR HP AI F R d st m c -> sprivSA F SPE k s sv m ->
  presFA AI F (winFSA F SPE) m0 m -> dconstSA K d -> d_out_bytes d+239<2^63 -> d_n_fail d+2<2^63 ->
  frm0 fc -> ac_sp F-16<=sp<=ac_sp F -> sp mod 16=0 -> zlength stw<=2 -> bytes_at psegsAS m sp (u64s stw) ->
  A_nsiteS.fmt_staticA A fmt=true -> A_nsiteS.args_staticA ([x12;x13;x14;x15;x16;x17]++stw) args ->
  Printf_lines.renders fmt args line -> PL.fp_calls (length fmt) fmt args=[] ->
  1<=zlength line<=239 -> Forall (fun b=>0<=b<256) line -> 0<=ra<2^64 -> ra mod 2=0 ->
  (forall R' Q fr' fc' m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    evtF psegsAS R' Q (MS (N.regs F SPE (ac_sp F) (wz ra) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 (wz 1) x27 t3 t4 t5 t6) fr'
      (wz (if ok then SA_JOIN else SA_FAIL_TAIL)) fc' None m' (seg_rom psegsAS)) ->
    evtF psegsAS R' Q (MS (N.regs F SPE sp (wz ra) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 (wz 1) x27 t3 t4 t5 t6) fr'
      (wz ra) fc' None m' (seg_rom psegsAS))) ->
  ImplA.implMDA R (report d line ok) st (post F K SPE R k s sv m0)
    (MS (N.regs F SPE sp (wz ra) x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 x19 x20 (wz 1) x27 x28 x29 x30 x31) FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC SPR PR DC OB NF FRM depth align stlen stack fmtok argok render calls len chars RA EVEN tail.
  unfold report. eapply SA_Vnote.implMDA_bindDnSA.
  - eapply (N.note F K SPE R d st c m k s sv sp A fmt args line stw);eassumption.
  - intros [] d' st' R' ms' (FK & ED & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m' & -> & fctl & MI' & SPR' & PRES).
    cbn [snd] in ED,MI' |- *. apply SA_Vnote.implMDA_retDnSA;rewrite ret_pc_even by assumption. apply tail. apply evtF_done.
    assert (DC' : dconstSA K d' /\ d_n_fail d'+2<2^63).
    { rewrite ED. unfold A_nsiteS.vnote_dA. destruct (d_terse d);[|destruct (262144 <? _)]. all:split;[exact DC|exact NF]. }
    split;[|exact (proj1 DC')]. split;[exact FK|].
    exists (wz ra),t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,x19,x20,x27,t3,t4,t5,t6,fr',fc',m'.
    split;[reflexivity|]. split;[exact fctl|]. split;[exact MI'|]. split;[exact SPR'|]. split;[eapply presFA_trans;eassumption|exact (proj2 DC')].
Qed.
End Note.
