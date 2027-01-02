(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ObjectNoteA ObjectMessagesA SnapshotNoteA SA_V6_SUB6_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_printf_core_common.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
Module N := ObjectNoteA.
Module S := SnapshotNoteA.
Module O := SA_V6_SUB6_walk.
Module T := ObjectMessagesA.
Section Report.
Context {rc:runConstT}.
Lemma negative F K SPE R d st c m k s sv m0 A fmt args line ra
    x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x20 x27 x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F R -> MemInvAc LR HP AI F R d st m c -> sprivSA F SPE k s sv m ->
  presFA AI F (winFSA F SPE) m0 m -> dconstSA K d -> d_out_bytes d+239<2^63 -> d_n_fail d+2<2^63 -> frm0 fc ->
  T.cert A fmt args [x12;x13;x14;x15;x16;x17] line ->
  (ra=SA_K_R_SHORT \/ ra=SA_FAIL_TAIL \/ ra=O.SA_WO_R_KIND \/ ra=O.SA_WO_R_NOSER) ->
  ImplA.implMDA R (N.report d line false) st (N.post F K SPE R k s sv m0)
    (MS (S.regs F SPE (ac_sp F) (wz ra) x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 x19 x20 (wz 1) x27 x28 x29 x30 x31) FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC PRIV PR DC OB NF FRM (FMT & ARGS & REN & CALLS & LEN & BY) back.
  assert (RA : 0<=ra<2^64 /\ ra mod 2=0) by (destruct back as [-> | [-> | [-> | ->]]];vm_compute;repeat split;congruence).
  close_ctxSA F K SPE SP. unfold ATOP_MIN in AL. unfold ARM_STACK_A in ALS.
  eapply (N.note F K SPE R d st c m k s sv m0 (ac_sp F) A fmt args line [] false ra);
    first [assumption|exact (proj1 RA)|exact (proj2 RA)|solve [lia]|idtac].
  - Z.div_mod_to_equations;lia.
  - unfold zlength;cbn;lia.
  - apply F_printf_core_common.bytes_at_nil;lia.
  - intros. destruct back as [-> | [-> | [-> | ->]]];first [assumption|apply trSA_Rshort;assumption|eapply O.trSA_O4;[auto|assumption]].
Qed.

Lemma full F K SPE R d st c m k s sv m0 i kw wn wh n h trunc ok ra
    x5 x6 x7 x19 x20 x27 x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F R -> MemInvAc LR HP AI F R d st m c -> sprivSA F SPE k s sv m ->
  presFA AI F (winFSA F SPE) m0 m -> dconstSA K d -> d_out_bytes d+239<2^63 -> d_n_fail d+2<2^63 -> frm0 fc ->
  0<=i<256 -> 0<=kw<256 -> 0<=wn<2^32 -> 0<=wh<2^64 -> 0<=Z.of_N n<2^64 -> 0<=h<2^64 ->
  (ra=O.SA_WO_R_LINEF /\ ok=false \/ ra=O.SA_WO_R_LINE /\ ok=(h=?wh) /\ x19=wz wh /\ x20=wz h) ->
  bytes_at psegsAS m (ac_sp F-16) (u64s [wz (T.W.sfx_strSA trunc);wz (O.pf_strSA ok)]) ->
  ImplA.implMDA R (N.report d (T.full i kw wn wh n h trunc ok) ok) st (N.post F K SPE R k s sv m0)
    (MS (S.regs F SPE (ac_sp F-16) (wz ra) x5 x6 x7 (wz (V_A F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d___str__26)
       (wz i) (wz kw) (wz wn) (wz wh) (wz (Z.of_N n)) (wz h) x19 x20 (wz 1) x27 x28 x29 x30 x31) FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC PRIV PR DC OB NF FRM I K' V H L B back words.
  destruct (T.full_cert i kw wn wh n h trunc ok I K' V H L B) as (FMT & ARGS & REN & CALLS & LEN & BY).
  assert (RA : 0<=ra<2^64 /\ ra mod 2=0) by (destruct back as [[-> _]|[-> _]];vm_compute;repeat split;congruence).
  close_ctxSA F K SPE SP.
  eapply (N.note F K SPE R d st c m k s sv m0 (ac_sp F-16) _ _ _ _ [wz (T.W.sfx_strSA trunc);wz (O.pf_strSA ok)] ok ra);
    first [eassumption|exact (proj1 RA)|exact (proj2 RA)|solve [lia]|idtac].
  - Z.div_mod_to_equations;lia.
  - unfold zlength;cbn;lia.
  - intros. destruct back as [(-> & ->) | (-> & -> & -> & ->)];[apply O.trSA_O5|apply O.trSA_O6];assumption.
Qed.
End Report.
