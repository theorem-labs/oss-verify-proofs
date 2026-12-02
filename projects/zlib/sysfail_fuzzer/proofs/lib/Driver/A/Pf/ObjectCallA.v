(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ObjectReturnA ObjectFrameA SA_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
Import ListNotations.
Local Open Scope Z_scope.
Module A := ObjectReturnA.
Module B := A.B.
Module D := A.D.
Module O := A.O.
Module S := A.S.
Module N := A.N.
Section Call.
Context {rc:runConstT}.
Lemma live (call:D.serialize) F K SPE R d st c m k slots sv m0 i kw p n wh b2 b3 b4 b5
    x5 x6 x7 x17 x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F R -> MemInvAc LR HP AI F R d st m c -> sprivSA F SPE k slots sv m -> presFA AI F (winFSA F SPE) m0 m ->
  dinv d -> dconstSA K d -> d_out_bytes d+239<2^63 -> d_n_fail d+2<2^63 -> frm0 fc ->
  0<=i<16 -> 0<=kw<256 -> kw<>0 -> nth_error (mv_h c) (Z.to_nat i)=Some (kw,p,n) ->
  0<=wh<2^64 -> 0<=b2<256 -> 0<=b3<256 -> 0<=b4<256 -> 0<=b5<256 ->
  rw_cells psegsAS m (ac_sp F+8) [C8 (wz wh);C8 (wz kw)] ->
  rw_cells psegsAS m (ac_sp F+24) [C8 (wz (256*b3));C8 (wz b2)] -> rw_cells psegsAS m (ac_sp F+56) [C8 (wz i)] ->
  rw_cells psegsAS m (ac_sp F+SA_TR_SER) (SA_ser_callS.serSA_cells fnv_basis 0 0) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (B.selected d i kw (b2+256*b3+65536*b4+16777216*b5) wh) st (N.post F K SPE R k slots sv m0)
    (MS (S.regs F SPE (ac_sp F) (wz O.SA_WO_R_SER) x5 x6 x7 (wz kw) (wz p) (wz n) (wz (ac_sp F+SA_TR_SER))
      (wz kw) (wz kw) (wz wh) x17 (wz kw) (wz (256*b5)) (wz 1) (wz b4) x28 x29 x30 x31) FR (wz SA_DSL_SERIALIZE) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC PRIV PR DI DC OB NF FRM IR KR NZ LOOK WR B2 B3 B4 B5 Z8 Z24 Z56 INIT.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix; eapply evtF_cut.
  { eapply (call F K SPE R d st m k slots sv c i kw p n);try eassumption. right;reflexivity. }
  intros ms (r & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m' & -> & FRM' & (c' & MC') & PRIV' & PR' & CASE).
  rewrite ret_pc_even by (vm_compute;first [split;congruence|reflexivity]). apply evtF_done. unfold B.selected.
  fold (D.object i d) in CASE |- *. fold D.value in CASE |- *.
  set (val:=D.value d (h_p (D.object i d)) (h_n (D.object i d))) in *.
  assert (slots' : presFA AI F (SA_ser_callS.winSerSA F) m m').
  { destruct val;[exact (proj1 (proj2 CASE))|]. eapply presFA_weaken;[exact (proj2 CASE)|intros a W;left;exact W]. }
  eapply (A.after F K SPE R d st c' m' k slots sv m0 i kw wh b2 b3 b4 b5 r val);
    first [eassumption|eapply presFA_trans;[exact PR|exact PR']|eapply (ObjectFrameA.saved F K SPE m m');[exact SP|exact slots'|lia|cbn;lia|eassumption]|lia|idtac].
  destruct val;[destruct CASE as (-> & _ & words);split;[reflexivity|exact words]|exact (proj1 CASE)].
Qed.
End Call.
