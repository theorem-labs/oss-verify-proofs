(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require AdjustAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateDictionaryCallPreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibRepAP ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Section Call.
Context {rc:runConstT}.
Variables (F:actxA)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(LA LB:list(aptrA*Z*Z))(err:word)
 (HA:Z->option Z)(i:N)(hn:Z)(z:zstrm)(ds:deflate_state)(pv hb hid:Z).
Let L:=Driver.A.Sp.LibRepA.bmapA (d_blocks d) LB.
Variables (ra:word)(sp:Z)(gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
 (fr:bvmap 5 word)(fc:bv 32).
Lemma enter :
 actx_siteA F -> fpA F R ->
 MemInvAo (LibRepFullA.librepFullAH HA) HP AI F R d s m c LA LB err ->
 (i<16)%N -> nthN i (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some(ZO_def z ds);h_n:=hn|} ->
 nthN i (pws c) 0=pv -> 0<hid -> HA hid=Some hb -> 0<hb<2^64 ->
 sp<=ac_sp F-32 -> sp mod 16=0 -> ac_sp F-ARM_STACK_A+16384<=sp -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 evtFA psegsAS R
  (fun ms => let '(ds',r):=DeflateApi2.deflateSetHeader_m ds hid in
    Driver.A.Zd.ZdStmtA.zd_retA fr ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ac_lo F+4096)
      (Driver.A.Zd.ZdDeflRepA.blk_ivlsA L (Driver.A.Sp.LibRepA.def_blksA ds)) ZdStmt2A.SETHEADER_STACK_A m r
      (fun mx=>Driver.A.Zd.ZdRepA.srep_defA mx L HA pv z ds') ms)
  (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz pv) (wz hb) a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_deflateSetHeader) fc None m (seg_rom psegsAS)).
Proof.
 intros site fp opened idx slot ptr idpos pin hbpos room aligned deep ret f0.
 pose proof opened as (_ & _ & _ & _ & _ & _ & (_ & (_ & slots) & _) & _).
 pose proof (slots (N.to_nat i) ltac:(lia)) as row.
 rewrite <- !KitFacts.nthN_nth,slot,ptr in row. destruct row as (_ & _ & (b & live & addr & size) & stream).
 pose proof (DeflateDictionaryCallPreA.dsd_callpreSA (LibRepFullA.librepFullAH HA) HP AI F R d s m c LA LB err pv ds b (ac_lo F+4096) sp ra fc
     site fp opened (LibRepAP.pay_arenaA_sub _ _ live) ltac:(lia) ltac:(lia) eq_refl room aligned deep ret f0)
     as ((mi & rt & stk & low & image & hi & upper & align & sh & r2 & frm) & apart & ir & isr & sr & ranges).
 eapply (AdjustAsan.header R L HA m);
     first [exact stream|exact apart|exact idpos|exact pin|exact hbpos|idtac].
 - unfold Driver.A.Zd.ZdStmtA.zd_preA. split;[exact mi|]. split;[exact rt|]. split;[exact stk|].
   split;[unfold ZdStmt2A.SETHEADER_STACK_A,Driver.A.Zd.ZdStmtA.SD_STACK_A in *;lia|].
   split;[exact image|]. split;[exact hi|]. split;[exact upper|]. split;[exact align|]. split;[|exact (conj r2 frm)].
   unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegsAS m _ _ _ _);[| | | | |exact sh];
       unfold ZdStmt2A.SETHEADER_STACK_A,Driver.A.Zd.ZdStmtA.SD_STACK_A in *;lia.
 - unfold Driver.A.Zd.ZdStmtA.zd_fpA. split;[exact ir|]. split;[exact isr|]. split;[|exact ranges].
   eapply ExecF.rng_sub;[exact sr| |];unfold ZdStmt2A.SETHEADER_STACK_A,Driver.A.Zd.ZdStmtA.SD_STACK_A;lia.
Qed.
End Call.
