(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderExtraStartA DefHeaderGrantA DefHeaderPayloadA DefHeaderSpillA DefHeaderScalarA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module M:=DefHeaderModel.
Definition returned : Z := addr! (AddrAS.f_dsl_step+0x5574).
Section Enter.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem)(ptr w:Z).
Let sp:=ac_s1 F. Let blocks:=(key,hb-16,96)::la.
Hypotheses (ctx:actx_okA F)(top:ac_sp F=sp+SA_DS_FRAME)(fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024))
 (held:DefHeaderPayloadA.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c).
Variables (s7 s10 rx t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Definition post := DefHeaderGrantA.post F FB R d s m c blocks lb er w (wz returned) (wz(ac_sp F)) (wz sp)
  (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(hb+68)) (wz pv) (wz ptr) (wz hb) (wz(M.rewound r)) (wz w) (wz SHB) fr fc.
Definition start := MS (mkR rx (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp) (wz ptr)
 a1 a2 a3 a4 a5 a6 a7 (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(hb+68)) (wz pv) s7 (wz hb) (wz(M.rewound r)) s10 (wz SHB)
 t3 t4 t5 t6) fr (wz DefHeaderExtraStartA.take_return) fc None m (seg_rom psegsAS).
Lemma allocate : 0<=w<=256 -> rw_cells psegsAS m (sp+104) [C8(wz w)] ->
  DefHeaderScalarA.saved F m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
 implMDA R (DslPrimD.dsl_zalloc (amallocD resv) DslZlib.Lz (Z.to_N w) d) s post start.
Proof.
 intros cap width saved reserve. unfold DefHeaderScalarA.saved in saved.
 destruct (DefHeaderSpillA.access F FB d0 m0 sv r pv key hb before [] la lb er R s d c m ctx top held 104 ltac:(lia))
  as (_ & _ & range & align & low & high & valid).

 pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & fp & _ & _ & _ & _ & _ & _ & di).
 apply B.implMDA_prefix13. unfold start,post,DefHeaderExtraStartA.take_return,returned in *. fold sp in width,range,align,low,high |- *.
 do 3 zstep. brF_f B0. try clear B0. do 4 zstep. apply ExecF.evtF_done.
 eapply (DefHeaderGrantA.call resv F FB R d s m c blocks lb er w);eassumption.
Qed.
End Enter.
