(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderClearA DefHeaderScalarA DefHeaderByteDriverA DefHeaderPayloadA
 DefHeaderEditA DefHeaderAccessA DefHeaderLayoutA DefHeaderWritesA HeaderCellsA HeaderFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module P:=DefHeaderPayloadA. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Definition returned:Z:=addr! (AddrAS.f_dsl_step+0x5514).
Definition extra:Z:=addr! (AddrAS.f_dsl_step+0x5530).
Definition shadow_slot:Z:=72.
Section Crc.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem)(text:bool)(time:Z)(os xf:N)(bit:bool).
Variables (s7 s10 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let sp:=ac_s1 F. Let value:=Z.b2z bit.
Definition point rx i0 i1 i2 y0 y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 pc mx :=
 MS (mkR rx (wz sp) (wz(ac_gp F)) (wz RATP_A) i0 i1 i2 (wz(ac_sp F)) (wz sp) y0 y1 y2 y3 y4 y5 y6 y7
  (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(hb+68)) (wz pv) s7 (wz hb) (wz(M.rewound r)) s10 (wz SHB) z3 z4 z5 z6) fr (wz pc) fc None mx (seg_rom psegsAS).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Lemma store (Q:machine_state->Prop): actx_okA F -> ac_sp F=sp+SA_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> O R d s m c ->
 DefHeaderScalarA.saved F m -> DefHeaderByteDriverA.saved_mark F r m ->
 rw_cells psegsAS m hb (L.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0) ->
 (forall mx y11,O R d s mx c -> DefHeaderScalarA.saved F mx -> DefHeaderByteDriverA.saved_mark F r mx ->
 rw_cells psegsAS mx (sp+shadow_slot) [C8(wz(shadow_of(hb+68)))] ->
 rw_cells psegsAS mx hb (L.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 value) ->
 evtFA psegsAS R Q (point ra t0 t1 t2 (wz value) y11 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 extra mx)) ->
 evtFA psegsAS R Q (DefHeaderClearA.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) s7 (wz hb) s10 fr fc (M.rewound r)
     ra t0 t1 t2 (wz value) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 returned m).
Proof.
 intros ctx top fake held pin mark orig go. pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & (stack & _) & _).
 pose proof (DefHeaderAccessA.field F FB R d s m c key hb pre la lb er ctx top opened 68 4 ltac:(lia) ltac:(lia) ltac:(lia))
   as (pos & below & align & high & salign & shbound & apart & read & szone & zone & mi).
 set (cs:=L.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0).
 set (prefix:=firstn 13 cs). set (tail:=skipn 14 cs). pose proof (HeaderCellsA.rw_cells_atA m hb cs orig 13 (C4(wz 0)) tail eq_refl) as old.
 change (rw_cells psegsAS m (hb+68) [C4(wz 0)]) in old.
 assert (closed:MemInvAc LR HP AI (arm_ctxA F FB) R d s m c) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff;do 3 eexists;exact opened).
 destruct (HeaderFrameA.word_slot F FB R d s m c 72 ctx top closed ltac:(lia)) as (w & previous).
 pose proof ctx as (_ & floor & depth & ceiling & bound & _ & _ & reach & _).
 assert (slot_range:rng R (sp+72) 8) by (eapply ExecF.rng_sub;[exact stack| |];unfold sp,ARM_STACK_A,SA_DS_FRAME in *;lia).
 unfold DefHeaderClearA.point,returned,point,extra in *.
 eapply (DefHeaderWritesA.crc Q R m fr fc hb sp value (wz 0) w);
   first [exact below|exact align|exact salign|exact mi|exact old|exact previous|exact zone|exact slot_range|exact apart|exact shbound|exact read|exact szone|solve [unfold sp in *;lia]|solve [unfold value;destruct bit;cbn;lia]|idtac].
 intros mx y11 mu mono valid updated pinned.
 assert (writes:munch [(hb+68,hb+68+4);(sp+64,sp+88)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia. }
 destruct (DefHeaderEditA.field F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx
   prefix [C4(wz 0)] [C4(wz value)] tail ctx top fake held ltac:(cbn;lia) ltac:(change (80<=80);lia) eq_refl orig writes mono valid updated) as (held' & layout).


 apply go;[exact held'|exact I|exact I|exact pinned|exact layout].
Qed.
End Crc.
