(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderCrcA DefHeaderSpillA DefHeaderPayloadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module P:=DefHeaderPayloadA.
Definition returned:Z:=addr! (AddrAS.f_dsl_step+0x5538).
Definition take_entry:Z:=addr! (AddrAS.f_dsl_step+0x5544).
Definition take_return:Z:=addr! (AddrAS.f_dsl_step+0x5558).
Definition name_entry:Z:=addr! (AddrAS.f_dsl_step+0x55c8).
Section Start.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let sp:=ac_s1 F.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before [] la lb er).
Hypotheses (ctx:actx_okA F)(top:ac_sp F=sp+SA_DS_FRAME)
 (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024))(held:O R d s m c).
Variables (s7 s10 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation pc := (DefHeaderCrcA.point F FB r pv hb s7 s10 fr fc).
Variable Q:machine_state->Prop.
Local Ltac keep_at off :=
 lazymatch goal with |- evtFA _ _ _ (MS _ _ _ _ _ ?mx _) =>
 destruct (DefHeaderSpillA.kept F FB d0 m0 sv r pv key hb before [] la lb er R s d c m ctx top fake held off mx ltac:(lia)
   ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as (owned & header & stack)
 end.
Lemma select (bit:bool) :
 (forall mx,O R d s mx c -> rw_cells psegsAS mx (sp+80) [C8(wz(hb+32))] ->
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAS m hb cs -> rw_cells psegsAS mx hb cs) ->
 (forall j w,j+8<=80 \/ 88<=j -> rw_cells psegsAS m (sp+j) [C8 w] -> rw_cells psegsAS mx (sp+j) [C8 w]) ->
 evtFA psegsAS R Q (pc ra t0 t1 t2 (wz(Z.b2z bit)) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
       (if bit then take_entry else name_entry) mx)) ->
 evtFA psegsAS R Q (pc ra t0 t1 t2 (wz(Z.b2z bit)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 returned m).
Proof.
 intros continue. destruct (DefHeaderSpillA.access F FB d0 m0 sv r pv key hb before [] la lb er R s d c m ctx top held 80 ltac:(lia))
   as (old & cell & zone & align & low & high & valid).
 pose proof (munch_refl [(sp+80,sp+80+8)] m) as mu. pose proof (wmono_refl psegsAS m) as mono.
 unfold DefHeaderCrcA.point,returned,take_entry,name_entry in *. fold sp in cell,zone,align,low,high,continue |- *.
 do 2 zstep. keep_at 80. destruct bit;zstep.
 - try brF_f B. apply continue;eassumption.
 - try brF_t0 B. apply continue;eassumption.
Qed.
Lemma take :
 (forall mx,O R d s mx c -> rw_cells psegsAS mx (sp+64) [C8(wz (M.rewound r))] ->
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAS m hb cs -> rw_cells psegsAS mx hb cs) ->
 (forall j w,j+8<=64 \/ 64+8<=j -> rw_cells psegsAS m (sp+j) [C8 w] -> rw_cells psegsAS mx (sp+j) [C8 w]) ->
 evtFA psegsAS R Q (MS (mkR (wz take_return) (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp) (wz(V_A F)) (wz 256) (wz(sp+104)) a3 a4 a5 a6 a7
      (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(hb+68)) (wz pv) s7 (wz hb) (wz(M.rewound r)) s10 (wz SHB)
       t3 t4 t5 t6) fr (wz AddrAS.f_dsl_take) fc None mx (seg_rom psegsAS))) ->
 evtFA psegsAS R Q (pc ra t0 t1 t2 (wz 1) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 take_entry m).
Proof.
 intros continue. destruct (DefHeaderSpillA.access F FB d0 m0 sv r pv key hb before [] la lb er R s d c m ctx top held 64 ltac:(lia))
   as (old & cell & zone & align & low & high & valid).
 pose proof (munch_refl [(sp+64,sp+64+8)] m) as mu. pose proof (wmono_refl psegsAS m) as mono.
 unfold DefHeaderCrcA.point,take_entry,take_return in *. fold sp in cell,zone,align,low,high,continue |- *.
 zstep. keep_at 64. do 4 zstep. apply continue;eassumption.
Qed.
End Start.
