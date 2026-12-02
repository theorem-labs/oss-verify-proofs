(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderCrcAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderCrcAU DriverAstrDefHeaderSpillAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU.
Definition returned:Z:=addr! (AddrAUS.f_dsl_step+0x2224).
Definition take_entry:Z:=addr! (AddrAUS.f_dsl_step+0x2230).
Definition take_return:Z:=addr! (AddrAUS.f_dsl_step+0x2244).
Definition name_entry:Z:=addr! (AddrAUS.f_dsl_step+0x22bc).
Section Start.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let sp:=ac_s1 F.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before [] la lb er).
Hypotheses (ctx:actx_okA F)(top:ac_sp F=sp+SAU_DS_FRAME)
 (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024))(held:O R d s m c).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation pc := (DriverAstrDefHeaderCrcAU.point F FB r pv hb fr fc).
Variable Q:machine_state->Prop.
Local Ltac keep_at off :=
 lazymatch goal with |- evtFA _ _ _ (MS _ _ _ _ _ ?mx _) =>
 destruct (DriverAstrDefHeaderSpillAU.kept F FB d0 m0 sv r pv key hb before [] la lb er R s d c m ctx top fake held off mx ltac:(lia)
   ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as (owned & header & stack)
 end.
Lemma select (bit:bool) :
 (forall mx,O R d s mx c -> rw_cells psegsAUS mx (sp+80) [C8(wz(hb+32))] ->
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) ->
 (forall j w,j+8<=80 \/ 88<=j -> rw_cells psegsAUS m (sp+j) [C8 w] -> rw_cells psegsAUS mx (sp+j) [C8 w]) ->
 evtFA psegsAUS R Q (pc ra t0 t1 t2 (wz(Z.b2z bit)) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
       (if bit then take_entry else name_entry) mx)) ->
 evtFA psegsAUS R Q (pc ra t0 t1 t2 (wz(Z.b2z bit)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 returned m).
Proof.
 intros continue. destruct (DriverAstrDefHeaderSpillAU.access F FB d0 m0 sv r pv key hb before [] la lb er R s d c m ctx top held 80 ltac:(lia))
   as (old & cell & zone & align & low & high & valid).
 pose proof (munch_refl [(sp+80,sp+80+8)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 unfold DriverAstrDefHeaderCrcAU.point,returned,take_entry,name_entry in *. fold sp in cell,zone,align,low,high,continue |- *.
 do 2 zstep. keep_at 80. destruct bit;zstep.
 - try brF_f B. apply continue;eassumption.
 - try brF_t0 B. apply continue;eassumption.
Qed.
Lemma take :
 (forall mx,O R d s mx c -> rw_cells psegsAUS mx (sp+104) [C8(wz 0)] ->
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) ->
 (forall j w,j+8<=104 \/ 104+8<=j -> rw_cells psegsAUS m (sp+j) [C8 w] -> rw_cells psegsAUS mx (sp+j) [C8 w]) ->
 evtFA psegsAUS R Q (MS (mkR (wz take_return) (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp) (wz(V_A F)) (wz 256) (wz(sp+104)) a3 a4 a5 a6 a7
      (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(M.rewound r)) (wz pv) (wz hb) (wz(V_A F)) (wz SHB) (wz(V_A F))
       t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_take) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (pc ra t0 t1 t2 (wz 1) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 take_entry m).
Proof.
 intros continue. destruct (DriverAstrDefHeaderSpillAU.access F FB d0 m0 sv r pv key hb before [] la lb er R s d c m ctx top held 104 ltac:(lia))
   as (old & cell & zone & align & low & high & valid).
 pose proof (munch_refl [(sp+104,sp+104+8)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 unfold DriverAstrDefHeaderCrcAU.point,take_entry,take_return in *. fold sp in cell,zone,align,low,high,continue |- *.
 zstep. keep_at 104. do 4 zstep. apply continue;eassumption.
Qed.
End Start.
