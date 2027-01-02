(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAccessAU DriverAstrDefHeaderFrameAU DriverAstrDefHeaderHeldAU DriverAstrInflateHeaderLocalKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderHeldAU DriverAstrDefHeaderFrameAU DriverAstrDefHeaderAccessAU DriverAstrInflateHeaderLocalKeepAU HeaderHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel.
Section Payload.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Let fresh:=pre++[(key,hb-16,96)]. Let all:=pre++(key,hb-16,96)::la.
Definition owned R d s m c :=
 MemInvAo LR HP AI G R d s m c all lb er /\ LR m before (pws c) la lb /\ arena_blocks_ofA before la /\
 d_h d=d_h before /\ d_t d=d_t before /\ d_blocks d=d_blocks before /\
 d_arena d=DriverAstrDefHeaderHeldAU.allocated fresh++d_arena before /\
 B.src13 d c (M.index r) (M.number r) (M.stream r) (M.state r) pv (wz(M.number r)) /\
 fpA F R /\ B.frame13 F FB sv (wz(M.original r)) m /\ dfkA FB m /\
 presFA AI G (winArmSAU F FB) m0 m /\ B.room13 d0 21 d.
Lemma stored R d s m mx c : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> owned R d s m c ->
 munch [(hb,hb+80);(sp+64,sp+96)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> owned R d s mx c.
Proof.
 intros ctx top fake (opened & orig & mapped & hh & ht & hbl & ha & src & fp & ((lo & mid & df) & hn) & fk & hist & room) mu mono valid.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 assert (wide:munch [(hb,hb+80);(sp+64,sp+96)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia. }
 destruct (DriverAstrDefHeaderHeldAU.keep F FB R s m mx key hb pre la lb before d c er ctx top site opened orig mapped hh ht hbl ha wide mono valid) as (orig' & opened').
 destruct (DriverAstrDefHeaderFrameAU.keep F FB R d s m mx c key hb pre la lb er lo mid sv ctx top fake opened df fk mu mono) as ((lo' & df') & fk' & pres).
 pose proof (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb pre la lb er ctx top opened 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & below & _).
 assert (hn':rw_cells psegsAUS mx (sp+112) [C8(wz(M.original r))]).
 { eapply rw_cells_transport;[exact hn|exact mu|exact mono|]. cbn [disjoint_from cells_size csize]. unfold sp in *;repeat split;first [right;lia|exact I]. }
 unfold owned. split;[exact opened'|]. split;[exact orig'|]. split;[exact mapped|]. split;[exact hh|]. split;[exact ht|].
 split;[exact hbl|]. split;[exact ha|]. split;[exact src|]. split;[exact fp|].
 split;[split;[now exists lo',mid|exact hn']|]. split;[exact fk'|]. split;[eapply B.presFA_trans13;[exact hist|exact pres]|exact room].
Qed.
Lemma operand R d dx s m mx c cx : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> owned R d s m c ->
 MemInvAo LR HP AI G R dx s mx cx all lb er -> d_h dx=d_h d -> d_t dx=d_t d -> d_blocks dx=d_blocks d ->
 d_arena dx=d_arena d -> pws cx=pws c -> B.frame13 F FB sv (wz(M.original r)) mx -> dfkA FB mx ->
 presFA AI G (winArmSAU F FB) m mx -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 0 d dx -> dinv dx ->
 munch (DriverAstrInflateHeaderLocalKeepAU.area F 64) m mx -> wmono psegsAUS m mx -> owned R dx s mx cx.
Proof.
 intros ctx top fake (opened & orig & mapped & hh & ht & hbl & ha & src & fp & _ & _ & hist & (room & gz & mf & _))
  next handles table blocks arena words fr fk pres step di mu mono.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _). pose proof next as (_ & _ & _ & _ & _ & heap' & _).
 pose proof (DriverAstrInflateHeaderLocalKeepAU.baseline_at 64 ltac:(lia) F FB R s all lb m mx ctx top site heap mu mono before (pws c) la
  ltac:(intros k kin;unfold all;apply in_or_app;right;now right) orig mapped heap') as orig'.
 unfold owned. split;[exact next|]. split;[now rewrite words|]. split;[exact mapped|]. split;[congruence|]. split;[congruence|].
 split;[congruence|]. split;[congruence|]. split;[unfold B.src13 in *;now rewrite handles,words|]. split;[exact fp|].
 split;[exact fr|]. split;[exact fk|]. split;[eapply B.presFA_trans13;[exact hist|exact pres]|].
 split;[exact room|]. split;[exact gz|]. split;[|exact di]. replace 21 with (21+0) by lia.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA;[exact mf|exact step|lia|lia].
Qed.
End Payload.
