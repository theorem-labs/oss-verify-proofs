(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderInputAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderInputAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateResetBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel.
Section Byte.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let all:=pre++(key,hb-16,96)::la.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Let pc:=U_u8.u8_pc c.
Lemma ready : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> O R d s m c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.facts HP F R d m c.
Proof.
 intros ctx top fake (opened & _ & _ & _ & _ & _ & _ & _ & fp & _ & _ & _ & room & _ & mf & _).
 apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R d s m c ctx top fake fp);
 [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists all,lb,er|rewrite (ArmKitPA.mf_progA _ _ _ mf);exact (proj2 room)].
Qed.
Lemma advance mx : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c ->
 VAT psegsAUS mx (V_A F) (set_pc c pc) -> munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.writes F 16) m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 O R (sd_pc d pc) s mx (set_pc c pc) /\
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) /\
 (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
Proof.
 intros ctx top fake len held cell mu mono valid. pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & fp & ((lo & mid & df) & hn) & fk & _ & room & _ & mf & di).
 pose proof opened as (_ & rel & wf & _). pose proof rel as (_ & _ & ipc & _ & ife & _).
 pose proof (InflateResetBodyA.choice_pc15A d c ipc ife wf) as (endp & start).
 assert (progress:d_pc d<=pc<=d_fe d) by exact (conj start (proj2 endp)).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.advance_open LR HP AI
  ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
  ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell]) ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
  F FB R d s m mx c sv lo mid pc 16 all lb er ctx top fake len opened df fk ltac:(lia) progress cell mu mono valid) as (reopened & df' & fk' & keep).
 assert (edits:munch (DriverAstrDefHeaderInputAU.edits F) m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.writes DriverAstrDefHeaderInputAU.edits outside] in *;intuition lia. }
 eapply (DriverAstrDefHeaderInputAU.read F FB d0 m0 sv r pv key hb before pre la lb er R s d (sd_pc d pc) c (set_pc c pc) m mx);
    first [exact ctx|exact top|exact fake|exact held|exact reopened|reflexivity|exact (ex_intro _ lo (ex_intro _ mid df'))|exact fk'|exact keep|exact edits|exact mono|idtac].
 - apply InflateResetBodyA.mf_sd_pc15;[apply ArmKitPA.mf_reflA;[lia|pose proof (vw_cur _ wf);lia]|exact progress].
 - apply InflateResetBodyA.dinv_sd_pc15A;[exact di|pose proof (vw_cur _ wf);unfold pc in *;lia].
Qed.
End Byte.
