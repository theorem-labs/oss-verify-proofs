(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushNotesAU DriverAstrPushSetupAU DriverAstrPushTailAU DriverAstrPushCarryAU PushPayloadA SAU_A16_sites PushSpillsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverDispatchA DriverCloseSiteA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A10_topTA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushModel PushReportModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Theorem remaining {rc:runConstT} resv (native:DriverCloseSiteA.close_spec resv) : DriverAstrPushNotesAU.remaining resv.
Proof.
 intros F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl G sp fs dst ctx growth state room src spill closed buffers trace kit prior facts draw
   la lbl er ha opened lib ds' zr call outcome mr effects mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc filed cx round signed represented native_pres mark_pres saved changes wm loaded
   fields slots dn sn Rn mn (m1 & local & mono & pointer & local_inv & frame_pres & grown & note).
 pose proof ctx as (ok & top & block & len & _). pose proof state as (fp & initial & _ & fk). pose proof room as (space & _ & progress & di).
 pose proof src as (_ & _ & small & number & held & word). pose proof buffers as (_ & out_addr & _).
 pose proof (DriverAstrPushSetupAU.prepared F FB R d s m c sv slot hn z ds pv inp outp bytes cap resv ctx state di src closed trace) as (below & links & from_m).
 pose proof (actx_site_pushA F FB ok block) as site;fold G in site. pose proof ok as (_ & floor & reserve & _).
 assert (depth:ac_lo F<=sp-16) by (unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia).
 assert (links1:DriverAstrPushCarryAU.Frame.saved F FB sv m1).
 { eapply DriverAstrPushSetupAU.suffix;[exact ok|exact depth|exact small|exact links| |exact changes|exact wm|exact local|exact mono].
   intros a cs hi cell;apply saved;[now right|exact cell]. }
 assert (addresses:DriverAstrPushCarryAU.Clear.spills F pv m1) by (eapply DriverAstrPushSetupAU.spills;[exact slots|exact local|exact mono|exact pointer]).
 assert (rest:presFA AI G (winVA G) dst m1) by (eapply DriverAstrPushCarryAU.C.presFA_trans23;[exact native_pres|eapply DriverAstrPushCarryAU.C.presFA_trans23;[exact mark_pres|exact frame_pres]]).
 assert (all_pres:presFA AI G (winVA G) m m1) by (eapply DriverAstrPushCarryAU.C.presFA_trans23;[exact from_m|exact rest]).
 assert (fake:dfkA FB m1).
 { pose proof local_inv as (l & ll & e & _ & _ & _ & _ & _ & heap & _). eapply (SAU_A16_sites.dfk_pres16 AI F FB);eassumption. }
 assert (kit1:DriverRuntimeKitA.kit m1).
 { eapply DriverDispatchA.exit_kit_keep;[exact kit|exact rest|eapply DriverAstrPushCarryAU.C.minvc_glob23;exact local_inv]. }
 pose proof facts as bounds;unfold PushModel.public_result in bounds;rewrite draw in bounds;destruct bounds as (_ & _ & capacity & _).
 pose proof effects as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & volume & typed).
 assert (size:zlength (zr_output zr)<=16384) by lia.
 assert (payload:DriverAstrPushCarryAU.Out.payload (DriverAstrPushCarryAU.Note.noteWA G sp) m1 outp (zr_output zr)).
 { eapply (PushPayloadA.status F FB R filed s mx cx resv sv pv inp outp bytes cap zr m1 m1);
   first [exact ctx|exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) represented))|exact out_addr|exact size|exact typed|exact fields|exact local|exact mono|apply munch_refl|apply wmono_refl]. }
 pose proof outcome as (row & model_ok & _).
 assert (selected:h_p (nthN slot (d_h filed) h_empty)=Some (ZO_def (zr_strm zr) ds')) by now rewrite row.
 pose proof (PushSpillsA.marked_pointer F slot dst c (Z.lor hn 256) pv (proj1 opened) small) as pointed. fold cx in pointed.
 assert (history:mfSA 21 d0 filed) by (destruct progress;constructor;assumption).
 assert (client:presFA AI G (winArmSAU F FB) m0 m1).
 { eapply DriverAstrPushCarryAU.C.presFA_trans23;[exact prior|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact rest]. intros a hit;now right. }
 assert (carried:DriverAstrPushCarryAU.state F FB sv R0 d0 m0 slot pv outp ds' zr 21 R filed s m1 cx)
 by exact (conj fp (conj local_inv (conj selected (conj pointed (conj history (conj model_ok (conj growth (conj client (conj links1 (conj addresses (conj fake (conj kit1 payload)))))))))))).
 eapply (DriverAstrPushTailAU.Take.step resv F FB sv R0 d0 m0 slot pv outp ds'  fl zr 21 R filed s m1 cx (PushReportModel.status hn bytes cap fl zr) dn sn Rn mn (wz DriverAstrPushNotesAU.First.Walk.note_return));
 first [exact ctx|exact space|lia|apply A10_topTA.dpush_line_lenA|apply MState.ret_pc_even;vm_compute;easy|exact carried|exact grown|exact note|idtac].
 intros m2 q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fx f0 rounding current.
 eapply (DriverAstrPushTailAU.output resv native F FB sv R0 d0 m0 slot pv outp ds' cap fl zr ctx space small signed);eassumption.
Qed.
