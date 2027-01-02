(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushRestoreA DriverAstrPushKeepSupportAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Restore:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushRestoreA. Module K:=Restore.K.
Module Support:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushKeepSupportAU.
Theorem clear {rc:runConstT} F FB R d s m c sv lo mid pv :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> dinv d -> MemInvAc (Support.filed pv) HP AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m ->
 K.Access.ready R m pv /\ pv+112<=ac_lo F /\ MemInvAc LR HP AI (arm_ctxA F FB) R d s (K.cleared pv m) c /\ dframeA F FB lo mid sv (K.cleared pv m) /\
 presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m (K.cleared pv m).
Proof.
 intros ctx top fake len valid tracked frame. destruct (Support.opened _ _ _ _ _ _ _ tracked) as (ordinary & static).
 destruct (Restore.clear F FB R d s m c sv lo mid pv ctx top fake len valid ordinary frame) as (ready & below & closed & kept & pres).
 pose proof (Restore.classify _ _ _ _ _ _ _ ordinary) as (initial & _).
 split;[exact ready|]. split;[exact below|]. split;[|exact (conj kept pres)]. apply DriverAstrRepAU.cells;split;[exact closed|].
 apply Support.clear_string with (R:=R);[exact ready|exact (K.C.minvc_meminv23 _ _ _ _ _ _ _ _ _ initial)|exact static].
Qed.
