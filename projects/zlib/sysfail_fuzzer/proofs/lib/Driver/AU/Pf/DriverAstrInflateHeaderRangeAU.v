(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderSpecAU DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Lemma stack_slot {rc:runConstT} resv F FB R d s m sv w i hn z st pv hb rows :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ctx18 resv F FB sv -> DriverAstrInflateHeaderScopeAU.pending F FB R d s m sv w i hn z st pv hb rows ->
 rng R (ac_s1 F+88) 8.
Proof.
 intros (ctx & top & _) (c & p & pre & tail & lb & er & w72 & before & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp & _).
 pose proof ctx as (_ & lo & depth & _ & _ & _ & _ & ceiling & _). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
 eapply ExecF.rng_sub';[exact (proj1 fp)|];lia.
Qed.

Lemma preserve F (m mx:mem) :
 rw_cells psegsAUS m (ac_s1 F+88) [C8(wz(V_A F))] ->
 munch [(ac_s1 F+80,ac_s1 F+88)] m mx -> wmono psegsAUS m mx ->
 rw_cells psegsAUS mx (ac_s1 F+88) [C8(wz(V_A F))].
Proof.
 intros word writes mono. eapply rw_cells_transport;[exact word|exact writes|exact mono|].
 cbn [disjoint_from cells_size csize];split;[right;lia|exact I].
Qed.
