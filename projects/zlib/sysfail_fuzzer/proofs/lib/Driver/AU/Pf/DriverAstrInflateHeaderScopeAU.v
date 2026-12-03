(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderScopeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation block := (aptrA*Z*Z)%type.
Definition grants := HeaderScopeA.grants.
#[export] Abbreviation empty := HeaderScopeA.empty.
#[export] Abbreviation missing := HeaderScopeA.missing.
#[export] Abbreviation obtained := HeaderScopeA.obtained.
Definition cleared (m:mem) (blocks:list block) :=
 forall p a sz,In (p,a,sz) blocks -> rw_cells psegsAUS m (a+16) [CB (Z.to_nat (sz-16)) (repeat (Z_to_bv 8 0) (Z.to_nat (sz-16)))].
Definition area {rc:runConstT} (F:actxA) FB R (d:DS) s (m:mem) c sv w80 slot hn z st pv hb rows :=
 exists (p:aptrA) (pre base lbl:list block) (er w72:word) (before:DS),
   grants rows pre /\ cleared m (pre++[(p,hb-16,96)]) /\
   MemInvAo LR HP AI (arm_ctxA F FB) R d s m c (pre++(p,hb-16,96)::base) lbl er /\
   LR m before (pws c) base lbl /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA before base /\
   d_h d=d_h before /\ d_t d=d_t before /\ d_blocks d=d_blocks before /\
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.src18 d c slot hn z st pv (wz hn) /\
   fpA F R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.frame18 F FB sv w72 w80 (wz hn) m /\ dfkA FB m.
Definition pending {rc:runConstT} F FB R d s m sv w80 slot hn z st pv hb rows :=
 exists c,area F FB R d s m c sv w80 slot hn z st pv hb rows.
Lemma absent {rc:runConstT} F FB R d s m sv w80 slot hn z st pv hb rows n :
 pending F FB R d s m sv w80 slot hn z st pv hb rows ->
 pending F FB R d s m sv w80 slot hn z st pv hb (rows++[(0,n)]).
Proof.
 intros (c & p & pre & base & lbl & er & w72 & before & track & rest).
 exists c,p,pre,base,lbl,er,w72,before. split;[now apply missing|exact rest].
Qed.
