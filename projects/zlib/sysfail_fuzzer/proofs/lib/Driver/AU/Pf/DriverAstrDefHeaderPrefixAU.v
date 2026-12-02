(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAcquireAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderRewindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderEntryA DriverAstrDefHeaderAcquireAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderRewindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantResultA WantSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module M:=DefHeaderModel.
Section Prepare.
Context {rc:runConstT}.
Variables (resv:list (Z*Z))(F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word) (s6 s7 s8 s9 s10:word).
Let gp:=wz(ac_gp F). Let tp:=wz RATP_A.
Definition prepared (r:option M.ready*DS)(s:PStateA)(R:footprint)(ms:machine_state):Prop :=
 let '(choice,d):=r in match choice with
 | None=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R /\ arm_postSAU LR HP AI F FB 8%N d0 m0 sv gp tp (2,d) s R ms
 | Some p=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R /\ exists pv fc mx cx,
   (exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
      ms=DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) s8 s9 fr fc (M.rewound p) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.allocate mx) /\
   frm0 fc /\ B.st13c LR HP AI F FB R d s mx cx sv (wz(M.original p)) /\
   B.src13 d cx (M.index p) (M.number p) (M.stream p) (M.state p) pv (wz(M.number p)) /\
   presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx /\ B.room13 d0 21 d
 end.
Lemma resume w d s R ms : B.ctx13 resv F FB sv -> arm_roomA d0 -> gz_roomSAU d0 ->
 DriverAstrDefHeaderAcquireAU.selected F FB R0 d0 m0 sv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz 2) s6 s7 s8 s9 (wz SHB) (w,d) s R ms ->
 evtFA psegsAUS R (prepared (M.resolve w d) s R) ms.
Proof.
 intros ctx room gz (lo & mid & grow & pv & c & m & fc & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->) & f0 & fp & inv & frame & fk & kept & di & mf & handle).
 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.returned. rewrite (MState.ret_pc_even OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.returned) by (vm_compute;intuition congruence).
 pose proof ctx as (ok & top & fake & len & reserve).
 pose proof (B.hn_num13 resv F FB sv ctx) as (low & high & eight).
 pose proof (B.rng_hn13 resv F FB sv R ctx fp) as range.
 assert (available:B.room13 d0 21 d) by exact (conj room (conj gz (conj mf di))).
 destruct w as [[[[slot hn] z] ds]|].
 - cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.number OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.frame] in frame. destruct frame as (df & cell).
   cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.handle] in handle. destruct handle as (ptr & small & nr & at_slot & addr).
   assert (state:B.st13c LR HP AI F FB R d s m c sv (wz hn)) by exact (conj fp (conj inv (conj (conj df cell) fk))).
   assert (src:B.src13 d c slot hn z ds pv (wz hn)) by exact (conj ptr (conj eq_refl (conj small (conj nr (conj at_slot addr))))).
   eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.select _ R m fr fc (ac_s1 F) pv hn);[exact low| |lia|exact nr|exact cell|exact range| | |].
   + pose proof ok as (_ & floor & depth & sp_hi & limit & _). unfold SAU_DS_FRAME,ARM_STACK_A in *;lia.
   + intros zero;exfalso;lia.
   + intros nonzero direct y0 y1. unfold M.resolve. rewrite M.rewind_bit by lia.
     assert (skip:(negb (Z.land hn 256 =? 0) && negb (Z.land hn 240 <? 80))%bool=false).
     { destruct direct as [unused|early];[rewrite unused;reflexivity|rewrite (proj2 (Z.ltb_lt _ _) early);apply andb_false_r]. }
     rewrite skip. apply ExecF.evtF_done. split;[exact grow|]. exists pv,fc,m,c. split;[do 17 eexists;reflexivity|].
     cbn [M.original M.index M.stream M.state M.rewound].
     unfold M.number;cbn [M.original];rewrite (M.rewind_bit hn ltac:(lia)),skip.
     exact (conj f0 (conj state (conj src (conj kept available)))).
   + intros nonzero used ready. unfold M.resolve. rewrite M.rewind_bit by lia.
     rewrite (proj2 (Z.eqb_neq _ _) used),(proj2 (Z.ltb_ge _ _) ready). cbn [negb andb].
     destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:model.
     eapply ExecF.evtF_mono.
     * eapply (DriverAstrDefHeaderRewindAU.run resv F FB R d0 d s m c sv (wz hn) slot hn z ds ds' zr pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) s8 s9 fr fc);
       [exact ctx|exact state|exact available|exact f0|exact src|exact model].
     * intros ms' (fc' & mx & (rx & b0 & b1 & b2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & w3 & w4 & w5 & w6 & eqms) & f0' & (cx & state' & src') & preserved & room').
       pose proof (B.presFA_trans13 AI _ _ _ _ _ kept preserved) as total. destruct (zr_rc zr=?0) eqn:r.
       -- rewrite ?r in eqms,state',src',room'. split;[exact grow|]. exists pv,fc',mx,cx. split;[do 17 eexists;exact eqms|]. cbn [M.index M.stream M.state M.rewound M.original].
          unfold M.number;cbn [M.original];rewrite (M.rewind_bit hn ltac:(lia)),(proj2 (Z.eqb_neq _ _) used),(proj2 (Z.ltb_ge _ _) ready).
          exact (conj f0' (conj state' (conj src' (conj total room')))).
       -- rewrite ?r in eqms,state',src',room'. subst ms'. eapply (B.post13 LR HP AI F FB R0 R d0 _ s m0 mx sv (wz hn) gp tp 2 21);
           [exact grow|now exists cx|exact f0'|lia|exact total|exact room'|lia].
 - cbn [fst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.handle] in handle. subst pv.
   cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.number OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.frame] in frame. cbn [M.resolve].
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.cell F FB R d s m c lo mid sv ok top fp inv frame) as (word & _ & cell & _).
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.returned. zstep. zstep. brF_f B0. try clear B0. zstep. apply ExecF.evtF_done.
   eapply (B.post13 LR HP AI F FB R0 R d0 d s m0 m sv word gp tp 2 21);
    [exact grow|exists c;exact (conj fp (conj inv (conj (conj (ex_intro _ lo (ex_intro _ mid frame)) cell) fk)))|exact f0|lia|exact kept|exact available|lia].
Qed.
End Prepare.
