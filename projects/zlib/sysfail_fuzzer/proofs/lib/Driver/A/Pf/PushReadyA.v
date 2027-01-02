(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushMarkA PushCursorLayoutA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmHsetSA ProgramInputA A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibLawsSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Mark:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushMarkA.
Module HS:=Mark.HS. Module Layout:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushCursorLayoutA. Module Frame:=Layout.Frame.
Module Call:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ProgramInputA.
Section Ready.
Context {rc:runConstT}.
Lemma upper F pv inp outp bytes cap m dst p value :
 pv+112<=ac_s1 F -> ac_s1 F+88<=p -> Frame.stores (Layout.writes F pv inp outp bytes cap) m dst ->
 rw_cells psegsAS m p [C8 value] -> rw_cells psegsAS dst p [C8 value].
Proof.
 intros floor high trace saved. destruct (Frame.effects _ _ _ trace) as [changes mono].
 eapply rw_cells_transport;[exact saved|exact changes|exact mono|].
 assert (end_:forall f,In f (Layout.writes F pv inp outp bytes cap) -> snd (Frame.window f)<=p).
 { intros f hit. destruct (Layout.layout F pv inp outp bytes cap f hit) as [cur|local].
   - destruct cur as [<-|[<-|[<-|[<-|[]]]]];cbn [Frame.window fst snd csize];lia.
   - destruct f as [a x];unfold Frame.window;cbn [fst snd] in *;lia. }
 revert end_;generalize (Layout.writes F pv inp outp bytes cap) as fields. induction fields as [|f tl ih];intros bound;cbn [map disjoint_from];[exact I|].
 destruct (Frame.window f) as [a b] eqn:shape;split;[pose proof (bound f (or_introl eq_refl)) as yes;rewrite shape in yes;right;exact yes|].
 apply ih;intros f' present;apply bound;now right.
Qed.
Theorem from_return resv F FB R d s dst mr c sv slot hn z ds pv
 (current:mem->DS->list Z->list (aptrA*Z*Z)->list (aptrA*Z*Z)->Prop) pending :
 B.ctx13 resv F FB sv -> fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R d s dst c ->
 B.src13 d c slot hn z ds pv (wz hn) -> MemInvAc current HP AI (arm_ctxA F FB) R pending s mr c -> 0<zlength (d_prog pending) ->
 rw_cells psegsAS mr (ac_s1 F+112) [C8 (wz hn)] ->  Mark.ready F R mr c slot hn pv.
Proof.
 intros (ok & top & fake & _) fp closed (_ & _ & small & number & held & ptr) returned live saved .
 pose proof (actx_site_pushA F FB ok fake) as site.
 destruct (HS.hset_openSA LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsSlotA.LR_WORDS_APART_lawA_ok) (arm_ctxA F FB) R d s dst c slot z ds hn site fp closed small held)
  as (_ & wf & _ & _ & pos & high & align & region & vm_range & sh_range & positive & _ & found & physical).
 rewrite ptr in positive,found,physical.
 destruct (Call.available current HP AI F FB R pending s mr c ok top fake fp returned live) as
  (vat & _ & valid & _ & stack & depth & floor & separate & _ & _ & shadow & vsh & _ & vmraw & _ & img & stack_range & image_range & _).
 pose proof fp as (free & _). pose proof ok as (_ & _ & depth0 & _ & _ & _ & _ & upper & _).
 assert (span:rng R (ac_s1 F) 120).
 { eapply ExecF.rng_sub;[exact free| |];change (ac_lo (arm_ctxA F FB)) with (ac_lo F);change (ac_L (arm_ctxA F FB)) with (ac_L F);
   unfold SA_DS_FRAME in top;unfold ARM_STACK_A in depth0;lia. }
 unfold Mark.ready. refine (conj vat (conj wf (conj vsh (conj valid (conj pos (conj high (conj align (conj region (conj vm_range (conj sh_range (conj positive (conj number (conj small (conj found (conj physical (conj span _)))))))))))))))).
 exact saved.
Qed.
End Ready.
