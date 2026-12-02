(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA.
Import ListNotations.
Local Open Scope Z_scope.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation block := (AsanCtrl.aptr*Z*Z)%type.

Section Pending.
Context {rc:runConstT}.
Variables (base:list (N*(AsanCtrl.aptr*Z))) (count:nat).
Definition rep (m:mem) (d:ds) ps la (labels:list block) := LR m (sd_blocks d base) ps la (skipn count labels).
Lemma suffix (head tail:list block) : skipn (length head) (head++tail)=tail.
Proof. induction head as [|b head IH];[reflexivity|exact IH]. Qed.
Definition data_at (labels:list block) a := exists b, In b labels /\ ab3_addr b<=a<ab3_addr b+ab3_size b.
Lemma data_lift labels a : data_at (skipn count labels) a -> data_at labels a.
Proof.
 intros (b & member & where_). exists b;split;[|exact where_].
 rewrite <-(firstn_skipn count labels). apply in_or_app;right;exact member.
Qed.
Definition frame_law (library:mem->ds->list Z->list block->list block->Prop) :=
 forall m m' d ps la lbl, library m d ps la lbl ->
 (forall a, 0<=a<2^64 -> data_at lbl a \/ data_at (M.lib_arenaA la) a \/ (A_DSLC_LO<=a<A_DSLC_HI)
    \/ (exists x,(data_at lbl x \/ data_at (M.lib_arenaA la) x) /\ a=shadow_of x) ->
    m' (wa a)=m (wa a) /\ (wview psegsAUS m (wa a)<>None -> wview psegsAUS m' (wa a)<>None)) ->
 M.arena_blocks_ofA d la -> library m' d ps la lbl.
Definition vm_law (library:mem->ds->list Z->list block->list block->Prop) :=
 forall m d d' ps la lbl, library m d ps la lbl -> d_h d'=d_h d -> d_t d'=d_t d ->
 d_blocks d'=d_blocks d -> d_arena d'=d_arena d -> library m d' ps la lbl.
Lemma frame : frame_law rep.
Proof.
 intros m m' d ps la lbl original protected arena. apply (DriverAstrRepAU.frame _ _ _ _ _ _ original);[|exact arena].
 intros a valid [body|[allocation|[static|(x & [payload|region] & eqn)]]].
 - apply protected;[exact valid|left;exact (data_lift lbl a body)].
 - apply protected;[exact valid|right;left;exact allocation].
 - apply protected;[exact valid|right;right;left;exact static].
 - apply protected;[exact valid|right;right;right;exists x;split;[left;exact (data_lift lbl x payload)|exact eqn]].
 - apply protected;[exact valid|right;right;right;exists x;split;[right;exact region|exact eqn]].
Qed.
Lemma vm : vm_law rep.
Proof. intros m d d' ps la lbl old h t blocks arena. apply (DriverAstrRepAU.vm _ _ _ _ _ _ old);
 [exact h|exact t|reflexivity|exact arena]. Qed.
End Pending.
