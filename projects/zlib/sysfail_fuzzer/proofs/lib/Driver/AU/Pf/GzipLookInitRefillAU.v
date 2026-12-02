(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun ZHooksS GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzRepsCAU GzReadSAUW2 GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU LookExistingAU GzipLookAvailInvokeAU
  GzipGetsNativeFetchAU GzipRuntimePinAU GzLookWalkPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module Invoke:=GzipLookAvailInvokeAU. Module Walk:=GzLookWalkPfAU. Module W:=GzReadSAUW2.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation k:=Invoke.frame_size.
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation touched d lib p g:=(fun a=>gzfpA (tab d lib) p g a \/ GzReadP.no_buf a).

Definition resumed {rc:runConstT} {Context:Type} (resource:(word->option byte)->Context->Prop) ghost D L R m d lb lib fk sp gp tp lo B p g saved s9 s10 s11 (r:Z*gzst) dx sx Rx ms :=
  let top:=bv_unsigned sp in let low:=top-k in let pending:=gz_junk g=?0 in let '(code,h):=r in
  exists v4 v7 v8 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx libx,
        ms=Walk.glk_msAU (AddrAUS.f_gz_look+Invoke.site pending) p (wz (p+64)) (wz (p+68)) v4 (wz (shadow_of p+8)) v7 v8 s9 s10 s11
           (Invoke.link pending) gp tp u0 u1 u2 (wz code) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx top /\
        (pending=true -> v4=wz (p+144) /\ v8=wz (shadow_of p+18)) /\
        (if pending then v7 else v8)=wz (shadow_of p+8) /\
        rw_cells img mx low saved /\ F.post D sp tp L R lb lib fk (touched d lib p g) lo m sx dx mx libx fc' B Rx /\
        GzCallAU.gz_lkeepA d dx lib libx /\ gz_in_heapA (tab dx libx) h (lb++libx) /\
        W.rd_hpostW2A gd gi snd p (code,h) mx (tab dx libx) /\ W.blk_mkeepA g h (tab d lib) (tab dx libx) /\ resource mx ghost.

Theorem call {rc:runConstT} {Context:Type} (resource:(word->option byte)->Context->Prop) ghost resv D L R m st d lb lib fk lo B
    ra sp tp gp fc p g saved s4 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  let top:=bv_unsigned sp in let low:=top-k in let pending:=gz_junk g=?0 in
  LazyCallRegion.local_to img GzipGetsNativeFetchAU.destination resource -> k+208+GzStackDepthsSA.GZERROR_STACK_SA<=D ->
  F.pre resv D GzReadP.GZAVAIL_TICKS_S L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> resource m ghost ->
  hand m d lib p g -> 0<=p<2^64 -> gz_mode g=GZ_READ -> 0<gz_size g -> gz_how g<>COPY ->
  gz_avail_in g=0 -> (gz_junk g=0 \/ gz_direct g<> -1) -> Walk.glk_st_preAU p m R top lo saved -> Z.of_nat (cells_size saved)=k ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD G0 (fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) d) st
    (fun r sx Rx ms=>resumed resource ghost D L R m d lb lib fk sp gp tp lo B p g saved s9 s10 s11 (fst r) (snd r) sx Rx ms)
    (LookExistingAU.dispatch g p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top low pending local depth pre locale held active ptr mode size how zero inputs (_ & (saved0 & stack & valid & _) & _) width.
  unfold LookExistingAU.dispatch,resumed,pending. destruct (Z.eqb_spec (gz_junk g) 0) as [empty|junk].
  1:rewrite zero,Z.eqb_refl. 2:rewrite (proj2 (Z.eqb_neq (gz_direct g) (-1)) ltac:(tauto)).
  all:let branch:=lazymatch goal with _ : gz_junk ?which=0 |- _ => constr:(true) | _ => constr:(false) end in
    eapply Invoke.call_budget with (resource:=resource)(ghost:=ghost)(pending:=branch)(T:=GzReadP.GZAVAIL_TICKS_S)(D:=D)(L:=L)(m:=m)(p:=p)
        (resv:=resv)(lb:=lb)(lib:=lib)(fk:=fk)(ra:=ra)(sp:=sp)(lo:=lo)(B:=B)(g:=g)(saved:=saved);
        first [apply Z.le_refl|exact local|lia|exact pre|exact locale|exact active|exact ptr|exact mode|exact size|exact how|exact valid|exact stack|exact saved0|exact width|exact held|idtac].
  all:intros code h dx sx Rx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx libx after lists live repr bm _ _ saved' resource'.
  all:do 21 eexists;split;[reflexivity|]. all:split;[intros same;first [split;reflexivity|discriminate]|].
  all:split;[reflexivity|exact (conj saved' (conj after (conj lists (conj live (conj repr (conj bm resource'))))))].
Qed.
