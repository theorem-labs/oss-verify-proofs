(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU GzipGetsOneSiteAU GzipPrintfPreservationAU GzipFreadNoteFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
Local Open Scope Z_scope.

Theorem call {rc:runConstT} :
  ltac:(let T:=type of (@GzipGetsOneSiteAU.call rc) in
    let abstracted:=eval pattern OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA in T in
    lazymatch abstracted with ?body _=>exact (body DriverAstrRepAU.rep) end).
Proof.
  intros resv F FB R d s m c sv idx e g p lo mid ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
    s6 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ok top block width fp mem real fake inv source accepted.
  apply DriverAstrRepAU.cells in mem as [old format].
  eapply GzipGetsOneSiteAU.call_with_frame with (c:=c)(idx:=idx)(e:=e);try eassumption.
  intros mx after writes mono. apply DriverAstrRepAU.cells. split;[exact after|].
  eapply GzipPrintfPreservationAU.outside_writes;[exact writes|exact mono| |exact format].
  pose proof ok as (_ & low & depth & _). pose proof (@ATOP_lo rc).
  assert (AddrAUS.d_sc_astr+40001<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
  assert (AddrAUS.d_sc_io+1<=AddrAUS.d_sc_astr \/ AddrAUS.d_sc_astr+40001<=AddrAUS.d_sc_io)
    by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
  unfold ARM_STACK_A,SAU_DS_FRAME in depth,top. cbn [disjoint_from fst snd];intuition lia.
Qed.

Definition format_ok := GzipFreadNoteFrameAU.format_ok.

 
Theorem note {rc:runConstT} :
  ltac:(let T:=type of (@GzipFreadNoteFrameAU.note rc) in
    let T:=eval unfold GzipFreadNoteFrameAU.post,GzipFreadNoteFrameAU.note_post in T in
    let abstracted:=eval pattern OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA in T in
    lazymatch abstracted with ?body _=>exact (body DriverAstrRepAU.rep) end).
Proof.
  intros F FB R d s m c sv ret a fmt line args kind t0 t1 t2 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc rpc ok top block len fp mc real fake inv cursor room form
    checked static renders calls width bytes.
  apply DriverAstrRepAU.cells in mc as [old valid].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply GzipFreadNoteFrameAU.note;eassumption.
  - intros [u dy] sy Ry ms (grow & rv & fy & my & cy & regs & frm & fpy & mcy & stack & slot & kept & ticks & invariant & writes & mono).
    split;[exact grow|]. exists rv,fy,my,cy. split;[exact regs|]. split;[exact frm|]. split;[exact fpy|].
    split;[apply DriverAstrRepAU.cells;split;[exact mcy|eapply GzipPrintfPreservationAU.after_note;eassumption]|].
    exact (conj stack (conj slot (conj kept (conj ticks (conj invariant (conj writes mono)))))).
Qed.
