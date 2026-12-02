(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Cells Tac Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA Sp.ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompUserA GzipAvailFrameA GzipAvailOuterA GzipRuntimePinA WriterCommitA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA. Module F:=GzipAvailFrameA. Module U:=GzipDecompUserA.
Local Notation img:=psegsAS. Local Notation wz:=(Z_to_bv 64).
Local Notation pin:=(GzipRuntimePinA.pin img AciLocaleSA.LOCP_SA).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Definition writes p (sp:word):=[(p,p+96);(bv_unsigned sp-240,bv_unsigned sp)].
Theorem restore {rc:runConstT} resv D T L R m mf st d lb lib fk ra sp tp fc lo B p h dst n bytes :
  4368<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  U.Run.returned m (tab d lib) p dst n bytes h -> munch (writes p sp) m mf -> wmono img m mf -> mem_inv img mf ->
  F.post D sp tp L R lb lib fk (fun a=>p<=a<p+96) lo m st d mf lib fc B R /\
  F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp.
Proof.
  intros depth parent pinned [[old [rep partial]] facts] changes mono valid.
  destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    (obj & hit & addr & size) & _).
  pose proof parent as [(heap & _ & _ & _ & _ & sys & errno & _ & floor & _) (thread & _)].
  assert (listed:In obj lib) by (eapply bmapA_In;exact hit).
  assert (owned:In (GzCallA.to_ablockS obj) (GzCallA.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (C.gzc_aheap_above_imgA AInstanceFSA.AI_SA _ _ _ _ _ _ heap owned) as above. change (AddrAS.img_hi<=ab3_addr obj) in above.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (system & stack & floor1). change (ATOP+4096<=lo) in floor.
  assert (static:TrampSysStmt.SYS_END AddrAS.d_fabsent<=AddrAS.img_hi /\ C.gzc_errno_addrA (wz C.gzc_RATPA)+4<=AddrAS.img_hi /\
       AddrAS.img_hi<=ATOP_MIN) by (repeat split;apply Z.leb_le;reflexivity).
  pose proof (@ATOP_lo rc).
  assert (post:F.post D sp tp L R lb lib fk (fun a=>p<=a<p+96) lo m st (F.state d (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))) mf lib fc B R).
  { eapply (F.restore resv D T L R m mf st d lb lib fk ra sp tp fc lo B lo (bv_unsigned sp) p 96 obj);first [eassumption|lia|idtac].
    - eapply munch_weaken;[|exact changes];intros a away;unfold writes,F.writes in *;cbn [outside fst snd] in *;intuition lia.
    - eapply WriterCommitA.stack_up;[exact stack|exact mono|lia].
    - eapply ASpPresSA.sys_cells_munchSA;[exact system|exact changes|];cbn [writes disjoint_from fst snd];intuition lia.
    - eapply rw_cells_transport;[exact (proj1 errno)|exact changes|exact mono|]. rewrite thread;cbn [writes disjoint_from cells_size csize fst snd];intuition lia. }
  destruct (F.next resv D T L R m mf st d lb lib fk ra sp tp fc lo B p 96 obj _ _ ltac:(lia) parent (proj1 pinned) listed
    ltac:(lia) ltac:(lia) post) as (next & _ & strong).
  rewrite GzipAvailOuterA.state_same in post,next;exact (conj post (conj next (strong pinned))).
Qed.
