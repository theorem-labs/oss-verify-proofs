(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzOpenSA GzCallA GzCallInstSA ArmStmtSA GzDpostSeqA
  GzStateA GzStateKeepA GzRepsCA GzRepsCKeepA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenSystemA GzipOpenAfterA GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation back := (wz (AddrAS.f_gz_read+1308)).
Local Notation depth := TrampSysStmt2SA.READ_DEPTH_A.
Local Notation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
Section Frame.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Definition pre resv := @GzOpenSA.cpreA rc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA
  GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok l resv).
Definition cleared {ptr obj:Type} (d:DState.dstate ptr DslZlibS.zt obj) :=
  GzipReadFileFrameA.state d (DslZlibS.zt_sys (DState.d_t d)) 0.

Lemma push_at resv D T required ticks L R m st d lb lib fk ra sp tp fc lo B delta resume :
  let SP:=bv_unsigned sp in
  0<required -> ticks<=T -> 0<=delta -> delta+required<=D -> delta mod 16=0 -> bv_unsigned resume mod 2=0 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  mem_inv psegsAS m -> stk psegsAS m lo SP ->
  pre resv required ticks L R m st d lb lib fk resume (wz (SP-delta)) tp fc lo B.
Proof.
  intros SP need budget pos deep aligned even parent inv stack.
  pose proof parent as [(_ & _ & _ & _ & cap & sc & _) _].
  destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sc) as (_ & _ & room). fold SP in cap,room.
  eapply (GzDpostSeqA.gz_call_pre_pushA psegsAS AddrAS.img_lo AddrAS.img_hi (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok l resv)
    (GzCallInstSA.gzc_pre_frameA AI _ _) GzCallInstSA.gzc_sys_pre_lawA GzCallInstSA.gzc_sys_pushA GzCallInstSA.gzc_errno_pushA D T required ticks L R m m st d lb lib fk ra resume sp tp fc (SP-delta) lo B).
  - exact parent.
  - exact need.
  - change (SP-D<=SP-delta-required);lia.
  - change (SP-delta<=SP);lia.
  - lia.
  - change ((SP-(SP-delta)) mod 16=0). replace (SP-(SP-delta)) with delta by ring;exact aligned.
  - exact budget.
  - exact even.
  - split;[apply wmono_refl|reflexivity].
  - exact inv.
  - exact (proj1 (stk_split _ _ lo (SP-delta) SP stack ltac:(lia))).
Qed.

Lemma push_pre resv D T L R m st d lb lib fk ra sp tp fc lo B delta resume :
  let SP:=bv_unsigned sp in
  0<=delta -> delta+depth<=D -> delta mod 16=0 -> bv_unsigned resume mod 2=0 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  mem_inv psegsAS m -> stk psegsAS m lo SP ->
  pre resv depth T L R m st d lb lib fk resume (wz (SP-delta)) tp fc lo B.
Proof.
  intros SP pos deep aligned even parent inv stack. eapply push_at with (D:=D)(T:=T)(ra:=ra);
    first [assumption|change (0<4144);lia|lia].
Qed.

Lemma syscall_pre resv D T L R m st d lb lib fk ra sp tp fc lo B :
  let SP:=bv_unsigned sp in
  4416<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  mem_inv psegsAS m -> stk psegsAS m lo SP ->
  pre resv depth T L R m st d lb lib fk back (wz (SP-272)) tp fc lo B.
Proof.
  intros SP deep parent inv stack. eapply push_pre with (D:=D)(ra:=ra);first [assumption|reflexivity|change (272+4144<=D);lia|lia].
Qed.

Lemma prepare resv D T L R m final st d lb lib fk ra sp tp fc lo B :
  let SP:=bv_unsigned sp in let E:=GzCallInstSA.gzc_errno_addrA tp in
  4416<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  munch [(SP-272,SP);(E,E+4)] m final -> wmono psegsAS m final -> mem_inv psegsAS final ->
  stk psegsAS final lo SP -> rw_cells psegsAS final E [C4 (wz 0)] ->
  pre resv D T L R final st (cleared d) lb lib fk ra sp tp fc lo B /\
  pre resv depth T L R final st (cleared d) lb lib fk back (wz (SP-272)) tp fc lo B /\ pin final tp.
Proof.
  intros SP E deep entry pinned changed wm inv stack err.
  pose proof entry as [(_ & _ & _ & _ & cap & sys & _ & _ & floor & _)
    (thread & _ & even & _ & _ & _ & _ & _ & ticks & _)].
  pose proof (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (cells & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc) as atoplo. change (ATOP_MIN<=ATOP) in atoplo. fold SP in cap,room.
  assert (sys':GzCallInstSA.gzc_sys_cellsA final (DslZlibS.zt_sys (DState.d_t d))).
  { eapply SysCellsP.sys_cells_magree;[exact (DrvAgree.magree_of_munch psegsAS _ _ _ changed wm)| |exact cells].
    intros x within. assert (TrampSysStmt.SYS_END AddrAS.d_fabsent<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
    assert (E+4<=TrampSysStmt.PLAN_TAB AddrAS.d_fabsent \/ TrampSysStmt.SYS_END AddrAS.d_fabsent<=E)
      by (unfold E;rewrite thread;first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
    change (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent<=x<TrampSysStmt.SYS_END AddrAS.d_fabsent) in within.
    change (~(SP-272<=x<SP) /\ ~(E<=x<E+4) /\ True);intuition lia. }
  pose proof (GzipOpenSystemA.restore resv D T 272 L R st d lb lib fk lo B ra sp tp fc m final SP
    (DslZlibS.zt_sys (DState.d_t d)) 0 ltac:(lia) ltac:(lia) ltac:(lia) entry
    ltac:(intros x away;apply changed;unfold TrampSysStmt.errno_ivl in away;cbn [outside] in *;tauto) wm inv stack sys' err) as post.
  destruct (GzipOpenAfterA.next resv D T D T L R R m st d lb lib fk ra sp tp fc lo B st
    (cleared d) final lib fc ra entry pinned post ltac:(lia) even eq_refl eq_refl (Z.le_refl _) ticks)
    as (parent & locale). split;[exact parent|]. split;[|exact locale].
  eapply syscall_pre;[exact deep|exact parent|exact inv|exact stack].
Qed.

Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Lemma keep_handle m final lm p g SP E :
  AddrAS.img_hi<=p -> p+248<=ATOP -> ATOP<=SP-272 -> 0<=E -> E+4<=AddrAS.img_hi -> E+4<=SHB ->
  (forall id k, In id (GzStateS.gz_blks g) -> lm id=Some k ->
     AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  munch [(SP-272,SP);(E,E+4)] m final -> wmono psegsAS m final -> rep m lm p g -> rep final lm p g.
Proof.
  intros above upper floor low errhi errshadow objects changed wm represented.
  pose proof (@RunDraw.atop_range rc) as atop. pose proof (@ATOP_lo rc) as atoplo.
  assert (shadow:forall a,0<=a<=ATOP -> final (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a bound. assert (SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply changed. rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in *;lia).
    cbn [outside]. unfold HIGHMEM_LO,ATOP_MIN in *;intuition lia. }
  eapply GzStateA.gzrepA_agree;[apply GzStateKeepA.gz_defrep_frame_of_keepA,GzRepsCKeepA.gz_defrepCA_keepA|
    apply GzStateKeepA.gz_infrep_frame_of_keepA,GzRepsCKeepA.gz_infrepCA_keepA|exact represented|exact wm|reflexivity|].
  split.
  - intros a hit. assert (bounds:AddrAS.img_hi<=a<ATOP).
    { destruct hit as [inside|(id & k & live & other & mapped & inside)];[lia|specialize (objects _ _ live mapped);lia]. }
    split;[apply changed;rewrite wa_unsigned by lia;cbn [outside];intuition lia|apply shadow;lia].
  - intros id k live mapped. apply shadow;specialize (objects _ _ live mapped);lia.
Qed.
End Frame.
