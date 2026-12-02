(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Frame Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadFuelSPf GzipReadFileLoopModel GzipReadFileReloadModel GzipReadFileRetryModel GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileLoopEntryA GzipReadFileLoopRunA GzipReadFileLoopLiftA
  GzipReadFileHandleA GzipReadFileReportedReturnA GzipReadAtFileA GzipReadFileRequestA GzipReadStaticCallA.
Import ListNotations. Local Open Scope Z_scope.
Module Model := GzipReadFileLoopModel.
Module Run := GzipReadFileLoopRunA.
Module Request := GzipReadFileRequestA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.

Local Notation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition scan g n (d:ds) :=
  Model.scan (Z.to_nat n) n [] g (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)).
Lemma small_at_entry g n d : 0<n<2*gz_size g ->
  scan g n d=Some (Model.Buffered (Z.to_nat n) n [] g (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))).
Proof.
  intros width. unfold scan. destruct (Z.to_nat n) as [|f] eqn:fuel.
  - pose proof (Z2Nat.id n ltac:(lia)) as measured;rewrite fuel in measured;cbn in measured;lia.
  - cbn [Model.scan]. rewrite (proj2 (Z.ltb_lt _ _) (proj2 width));reflexivity.
Qed.

Definition available {rc:runConstT} resv D g n (d:ds) :=
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> forall f out, (GzReadM.GZ_RD_FUEL<=f)%nat -> scan g n d=Some out -> Run.buffered resv D n f (f-Z.to_nat n)%nat out.

Definition empty_copy g := gz_skip g=0 /\ gz_have g=0 /\ gz_eof g=0 /\ gz_how g=COPY.
Lemma empty_copy_direct g n : GzipReadAtFileA.direct g n -> empty_copy g.
Proof. unfold GzipReadAtFileA.direct,empty_copy;tauto. Qed.
Lemma empty_copy_dec g : {empty_copy g}+{~empty_copy g}.
Proof. unfold empty_copy. destruct (Z.eq_dec (gz_skip g) 0),(Z.eq_dec (gz_have g) 0),(Z.eq_dec (gz_eof g) 0),(Z.eq_dec (gz_how g) COPY);tauto. Defined.

Lemma buffered_error fuel n prior g sy e f len bytes h next err :
  Model.scan fuel n prior g sy e=Some (Model.Buffered f len bytes h next err) -> gz_err h=gz_err g.
Proof.
  revert n prior g sy e. induction fuel as [|fuel IH];intros n prior g sy e scanned;[discriminate|].
  cbn [Model.scan] in scanned. destruct (n<?2*gz_size g);[injection scanned as _ _ _ <- _ _;reflexivity|].
  destruct (GzipReadFileReloadModel.load g n sy) as [[[r loaded] sy'] err'] eqn:trace.
  destruct (r<?0).
  - destruct ((err'=?SysState.EAGAIN) && negb (length loaded=?0)%nat)%bool;[eapply IH in scanned;exact scanned|discriminate].
  - destruct (negb (r=?0) || (gz_avail_in g=?0))%bool;discriminate.
Qed.

 
Lemma buffered_room fuel n prior g sy e f len bytes h next err :
  0<n -> gz_skip g=0 -> gz_have g=0 -> 0<=gz_pos g -> SysState.sys_wf sy ->
  GzipReadFileHandleA.room g (n+131072) ->
  Model.scan fuel n prior g sy e=Some (Model.Buffered f len bytes h next err) ->
  GzipReadFileHandleA.room h (len+131072).
Proof.
  revert n prior g sy e. induction fuel as [|fuel IH];intros n prior g sy e pos skip empty low wf room scanned;[discriminate|].
  cbn [Model.scan] in scanned. destruct (n<?2*gz_size g);[injection scanned as _ <- _ <- _ _;exact room|].
  destruct (GzipReadFileReloadModel.load g n sy) as [[[r loaded] sy'] err'] eqn:trace.
  destruct (Z.ltb_spec r 0) as [failed|complete].
  - destruct ((err'=?SysState.EAGAIN) && negb (length loaded=?0)%nat)%bool eqn:retry;[|discriminate].
    apply Bool.andb_true_iff in retry as [code data]. apply Z.eqb_eq in code;subst err'.
    assert (nonempty:loaded<>[]) by (intro nil;rewrite nil in data;discriminate).
    pose proof (GzipReadFileRetryModel.residual n g sy r loaded sy' pos wf failed nonempty trace) as progress.
    set (got:=Z.of_nat (length loaded)) in *.
    assert (exact_pos:SysState.s64 (gz_pos g+got)=gz_pos g+got).
    { apply GzUngetcInvP.s64_id. unfold GzipReadFileHandleA.room,GzBoundS.gz_sum,GZ_OFF_MAX in room;lia. }
    apply (IH (n-got) (prior++loaded) (GzipReadFileRetryModel.resumed g loaded) sy' SysState.EAGAIN);
      [lia|exact skip|exact empty| |exact (GzipReadFileReloadModel.load_wf g n sy r loaded sy' _ pos wf trace)| |exact scanned].
    + change (0<=SysState.s64 (gz_pos g+got)). rewrite exact_pos;lia.
    + unfold GzipReadFileHandleA.room,GzBoundS.gz_sum in room |- *.
      change (SysState.s64 (gz_pos g+got)+gz_skip g+gz_have g+(n-got+131072)<=GZ_OFF_MAX).
      rewrite exact_pos;lia.
  - destruct (negb (r=?0) || (gz_avail_in g=?0))%bool;discriminate.
Qed.

Definition copy_buffered {rc:runConstT} resv D n ff extra g out : Prop :=
  match out with
  | Model.Buffered _ len _ h _ _ =>
    gz_err h=gz_err g -> GzipReadFileHandleA.room h (len+131072) -> Run.buffered resv D n ff extra out
  | _ => True
  end.
Definition available_copy {rc:runConstT} resv D g n (d:ds) :=
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> forall f out, (GzReadM.GZ_RD_FUEL<=f)%nat ->
  scan g n d=Some out -> copy_buffered resv D n f (f-Z.to_nat n)%nat g out.

 
Lemma fuel_room f n : 0<=n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  (Z.to_nat n<=f)%nat /\ 2*n<=Z.of_nat (f-Z.to_nat n).
Proof.
  intros width fuel. assert (bound:3*n<=Z.of_nat GzReadM.GZ_RD_FUEL) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia).
  assert (len:Z.of_nat (Z.to_nat n)=n) by (rewrite Z2Nat.id;lia).
  assert (fits:(Z.to_nat n<=f)%nat) by lia. split;[exact fits|]. rewrite Nat2Z.inj_sub by exact fits. lia.
Qed.

Theorem selected_copy {rc:runConstT} resv D g n : 33040<=D -> 0<n<=32768 -> empty_copy g ->
  Request.on_pinned resv D g n (available_copy resv D g n).
Proof.
  intros deep width (skip & empty & eof & how) p addr count extent f sf fuel sfuel L R d provided
    st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B
    runtime (file & -> & ->) pre rep owned (rh & wq & ui & _ & wb & copy & _ & bnd & _) (_ & wf & _)
    (([junk dst] & _) & _ & _ & _ & _) away client.
  set (budget:=Z.to_nat n). set (extra:=(f-budget)%nat).
  assert (measured:Z.of_nat budget=n) by (unfold budget;rewrite Z2Nat.id by lia;reflexivity).
  pose proof (proj1 (fuel_room f n ltac:(lia) fuel)) as enough. fold budget in enough.
  destruct (Model.scan_exists budget n [] g (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
    ltac:(lia) (copy how) wf) as [out scanned].
  assert (residual:Run.buffered resv D n f extra out).
  { pose proof (provided wf f out fuel scanned) as service. fold budget extra in service.
    destruct out as [| |cut len prior h next err];[exact I|exact I|].
    apply service;[eapply buffered_error;exact scanned|].
    apply (buffered_room budget n [] g (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) cut len prior h next err);[lia|exact skip|exact empty| |exact wf| |exact scanned].
    - destruct bnd as [[_ low] _]. rewrite empty in low;lia.
    - unfold GzipReadFileHandleA.room,GzBoundS.gz_bndU,GzBoundS.GZ_BND,GZ_OFF_MAX in *;intuition lia. }
  pose proof (GzipReadAtFileA.entry_handle m d lb lib p g (conj (conj rep rh) (conj wq (conj ui copy))) owned wb) as hand.
  pose proof (proj1 rh) as mode.
  apply GzipReadFileLoopLiftA.entry;[lia|exact skip|]. apply A_zallocA.implMDA_prefix.
  eapply (GzipReadFileLoopEntryA.start resv D ticks L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk);
    [lia|exact width|exact mode|exact how|exact empty|exact eof|exact skip|exact file|exact pre|exact runtime|exact hand|exact dst|].
  intros r0 r1 r2 r3 r4 r5 j0 j8 j56 mid parent pin' hand' frame dst' first. apply evtF_done.
  eapply ImplAKit.implMDA_mono.
  - replace f with (budget+extra)%nat at 1 by (unfold extra;lia).
    eapply (Run.run resv D n f extra out L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      deep (proj2 width) residual budget mid d g []).
    + cbn [length Z.of_nat]. lia.
    + unfold Run.header,Run.frame,Run.frame_at. cbn [length Z.of_nat]. rewrite Z.sub_0_r,Z.add_0_r.
      split;[lia|]. do 5 (split;[assumption|]). split;[apply GzipReadFileHandleA.initial_room;[exact bnd|lia]|].
      exists junk,j0,j8,j56,s2,(wz (shadow_of p+14)),s9,ra,t0,t1,t2,r0,r1,r2,r3,r4,r5,a6,a7,t3,t4,t5,t6,fr,fc.
      split;[reflexivity|]. do 4 (split;[assumption|]). split;[|exact dst'].
      unfold GzReadSA.buf_bytesA. split;[split;[cbn;tauto|apply bytes_at_nil;split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]]|].
      unfold wr_at;split;[apply Z.leb_le;reflexivity|]. split;[cbn;apply Z.leb_le;reflexivity|intros j within;cbn in within;lia].
    + rewrite Z.sub_0_r. exact scanned.
  - intros [[bytes h] dx] sx Rx mx ret. eapply GzipReadFileReportedReturnA.prefix;
      [reflexivity|reflexivity|reflexivity|exact first|exact ret].
Qed.

Theorem selected {rc:runConstT} resv D g n : 33040<=D -> 0<n<=32768 -> GzipReadAtFileA.direct g n ->
  Request.on_pinned resv D g n (available resv D g n).
Proof.
  intros deep width direct. eapply Request.restrict_pinned;[|exact (selected_copy resv D g n deep width (empty_copy_direct g n direct))].
  intros d service wf f out fuel scanned. specialize (service wf f out fuel scanned).
  destruct out;[exact I|exact I|]. intros _ _;exact service.
Qed.

Definition terminal g n (d:ds) : Prop :=
  match scan g n d with Some (Model.Finished _ _ _ _) | Some (Model.Reported _ _ _ _ _) => True | _ => False end.

Theorem completed {rc:runConstT} resv D g n : 33040<=D -> 0<n<=32768 -> GzipReadAtFileA.direct g n ->
  Request.on_pinned resv D g n (terminal g n).
Proof.
  intros deep width direct. eapply Request.restrict_pinned;[|exact (selected resv D g n deep width direct)].
  intros d known wf f out enough scanned. unfold terminal in known;rewrite scanned in known.
  destruct out;first [exact known|contradiction].
Qed.

Theorem copy_at_handle {rc:runConstT} resv D g n : 33040<=D -> 0<n<=32768 -> empty_copy g ->
  (forall d,available_copy resv D g n d) -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof. intros deep width copy residual. eapply Request.total_pinned;[exact residual|exact (selected_copy resv D g n deep width copy)]. Qed.

Theorem at_handle_pinned {rc:runConstT} resv D g n : 33040<=D -> 0<n<=32768 -> GzipReadAtFileA.direct g n ->
  (forall d,available resv D g n d) -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof. intros deep width direct residual. eapply Request.total_pinned;[exact residual|exact (selected resv D g n deep width direct)]. Qed.
