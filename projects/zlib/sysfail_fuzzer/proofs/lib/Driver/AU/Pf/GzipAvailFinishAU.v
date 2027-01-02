(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailPrepareAU GzipAvailStartAU
  GzipAvailOuterAU GzipRuntimePinAU WriterDirectAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:=GzipAvailPrepareAU. Module F:=GzipAvailFrameAU. Module O:=GzipAvailOuterAU. Module C:=GzCallInstSAU.
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)). Local Notation mem:=(word->option byte).
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).

Definition stores (p:Z) := [(p+88,p+92);(p+136,p+148)].
Definition returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc (m:mem) ms :=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) fc None m (seg_rom psegsAUS).
Definition written m p base pending eof :=
  rw_cells psegsAUS m (p+88) [C4 (wz eof)] /\
  rw_cells psegsAUS m (p+136) [C8 (wz base)] /\ rw_cells psegsAUS m (p+144) [C4 (wz pending)].

Section Finish.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma handle_kept D T L R m mf st d lb lib fk ra sp tp fc lo B low high start n table p g bi obj self nin :
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  P.blocks table lib p g bi obj self -> P.fields m p g nin (ab3_addr obj) ->
  lo<=low -> ab3_addr obj<=start -> start+n<=ab3_addr obj+ab3_size obj -> amem_rng start n ->
  munch (F.writes low high tp start n) m mf -> wmono psegsAUS m mf -> P.fields mf p g nin (ab3_addr obj).
Proof.
  intros [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) (thread & _)] region before bottom left right app mu wm.
  destruct region as [_ above below _ _ addr hsize hbase hend apart _].
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc).
  assert (fixed:0<AddrAUS.img_hi /\ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
     errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi /\ AddrAUS.img_hi<=SHB)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  assert (same:forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
      rw_cells psegsAUS m a cs -> rw_cells psegsAUS mf a cs).
  { intros a cs l r cell. eapply rw_cells_transport;[exact cell|exact mu|exact wm|].
    unfold F.writes,TrampSysStmt.errno_ivl;rewrite thread;cbn [disjoint_from];intuition lia. }
  destruct before as [block fd cap buf retry eof next avail]. constructor.
  { eapply gz_blkA_munch;[lia| |exact block|exact mu]. intros y band.
    unfold F.writes,TrampSysStmt.errno_ivl;rewrite thread;cbn [outside];unfold amem_rng,HIGHMEM_LO,SHB in *;intuition lia. }
  all:eapply same;[lia|cbn [cells_size csize];lia|eassumption].
Qed.

Definition all_flags (p:Z) := [(p+76,p+92);(p+136,p+148)].
Lemma accept_flags D T L R m mf st d lb lib fk ra sp tp fc lo B table p g bi obj self bytes :
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  P.blocks table lib p g bi obj self -> count bytes<=ab3_size obj ->
  rw_cells psegsAUS m (ab3_addr obj) [CB (length bytes) bytes] -> shz psegsAUS m (ab3_addr obj) (count bytes) ->
  gz_blkA m p -> munch (all_flags p) m mf -> wmono psegsAUS m mf -> mem_inv psegsAUS mf ->
  F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ weak mf tp /\ (strong m tp->strong mf tp) /\
  rw_cells psegsAUS mf (ab3_addr obj) [CB (length bytes) bytes] /\ shz psegsAUS mf (ab3_addr obj) (count bytes) /\ gz_blkA mf p.
Proof.
  intros deep call pin region fit data clean blk mu wm valid.
  destruct region as [_ above below _ selfmem addr hsize hbase hend apart _].
  pose proof call as [(_ & _ & _ & _ & _ & sys & errno & _ & floor & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  assert (fixed:0<AddrAUS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  pose proof (O.heap_store resv D T L R st d lb lib fk lo B ra sp tp fc m mf lo (p+76) 72 self
    (DslZlibS.zt_errno (DState.d_t d)) deep call pin (Z.le_refl _) selfmem ltac:(lia) ltac:(lia) ltac:(lia)) as restore.
  rewrite O.state_same in restore. destruct restore as (after & pinned & keep).
  - eapply munch_weaken;[|exact mu]. intros x off;unfold all_flags;cbn [outside] in *;intuition lia.
  - exact wm.
  - exact valid.
  - eapply rw_cells_transport;[exact (proj1 errno)|exact mu|exact wm|]. rewrite thread;unfold all_flags;cbn [disjoint_from cells_size csize];intuition lia.
  - split;[exact after|]. split;[exact pinned|]. split;[exact keep|].
    assert (out:forall y,SHB<=y<HIGHMEM_LO -> outside (all_flags p) y).
    { intros y band. destruct blk as (_ & _ & app). unfold all_flags;cbn [outside];unfold amem_rng,HIGHMEM_LO,SHB in *;intuition lia. }
    split;[eapply rw_cells_transport;[exact data|exact mu|exact wm|unfold all_flags;cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r;intuition lia]|].
    split;[|eapply gz_blkA_munch;[lia|exact out|exact blk|exact mu]].
    eapply GzLeafStateAU.shz_agreeA;[lia|exact clean| |].
    all:try (intros x band);apply mu;rewrite wa_unsigned;try apply out;
      match goal with |- context [shadow_of ?y]=>pose proof (@ATOP_hi rc);pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 y ltac:(lia)) end;
      unfold SHB,HIGHMEM_LO in *;intuition lia.
Qed.
Lemma accept D T L R m mf st d lb lib fk ra sp tp fc lo B table p g bi obj self bytes :
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  P.blocks table lib p g bi obj self -> count bytes<=ab3_size obj ->
  rw_cells psegsAUS m (ab3_addr obj) [CB (length bytes) bytes] -> shz psegsAUS m (ab3_addr obj) (count bytes) ->
  gz_blkA m p -> munch (stores p) m mf -> wmono psegsAUS m mf -> mem_inv psegsAUS mf ->
  F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ weak mf tp /\ (strong m tp->strong mf tp) /\
  rw_cells psegsAUS mf (ab3_addr obj) [CB (length bytes) bytes] /\ shz psegsAUS mf (ab3_addr obj) (count bytes) /\ gz_blkA mf p.
Proof.
  intros depth entry pin blocks size data clean blk changes mono valid.
  eapply accept_flags;[exact depth|exact entry|exact pin|exact blocks|exact size|exact data|exact clean|exact blk| |exact mono|exact valid].
  eapply munch_weaken;[|exact changes]. intros x away;unfold stores,all_flags in *;cbn [outside] in *;intuition lia.
Qed.

Definition flag_window (p:Z) (again:bool) := if again then [(p+76,p+80)] else [(p+88,p+92)].
Definition terminal_stores (p:Z) (again:bool) := if again then [(p+76,p+80);(p+136,p+148)] else stores p.
Definition flagged p (again:bool) (m mb:mem) eof :=
  rw_cells psegsAUS mb (p+88) [C4 (wz eof)] /\ rw_cells psegsAUS mb (p+76) [C4 (wz (if again then 1 else 0))] /\
  munch (flag_window p again) m mb /\ wmono psegsAUS m mb /\ mem_inv psegsAUS mb.
Lemma eof_step p m mb flag :
  rw_cells psegsAUS m (p+76) [C4 (wz 0)] -> rw_cells psegsAUS mb (p+88) [C4 (wz flag)] ->
  munch [(p+88,p+92)] m mb -> wmono psegsAUS m mb -> mem_inv psegsAUS mb -> flagged p false m mb flag.
Proof.
  intros retry eof changed mono valid. split;[exact eof|]. split;[|auto].
  eapply rw_cells_transport;[exact retry|exact changed|exact mono|cbn [disjoint_from cells_size csize];intuition lia].
Qed.
Lemma retry_step p m mb :
  rw_cells psegsAUS m (p+88) [C4 (wz 0)] -> rw_cells psegsAUS mb (p+76) [C4 (wz 1)] ->
  munch [(p+76,p+80)] m mb -> wmono psegsAUS m mb -> mem_inv psegsAUS mb -> flagged p true m mb 0.
Proof.
  intros eof retry changed mono valid. split;[|auto].
  eapply rw_cells_transport;[exact eof|exact changed|exact mono|cbn [disjoint_from cells_size csize];intuition lia].
Qed.
Definition accepted_flag (again:bool) D T L R st d lb lib fk ra sp tp fc lo B p base pending flag (old:list byte)
    (m0 mf:mem) phase (bytes:list byte) :=
  written mf p base pending flag /\ rw_cells psegsAUS mf (p+76) [C4 (wz (if again then 1 else 0))] /\
  F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ weak mf tp /\ (strong m0 tp->strong mf tp) /\
  rw_cells psegsAUS mf base [CB (length old) bytes] /\ shz psegsAUS mf base (count old) /\ gz_blkA mf p /\
  munch (terminal_stores p again++phase) m0 mf /\ wmono psegsAUS m0 mf.

Definition accepted := accepted_flag false.

Lemma complete_flag (again:bool) D T L R st d lb lib fk ra sp tp fc lo B table p g bi obj self (old bytes:list byte)
    m0 m mb mf phase pending flag :
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp -> (strong m0 tp -> strong m tp) ->
  P.blocks table lib p g bi obj self -> count old<=ab3_size obj -> length bytes=length old ->
  rw_cells psegsAUS m (ab3_addr obj) [CB (length old) bytes] -> shz psegsAUS m (ab3_addr obj) (count old) ->
  gz_blkA m p -> munch phase m0 m -> wmono psegsAUS m0 m ->
  rw_cells psegsAUS mb (p+88) [C4 (wz flag)] -> rw_cells psegsAUS mb (p+76) [C4 (wz (if again then 1 else 0))] -> munch (flag_window p again) m mb -> wmono psegsAUS m mb ->
  rw_cells psegsAUS mf (p+144) [C4 (wz pending)] -> rw_cells psegsAUS mf (p+136) [C8 (wz (ab3_addr obj))] ->
  munch [(p+144,p+148);(p+136,p+144)] mb mf -> wmono psegsAUS mb mf -> mem_inv psegsAUS mf ->
  accepted_flag again D T L R st d lb lib fk ra sp tp fc lo B p (ab3_addr obj) pending flag old m0 mf phase bytes.
Proof.
  intros deep parent pin kp region fits len data clean blk reads mono eofb retryb mue wme countf nextf muf wmf good.
  assert (finished:munch (terminal_stores p again) m mf).
  { eapply munch_trans;[eapply munch_weaken;[|exact mue]|eapply munch_weaken;[|exact muf]].
    all:destruct again;intros x away;unfold terminal_stores,flag_window,stores in *;cbn [outside] in *;intuition lia. }
  pose proof (wmono_trans _ _ _ _ wme wmf) as wm.
  assert (eoff:rw_cells psegsAUS mf (p+88) [C4 (wz flag)]).
  { eapply rw_cells_transport;[exact eofb|exact muf|exact wmf|cbn [disjoint_from cells_size csize];intuition lia]. }
  assert (retryf:rw_cells psegsAUS mf (p+76) [C4 (wz (if again then 1 else 0))]).
  { eapply rw_cells_transport;[exact retryb|exact muf|exact wmf|cbn [disjoint_from cells_size csize];intuition lia]. }
  assert (data':rw_cells psegsAUS m (ab3_addr obj) [CB (length bytes) bytes]) by (now rewrite len).
  assert (clean':shz psegsAUS m (ab3_addr obj) (count bytes)) by (now rewrite len).
  assert (wide:munch (all_flags p) m mf).
  { eapply munch_weaken;[|exact finished]. destruct again;intros x away;unfold all_flags,terminal_stores,stores in *;cbn [outside] in *;intuition lia. }
  destruct (accept_flags D T L R m mf st d lb lib fk ra sp tp fc lo B table p g bi obj self bytes
    deep parent pin region ltac:(now rewrite len) data' clean' blk wide wm good) as (finalpre & pinf & keep & out & sf & blockf).
  rewrite len in out,sf. split;[exact (conj eoff (conj nextf countf))|]. split;[exact retryf|]. split;[exact finalpre|]. split;[exact pinf|].
  split;[intuition|]. split;[exact out|]. split;[exact sf|]. split;[exact blockf|]. split;[|eapply wmono_trans;eassumption].
  eapply munch_trans;[eapply munch_weaken;[|exact reads]|eapply munch_weaken;[|exact finished]].
  all:destruct again;intros x away;unfold terminal_stores,stores in *;cbn [List.app outside] in *;tauto.
Qed.
Lemma complete D T L R st d lb lib fk ra sp tp fc lo B table p g bi obj self (old bytes:list byte)
    m0 m mb mf phase pending flag :
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp -> (strong m0 tp -> strong m tp) ->
  P.blocks table lib p g bi obj self -> count old<=ab3_size obj -> length bytes=length old ->
  rw_cells psegsAUS m (ab3_addr obj) [CB (length old) bytes] -> shz psegsAUS m (ab3_addr obj) (count old) ->
  gz_blkA m p -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] -> munch phase m0 m -> wmono psegsAUS m0 m ->
  rw_cells psegsAUS mb (p+88) [C4 (wz flag)] -> munch [(p+88,p+92)] m mb -> wmono psegsAUS m mb ->
  rw_cells psegsAUS mf (p+144) [C4 (wz pending)] -> rw_cells psegsAUS mf (p+136) [C8 (wz (ab3_addr obj))] ->
  munch [(p+144,p+148);(p+136,p+144)] mb mf -> wmono psegsAUS mb mf -> mem_inv psegsAUS mf ->
  accepted D T L R st d lb lib fk ra sp tp fc lo B p (ab3_addr obj) pending flag old m0 mf phase bytes.
Proof.
  intros deep parent pin kp region fits len data clean blk retry reads mono eofb mue wme countf nextf muf wmf good.
  assert (retryb:rw_cells psegsAUS mb (p+76) [C4 (wz 0)]).
  { eapply rw_cells_transport;[exact retry|exact mue|exact wme|cbn [disjoint_from cells_size csize];intuition lia]. }
  exact (complete_flag false D T L R st d lb lib fk ra sp tp fc lo B table p g bi obj self old bytes m0 m mb mf phase pending flag
    deep parent pin kp region fits len data clean blk reads mono eofb retryb mue wme countf nextf muf wmf good).
Qed.
End Finish.
