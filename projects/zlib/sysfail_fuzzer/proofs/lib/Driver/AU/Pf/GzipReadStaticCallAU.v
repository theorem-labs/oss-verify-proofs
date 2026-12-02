(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzReadSAU GzReadSAUW2 GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadStaticAU GzipReadZeroContractAU GzipGetcInvokeAU
  GzipGetcReadTraceAU GzipRuntimePinAU GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation img := psegsAUS.
Local Notation io := AddrAUS.d_sc_io.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation impl := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA).
Section ReadCall.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := (@GzCallAU.gz_call_preA rc img AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc img (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Definition at_handle (depth:Z) (g:gzst) (n:Z) : Prop.
Proof.
  let contract:=eval hnf in (GzipReadZeroContractAU.at_length resv loc depth n) in
  lazymatch contract with
  | forall p h a1 a2 b, @?rest p h a1 a2 b => exact (forall p, rest p g (wz io) (wz n) io)
  end.
Defined.

Lemma from_length D g n : GzipReadZeroContractAU.at_length resv loc D n -> at_handle D g n.
Proof. intros all p;exact (all p g (wz io) (wz n) io). Qed.

 
Definition at_handle_when (runtime:(word->option byte)->word->Prop) (depth:Z) (g:gzst) (n:Z) : Prop.
Proof.
  let rec registers m tp term :=
    let head:=eval hnf in term in
    lazymatch head with
    | forall lo B:Z, @?rest lo B => exact (forall lo B:Z, runtime m tp -> rest lo B)
    | forall x:?ty, @?rest x =>
        let arg:=fresh "arg" in refine (forall arg:ty, _);registers m tp constr:(rest arg)
    end in
  let rec arguments term :=
    let head:=eval hnf in term in
    lazymatch head with
    | forall m:mem, @?body m =>
        refine (forall m:mem, _);
        let regs:=eval hnf in (body m) in
        lazymatch regs with
        | forall ra sp gp tp:word, @?rest ra sp gp tp =>
            refine (forall ra sp gp tp:word, _);registers m tp constr:(rest ra sp gp tp)
        end
    | forall x:?ty, @?rest x =>
        let arg:=fresh "arg" in refine (forall arg:ty, _);arguments constr:(rest arg)
    end in arguments constr:(at_handle depth g n).
Defined.

Definition at_handle_pinned := at_handle_when (GzipRuntimePinAU.pin img loc).

Lemma add_runtime runtime D g n : at_handle D g n -> at_handle_when runtime D g n.
Proof.
  intros native p address count width f sf fuel skip L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B _.
  exact (native p address count width f sf fuel skip L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B).
Qed.

Definition call_for (runtime:(word->option byte)->word->Prop) (child:Z->gzst->Z->Prop) : Prop :=
  forall F D L R m st d lb lib fk lo B p g n f sf
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop),
  let X:=fun a=>gzfpA (table d lib) p g a \/ GzReadP.in_buf io n a in
  child D g n -> 0<=n<=32768 -> 0<p<2^64 -> 0<D ->
  pre D GzReadPW2.GZREAD_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
  fpA F R -> sbufs_cellsA m -> runtime m tp -> handle m d lib p g ->
  gz_mode g=GZ_READ -> GzipGetcInvokeAU.conditions g -> GzBoundS.gz_bndU g -> GzReadSAUW2.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=sf)%nat ->
  (forall bytes g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' final lib',
    post D sp tp L R lb lib fk X lo m st' d' final lib' fc' B R' ->
    GzCallAU.gz_lkeepA d d' lib lib' -> gz_in_heapA (table d' lib') g' lib' ->
    GzCallAU.gz_bkeepA d d' lib (gzfpA (table d lib) p g) ->
    GzReadSAUW2.rd_hpostW2A gd gi snd p (bytes,g') final (table d' lib') ->
    GzReadSAU.buf_bytesA io bytes final -> GzReadSAUW2.blk_mkeepA g g' (table d lib) (table d' lib') ->
    (exists junk,rw_cells img final io [CB (Z.to_nat n) junk]) -> Z.of_nat (length bytes)<=n ->
    Q ((bytes,g'),d') st' R' (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (Z.of_nat (length bytes))) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None final (seg_rom img))) ->
  impl R (lift (GzipGetcReadTraceAU.read_n n g f sf) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_read) fc None m (seg_rom img)).
Definition call_with := call_for (GzCallAU.gz_locale_pinA img loc).
Theorem run_with runtime child :
  (forall m tp,runtime m tp -> GzCallAU.gz_locale_pinA img loc m tp) ->
  (forall D g n,child D g n -> at_handle_when runtime D g n) ->
  call_for runtime child.
Proof.
  intros locale selected F D L R m st d lb lib fk lo B p g n f sf ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q X spec width ptr depth entered fp scbuf pinned hand mode [eof fresh] bounded dpre fuel_ok skip_ok next.
  pose proof (selected D g n spec) as native. pose proof (locale m tp pinned) as locale_pin.
  pose proof entered as [(_ & _ & _ & _ & ceiling & sys & _ & _ & floor & _) (thread & _)].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@RunDraw.atop_range rc) as atop.
  pose proof (proj1 (proj2 (proj1 hand)) mode) as (rh & wq & ui & wb & copy).
  assert (buffer:GzReadSAU.buf_preA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA p g io n m (table d lib) tp).
  { destruct (Z.eq_dec n 0) as [->|positive].
    - split;[|split;[lia|intros x within;unfold GzReadP.in_buf in within;lia]].
      exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|]. unfold wr_at;split;[lia|]. split;[cbn;lia|intros j within;cbn in within;lia].
    - destruct (GzipReadStaticAU.arguments resv D GzReadPW2.GZREAD_TICKS_W F L R m st d lb lib fk ra sp tp fc lo B p g
        (Z.to_nat n) entered fp scbuf hand ltac:(rewrite Z2Nat.id;lia)) as [buf _].
      cbv zeta in buf;now rewrite Z2Nat.id in buf by lia. }
  eapply ImplAKit.implMDA_mono.
  { eapply (native p eq_refl ltac:(apply unsigned_lit;lia) width f sf fuel_ok skip_ok L R d st
      lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 fr fc lo B pinned).
    - split;[apply unsigned_lit;lia|auto].
    - exact entered.
    - exact (proj1 (proj1 hand)).
    - apply GzEntryKitAU.gz_in_heap_appA;exact (proj2 hand).
    - repeat first [exact (proj1 ptr)|exact rh|exact wq|exact ui|exact wb|exact copy|exact (GzipGetcInvokeAU.msgok m d lib p g hand)|exact bounded|exact eof|exact fresh|split].
    - exact dpre.
    - subst tp. split;[exact GzCallInstSAU.gzc_errno_alignA|]. split;[exact buffer|].
      assert (tls:io+32768<=bv_unsigned (wz GzCallInstSAU.gzc_RATPA)-48) by (apply Z.leb_le;reflexivity).
      assert (locale_off:io+32768<=loc+40 \/ loc+48<=io) by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
      split;[intros;lia|]. split;[apply Z.ltb_lt;reflexivity|].
      split;[unfold GzReadP.in_buf,GzCallAU.gz_locale_fpA;intros;lia|exact locale_pin].
    - assert (bottom:io+32768<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
      unfold GzReadP.in_buf;intros a within;split;[left|];lia.
    - intros a within. right;left. rewrite AInstanceFSAU.AI_SA_aci.
      apply (GlobalShadowAU.covb_in_ranges _ a io (io+32769));[unfold GzReadP.in_buf in within;lia|vm_compute;reflexivity]. }
  intros [[bytes g'] dx] sx Rx ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 &
    fr' & fc' & final & lib' & -> & after & kept & owned & blocks & fields & data & ids & cells & count).
  eapply next with (lib':=lib');eassumption.
Qed.
Theorem run_handle : call_with at_handle.
Proof. apply run_with;[intros m tp ok;exact ok|intros;now apply add_runtime]. Qed.
Theorem run_pinned : call_for (GzipRuntimePinAU.pin img loc) at_handle_pinned.
Proof. apply run_with;[intros m tp ok;exact (proj1 ok)|intros D g n ok;exact ok]. Qed.
Theorem run : call_with (fun D _ n=>GzipReadZeroContractAU.at_length resv loc D n).
Proof.
  intros F D L R m st d lb lib fk lo B p g n f sf ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q X all.
  exact (run_handle F D L R m st d lb lib fk lo B p g n f sf ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q (from_length D g n all)).
Qed.
Lemma from_public D g n : GzipGetcInvokeAU.specification resv D -> at_handle_pinned D g n.
Proof.
  intro native. apply add_runtime. intro p. exact (native p g (wz io) (wz n) io n).
Qed.
Theorem run_public : call_for (GzipRuntimePinAU.pin img loc) (fun D _ _ => GzipGetcInvokeAU.specification resv D).
Proof. apply run_with;[intros m tp pinned;exact (proj1 pinned)|exact from_public]. Qed.
End ReadCall.
