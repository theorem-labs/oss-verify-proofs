(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA GzReadSAU GzReadSAUW2 GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcNestedAU GzipGetcScratchAU GzipGetcHeadAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Contracts := GzReadSAUW2.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Notation sh := ShadowA.shadow_of.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation blocks := GzCallAU.gz_blocksA.
Definition conditions g :=
  (gz_how g<>COPY -> gz_eof g<>0 -> gz_again g=0 \/ gz_avail_in g=0) /\
  (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0).
Lemma no_retry g : gz_again g=0 -> (gz_size g=0 -> gz_how g=LOOK) -> conditions g.
Proof. intros again fresh. split;[intros;now left|auto]. Qed.
Lemma clear g : conditions g -> conditions (gz_error_m g 0 None None).
Proof. intros H;exact H. Qed.
Section Refill.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Definition specification := @Contracts.gz_read_stmtSAUW2K rc heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_aclientA AI) loc resv gd gi.
 
Definition at_one child_depth : Prop :=
  ltac:(let statement := eval hnf in (specification child_depth) in
    lazymatch statement with
    | forall (p:Z) (g:gzst) (a1 a2:word) (b n:Z), @?body p g a1 a2 b n =>
        exact (forall p g a1 a2 b, body p g a1 a2 b 1)
    end).
Definition read_one g fuel skip_fuel := fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel skip_fuel fuel 1 g.

Lemma msgok m d lib p g : handle m d lib p g -> GzReadRun.gz_msgok g.
Proof.
  intros [[(pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 &
    _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & msg & _) & _) _] _] err.
  unfold GzStateAU.msg_okA in msg. destruct (gz_msg g);[reflexivity|tauto].
Qed.

Definition service child_depth (eligible:gzst->Prop) : Prop := forall L R mm st d lb lib fk lo bound fb q tp fc p g
    fuel skip_fuel gp t0 t1 t2 a3 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q,
  let dest:=fb+32 in let ret:=pc 0x244 in
  pre child_depth GzReadPW2.GZREAD_TICKS_W L R mm st d lb lib (fake fb::fk) ret (wz q) tp fc lo bound ->
  pin mm tp -> handle mm d lib p g -> 0<fb -> fb mod 64=0 -> B.ablk fb (fb+64) ->
  rw_cells image mm (sh fb) (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]) ->
  ATOP<=q-child_depth -> ATOP<=bound -> bv_unsigned (wz q)=q ->
  0<p<2^64 -> gz_mode g=GZ_READ -> eligible g -> GzBoundS.gz_bndU g ->
  Contracts.rd_f2sA g d -> (GzReadM.GZ_RD_FUEL<=fuel)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=skip_fuel)%nat ->
  (forall bytes g' d' st' R' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc' mf lib',
    post child_depth (wz q) tp L R lb lib (fake fb::fk) (fun a=>fp d lib p g a \/ GzReadP.in_buf dest 1 a)
      lo mm st' d' mf lib' fc' bound R' ->
    GzCallAU.gz_lkeepA d d' lib lib' -> GzStateBlkA.gz_in_heapA (table d' lib') g' lib' ->
    GzCallAU.gz_bkeepA d d' lib (fp d lib p g) ->
    Contracts.rd_hpostW2A gd gi snd p (bytes,g') mf (table d' lib') ->
    GzReadSAU.buf_bytesA dest bytes mf -> Contracts.blk_mkeepA g g' (table d lib) (table d' lib') ->
    (exists junk,rw_cells image mf dest [CB 1 junk]) -> Z.of_nat (length bytes)<=1 ->
    Q ((bytes,g'),d') st' R' (MS (mkR ret (wz q) gp tp t0' t1' t2' x0 x1 (wz (Z.of_nat (length bytes))) a1' a2' a3' a4'
      a5' a6' a7' x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3' t4' t5' t6') fr' ret fc' None mf (seg_rom image))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (read_one g fuel skip_fuel) d) st Q
    (MS (mkR ret (wz q) gp tp t0 t1 t2 x0 x1 (wz p) (wz dest) (wz 1) a3 a4 a5 a6 a7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_read) fc None mm (seg_rom image)).
Theorem from_one child_depth : at_one child_depth -> service child_depth conditions.
Proof.
  intros native L R mm st d lb lib fk lo bound fb q tp fc p g fuel skip_fuel gp t0 t1 t2 a3 a4 a5 a6 a7
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q dest ret entered pin' present live aligned geo shadow safe limit unsigned pos mode [retry init] bounded dpre f_ok sf_ok next.
  pose proof (proj1 (proj2 entered)) as thread_ok.
  assert (hp:heap L R (ModelA.psa_m st) (fake fb::blocks lb lib fk) mm).
  { unfold blocks. eapply H.AI_perm;[apply Permutation_sym,Permutation_middle|exact (proj1 (proj1 entered))]. }
  destruct (GzipGetcScratchAU.buffer_live L R mm (ModelA.psa_m st) lb lib fk fb d p g q child_depth bound live aligned geo hp shadow present safe limit)
    as (buf & tls & positive & locale & frame & client). fold dest in buf,tls,positive,locale,frame,client.
  pose proof (B.ablk_lin _ _ geo) as (_ & _ & _ & ceiling).
  assert (ud:bv_unsigned (wz dest)=dest) by (apply wa_unsigned;unfold dest;lia).
  assert (owned:GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib)).
  { destruct (proj2 present) as (ids & members & injective). split;[exact ids|]. split;[|exact injective].
    intros b inside. destruct (members b inside) as (k & mapped & listed). exists k;split;[exact mapped|apply in_or_app;now right]. }
  pose proof (native p g (wz dest) (wz 1) dest ud eq_refl ltac:(unfold GzReadM.GZ_RD_LEN_MAX;lia) fuel skip_fuel f_ok sf_ok
    L R d st lb lib (fake fb::fk) mm ret (wz q) gp tp t0 t1 t2 x0 x1 (wz p) (wz dest) (wz 1) a3 a4 a5 a6 a7
    x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr fc lo bound) as called.
  destruct ((proj1 (proj2 (proj1 present))) mode) as (rh & wq & ui & wb & copy).
  eapply IK.implMDA_mono.
  - apply called.
    + split;[apply wa_unsigned;lia|auto].
    + exact entered.
    + exact (proj1 (proj1 present)).
    + exact owned.
    + repeat first [exact rh|exact wq|exact ui|exact wb|exact copy|exact (msgok mm d lib p g present)|exact bounded|
         solve [lia]|exact retry|exact init|split].
    + exact dpre.
    + rewrite thread_ok in pin' |- *. repeat first [exact buf|exact tls|exact positive|exact locale|exact (proj1 pin')|exact C.gzc_errno_alignA|split].
    + now rewrite unsigned.
    + now rewrite unsigned.
  - intros [[bytes g'] d'] st' R' ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & fr' & fc' & mf & lib' &
      -> & after & listed & members & kept & rep & buffer & mapped & allocated & count).
    replace (ret_pc ret) with ret by (apply bv_eq;reflexivity).
    eapply next; eassumption.
Qed.
Theorem from_contract child_depth : specification child_depth -> service child_depth conditions.
Proof. intros native. apply from_one. exact (fun p g a1 a2 b => native p g a1 a2 b 1). Qed.


Theorem read_live child_depth L R mm st d lb lib fk lo bound fb q tp fc p g
    fuel skip_fuel gp t0 t1 t2 a3 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q :
  let dest:=fb+32 in let ret:=pc 0x244 in
  specification child_depth ->
  pre child_depth GzReadPW2.GZREAD_TICKS_W L R mm st d lb lib (fake fb::fk) ret (wz q) tp fc lo bound ->
  pin mm tp -> handle mm d lib p g -> 0<fb -> fb mod 64=0 -> B.ablk fb (fb+64) ->
  rw_cells image mm (sh fb) (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]) ->
  ATOP<=q-child_depth -> ATOP<=bound -> bv_unsigned (wz q)=q ->
  0<p<2^64 -> gz_mode g=GZ_READ -> conditions g -> GzBoundS.gz_bndU g ->
  Contracts.rd_f2sA g d -> (GzReadM.GZ_RD_FUEL<=fuel)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=skip_fuel)%nat ->
  (forall bytes g' d' st' R' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc' mf lib',
    post child_depth (wz q) tp L R lb lib (fake fb::fk) (fun a=>fp d lib p g a \/ GzReadP.in_buf dest 1 a)
      lo mm st' d' mf lib' fc' bound R' ->
    GzCallAU.gz_lkeepA d d' lib lib' -> GzStateBlkA.gz_in_heapA (table d' lib') g' lib' ->
    GzCallAU.gz_bkeepA d d' lib (fp d lib p g) ->
    Contracts.rd_hpostW2A gd gi snd p (bytes,g') mf (table d' lib') ->
    GzReadSAU.buf_bytesA dest bytes mf -> Contracts.blk_mkeepA g g' (table d lib) (table d' lib') ->
    (exists junk,rw_cells image mf dest [CB 1 junk]) -> Z.of_nat (length bytes)<=1 ->
    Q ((bytes,g'),d') st' R' (MS (mkR ret (wz q) gp tp t0' t1' t2' x0 x1 (wz (Z.of_nat (length bytes))) a1' a2' a3' a4'
      a5' a6' a7' x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3' t4' t5' t6') fr' ret fc' None mf (seg_rom image))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (read_one g fuel skip_fuel) d) st Q
    (MS (mkR ret (wz q) gp tp t0 t1 t2 x0 x1 (wz p) (wz dest) (wz 1) a3 a4 a5 a6 a7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_read) fc None mm (seg_rom image)).
Proof.
  intros dest ret native. exact (from_contract child_depth native L R mm st d lb lib fk lo bound fb q tp fc p g fuel skip_fuel gp t0 t1 t2
    a3 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q).
Qed.
Theorem read_from eligible child_depth outer_depth ticks L R m mm st d lb lib fk lo bound fb ra sp tp fc s0 s1 s2 s3 s4 s5 s6 s7 s8 p g
    fuel skip_fuel gp t0 t1 t2 a3 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q :
  let q:=32*((bv_unsigned sp-96)/32) in let dest:=fb+32 in let ret:=pc 0x244 in
  service child_depth eligible -> 4224<=outer_depth -> 0<child_depth<=outer_depth-112 -> GzReadPW2.GZREAD_TICKS_W<=ticks ->
  pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound -> pin m tp -> handle m d lib p g ->
  GzipGetcHeadAU.ready L R m mm (ModelA.psa_m st) (blocks lb lib fk) (bv_unsigned sp) lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  0<p<2^64 -> gz_mode g=GZ_READ -> eligible g -> GzBoundS.gz_bndU g ->
  Contracts.rd_f2sA g d -> (GzReadM.GZ_RD_FUEL<=fuel)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=skip_fuel)%nat ->
  (forall bytes g' d' st' R' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc' mf lib',
    post child_depth (wz q) tp L R lb lib (fake fb::fk) (fun a=>fp d lib p g a \/ GzReadP.in_buf dest 1 a)
      lo mm st' d' mf lib' fc' bound R' ->
    GzCallAU.gz_lkeepA d d' lib lib' -> GzStateBlkA.gz_in_heapA (table d' lib') g' lib' ->
    GzCallAU.gz_bkeepA d d' lib (fp d lib p g) ->
    Contracts.rd_hpostW2A gd gi snd p (bytes,g') mf (table d' lib') ->
    GzReadSAU.buf_bytesA dest bytes mf -> Contracts.blk_mkeepA g g' (table d lib) (table d' lib') ->
    (exists junk,rw_cells image mf dest [CB 1 junk]) -> Z.of_nat (length bytes)<=1 ->
    Q ((bytes,g'),d') st' R' (MS (mkR ret (wz q) gp tp t0' t1' t2' x0 x1 (wz (Z.of_nat (length bytes))) a1' a2' a3' a4'
      a5' a6' a7' x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3' t4' t5' t6') fr' ret fc' None mf (seg_rom image))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (read_one g fuel skip_fuel) d) st Q
    (MS (mkR ret (wz q) gp tp t0 t1 t2 x0 x1 (wz p) (wz dest) (wz 1) a3 a4 a5 a6 a7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_read) fc None mm (seg_rom image)).
Proof.
  intros q dest ret native deep fits budget entry pinned hand ready pos mode conditions bounded dpre f_ok sf_ok next.
  destruct (GzipGetcNestedAU.push resv outer_depth ticks L R m mm st d lb lib fk lo bound fb ra sp tp fc
    s0 s1 s2 s3 s4 s5 s6 s7 s8 p g child_depth GzReadPW2.GZREAD_TICKS_W ret deep fits budget eq_refl entry pinned hand ready)
    as (entered & pin' & present & safe & limit & unsigned). fold q in entered,safe,unsigned.
  destruct ready as (live & aligned & geo & _ & _ & _ & _ & _ & _ & _ & _ & _ & shadow & _).
  eapply (native L R mm st d lb lib fk lo bound fb q tp fc p g);eassumption.
Qed.
Theorem read child_depth outer_depth ticks L R m mm st d lb lib fk lo bound fb ra sp tp fc s0 s1 s2 s3 s4 s5 s6 s7 s8 p g
    fuel skip_fuel gp t0 t1 t2 a3 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q :
  let q:=32*((bv_unsigned sp-96)/32) in let dest:=fb+32 in let ret:=pc 0x244 in
  specification child_depth -> 4224<=outer_depth -> 0<child_depth<=outer_depth-112 -> GzReadPW2.GZREAD_TICKS_W<=ticks ->
  pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound -> pin m tp -> handle m d lib p g ->
  GzipGetcHeadAU.ready L R m mm (ModelA.psa_m st) (blocks lb lib fk) (bv_unsigned sp) lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  0<p<2^64 -> gz_mode g=GZ_READ -> conditions g -> GzBoundS.gz_bndU g ->
  Contracts.rd_f2sA g d -> (GzReadM.GZ_RD_FUEL<=fuel)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=skip_fuel)%nat ->
  (forall bytes g' d' st' R' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc' mf lib',
    post child_depth (wz q) tp L R lb lib (fake fb::fk) (fun a=>fp d lib p g a \/ GzReadP.in_buf dest 1 a)
      lo mm st' d' mf lib' fc' bound R' ->
    GzCallAU.gz_lkeepA d d' lib lib' -> GzStateBlkA.gz_in_heapA (table d' lib') g' lib' ->
    GzCallAU.gz_bkeepA d d' lib (fp d lib p g) ->
    Contracts.rd_hpostW2A gd gi snd p (bytes,g') mf (table d' lib') ->
    GzReadSAU.buf_bytesA dest bytes mf -> Contracts.blk_mkeepA g g' (table d lib) (table d' lib') ->
    (exists junk,rw_cells image mf dest [CB 1 junk]) -> Z.of_nat (length bytes)<=1 ->
    Q ((bytes,g'),d') st' R' (MS (mkR ret (wz q) gp tp t0' t1' t2' x0 x1 (wz (Z.of_nat (length bytes))) a1' a2' a3' a4'
      a5' a6' a7' x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3' t4' t5' t6') fr' ret fc' None mf (seg_rom image))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (read_one g fuel skip_fuel) d) st Q
    (MS (mkR ret (wz q) gp tp t0 t1 t2 x0 x1 (wz p) (wz dest) (wz 1) a3 a4 a5 a6 a7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_read) fc None mm (seg_rom image)).
Proof.
  intros q dest ret native. apply (read_from conditions child_depth outer_depth ticks L R m mm st d lb lib fk lo bound fb ra sp tp fc
    s0 s1 s2 s3 s4 s5 s6 s7 s8 p g fuel skip_fuel gp t0 t1 t2 a3 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    t3 t4 t5 t6 fr Q (from_contract child_depth native)).
Qed.
End Refill.
