(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame FP ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzGetsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzWriteSAU GzRepsCAU GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRefillWalkAU GzipGetsBufferedCopyAU 
  GzipGetsMemchrAU GzipGetsMemchrWindowAU GzipReadSourceAU CharNativeRepresentationAU GzipGetcCallerAU GzipGetcBufferedFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsLineCopyA.
Import ListNotations.
Local Open Scope Z_scope.
Module W := GzipGetsMemchrWindowAU.
Module Copy := GzipGetsBufferedCopyAU.
Module G := GzipBufferedGets.
Module C := GzCallInstSAU.
Module Cell := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_gzgets+off)).
Local Notation io := AddrAUS.d_sc_io.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Definition searched {rc:runConstT} resv D T L R m st d lb lib fk p g n dst lo B ra sp gp tp r6 r7 fr fc ms :=
  let top:=bv_unsigned sp in let left:=n-1 in let cap:=Z.min (gz_have g) left in
  exists cursor mx u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6,
    ms=Copy.entry_at dst top p cursor cap left (GzipGetsLineCopyA.found_at cursor (GzGetsM.eol_index (G.chunk g left) 0))
      r6 r7 (pc 476) gp tp u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 fr fc mx /\
    AddrAUS.img_hi<=cursor /\ cursor+cap<=lo /\ rw_cells psegsAUS mx (p+8) [C8 (wz cursor)] /\
    GzipGetcCallerAU.pre resv D T L R mx st d lb lib fk ra sp tp fc lo B /\ handle mx d lib p g /\
    munch [(top-2352,top-144)] m mx /\ wmono psegsAUS m mx /\ mem_inv psegsAUS mx /\ stk psegsAUS mx lo (top-144).

Definition cursor_at observed m p :=
  match observed with None=>True | Some cursor=>rw_cells psegsAUS m (p+8) [C8 (wz cursor)] end.

Definition start_with code observed p top g left dst gp tp r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :=
  match observed with
  | None=>MS (GzipGetsRefillWalkAU.loop_regs p top (pc 404) gp tp t0 t1 t2 code a1 a2 a3 a4 a5 a6 a7
      (wz dst) r6 r7 r8 r10 left t3 t4 t5 t6) fr (pc 404) fc None m (seg_rom psegsAUS)
  | Some cursor=>let cap:=Z.min (gz_have g) left in
    MS (GzipGetsRefillWalkAU.loop_regs p top (pc 476) gp tp t0 t1 t2 (wz cursor) (wz 10) (wz cap) a3 a4 a5 a6 a7
      (wz dst) r6 r7 (wz cursor) (wz cap) left t3 t4 t5 t6) fr (wz AddrAUS.f___interceptor_trampoline_memchr) fc None m (seg_rom psegsAUS)
  end.

Definition start := start_with (wz 0).

Theorem run_with {rc:runConstT} code observed resv D T L R m st d lb lib fk p g n dst lo B ra sp gp tp
    r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc (known:cursor_at observed m p) :
  let top:=bv_unsigned sp in let left:=n-1 in
  4368<=D -> GzipGetcCallerAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<gz_have g -> 1<n<=32768 ->
  evtF psegsAUS R (searched resv D T L R m st d lb lib fk p g n dst lo B ra sp gp tp r6 r7 fr fc)
    (start_with code observed p top g left dst gp tp r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top left deep orig hand mode have width.
  pose proof orig as [(heap & _ & _ & _ & cap_sp & sys & _ & _ & floor & valid & _ & _ & _ & _ &
    (stack_fp & _ & image & _) & _) (_ & _ & _ & _ & ceiling & _ & _ & _ & _ & _ & _ & stack_limit & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  change (ATOP+4096<=lo) in floor. fold top in cap_sp,stack,room,stack_limit.
  destruct (GzipGetcBufferedFrameAU.block m d lib p g hand) as (obj & member & address & obj_size).
  assert (owned:In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA lb lib fk)) by
    (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap owned) as [above _].
  pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap owned) as (_ & _ & below).
  change (LibBlkMapA.ab3_addr obj+LibBlkMapA.ab3_size obj<=ATOP) in below.
  change (AddrAUS.img_hi<=LibBlkMapA.ab3_addr obj) in above.
  destruct (W.source _ _ _ _ _ _ m d p g n heap hand mode have width) as
    (cursor & cursor_lo & cursor_hi & ptr & sized & ranged & data & clean & src_fp & src_win & sh_fp).
  set (cap:=Z.min (gz_have g) left). fold left cap in cursor_hi,sized,ranged,data,clean,src_fp,src_win,sh_fp.
  destruct (GzipReadSourceAU.output L R _ lb lib fk m d p g cap heap hand mode ltac:(unfold cap,left;lia))
    as (size & _ & block & count_cell & _).
  pose proof (CharNativeRepresentationAU.footprint L R _ m d lb lib fk p g hand heap) as handle_fp.
  pose proof (@ATOP_lo rc). assert (image_pos:0<AddrAUS.img_hi /\ io+32769<=AddrAUS.img_hi) by
    (split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  assert (spv:bv_unsigned (wz (top-144))=top-144) by (apply unsigned_lit;lia).
  assert (free:stk psegsAUS m lo (top-144)) by (apply (proj1 (stk_split _ _ lo (top-144) top stack ltac:(lia)))).
  assert (zone:rng R lo (top-144-lo)) by (eapply rng_sub;[exact stack_fp|lia|lia]).
  pose proof (GzipGetsRefillWalkAU.search_ready true code R m p top (pc 404) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz dst)
    r6 r7 r8 r10 left t3 t4 t5 t6 fr fc (gz_have g) cursor ltac:(lia) ltac:(unfold left;lia)
    block handle_fp image count_cell ptr) as reach.
  cbv zeta in reach;fold cap in reach.
  lazymatch type of reach with evtF _ _ ?at_memchr _ =>eapply evtF_cut with (P:=at_memchr) end.
  - destruct observed as [actual|];[|exact reach]. unfold start_with;apply evtF_done.
    pose proof (Cell.rw_cells_C8_eqHA m (p+8) _ _ known ptr) as same. now rewrite same.
  - intros ms ->. pose proof (GzipGetsMemchrAU.run AI L R _ _ m cursor cap (G.chunk g left) lo (wz (top-144))
      gp tp t0 t1 t2 (wz left) (wz (shadow_of (p+16))) a3 a4 a5 a6 a7
      (wz p) (wz (p+8)) (wz (p+16)) (wz dst) r6 r7 (wz cursor) (wz (shadow_of p)) (wz cap) (wz (shadow_of (p+8)))
      t3 t4 t5 t6 fr fc heap valid) as scan. rewrite spv in scan.
    specialize (scan free floor ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (eq_sym sized) ltac:(unfold cap,left;lia)
      ranged data clean src_win image zone src_fp sh_fp).
    eapply evtF_mono;[exact scan|]. intros ms (u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 &
      mx & -> & scanned & wm & good & free' & data' & heap').
    replace (top-144-2208) with (top-2352) in scanned by ring.
    assert (edited:munch [(top-2352,top)] m mx).
    { eapply munch_weaken;[|exact scanned]. intros a out;cbn [outside] in *;intuition lia. }
    pose proof (GzEntryKitAU.gz_chg_of_munchA m mx lo top 2352 ltac:(lia) ltac:(lia) edited wm) as changed.
    pose proof (C.gzc_pre_frameA AI atraces_okA (fun l=>H.aresv_ok l resv) D T L R m mx st d lb lib fk
      ra sp tp fc lo B orig room good changed) as pre.
    pose proof (proj2 (W.stack_preserves _ _ _ _ _ _ m mx d p g (top-2352) top heap hand ltac:(lia) ltac:(lia) edited wm)) as hx.
    assert (ptr':rw_cells psegsAUS mx (p+8) [C8 (wz cursor)]).
    { eapply rw_cells_transport;[exact ptr|exact scanned|exact wm|]. cbn [disjoint_from cells_size csize];intuition lia. }

    assert (inside:cursor+cap<=lo) by lia.
    exists cursor,mx,u0,u1,u2,x1,x2,x3,x4,x5,x6,x7,u3,u4,u5,u6.
    exact (conj eq_refl (conj cursor_lo (conj inside (conj ptr' (conj pre (conj hx
      (conj scanned (conj wm (conj good free'))))))))).
Qed.

Definition run_from {rc:runConstT} := @run_with rc (wz 0).

Definition run {rc:runConstT} resv D T L R m st d lb lib fk p g n dst lo B ra sp gp tp
    r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :=
  @run_from rc None resv D T L R m st d lb lib fk p g n dst lo B ra sp gp tp
    r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc I.
