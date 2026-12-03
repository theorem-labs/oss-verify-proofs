(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Cells Walk SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzReadSA GzStateA GzRepsCA TrampSysStmt2SA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileFinishA GzipReadFileEofA
  GzipReadFileStartA GzipReadFileCallerFrameA GzipReadFileEntryA GzipReadFileTurnsA GzipUngetcCallA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Module Turns := GzipReadFileTurnsA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation tab := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (P.SYS_END AddrAS.d_fabsent).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation octets bs := (map (Z_to_bv 8) bs).
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Definition stores p r := if r=?0 then [(p+16,p+24);(p+88,p+96)] else [(p+16,p+24)].
Definition writes top tp offset len p r :=
  [(io+offset,io+offset+len);(top-4416,top);(tab,fin);P.errno_ivl tp]++stores p r.
Definition eof_fields m p r := r=0 -> rw_cells psegsAS m (p+88) [C4 (wz 1)] /\ rw_cells psegsAS m (p+92) [C4 (wz 1)].

Lemma return_to_caller p r got offset len ps past j0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m R lo :
  let SP:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in let link:=wz (AddrAS.f_gz_read+1308) in
  let regs:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  F.grd_st_preA p m R SP lo (GzipReadFileEntryA.grd_spill3A j0 p E++regs) ->
  0<=got<=len -> len<2^31 -> 0<=r -> (r=0 -> got<len) -> (0<r -> got=len) ->
  rw_cells psegsAS m (p+16) [C8 (wz ps)] -> rw_cells psegsAS m (p+88) [C4 (wz 0)] -> rw_cells psegsAS m p [C4 (wz 0)] ->
  (r=0 -> rw_cells psegsAS m (p+144) [C4 (wz 0)]) -> rw_cells psegsAS m (p+72) [C4 (wz 1)] ->
  rw_cells psegsAS m (p+92) [C4 (wz past)] ->
  evtF psegsAS R (fun ret=>exists y1 y2 mf,
    ret=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (offset+got)) y1 y2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (ps+got))] /\ eof_fields mf p r /\
    munch (stores p r) m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
    (if r<=?0 then F.grd_ms2A (AddrAS.f_gz_read+1308) p (wz len) (wz (io+offset)) (wz len) (wz len) (wz offset) (wz got)
       link gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP
     else F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz len) (wz (io+offset)) (wz len) (wz len) (wz offset) (wz got)
       link gp tp t0 t1 t2 (wz 0) (wz r) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP E link regs ready length width nonnegative short full position eof empty avail how pa.
  destruct (Z.eq_dec r 0) as [->|positive].
  - change (0<=?0) with true. eapply evtF_mono;[eapply GzipReadFileEofA.finish_at with (ps:=ps)(ef:=0)(pa:=past);
      first [exact ready|eassumption|apply avail;reflexivity|specialize (short eq_refl);lia]|].
    intros ret (y2 & mf & -> & pos & ef & pa' & delta & wm & inv & fullstack).
    exists (wz 1),y2,mf. exact (conj eq_refl (conj pos (conj (fun _=>conj ef pa') (conj delta (conj wm (conj inv fullstack)))))).
  - assert (pos:0<r) by lia. rewrite (proj2 (Z.leb_gt r 0) pos). specialize (full pos). subst got.
    eapply evtF_mono;[eapply GzipReadFileFinishA.finish_at with (ps:=ps);first [eassumption|lia]|].
    intros ret (y1 & y2 & mf & -> & advanced & delta & wm & inv & fullstack).
    exists y1,y2,mf. unfold eof_fields,stores. rewrite (proj2 (Z.eqb_neq r 0) positive).
    exact (conj eq_refl (conj advanced (conj (fun eq=>False_rect _ (positive eq)) (conj delta (conj wm (conj inv fullstack)))))).
Qed.

Theorem finish {rc:runConstT} resv T L R st d lb lib fk lo B p g offset len prior bytes sy err r j0 ra sp gp tp fr fc before
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms :
  let SP:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in let got:=count bytes in
  let saved:=GzipReadFileEntryA.grd_spill3A j0 p E++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  offset=count prior -> 0<len -> offset+len<=32768 -> 0<=r -> (r=0 -> got<len) ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 -> (r=0 -> gz_avail_in g=0) ->
  AddrAS.img_hi<=p -> p+248<=ATOP -> rep before (bmapA (DState.d_blocks d) lib) p g ->
  F.grd_st_preA p before R SP lo saved -> GzReadSA.buf_bytesA io prior before ->
  Turns.exit_at resv T L R st d lb lib fk lo B p (gz_fd g) offset len SP (wz len) (wz offset) gp tp fr fc before r bytes sy err ms ->
  evtF psegsAS R (fun ret=>exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 mf,
    ret=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (offset+got)) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    GzReadSA.buf_bytesA io (prior++bytes) mf /\ (exists all,rw_cells psegsAS mf io [CB (Z.to_nat (offset+len)) all]) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+got))] /\ eof_fields mf p r /\ C.gzc_sys_cellsA mf sy /\
    rw_cells psegsAS mf E [C4 (wz err)] /\ munch (writes SP tp offset len p r) before mf /\ wmono psegsAS before mf /\
    mem_inv psegsAS mf /\ stk psegsAS mf lo SP) ms.
Proof.
  intros SP E got saved off positive width nonnegative short mode copy empty noeof avail above upper represented frame before_prefix
    (mx & i0 & i1 & i2 & x1 & x2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & -> & memory & _ & full).
  pose proof (GzipReadFileCallerFrameA.after_at resv T L R st d lb lib fk lo B p (gz_fd g) offset len SP tp fc before bytes sy err mx saved
     ltac:(rewrite off;lia) ltac:(lia) above upper eq_refl frame memory) as (ready & _ & errno & _ & bound & field).
  pose proof (GzipReadFileStartA.fields before _ p g represented mode copy empty noeof) as (how & eof & have & _).
  pose proof represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & cells & _).
  pose proof (GzipUngetcCallA.field before p _ 16%nat _ cells eq_refl) as position.
  pose proof (GzipUngetcCallA.field before p _ 92%nat _ cells eq_refl) as past.
  pose proof (GzipUngetcCallA.field before p _ 144%nat _ cells eq_refl) as input.
  change (rw_cells psegsAS before (p+144) [C4 (wz (gz_avail_in g))]) in input.
  eapply evtF_mono.
  - eapply return_to_caller with (ps:=gz_pos g)(past:=gz_past g)(lo:=lo)(j0:=j0);first
      [exact ready|exact bound|exact nonnegative|exact short|exact full|lia|
       apply field;[lia|cbn [csize cells_size];lia|eassumption]|
       intros zero;rewrite <-(avail zero);apply field;[lia|cbn;lia|exact input]].
  - intros ret (y1 & y2 & mf & -> & advanced & flags & delta & wm & inv & stack).
    destruct memory as (pre & _ & _ & _ & bytes_at & (suffix & tail) & changed & writable).
    pose proof pre as [(_ & _ & _ & _ & _ & sys & _) (thread & _)].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (sc & _).
    change (C.gzc_sys_cellsA mx sy) in sc.
    pose proof frame as (_ & (_ & _ & _ & (room & _ & ceiling & high & image) & _) & _).
    assert (word:bv_unsigned (wz (SP-272))=SP-272) by (apply unsigned_lit;unfold HIGHMEM_LO in high;lia).
    pose proof changed as syscall_writes.
    unfold Turns.writes_at in changed;rewrite word in changed;change TrampSysStmt2SA.READ_DEPTH_A with 4144 in changed.
    assert (fixed:fin<=AddrAS.img_hi /\ io+32768<=AddrAS.img_hi /\ E+4<=AddrAS.img_hi /\ (E+4<=io \/ io+32768<=E))
      by (unfold E;rewrite thread;repeat split;first [apply Z.leb_le;reflexivity|left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
    assert (joined:GzReadSA.buf_bytesA io (prior++bytes) mx).
    { rewrite off in bytes_at,syscall_writes. eapply (GzipReadFileCallerFrameA.join_prefix (wz (SP-272)) tp len prior bytes before mx);
        [exact thread| |lia|rewrite <-off;exact width|exact syscall_writes|exact writable|exact before_prefix|exact bytes_at].
      destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & stackroom).
      rewrite word. rewrite word in stackroom. change TrampSysStmt2SA.READ_DEPTH_A with 4144 in stackroom |- *.
      clear -fixed stackroom image;lia. }
    assert (buffer:exists all,rw_cells psegsAS mx io [CB (Z.to_nat (offset+len)) all]).
    { exists (octets (prior++bytes)++suffix).
      replace (Z.to_nat (offset+len)) with (length (prior++bytes)+Z.to_nat (len-got))%nat by (rewrite length_app;unfold got;lia).
      eapply stage_siteSA_io_proof.rw_cells_CB_appA;[exact joined|].
      rewrite length_app,Nat2Z.inj_add,<-off. unfold got. replace (io+(offset+count bytes)) with (io+offset+count bytes) by ring. exact tail. }
    assert (untouched:forall a cs,a+Z.of_nat (cells_size cs)<=p -> rw_cells psegsAS mx a cs -> rw_cells psegsAS mf a cs).
    { intros a cs limit old. eapply rw_cells_transport;[exact old|exact delta|exact wm|].
      unfold stores;destruct (r=?0);cbn [disjoint_from];intuition lia. }
    assert (ag:DrvAgree.magree psegsAS (fun a=>a<p) mx mf).
    { intros a range low. split;[apply delta;rewrite wa_unsigned by lia;unfold stores;destruct (r=?0);cbn [outside];intuition lia|apply wm]. }
    exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,mf. split;[reflexivity|]. split.
    + apply untouched;[cbn [cells_size csize];rewrite Nat.add_0_r,length_app,Nat2Z.inj_add,<-off;fold got;lia|exact joined].
    + split.
      * destruct buffer as (all & data). exists all. apply untouched;[cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;lia|exact data].
      * split;[exact advanced|]. split;[exact flags|]. split.
        -- eapply SysCellsP.sys_cells_magree;[exact ag| |exact sc]. intros a region. exact (Z.lt_le_trans _ _ _ (proj2 region) (Z.le_trans _ _ _ (proj1 fixed) above)).
        -- split;[apply untouched;[cbn;lia|exact errno]|]. split.
           ++ intros a outside'. transitivity (mx a);[apply delta|apply changed];
                unfold writes,stores,P.errno_ivl in *;destruct (r=?0);cbn [app outside] in *;intuition lia.
           ++ exact (conj (wmono_trans _ _ _ _ writable wm) (conj inv stack)).
Qed.
