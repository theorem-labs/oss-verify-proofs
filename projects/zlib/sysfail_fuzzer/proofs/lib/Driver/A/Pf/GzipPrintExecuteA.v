(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Walk Arr RunConst SysStep FP Mem Cells MState Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzStateBlkA LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg GzCallA GzCallInstSA GzOpenSA ArmStmtSA
 GzStateA GzStackDepthsSA GzRepsCA GzDpostSeqA GzHandleSA GzRclientInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA GzFreeStepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipMessageAllocationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGrantedPathA GzipFormatMessageA GzipFormatPostA
 GzipPrintRuntimeA GzipPrintShadowA GzErrorCaseDPathSA GzErrPathBr2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorOkKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation image := DASImg.psegsAS.
Local Notation mem := (word -> option byte).
Local Notation S := CalleeSnp6a.SNP6A_STK.
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.

Lemma output_cells (m : mem) ar (out : list Z) n junk :
 zlength out = n-1 ->
 let k := Z.min (zlength out) (n-1) in
 rw_cells image m ar [CB (Z.to_nat k) (F_fmt_fp_lib.zb (firstn (Z.to_nat k) out)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n-1-k)) junk] ->
 rw_cells image m ar [CB (length out + 1) (GzStateP.zbytes (out ++ [0]))].
Proof.
 intros size. cbv zeta. rewrite <- size, Z.min_id, Z.sub_diag. unfold zlength. rewrite Nat2Z.id, firstn_all.
 intros cells. pose proof cells as [[wf _] _]. cbn [cells_wf cell_wf] in wf. destruct wf as (_ & _ & last & _).
 destruct junk; [|discriminate last]. eapply (InitMem.rw_cells_recast image m ar _ _ cells).
 - cbn [cells_wf cell_wf]. unfold GzStateP.zbytes. rewrite length_map, length_app. cbn. auto.
 - cbn [cells_bytes cbytes]. unfold F_fmt_fp_lib.zb, GzStateP.zbytes. rewrite map_app, !app_nil_r. reflexivity.
 - cbn [cells_size csize]. lia.
Qed.

Section Print.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).
#[local] Abbreviation native f := (f AI (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
  GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA
  GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
#[local] Abbreviation cpost := (@GzOpenSA.cpostA rc (AMalloc_iface.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
  GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA
  GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
#[local] Abbreviation cpre resv := (@GzOpenSA.cpreA rc (AMalloc_iface.AHEAP AI)
  GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
  GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
Local Notation ready := (native (@GzipGrantedPathA.ready_to_format rc) depth).
Local Notation absblock := (AsanCtrl.aptr * Z * Z)%type.
Local Notation data := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition formatted (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
  (F : bvmap 5 word) L RNG (m : mem) (d : data) LB LBL FK p g err (s : list Z) lo B
  (res : gzst * data) st' R ms : Prop :=
  let '(g',d') := res in
  let n := gz_msg_size g s in let id := Z.to_N (DState.d_alloc_n d) in let out := gz_path g ++ [58;32] ++ s in
  exists (fresh : absblock) (ar : Z) (finished : mem) (F' : bvmap 5 word) (fc' : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (n-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc' None finished (seg_rom image) /\
    (forall k : reg, bv_unsigned k <> 10 -> LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) /\
    g' = gz_set_errmsg err (GzMsg id out) g /\
    DState.d_blocks d' = (id,(fst (fst fresh), n)) :: DState.d_blocks d /\
    LibBlkMapA.ab3_addr fresh = ar /\ LibBlkMapA.ab3_size fresh = n /\ (ar+n <= p \/ p+248 <= ar) /\
    cpost depth sp tp L RNG LB LBL FK (GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g)
      lo m st' d' finished (fresh::LBL) fc' B R /\ GzCallA.gz_bkeepA d d' LBL (fun _ => False) /\
    GzCallA.gz_lkeepA d d' LBL (fresh::LBL) /\
    rw_cells image finished (p+120) [C4 (Z_to_bv 64 err)] /\ rw_cells image finished (p+128) [C8 (Z_to_bv 64 ar)] /\
    rw_cells image finished ar [CB (length out + 1) (GzStateP.zbytes (out ++ [0]))] /\ GzStateA.blk_shA finished ar n.

Lemma print resv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d LB LBL FK p g err s lo B
  res st' R ms :
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  gz_msg g = GzNoMsg -> GzPathS.gz_path_ok g -> Z.of_nat (length s) <= 40 -> GzipPrintShadowA.prefix_clean m ->
  ready ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m d LB LBL FK p g err s lo B res st' R ms ->
  evtF image R (formatted ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L RNG m d LB LBL FK p g err s lo B res st' R) ms.
Proof.
  destruct res as [g' d']. intros pre rep no_old path_bound text_bound prefix
    (fresh & ar & pa & junk & stored & current & t0 & t1 & t2 & a6 & a7 & t3 & t4 & t5 & t6 & -> &
     mg & md & addr & size & positive & pa64 & post & changes & bkeep & lkeep & heap & inv & stack & globals &
     err_cell & msg_cell & dest & clean & path & text).
  set (n := gz_msg_size g s) in *. set (out := gz_path g ++ [58;32] ++ s).
  assert (outlen : zlength out = n-1) by (unfold zlength, out, n, gz_msg_size; rewrite !length_app; cbn; lia).
  assert (bounds : 1 <= n < 2^31 /\ zlength (gz_path g) + zlength s + 2 <= GzErrorOkKitSU.ge_pieces_max).
  { unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in path_bound. unfold zlength,n,gz_msg_size,GzErrorOkKitSU.ge_pieces_max. lia. }
  destruct pre as [(old & rel & ids & aux & spB & sys & errno & sched & floor & old_inv & old_rt & old_glob & old_z & old_w & old_fp & _)
                 (thread & aligned & ret & flags & B47 & locale & ticks & ticks0 & ticks1 & cfg & ids0 & ceiling & _)].
  pose proof (proj1 post) as (fp & _ & _ & _ & _ & _ & kept & _ & _ & _ & _ & _ & _ & zstored & wstored).
  pose proof (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  pose proof (GzDpostSeqA.gz_fp0A_fpkA AddrAS.img_lo AddrAS.img_hi L RNG R lo ltac:(apply Z.leb_le; reflexivity)
    ltac:(apply Z.leb_le; reflexivity) ltac:(unfold GzCallA.GZA_PAGE in floor; lia) fp old_fp) as (st_rng & sh_rng & img & img_sh).
  pose proof rep as (p0 & m0 & i0 & o0 & nx & zst & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
      self & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & p_app)).
  assert (blive : forall k, In k (fresh::LBL) -> In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB (fresh::LBL) FK)).
  { intros k in_list. unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
  pose proof (blive fresh (or_introl eq_refl)) as live.
  pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap live) as (ar0 & n0 & ar_top).
  change (ABase.AIMG_HI <= LibBlkMapA.ab3_addr fresh) in ar0.
  change (LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh <= ATOP) in ar_top.
  rewrite addr in ar0. rewrite addr,size in ar_top.
  assert (hb : In (ABase.HB (fst (fst fresh)) ar n) (GzCallA.gz_blocksA LB (fresh::LBL) FK)).
  { rewrite <- addr, <- size. exact live. }
  destruct (GzErrPathBr2A.hblk_winA AI _ _ _ _ _ _ _ _ n heap hb ltac:(lia)) as [wd wdr].
  pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ heap hb) as (_ & _ & dest_range & _).
  pose proof (GzipPrintRuntimeA.runtime _ _ _ _ _ heap) as (env & canary & tls).
  assert (page : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in floor; lia).
  pose proof (GzipPrintRuntimeA.stack _ _ _ _ _ _ _ heap page room ceiling sh_rng) as [stk_win ws_range].
  pose proof (GzipPrintShadowA.after_error _ _ _ _ _ _ _ _ _ _ _ _ _ thread p_app old kept prefix) as pin.
  pose proof (GzipPrintShadowA.format_prefix R current (GzipPrintShadowA.prefix_stack _ _ _ _ pin page changes) (proj1 globals) img_sh) as pfx.

  pose proof (@ATOP_lo rc) as high.
  assert (stack_clean : StackA.stk_shz0 image current (bv_unsigned sp) S).
  { eapply (GzErrorCaseDPathSA.gecdo_stk_shz0_atqA [(lo,bv_unsigned sp-80)] stored current _ depth).
    - exact zstored.
    - intros x away. apply (proj2 changes). exact (proj1 away).
    - apply GzErrorCaseDPathSA.gecdo_shadow_apartA; [right|right| |]; unfold HIGHMEM_LO, depth in *; lia.
    - unfold depth in *; lia.
    - change S with 16480. unfold depth; lia.
    - change S with 16480. lia.
    - lia.
    - lia. }
  assert (apart : ar + n <= lo) by lia.
  pose proof (GzipFormatMessageA.format_message R ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pa) msg a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc current ar n junk (gz_path g) s lo canary
    eq_refl (proj2 bounds) dest (proj1 bounds) ltac:(unfold ABase.AIMG_HI in ar0; lia) (proj1 clean) wd
    ltac:(rewrite unsigned_lit by lia; exact path) text pfx (proj1 globals) img_sh stack
    ltac:(change S with 16480; unfold depth in room; lia) ltac:(unfold Shadow.KHIGH; lia)
    ltac:(pose proof (AMalloc_iface.AI_layout AI _ _ _ _ _ heap) as (_ & _ & h & _); lia)
    stack_clean stk_win tls inv env flags (or_introl apart) ltac:(eapply rng_sub; [exact st_rng|lia|lia]) ws_range img dest_range wdr) as call.
  eapply evtF_mono; [exact call|]. intros final (u0 & u1 & u2 & a1' & a2' & a3' & a4' & a5' & a6' & a7' &
    u3 & u4 & u5 & u6 & F' & fc' & junk' & finished & -> & writes & writable & end_inv & end_flags & fp_regs & end_stack & _ & bytes).
  assert (all_writes : munch [(lo,bv_unsigned sp);(ar,ar+n)] stored finished).
  { eapply munch_trans; [|exact writes]. intros x away. apply (proj2 changes).
    cbn [outside] in away. destruct away as [from_stack _]. lia. }
  assert (end_post : cpost depth sp tp L RNG LB LBL FK (GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g)
    lo m st' d' finished (fresh::LBL) fc' B R).
  { eapply (GzipFormatPostA.after_format AI _ _ _ _ _ _ _ _ _ (GzCallInstSA.gzc_aclientA AI))
      with (stored := stored) (fc := fc) (st := st).
    all: first [eassumption |exact (GzRclientInstSA.gzc_apres_nonclientA AI) |exact (GzRclientInstSA.gzc_aclient_freshA AI)
         |exact (GzCallInstSA.gzc_aheap_wrA AI) |exact (GzCallInstSA.gzc_rauxv_wrA AI) |exact (GzCallInstSA.gzc_sched_wrA AI)
         |exact (GzCallInstSA.gzc_sys_wrA AI) |exact (GzCallInstSA.gzc_rt_wrA AI) |exact (GzCallInstSA.gzc_glob_wrA AI)
         |exact (GzCallInstSA.gzc_stksh_wrA AI) |exact (GzCallInstSA.gzc_apres_wr_lawA AI) |exact (GzCallInstSA.gzc_apres_transA AI)
         |solve [apply GzCallInstSA.gzc_errno_wrA; first [apply Z.leb_le; reflexivity|split; apply Z.leb_le; reflexivity]]
         |solve [rewrite addr, size; exact all_writes] |solve [eapply wmono_trans; [exact (proj1 changes)|exact writable]]
         |solve [unfold depth; lia]]. }
  pose proof (proj1 end_post) as (_ & _ & _ & _ & final_heap & _).
  assert (msg_shadow : GzStateA.blk_shA finished ar n).
  { assert (sh : forall x, ar <= x < ar+n -> finished (wa (shadow_of x)) = current (wa (shadow_of x))).
    { intros x inside. eapply GzFreeStepSA.gz_blk_shadow_sameA; [exact heap|exact final_heap|exact hb|exact hb|exact inside]. }
    apply (GzStateA.blk_shA_agree current finished ar n ltac:(lia) clean (sh ar ltac:(lia)) sh). }
  destruct self as (ks & ksmap & ksaddr & kscap).
  pose proof (LibBlkMapA.bmapA_In _ _ _ _ ksmap) as ksold.
  pose proof (blive ks (or_intror ksold)) as ksnew.
  assert (neq : GzCallA.to_ablockS fresh <> GzCallA.to_ablockS ks).
  { pose proof (GzipMessageAllocationA.fresh_id AI _ _ _ _ _ _ _ _ _ heap ksold) as diff.
    destruct fresh as [[f a] k], ks as [[old_id b] sz]. cbn in diff. intros eq. inversion eq. contradiction. }
  pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap live ksnew neq) as sep.
  change (LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh <= LibBlkMapA.ab3_addr ks \/
          LibBlkMapA.ab3_addr ks + LibBlkMapA.ab3_size ks <= LibBlkMapA.ab3_addr fresh) in sep.
  pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap ksnew) as (_ & _ & state_top).
  change (LibBlkMapA.ab3_addr ks + LibBlkMapA.ab3_size ks <= ATOP) in state_top.
  rewrite addr,size,ksaddr in sep. rewrite ksaddr in state_top.
  unfold formatted. fold n out. exists fresh,ar,finished,F',fc',u0,u1,u2,a1',a2',a3',a4',a5',a6',a7',u3,u4,u5,u6.
  split; [reflexivity|]. split; [exact fp_regs|]. split; [exact mg|]. split; [rewrite md; reflexivity|].
  split; [exact addr|]. split; [exact size|]. split; [lia|]. split; [exact end_post|]. split; [exact bkeep|]. split; [exact lkeep|].
  split; [eapply rw_cells_transport; [exact err_cell|exact writes|exact writable|cbn [disjoint_from cells_size csize]; lia]|].
  split; [eapply rw_cells_transport; [exact msg_cell|exact writes|exact writable|cbn [disjoint_from cells_size csize]; lia]|].
  split; [eapply output_cells; [exact outlen|exact bytes]|exact msg_shadow].
Qed.
  Definition on_allocation (require_grant failed : bool) (native_run : Prop) :=
    if require_grant then failed = false -> native_run else native_run.

  Definition run_when (require_grant : bool) (resv : list (Z * Z))
    (post : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
       (L : ABase.alayout) (RNG : footprint) (m : mem) (d : data) (LB LBL : list absblock) (FK : list ABase.ablock)
       (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z), gzst * data -> ModelA.PStateA -> footprint -> machine_state -> Prop) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : ABase.alayout) (RNG : footprint) (m : mem) (st : ModelA.PStateA) (d : data)
           (LB LBL : list absblock) (FK : list ABase.ablock) (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z),
      GzipPrintShadowA.prefix_clean m ->
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      GzErrorCaseStmtSA.gzerr_msg_okA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA (GzCallInstSA.gzc_aclientA AI) (fun _ _ => True) RNG m LB LBL FK sp tp d p g a2 (Some s) ->
      GzPathS.gz_path_ok g ->
      GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallA.gz_locale_pinA image AciLocaleSA.LOCP_SA m tp ->
      cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      on_allocation require_grant (GzErrorCaseStmtSA.gzerr_aefA d) (ImplA.implMDA RNG (GzOpenSA.gz_error_zA resv g err (Some s) d) st
        (post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG m d LB LBL FK p g err s lo B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom image))).

  Definition run_with := run_when true.

  Definition formatted_execution resv := run_with resv
    (fun ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F _ => formatted ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F).

  Lemma finish resv :
    GzipGrantedPathA.granted_execution AI (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
      GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
      GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA
      GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)
      (GzCallInstSA.gzc_aclientA AI) resv (fun _ _ => True) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      depth AciLocaleSA.LOCP_SA -> formatted_execution resv.
  Proof.
    intros entry ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK p g err s lo B prefix no_old oom a0p pos a1e range msg path rep owned locale pre grant.
    unfold ImplA.implMDA. eapply SysStepF.implF_epost_evtF.
    - exact (entry ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        F fc L RNG m st d LB LBL FK p g err s lo B no_old oom a0p pos a1e range msg path rep owned locale pre grant).
    - intros [res next] R machine ready_at. eapply print; [exact pre|exact rep|exact no_old|exact path| |exact prefix|exact ready_at].
      exact (proj1 (proj2 (proj2 (proj2 msg)))).
  Qed.
End Print.
