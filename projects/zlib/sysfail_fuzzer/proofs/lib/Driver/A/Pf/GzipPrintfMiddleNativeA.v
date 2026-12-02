(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Frame Cells FP Step RunConst ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_sn2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipPrintfFormats.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzDpostSeqA GzCallA GzCallInstSA GzHandleSA GzCallInstAhSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import Stdio_kit I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase F_pop_arg StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanFwrite6a CalleeSnp6aP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SspCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Printf Require PrintfSuffixPost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfPhasesA GzVprintfWalkA1 GzipPrintShadowA GzipPrintfHeadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfMiddleSetupA GzipPrintfMiddleCallA GzipPrintfMiddleStringsA GzipPrintfMiddleEnvironmentA.
Import ListNotations.
Open Scope Z_scope.
Module NativeBase := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Allocator := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module Instance := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.
Module DriverModel := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.
Module E := GzipPrintfHeadFrameA.
Module C := GzCallInstSA.
Module S := GzipPrintfMiddleSetupA.
Module Call := GzipPrintfMiddleCallA.
Local Notation mem := (word->option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation cut := GzVprintfPhasesA.gzv_msA.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation table d bs := (bmapA (DState.d_blocks d) bs).
Local Notation fp d bs p g := (gzfpA (table d bs) p g).
Local Notation hull a n := (mkRegion a (a+n) (64*(a/64)) (64*((a+n+63)/64))).

Section Native.
Context {rc:runConstT}.
Local Notation AI := (@Instance.AI_SA rc).
Variables (resv:list (Z*Z)) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2:word)
  (fc:bv 32) (m:mem) (L:NativeBase.alayout) (R:footprint) (st:DriverModel.PStateA) (d:DS)
  (LB bs:list (AsanCtrl.aptr*Z*Z)) (FK:list NativeBase.ablock) (p:Z) (g:gzst) (lo B A VA:Z)
  (fmt:list Z) (slots:list word) (args:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg)
  (ps:list (list Z)) (r:Z) (canary:word).
Variables (T:Z) (mx:mem) (sx:DriverModel.PStateA) (dx:DS) (lib:list (AsanCtrl.aptr*Z*Z)) (gx:gzst) (fx:bv 32) (Rx:footprint).
Variables (rax u0 u1 u2 c0 c1 c2 c3 c4 c7 w4 w11 u3 u4 u5 u6:word) (F:bvmap 5 word) (Q:machine_state->Prop).
Local Notation n := (gz_size gx).
Local Notation top := (bv_unsigned sp).
Local Notation high := (top-128).
Local Notation low := (high-ICVSN_DEPTH).
Local Notation out := (concat ps).
Local Notation start := (cut 0x298 p rax sp gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 (wz (p+144)) (wz (shadow_of (p+136)))
  c7 a2 a1 w4 (wz (p+136)) (wz (p+48)) w11 u3 u4 u5 u6 F fx mx).

Definition formatted (mf:mem) (fc':bv 32) := exists b data k q pre mp,
  let base := ab3_addr k in let off := q+gz_avail_in gx in let dst := base+q+gz_avail_in gx in let count := Z.min r (n-1) in
  gz_in gx=Some (b,data) /\ table dx lib b=Some k /\ 2*n<=ab3_size k /\
  (if gz_avail_in gx =? 0 then gz_set_next_in (GpBuf 0) gx else gx) = gz_set_next_in (GpBuf q) gx /\
  gz_in_live gx=(q,off) /\ 0<=q /\ 0<=gz_avail_in gx /\ off<=n /\ 8<=n<2^31 /\ Z.of_nat (length data)=2*n /\
  length pre=Z.to_nat (n-1) /\ munch (S.writes p gx dst) mx mp /\ wmono psegsAS mx mp /\ mem_inv psegsAS mp /\
  rw_cells psegsAS mp (p+136) [C8 (wz (base+q))] /\
  munch [(low,high);(dst,dst+n)] mp mf /\ wmono psegsAS mp mf /\ mem_inv psegsAS mf /\ frm0 fc' /\
  stk psegsAS mf low high /\ rw_cells psegsAS mf dst [CB (Z.to_nat count) (F_fmt_fp_lib.zb (firstn (Z.to_nat count) out));
    CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n-1-count)) (skipn (Z.to_nat count) (skipn 1 (pre++[Z_to_bv 8 0])))].

Theorem run :
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary ->
  E.state resv (fun g=>gz_size g<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA fmt slots args r T mx sx dx lib gx fx Rx ->
  GzipPrintShadowA.prefix_clean mx -> 0<=r<2^31 ->
  (forall v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Ft fc' mf, formatted mf fc' -> r=0 \/ n<=r ->
    evtF psegsAS Rx Q (MS (mkR ra sp gp tp v0 v1 v2 s0 s1 (wz 0) e1 e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6)
    Ft (ret_pc ra) fc' None mf (seg_rom psegsAS))) ->
  (forall v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x6 v3 v4 v5 v6 Ft fc' mf, formatted mf fc' -> 0<r<n ->
    evtF psegsAS Rx Q (cut 0x40c p (wz (AddrAS.f_gzvprintf+0x338)) sp gp tp v0 v1 v2 a0 (wz r) e1 e2 e3 e4 e5 e6 e7 a2 a1 w4 x6
      (wz (p+144)) (wz (shadow_of (p+144))) v3 v4 v5 v6 Ft fc' mf)) -> evtF psegsAS Rx Q start.
Proof.
  intros pre state pinned range refuse accept.
  destruct pre as (_ & _ & _ & fmtreg & vareg & _ & _ & _ & _ & _ & chars & a_lo & a_hi & _ & location & _ & _ & va_above & va_top & va_high & _ & old_args & fmt_result & _).
  destruct state as ((scratch & frame) & stack & writer & size & post & _ & _ & _ & _ & before & _ & fmtbytes & va & cut_args & _ & _).
  pose proof post as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & listed & _) _].
  pose proof before as [(heap & _ & _ & _ & bst & sys & _ & _ & floor & mi & _ & globals & zeros & writable & [stack_rng [stack_sh [image image_sh]]] & _)
    (_ & _ & _ & frm & b_hi & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (lo<=top-E.depth) in room. change (ATOP+4096<=lo) in floor.
  assert (cost : 128+ICVSN_DEPTH+64<=E.depth) by (apply Z.leb_le; reflexivity).
  assert (stack_room : lo<=low) by lia.
  assert (stack_floor : ATOP <= low) by (unfold ICVSN_DEPTH in *;lia).
  assert (floor_high : low <= high <= top) by (unfold ICVSN_DEPTH;lia).
  assert (slot_count : 0<=zlength slots) by (unfold zlength;lia).
  assert (top_bound : top <= NativeBase.al_top L <= 2^47).
  { destruct (Allocator.AI_layout AI _ _ _ _ _ heap) as (_ & _ & h & _). split; [lia|exact h]. }
  assert (sp_eq : bv_unsigned (wz high)=high) by (apply unsigned_lit; unfold ICVSN_DEPTH in cost; pose proof (@ATOP_lo rc); lia).
  assert (amount : zlength out=r).
  { destruct fmt_result as (k & v & string & width & parts & _ & _ & _ & pieces & -> & _). symmetry. eapply Printf_sn2.printf_pieces2_length; exact pieces. }
  unfold GzVprintfPhasesA.gzv_msA. rewrite fmtreg, vareg. eapply S.setup with (AI:=AI) (g:=gx) (gd:=GzRepsCA.gz_defrepCA) (gi:=GzRepsCA.gz_infrepCA);
    [exact writer|exact size|exact heap|exact mi|].
  intros b data k q prefix mp. cbv zeta. set (base:=ab3_addr k). set (dst:=base+q+gz_avail_in gx).
  intros buffound mapped capacity normalized live q0 av_bound room_buf size_buf data_len pre_len noalias state_rng dstrng sh40 stores mono mip next_field size_field size_shadow buffer.
  destruct (GzipPrintfMiddleEnvironmentA.handle_windows AI _ _ Rx L _ LB lib FK mx dx p gx b data k dst n high top writer heap buffound mapped ltac:(lia)
    ltac:(unfold dst,base;lia) ltac:(unfold dst,base;lia)) as (p0 & ptop & above_image & dtop & wfx & store_sep & dest_fp).
  set (W:=S.writes p gx dst) in stores. change (GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LB lib FK) high top (fp dx lib p gx) W) in wfx.
  pose proof (GzDpostSeqA.wfx_wr_okA (GzCallA.gz_blocksA LB lib FK) lo high top (fp dx lib p gx) W ltac:(unfold ICVSN_DEPTH in cost;lia) wfx) as wr.
  assert (hp := C.gzc_aheap_wrA AI L Rx _ _ mx mp lo top W heap floor ltac:(lia) stores mono wr).
  assert (glob := C.gzc_glob_wrA AI L Rx _ _ mx mp lo top W globals heap floor ltac:(lia) stores mono wr).
  destruct (C.gzc_stksh_wrA AI L Rx _ _ mx mp lo top W E.depth zeros writable heap floor ltac:(lia) room stores mono wr) as [zp wp].
  destruct (@GzipPrintfMiddleEnvironmentA.stack_region rc Rx mp top E.depth (NativeBase.al_top L) lo ltac:(lia) room cost top_bound zp wp stack_sh) as [stkclean stkcover].
  assert (klisted := GzipPrintfMiddleEnvironmentA.listed LB lib FK dx b k mapped).
  destruct (GzipPrintfMiddleStringsA.heap_region L Rx _ _ mp dst n ltac:(lia) hp ltac:(exists k; split; [exact klisted|unfold base,dst in *;lia])) as (_ & _ & _ & rd & cld & ind & rgd).
  assert (fmtp : bytes_at psegsAS mp A (F_fmt_fp_lib.zb fmt ++ [Z_to_bv 8 0])).
  { eapply bytes_at_transport; [exact fmtbytes|exact stores|]. unfold W,S.writes. cbn [disjoint_from length].
    rewrite length_app,F_fmt_fp_lib.zb_length. cbn [length].
    pose proof writer as (_ & (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (ks & self & addr & _) & _) & _).
    pose proof (Allocator.AI_block_bounds AI _ _ _ _ _ (GzCallA.to_ablockS ks) heap (GzipPrintfMiddleEnvironmentA.listed LB lib FK dx _ _ self)) as [pimg _].
    change (NativeBase.AIMG_HI<=ab3_addr ks) in pimg. destruct location as (P & sz & row & _ & _ & lim).
    pose proof (GzVprintfTailA.gzv_tl_globs_imgA _ _ row). unfold NativeBase.AIMG_HI,zlength in *; lia. }
  pose proof (GzipPrintfMiddleStringsA.read_format Rx mp A fmt glob location image image_sh fmtp chars a_lo) as str.
  assert (vap : F_pop_arg.va_area mp VA slots).
  { unfold F_pop_arg.va_area in *. eapply bytes_at_transport; [exact va|exact stores|]. unfold W,S.writes. cbn [disjoint_from]. lia. }
  destruct (@GzipPrintfMiddleStringsA.arguments rc _ _ _ _ Rx L _ LB bs lib FK m mx mp (table d bs) (table dx lib) p g gx sp tp slots args W dst n low high
    old_args cut_args hp glob image image_sh listed stores store_sep dest_fp ltac:(lia) ltac:(lia) ltac:(lia)) as [pargs okargs].
  assert (pref : GzipPrintShadowA.prefix_clean mp).
  { eapply Shadow.unpoisoned_agree; [exact pinned|]. intros x bound. change (GzipPrintShadowA.prefix_byte x) in bound.
    apply stores. rewrite wa_unsigned; [|exact (proj1 (GzipPrintShadowA.prefix_bounds x bound))].
    apply store_sep. intros touch. destruct (GzVprintfMidA.gzv_md_fpblkA dx LB lib FK p gx x) as (owned & member & between).
    - destruct writer as (_ & (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _) & _). exact self.
    - exact (proj2 (proj2 (proj2 (proj2 writer)))).
    - exact touch.
    - exact (GzipPrintShadowA.outside_block L Rx _ _ mx owned x heap member bound between). }
  destruct (GzipPrintShadowA.format_prefix Rx mp pref (proj1 glob) image_sh) as [pu [pw pr]].
  destruct (CalleeSnp6aP.rclean_of_win mp AddrAS.a_printf_core_3 9 ltac:(lia) ltac:(lia) pu pw) as [pfxclean _].
  assert (stk_mp : stk psegsAS mp lo high).
  { eapply stk_transport_disjoint; [exact stack|exact stores|exact mono|]. unfold W,S.writes. cbn [disjoint_from];lia. }
  destruct (stk_split psegsAS mp lo low high stk_mp ltac:(lia)) as [early local].
  destruct (SspCellsA.ssp_cellsA _ _ _ _ _ mp ltac:(rewrite <-Instance.AI_SA_E;exact hp)) as [guard ssp].
  assert (area_rng : rng Rx VA (8*zlength slots)) by (eapply rng_sub;[exact stack_rng|unfold ICVSN_DEPTH in cost;lia|lia]).
  assert (call_rng : rng Rx low (high-low)) by (eapply rng_sub;[exact stack_rng|lia|lia]).
  assert (floor_rng : rng Rx lo (top-lo)) by (eapply rng_sub;[exact stack_rng|lia|lia]).
  assert (env := GzCallInstAhSA.gzc_aheap_envA AI _ _ _ _ _ hp).
  unfold S.at_call. eapply Call.call_and_decide with (fmt:=fmt) (args:=args) (out:=out) (slots:=slots) (initial:=prefix) (r:=r) (lo:=low) (canary:=guard)
    (rstk:=hull low ICVSN_DEPTH) (rpfx:=hull AddrAS.a_printf_core_3 9) (RDst:=rd).
  all: rewrite ?sp_eq; try solve [eassumption|left;lia|lia|unfold rrng;exact pr|unfold inreg;cbn;lia
    |unfold StdioFiles.GLOBALS_TOP in *;exact above_image|unfold Shadow.KHIGH;pose proof (@ATOP_lo rc);lia].
  intros v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Ft fc' mf returned.
  unfold Call.returned,PrintfSuffixPost.vsnA_post in returned. cbv zeta in returned.
  destruct returned as (y0 & y1 & y2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & y3 & y4 & y5 & y6 & Ft' & f' & m' & same & edits & wm & inv & rounded & _ & local' & _ & output).
  pose proof (f_equal ms_mem same) as memory_eq. pose proof (f_equal ms_fcsr same) as csr_eq.
  cbn [MS ms_mem ms_fcsr] in memory_eq,csr_eq. subst m' f'. rewrite sp_eq in edits,local'. rewrite amount in output.
  assert (effect : formatted mf fc').
  { exists b,data,k,q,prefix,mp. cbv zeta. fold base dst. repeat (split; [first [eassumption | lia]|]); exact output. }
  split.
  - intros rejected reg1. eapply GzVprintfWalkA1.gzv_epilogue_walkA with (j24:=scratch) (lo:=lo).
    + eapply rw_cells_transport; [|exact edits|exact wm|]; [eapply rw_cells_transport;[exact frame|exact stores|exact mono|]|];
        unfold W,S.writes;cbn [disjoint_from cells_size csize];lia.
    + eapply (stk_merge psegsAS mf lo low high);[|exact local'|lia]. eapply stk_transport_disjoint; [exact early|exact edits|exact wm|]. cbn [disjoint_from];lia.
    + lia.
    + unfold ICVSN_DEPTH in cost;lia.
    + lia.
    + exact floor_rng.
    + exact inv.
    + intros _. apply refuse; assumption.
  - intros fits reg1 reg2. unfold Call.finish. rewrite <-fmtreg, <-vareg. eapply accept; eassumption.
Qed.
End Native.
