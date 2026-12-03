(*                      (AU_A18;         R3, R7,    ,     ,    ;            's design word        /       ; DRAFT for            's
   review): AU SITE igethdr_siteA_r2, module D17b.DUAU.Tr2.Sites.igethdr_siteA_r2 (tree path D17b/DUAU/Tr2/Sites/
   igethdr_siteA_r2.v). STATEMENT ONLY.
   The ASan+UBSan twin of my UBSan site                                     (rev 2         ; proof                     ): ONE
   site for arm 18's header steps (ZArmsGen.op_inf_header's hd_new ; ib_put ; inflateGetHeader_m ; hd_put ; hstore) around
   the call `jal inflateGetHeader` at target_run+0x2e30 (ra target_run+0x2e34; a0 = the slot's z_stream word, read from the
   frame word s1 + 168; a1 = the struct, dsl_zalloc's payload A + 16), from the inlined arm at sp = ac_sp F.
   11-15 route (          Both/DUA/Sp/A_hdrA.v l.113-117, A_hdrX2A.v h18A_tailA): the arm took ZI_GH (Zi/A_ighStmt.
   inflateGetHeader_stmtA AI), REFILE_H (Sp/A_refileIS.refile_infHA_stmt) and NEW_HEAD (ZtLawsA.LU_NEW_HEAD_A) over the
   concrete LibRepA; here, as             asked (       (a)), they move into this site's PROOF (with ZtLawsA's
   TREP_IBUF_PUT_A / TREP_HEAD_PUT_A), at librep := LibRepA.librepA SD SI trepA tfpA, librepH := LibRepA.librepAH SD SI
   trepA tfpA.
   TWO FREE RELATIONS (                  ): [librep] (the arm's) and [librepH] : header map -> librep's type. The post
   hands back the relation at the header map HA the call filed (exists HA, MemInvAc (librepH HA) ..), the note's
   precondition (NSITE_H at librepAH HA), and [ihdr_okA] (the facts dsl.c's ihdr record needs at that HA). The arm's two
   closes are the laws [igethdr_close_errA] / [igethdr_close_okA] below, Section hypotheses of the ARM, discharged at the
   instance (LibRepA / ZtLawsA.TREP_SET_IHDR_A).
   PRE: my DU site's PINNED form in AU words (what four zalloc_siteA_r2 calls leave): MemInvAo's conjuncts one by one,
   librep at the pre-grant (b, LA0), the rest at (d, pre ++ LA0); the K_INF slot (want_inf's post); the model's header
   record g; the struct (block (p, A, 96) of [pre], payload A + 16) and its three buffers (blocks of [pre]); for the call
   (A_ighStmt): the struct 8-aligned above the image, its done field's zero shadow and room, and RNG over them.
   POST: back at ra with sp, gp, tp and the callee-saved registers kept, a0 = rc (an int); MemInvAc at the model's
   D-state after the five steps (igethdr_dA) for some header map HA with HA hid = the struct; dinv; [ihdr_okA]; nothing
   the arm keeps changed outside V's window (presFA AI F (winVA F)), as inflateReset_siteA_r2 ed.2.
   Use: [Hypothesis igethdr_siteA_r2 : igethdr_siteA_r2_stmt librep librepH hp AI glob_shzA.] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateApi2 GzHeader.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState PropExec FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio Prelim AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo ShadowA StackA ShadowWrA RTlsA StdioFilesA LayoutA PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZtLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation mem := (word -> option byte).
Local Notation psegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).

Module AS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.
Module VC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.
Module VR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.
Module MA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.
Module ZR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.
Module SH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.
Module EF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Module AO := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.

Definition A_INFLATEGETHEADER_r2 : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateGetHeader.

(** *** the model's steps (the DU twin's definitions over the AU D-state; ZArmsGen.op_inf_header's hd_new ; ib_put ;
    inflateGetHeader_m ; hd_put ; hstore are allocator-independent) *)
Definition igethdr_gA (eo : option (list Z)) (emx : Z) (no : option (list Z)) (nmx : Z) (co : option (list Z)) (cmx : Z) : gz_header :=
  mkGZH 0 0 0 0 eo 0 emx no nmx co cmx 0 0.
Definition igethdr_hidA (d : DS) (g : gz_header) : Z := fst (zt_new_head (DSt.d_t d) g).
Definition igethdr_ibA (g : gz_header) : ibufs := {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}.
Definition igethdr_t2A (d : DS) (g : gz_header) : DslZlib.zt :=
  let t1 := snd (zt_new_head (DSt.d_t d) g) in zt_set_ibufs t1 (ib_update (zt_ibufs t1) (igethdr_hidA d g) (igethdr_ibA g)).
Definition igethdr_resA (d : DS) (g : gz_header) (ist : inflate_state) : inflate_state * Z * gz_header :=
  InflateApi2.inflateGetHeader_m ist (igethdr_hidA d g) g.
Definition igethdr_rcA (d : DS) (g : gz_header) (ist : inflate_state) : Z := let '(_, rcv, _) := igethdr_resA d g ist in rcv.
Definition igethdr_dA (d : DS) (g : gz_header) (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z) : DS :=
  let '(ist', _, h') := igethdr_resA d g ist in
  let t2 := igethdr_t2A d g in
  DSt.sd_h (DSt.sd_t d (zt_set_heads t2 (hd_update (zt_heads t2) (igethdr_hidA d g) h')))
           (set_nthN slot (DSt.d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}).

(** *** the header node (sites/du/HdNew_r2's hdr_cellsO / hdr_fitsO / hbufO, word for word over AddrAUo's offsets and
    the AU blocks) *)
Definition hdr_cellsA (m : mem) (s : Z) (g : gz_header) (ex nm cm : Z) : Prop :=
  rw_cells psegs m (s + AO.o_gz_header__text) [C4 (wz (gzh_text g))]
  /\ rw_cells psegs m (s + AO.o_gz_header__time) [C8 (wz (gzh_time g))]
  /\ rw_cells psegs m (s + AO.o_gz_header__xflags) [C4 (wz (gzh_xflags g))]
  /\ rw_cells psegs m (s + AO.o_gz_header__os) [C4 (wz (gzh_os g))]
  /\ rw_cells psegs m (s + AO.o_gz_header__extra) [C8 (wz ex)]
  /\ rw_cells psegs m (s + AO.o_gz_header__extra_len) [C4 (wz (gzh_extra_len g))]
  /\ rw_cells psegs m (s + AO.o_gz_header__extra_max) [C4 (wz (gzh_extra_max g))]
  /\ rw_cells psegs m (s + AO.o_gz_header__name) [C8 (wz nm)]
  /\ rw_cells psegs m (s + AO.o_gz_header__name_max) [C4 (wz (gzh_name_max g))]
  /\ rw_cells psegs m (s + AO.o_gz_header__comment) [C8 (wz cm)]
  /\ rw_cells psegs m (s + AO.o_gz_header__comm_max) [C4 (wz (gzh_comm_max g))]
  /\ rw_cells psegs m (s + AO.o_gz_header__hcrc) [C4 (wz (gzh_hcrc g))]
  /\ rw_cells psegs m (s + AO.o_gz_header__done) [C4 (wz (gzh_done g))].
Definition hdr_fitsA (g : gz_header) : Prop :=
  0 <= gzh_time g < 2^64 /\ 0 <= gzh_extra_len g < 2^32 /\ 0 <= gzh_extra_max g < 2^32
  /\ 0 <= gzh_name_max g < 2^32 /\ 0 <= gzh_comm_max g < 2^32
  /\ -2^31 <= gzh_text g < 2^31 /\ -2^31 <= gzh_xflags g < 2^31 /\ -2^31 <= gzh_os g < 2^31
  /\ -2^31 <= gzh_hcrc g < 2^31 /\ -2^31 <= gzh_done g < 2^31.
Definition hbufA (m : mem) (pre : list ablk3) (o : option (list Z)) (b : ablk3) (p : Z) : Prop :=
  match o with
  | None => p = 0
  | Some l => In b pre /\ p = AS.ab3_addr b + 16 /\ 16 + Z.of_nat (length l) <= AS.ab3_size b
              /\ rw_cells psegs m p [CB (length l) (map (fun v => Z_to_bv 8 v) l)]
              /\ Forall (fun v => 0 <= v < 256) l /\ Z.of_nat (length l) < 2^16
  end.

(** the arena names of the arm's grants (LibRepA's LR_ARENA: a grant (p, A, n) puts (p, n) in front of d_arena) *)
Definition pin_namesA (pre : list ablk3) : list (aptrA * Z) := map (fun b => (fst (fst b), AS.ab3_size b)) pre.

(** *** what dsl.c's ihdr record needs at the header map HA (ZtRepA.ihdr_repA's non-zero branch at [zt_set_ihdr t id]):
    the record's words h / e / n / c and caps emax / nmax / cmax for header [id] *)
Definition ihdr_okA (HA : Z -> option Z) (t : DslZlib.zt) (id h e n c emax nmax cmax : Z) : Prop :=
  let g := hd_lookup (zt_heads t) id in
  let v := ZR.hviewA t id in
  0 < id /\ In id (map fst (zt_heads t)) /\ In id (map fst (zt_ibufs t)) /\ HA id = Some h   (* rev 2: + the view *)
  /\ ZR.obuf_ptrA HA (ZR.hkeyA id 1) (ib_extra v) e /\ ZR.obuf_ptrA HA (ZR.hkeyA id 2) (ib_name v) n
  /\ ZR.obuf_ptrA HA (ZR.hkeyA id 3) (ib_comm v) c
  /\ emax = gzh_extra_max g /\ nmax = gzh_name_max g /\ cmax = gzh_comm_max g
  /\ (forall l, ib_extra v = Some l -> Z.of_nat (length l) = emax)
  /\ (forall l, ib_name v = Some l -> Z.of_nat (length l) = nmax)
  /\ (forall l, ib_comm v = Some l -> Z.of_nat (length l) = cmax).

Section IgethdrSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable librepH : (Z -> option Z) -> mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the arm's two closes after its note (laws relating the two relations; Section hypotheses of the arm, discharged at
      librep := LibRepA.librepA .., librepH := LibRepA.librepAH ..): rc <> Z_OK (no record) and rc = Z_OK (dsl.c's 48-byte
      ihdr record at AddrAU.d_ihdr written; target_run+0x2e88 .. +0x2eac) *)
  Definition igethdr_close_errA : Prop :=
    forall HA m d ps LA LBL, librepH HA m d ps LA LBL -> librep m d ps LA LBL.
  Definition igethdr_close_okA : Prop :=
    forall (HA : Z -> option Z) (m m' : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (id h e n c emax nmax cmax : Z),
      librepH HA m d ps LA LBL -> ihdr_okA HA (DSt.d_t d) id h e n c emax nmax cmax ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtLawsA.ihdr_apartA LA -> (forall blk, In blk (LA ++ LBL) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= AS.ab3_addr blk) ->   (* rev 2 *)
      rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr
        [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax); C4 (wz cmax); C4 (wz 0)] ->
      LibRepA.keepsA m m' (fun a => ~ LibRepA.ihdr_rangeA a) ->
      librep m' (DSt.sd_t d (zt_set_ihdr (DSt.d_t d) id)) ps LA LBL.

  (** the site's post *)
  Definition igethdr_postA (F : AS.actxA) (RNG : EF.footprint) (d : DS) (s : MA.PStateA) (m : mem) (c : VC.vmc) (g : gz_header)
      (slot : N) (z : zstrm) (ist : inflate_state) (hn q pe pn pc : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let d' := igethdr_dA d g slot z ist hn in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (HA : Z -> option Z),
      ms' = MState.MS (mkR x1 (wz (AS.ac_sp F)) (wz (AS.ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
                           t0 t1 t2 x8 x9 (wz (igethdr_rcA d g ist)) a1 a2 a3 a4 a5 a6 a7
                           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                      FR' (MState.ret_pc x1) fc' None m' (PropExec.seg_rom psegs)
      /\ FP.frm0 fc' /\ -2^31 <= igethdr_rcA d g ist < 2^31
      /\ AS.MemInvAc (librepH HA) hp AI glob_shzA F RNG d' s m' c
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d'
      /\ HA (igethdr_hidA d g) = Some q
      /\ ihdr_okA HA (DSt.d_t d') (igethdr_hidA d g) q pe pn pc (gzh_extra_max g) (gzh_name_max g) (gzh_comm_max g)
      /\ AS.presFA AI F (AS.winVA F) m m'.

  (** THE SITE: inflateGetHeader(strm = the slot's z_stream, head = the struct) from the inlined arm 18 at sp = ac_sp F,
      the relation PINNED at [LA0] / [b] with the arm's grants [pre] (MemInvAo's conjuncts listed) *)
  Definition igethdr_siteA_r2_stmt : Prop :=
    forall (F : AS.actxA) (RNG : EF.footprint) (d b : DS) (s : MA.PStateA) (m : mem) (c : VC.vmc)
           (LA0 pre LBL : list ablk3) (errv : word)
           (eo no co : option (list Z)) (emx nmx cmx : Z) (hb eb nb cb : ablk3) (pe pn pc : Z)
           (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      let g := igethdr_gA eo emx no nmx co cmx in
      let q := AS.ab3_addr hb + 16 in
      AS.actx_okA F -> AS.ac_s1 F = AS.ac_sp F -> AS.fpA F RNG ->
      (* MemInvAo librep F RNG d s m c (pre ++ LA0) LBL errv, with librep at the pre-grant b / LA0 *)
      VC.VAT psegs m (AS.V_A F) c -> VR.vm_rel hp (AS.ac_pay F) (AS.ac_cfg F) d c -> VR.vm_wf d ->
      VR.arena_chain psegs m (VC.mv_arena c) (DSt.d_arena d) (pre ++ LA0) -> AS.scratch_okA m d (pre ++ LA0) ->
      AHEAPa (AS.ac_L F) RNG (MA.psa_m s) (map AS.to_ablock (AS.ac_lb F ++ (pre ++ LA0) ++ LBL) ++ AS.ac_fk F) m ->
      DSt.d_arena d = pin_namesA pre ++ DSt.d_arena b -> DSt.d_h d = DSt.d_h b -> DSt.d_t d = DSt.d_t b ->
      DSt.d_blocks d = DSt.d_blocks b ->
      librep m b (AS.pws c) LA0 LBL ->
      VR.aef_cells psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m (MA.psa_so s) ->
      Mem.bytes_at psegs m (AS.ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_prog d)) ->
      Mem.bytes_at psegs m (AS.ac_cfg F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_cfg d)) ->
      AS.ab3_addr (AS.ac_buf F) <= AS.ac_cfg F ->
      AS.ac_cfg F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (DSt.d_cfg d) <= AS.ac_pay F ->
      AS.ac_pay F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (DSt.d_prog d) <= AS.ab3_addr (AS.ac_buf F) + AS.ab3_size (AS.ac_buf F) ->
      rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [C4 errv] -> AS.astdout_ptr_cells m ->
      Mem.mem_inv psegs m -> stk psegs m (AS.ac_lo F) (AS.ac_sp F) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.rauxv_okA m (AS.ac_ab F) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (AS.ac_sp F) AS.ARM_STACK_A ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m (AS.ac_sp F) AS.ARM_STACK_A ->
      SH.shz0 psegs m (AS.V_A F) AS.A_V_SIZE -> glob_shzA m ->
      AS.vhull_okA RNG m (AS.V_A F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA RNG m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
      (* the K_INF slot (want_inf_siteA_r2's post) *)
      (slot < 16)%N -> nthN slot (DSt.d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} ->
      (* the model's record: each maximum the length of its zeroed buffer, or 0 with no buffer; a present buffer is not
         empty (op_inf_header allocates a buffer only when its max is not 0) *)
      emx = (match eo with Some l => zlength l | None => 0 end) -> nmx = (match no with Some l => zlength l | None => 0 end) ->
      cmx = (match co with Some l => zlength l | None => 0 end) ->
      (eo <> None -> 0 < emx) -> (no <> None -> 0 < nmx) -> (co <> None -> 0 < cmx) ->
      Forall (fun v => v = 0) (match eo with Some l => l | None => [] end) ->
      Forall (fun v => v = 0) (match no with Some l => l | None => [] end) ->
      Forall (fun v => v = 0) (match co with Some l => l | None => [] end) ->
      (* the struct and its three optional buffers, in blocks of the arm's own grants *)
      In hb pre -> AS.ab3_size hb = 96 -> hdr_cellsA m q g pe pn pc -> hdr_fitsA g ->
      hbufA m pre eo eb pe -> hbufA m pre no nb pn -> hbufA m pre co cb pc ->
      (eo <> None -> eb <> hb) ->
      (no <> None -> nb <> hb /\ (eo <> None -> nb <> eb)) ->
      (co <> None -> cb <> hb /\ (eo <> None -> cb <> eb) /\ (no <> None -> cb <> nb)) ->
      (* the call's ASan facts on the struct (A_ighStmt): 8-aligned above the image, the done field's zero shadow and
         room, the footprint over them *)
      q mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= q ->
      u8ro psegs m (SH.shadow_of (q + 72)) [Z_to_bv 8 0] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (q + 72) 4 ->
      EF.rng RNG (q + 72) 4 -> EF.rng RNG (SH.shadow_of (q + 72)) 1 ->
      bv_unsigned x1 mod 2 = 0 -> FP.frm0 fc ->
      EF.evtF psegs RNG
        (igethdr_postA F RNG d s m c g slot z ist hn q pe pn pc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MState.MS (mkR x1 (wz (AS.ac_sp F)) (wz (AS.ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
                        x5 x6 x7 x8 x9 (wz (nthN slot (AS.pws c) 0)) (wz q)
                        x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           FR (wz A_INFLATEGETHEADER_r2) fc None m (PropExec.seg_rom psegs)).
End IgethdrSiteA.
