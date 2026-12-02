(*                              SITE igethdr_siteO_r2, UBSan (DU) (        R3, R7,    ,    ,    ,    ,    ; the     's word       
   to           (3): ONE combined site for the header steps, here arm 18's twin of          's dsethdr_siteO_r2 (draft
                                                  md5         )). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.
   igethdr_siteO_r2 (   ,    ). Proof owner:        with        (   ). STATEMENT ONLY.
   11-15 sources (w2 plain-tactic texts), the steps arm 18 took at target_run's [jal inflateGetHeader] and after its note:
     - HDNEW  : D17b/DP/Sp/A_hdnewO_stmt.v l.92-129 (hd_new_site_stmtO; P_infhdrO.v l.367);
     - IBPUT  : D17b/DP/Sp/A_ihdrO_stmt.v l.54-63 (ib_put_site_stmtO; P_infhdrO.v l.368);
     - ZI_GH  : D17b/DP/Zi/ZiStmt2DP.v inflateGetHeader_stmtP (P_infhdrO.v l.370), its call and the slot re-file
                (lu_replace_hd, P_infpushO) and HEAD_PUT_SYNC (ZtLawsP.TREP_HEAD_PUT_SYNC, P_infhdrO.v l.373);
     - the note over the PINNED relation PINX (P_infhdrO.v l.474-493: pinx_frame, pinx_vm, minvc_of_pinx);
     - SETIHDR: D17b/DP/Sp/A_ihdrO_stmt.v l.70-77 (set_ihdr_site_stmtO; P_infhdrO.v l.369), the record write closed at the
                header map the GH step filed (ZtRepP.ihdr_rep m' (zt_set_ihdr t hid) HA).
   WHY ONE SITE AND A REPRESENTATION IN THE POST. With librep FREE (R7) the header map HA is hidden: HDNEW's post cannot feed a
   separate inflateGetHeader site, and SETIHDR (whose premise is ihdr_rep at HA, i.e. HA hid = the struct) cannot be stated
   over librep at all. So the call steps (hd_new ; ib_put ; inflateGetHeader_m ; hd_put ; hstore, ZArmsGen.op_inf_header
   l.643-647) are ONE site, and its post hands back the 11-15 PINX relation as an existential representation [P] (the    
   pattern of PendRep_r2): P's frame and vm laws (du/note_siteG_r2's LR_FRAME_law / LR_VM_law, the premises of the note site
   at P), and the two closes the arm needs after
   its note: rc <> Z_OK (P -> librep, 11-15 minvc_of_pinx) and rc = Z_OK (the 48-byte ihdr record written at
   PDSL_STATICS + 40 -> librep at zt_set_ihdr, 11-15 SETIHDR at the pinned HA). At librep := librepP, P := PINX LA LBL HA
   with HA the header map ZI_GH's post names;        /        prove the site from the 11-15 steps above.
   PRE: the relation PINNED (sites/du/LibRepPin_r2.librepPin: librep at the pre-grant list LA0 and D-state b, the arm's four
   grants [pre] in front), its MemInvPc conjuncts listed one by one so that [pre] is named; the struct and its buffers in
   blocks of [pre] (sites/du/HdNew_r2, HDNEW's premises); the header record is the model's (igethdr_g: all scalar fields 0,
   each maximum the length of its zeroed buffer or 0); the K_INF slot (want_inf's post).
   r2 UBSan call site: target_run+0x24d4 (ra target_run+0x24d8; the arm's walk target_run+0x24cc: mv a0,s7 ; mv a1,s4 ;
   jal inflateGetHeader), a0 = the slot's address word, a1 = the struct (dsl_zalloc's payload = block + 16), sp = SPF.
   Use as a Section Hypothesis named igethdr_siteO_r2 : igethdr_siteO_r2_stmt librep hp.
   REVISION 2 (          ,                ; gap found by             and          ): three premises added after the cmx line,
   (eo <> None -> 0 < emx) -> (no <> None -> 0 < nmx) -> (co <> None -> 0 < cmx). Revision 1 (6140aef4) let a present buffer
   be empty (eo = Some [] with emx = 0); after a Z_OK call the stream's header is that record, and INF_HEAD_FIT needs hfit
   (0 < cap <= length) for each present buffer, so no representation P met the post. op_inf_header allocates a buffer only
   when its max is not 0 (eok <- if em = 0 then false else dsl_zalloc em), so the arm meets the new premises. Nothing else
   changed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2.   (* LR_FRAME_law, LR_VM_law *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_INFLATEGETHEADER_r2 : Z := AddrU.f_inflateGetHeader.

(** the model's header record (ZArmsGen.op_inf_header l.640-642): every scalar field 0, the three optional zeroed buffers and
    their maxima *)
Definition igethdr_g (eo : option (list Z)) (emx : Z) (no : option (list Z)) (nmx : Z) (co : option (list Z)) (cmx : Z) : gz_header :=
  mkGZH 0 0 0 0 eo 0 emx no nmx co cmx 0 0.

(** the model's steps the site covers (ZArmsGen.op_inf_header l.643-647): hd_new g files [g] under the id zt_new_head gives;
    ib_put files the driver view of its three buffers; inflateGetHeader_m sets the stream's header to that id; hd_put stores
    the record it returns; hstore re-files the slot with the new inflate state *)
Definition igethdr_hid (d : DS) (g : gz_header) : Z := fst (zt_new_head (d_t d) g).
Definition igethdr_ib (g : gz_header) : ibufs := {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}.
Definition igethdr_t2 (d : DS) (g : gz_header) : DslZlib.zt :=
  let t1 := snd (zt_new_head (d_t d) g) in zt_set_ibufs t1 (ib_update (zt_ibufs t1) (igethdr_hid d g) (igethdr_ib g)).
Definition igethdr_res (d : DS) (g : gz_header) (ist : inflate_state) : inflate_state * Z * gz_header :=
  InflateApi2.inflateGetHeader_m ist (igethdr_hid d g) g.
Definition igethdr_rc (d : DS) (g : gz_header) (ist : inflate_state) : Z := let '(_, rcv, _) := igethdr_res d g ist in rcv.
Definition igethdr_d (d : DS) (g : gz_header) (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z) : DS :=
  let '(ist', _, h') := igethdr_res d g ist in
  let t2 := igethdr_t2 d g in
  sd_h (sd_t d (zt_set_heads t2 (hd_update (zt_heads t2) (igethdr_hid d g) h')))
       (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}).

Section IgethdrSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the two closes after the note: rc <> Z_OK (no record) and rc = Z_OK (the 48-byte ihdr record at PDSL_STATICS + 40:
      the struct, the three buffers, their maxima, 0; the arm's stores at target_run+0x2538 .. +0x2558) *)
  Definition igethdr_close_err (P : mem -> DS -> list Z -> list block -> list block -> Prop) : Prop :=
    forall m d ps LA LBL, P m d ps LA LBL -> librep m d ps LA LBL.
  Definition igethdr_close_ok (P : mem -> DS -> list Z -> list block -> list block -> Prop) (t : DslZlib.zt) (hid H pe pn pc emx nmx cmx : Z)
      : Prop :=
    forall (st : PState) (m m' : mem) (d : DS) (ps : list Z) (LB LA LBL : list block),
      P m d ps LA LBL -> RHEAP st (LB ++ LA ++ LBL) m -> d_t d = t ->
      rw_cells psegs m' (PDSL_STATICS + 40) [C8 (Z_to_bv 64 H); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                                             C4 (Z_to_bv 64 emx); C4 (Z_to_bv 64 nmx); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0)] ->
      munch [(PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegs m m' ->
      librep m' (sd_t d (zt_set_ihdr (d_t d) hid)) ps LA LBL.

  (** the site's post: the callee's return (callee-saved registers, sp, gp, tp kept; a0 = rc), the relation re-packaged at
      the model's state after the steps as a representation [P] with its laws, the SAME cell record c, nothing at or above
      SPF changed but V's window *)
  Definition igethdr_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (g : gz_header)
      (slot : N) (z : zstrm) (ist : inflate_state) (hn H pe pn pc : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem)
           (P : mem -> DS -> list Z -> list block -> list block -> Prop),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (igethdr_rc d g ist)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= igethdr_rc d g ist < 2^31
      /\ LR_FRAME_law P /\ LR_VM_law P
      /\ MemInvPc P hp F (igethdr_d d g slot z ist hn) st m' c
      /\ dinv (igethdr_d d g slot z ist hn)
      /\ igethdr_close_err P
      /\ igethdr_close_ok P (d_t (igethdr_d d g slot z ist hn)) (igethdr_hid d g) H pe pn pc
                          (gzh_extra_max g) (gzh_name_max g) (gzh_comm_max g)
      /\ presP F (winVP F) m m'.

  (** THE SITE: inflateGetHeader(strm = the slot's z_stream, head = the struct) from the inlined arm 18 at sp = SPF, the relation
      PINNED at [LA0] / [b] with the arm's grants [pre] (MemInvPc (librepPin librep LA0 b) hp's conjuncts listed) *)
  Definition igethdr_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d b : DS) (st : PState) (m : mem) (c : vmc) (LA0 pre LBL : list block) (errv : word)
           (eo no co : option (list Z)) (emx nmx cmx : Z) (hb eb nb cb : block) (pe pn pc : Z)
           (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      let g := igethdr_g eo emx no nmx co cmx in
      pactx_ok F ->
      (* MemInvPc (librepPin librep LA0 b) hp F d st m c with LA = pre ++ LA0 *)
      VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
      arena_chain psegs m (mv_arena c) (d_arena d) (pre ++ LA0) -> scratch_ok m d (pre ++ LA0) ->
      RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m ->
      d_arena d = pin_names pre ++ d_arena b -> d_h d = d_h b -> d_t d = d_t b -> d_blocks d = d_blocks b ->
      librep m b (pws c) LA0 LBL ->
      allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m ->
      stk psegs m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
      dinv d ->
      (* the K_INF slot (want_inf_site_stmtO_r2's post) *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} ->
      (* the model's record: each maximum the length of its zeroed buffer, or 0 with no buffer *)
      emx = (match eo with Some l => zlength l | None => 0 end) -> nmx = (match no with Some l => zlength l | None => 0 end) ->
      cmx = (match co with Some l => zlength l | None => 0 end) ->
      (eo <> None -> 0 < emx) -> (no <> None -> 0 < nmx) -> (co <> None -> 0 < cmx) ->
      Forall (fun v => v = 0) (match eo with Some l => l | None => [] end) ->
      Forall (fun v => v = 0) (match no with Some l => l | None => [] end) ->
      Forall (fun v => v = 0) (match co with Some l => l | None => [] end) ->
      (* the struct and its three optional buffers, in blocks of the arm's own grants (HDNEW's premises) *)
      In hb pre -> blk_size hb = 96 -> hdr_cellsO m (blk_addr hb + 16) g pe pn pc -> hdr_fitsO g ->
      hbufO m pre eo eb pe -> hbufO m pre no nb pn -> hbufO m pre co cb pc ->
      (eo <> None -> eb <> hb) ->
      (no <> None -> nb <> hb /\ (eo <> None -> nb <> eb)) ->
      (co <> None -> cb <> hb /\ (eo <> None -> cb <> eb) /\ (no <> None -> cb <> nb)) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (igethdr_postO F d st m c g slot z ist hn (blk_addr hb + 16) pe pn pc FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz (blk_addr hb + 16)) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_INFLATEGETHEADER_r2) fc None m (seg_rom psegs)).
End IgethdrSiteO.
