(*                             SITE infhdr_siteO_r2 (        R3, R7,    ,    ,    ,    ; the     's word        (3) relayed by
              ONE combined site at the library call; arm 18's twin of          's dsethdr_siteO_r2; proof owner        with       ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.infhdr_siteO_r2.
   11-15 sources (w2 plain-tactic texts), the steps arm 18's top took around target_run's [jal inflateGetHeader]:
     - HDNEW   : D17b/DP/Sp/A_hdnewO_stmt.v l.97-112 (hd_new_site_stmtO), used at D17b/DP/Sp/P_infhdrO.v l.1083-1158;
     - IBPUT   : D17b/DP/Sp/A_ihdrO_stmt.v l.50-59 (ib_put_site_stmtO), used at P_infhdrO.v l.1164-1182;
     - ZI_GH   : D17b/DP/Zi/ZiStmt2DP.v (inflateGetHeader_stmtP), used at P_infhdrO.v l.1214-1245;
     - hd_put + hstore and the re-file: P_infhdrO.v l.1249-1405 (P_infpushO.lu_replace_hd under HEAD_PUT_SYNC);
     - the close m9 -> m11: P_infhdrO.v l.1406-1452 (PA_supd.minvc_close_supd), into PINX (l.474: the relation PINNED to the
       lists and the header map), over which the note runs (l.1471) and the ihdr record is filed (SETIHDR, A_ihdrO_stmt.v
       l.61-71, used at l.1577).
   With librep FREE (R7) there is no header map, so the post returns the pinned relation as an ABSTRACT representation P with
   the laws its later users need: the two laws note_siteG_r2 takes (its LR_FRAME_law / LR_VM_law), P implies librep (the
   LIBERR way out, 11-15 minvc_of_pinx l.489), and the ihdr-record law (the Z_OK way out, 11-15 SETIHDR at the pinned map).
   PRE: the relation PINNED (sites/LibRepPin_r2: librep at the pre-grant list LA0 and D-state b, the arm's four grants [pre] in
   front), its MemInvPc conjuncts listed one by one as dsethdr_siteO_r2 lists them; the K_INF slot (want_inf's result); the
   struct and its buffers in blocks of [pre] (HDNEW's premises, vocabulary sites/HdNew_r2); the record's done flag 0 and its
   three maxima the buffers' lengths (what the arm's record has: ZArmsGen.op_inf_header l.625).
   POST: ZiStmt2DP's callee form (callee-saved registers, sp, gp, tp kept; a0 = rc), the relation at the model's state after
   [hd_new g ;; ib_put hid view ;; (inflateGetHeader_m) ;; hd_put hid h' ;; hstore slot K_INF ..] (op_inf_header's steps),
   the SAME cell record c, nothing at or above SPF changed but V's window, the arm's blocks [pre] unchanged outside the
   struct's 80 bytes and the struct's fields as before (r1,                  's replacement of r0's last conjunct, the lead's
                ; inflateGetHeader may rewrite the struct's padding bytes; r0 =          in sites/attic).
   r2 (                ,           ; r1 =          in sites/attic): [infhdr_max_ok] also asks a present buffer's maximum to
   be positive (0 < mx), as the model builds it (ZArmsGen.op_inf_header allocates a buffer only when em <> 0); without it an
   accepted call leaves no librep (ztinv's INF_HEAD_FIT needs ZiHdKept.hfit g: 0 < cap <= length). The DU twin
   du/igethdr_siteO_r2 states the same condition (         , agreed       ). Nothing else changed.
   r2 call site: target_run+0x3920 (the arm's walk,          A18_tl.oih_s11: mv a0,s0 ; mv a1,s2 ; mv s1,a3 ;
   jal inflateGetHeader), a0 = the slot's address word, a1 = the struct (block + 16); return target_run+0x3924.
   Use as a Section Hypothesis named infhdr_siteO_r2 : infhdr_siteO_r2_stmt librep hp. STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState InflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2 note_siteG_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_INFLATEGETHEADER_r2 : Z := AddrP.f_inflateGetHeader.

(** the model's steps the site covers (ZArmsGen.op_inf_header l.625-646): hd_new g files [g] under the id zt_new_head gives;
    ib_put files the header's own three buffers as its driver view; inflateGetHeader_m; hd_put files the record it returns;
    hstore re-files the slot under [hn] with the returned stream state *)
Definition infhdr_hid (d : DS) (g : gz_header) : Z := fst (zt_new_head (d_t d) g).
Definition infhdr_view (g : gz_header) : ibufs := {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}.
Definition infhdr_t2 (d : DS) (g : gz_header) : DslZlib.zt :=
  let t1 := snd (zt_new_head (d_t d) g) in zt_set_ibufs t1 (ib_update (zt_ibufs t1) (infhdr_hid d g) (infhdr_view g)).
Definition infhdr_call (d : DS) (g : gz_header) (ist : inflate_state) : inflate_state * Z * gz_header :=
  inflateGetHeader_m ist (infhdr_hid d g) g.
Definition infhdr_rc (d : DS) (g : gz_header) (ist : inflate_state) : Z := snd (fst (infhdr_call d g ist)).
Definition infhdr_d (d : DS) (g : gz_header) (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z) : DS :=
  let '(ist', _, h') := infhdr_call d g ist in
  let t2 := infhdr_t2 d g in
  let d3 := sd_t d (zt_set_heads t2 (hd_update (zt_heads t2) (infhdr_hid d g) h')) in
  sd_h d3 (set_nthN slot (d_h d3) {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}).

(** the 48-byte ihdr record the arm writes at PDSL_STATICS + 40 (AddrP.d_ihdr) after an accepted call (A18_tl.oih_s13):
    the struct, the three buffers, the three maxima, 0 *)
Definition infhdr_rec_cells (hs pe pn pcm : Z) (g : gz_header) : list cell :=
  [C8 (Z_to_bv 64 hs); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pcm);
   C4 (Z_to_bv 64 (gzh_extra_max g)); C4 (Z_to_bv 64 (gzh_name_max g)); C4 (Z_to_bv 64 (gzh_comm_max g)); C4 (Z_to_bv 64 0)].

(** a maximum is the length of its buffer, and positive (0 with no buffer) *)
Definition infhdr_max_ok (o : option (list Z)) (mx : Z) : Prop :=
  match o with None => mx = 0 | Some l => mx = Z.of_nat (length l) /\ 0 < mx end.

Section InfhdrSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the ihdr-record law of the returned representation: at any D-state the note leaves (table, slots, blocks, arena as
      after the site), writing the record of the header [hid] (struct [hs], buffers [pe] / [pn] / [pcm]) into the 48 statics
      bytes gives the library's relation at the table naming [hid] in ihdr (11-15 SETIHDR at the pinned header map) *)
  Definition infhdr_ihdr_law (P : mem -> DS -> list Z -> list block -> list block -> Prop) (d1 : DS) (hid hs pe pn pcm : Z)
      (g : gz_header) : Prop :=
    forall (st0 : PState) (m1 m2 : mem) (d' : DS) (ps : list Z) (LB LA LBL : list block),
      P m1 d' ps LA LBL -> d_h d' = d_h d1 -> d_t d' = d_t d1 -> d_blocks d' = d_blocks d1 -> d_arena d' = d_arena d1 ->
      RHEAP st0 (LB ++ LA ++ LBL) m1 ->
      rw_cells psegs m2 AddrP.d_ihdr (infhdr_rec_cells hs pe pn pcm g) -> munch [(AddrP.d_ihdr, AddrP.d_ihdr + 48)] m1 m2 ->
      wmono psegs m1 m2 ->
      librep m2 (sd_t d' (zt_set_ihdr (d_t d') hid)) ps LA LBL.

  (** the site's post *)
  Definition infhdr_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (pre : list block) (g : gz_header)
      (hb : block) (pe pn pcm : Z) (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem)
           (P : mem -> DS -> list Z -> list block -> list block -> Prop),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (infhdr_rc d g ist)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= infhdr_rc d g ist < 2^31
      /\ LR_FRAME_law P /\ LR_VM_law P /\ (forall m0 d0 ps LA LBL, P m0 d0 ps LA LBL -> librep m0 d0 ps LA LBL)
      /\ infhdr_ihdr_law P (infhdr_d d g slot z ist hn) (infhdr_hid d g) (blk_addr hb + 16) pe pn pcm g
      /\ 0 < infhdr_hid d g
      /\ MemInvPc P hp F (infhdr_d d g slot z ist hn) st m' c
      /\ dinv (infhdr_d d g slot z ist hn)
      /\ presP F (winVP F) m m'
      /\ (forall a, in_block pre a -> ~ (blk_addr hb + 16 <= a < blk_addr hb + 96) -> m' (wa a) = m (wa a))
      /\ hdr_cellsO m' (blk_addr hb + 16) g pe pn pcm.

  (** THE SITE: inflateGetHeader(strm = the slot's z_stream, head = the struct) from an inlined arm at sp = SPF, the relation
      PINNED at [LA0] / [b] with the arm's grants [pre] (MemInvPc (librepPin librep LA0 b) hp's conjuncts listed) *)
  Definition infhdr_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d b : DS) (st : PState) (m : mem) (c : vmc) (LA0 pre LBL : list block) (errv : word)
           (g : gz_header) (hb eb nb cb : block) (pe pn pcm : Z) (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F ->
      (* MemInvPc (librepPin librep LA0 b) hp F d st m c with LA = pre ++ LA0 *)
      VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
      arena_chain psegs m (mv_arena c) (d_arena d) (pre ++ LA0) -> scratch_ok m d (pre ++ LA0) ->
      RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m ->
      d_arena d = pin_names pre ++ d_arena b -> d_h d = d_h b -> d_t d = d_t b -> d_blocks d = d_blocks b ->
      librep m b (pws c) LA0 LBL ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m ->
      stk psegs m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
      dinv d ->
      (* the K_INF slot (want_inf's result) *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} ->
      (* the struct and its three optional buffers, in blocks of the arm's own grants (HDNEW's premises) *)
      In hb pre -> blk_size hb = 96 -> hdr_cellsO m (blk_addr hb + 16) g pe pn pcm -> hdr_fitsO g -> gzh_done g = 0 ->
      infhdr_max_ok (gzh_extra g) (gzh_extra_max g) -> infhdr_max_ok (gzh_name g) (gzh_name_max g) ->
      infhdr_max_ok (gzh_comment g) (gzh_comm_max g) ->
      hbufO m pre (gzh_extra g) eb pe -> hbufO m pre (gzh_name g) nb pn -> hbufO m pre (gzh_comment g) cb pcm ->
      (gzh_extra g <> None -> eb <> hb) ->
      (gzh_name g <> None -> nb <> hb /\ (gzh_extra g <> None -> nb <> eb)) ->
      (gzh_comment g <> None -> cb <> hb /\ (gzh_extra g <> None -> cb <> eb) /\ (gzh_name g <> None -> cb <> nb)) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (infhdr_postO F d st m c pre g hb pe pn pcm slot z ist hn FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz (blk_addr hb + 16)) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_INFLATEGETHEADER_r2) fc None m (seg_rom psegs)).
End InfhdrSiteO.
