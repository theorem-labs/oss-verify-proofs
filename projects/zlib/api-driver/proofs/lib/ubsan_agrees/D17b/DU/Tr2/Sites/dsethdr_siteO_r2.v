(*                              UBSan (DU) TWIN (        R3,    ,    ,    ) of                                  (         , md5         ), module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsethdr_siteO_r2. The text below is the plain twin's with only D17b.DP -> D17b.DU
   (vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}; D17b/DU RMalloc*, StdioFiles, RDriver_iface), AddrP -> AddrU, DPImg -> DUImg,
   the site imports LibRepPin_r2 / HdNew_r2 from their DU twins; the image-free plain-root theme LibRepDef_r2 is imported
   unchanged (as du/deflateReset_siteO_r2 does). The plain header that follows is the source record (its offsets are the
   plain pin's). Proof owner: the plain twin's owner (   ).
   r2 UBSan call site: arm 8 target_run+0x17b8 [mv a0,s7 ; mv a1,s0 ; jal deflateSetHeader] (ra target_run+0x17c4), a0 = the
   slot's address word (want_def's stream, kept in s7), a1 = the struct (dsl_zalloc(80)'s payload, kept in s0). deflateSetHeader
   bytes equal to the 11-15 build (bytecompare            api-driver.ubsan vs               , 37/37 equal). *)
(*                              SITE dsethdr_siteO_r2 (        R3, R7,    ,    ;     's word        (3): ONE combined site; proof
   owner        with       ). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsethdr_siteO_r2.
   11-15 sources (w2 plain-tactic texts), the three steps arm 8's tail took at target_run's [jal deflateSetHeader]:
     - HDNEW : D17b/DP/Sp/A_hdnewO_stmt.v l.92-129 (hd_new_site_stmtO: the pinned librepPx over LA0 + the fresh blocks [pre],
       the header record [g] filed under the fresh id; proof A_hdnewO.hd_new_siteO);
     - ZD2.zd2_setheader : D17b/DP/Zd/ZdStmt2DP.v l.328-345 (deflateSetHeader_stmtP: srep_def at HA hid = Some hp);
     - the re-file : D17b/DP/Sp/P_dhdrO_refile.v (refile_def_out_zG) and P_dhdrO_tail.v l.207-262 (dhdr_tail's premises).
   With librep FREE (R7) the header map HA is gone, so HDNEW's post cannot feed a separate deflateSetHeader site: the three
   are ONE site over the free librep / hp, carried to r2. PRE: the relation PINNED (sites/LibRepPin_r2.librepPin: librep
   at the pre-grant list LA0 and D-state b, the arm's grants [pre] in front), its MemInvPc conjuncts listed one by one (as
   want_def_site_stmtO_r2 does) so that [pre] is named; the struct and its buffers in blocks of [pre] (HDNEW's premises,
   vocabulary sites/HdNew_r2, word for word); the K_DEF slot (dhdr_tail's premises). POST: deflateSetHeader_stmtP's zd_ret
   form (callee-saved registers, sp, gp, tp kept; a0 = rc) with the relation re-packaged at the D-state of the model's
   [hd_new g ;; deflateSetHeader_m ;; hstore slot] (ZArmsGen.op_def_header l.412-414), the SAME cell record c, nothing at or
   above SPF changed but V's window, and the arm's fresh blocks [pre] unchanged (the note reads the struct after the call).
   r2 call site: target_run+0x3a80 (the arm's walk target_run+0x3a78: mv a0,s4 ; mv a1,s1 ; jal deflateSetHeader), a0 = the
   slot's address word, a1 = the struct (block + 16). Use as a Section Hypothesis named dsethdr_siteO_r2 :
   dsethdr_siteO_r2_stmt librep hp. STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATESETHEADER_r2 : Z := AddrU.f_deflateSetHeader.

(** the model's steps the site covers (ZArmsGen.op_def_header l.412-414): hd_new g files [g] under the id zt_new_head gives;
    deflateSetHeader_m sets the stream's header to that id; hstore re-files the slot under [hn1] *)
Definition dsethdr_hid (d : DS) (g : gz_header) : Z := fst (zt_new_head (d_t d) g).
Definition dsethdr_rc (d : DS) (g : gz_header) (ds1 : deflate_state) : Z := snd (deflateSetHeader_m ds1 (dsethdr_hid d g)).
Definition dsethdr_d (d : DS) (g : gz_header) (slot : N) (z1 : zstrm) (ds1 : deflate_state) (hn1 : Z) : DS :=
  def_slot_set (sd_t d (snd (zt_new_head (d_t d) g))) slot z1 (fst (deflateSetHeader_m ds1 (dsethdr_hid d g))) hn1.

Section DsethdrSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the site's post: deflateSetHeader_stmtP's zd_ret form, the relation at the model's state after the three steps *)
  Definition dsethdr_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (pre : list block) (g : gz_header)
      (slot : N) (z1 : zstrm) (ds1 : deflate_state) (hn1 : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (dsethdr_rc d g ds1)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= dsethdr_rc d g ds1 < 2^31
      /\ MemInvPc librep hp F (dsethdr_d d g slot z1 ds1 hn1) st m' c
      /\ dinv (dsethdr_d d g slot z1 ds1 hn1)
      /\ presP F (winVP F) m m'
      /\ (forall a, in_block pre a -> m' (wa a) = m (wa a)).

  (** THE SITE: deflateSetHeader(strm = the slot's z_stream, head = the struct) from an inlined arm at sp = SPF, the relation
      PINNED at [LA0] / [b] with the arm's grants [pre] (MemInvPc (librepPin librep LA0 b) hp's conjuncts listed) *)
  Definition dsethdr_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d b : DS) (st : PState) (m : mem) (c : vmc) (LA0 pre LBL : list block) (errv : word)
           (g : gz_header) (hb eb nb cb : block) (pe pn pcm : Z) (slot : N) (z1 : zstrm) (ds1 : deflate_state) (hn1 : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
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
      (* the K_DEF slot (dhdr_tail's premises) *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
      Z.land hn1 DEF_USED = 0 \/ WB_OF hn1 <= 15 ->
      (* the struct and its three optional buffers, in blocks of the arm's own grants (HDNEW's premises; dhdr_tail's) *)
      In hb pre -> blk_size hb = 96 -> hdr_cellsO m (blk_addr hb + 16) g pe pn pcm -> hdr_fitsO g ->
      gzh_extra_max g = 0 -> gzh_name_max g = 0 -> gzh_comm_max g = 0 -> gzh_done g = 0 ->
      ZtInvU.hdr_nul g -> ZtInvU.hdr_xlen g ->
      hbufO m pre (gzh_extra g) eb pe -> hbufO m pre (gzh_name g) nb pn -> hbufO m pre (gzh_comment g) cb pcm ->
      (gzh_extra g <> None -> eb <> hb) ->
      (gzh_name g <> None -> nb <> hb /\ (gzh_extra g <> None -> nb <> eb)) ->
      (gzh_comment g <> None -> cb <> hb /\ (gzh_extra g <> None -> cb <> eb) /\ (gzh_name g <> None -> cb <> nb)) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dsethdr_postO F d st m c pre g slot z1 ds1 hn1 FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz (blk_addr hb + 16)) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATESETHEADER_r2) fc None m (seg_rom psegs)).
End DsethdrSiteO.
