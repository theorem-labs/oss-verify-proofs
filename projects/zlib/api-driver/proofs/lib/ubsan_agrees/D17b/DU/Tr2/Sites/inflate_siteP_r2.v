(*                              SITE inflate_siteP_r2, UBSan (DU) TWIN (        R3, R7,    ,    ,    ,    ) of          's
                                    (md5 in                    ), from 11-15 D17b/DP/Sp/P_infpushO.v l.1900-2400 (the call
   ZI_INFLATE : ZiStmt2DP.inflate_stmtP srep_inf ZtHrepP.hrep ZtHrepP.hfp, l.1015 / ZiStmt2DP.v l.150, with ZI l.990, the cursor
   interims SREP_INF_CUR / SREP_INF_CUR_FRAME l.994-997, the header write-back law HEAD_PUT_SYNC l.1016 and the LibRepP re-file
   of the slot over the grants l.1217-1347; the 11-15 UBSan twin is                        with ZiStmt2DU.inflate_stmtU).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflate_siteP_r2. Proof owner:        (   ,    ).
   The text is the plain twin's word for word except the UBSan vocabulary: AddrU (f_inflate, the z_stream field offsets),
   DUImg, DU RMalloc* / StdioFiles / RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP} (V = SPF + 504); PDSL_STATICS is
   DUImg's. In the r2 UBSan pin dsl_step is INLINED in target_run (        UBSan section), so the call is made by the arm at
   sp = SPF exactly as on plain: r2 UBSan arm 20, [jal inflate] at target_run+0xfac, ra target_run+0xfb0 (         
   dis/target_run_ubsan.dis), a0 = the slot's address word, a1 = flushes[fl]; the arm set the four cursors at
   target_run+0xf78 .. +0xf94 (du/LibRepCurInf_r2 carries the relation across those stores). hd_put_sync_d_r2 is the plain
   twin's pure restatement of ZArmsGen.hd_put_sync (ZArmsGen.v l.86-88), text-identical.
   ONE premise more than the plain twin (          ): [0 <= outp < 2^64]. The post writes cells at outp, but the pre bounds
   outp only through the statics word [wz outp] (which wraps); the 11-15 contract ZiStmt2DP.inflate_stmtP l.184-185 has
   outp's range (rw_cells m outp [CB out_cap junk], 0 < outp, off the image). With the premise, scratch_ok's sc_out cell
   gives outp = the sc_out payload address exactly. The arm has it (outp = A2 + 16 of scratch_ok, a heap address).
   REVISION 2 (                , with          's plain revision approved by        and the            ): ONE post conjunct
   more, after presP F (winVP F) m m': rw_cells psegs m' (PDSL_STATICS + 16) [C8 (wz outp)] (the sc_out statics cell survives
   inflate). 11-15                               's rpres conjunct (l.122-148) with X = zi2X (l.106-108): dsl.c's statics lie
   outside X. Needed because r2 UBSan arm 20 reloads sc_out from that cell after the call: [ld a3,16(s8)] at target_run+0xff8
   (the report) and [ld a2,16(s8)] at target_run+0x10e8 (keep), s8 = statics (          dis/target_run_ubsan.dis).
   Revision 1 (d9f212e5) is in                      
   Use as a Section Hypothesis named inflate_siteP_r2 : inflate_siteP_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition P_INFLATE_r2 : Z := AddrU.f_inflate.
(** schedule ticks inflate may consume (ZiStmt2DP.ZI2_TICKS = 2: updatewindow allocates at most the window) *)
Definition ZIF_TICKS_r2 : Z := 2.

(** the D-state after ZArmsGen.hd_put_sync id h (ZArmsGen.v l.86-88 over hd_put l.79-80): no change for id 0, else the record
    stored back and the driver's buffer view re-synchronised *)
Definition hd_put_sync_d_r2 (id : Z) (h : gz_header) (d : DS) : DS :=
  if id =? 0 then d
  else let t1 := zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h) in
       sd_t d (zt_set_ibufs t1 (ib_update (zt_ibufs t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) h))).

Section InflateSite.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition inflate_siteP_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state)
           (inp outp out_cap flush : Z) (inb : list Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      rw_cells psegs m (PDSL_STATICS + 8) [C8 (wz inp)] ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
      rw_cells psegs m (PDSL_STATICS + 16) [C8 (wz outp)] -> 0 <= outp < 2^64 -> 0 <= out_cap <= 16384 ->
      rw_cells psegs m (nthN slot (pws c) 0 + AddrU.o_z_stream__next_in) [C8 (wz inp)] ->
      rw_cells psegs m (nthN slot (pws c) 0 + AddrU.o_z_stream__avail_in) [C4 (wz (zlength inb))] ->
      rw_cells psegs m (nthN slot (pws c) 0 + AddrU.o_z_stream__next_out) [C8 (wz outp)] ->
      rw_cells psegs m (nthN slot (pws c) 0 + AddrU.o_z_stream__avail_out) [C4 (wz out_cap)] ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      d_alloc_n d + ZIF_TICKS_r2 < 2^31 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush
                                  (hd_lookup (zt_heads (d_t d)) (is_head ist))) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte)
                  (nb : list (N * (bptr * Z))) (junk' : list byte),
             ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZIF_TICKS_r2
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ MemInvPc librep hp F
                  (let d2 := hd_put_sync_d_r2 (is_head ist) hd' d' in
                   sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})) st' m' c
             /\ presP F (winVP F) m m'
             /\ rw_cells psegs m' (PDSL_STATICS + 16) [C8 (wz outp)]
             /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
             /\ rw_cells psegs m' (nthN slot (pws c) 0 + AddrU.o_z_stream__next_in) [C8 (wz (inp + zr_consumed zr))]
             /\ rw_cells psegs m' (nthN slot (pws c) 0 + AddrU.o_z_stream__avail_in) [C4 (wz (zlength inb - zr_consumed zr))]
             /\ rw_cells psegs m' (nthN slot (pws c) 0 + AddrU.o_z_stream__next_out) [C8 (wz (outp + zlength (zr_output zr)))]
             /\ rw_cells psegs m' (nthN slot (pws c) 0 + AddrU.o_z_stream__avail_out) [C4 (wz (out_cap - zlength (zr_output zr)))]
             /\ rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz flush) x12
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_INFLATE_r2) fc None m (seg_rom psegs)).
End InflateSite.
