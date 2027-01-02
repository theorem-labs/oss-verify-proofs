(*                              SITE deflate_push_site_r2 (        R3, R7,    ; owner of the proof:       ). deflate(s, flush)
   as arm 10 (OP_DEF_PUSH, dsl.c fa6ddf48 l.1116-1120) calls it at target_run+0x2418, over the FREE librep of Tr2/ArmStmtP.
   11-15             arm-10 proof                       (plain text in w2) l.815-940, which composed
     ZdStmt2DP.zd2_deflate (the callee contract over the concrete srep_def / trep: Hypothesis ZD2, P_dpushO.v l.434)
     with LibRepP.lux_slot_blk, ZdRdiSymLoU.blk_deflate_gm and PA_refileOG.refile_def_out_nG (the slot re-filed with
     deflate's (z', ds') at the library side's n = hnL) into the step "from the call to its return". R7: a callee fact the
     11-15 proof derived from the concrete librepP becomes one site over the free librep; this is that step, nothing more.
   PRE: target_run's frame (sp = SPF), MemInvPc split as MemInvPcNL (every conjunct but librep) plus librep, slot i a K_DEF
     stream (z, ds) at V's address word pv, the four cursors as the arm set them (next_in = sc_in holding inb, avail_in = |inb|,
     next_out = sc_out, avail_out = cap; the statics' sc_in / sc_out words), a0 = pv, a1 = flush.
   POST (continuation form): back at ra with a0 = rc, the callee-saved registers, sp, gp, tp and FR kept; MemInvPcNL at the
     same D-state and V record; librep at the D-state whose slot i holds (zr_strm zr, ds') with n = hnL (any hnL: the arm passes
     hn | DEF_USED); the cursors advanced (zlib's next_in/avail_in/next_out/avail_out); deflate's output at sc_out;
     presP with no window (deflate writes only below sp, the library's blocks and the arena). The model call is
     ZArmsGen.op_def_push's: deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall inb cap z) flush.
   Use as a Section Hypothesis named deflate_push_site_r2 : deflate_push_site_r2_stmt librep hp.
                                 (successor of the author; approved by               /       ): TWO premises added, nothing else:
   (a) to the continuation, the output's byte range Forall (fun b => 0 <= b < 256) (zr_output zr), a conjunct of the 11-15 callee
   contract's post (ZdStmt2DP.v:169, zd2_deflate) that the first text dropped; arm 10's report and keep sites need it (11-15
   P_dpushO.v l.850 OUTB, l.1078, l.1184); (b) to the pre, 0 <= sin < 2^64 and 0 <= sout < 2^64 beside the statics-cell premises
   (         's finding in the DU twin,      the C8 statics words wrap, yet the post states bytes_at m' sout ...).
                                 (    fix, the     's        of        on             's                             ): the free
   binder hnL is GONE; the post re-files slot i with h_n := Z.lor hn DEF_USED, the 11-15 route (P_dpushO.v l.918-936: refile_def_out_nG
   at hn | DEF_USED with ZdHdrpApiU.DEFF_used_of). In the POST paragraph above read "n = hn | DEF_USED" for "n = hnL". *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateGz.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepCurDef_r2.   (* zs_curwR *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition P_DEFLATE_R2 : Z := AddrP.f_deflate.

Section DeflatePushSite.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** Tr2/ArmStmtP.MemInvPcNL: MemInvPc's conjuncts except [librep], with LA, LBL and errv named (the frame a library call keeps) *)
  Definition MemInvPcNL (F : actxP) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word) : Prop :=
    VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
    /\ PCONSTS_any F m
    /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
    /\ RHEAP s (ac_lb F ++ LA ++ LBL) m
    /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
    /\ stdout_file m (ps_so s)
    /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
    /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
    /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).

  Definition deflate_push_site_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word)
           (i : N) (z : zstrm) (ds : deflate_state) (hn : Z) (inb : list Z) (cap flush sin sout : Z)
           (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop),
      pactx_ok F -> MemInvPcNL F d s m c LA LBL errv -> librep m d (pws c) LA LBL -> dinv d ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
      rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
      0 <= sin < 2^64 -> 0 <= sout < 2^64 ->   (*                   ,        /           (   ): the words wrap *)
      zs_curwR m (nthN i (pws c) 0) (Z_to_bv 64 sin) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 sout) (Z_to_bv 64 cap) ->
      bytes_at psegs m sin (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
      0 <= cap <= 16384 -> 0 <= flush <= 6 ->
      gp = Z_to_bv 64 (ac_gp F) -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32),
         let '(ds', zr) := DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall inb cap z) flush in
         frm0 fc' -> -2^31 <= zr_rc zr < 2^31 ->
         0 <= zr_consumed zr <= zlength inb -> 0 <= zlength (zr_output zr) <= cap ->
         Forall (fun b => 0 <= b < 256) (zr_output zr) ->   (*                     zd2_deflate's post, ZdStmt2DP.v:169 *)
         MemInvPcNL F d s m' c LA LBL errv ->
         librep m' (sd_h d (set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hn DEF_USED |}))
                (pws c) LA LBL ->
         zs_curwR m' (nthN i (pws c) 0) (Z_to_bv 64 (sin + zr_consumed zr)) (Z_to_bv 64 (zlength inb - zr_consumed zr))
                  (Z_to_bv 64 (sout + zlength (zr_output zr))) (Z_to_bv 64 (cap - zlength (zr_output zr))) ->
         bytes_at psegs m' sout (to_bytes (zr_output zr)) ->
         rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
         presP F (fun _ => False) m m' ->
         evt psegs Q (MS (mkR ra (Z_to_bv 64 (ac_sp F)) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                         FR (ret_pc ra) fc' None m' (seg_rom psegs))) ->
      evt psegs Q (MS (mkR ra (Z_to_bv 64 (ac_sp F)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (nthN i (pws c) 0)) (Z_to_bv 64 flush)
                           a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 P_DEFLATE_R2) fc None m (seg_rom psegs)).
End DeflatePushSite.
