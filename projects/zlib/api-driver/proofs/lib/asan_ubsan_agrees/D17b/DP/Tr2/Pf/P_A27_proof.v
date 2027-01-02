(*                       PROOF of the fixed statement P_A27_stmt (                = D17b/DP/Tr2/Seg/P_A27.v): ARM 27 (mutate)
   of target_run on the r2 PLAIN pin (           , driver         ), entry target_run+0x638, exit target_run+0x3b2c.
   Port of the 11-15 D17b/DP/Sp/P_fr_mut4.v (mutate_okP l.847) with P_fr_mut.v / P_fr_mut2.v / P_fr_mut3.v and the walks
   P_tr_M*.v (plain-tactic sources in w2), over the r2 vocabulary (Tr2/{PSpFrame, ArmStmtP}) with the FREE librep / hp (R1,    ,
   R7), the shared sites of               (R3,    ,    ), the hput call site PA_hput.hput_siteP (       /            ) and the
   budget lift ArmBud_r2 (   ). Parts: P_A27_W1 .. P_A27_W5 (machine walks of the arm's own instructions), P_A27_G1 .. P_A27_G5
   (the model / frame glue; G5 proves G3's hput step from hput_siteP).
   Closing theorem: P_A27_proof : P_A27_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp (inner: mutate_core).
   Section Hypotheses (name : statement -- 11-15 source):
     LR_FRAME, LR_VM, LR_CLEAR, LR_ARENA, LR_BYTES, LR_KINDS, LR_HP_NONE, LR_HP_SOME, LR_HP_NZ, LR_ZSTRM, AM_KILL_DEF, AM_KILL_INF
                         -- the fields lr_frame lr_vm lr_clear lr_arena lr_bytes lr_kinds lr_hp_none lr_hp_some lr_hp_nz lr_zstrm
                            am_kill_def am_kill_inf of 11-15 ArmLawsP.arm_lawsP (D17b/DslSpec/ArmLawsP.v l.42-66), the 11-15
                            Hypothesis AMP of P_fr_mut4.v l.178, carried as laws (   )
     TW : towrite_stmt   -- P_fr_mut4.v l.179 (   )
     MALLOC : rmalloc_stmt -- P_fr_mut4.v l.180
     LR_FILE : lr_file_stmt librep -- P_fr_mut4.v l.181
     anote_sitePx_r2 : anote_sitePx_r2_stmt -- site (R3;        proved it): the AINV note call site (11-15 P_fr_mut3.v NOTEX,
                            from A_noteGO.note_siteG, imported lemmas in 11-15)
     acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp -- site (R3;       ): the reload block + accounting tail
                            (11-15 P_fr_mut.v AtTail / mut_acct, P_tr_M tr_SKIP + P_tails, imported lemmas in 11-15)
     BK27, BKK27         --     *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import ArmBud_r2 acct_post_r2 anote_sitePx_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A27_G3 P_A27_G4 P_A27_G5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A27.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section Arm27R2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> dstate bptr DslZlib.zt DslZlib.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtP librep hp P_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtP librep hp P_INFLATE_END (zkill_inf z st) pv F i d.
  Hypothesis TW : towrite_stmt.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis LR_FILE : lr_file_stmt librep.
  Hypothesis anote_sitePx_r2 : anote_sitePx_r2_stmt.
  Hypothesis acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp.
  Hypothesis BK27 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 27%N.
  Hypothesis BKK27 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 27%N.

  (** the arm without the budget: G4's mutate_okP_r2 with G5's hput step *)
  Theorem mutate_core : arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp 27%N.
  Proof.
    apply arm_stmtPx_of.
    eapply mutate_okP_r2; [ .. | eapply mut_ph3_r2 ];
      first [ exact LR_FRAME | exact LR_VM | exact LR_CLEAR | exact LR_ARENA | exact LR_BYTES | exact LR_KINDS | exact LR_HP_NONE
            | exact LR_HP_SOME | exact LR_HP_NZ | exact LR_ZSTRM | exact AM_KILL_DEF | exact AM_KILL_INF | exact TW | exact MALLOC
            | exact LR_FILE | exact anote_sitePx_r2 | exact acct_post_t3788_r2 ].
  Qed.

  (** THE ROW: the fixed statement                 (arm_stmtPxB 27), by the shared budget lift ArmBud_r2 (   ) *)
  Theorem P_A27_proof : P_A27_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A27_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 27%N mutate_core BK27 BKK27).
  Qed.
End Arm27R2.
