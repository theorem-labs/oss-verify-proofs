(*                      (api r2          PLAIN, pin            , lps         ): D17b/DP/Tr2/Sp/H_wantinfP.v = the r2 port
   (RULING      same base name, same lemma names) of w2 D17b/DP/Sp/H_wantinfP.v (the 11-15 plain walk of want_inf), by
                       with                            (every rule's count checked). want_inf's bytes on r2 equal the 11-15
   build's (BYTECMP row) and                  has the 11-15 offsets (want_inf+0x34 ra of jal dsl_hget, +0x44 the hn store,
   +0x58 ra of jal dsl_zalloc, +0x60..+0x94 the inlined new_stream, +0x108 the version literal, +0x120 ra of jal inflateInit2_,
   +0x144 the exit), so the walk is relabelled only: the imports to the r2 vocabulary (Tr2/PSpFrame, Tr2/Sp/{P_u16_u64,
   P_aflag}); the statement-file pieces it reads to their r2 homes: wi_frameP -> sites/want_inf_tail_stmtO_r2.wi_frameP_r2,
   P_WI_RET_INIT -> want_inf_tail_stmtO_r2.P_WI_RET_INIT_r2, P_INFLATEINIT2 ->       's Tr2/Sp/ZiStmtDP.P_INFLATEINIT2_,
   P_ZVERSION_I -> ZiStmtDP.P_ZLIB_VERSION_STR' (AddrP.d_lit_zlib_version: on r2 the same address as AddrP.a_want_inf_2);
   and in wiP_fill the two hook values the stepper renders are written by their AddrP names (f_fa_zalloc_hook,
   f_fa_zfree_hook) instead of the 11-15 numerals (no absolute address in the text). No other proof line changed. *)
(*         (Part D,           ): the machine pieces of plain want_inf(V, hn) (AddrP.f_want_inf, 436 bytes) on the graded
(* reloc_lits: moved to the unpatched link (          ) *)
   {02,13,14} plain build: U's H_wantinf / U_tr_W walks, U -> P. The code is U's but for the miss path: plain want_inf calls
   dsl_zalloc itself and INLINES new_stream (the three hook cells) and the two dsl_u8 choice reads (V's pc / frame_end / prog
   cells; the mod 5 by mulhu with the rodata constant 0x3333333333333334). Frame (64 bytes at sp - 64): +0 scratch, +8 n,
   +16 s4, +24 s3, +32 s2, +40 s1, +48 s0, +56 ra. Registers: s0 = hn, s1 = the stream, s2 = V, s3 = wb, s4 = rc.
   Offsets from the b021314 plain disassembly; addresses only through AddrP. *)
(* unit-d            (G2 ORIG_S, the want_inf site family): Orig/ edition r1 of the mover's twin (        ): ONE change, the
   statement text it names: A_wantinfP_stmt -> A_wantinfO_stmt (the inlined-frame statement r1 a7d52b64; it defines the
   same wi_frameP / P_WI_RET_INIT / P_INFLATEINIT2 / P_ZVERSION_I with the same bodies). The walk is frame-generic
   (sp, vA, hn, lo are Section variables), so nothing else moves. want_inf's code is the same in the original (unit-d
   callee compare, numerals only). NOT COMPILED. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require want_inf_tail_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_WANT_INF_H : Z := AddrP.f_want_inf.
Definition P_WI_RET_HGET : Z := (addr! (AddrP.f_want_inf + 0x34)).    (** ra of want_inf's [jal dsl_hget] *)
Definition P_WI_STORE : Z := (addr! (AddrP.f_want_inf + 0x44)).       (** [sd s3,0(s0)]: *hn = n *)
Definition P_WI_RET_ZA : Z := (addr! (AddrP.f_want_inf + 0x58)).      (** ra of want_inf's [jal dsl_zalloc] *)
Definition P_WI_EXIT : Z := (addr! (AddrP.f_want_inf + 0x144)).       (** the common exit: a0 = s1; epilogue; ret *)
Definition P_DSL_HGET_W : Z := AddrP.f_dsl_hget.
Definition P_DSL_ZALLOC_W : Z := AddrP.f_dsl_zalloc.
Definition P_FA_READY : Z := AddrP.d_fa_ready.
Definition K_INFZ_P : Z := 4.

(** want_inf's create-path windowBits from the two choice bytes (U_tr_W.wi_wb, P's u8_val / u8_pc) *)
Definition wi_wbP (v : vmc) (P : list byte) : Z :=
  ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).

Section WantInfP.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 80 <= sp.
  Hypothesis SPH : sp + 8 <= 2^64.

  (** want_inf's frame as cells at sp - 64 *)
  Definition wifP (m : word -> option byte) (scr : list byte) (w0 x1 x8 x9 x18 x19 x20 : word) : Prop :=
    rw_cells psegs m (sp + -64) (want_inf_tail_stmtO_r2.wi_frameP_r2 scr w0 x1 x8 x9 x18 x19 x20).

  (** [wiP_enter]: prologue, n = 0, the arguments of dsl_hget(V, K_INF, &n) *)
  Lemma wiP_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (scr : list byte),
       munch [(sp - 64, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -64) ->
       wifP m' scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20 ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 P_WI_RET_HGET) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9
                  (Z_to_bv 64 vA) (Z_to_bv 64 K_INFZ_P) (Z_to_bv 64 (sp + -56)) x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_DSL_HGET_W) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_WANT_INF_H) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ST MI K. unfold zu64 in HvA, Hhn. unfold P_WANT_INF_H, P_WI_RET_HGET, P_DSL_HGET_W, K_INFZ_P, wifP, want_inf_tail_stmtO_r2.wi_frameP_r2 in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 64%nat ST. do 12 zstep.
    lazymatch goal with H : rw_cells psegs _ (sp + -64) _ |- _ => rename H into FR end.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR].
  Qed.

  (** [wiP_ret]: the common exit (want_inf + 0x144): a0 = s1; epilogue; ret *)
  Lemma wiP_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s : Z) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y10 y18 y19 y20 : word),
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wifP m scr w0 x1 x8 x9 x18 x19 x20 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 y8 (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WI_EXIT) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold P_WI_EXIT, wifP, want_inf_tail_stmtO_r2.wi_frameP_r2 in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 8 zstep. release_frame FR ST sp. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

  (** [wiP_hit0]: dsl_hget hit (a0 = s <> 0), hn = NULL: return s *)
  Lemma wiP_hit0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s : Z) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 : word),
    hn = 0 -> 1 <= s < 2^64 ->
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wifP m scr w0 x1 x8 x9 x18 x19 x20 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WI_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros HN0 SR ST MI FR K. unfold zu64 in HvA, Hhn. unfold P_WI_RET_HGET in *. subst hn.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_f Br. try clear Br. zstep. zstep. br_t Br. try clear Br.
    eapply wiP_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.

  (** [wiP_store_ret]: want_inf + 0x44: *hn = s3; return s1 (shared by the hit path and the create path) *)
  Lemma wiP_store_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s v19 : Z) (junk : word) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y10 y20 : word),
    1 <= hn -> hn mod 8 = 0 -> 0 <= v19 < 2^64 ->
    (hn + 8 <= sp - 64 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wifP m scr w0 x1 x8 x9 x18 x19 x20 ->
    rw_cells psegs m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' hn [C8 (Z_to_bv 64 v19)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 v19) y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WI_STORE) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros HN1 HN8 VR SEP1 SEP2 ST MI FR HC K. unfold zu64 in HvA, Hhn. unfold P_WI_STORE, wifP, want_inf_tail_stmtO_r2.wi_frameP_r2 in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx hn _ |- _ => rename H into HC1 end | idtac "noHC"];
      first [lazymatch goal with H : rw_cells psegs mx (sp + -64) _ |- _ => rename H into FR1 end | idtac "noFR"];
      first [lazymatch goal with H : stk psegs mx lo _ |- _ => rename H into ST1 end | idtac "noST"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply wiP_ret; [exact ST1| exact MI1| exact FR1|]. intros ST2. eapply K; [exact MU1| exact WM1| exact MI1| exact ST2| exact HC1].
  Qed.

  (** [wiP_hitN]: dsl_hget hit, hn a caller cell: n (the frame's slot +8, written by dsl_hget) to *hn; return s *)
  Lemma wiP_hitN : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s n : Z) (junk : word) (scr : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 : word),
    1 <= hn -> hn mod 8 = 0 -> 1 <= s < 2^64 -> 0 <= n < 2^64 ->
    (hn + 8 <= sp - 64 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wifP m scr (Z_to_bv 64 n) x1 x8 x9 x18 x19 x20 ->
    rw_cells psegs m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' hn [C8 (Z_to_bv 64 n)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WI_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros HN1 HN8 SR NR SEP1 SEP2 ST MI FR HC K. unfold zu64 in HvA, Hhn. unfold P_WI_RET_HGET in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    unfold wifP, want_inf_tail_stmtO_r2.wi_frameP_r2 in FR.
    zstep. br_f Br. try clear Br. zstep. zstep. br_f Br. try clear Br. zstep.
    eapply wiP_store_ret; [exact HN1| exact HN8| exact NR| exact SEP1| exact SEP2| exact ST| exact MI| unfold wifP, want_inf_tail_stmtO_r2.wi_frameP_r2; exact FR| exact HC| exact K].
  Qed.

  (** [wiP_miss]: dsl_hget miss (a0 = 0): dsl_zalloc(V, 112), called from want_inf itself (new_stream is inlined) *)
  Lemma wiP_miss : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q
      (MS (mkR (Z_to_bv 64 P_WI_RET_ZA) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_ZALLOC_W) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WI_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros. unfold zu64 in HvA, Hhn. unfold P_WI_RET_HGET, P_WI_RET_ZA, P_DSL_ZALLOC_W in *.
    zstep. br_t Br. try clear Br. zstep. zstep. zstep. assumption.
  Qed.

  (** [wiP_znull]: dsl_zalloc refused (a0 = 0): s1 = 0, return NULL *)
  Lemma wiP_znull : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y8 y9 y19 y20 : word),
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wifP m scr w0 x1 x8 x9 x18 x19 x20 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WI_RET_ZA) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold P_WI_RET_ZA in *.
    zstep. br_t Br. try clear Br. zstep.
    eapply wiP_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.
End WantInfP.

(** brute-force check of a byte identity (U_tr_I.checkN, restated: DP does not import DU) *)
Fixpoint checkNP (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNP k' f end.
Lemma checkNP_sound : forall k f, checkNP k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNP] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.

(** clang's "x % 5" for a byte on the plain build (mulhu by the rodata constant 0x3333333333333334 ; slli 2 ; sub ; sub),
    as the stepper renders it *)
Definition mode5P_expr (b : Z) : Z :=
  b + - Z.land (Z.shiftr (b * 3689348814741910324) 64) 18446744073709551615
    + - Z.land (Z.shiftl (Z.land (Z.shiftr (b * 3689348814741910324) 64) 18446744073709551615) 2) 18446744073709551615.
Lemma mode5P_eq : forall b, 0 <= b < 256 -> mode5P_expr b = b mod 5.
Proof.
  intros b Hb. apply Z.eqb_eq. apply (checkNP_sound 256 (fun x => mode5P_expr x =? x mod 5)); [vm_compute; reflexivity| exact Hb].
Qed.

(** the five mode arms of the windowBits computation, as the stepper renders s3 (k = the base byte's low 3 bits) *)
Lemma wbP_k8 : forall k, 0 <= k < 8 -> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7.
Proof. intros k Hk. lia. Qed.
Lemma wbP_m2 : forall k, 0 <= k < 8 -> Z_to_bv 64 (bv_swrap 32 (k + 24)) = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) 2%N).
Proof. intros k Hk. destruct (wbP_k8 k Hk) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity. Qed.
Lemma wbP_m1 : forall k, 0 <= k < 8 -> Z_to_bv 64 (bv_swrap 32 (18446744073709551608 - k)) = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) 1%N).
Proof. intros k Hk. destruct (wbP_k8 k Hk) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity. Qed.
Lemma wbP_m0 : forall k, 0 <= k < 8 -> Z_to_bv 64 (bv_swrap 32 (k + 8)) = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) 0%N).
Proof. intros k Hk. destruct (wbP_k8 k Hk) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity. Qed.
Lemma wbP_m34 : forall k md, 0 <= k < 8 -> 3 <= md <= 4 ->
  Z_to_bv 64 (Z.land (Z.land (bv_swrap 32 (Z.b2z (0 <? md + -3) + -1)) 18446744073709551615) (Z.lor k 40))
  = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) (Z.to_N md)).
Proof.
  intros k md Hk Hm. assert (E : md = 3 \/ md = 4) by lia.
  destruct E as [->| ->]; destruct (wbP_k8 k Hk) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
Qed.
Lemma land7P : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

(* ===================================================================== *)
(** ** wiP_fill: back from dsl_zalloc with the block C: the inlined new_stream (hook stores), the two inlined dsl_u8
       reads, base / mode / wb, up to inflateInit2_'s entry (U's wi_fill, U -> P) *)
(* ===================================================================== *)
Lemma wiP_fill : forall (Q : machine_state -> Prop) (SP vA lo C : Z) (v : vmc) (P : list byte) (scr z64b z24b j64 j72 j80 : list byte) (nw : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (s1 s8 s9 s18 s19 s20 : word),
  AddrP.img_hi <= SP -> SP <= vA -> vA + VSIZE <= 2^64 -> SP mod 16 = 0 -> 0 < C -> C mod 8 = 0 -> C + 112 <= lo ->
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> mv_prog v + mv_prog_len v <= lo ->
  (mv_prog v + mv_prog_len v <= C \/ C + 112 <= mv_prog v) ->
  stk psegs m lo (SP - 64) -> lo + 16 <= SP - 64 ->
  rw_cells psegs m (SP - 64) (want_inf_tail_stmtO_r2.wi_frameP_r2 scr nw s1 s8 s9 s18 s19 s20) ->
  rw_cells psegs m C [CB 64 z64b; CB 8 j64; CB 8 j72; CB 8 j80; CB 24 z24b] ->
  rw_cells psegs m P_FA_READY [CB 1 [Z_to_bv 8 1]] ->
  (forall (m' : word -> option byte) (y14 : word),
     let v2 := set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))) in
     VAT psegs m' vA v2 -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> stk psegs m' lo (SP - 64) ->
     munch [(vA + 16, vA + 24); (C + 64, C + 88)] m m' -> wmono psegs m m' ->
     rw_cells psegs m' C [CB 64 z64b; C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 z24b] ->
     rw_cells psegs m' (SP - 64) (want_inf_tail_stmtO_r2.wi_frameP_r2 scr nw s1 s8 s9 s18 s19 s20) ->
     evt psegs Q (MS (mkR (Z_to_bv 64 want_inf_tail_stmtO_r2.P_WI_RET_INIT_r2) (Z_to_bv 64 (SP - 64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 C)
                      (Z_to_bv 64 C) (Z_to_bv 64 (wi_wbP v P)) (Z_to_bv 64 ZiStmtDP.P_ZLIB_VERSION_STR') (Z_to_bv 64 112) y14 x15 x16 x17
                      (Z_to_bv 64 vA) (Z_to_bv 64 (wi_wbP v P)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 ZiStmtDP.P_INFLATEINIT2_) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 (SP - 64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 C) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_RET_ZA) fc None m (seg_rom psegs)).
Proof.
  intros until s20. intros SP0 SV VB SP16 CP C8A CLO V PB MI PRE PLO PSEP ST LO FRW BLK FAR K.
  unfold P_WI_RET_ZA, want_inf_tail_stmtO_r2.P_WI_RET_INIT_r2, ZiStmtDP.P_INFLATEINIT2_, ZiStmtDP.P_ZLIB_VERSION_STR', P_FA_READY, want_inf_tail_stmtO_r2.wi_frameP_r2 in *. unfold VSIZE in VB.
  pose proof PRE as (WF & VAL & VPOS & VB' & PL & PCFE & FEPL & PP & SEP).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  replace (SP - 64) with (SP + -64) in ST, FRW, K |- * by lia.
  pose proof (munch_refl [(vA + 16, vA + 24); (C + 64, C + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz C (not taken) ; mv s1,C ; auipc ; auipc ; auipc ; lbu fa_ready ; ld pc ; ld fe ; addi ; addi ; neg ; and ; and ; sd ; sd ; sd *)
  (* the join at want_inf + 0x108: auipc ; addi ("1.3.1") ; li 112 ; mv a0,s1 ; mv a1,s3 ; jal inflateInit2_ *)
  assert (KK : forall (mx : word -> option byte) (z10 z11 z12 z13 z14 w19 : word), w19 = Z_to_bv 64 (wi_wbP v P) ->
    VAT psegs mx vA (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegs mx (mv_prog v) P -> mem_inv psegs mx ->
    stk psegs mx lo (SP + -64) -> munch [(vA + 16, vA + 24); (C + 64, C + 88)] m mx -> wmono psegs m mx ->
    rw_cells psegs mx C [CB 64 z64b; C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 z24b] ->
    rw_cells psegs mx (SP + -64) [CB 8 scr; C8 nw; C8 s20; C8 s19; C8 s18; C8 s9; C8 s8; C8 s1] ->
    evt psegs Q (MS (mkR y1 (Z_to_bv 64 (SP + -64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 C) z10 z11 z12 z13 z14 x15 x16 x17
                     (Z_to_bv 64 vA) w19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_want_inf + 0x108))) fc None mx (seg_rom psegs))).
  { intros mx z10 z11 z12 z13 z14 w19 -> V2 PB2 MI2 ST2 MU2 WM2 BLK2 FRW2. do 6 zstep.
    eapply (K mx z14); [exact V2| exact PB2| exact MI2| exact ST2| exact MU2| exact WM2| exact BLK2| exact FRW2]. }
  vat_open V.
  (* beqz C (not taken) ; mv s1,C ; auipc x3 ; lbu fa_ready ; ld pc ; ld fe ; addi ; addi ; neg ; and ; and ; sd ; sd ; sd ; bgeu *)
  zstep. br_f B0. try clear B0.
  do 12 zstep.
  replace (Z.land (Z.land (0 + - (1)) 18446744073709551615) AddrP.f_fa_zalloc_hook) with AddrP.f_fa_zalloc_hook by reflexivity.
  replace (Z.land (Z.land (0 + - (1)) 18446744073709551615) AddrP.f_fa_zfree_hook) with AddrP.f_fa_zfree_hook by reflexivity.
  do 4 zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_f B1. try clear B1.
    (* ld prog ; add ; addi pc+1 ; sd pc ; lbu b0 ; andi s3,b0,7 ; bltu *)
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep. zstep.
    assert (U0 : u8_val v P = bv_unsigned b0) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); exact ZB0).
    assert (UP0 : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    assert (K8 : 0 <= Z.land (bv_unsigned b0) 7 < 8) by (rewrite land7P by lia; apply Z.mod_pos_bound; lia).
    destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
    + br_t B2. try clear B2.
      (* ld prog ; addi ; sd pc ; auipc ; ld magic ; add ; lbu b1 ; mulhu ; slli ; sub ; sub *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
      zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
      zstep. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
        lazymatch R with context [Z_to_bv 64 (bv_unsigned b1 + ?r1 + ?r2)] => change (bv_unsigned b1 + r1 + r2) with (mode5P_expr (bv_unsigned b1)) end end.
      rewrite (mode5P_eq (bv_unsigned b1)) by lia.
      assert (U1 : u8_val (set_pc v (u8_pc v)) P = bv_unsigned b1).
      { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_lt _ _) LT2). exact ZB1. }
      assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 2).
      { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_lt _ _) LT2). lia. }
      assert (EW : wi_wbP v P = ZArmsGen.iwb_of (8 + Z.land (bv_unsigned b0) 7) (Z.to_N (bv_unsigned b1 mod 5))).
      { unfold wi_wbP. rewrite U0, U1, land7P by lia. reflexivity. }
      assert (V2 : forall mx, VAT psegs mx vA (set_pc (set_pc v (mv_pc v + 1)) (mv_pc v + 2)) ->
                     VAT psegs mx vA (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))))) by (intros mx H; rewrite UP1, UP0; exact H).
      pose proof (Z.mod_pos_bound (bv_unsigned b1) 5 ltac:(lia)) as MR. set (md := bv_unsigned b1 mod 5) in *.
      (* li a1,2 ; beq md,2 *)
      zstep. zstep.
      destruct (Z.eq_dec md 2) as [E2|N2].
      * br_t B3. try clear B3.
        (* + 0x194: addiw s3,s3,24 ; j join *)
        zstep. zstep.
        eapply KK; [rewrite EW, E2; exact (wbP_m2 _ K8)| apply V2; vat_close; eassumption| eassumption ..].
      * br_f B3. try clear B3. zstep. zstep.
        destruct (Z.eq_dec md 1) as [E1|N1].
        -- br_t B4. try clear B4.
           (* + 0x188: li a0,-8 ; subw s3,a0,s3 ; j join *)
           zstep. zstep. zstep.
           eapply KK; [rewrite EW, E1; exact (wbP_m1 _ K8)| apply V2; vat_close; eassumption| eassumption ..].
        -- br_f B4. try clear B4. zstep.
           destruct (Z.eq_dec md 0) as [E0|N0].
           ++ br_f B5. try clear B5.
              (* + 0x104: addiw s3,s3,8 ; falls into the join *)
              zstep.
              eapply KK; [rewrite EW, E0; exact (wbP_m0 _ K8)| apply V2; vat_close; eassumption| eassumption ..].
           ++ br_t B5. try clear B5.
              (* + 0x19c: addi a0,-3 ; snez ; ori a1,s3,40 ; addiw a0,-1 ; and s3 ; j join *)
              do 6 zstep.
              eapply KK; [rewrite EW; exact (wbP_m34 _ md K8 ltac:(lia))| apply V2; vat_close; eassumption| eassumption ..].
    + br_f B2. try clear B2.
      (* j + 0x104 ; addiw s3,s3,8 *)
      zstep. zstep.
      assert (U1 : u8_val (set_pc v (u8_pc v)) P = 0).
      { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE2). reflexivity. }
      assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 1).
      { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE2). reflexivity. }
      assert (EW : wi_wbP v P = ZArmsGen.iwb_of (8 + Z.land (bv_unsigned b0) 7) 0%N).
      { unfold wi_wbP. rewrite U0, U1, land7P by lia. reflexivity. }
      eapply KK; [rewrite EW; exact (wbP_m0 _ K8)| rewrite UP1, UP0; vat_close; eassumption| eassumption ..].
  - br_t B1. try clear B1.
    (* + 0xbc: li s3,0 ; bgeu (taken) ; addiw s3,s3,8 *)
    zstep. zstep. br_t B2. try clear B2. zstep.
    assert (U0 : u8_val v P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (UP0 : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (U1 : u8_val (set_pc v (u8_pc v)) P = 0).
    { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity. }
    assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v).
    { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity. }
    assert (EW : wi_wbP v P = 8) by (unfold wi_wbP; rewrite U0, U1; reflexivity).
    eapply KK; [rewrite EW; apply bv_eq; vm_compute; reflexivity| rewrite UP1, UP0; vat_close; eassumption| eassumption ..].
Qed.
