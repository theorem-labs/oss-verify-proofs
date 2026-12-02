(*                        (                ,            rulings (a) / (b)): D17b/DUA/Tr2/Sp/A_serWrapSwA.v, NEW for r2: the
   SD / SI twin of A_serWrapA (        ). The K_DEF / K_INF bodies also write dsl.c's serialization window ser_win
   (A_serKeepA.in_ser_winA, inside the DSLC band): ser_bodySwA is ser_bodyA with that 7th window in its hand-back munch,
   ser_wrapSwA is ser_wrapA's statement over it, the library's frame law is LR_FRAMEsw (LR_FRAMEc with ser_win free) and
   the post goes through A_serKeepA.minv_keep_swA / penvA_m_keep_swA (ser_postSwA). ed.2 (                    ):
   ser_bodySwA gives the body one more fact, munch (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_s1 F)) m m2 (outside the
   entry's window the dispatch memory is the call's; the wrapper proves it from the entry's post and the pre-body
   writes): it replaces 11-15's lr_infA at the dispatch memory, gone under design (i). ed.3 (                    ):
   K's epilogue fcsr generalized: the body's calls change fcsr; frm0 kept (ser_bodySwA's K takes any fcb with frm0 fcb;
   the wrapper passes it to ser_rel_fakeA / ser_rel_realA and ser_postSwA). ed.4 (                    , for the slice
   facts of L0's cells in SI / SD): ser_bodySwA gives the body two more facts, both proved in ser_wrapSwA's text: the
   fake disjunct gains Fk mod 64 = 0 (__asan_stack_malloc_1's post: the frame starts 64-aligned, so L0's shadow bytes
   cover exactly its granules), and shw psegs m2 L0 128 (L0's 16 shadow bytes writable: the real frame from the
   invariant's stack shadow (stk_shw at ac_sp F) by ShadowKitA.shw_sub, carried through the entry and the setup by
   wmono; the fake frame from __asan_stack_malloc_1's post over fk_fsize 1). ed.5 (                  (W),       ):
   ser_bodySwA's K takes ANY 12 bytes at L0's shadow at the epilogue, `exists b0 .. b11 : byte, rw_cells psegs mb
   (shadow_of L0) [C1 b0; ..; C1 b11]`, in place of the exact pattern A_serEntA.ser_shpatA: the K_DEF kits munch bytes
   4 .. 8 and give back only 4, 6 and 8, and the epilogue (A_serRelA.ser_rel_realA / ser_rel_fakeA) takes any bytes
   anyway; the proof destructs the exists (real and fake frame) and passes the bytes on. Everything else, statements
   and proof, is A_serWrapA's (its header follows).
   A_serWrapA's header: (design
                               ,                     ). dsl_serialize's frame around a case's body, at the r2 image,
   against the UNCHANGED contract (ArmStmtA's ser_stmtA / ser_postA; ser_gpostA word for word 11-15's). r2's
   dsl_serialize asks __asan_stack_malloc_1 and falls back to the real stack, so the wrapper runs BOTH frames:
   A_serEntA.ser_entryA (HSM1 : FrameOccAnyA.stack_malloc_any6a, both outcomes) -> ser_join_fakeA | ser_join_realA ->
   ser_setupA (L0 = Fk, sp0 = SPF | L0 = SPF - 96, sp0 = L0) -> the body (ser_bodyA, a hypothesis) ->
   A_serRelA.ser_rel_fakeA | ser_rel_realA. ONE wrapper for every kind: the body may write the stack below sp0, its
   shadow, S, the frame's gap, the locals after the record and their shadow (ser_bodyA,                   /       ).
   After the entry (A_vnvA.vnv_entW) every write of the call lies in one window list per frame (fake: the stack below
   ac_s1 F, the body's shadow window, Fk's frame, its 16 shadow bytes, the slot flag, S; real: the stack below ac_s1 F,
   the shadow of [L0 - 8192, SPF), S), composed with Frame.munch_weaken / munch_trans; the post is proved ONCE for both
   frames (ser_postA: 11-15's steps, ArmFrameA.minv_keepA, presFA, S's shadow, shw, ser_frameA).
   r2 Section hypotheses: ACI_BUFH / ACI_RSEG are the placed PenvKeepA's, word for word (                    ). 11-15's
   ACI_BUFH bound was a raw 11-15 image address and its ACI_RSEG bound was
   f__ZN6__asan9Allocator12ReInitializeERKNS_16AllocatorOptionsE + 0x170 (11-15 symbols).
   The div-lia closers are wrapped in `abstract` (a smaller Qed): their auxiliaries are not global names; the lemma's
   Print Assumptions covers them. The 11-15 text's header (       /        ) describes the one-frame original. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA RtCellsA FrameA Callee6a CalleeF6a FrameOccAnyA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ArmFrameA ShadowKitA EntryKitA A_vnvA A_dnoteA A_armexitA PenvKeepA A_serEntA A_serRelA A_serBytesA A_serKeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_serWrapA.   (* the helpers and ser_gpostA (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(* the helper lemmas idwA, wrap_cb24, wrap_shz16, wrap_cb4_c1, wrap_shz0_munch, wrap_shz12, wrap_c1_shz0,
   wrap_outside_in, wrap_sub_fp are A_serWrapA's, imported (     not copied) *)

(** picks the member of a window list given by its two bounds *)
Local Ltac wrap_inW := repeat (first [left; reflexivity | right]).

Section SerWrapSwA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the frame laws minv_keep_swA takes: LR_FRAMEsw (A_serKeepA's, word for word: LR_FRAMEc with ser_win free) *)
  Hypothesis LR_FRAMEsw : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a
        \/ (A_DSLC_LO <= a < A_DSLC_HI /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepA.in_ser_winA a)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  (* r2: ACI_BUFH / ACI_RSEG as the placed PenvKeepA states them (11-15's named that image's bounds) *)
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the runtime: __asan_stack_malloc_1 with both outcomes, the fake frame's release, its flag (class-generic, c = 1) *)
  Hypothesis HSM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccAnyA.stack_malloc_any6a AHEAPa 1.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.

  #[local] Abbreviation MINVC := (MemInvAc librep hp AI glob_shzA).

  (** ArmStmtA's ser_postA / ser_none_postA with [r] and [cs] as parameters: A_serWrapA's ser_gpostA (   ) *)
  #[local] Abbreviation ser_gpostA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serWrapA.ser_gpostA
                                        librep hp AI glob_shzA).

  (** a case's body, from the dispatch to the epilogue, in either frame: what it may assume at the dispatch (the
      invariant at the call's entry, every keepA address unchanged since, the heap with the frame's block, S zero and
      its shadow, the stack below sp0 with an 8192-byte zero shadow), what it may write (the stack below sp0, its
      shadow, S) and what it hands the epilogue (S's cells [cs], a0 = r, s0 / s2 / s10 / s11 as the setup left them,
      the stack and its zero shadow back); SD / SI: it may also write ser_win (the hand-back munch's 7th window) *)
  Definition ser_bodySwA (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (c : vmc) (m : mem) (cs : list cell) (r kind : Z) (a1 a2 s8 s9 : word) (fc : bv 32) : Prop :=
    forall (Q : machine_state -> Prop) (LA LBL : list ablk3) (errv : word) (m2 : mem) (Fk L0 sp0 : Z)
           (LB2 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock)
           (y1 y5 y6 y7 z12 z13 z14 z15 z16 y17 y28 y29 y30 y31 : word) (FRG : bvmap 5 word),
      MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      (forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
         m2 (Mem.wa x) = m (Mem.wa x)) ->
      (* SD / SI: everything outside the entry's window (the stack below SP0, its shadow, the fake region, its shadow) is
         as at the call's entry *)
      munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_s1 F)) m m2 ->
      ((Fk = 0 /\ L0 = ac_s1 F - 256 /\ sp0 = L0 /\ LB2 = LBa F LA LBL)
       \/ (0 < Fk /\ L0 = Fk /\ sp0 = ac_s1 F - 160
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk Fk
                (Fk + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1)
           /\ LB2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 1) Fk
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1) :: LBa F LA LBL
           /\ Fk mod 64 = 0)) ->
      AHEAPa (ac_L F) RNG (psa_m s) LB2 m2 -> mem_inv psegs m2 -> S_cells0A m2 F -> shz0 psegs m2 (S_A F) 20 ->
      stk psegs m2 (ac_lo F) sp0 -> stk_shz0 psegs m2 sp0 8192 ->
      (* the frame's gap and the locals after the record, the locals' shadow as the setup left it *)
      (exists jg2 jl : list byte, rw_cells psegs m2 (ac_s1 F - 152) [CB 40 jg2] /\ rw_cells psegs m2 (L0 + 24) [CB 72 jl]) ->
      rw_cells psegs m2 (shadow_of L0) A_serEntA.ser_shpatA ->
      (* SD / SI: the locals region's 16 shadow bytes writable (the window checks of the K bodies' calls) *)
      shw psegs m2 L0 128 ->
      (forall (mb : mem) (b1 b2 b5 b6 b7 b9 b11 b12 b13 b14 b15 b16 b17 b19 b20 b21 b22 b23 b24 b25 b28 b29 b30 b31 : word)
              (FRb : bvmap 5 word) (fcb : bv 32),
         frm0 fcb ->
         munch [(ac_lo F, sp0); (shadow_of (sp0 - 8192), shadow_of sp0); (S_A F, S_A F + 20);
                (ac_s1 F - 152, ac_s1 F - 112); (L0 + 24, L0 + 96); (shadow_of L0, shadow_of L0 + 12);
                (AddrA.d_ser_win, AddrA.d_ser_win + AddrA.dz_ser_win)] m2 mb ->
         wmono psegs m2 mb -> mem_inv psegs mb -> rw_cells psegs mb (S_A F) cs -> stk psegs mb (ac_lo F) sp0 ->
         (stk_shz0 psegs m2 sp0 8192 -> stk_shz0 psegs mb sp0 8192) ->
         (exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : byte,
            rw_cells psegs mb (shadow_of L0)
              [C1 b0; C1 b1; C1 b2; C1 b3; C1 b4; C1 b5; C1 b6; C1 b7; C1 b8; C1 b9; C1 b10; C1 b11]) ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
           (MS (mkR b1 b2 (wz (ac_gp F)) (wz RATP_A) b5 b6 b7 (wz (ac_s1 F)) b9 (wz r) b11 b12 b13 b14 b15 b16 b17
                    (wz Fk) b19 b20 b21 b22 b23 b24 b25 (wz (shadow_of L0)) (wz L0) b28 b29 b30 b31)
               FRb (wz A_serRelA.A_SER_REL) fcb None mb (seg_rom psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
        (MS (mkR y1 (wz sp0) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 (wz (ac_s1 F)) (wz (ac_s1 F - 160))
                 (wz (kind + -1)) (wz 2) z12 z13 z14 z15 z16 y17
                 (wz Fk) (wz (S_A F)) a1 (wz kind) a2 (wz SHB) s8 s9 (wz (shadow_of L0)) (wz L0) y28 y29 y30 y31)
            FRG (wz A_serEntA.A_SER_DISP) fc None m2 (seg_rom psegs)).

  (** the post from what either frame gives at the return (11-15's last steps): the stack still mapped, its shadow still
      writable, the runtime facts (A_serKeepA.penvA_m_keep_swA), MemInvA by A_serKeepA.minv_keep_swA, presFA, S's
      shadow, ser_frameA; every keepA address outside ser_win kept *)
  Lemma ser_postSwA : forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (c : vmc) (m m3 : mem) (cs : list cell) (r : Z) (LA LBL : list ablk3) (errv : word)
      (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> frm0 fc -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    shw psegs m (S_A F) 20 -> wmono psegs m m3 ->
    (forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepA.in_ser_winA x ->
       m3 (Mem.wa x) = m (Mem.wa x)) ->
    (forall B x, In B (LBa F LA LBL) -> 0 <= x < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr B <= x
       < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr B + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size B ->
       m3 (Mem.wa x) = m (Mem.wa x)) ->
    (forall cl A k a',
       In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) A k)
          (LBa F LA LBL) -> A <= a' < A + k ->
       m3 (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))) ->
    (forall a', ac_sp F <= a' < 2^47 -> m3 (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))) ->
    (forall a, ac_s1 F <= a < ac_sp F -> ~ (S_A F <= a < S_A F + 20) -> m3 (Mem.wa a) = m (Mem.wa a)) ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m3 -> mem_inv psegs m3 ->
    stk_shz0 psegs m3 (ac_sp F) 131072 -> rw_cells psegs m3 (S_A F) cs -> shz0 psegs m3 (S_A F) 20 ->
    ser_gpostA F RNG m cs r d s ra (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      (MS (mkR ra (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (ret_pc ra) fc None m3 (seg_rom psegs)).
  Proof.
    intros F RNG d s c m m3 cs r LA LBL errv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
           t3 t4 t5 t6 FR fc AOK FRM MO SWS WM13 KEEP3 BLK3 FKS3 SHS3 FRM3 HA3 MI3 SZ3 SC3 SZS3.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF3 & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in *.
    (* ---- the stack [ac_lo, ac_sp) is still mapped and readable: above the image the view is the memory ---- *)
    assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)).
    { destruct STK as (S0 & S1' & S2). split; [exact S0|]. split; [exact S1'|]. intros a Ha.
      destruct (S2 a Ha) as (Wa & _).
      assert (W3 : wview psegs m3 (Mem.wa a) <> None) by (apply WM13; exact Wa).
      split; [exact W3|].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.ref_wview_overlay in W3
        by (rewrite Mem.wa_unsigned by lia; lia).
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
      destruct (m3 (Mem.wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    assert (SW3 : stk_shw psegs m3 (ac_sp F) 131072).
    { unfold stk_shw, ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact SW0| exact WM13]. }
    (* ---- the runtime facts the printf sites read ---- *)
    assert (PEN3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m3).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepA.penvA_m_keep_swA AI ACI_SSP ACI_BUFH ACI_RSEG m m3);
        [| | exact HP| exact HA3| exact (proj1 PEN)].
      - intros a (iv & IN & Hr) NW.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
        split; [| exact (WM13 (Mem.wa a))].
        apply KEEP3; [lia| left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; lia| exact NW].
      - intros a (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
        split; [| exact (WM13 (Mem.wa (shadow_of a)))].
        apply KEEP3.
        + rewrite shadow_of_div. unfold SHB. clear - HI HL Hr. Z.div_mod_to_equations. lia.
        + right; right; right; right. exists a.
          split; [left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; lia| reflexivity].
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepA.in_ser_winA.
          rewrite shadow_of_div. unfold SHB. clear - HI HL Hr. Z.div_mod_to_equations. lia. }
    (* ---- the post ---- *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serWrapA.ser_gpostA.
    do 17 eexists. split; [reflexivity|].
    split; [exact FRM|].
    split.
    { exists c. apply MemInvAc_iff. exists LA, LBL, errv.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepA.minv_keep_swA with (F := F) (F2 := F) (m1 := m3);
        try eassumption.
      all: first [ exact (actx_okA_site F AOK) | lia
                 | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.fk_onlyA; repeat split; reflexivity)
                 | intros x Hx K NW; split; [exact (KEEP3 x Hx K NW)| exact (WM13 (Mem.wa x))] ]. }
    split; [exact SC3|].
    split.
    { (* presFA: every client address of the arm is kept *)
      intros a Ha C. unfold aclientA in C.
      destruct C as [[C NW]|[(b & Hb & C)|[(b & Hb & C & _)|[(C & NAL)|(a' & [C|(b & Hb & C)] & _ & ->)]]]].
      - split; [| exact (WM13 (Mem.wa a))].
        apply KEEP3; [exact Ha| right; left; exact C| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepA.in_ser_winA; lia].
      - split; [| exact (WM13 (Mem.wa a))].
        apply (BLK3 (to_ablock b) a); [apply In_LBa_l; apply in_or_app; left; exact Hb| exact Ha|].
        destruct b as [[p A] k]. exact C.
      - split; [| exact (WM13 (Mem.wa a))]. exact (BLK3 b a (In_LBa_fk F LA LBL b Hb) Ha C).
      - destruct C as (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        split; [| exact (WM13 (Mem.wa a))].
        apply KEEP3; [exact Ha| left; lia|].
        (* ser_win lies in the DSLC band, which alib_w names *)
        unfold alib_w, A_DSLC_LO, A_DSLC_HI in NAL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepA.in_ser_winA.
        clear - NAL. lia.
      - split; [exact (SHS3 a' C)| exact (WM13 (Mem.wa (shadow_of a')))].
      - pose proof (In_LBa_fk F LA LBL b Hb) as HbL.
        destruct b as [[p|cl] A k].
        + cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in C.
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP
                      HbL HA3 HbL C) as [E W].
          split; [exact E| intros _; exact W].
        + cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in C.
          split; [exact (FKS3 cl A k a' HbL C)| exact (WM13 (Mem.wa (shadow_of a')))]. }
    split; [exact SZS3|].
    split.
    { unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact SWS| exact WM13]. }
    { unfold ser_frameA. intros a Ha NS. split; [| exact (WM13 (Mem.wa a))]. exact (FRM3 a Ha NS). }
  Qed.

  Lemma ser_wrapSwA : forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (c : vmc) (cs : list cell) (r kind : Z)
      (ra t0 t1 t2 s0 s1 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    actx_okA F -> fpA F RNG -> MINVC F RNG d s m c -> S_cells0A m F ->
    ac_sp F = ac_s1 F + A_TRF_SIZE -> S_A F + 20 <= ac_ab F -> shz0 psegs m (S_A F) 20 -> shw psegs m (S_A F) 20 ->
    0 <= kind < 2^63 -> frm0 fc -> cells_size cs = 20%nat ->
    ser_bodySwA F RNG d s c m cs r kind a1 a2 s8 s9 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG
      (ser_gpostA F RNG m cs r d s ra (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MS (mkR ra (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz kind) a1 a2 (wz (S_A F)) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrA.f_dsl_serialize) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG d s c cs r kind ra t0 t1 t2 s0 s1 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc m AOK FP MO SC0 S1E SAB SZS SWS KB FRM CSZ BODY.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF3 & U2 & U1 & VR & VIM & VAB).
    pose proof FP as (RSTK & RSTKS & RIMG & RIMGS & RFK & RVV & RVS & RFR & RFRS).
    pose proof RT as (SHB0 & UAR0 & UGOT & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in *.
    pose proof S1E as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (SEQ : S_A F = ac_s1 F + 568) by (unfold S_A, A_S_OFF; reflexivity).
    (* the call's stack is the part below target_run's frame, [ac_lo, ac_s1), and its zero shadow the (131072 - 704) bytes
       below ac_s1 F (the invariant's window is the 131072 bytes below ac_sp F = ac_s1 F + 704) *)
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as [STL STH].
    assert (SZL : stk_shz0 psegs m (ac_s1 F) (131072 - 704)).
    { unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [| | | | | exact SZS0]; lia. }
    assert (S47 : S_A F + 20 <= 2^47) by lia.
    assert (LKB : EntryKitA.lb_ablk (LBa F LA LBL))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.lb_ablk_LBa; [exact HP| exact FKA]).
    (* ==== the entry: dsl_serialize's frame and __asan_stack_malloc_1's answer (A_serEntA.ser_entryA) ==== *)
    set (POST := ser_gpostA F RNG m cs r d s ra (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A)
                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
    unfold A_serEntA.A_SER in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (A_serEntA.ser_entryA AI HSM1 (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG POST ms))
        with (SP0 := ac_s1 F) (SPF := ac_s1 F - 160) (lo := ac_lo F) (W := (131072 - 704));
        try eassumption; try lia;
        try (change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *; eassumption).
      intros m1 Fk jg y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
             MU1 GR1 FK1 MI1 ST1 SHB1 UAR1 UG1 SZ1 OUT FR0 FRG FRS.
      cbv beta.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
        as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in AF1.
      (* the frame's gap: 40 bytes for the body (SPF + 8 .. SPF + 48), then the setup's slot SPF + 48 *)
      pose proof (rw_cells_split_CB psegs m1 (ac_s1 F + -152) [] 48 jg [] [40; 8]%nat FRG eq_refl) as FRG2.
      cbn [app mk_CB_cells] in FRG2.
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m1 (ac_s1 F + -152)
                           [CB 40 (firstn 40 jg)] [CB 8 (firstn 8 (skipn 40 jg))]) FRG2) as [FRGa FRGb].
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRGb.
      replace (ac_s1 F + -152 + 40) with (ac_s1 F - 160 + 48) in FRGb by lia.
      replace (ac_s1 F + -152) with (ac_s1 F - 152) in FRGa by lia.
      (* ---- the entry's keeps, for both frames ---- *)
      assert (WAX : forall x, 0 <= x < 2^64 -> bv_unsigned (Mem.wa x) = x) by (intros x Hx; apply Mem.wa_unsigned; lia).
      (* V's frame, in target_run's fake frame *)
      destruct VFK as (cf & INF & VSZ).
      assert (FSZ : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
        by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
      pose proof (In_LBa_fk F LA LBL _ INF) as INFL.
      pose proof (LKB _ INFL) as ABV.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in ABV.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABV.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FAKE.
      (* the disjunctive layout facts stay wrapped (lia case-splits on every disjunction in sight) *)
      apply idwA in FAKE. apply idwA in ABV.
      (* a live block of the callers is kept by the entry (fk_keep) *)
      assert (BLK1 : forall B x, In B (LBa F LA LBL) -> 0 <= x < 2^64 ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr B <= x
                < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr B + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size B ->
                m1 (Mem.wa x) = m (Mem.wa x)).
      { intros B x HB Hx Hin. apply FK1; [exact Hx|]. left. exists B. split; [exact HB| exact Hin]. }
      (* the entry keeps every keepA address (11-15's, word for word) *)
      assert (KEEP1 : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                m1 (Mem.wa x) = m (Mem.wa x)).
      { intros x Hx K. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA in K.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in K.
        pose proof FAKE as FAKE'. unfold id in FAKE'.
        destruct K as [K|[K|[(b & Hb & K)|[K|(a' & Ka & ->)]]]].
        - apply MU1. rewrite WAX by exact Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
          rewrite !shadow_of_div.
          abstract (clear - Hx K FAKE' ALO LOS ESPn A32 AL AH SPAB AB47; unfold SHB in *;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *;
            repeat split; try exact I; Z.div_mod_to_equations; lia).
        - apply MU1. rewrite WAX by exact Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
          rewrite !shadow_of_div.
          abstract (clear - Hx K FAKE' ALO LOS ESPn A32 AL AH SPAB AB47; unfold SHB in *;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *;
            repeat split; try exact I; Z.div_mod_to_equations; lia).
        - apply (BLK1 (to_ablock b) x); [apply In_LBa_l; exact Hb| exact Hx|].
          destruct b as [[p A] k]. exact K.
        - apply (BLK1 _ x INFL Hx).
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]. lia.
        - destruct Ka as [Ka|Ka].
          + apply MU1. rewrite WAX by exact Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW.
            cbn [outside]. rewrite !shadow_of_div.
            abstract (clear - Hx Ka FAKE' ALO LOS ESPn A32 AL AH SPAB AB47; unfold SHB in *;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *;
              repeat split; try exact I; Z.div_mod_to_equations; lia).
          + apply FK1; [exact Hx|]. right. exists a'. split; [| reflexivity].
            exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf).
            split; [exact INFL| lia]. }
      assert (NS3 : nshz (S_A F) 20 = 3%nat).
      { unfold nshz. replace (Z.shiftr (S_A F + 20 - 1) 3 - Z.shiftr (S_A F) 3 + 1) with 3; [reflexivity|].
        rewrite SEQ, !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - ESPn A32. abstract (Z.div_mod_to_equations; lia). }
      destruct OUT as [(FK0 & HA1) | (FKP & F64 & ABK & FIN1 & FIN2 & HA1 & SZF & SWF & (j0 & j1 & j2 & jk & FRC))].
      { (* ==== REAL: __asan_stack_malloc_1 returned 0: the locals on the stack at L0 = SPF - 96 = ac_s1 F - 256 ==== *)
        subst Fk.
        (* the layout, as linear facts over the shadow addresses *)
        assert (LRF : shadow_of (ac_lo F) <= shadow_of (ac_s1 F - (131072 - 704))
                     /\ shadow_of (ac_s1 F - (131072 - 704)) + 15240 = shadow_of (ac_s1 F - 256 - 8192)
                     /\ shadow_of (ac_s1 F - 256 - 8192) + 1024 = shadow_of (ac_s1 F - 256)
                     /\ shadow_of (ac_s1 F - 256) + 12 = shadow_of (ac_s1 F - 160)
                     /\ shadow_of (ac_s1 F - 160) + 20 = shadow_of (ac_s1 F)
                     /\ shadow_of (ac_s1 F) + 88 <= 17594333495296
                     /\ 17594333495296 + 4096 <= ac_lo F
                     /\ 2147450880 <= shadow_of (ac_lo F)
                     /\ shadow_of (S_A F) = shadow_of (ac_s1 F) + 71).
        { rewrite SEQ. repeat rewrite shadow_of_div. clear - ALO LOS ESPn A32 AL AH SPAB AB47.
          unfold SHB. abstract (Z.div_mod_to_equations; lia). }
        destruct LRF as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
        assert (RM : (ac_s1 F - 256) mod 32 = 0 /\ (ac_s1 F - 160) mod 32 = 0 /\ (ac_s1 F - 256) mod 8 = 0
                     /\ (ac_s1 F - 256 - 8192) mod 8 = 0 /\ (ac_s1 F - 160) mod 8 = 0 /\ (ac_s1 F) mod 8 = 0
                     /\ (ac_s1 F - (131072 - 704)) mod 8 = 0).
        { clear - ESPn A32. abstract (Z.div_mod_to_equations; lia). }
        destruct RM as (R10 & R11 & R12 & R13 & R14 & R15 & R16).
        pose proof (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9
                      (conj ALO (conj LOS (conj ESPn (conj SPAB (conj AB47 SEQ)))))))))))))) as LRL.
        (* ==== the join: the       store [SPF - 4096], s2 = 0, sp = s11 = SPF - 96 ==== *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
        { eapply (A_serEntA.ser_join_realA (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG POST ms)
                    RNG m1 (ac_lo F) (ac_s1 F - 160)).
          - clear - LRL. lia.
          - clear - LRL. lia.
          - exact R11.
          - clear - LRL. lia.
          - exact ST1.
          - exact MI1.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - LRL; lia| clear - LRL STOP; lia].
          - intros mj z10 MUj WMj MIj STj PRj. cbv beta.
            replace (ac_s1 F - 160 - 96) with (ac_s1 F - 256) by ring.
            (* the stack below SPF: the locals [L0 + 24, SPF) and the record [L0, L0 + 24) carved *)
            destruct (stk_carve psegs mj (ac_lo F) (ac_s1 F - 160) 72 STj ltac:(cbn; clear - LRL; lia)) as [STk [jl LOCj]].
            change (Z.of_nat 72) with 72 in STk, LOCj.
            replace (ac_s1 F - 160 - 72) with (ac_s1 F - 256 + 24) in STk, LOCj by ring.
            destruct (stk_carve psegs mj (ac_lo F) (ac_s1 F - 256 + 24) 24 STk ltac:(cbn; clear - LRL; lia)) as [STl [jr RECj]].
            change (Z.of_nat 24) with 24 in STl, RECj.
            replace (ac_s1 F - 256 + 24 - 24) with (ac_s1 F - 256) in STl, RECj by ring.
            (* the frame's slot SPF + 48, the       apart *)
            assert (SLj : rw_cells psegs mj (ac_s1 F - 160 + 48) [CB 8 (firstn 8 (skipn 40 jg))]).
            { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact FRGb| exact MUj|].
              intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
              cbn [outside]. clear - Hx LRL. repeat split; try exact I; lia. }
            (* the locals' 12 shadow bytes: zero (the entry's) and writable (the invariant's) *)
            assert (SHZj : shz0 psegs mj (ac_s1 F - 256) (8 * 12)).
            { unfold stk_shz0 in SZ1.
              eapply (wrap_shz0_munch _ m1 mj (ac_s1 F - 256) 12); [clear - LRL; lia| exact R12| clear - LRL; lia| | exact MUj|].
              - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_s1 F - (131072 - 704)) (131072 - 704));
                  [clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|exact SZ1].
              - intros y Hy. cbn [outside]. clear - Hy LRL. repeat split; try exact I; lia. }
            assert (SHWj : shw psegs mj (ac_s1 F - 256) 96).
            { unfold stk_shw in SW0.
              assert (SWa : shw psegs m (ac_s1 F - 256) 96).
              { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shw_sub psegs m (ac_sp F - 131072) 131072);
                  [clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|exact SW0]. }
              unfold ShadowWrA.shw in SWa |- *. eapply Frame.wr_at_transport; [exact SWa|].
              exact (wmono_trans psegs m m1 mj (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs m m1 GR1) WMj). }
            pose proof (wrap_shz12 mj (ac_s1 F - 256) ltac:(clear - LRL; lia) R12 SHZj SHWj) as SH12j.
            (* the footprint pieces the setup stores into *)
            assert (RL24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_s1 F - 256) 24)
              by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - LRL; lia| clear - LRL STOP; lia]).
            assert (SAT : shadow_of (ac_s1 F) <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F))).
            { repeat rewrite shadow_of_div. clear - STOP ESPn. abstract (Z.div_mod_to_equations; lia). }
            assert (RLS12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (ac_s1 F - 256)) 12)
              by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTKS| clear - LRL; lia| clear - LRL SAT; lia]).
            assert (RSL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_s1 F - 160 + 48) 8)
              by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - LRL; lia| clear - LRL STOP; lia]).
            (* ==== the setup: [SPF + 48] := L0, L0's record and shadow pattern, a0 := kind - 1, a1 := 2 ==== *)
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
            { eapply (A_serEntA.ser_setupA (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG POST ms)
                        RNG mj (ac_s1 F) (ac_s1 F - 160) (ac_s1 F - 256) 0 kind (ac_s1 F - 256)).
              - clear - LRL. lia.
              - exact R10.
              - right. reflexivity.
              - clear - LRL. lia.
              - exact R11.
              - clear - LRL. lia.
              - clear - LRL. lia.
              - left. clear - LRL. lia.
              - exact RECj.
              - exact SLj.
              - exact SH12j.
              - exact MIj.
              - exact RIMG.
              - exact RL24.
              - exact RLS12.
              - exact RSL.
              - intros m2 z12 z13 z14 z15 z16 MU2 WM2 MI2 FRC2 SHP2 SLC2. cbv beta.
                (* the heap across the       and the setup *)
                assert (HAj : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) mj).
                { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG _ _ m1 mj _ HA1 MUj WMj _).
                  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
                  repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                  left. left. split; clear - LRL; lia. }
                assert (HA2r : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m2).
                { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG _ _ mj m2 _ HAj MU2 WM2 _).
                  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
                  repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                  - left. left. split; clear - LRL; lia.
                  - left. left. split; clear - LRL; lia.
                  - right. right. left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. repeat rewrite shadow_of_div.
                    unfold SHB. clear - A32 ESPn ALO LOS SPAB AB47 AL. abstract (Z.div_mod_to_equations; lia). }
                (* ---- every keepA address: outside the stack below ac_s1 F, its shadow and S ---- *)
                assert (WINFr : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                          outside [(ac_lo F, ac_s1 F); (shadow_of (ac_lo F), shadow_of (ac_s1 F)); (S_A F, S_A F + 20)] x).
                { intros x Hx K. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA in K.
                  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in K.
                  cbn [outside]. rewrite !shadow_of_div.
                  destruct K as [K|[K|[(b & Hb & K)|[K|(a' & Ka & ->)]]]].
                  - clear - Hx K ALO LOS ESPn A32 AL AH SPAB AB47 SEQ.
                    unfold SHB in *; abstract (repeat split; try exact I; Z.div_mod_to_equations; lia).
                  - clear - Hx K ALO LOS ESPn A32 AL AH SPAB AB47 SEQ.
                    unfold SHB in *; abstract (repeat split; try exact I; Z.div_mod_to_equations; lia).
                  - assert (HB : In (to_ablock b) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
                    pose proof (LKB _ HB) as AB.
                    destruct b as [[p A] k]. unfold ab3_addr, ab3_size in K. cbn [fst snd] in K.
                    cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in AB.
                    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB.
                    clear - Hx K AB ALO LOS ESPn A32 AL AH SPAB AB47 SEQ.
                    unfold SHB in *; abstract (repeat split; try exact I; Z.div_mod_to_equations; lia).
                  - pose proof ABV as ABV'. unfold id in ABV'.
                    clear - Hx K ABV' FSZ ALO LOS ESPn A32 AL AH SPAB AB47 SEQ.
                    unfold SHB in *; abstract (repeat split; try exact I; Z.div_mod_to_equations; lia).
                  - rewrite !shadow_of_div. destruct Ka as [Ka|Ka].
                    + clear - Hx Ka ALO LOS ESPn A32 AL AH SPAB AB47 SEQ.
                      unfold SHB in *; abstract (repeat split; try exact I; Z.div_mod_to_equations; lia).
                    + pose proof ABV as ABV'. unfold id in ABV'.
                      clear - Hx Ka ABV' FSZ ALO LOS ESPn A32 AL AH SPAB AB47 SEQ.
                      unfold SHB in *; abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
                assert (KEEP2r : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                          m2 (Mem.wa x) = m (Mem.wa x)).
                { intros x Hx K. pose proof (WINFr x Hx K) as O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & _).
                  rewrite (MU2 (Mem.wa x)) by (rewrite WAX by exact Hx; cbn [outside]; clear - O1 O2 O3 LRL;
                                               repeat split; try exact I; lia).
                  rewrite (MUj (Mem.wa x)) by (rewrite WAX by exact Hx; cbn [outside]; clear - O1 LRL;
                                               repeat split; try exact I; lia).
                  exact (KEEP1 x Hx K). }
                (* ---- S and its shadow at the dispatch ---- *)
                assert (KS2r : forall x, S_A F <= x < S_A F + 20 -> m2 (Mem.wa x) = m (Mem.wa x)).
                { intros x Hx. assert (Hx64 : 0 <= x < 2^64) by (clear - Hx LRL; lia).
                  rewrite (MU2 (Mem.wa x)) by (rewrite WAX by exact Hx64; cbn [outside]; clear - Hx LRL; repeat split; try exact I; lia).
                  rewrite (MUj (Mem.wa x)) by (rewrite WAX by exact Hx64; cbn [outside]; clear - Hx LRL; repeat split; try exact I; lia).
                  pose proof FAKE as FAKE'. unfold id in FAKE'.
                  apply MU1. rewrite WAX by exact Hx64. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
                  repeat rewrite shadow_of_div. clear - Hx FAKE' ALO LOS ESPn A32 AL AH SPAB AB47 SEQ.
                  unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
                  abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
                assert (SC2r : S_cells0A m2 F).
                { unfold S_cells0A in *. eapply A_armexitA.rw_cells_agreeA; [exact SC0|].
                  intros a Ha. apply KS2r. cbn in Ha. lia. }
                assert (SZS2r : shz0 psegs m2 (S_A F) 20).
                { pose proof FAKE as FAKE'. unfold id in FAKE'. unfold shz0, u8ro in SZS |- *. rewrite NS3 in SZS |- *.
                  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                    [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                       [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZS| exact MU1|]
                       | exact MUj|]
                    | exact MU2|].
                  - intros j Hj. cbn [length repeat] in Hj.
                    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW,
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ.
                    cbn [outside]. rewrite SEQ. repeat rewrite shadow_of_div.
                    clear - Hj FAKE' ALO LOS ESPn A32 AL AH SPAB AB47.
                    unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
                    abstract (repeat split; try exact I; Z.div_mod_to_equations; lia).
                  - intros j Hj. cbn [length repeat] in Hj. cbn [outside]. clear - Hj LRL. repeat split; try exact I; lia.
                  - intros j Hj. cbn [length repeat] in Hj. cbn [outside]. clear - Hj LRL. repeat split; try exact I; lia. }
                (* ---- the stack below L0 at the dispatch, its 8192-byte zero shadow, the gap and the locals ---- *)
                assert (ST2r : stk psegs m2 (ac_lo F) (ac_s1 F - 256)).
                { eapply (stk_transport psegs _ mj m2 (ac_lo F) (ac_s1 F - 256) STl MU2 WM2).
                  intros x Hx. left. cbn [outside]. clear - Hx LRL. repeat split; try exact I; lia. }
                assert (SZ2r : stk_shz0 psegs m2 (ac_s1 F - 256) 8192).
                { unfold stk_shz0 in SZ1 |- *.
                  assert (Z0 : shz0 psegs m1 (ac_s1 F - 256 - 8192) (8 * 1024)).
                  { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_s1 F - (131072 - 704)) (131072 - 704));
                      [clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|exact SZ1]. }
                  assert (Z2 : shz0 psegs m2 (ac_s1 F - 256 - 8192) (8 * 1024)).
                  { eapply (wrap_shz0_munch _ mj m2 (ac_s1 F - 256 - 8192) 1024); [clear - LRL; lia| exact R13| clear - LRL; lia| | exact MU2|].
                    - eapply (wrap_shz0_munch _ m1 mj (ac_s1 F - 256 - 8192) 1024); [clear - LRL; lia| exact R13| clear - LRL; lia| exact Z0| exact MUj|].
                      intros y Hy. cbn [outside]. clear - Hy LRL. repeat split; try exact I; lia.
                    - intros y Hy. cbn [outside]. clear - Hy LRL. repeat split; try exact I; lia. }
                  exact Z2. }
                assert (GAP2r : rw_cells psegs m2 (ac_s1 F - 152) [CB 40 (firstn 40 jg)]).
                { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch;
                    [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact FRGa| exact MUj|]| exact MU2|].
                  all: intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; cbn [outside];
                    clear - Hx LRL; repeat split; try exact I; lia. }
                assert (LOC2r : rw_cells psegs m2 (ac_s1 F - 256 + 24) [CB 72 jl]).
                { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact LOCj| exact MU2|].
                  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. cbn [outside].
                  clear - Hx LRL. repeat split; try exact I; lia. }
                (* ==== the case's body, to the epilogue ==== *)
                eapply (BODY POST LA LBL errv m2 0 (ac_s1 F - 256) (ac_s1 F - 256) (LBa F LA LBL)).
                + exact MO0.
                + exact KEEP2r.
                + (* outside the entry's window, m2 is m: the       and the setup write the stack and its shadow *)
                  apply (munch_trans _ m m1 m2); [exact MU1| apply (munch_trans _ m1 mj m2)].
                  * eapply munch_weaken; [apply wrap_sub_fp| exact MUj].
                    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW.
                    repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                    exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                  * eapply munch_weaken; [apply wrap_sub_fp| exact MU2].
                    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW.
                    repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                    ** exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                    ** exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                    ** exists (shadow_of (ac_lo F)), (shadow_of (ac_s1 F)). split; [wrap_inW| clear - LRL; lia].
                + left. repeat split.
                + exact HA2r.
                + exact MI2.
                + exact SC2r.
                + exact SZS2r.
                + exact ST2r.
                + exact SZ2r.
                + exists (firstn 40 jg), jl. split; [exact GAP2r| exact LOC2r].
                + exact SHP2.
                + (* the locals region's shadow: the invariant's stack shadow, still writable *)
                  assert (SWa : shw psegs m (ac_s1 F - 256) 128).
                  { unfold stk_shw in SW0.
                    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shw_sub psegs m (ac_sp F - 131072) 131072);
                      [clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|exact SW0]. }
                  unfold ShadowWrA.shw in SWa |- *. eapply Frame.wr_at_transport; [exact SWa|].
                  exact (wmono_trans psegs m m1 m2
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs m m1 GR1)
                           (wmono_trans psegs m1 mj m2 WMj WM2)).
                + intros mb b1 b2 b5 b6 b7 b9 b11 b12 b13 b14 b15 b16 b17 b19 b20 b21 b22 b23 b24 b25 b28 b29 b30 b31 FRb fcb FCB
                         MUb WMb MIb SCb STb SZb SHb.
                  (* the epilogue's cells at mb: the body's windows miss them *)
                  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (ac_s1 F - 256)
                                       [C8 (wz 1102416563)] [C8 (wz AddrA.a_dsl_serialize_3); C8 (wz A_serEntA.A_SER)]) FRC2)
                    as [HDR2 _].
                  assert (HDRb : rw_cells psegs mb (ac_s1 F - 256) [C8 (wz 1102416563)]).
                  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact HDR2| exact MUb|].
                    intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. cbn [outside].
                    clear - Hx LRL. repeat split; try exact I; lia. }
                  destruct SHb as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & SH12b).
                  assert (FRSb : rw_cells psegs mb (ac_s1 F + -104) (A_serEntA.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
                  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch;
                      [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch;
                         [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact FRS| exact MUj|]
                         | exact MU2|]
                      | exact MUb|].
                    all: intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ A_serEntA.ser_saves] in Hx;
                      cbn [outside]; clear - Hx LRL; repeat split; try exact I; lia. }
                  (* the heap at mb: the body's six windows are client ranges *)
                  assert (HAb : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) mb).
                  { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG _ _ m2 mb _ HA2r MUb WMb _).
                    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
                    repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                    - left. left. split; clear - LRL; lia.
                    - right. right. left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. repeat rewrite shadow_of_div.
                      unfold SHB. clear - A32 ESPn ALO LOS SPAB AB47 AL. abstract (Z.div_mod_to_equations; lia).
                    - left. left. split; clear - LRL; lia.
                    - left. left. split; clear - LRL; lia.
                    - left. left. split; clear - LRL; lia.
                    - right. right. left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. repeat rewrite shadow_of_div.
                      unfold SHB. clear - A32 ESPn ALO LOS SPAB AB47 AL. abstract (Z.div_mod_to_equations; lia).
                    - (* ser_win: a client image range (ACI_DSLC) *)
                      left. right. left. destruct ACI_DSLC as (iv & IN & IL & IH). exists iv. split; [exact IN|].
                      unfold A_DSLC_LO, A_DSLC_HI in IL, IH. lia. }
                  (* ==== the epilogue: the locals' shadow back to zero, the saves back (A_serRelA.ser_rel_realA) ==== *)
                  eapply (A_serRelA.ser_rel_realA AI POST RNG (ac_L F) (psa_m s) (LBa F LA LBL) mb (ac_s1 F) (ac_s1 F - 256)).
                  * clear - LRL. lia.
                  * exact R10.
                  * clear - LRL. lia.
                  * clear - LRL. lia.
                  * exact HAb.
                  * exact HDRb.
                  * exact SH12b.
                  * exact FRSb.
                  * exact MIb.
                  * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RL24| clear - LRL; lia| clear - LRL; lia].
                  * exact RLS12.
                  * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - LRL; lia| clear - LRL STOP; lia].
                  * intros m3 a1' MU3 GR3 MI3 HA3 SHZ3.
                    (* ---- the call's writes after its entry, in one list: the stack below ac_s1 F, the locals' and the body's
                       shadow, S ---- *)
                    assert (MU13 : munch [(ac_lo F, ac_s1 F); (shadow_of (ac_s1 F - 256 - 8192), shadow_of (ac_s1 F - 256) + 12);
                                          (S_A F, S_A F + 20); (AddrA.d_ser_win, AddrA.d_ser_win + AddrA.dz_ser_win)] m1 m3).
                    { apply (munch_trans _ m1 mb m3); [apply (munch_trans _ m1 m2 mb); [apply (munch_trans _ m1 mj m2)|]|].
                      - eapply munch_weaken; [apply wrap_sub_fp| exact MUj].
                        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                        exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                      - eapply munch_weaken; [apply wrap_sub_fp| exact MU2].
                        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                        + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                        + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                        + exists (shadow_of (ac_s1 F - 256 - 8192)), (shadow_of (ac_s1 F - 256) + 12).
                          split; [wrap_inW| clear - LRL; lia].
                      - eapply munch_weaken; [apply wrap_sub_fp| exact MUb].
                        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                        + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                        + exists (shadow_of (ac_s1 F - 256 - 8192)), (shadow_of (ac_s1 F - 256) + 12).
                          split; [wrap_inW| clear - LRL; lia].
                        + exists (S_A F), (S_A F + 20). split; [wrap_inW| clear - LRL; lia].
                        + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                        + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                        + exists (shadow_of (ac_s1 F - 256 - 8192)), (shadow_of (ac_s1 F - 256) + 12).
                          split; [wrap_inW| clear - LRL; lia].
                        + exists AddrA.d_ser_win, (AddrA.d_ser_win + AddrA.dz_ser_win). split; [wrap_inW| lia].
                      - eapply munch_weaken; [apply wrap_sub_fp| exact MU3].
                        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                        + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LRL; lia].
                        + exists (shadow_of (ac_s1 F - 256 - 8192)), (shadow_of (ac_s1 F - 256) + 12).
                          split; [wrap_inW| clear - LRL; lia]. }
                    pose proof (wmono_trans psegs m m1 m3
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs m m1 GR1)
                                  (wmono_trans psegs m1 mj m3 WMj (wmono_trans psegs mj m2 m3 WM2 (wmono_trans psegs m2 mb m3 WMb
                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs mb m3 GR3))))) as WM13.
                    (* ---- what the call kept ---- *)
                    assert (KEEP3 : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepA.in_ser_winA x ->
                              m3 (Mem.wa x) = m (Mem.wa x)).
                    { intros x Hx K NW. pose proof (WINFr x Hx K) as O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & _).
                      rewrite (MU13 (Mem.wa x)) by (rewrite WAX by exact Hx; cbn [outside];
                        repeat split; first [exact O1| exact O3| exact I| exact NW| clear - O2 LRL; lia]).
                      exact (KEEP1 x Hx K). }
                    assert (BLK3 : forall B x, In B (LBa F LA LBL) -> 0 <= x < 2^64 ->
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr B <= x
                              < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr B
                                + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size B ->
                              m3 (Mem.wa x) = m (Mem.wa x)).
                    { intros B x HB Hx Hin. pose proof (LKB B HB) as AB.
                      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB.
                      rewrite (MU13 (Mem.wa x)) by (rewrite WAX by exact Hx; cbn [outside]; clear - Hin AB LRL;
                                                     repeat split; try exact I; lia).
                      exact (BLK1 B x HB Hx Hin). }
                    assert (FKS3 : forall cl A k a',
                              In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) A k) (LBa F LA LBL) ->
                              A <= a' < A + k -> m3 (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
                    { intros cl A k a' HB Ha'. pose proof (LKB _ HB) as AB.
                      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in AB.
                      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB.
                      assert (SA : shadow_of a' + 512 <= shadow_of (ac_lo F) /\ 2147450880 <= shadow_of a').
                      { repeat rewrite shadow_of_div. clear - Ha' AB ALO. unfold SHB. abstract (Z.div_mod_to_equations; lia). }
                      assert (Hx : 0 <= shadow_of a' < 2^64) by (clear - SA LRL; lia).
                      rewrite (MU13 (Mem.wa (shadow_of a'))) by (rewrite WAX by exact Hx; cbn [outside];
                        clear - SA LRL; repeat split; try exact I; lia).
                      apply FK1; [exact Hx|]. right. exists a'. split; [| reflexivity]. exists cl, A, k. split; [exact HB| exact Ha']. }
                    assert (SHS3 : forall a', ac_sp F <= a' < 2^47 -> m3 (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
                    { intros a' Ha'.
                      assert (SB : shadow_of (ac_s1 F) + 88 <= shadow_of a' < 17594333495296).
                      { repeat rewrite shadow_of_div. clear - Ha' ESPn A32. unfold SHB. abstract (Z.div_mod_to_equations; lia). }
                      assert (Hx : 0 <= shadow_of a' < 2^64) by (clear - SB LRL; lia).
                      rewrite (MU13 (Mem.wa (shadow_of a'))) by (rewrite WAX by exact Hx; cbn [outside];
                        clear - SB LRL; repeat split; try exact I; lia).
                      pose proof FAKE as FAKE'. unfold id in FAKE'.
                      apply MU1. rewrite WAX by exact Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
                      repeat rewrite shadow_of_div. clear - Ha' FAKE' ALO LOS ESPn A32 AL AH SPAB AB47.
                      unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
                      abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
                    assert (FRM3 : forall a, ac_s1 F <= a < ac_sp F -> ~ (S_A F <= a < S_A F + 20) -> m3 (Mem.wa a) = m (Mem.wa a)).
                    { intros a Ha NS. assert (Hx : 0 <= a < 2^64) by (clear - Ha LRL; lia).
                      rewrite (MU13 (Mem.wa a)) by (rewrite WAX by exact Hx; cbn [outside]; clear - Ha NS LRL;
                                                     repeat split; try exact I; lia).
                      pose proof FAKE as FAKE'. unfold id in FAKE'.
                      apply MU1. rewrite WAX by exact Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
                      repeat rewrite shadow_of_div. clear - Ha FAKE' ALO LOS ESPn A32 AL AH SPAB AB47.
                      unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
                      abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
                    (* ---- S's cells and zero shadow at m3 ---- *)
                    assert (SC3 : rw_cells psegs m3 (S_A F) cs).
                    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact SCb| exact MU3|].
                      intros x Hx. rewrite CSZ in Hx. cbn [outside]. clear - Hx LRL. repeat split; try exact I; lia. }
                    assert (SZS3 : shz0 psegs m3 (S_A F) 20).
                    { unfold shz0, u8ro in SZS2r |- *. rewrite NS3 in SZS2r |- *.
                      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                        [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZS2r| exact MUb|]| exact MU3|].
                      all: intros j Hj; cbn [length repeat] in Hj; cbn [outside]; clear - Hj LRL; repeat split; try exact I; lia. }
                    (* ---- the stack window's zero shadow: [ac_s1 - (131072 - 704), L0 - 8192) and [SPF, ac_s1) the entry's, [L0 - 8192, L0)
                       the body's hand-back, [L0, SPF) the epilogue's zero bytes, [ac_s1, ac_sp) target_run's frame ---- *)
                    assert (SZ3 : stk_shz0 psegs m3 (ac_sp F) 131072).
                    { unfold stk_shz0 in SZ1.
                      assert (Z1 : shz0 psegs m3 (ac_s1 F - (131072 - 704)) (8 * 15240)).
                      { eapply (wrap_shz0_munch _ m1 m3 (ac_s1 F - (131072 - 704)) 15240); [clear - LRL; lia| exact R16| clear - LRL; lia| | exact MU13|].
                        - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_s1 F - (131072 - 704)) (131072 - 704));
                            [clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|exact SZ1].
                        - intros y Hy. cbn [outside]. clear - Hy LRL. repeat split; try exact I; lia. }
                      assert (Zm : shz0 psegs m3 (ac_s1 F - 256 - 8192) (8 * 1024)).
                      { pose proof (SZb SZ2r) as Zb. unfold stk_shz0 in Zb.
                        eapply (wrap_shz0_munch _ mb m3 (ac_s1 F - 256 - 8192) 1024); [clear - LRL; lia| exact R13| clear - LRL; lia| exact Zb| exact MU3|].
                        intros y Hy. cbn [outside]. clear - Hy LRL. repeat split; try exact I; lia. }
                      pose proof (wrap_c1_shz0 m3 (ac_s1 F - 256) ltac:(clear - LRL; lia) R12 SHZ3) as ZL.
                      assert (Zc1 : shz0 psegs m3 (ac_s1 F - 160) (8 * 20)).
                      { eapply (wrap_shz0_munch _ m1 m3 (ac_s1 F - 160) 20); [clear - LRL; lia| exact R14| clear - LRL; lia| | exact MU13|].
                        - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_s1 F - (131072 - 704)) (131072 - 704));
                            [clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|exact SZ1].
                        - intros y Hy. cbn [outside]. clear - Hy LRL. repeat split; try exact I; lia. }
                      assert (Zc2 : shz0 psegs m3 (ac_s1 F) (8 * 88)).
                      { assert (Z0 : shz0 psegs m (ac_s1 F) (8 * 88)).
                        { unfold stk_shz0 in SZS0.
                          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
                            [clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|clear - LRL; lia|exact SZS0]. }
                        eapply (wrap_shz0_munch _ m1 m3 (ac_s1 F) 88); [clear - LRL; lia| exact R15| clear - LRL; lia| | exact MU13|].
                        - eapply (wrap_shz0_munch _ m m1 (ac_s1 F) 88); [clear - LRL; lia| exact R15| clear - LRL; lia| exact Z0| exact MU1|].
                          intros y Hy. pose proof FAKE as FAKE'. unfold id in FAKE'.
                          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
                          repeat rewrite shadow_of_div in Hy. repeat rewrite shadow_of_div.
                          clear - Hy FAKE' ALO LOS ESPn A32 AL AH SPAB AB47.
                          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
                          abstract (repeat split; try exact I; Z.div_mod_to_equations; lia).
                        - intros y Hy. cbn [outside]. clear - Hy LRL. repeat split; try exact I; lia. }
                      unfold stk_shz0. replace (ac_sp F - 131072) with (ac_s1 F - (131072 - 704)) by (rewrite ESPn; ring).
                      replace (ac_s1 F - 256 - 8192) with (ac_s1 F - (131072 - 704) + 8 * 15240) in Zm by ring.
                      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app psegs m3 (ac_s1 F - (131072 - 704))
                                    (8 * 15240) (8 * 1024) ltac:(clear - LRL; lia) ltac:(clear - LRL; lia) ltac:(clear - LRL; lia) R16
                                    ltac:(clear - R16; Z.div_mod_to_equations; lia) ltac:(clear - LRL; lia) Z1 Zm) as Z12.
                      replace (ac_s1 F - 256) with (ac_s1 F - (131072 - 704) + (8 * 15240 + 8 * 1024)) in ZL by ring.
                      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app psegs m3 (ac_s1 F - (131072 - 704))
                                    (8 * 15240 + 8 * 1024) (8 * 12) ltac:(clear - LRL; lia) ltac:(clear - LRL; lia) ltac:(clear - LRL; lia) R16
                                    ltac:(clear - R16; Z.div_mod_to_equations; lia) ltac:(clear - LRL; lia) Z12 ZL) as Z123.
                      replace (ac_s1 F - 160) with (ac_s1 F - (131072 - 704) + (8 * 15240 + 8 * 1024 + 8 * 12)) in Zc1 by ring.
                      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app psegs m3 (ac_s1 F - (131072 - 704))
                                    (8 * 15240 + 8 * 1024 + 8 * 12) (8 * 20) ltac:(clear - LRL; lia) ltac:(clear - LRL; lia) ltac:(clear - LRL; lia) R16
                                    ltac:(clear - R16; Z.div_mod_to_equations; lia) ltac:(clear - LRL; lia) Z123 Zc1) as Z1234.
                      replace (ac_s1 F) with (ac_s1 F - (131072 - 704) + (8 * 15240 + 8 * 1024 + 8 * 12 + 8 * 20)) in Zc2 by ring.
                      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app psegs m3 (ac_s1 F - (131072 - 704))
                                    (8 * 15240 + 8 * 1024 + 8 * 12 + 8 * 20) (8 * 88) ltac:(clear - LRL; lia) ltac:(clear - LRL; lia) ltac:(clear - LRL; lia) R16
                                    ltac:(clear - R16; Z.div_mod_to_equations; lia) ltac:(clear - LRL; lia) Z1234 Zc2) as Z12345.
                      exact Z12345. }
                    (* ==== the post (ser_postA) ==== *)
                    unfold POST.
                    eapply ser_postSwA; [exact AOK| exact FCB| exact MO0| exact SWS| exact WM13| exact KEEP3| exact BLK3| exact FKS3
                                      | exact SHS3| exact FRM3| exact HA3| exact MI3| exact SZ3| exact SC3| exact SZS3]. }
            intros ms3 H3. exact H3. }
        intros ms2 H2. exact H2. }
      (* ==== FAKE: a class-1 fake frame at Fk ==== *)
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZF, SWF, FRC.
      pose proof FIN2 as FIN2u.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in FIN2u.
      change (2 ^ (6 + 1)) with 128 in FIN2u.
      pose proof ABK as ABKu.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in ABKu.
      change (2 ^ (6 + 1)) with 128 in ABKu.
      assert (FKB : Fk + 128 <= ac_s1 F - 160)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in *; lia).
      (* the setup's pieces in the fake frame: the 24-byte record, the 12 + 4 shadow bytes *)
      destruct (wrap_cb24 m1 Fk j0 j1 j2 _ FRC) as (jr & FRC24 & FRCr).
      destruct (wrap_shz16 m1 Fk ltac:(lia) ltac:(lia) SZF SWF) as (SH12 & SH4).
      (* ==== the join: s2 = s11 = Fk ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (A_serEntA.ser_join_fakeA (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG POST ms)
                  RNG m1 Fk); [lia|].
        cbv beta.
        (* the footprint pieces the setup stores into *)
        assert (RF24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG Fk 24).
        { destruct RFK as (RF1 & _ & _). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF1| lia| lia]. }
        assert (RS12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of Fk) 12).
        { destruct RFK as (_ & RF2 & _).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RF2.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF2| |];
            clear - FIN1 FIN2 FKP F64; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in *;
            rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; abstract (Z.div_mod_to_equations; lia). }
        assert (RSL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_s1 F - 160 + 48) 8)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]).
        (* ==== the setup: [SPF + 48] := Fk, Fk's record and shadow pattern, a0 := kind - 1, a1 := 2 ==== *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
        { eapply (A_serEntA.ser_setupA (fun ms => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG POST ms)
                    RNG m1 (ac_s1 F) (ac_s1 F - 160) Fk Fk kind (ac_s1 F - 160)); try eassumption; try lia.
          all: lazymatch goal with
               | |- _ \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk _ _ => right; exact ABK
               | |- forall _, _ => idtac
               end.
          intros m2 z12 z13 z14 z15 z16 MU2 WM2 MI2 FRC2 SHP2 SLC2.
          cbv beta.
          (* the heap with Fk's frame, across the setup's three windows (frame slot, Fk's record, Fk's shadow) *)
          assert (HA2 : AHEAPa (ac_L F) RNG (psa_m s)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 1) Fk
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1) :: LBa F LA LBL) m2).
          { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG _ _ m1 m2 _ HA1 MU2 WM2 _).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
            repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
            - left. left. split; lia.
            - right. left. eexists. split; [left; reflexivity|].
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 1)) with 128. lia.
            - right. right. right. right. exists 1, Fk, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1).
              split; [left; reflexivity|].
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
              change (2 ^ (6 + 1)) with 128. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              clear - F64 FKP. abstract (Z.div_mod_to_equations; lia). }
          (* the slot flag (FrameFlagA at class 1) *)
          pose proof (FFLAG _ _ _ _ _ 1 Fk _ HA2 (or_introl eq_refl)) as (FLC & FLR & FLB & FLA & FLD & FLI & FLR1 & FLR2 & FLR3).
          change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in FLC.
          set (FL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 Fk) in *.
          pose proof FLB as FLBu.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FLBu.
          (* Fk against every live block *)
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA2) as ND2.
          apply NoDup_cons_iff in ND2. destruct ND2 as [NIB0 _].
          assert (DB : forall b, In b (LBa F LA LBL) ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b <= Fk
                    \/ Fk + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b).
          { intros b Hb. assert (NE : b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 1) Fk
                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1))
              by (intros ->; exact (NIB0 Hb)).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                          (or_intror Hb) (or_introl eq_refl) NE) as D.
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in D. change (2 ^ (6 + 1)) with 128 in D. lia. }
          (* V's frame against Fk's frame and the flag *)
          pose proof (DB _ INFL) as DBV.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DBV.
          pose proof (FLD _ (or_intror INFL)) as FLV.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FLV.
          (* the disjunctive layout facts stay wrapped (lia case-splits on every disjunction in sight) *)
          apply idwA in DBV. apply idwA in FLV. apply idwA in ABKu. apply idwA in FLBu.
          (* ---- every keepA address: outside every window the call writes after its entry (S apart): the stack below
             SP0 and its shadow, Fk's frame and its 16 shadow bytes, the slot flag ---- *)
          assert (WINF : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                    outside [(ac_lo F, ac_s1 F); (shadow_of (ac_lo F), shadow_of (ac_s1 F)); (Fk, Fk + 128);
                             (shadow_of Fk, shadow_of Fk + 16); (FL, FL + 1); (S_A F, S_A F + 20)] x).
          { intros x Hx K. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA in K.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in K.
            pose proof ABKu as ABK'. pose proof FLBu as FLB'. unfold id in ABK', FLB'.
            cbn [outside]. rewrite !shadow_of_div.
            destruct K as [K|[K|[(b & Hb & K)|[K|(a' & Ka & ->)]]]].
            - abstract (clear - Hx K ABK' FLB' F64 FKP FSZ ALO LOS ESPn A32 AL AH SPAB AB47 SEQ;
                unfold SHB in *; repeat split; try exact I; Z.div_mod_to_equations; lia).
            - abstract (clear - Hx K ABK' FLB' F64 FKP FSZ ALO LOS ESPn A32 AL AH SPAB AB47 SEQ;
                unfold SHB in *; repeat split; try exact I; Z.div_mod_to_equations; lia).
            - assert (HB : In (to_ablock b) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
              pose proof (LKB _ HB) as AB. pose proof (DB _ HB) as DBB. pose proof (FLD _ (or_intror HB)) as FLB2.
              destruct b as [[p A] k]. unfold ab3_addr, ab3_size in K. cbn [fst snd] in K.
              cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in AB, DBB, FLB2.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB.
              abstract (clear - Hx K AB DBB FLB2 ABK' FLB' F64 FKP FSZ ALO LOS ESPn A32 AL AH SPAB AB47 SEQ;
                unfold SHB in *; repeat split; try exact I; Z.div_mod_to_equations; lia).
            - pose proof ABV as ABV'. pose proof DBV as DBV'. pose proof FLV as FLV'. unfold id in ABV', DBV', FLV'.
              abstract (clear - Hx K ABV' DBV' FLV' ABK' FLB' F64 FKP FSZ FR32 ALO LOS ESPn A32 AL AH SPAB AB47 SEQ;
                unfold SHB in *; repeat split; try exact I; Z.div_mod_to_equations; lia).
            - rewrite !shadow_of_div. destruct Ka as [Ka|Ka].
              + abstract (clear - Hx Ka ABK' FLB' F64 FKP FSZ ALO LOS ESPn A32 AL AH SPAB AB47 SEQ;
                  unfold SHB in *; repeat split; try exact I; Z.div_mod_to_equations; lia).
              + pose proof ABV as ABV'. pose proof DBV as DBV'. unfold id in ABV', DBV'.
                abstract (clear - Hx Ka ABV' DBV' ABK' FLB' F64 FKP FSZ FR32 ALO LOS ESPn A32 AL AH SPAB AB47 SEQ;
                  unfold SHB in *; repeat split; try exact I; Z.div_mod_to_equations; lia). }
          (* ... and the setup's three windows lie inside WINF's *)
          assert (KEEP2 : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                    m2 (Mem.wa x) = m (Mem.wa x)).
          { intros x Hx K. pose proof (WINF x Hx K) as O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & O4 & O5 & _).
            rewrite (MU2 (Mem.wa x)) by (rewrite WAX by exact Hx; cbn [outside]; repeat split; try exact I; lia).
            exact (KEEP1 x Hx K). }
          (* ---- S and its shadow at the dispatch: in target_run's frame, outside every window so far ---- *)
          assert (KS2 : forall x, S_A F <= x < S_A F + 20 -> m2 (Mem.wa x) = m (Mem.wa x)).
          { intros x Hx. rewrite SEQ in Hx. assert (Hx64 : 0 <= x < 2^64) by lia.
            pose proof FAKE as FAKE'. pose proof ABKu as ABK'. unfold id in FAKE', ABK'.
            rewrite (MU2 (Mem.wa x)) by (rewrite WAX by exact Hx64; cbn [outside]; rewrite !shadow_of_div;
                                         clear - Hx ABK' F64 FKP ALO LOS ESPn A32 AL AH SPAB AB47; unfold SHB in *;
                                         repeat split; try exact I; Z.div_mod_to_equations; lia).
            apply MU1. rewrite WAX by exact Hx64. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW.
            cbn [outside]. rewrite !shadow_of_div.
            abstract (clear - Hx FAKE' ALO LOS ESPn A32 AL AH SPAB AB47; unfold SHB in *;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *;
              repeat split; try exact I; Z.div_mod_to_equations; lia). }
          assert (SC2 : S_cells0A m2 F).
          { unfold S_cells0A in *. eapply A_armexitA.rw_cells_agreeA; [exact SC0|].
            intros a Ha. apply KS2. cbn in Ha. lia. }
          assert (SZS2 : shz0 psegs m2 (S_A F) 20).
          { pose proof FAKE as FAKE'. pose proof ABKu as ABK'. unfold id in FAKE', ABK'. unfold shz0, u8ro in SZS |- *.
            rewrite NS3 in SZS |- *.
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
              [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZS| exact MU1|]| exact MU2|].
            all: intros j Hj; cbn [length repeat] in Hj;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ;
              cbn [outside]; rewrite SEQ; rewrite !shadow_of_div;
              clear - Hj FAKE' ABK' ALO LOS ESPn A32 AL AH SPAB AB47 FKP F64;
              unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *;
              abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
          (* ---- the stack below SPF at the dispatch, and its 8192-byte zero shadow ---- *)
          pose proof ABKu as ABK'. unfold id in ABK'.
          assert (SHFk : shadow_of Fk + 16 <= ac_lo F).
          { rewrite shadow_of_div. unfold SHB. clear - ABK' ALO AL AH. abstract (Z.div_mod_to_equations; lia). }
          assert (ST2 : stk psegs m2 (ac_lo F) (ac_s1 F - 160)).
          { eapply (stk_transport psegs _ m1 m2 (ac_lo F) (ac_s1 F - 160) ST1 MU2 WM2).
            intros x Hx. left. cbn [outside]. repeat split; try exact I; lia. }
          assert (SZ2 : stk_shz0 psegs m2 (ac_s1 F - 160) 8192).
          { unfold stk_shz0 in SZ1 |- *.
            assert (S0 : shz0 psegs m1 (ac_s1 F - 160 - 8192) 8192).
            { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_s1 F - (131072 - 704)) (131072 - 704));
                [| | | | | exact SZ1]; lia. }
            unfold shz0, u8ro in S0 |- *.
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact S0| exact MU2|].
            intros j Hj. rewrite repeat_length in Hj. cbn [outside].
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB (ac_s1 F - 160 - 8192) 8192
                          ltac:(clear - ALO LOS ESPn AL; lia) ltac:(lia)) as NV.
            clear - Hj NV SHFk ABK' ALO LOS ESPn A32 AL AH SPAB AB47.
            repeat rewrite shadow_of_div in SHFk. repeat rewrite shadow_of_div. unfold SHB in *.
            abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
          (* ---- the layout, as linear facts over the shadow addresses (each carry below is then a plain lia) ---- *)
          assert (LF : (Fk + 128 <= shadow_of Fk \/ shadow_of Fk + 16 <= Fk)
                       /\ (FL + 1 <= shadow_of Fk \/ shadow_of Fk + 16 <= FL)
                       /\ shadow_of Fk + 16 <= shadow_of (ac_s1 F - 160 - 8192)
                       /\ (Fk + 128 <= shadow_of (ac_lo F) \/ 17594333495296 <= Fk)
                       /\ (FL + 1 <= shadow_of (ac_lo F) \/ 17594333495296 <= FL)
                       /\ shadow_of (ac_lo F) <= shadow_of (ac_s1 F - 160 - 8192)
                       /\ shadow_of (ac_s1 F - 160 - 8192) + 1024 = shadow_of (ac_s1 F - 160)
                       /\ shadow_of (ac_s1 F - 160) + 20 = shadow_of (ac_s1 F)
                       /\ 17594333495296 + 4096 <= ac_lo F
                       /\ FL + 1 <= Fk /\ FL + 1 <= ac_lo F /\ Fk + 128 <= ac_lo F).
          { pose proof FLBu as FLB'. unfold id in FLB'.
            rewrite !shadow_of_div. clear - ABK' FLB' FLR1 FLR2 FLA FKP F64 ALO LOS ESPn A32 AL AH SPAB AB47.
            unfold SHB. abstract (Z.div_mod_to_equations; lia). }
          destruct LF as (LF1 & LF2 & LF3 & LF4 & LF5 & LF6 & LF7 & LF8 & LF9 & LF10 & LF11 & LF12).
          assert (LG : shadow_of (ac_s1 F) + 88 <= 17594333495296 /\ 2147450880 <= shadow_of (ac_lo F)
                       /\ shadow_of Fk + 16 <= shadow_of (ac_lo F) /\ 2147450880 <= shadow_of Fk
                       /\ shadow_of (ac_lo F) <= shadow_of (ac_s1 F - (131072 - 704))
                       /\ shadow_of (ac_s1 F - (131072 - 704)) + 15252 = shadow_of (ac_s1 F - 160 - 8192)
                       /\ shadow_of (S_A F) = shadow_of (ac_s1 F) + 71).
          { rewrite SEQ, !shadow_of_div. clear - ABK' FKP F64 ALO LOS ESPn A32 AL AH SPAB AB47.
            unfold SHB. abstract (Z.div_mod_to_equations; lia). }
          destruct LG as (LF13 & LF14 & LF15 & LF16 & LF17 & LF18 & LF19).
          (* Fk's frame and the flag lie above the image, so above ser_win *)
          assert (LSW : AddrA.img_hi <= Fk /\ AddrA.img_hi <= FL).
          { pose proof FLBu as FLB'. unfold id in FLB'. clear - ABK' FLB'. lia. }
          (* one bundle of the layout facts, for the carries' cleared lia; one of the linear ones alone *)
          pose proof (conj LF1 (conj LF2 (conj LF3 (conj LF4 (conj LF5 (conj LF6 (conj LF7 (conj LF8 (conj LF9 (conj LF10
                        (conj LF11 (conj LF12 (conj LF13 (conj LF14 (conj LF16 (conj LSW (conj FKB (conj FKP (conj ALO (conj LOS
                        (conj ESPn (conj SPAB SEQ))))))))))))))))))))))
            as LFA.
          pose proof (conj LF3 (conj LF6 (conj LF7 (conj LF8 (conj LF9 (conj LF10 (conj LF11 (conj LF12 (conj LF13 (conj LF14
                        (conj LF15 (conj LF16 (conj LF17 (conj LF18 (conj LF19 (conj LSW (conj FKB (conj FKP (conj ALO (conj LOS
                        (conj ESPn (conj SPAB SEQ))))))))))))))))))))))
            as LFL.
          (* the disjunctive ones out of the full-context lia's sight (each use unwraps them in a cleared context) *)
          apply idwA in LFA. apply idwA in LF1. apply idwA in LF2. apply idwA in LF4. apply idwA in LF5.
          (* ---- the frame's gap and the locals after the record (the body's), the flag pointer cell (the epilogue's) ---- *)
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in FRCr.
          change (Z.to_nat (2 ^ (6 + 1) - 32)) with 96%nat in FRCr.
          pose proof (rw_cells_split_CB psegs m1 (Fk + 24) [] 96 jk [C8 (wz FL)] [72; 24]%nat FRCr eq_refl) as FRC3.
          cbn [app mk_CB_cells] in FRC3.
          pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m1 (Fk + 24)
                               [CB 72 (firstn 72 jk)] [CB 24 (firstn 24 (skipn 72 jk)); C8 (wz FL)]) FRC3) as [LOC1 FRC4].
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRC4.
          pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m1 (Fk + 24 + 72)
                               [CB 24 (firstn 24 (skipn 72 jk))] [C8 (wz FL)]) FRC4) as [_ FLP1].
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FLP1.
          replace (Fk + 24 + 72 + 24) with (Fk + 120) in FLP1 by lia.
          assert (GAP2 : rw_cells psegs m2 (ac_s1 F - 152) [CB 40 (firstn 40 jg)]).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact FRGa| exact MU2|].
            intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
            cbn [outside]. rewrite !shadow_of_div. clear - Hx ABK' ALO LOS ESPn AL AH SPAB AB47 FKP F64. unfold SHB in *.
            abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
          assert (LOC2 : rw_cells psegs m2 (Fk + 24) [CB 72 (firstn 72 jk)]).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact LOC1| exact MU2|].
            intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
            cbn [outside]. rewrite !shadow_of_div. clear - Hx ABK' ALO LOS ESPn AL AH SPAB AB47 FKP F64. unfold SHB in *.
            abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
          (* ==== the case's body, to the epilogue ==== *)
          eapply (BODY POST LA LBL errv m2 Fk Fk (ac_s1 F - 160)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 1) Fk
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1) :: LBa F LA LBL)).
          - exact MO0.
          - exact KEEP2.
          - (* outside the entry's window, m2 is m: the setup writes the stack, Fk's record and its shadow (the fake
               region and its shadow) *)
            apply (munch_trans _ m m1 m2); [exact MU1|].
            eapply munch_weaken; [apply wrap_sub_fp| exact MU2].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW.
            repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
            + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LFL; lia].
            + exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F)),
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F)
                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ).
              split; [wrap_inW| clear - FIN1 FIN2u; lia].
            + exists (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F))),
                (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F))
                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ / 8).
              split; [wrap_inW|].
              repeat rewrite shadow_of_div. clear - FIN1 FIN2u.
              unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
              abstract (Z.div_mod_to_equations; lia).
          - right. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact ABK|].
            split; [reflexivity| exact F64].
          - exact HA2.
          - exact MI2.
          - exact SC2.
          - exact SZS2.
          - exact ST2.
          - exact SZ2.
          - exists (firstn 40 jg), (firstn 72 jk). split; [exact GAP2| exact LOC2].
          - exact SHP2.
          - (* the frame's 16 shadow bytes: the entry's, still writable *)
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in SWF.
            change (2 ^ (6 + 1)) with 128 in SWF.
            unfold ShadowWrA.shw in SWF |- *. eapply Frame.wr_at_transport; [exact SWF| exact WM2].
          - intros mb b1 b2 b5 b6 b7 b9 b11 b12 b13 b14 b15 b16 b17 b19 b20 b21 b22 b23 b24 b25 b28 b29 b30 b31 FRb fcb FCB
                   MUb WMb MIb SCb STb SZb SHb.
            (* the epilogue's cells at mb: the body's windows miss them *)
            pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 Fk
                                 [C8 (wz 1102416563)] [C8 (wz AddrA.a_dsl_serialize_3); C8 (wz A_serEntA.A_SER)]) FRC2)
              as [HDR2 _].
            Local Ltac wrap_carry C MU B := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact C| exact MU|];
              intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ A_serEntA.ser_saves] in Hx;
              cbn [outside]; clear - Hx B; unfold id in B; repeat split; try exact I; lia.
            assert (HDRb : rw_cells psegs mb Fk [C8 (wz 1102416563)]) by wrap_carry HDR2 MUb LFA.
            assert (FLP2 : rw_cells psegs m2 (Fk + 120) [C8 (wz FL)]) by wrap_carry FLP1 MU2 LFA.
            assert (FLPb : rw_cells psegs mb (Fk + 120) [C8 (wz FL)]) by wrap_carry FLP2 MUb LFA.
            assert (FLCb : rw_cells psegs mb FL [C1 (Z_to_bv 8 1)]) by wrap_carry FLC MUb LFA.
            assert (SH42 : rw_cells psegs m2 (shadow_of Fk + 12) [CB 4 (repeat (Z_to_bv 8 0) 4)]) by wrap_carry SH4 MU2 LFA.
            assert (SH4b : rw_cells psegs mb (shadow_of Fk + 12) [CB 4 (repeat (Z_to_bv 8 0) 4)]) by wrap_carry SH42 MUb LFA.
            apply wrap_cb4_c1 in SH4b.
            destruct SHb as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & SH12b).
            assert (SH16b : rw_cells psegs mb (shadow_of Fk)
                              ([C1 h0; C1 h1; C1 h2; C1 h3; C1 h4; C1 h5; C1 h6; C1 h7; C1 h8; C1 h9; C1 h10; C1 h11] ++
                               [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)])).
            { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mb (shadow_of Fk)
                              [C1 h0; C1 h1; C1 h2; C1 h3; C1 h4; C1 h5; C1 h6; C1 h7; C1 h8; C1 h9; C1 h10; C1 h11] _)).
              split; [exact SH12b|].
              cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. exact SH4b. }
            cbn [app] in SH16b.
            assert (FRS2 : rw_cells psegs m2 (ac_s1 F + -104) (A_serEntA.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
              by wrap_carry FRS MU2 LFA.
            assert (FRSb : rw_cells psegs mb (ac_s1 F + -104) (A_serEntA.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
              by wrap_carry FRS2 MUb LFA.
            (* the heap at mb: the body's six windows are client ranges of the frame's heap *)
            assert (HAb : AHEAPa (ac_L F) RNG (psa_m s)
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 1) Fk
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1) :: LBa F LA LBL) mb).
            { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG _ _ m2 mb _ HA2 MUb WMb _).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
              repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
              - left. left. split; clear - LFL AB47; lia.
              - right. right. left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. rewrite !shadow_of_div. unfold SHB.
                clear - A32 ESPn ALO LOS SPAB AB47 AL. abstract (Z.div_mod_to_equations; lia).
              - left. left. split; clear - LFL AB47; lia.
              - left. left. split; clear - LFL AB47; lia.
              - right. left. eexists. split; [left; reflexivity|].
                cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 1)) with 128. lia.
              - right. right. right. right. exists 1, Fk, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1).
                split; [left; reflexivity|].
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
                change (2 ^ (6 + 1)) with 128. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                clear - F64 FKP. abstract (Z.div_mod_to_equations; lia).
              - (* ser_win: a client image range (ACI_DSLC) *)
                left. right. left. destruct ACI_DSLC as (iv & IN & IL & IH). exists iv. split; [exact IN|].
                unfold A_DSLC_LO, A_DSLC_HI in IL, IH. lia. }
            (* ==== the epilogue: Fk's frame released, the saves back (A_serRelA.ser_rel_fakeA) ==== *)
            eapply (A_serRelA.ser_rel_fakeA AI FREL POST RNG (ac_L F) (psa_m s) (LBa F LA LBL) mb (ac_s1 F) Fk).
            all: try change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 Fk) with FL.
            + exact FKP.
            + exact F64.
            + exact ABK.
            + clear - LFL AB47; lia.
            + clear - LFL AB47; lia.
            + pose proof FLBu as FLB2. unfold id in FLB2. clear - FLB2. lia.
            + left. exact LF10.
            + exact LF2.
            + clear - LFL AB47; lia.
            + exact HAb.
            + exact HDRb.
            + exact FLPb.
            + exact FLCb.
            + exact SH16b.
            + exact FRSb.
            + exact MIb.
            + destruct RFK as (RF1 & _ & _).
              eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF1| clear - FIN1 FIN2u; lia| clear - FIN1 FIN2u; lia].
            + destruct RFK as (_ & RF2 & _).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RF2.
              eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF2| |];
                clear - FIN1 FIN2 FKP F64; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in *;
                rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; abstract (Z.div_mod_to_equations; lia).
            + exact FLR.
            + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - LFL STOP; lia| clear - LFL STOP; lia].
            + intros m3 a1' MU3 GR3 MI3 HA3.
              try change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 Fk) with FL in MU3.
              (* ---- the call's writes after its entry, in one list ---- *)
              assert (MU13 : munch [(ac_lo F, ac_s1 F); (shadow_of (ac_s1 F - 160 - 8192), shadow_of (ac_s1 F - 160));
                                    (Fk, Fk + 128); (shadow_of Fk, shadow_of Fk + 16); (FL, FL + 1); (S_A F, S_A F + 20);
                                    (AddrA.d_ser_win, AddrA.d_ser_win + AddrA.dz_ser_win)] m1 m3).
              { apply (munch_trans _ m1 mb m3); [apply (munch_trans _ m1 m2 mb)|].
                - eapply munch_weaken; [apply wrap_sub_fp| exact MU2].
                  repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                  + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LFL; lia].
                  + exists Fk, (Fk + 128). split; [wrap_inW| clear - LFL; lia].
                  + exists (shadow_of Fk), (shadow_of Fk + 16). split; [wrap_inW| clear - LFL; lia].
                - eapply munch_weaken; [apply wrap_sub_fp| exact MUb].
                  repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                  + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LFL; lia].
                  + exists (shadow_of (ac_s1 F - 160 - 8192)), (shadow_of (ac_s1 F - 160)). split; [wrap_inW| clear - LFL; lia].
                  + exists (S_A F), (S_A F + 20). split; [wrap_inW| clear - LFL; lia].
                  + exists (ac_lo F), (ac_s1 F). split; [wrap_inW| clear - LFL; lia].
                  + exists Fk, (Fk + 128). split; [wrap_inW| clear - LFL; lia].
                  + exists (shadow_of Fk), (shadow_of Fk + 16). split; [wrap_inW| clear - LFL; lia].
                  + exists AddrA.d_ser_win, (AddrA.d_ser_win + AddrA.dz_ser_win). split; [wrap_inW| lia].
                - eapply munch_weaken; [apply wrap_sub_fp| exact MU3].
                  repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
                  + exists Fk, (Fk + 128). split; [wrap_inW| clear - LFL; lia].
                  + exists (shadow_of Fk), (shadow_of Fk + 16). split; [wrap_inW| clear - LFL; lia].
                  + exists FL, (FL + 1). split; [wrap_inW| clear - LFL; lia]. }
              pose proof (wmono_trans psegs m m1 m3
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs m m1 GR1)
                            (wmono_trans psegs m1 m2 m3 WM2 (wmono_trans psegs m2 mb m3 WMb
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs mb m3 GR3)))) as WM13.
              (* ---- what the call kept: every keepA address, the live blocks, the fake frames' and the stack's shadow ---- *)
              assert (KEEP3 : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                        ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepA.in_ser_winA x ->
                        m3 (Mem.wa x) = m (Mem.wa x)).
              { intros x Hx K NW. pose proof (WINF x Hx K) as O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & O4 & O5 & O6 & _).
                rewrite (MU13 (Mem.wa x)) by (rewrite WAX by exact Hx; cbn [outside];
                  repeat split; first [exact O1| exact O3| exact O4| exact O5| exact O6| exact I| exact NW| clear - O2 LFL; lia]).
                exact (KEEP1 x Hx K). }
              assert (BLK3 : forall B x, In B (LBa F LA LBL) -> 0 <= x < 2^64 ->
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr B <= x
                        < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr B
                          + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size B ->
                        m3 (Mem.wa x) = m (Mem.wa x)).
              { intros B x HB Hx Hin. pose proof (LKB B HB) as AB.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB.
                pose proof (DB B HB) as DBB. pose proof (FLD B (or_intror HB)) as FLB2.
                rewrite (MU13 (Mem.wa x)) by (rewrite WAX by exact Hx; cbn [outside]; clear - Hin AB DBB FLB2 LFL;
                                               repeat split; try exact I; lia).
                exact (BLK1 B x HB Hx Hin). }
              assert (FKS3 : forall cl A k a',
                        In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) A k) (LBa F LA LBL) ->
                        A <= a' < A + k -> m3 (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
              { intros cl A k a' HB Ha'. pose proof (LKB _ HB) as AB. pose proof (DB _ HB) as DBB.
                cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in AB, DBB.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB.
                assert (SA : shadow_of a' + 512 <= shadow_of (ac_lo F) /\ 2147450880 <= shadow_of a'
                             /\ (shadow_of a' + 1 <= shadow_of Fk \/ shadow_of Fk + 16 <= shadow_of a')).
                { rewrite !shadow_of_div. clear - Ha' AB DBB F64 FKP ALO. unfold SHB. abstract (Z.div_mod_to_equations; lia). }
                assert (Hx : 0 <= shadow_of a' < 2^64) by (clear - SA LFL; lia).
                pose proof ABKu as ABK2. pose proof FLBu as FLB2. unfold id in ABK2, FLB2.
                rewrite (MU13 (Mem.wa (shadow_of a'))) by (rewrite WAX by exact Hx; cbn [outside];
                  clear - SA LFL ABK2 FLB2; repeat split; try exact I; lia).
                apply FK1; [exact Hx|]. right. exists a'. split; [| reflexivity]. exists cl, A, k. split; [exact HB| exact Ha']. }
              assert (SHS3 : forall a', ac_sp F <= a' < 2^47 -> m3 (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
              { intros a' Ha'.
                assert (SB : shadow_of (ac_s1 F) + 88 <= shadow_of a' < 17594333495296).
                { rewrite !shadow_of_div. clear - Ha' ESPn A32. unfold SHB. abstract (Z.div_mod_to_equations; lia). }
                assert (Hx : 0 <= shadow_of a' < 2^64) by (clear - SB LFL; lia).
                rewrite (MU13 (Mem.wa (shadow_of a'))) by (rewrite WAX by exact Hx; cbn [outside];
                  clear - SB LFL LF4 LF5; unfold id in LF4, LF5; repeat split; try exact I; lia).
                pose proof FAKE as FAKE'. unfold id in FAKE'.
                apply MU1. rewrite WAX by exact Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
                rewrite !shadow_of_div. clear - Ha' FAKE' ALO LOS ESPn A32 AL AH SPAB AB47.
                unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
                abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
              assert (FRM3 : forall a, ac_s1 F <= a < ac_sp F -> ~ (S_A F <= a < S_A F + 20) -> m3 (Mem.wa a) = m (Mem.wa a)).
              { intros a Ha NS. assert (Hx : 0 <= a < 2^64) by (clear - Ha LFL AB47; lia).
                rewrite (MU13 (Mem.wa a)) by (rewrite WAX by exact Hx; cbn [outside]; clear - Ha NS LFL;
                                               repeat split; try exact I; lia).
                pose proof FAKE as FAKE'. unfold id in FAKE'.
                apply MU1. rewrite WAX by exact Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
                rewrite !shadow_of_div. clear - Ha FAKE' ALO LOS ESPn A32 AL AH SPAB AB47.
                unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
                abstract (repeat split; try exact I; Z.div_mod_to_equations; lia). }
              (* ---- S's cells and zero shadow at m3 ---- *)
              assert (SC3 : rw_cells psegs m3 (S_A F) cs).
              { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact SCb| exact MU3|].
                intros x Hx. rewrite CSZ in Hx. cbn [outside]. clear - Hx LFL. repeat split; try exact I; lia. }
              assert (SZS3 : shz0 psegs m3 (S_A F) 20).
              { unfold shz0, u8ro in SZS2 |- *. rewrite NS3 in SZS2 |- *.
                eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                  [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZS2| exact MUb|]| exact MU3|].
                all: intros j Hj; cbn [length repeat] in Hj; cbn [outside]; clear - Hj LFL LF4 LF5; unfold id in LF4, LF5;
                  repeat split; try exact I; lia. }
              (* ---- the stack window's zero shadow: [ac_s1 - (131072 - 704), SPF - 8192) and [SPF, ac_s1) the entry's (missed by the
                 later writes), [SPF - 8192, SPF) the body's hand-back, [ac_s1, ac_sp) target_run's frame (kept since m) ---- *)
              assert (SZ3 : stk_shz0 psegs m3 (ac_sp F) 131072).
              { assert (P8 : (ac_s1 F - (131072 - 704)) mod 8 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
                unfold stk_shz0 in SZ1.
                assert (Z1 : shz0 psegs m3 (ac_s1 F - (131072 - 704)) (8 * 15252)).
                { eapply (wrap_shz0_munch _ m1 m3 (ac_s1 F - (131072 - 704)) 15252); [clear - LFL; lia| exact P8| clear - LFL; lia| | exact MU13|].
                  - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_s1 F - (131072 - 704)) (131072 - 704));
                      [clear - LFL AB47; lia|clear - LFL AB47; lia|clear - LFL AB47; lia|clear - LFL AB47; lia|clear - LFL AB47; lia|exact SZ1].
                  - intros y Hy. cbn [outside]. clear - Hy LFL LF4 LF5. unfold id in LF4, LF5. repeat split; try exact I; lia. }
                assert (Zm : shz0 psegs m3 (ac_s1 F - 160 - 8192) (8 * 1024)).
                { pose proof (SZb SZ2) as Zb. unfold stk_shz0 in Zb.
                  eapply (wrap_shz0_munch _ mb m3 (ac_s1 F - 160 - 8192) 1024);
                    [clear - LFL; lia| clear - A32 ESPn; Z.div_mod_to_equations; lia| clear - LFL; lia| exact Zb| exact MU3|].
                  intros y Hy. cbn [outside]. clear - Hy LFL LF4 LF5. unfold id in LF4, LF5. repeat split; try exact I; lia. }
                assert (Zc1 : shz0 psegs m3 (ac_s1 F - 160) (8 * 20)).
                { eapply (wrap_shz0_munch _ m1 m3 (ac_s1 F - 160) 20);
                    [clear - LFL; lia| clear - A32 ESPn; Z.div_mod_to_equations; lia| clear - LFL; lia| | exact MU13|].
                  - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_s1 F - (131072 - 704)) (131072 - 704));
                      [clear - LFL AB47; lia|clear - LFL AB47; lia|clear - LFL AB47; lia|clear - LFL AB47; lia|clear - LFL AB47; lia|exact SZ1].
                  - intros y Hy. cbn [outside]. clear - Hy LFL LF4 LF5. unfold id in LF4, LF5. repeat split; try exact I; lia. }
                assert (Zc2 : shz0 psegs m3 (ac_s1 F) (8 * 88)).
                { assert (Z0 : shz0 psegs m (ac_s1 F) (8 * 88)).
                  { unfold stk_shz0 in SZS0.
                    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
                      [clear - LFL AB47; lia|clear - LFL AB47; lia|clear - LFL AB47; lia|clear - LFL AB47; lia|clear - LFL AB47; lia|exact SZS0]. }
                  eapply (wrap_shz0_munch _ m1 m3 (ac_s1 F) 88);
                    [clear - LFL; lia| clear - A32 ESPn; Z.div_mod_to_equations; lia| clear - LFL; lia| | exact MU13|].
                  - eapply (wrap_shz0_munch _ m m1 (ac_s1 F) 88);
                      [clear - LFL; lia| clear - A32 ESPn; Z.div_mod_to_equations; lia| clear - LFL; lia| exact Z0| exact MU1|].
                    intros y Hy. pose proof FAKE as FAKE'. unfold id in FAKE'.
                    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
                    repeat rewrite shadow_of_div in Hy. repeat rewrite shadow_of_div.
                    clear - Hy FAKE' ALO LOS ESPn A32 AL AH SPAB AB47.
                    unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
                    abstract (repeat split; try exact I; Z.div_mod_to_equations; lia).
                  - intros y Hy. cbn [outside]. clear - Hy LFL LF4 LF5. unfold id in LF4, LF5. repeat split; try exact I; lia. }
                unfold stk_shz0. replace (ac_sp F - 131072) with (ac_s1 F - (131072 - 704)) by (rewrite ESPn; ring).
                replace (ac_s1 F - 160 - 8192) with (ac_s1 F - (131072 - 704) + 8 * 15252) in Zm by ring.
                pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app psegs m3 (ac_s1 F - (131072 - 704))
                              (8 * 15252) (8 * 1024) ltac:(clear - LFL AB47; lia) ltac:(clear - LFL AB47; lia) ltac:(clear - LFL AB47; lia) P8
                              ltac:(clear - P8; Z.div_mod_to_equations; lia) ltac:(clear - LFL AB47; lia) Z1 Zm) as Z12.
                replace (ac_s1 F - 160) with (ac_s1 F - (131072 - 704) + (8 * 15252 + 8 * 1024)) in Zc1 by ring.
                pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app psegs m3 (ac_s1 F - (131072 - 704))
                              (8 * 15252 + 8 * 1024) (8 * 20) ltac:(clear - LFL AB47; lia) ltac:(clear - LFL AB47; lia) ltac:(clear - LFL AB47; lia) P8
                              ltac:(clear - P8; Z.div_mod_to_equations; lia) ltac:(clear - LFL AB47; lia) Z12 Zc1) as Z123.
                replace (ac_s1 F) with (ac_s1 F - (131072 - 704) + (8 * 15252 + 8 * 1024 + 8 * 20)) in Zc2 by ring.
                pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app psegs m3 (ac_s1 F - (131072 - 704))
                              (8 * 15252 + 8 * 1024 + 8 * 20) (8 * 88) ltac:(clear - LFL AB47; lia) ltac:(clear - LFL AB47; lia) ltac:(clear - LFL AB47; lia) P8
                              ltac:(clear - P8; Z.div_mod_to_equations; lia) ltac:(clear - LFL AB47; lia) Z123 Zc2) as Z1234.
                exact Z1234. }
              (* ==== the post (ser_postA) ==== *)
              unfold POST.
              eapply ser_postSwA; [exact AOK| exact FCB| exact MO0| exact SWS| exact WM13| exact KEEP3| exact BLK3| exact FKS3
                                | exact SHS3| exact FRM3| exact HA3| exact MI3| exact SZ3| exact SC3| exact SZS3]. }
        intros ms3 H3. exact H3. }
      intros ms2 H2. exact H2. }
    intros ms' H. exact H.
  Qed.
End SerWrapSwA.
