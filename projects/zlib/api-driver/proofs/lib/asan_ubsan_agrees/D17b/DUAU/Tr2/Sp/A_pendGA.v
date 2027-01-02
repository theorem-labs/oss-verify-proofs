(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                      (                      ;                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/A_pendGA.v (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGA), ported WHOLE (   )
   from the 11-15 text D17b/Both/DUA/Sp/A_pendGA.v (unreplayed copy, md5                                 ) by the shared bundle
                         (          7da93e83):            with                 (module paths and short qualifiers only), then
                  (11-15 Both AddrA -> r2 AddrAU,                ). No statement changed beyond the image values below.
   RETARGET r1 (each value checked against both tables):
   -          -> AddrAU.d___stack_chk_guard (the SSP guard cell, 8 bytes in both);
   -          -> AddrAU.d_ofl_lock,          -> (addr! (AddrAU.d_stdout__buf + 0x8)),          -> AddrAU.d_stdin__buf,
              -> (addr! (AddrAU.d_stdin__buf + 0x20)): ofl_lock (4), stdout buf (1032) at ofl_lock + 0x18, stdin buf (1032) at
     ofl_lock + 0x420, ofl_lock 64-aligned, in BOTH tables, so the range facts and their shadow arithmetic hold as stated;
   -          -> AddrAU.d_fa_n,          -> (addr! (AddrAU.d_fa_n + 0x4)) (dsl.c's fa_n counter, 32 bytes in both);
   - the R segment's strings [       ,        ):         -> AddrAU.seg0_lo and         -> (AddrAU.seg0_hi + 0x1000), as a
     plain expression, NOT retarget_r1's (addr! (AddrAU.f___do_fini + 0x70)) (a wrong reading:         is the 11-15 seg0_hi +
     one page; seg0 = r-- [       ,        ) in both images). The text is identical to          's AU PenvKeepA
     (spine_strs_rsegP, ACI_RSEG) and GlobShzA         , agreed with                   , so the shared bound meets by exact;
   -         in the hook exclusion NHK -> AddrAU.img_lo (the image start, FIXED map);
   - the NAME                   (NHK and KG; the source names it, so no tool touched it) -> AddrAU.d_tramp_armed: r2's AU table has no
           *; the allocator file is tramp_alloc.c on r2, and r2 DAUImg.PAEF_BLOCK := AddrAU.d_tramp_armed exactly as 11-15
     DAImg.PAEF_BLOCK :=                   (same block: +0 armed byte, +8 the tick counter      ), so NHK's [base + 8,
     base + 12) is A_hookStmt.hook_XA's PAEF_BLOCK + 8 .. + 12 (checked:                    finds no other unknown AddrAU name).
   2147450880 (= 0x7fff8000, ASan's shadow offset) is the 11-15 decimal form, kept (    ).
   PROOF change (statements unchanged): r2 AU A_minvA's vhullA_in_frame takes 2048 <= fs (11-15: 1024), so FS comes from
   A_minvA.fk_fsize_2048 (V = 480 + 648 = 1128 bytes) instead of fk_fsize_1024, as A_minvA itself does.
   PATH fix by hand: port_r1 mapped the From lines of D17b.Both.DslSpec.ArmStmtA / PenvA to D17b.DUAU.Tr2.X but left their
   QUALIFIED names at D17b.DUAU.Tr2.DslSpec.X (no such module); every qualified use now names D17b.DUAU.Tr2.ArmStmtA / PenvA. *)
(* b6 (                ), seat of               both twin of                   (template md5         ); made by                         *)
(* reloc14 a2b2a98874712968b80d1a1133dde8c4 *)
(*         (ASan copy tail, r0 STATEMENT           ; A_pendGA placed with         by                 , statement filed for
   its fit before the proof): the invariant after a form-(i) library call (inflateInit2_ / deflateInit2_ / inflateCopy /
   deflateCopy whole calls, A_i2wStmt / A_copyCS's posts), the ASan twin of                                  Next to
   A_minvA.minvc_close_armA (an arm's own munch-bounded writes), this one closes MemInvAo across a CALL from its frame rule:
   every client address of the heap interface at the call's sp is kept but a set X, which lies in library payload
   (the stream the call writes, in a lib_arenaA block past its 16-byte header) or in the hook's two counters (hook_XA).
   - The representation after the call is the caller's [librep'] (A_hputLS.librepPendA after a granting call through
     PEND_INTRO_A, or the representation before the call on a failed one): the close rebuilds the other 25 conjuncts.
   - V's cells, V's shadow, the stack above sp and the stack window's shadow, the input buffer, the stdout FILE and its
     pointer cells, errno, the aux vector, the globals' shadow and the driver's environment are client addresses outside
     X, so the frame rule keeps them; the arena chain's headers lie below X (a block's first 16 bytes); the scratch blocks
     are not lib_arenaA blocks.
   - The call's post supplies the heap (AHEAP over the grown block list),          , mem_inv, the runtime cells and the
     stack below sp; the caller supplies the model's side (vm_rel / vm_wf at the new D-state, the fields the call keeps).
   Statement only (r0); the proof follows the fit. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require PenvKeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
(** a fake frame's heap block (ArmFrameA's notation) *)
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

Section PendGA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** A_sitesA's laws, as there (one text each) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  (** where a call's written set X may lie: library payload (a lib_arenaA block past its header) or the hook's counters *)
  Definition call_X_okA (LA : list ablk3) (X : Z -> Prop) : Prop :=
    forall a, X a ->
      (exists b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + 16 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b)
      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a.

  (** THE CLOSE: the opened invariant before the call (at librep), the call's frame rule over X and its post, the model's
      side at the new D-state, and the representation after the call (librep') -> the opened invariant after it *)
  Definition minvc_close_callA_stmt : Prop :=
    forall (librep' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
           (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (LA LBL NL : list ablk3) (errv : word) (sp : Z) (X : Z -> Prop),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F <= sp -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
      (* the call's frame rule, and where X lies *)
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) sp a -> ~ X a ->
         m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
      call_X_okA LA X ->
      (* the call's post *)
      AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA (NL ++ LBL)) m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) sp ->
      (* the model's side: V's record at the new D-state, the fields a library call keeps *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_cfg F) d' c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d ->
      (* the representation after the call *)
      librep' m' d' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) LA (NL ++ LBL) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep' hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv.

  (*         (the release path): the same close across an fpk call (a call that can free) *)
  Definition minvc_close_callA_fpk_stmt : Prop :=
    forall (librep' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
           (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (LA LBL NL : list ablk3) (errv : word) (sp : Z) (X : Z -> Prop),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F <= sp -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG RNG' ->
      (* the call's frame rule, and where X lies *)
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) sp a -> ~ X a ->
         m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
      call_X_okA LA X ->
      (* the call's post *)
      AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA (NL ++ LBL)) m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) sp ->
      (* the model's side: V's record at the new D-state, the fields a library call keeps *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_cfg F) d' c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d ->
      (* the representation after the call *)
      librep' m' d' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) LA (NL ++ LBL) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep' hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv.

  (* ------------------------------------------------------------------ *)
  (** ** the keeps across a call that keeps every client address outside X (A_sitesA's ZKeep, with X)   *)
  (* ------------------------------------------------------------------ *)
  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs).

  (** the arena chain reads only each block's 16-byte header *)
  Lemma arena_chain_keepHA : forall m m' head ar LA,
    (forall b x, In b LA -> 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + 16 -> rd_keep m m' x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m head ar LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' head ar LA.
  Proof.
    intros m m' head ar. revert head.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (K (b, A, t) x); [left; reflexivity| unfold ab3_size; cbn [fst snd]; lia| unfold ab3_addr; cbn [fst snd]; cbn in Hx; lia].
    - apply IH; [| exact CH']. intros b0 x Hb. apply K. right. exact Hb.
  Qed.

  Section XKeepA.
    Variables (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
              (LA LBL : list ablk3) (sp : Z) (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (X : Z -> Prop).
    Hypothesis AOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F.
    Hypothesis HP : AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m.
    Hypothesis SPL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F <= sp.
    Hypothesis ZP : forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) sp a -> ~ X a ->
      m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
    Hypothesis XOK : call_X_okA LA X.

    Lemma xkeep_of : forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) sp a -> ~ X a -> rd_keep m m' a.
    Proof.
      intros a Ha HC NX. destruct (ZP a Ha HC NX) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption.
    Qed.

    (** a library block's address range, from the heap *)
    Lemma xblk_range : forall b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b) /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP.
    Proof. intros b Hb. exact (blkA_range AI _ _ _ F LA LBL m b HP Hb). Qed.

    (** where X lies: below ATOP, outside the shadow region, and (in the image) only the hook's counters *)
    Lemma x_place : forall a, X a ->
      ((exists b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + 16 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b))
       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a).
    Proof.
      intros a Xa. destruct (XOK a Xa) as [(b & Hb & Hr)|Hh]; [left| right; exact Hh].
      exists b. split; [exact Hb|]. split; [exact Hr|].
      apply (proj1 (xblk_range b ltac:(apply in_or_app; right; apply in_or_app; left;
                                         rewrite (lib_scr_tailA LA); apply in_or_app; left; exact Hb))).
    Qed.

    Lemma x_lt_atop : forall a, X a -> a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP.
    Proof.
      intros a Xa. pose proof (@ATOP_lo rc). destruct (x_place a Xa) as [(b & Hb & Hr & BK)|Hh].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
    Qed.

    Lemma x_not_shadow : forall a', 0 <= a' < 2^47 -> ~ X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a').
    Proof.
      intros a' Ha Xa. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (x_place _ Xa) as [(b & Hb & Hr & BK)|Hh].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. unfold SHB in SR. lia.
    Qed.

    (** raw keeps per kind of address *)
    Lemma xkeep_stack : forall x, sp <= x < 2^47 -> rd_keep m m' x.
    Proof.
      intros x Hx. pose proof AOK as (_ & ALO & _). pose proof (@ATOP_lo rc).
      apply xkeep_of; [lia| left; lia|]. intros Xa. pose proof (x_lt_atop x Xa). lia.
    Qed.

    Lemma xkeep_aci : forall iv x, In iv CI -> fst iv <= x < snd iv ->
      ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x -> rd_keep m m' x.
    Proof.
      intros iv x IN Hx NH.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply xkeep_of; [lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (x_place x Xa) as [(b & Hb & Hr & BK)|Hh]; [| exact (NH Hh)].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia.
    Qed.

    Lemma xkeep_sh : forall a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a'
                                \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) a' ->
      rd_keep m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a').
    Proof.
      intros a' Ha'. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
      assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|[(iv & Hin & Hr)|(cl & A' & k' & Hin & Hr)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (HB0 & _ & HB).
          cbn in HB0, HB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0. lia. }
      apply xkeep_of.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a'. split; [exact Ha'| symmetry; apply A_sitesA.shad_shadow_of].
      - apply x_not_shadow. exact A47.
    Qed.

    (** a block of the heap list that is not a library-arena block: X does not meet it *)
    Lemma xkeep_blk_ne : forall b x, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) ->
      (forall b', In b' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b') ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b -> rd_keep m m' x.
    Proof.
      intros [[p A] k] x Hb NL Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      apply xkeep_of; [pose proof (@ATOP_hi rc); lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (x_place x Xa) as [(b' & Hb' & Hr' & BK')|Hh].
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left.
          rewrite (lib_scr_tailA LA). apply in_or_app; left; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN'
                      (NL b' Hb')) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
    Qed.

    (** a block's 16-byte header (the arena chain's cells): X lies past it in its own block, apart from the others *)
    Lemma xkeep_hdr : forall b x, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + 16 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b -> rd_keep m m' x.
    Proof.
      intros [[p A] k] x Hb Hx HS. unfold ab3_addr, ab3_size in Hx, HS. cbn [fst snd] in Hx, HS.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      apply xkeep_of; [pose proof (@ATOP_hi rc); lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (x_place x Xa) as [(b' & Hb' & Hr' & BK')|Hh].
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left.
          rewrite (lib_scr_tailA LA). apply in_or_app; left; exact Hb'. }
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'.
        destruct (Z.eq_dec A A') as [EA|NEA]; [subst A'; lia|].
        assert (NEb : to_ablock (p, A, k) <> to_ablock (p', A', k')) by (unfold to_ablock; intros E; injection E; intros; lia).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN' NEb) as DJ.
        cbn in DJ. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
    Qed.
  End XKeepA.

  (** PenvKeepA.penvA_m_keepA with the client image keeps narrowed to the two ranges penvA_m reads bytes of (the stack
      guard's cell and the R segment's strings): a call that bumps the hook's counters (client image too) keeps penvA_m *)
  Lemma penvA_m_keepXA : forall m m' L RNG st LB0 L' RNG' st' LB',
    (forall a, (AddrAU.d___stack_chk_guard <= a < AddrAU.d___stack_chk_guard + 8 \/ AddrAU.seg0_lo <= a < (AddrAU.seg0_hi + 0x1000)) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    (forall a', (exists iv, In iv CI /\ fst iv <= a' < snd iv) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a'))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) <> None)) ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m'.
  Proof.
    intros m m' L RNG st LB0 L' RNG' st' LB' KCI KCS HP HP'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m.
    intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP') as RTC'.
    assert (KSH : forall lo hi s0, (exists iv, In iv CI /\ fst iv <= 8 * (lo / 8) /\ hi <= snd iv) -> 0 <= lo -> lo < hi ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad lo <= s0
                <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (hi - 1) ->
              m' (Mem.wa s0) = m (Mem.wa s0) /\ (wview psegs m (Mem.wa s0) <> None -> wview psegs m' (Mem.wa s0) <> None)).
    { intros lo hi s0 (iv & IN & I1 & I2) L0 LH Hs.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hs.
      rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
      assert (E : shadow_of (8 * (s0 - 2147450880)) = s0).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (s0 - 2147450880)) with ((s0 - 2147450880) * 8) by ring. rewrite Z.div_mul by lia. lia. }
      rewrite <- E. apply KCS. exists iv. split; [exact IN|].
      Z.div_mod_to_equations. lia. }
    split; [exact (PenvKeepA.artcells_ashenvP _ RTC')|].
    split.
    { exists can. split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact S1|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp in Ha.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP' a),
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP a)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI; lia).
        reflexivity.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact S2|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard in Ha.
        apply (proj1 (KCI a ltac:(left; lia))). }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout in *.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_hi
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi] in *.
      split; [| exact LT]. destruct SH as (U & H64 & WR & AB).
      split; [| split; [exact H64| split; [| exact AB]]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
        apply (proj1 (KSH (addr! (AddrAU.d_stdout__buf + 0x8)) AddrAU.d_stdin__buf s0
                        ltac:(destruct ACI_BUFH as (iv & IN & I1 & I2); exists iv; split; [exact IN| cbn; lia])
                        ltac:(lia) ltac:(lia) Hs)).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.wr_at_keepA; [exact WR|]. intros x Hx. cbn in Hx.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx.
        rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
        assert (Hx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad AddrAU.d_ofl_lock <= x
                      <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad ((addr! (AddrAU.d_stdin__buf + 0x20)) - 1)).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        destruct (KSH AddrAU.d_ofl_lock (addr! (AddrAU.d_stdin__buf + 0x20)) x
                    ltac:(destruct ACI_BUFH as (iv & IN & I1 & I2); exists iv; split; [exact IN| cbn; lia])
                    ltac:(lia) ltac:(lia) Hx') as [E W].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    pose proof PenvKeepA.spine_strs_rsegP as SB.
    apply Forall_forall. intros [a str] Hp.
    pose proof (proj1 (Forall_forall _ _) STRS _ Hp) as (B & FB & A1 & A2 & U & AW).
    pose proof (proj1 (Forall_forall _ _) SB _ Hp) as (R1 & R2). cbn [fst snd] in *.
    destruct ACI_RSEG as (iv & IN & I1 & I2).
    assert (CI1 : forall x, AddrAU.seg0_lo <= x < (AddrAU.seg0_hi + 0x1000) -> exists iv, In iv CI /\ fst iv <= x < snd iv)
      by (intros x Hx; exists iv; split; [exact IN| lia]).
    split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B|]. intros i Hi.
      rewrite length_app in Hi. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb in Hi.
      rewrite length_map in Hi. cbn [length] in Hi. unfold zlength in R2.
      destruct (KCI (a + Z.of_nat i) ltac:(right; lia)) as [E _].
      unfold mrd. rewrite E. reflexivity.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
      apply (proj1 (KSH a (a + zlength str + 1) s0
                      ltac:(exists iv; split; [exact IN| unfold zlength in *; Z.div_mod_to_equations; lia])
                      ltac:(lia) ltac:(unfold zlength in *; lia) Hs)).
    - destruct AW as (AR & AN & RLO & RHI & W1 & W2 & W3 & W4 & SW). split; [exact AR|]. split; [exact AN|].
      exists (64 * (a / 64)), (64 * ((a + (zlength str + 1) + 63) / 64)).
      assert (Wb : RLO <= 64 * (a / 64) /\ 64 * ((a + (zlength str + 1) + 63) / 64) <= RHI) by (Z.div_mod_to_equations; lia).
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      unfold shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at in *. destruct SW as (Sw0 & Sw1 & Sw2).
      unfold zlength in *.
      assert (WIN : shadow_of RLO <= shadow_of (64 * (a / 64))
                    /\ shadow_of (64 * (a / 64))
                       + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                       <= shadow_of RLO + Z.of_nat (nshz RLO (RHI - RLO))
                    /\ AddrAU.seg0_lo <= 8 * (shadow_of (64 * (a / 64)) - 2147450880)
                    /\ 8 * (shadow_of (64 * (a / 64))
                            + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                            - 2147450880) <= (AddrAU.seg0_hi + 0x1000)).
      { unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      destruct WIN as (WN1 & WN2 & WN3 & WN4).
      split; [lia|]. split; [lia|]. intros i Hi.
      assert (E : shadow_of (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) = shadow_of (64 * (a / 64)) + i).
      { unfold shadow_of at 1. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) with ((shadow_of (64 * (a / 64)) + i - 2147450880) * 8) by ring.
        rewrite Z.div_mul by lia. lia. }
      destruct (KCS (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) ltac:(apply CI1; lia)) as [_ W1'].
      rewrite E in W1'. apply W1'.
      replace (shadow_of (64 * (a / 64)) + i) with (shadow_of RLO + (shadow_of (64 * (a / 64)) + i - shadow_of RLO)) by ring.
      apply Sw2. lia.
  Qed.

  Lemma scr3_tailA : forall (LA0 : list ablk3) b4 b3 b2 b1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.scr_tailA (LA0 ++ [b4; b3; b2; b1]) = [b3; b2; b1].
  Proof.
    intros LA0 b4 b3 b2 b1. unfold scr_tailA. rewrite length_app. cbn [length].
    replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
    rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. reflexivity.
  Qed.

  Lemma minvc_close_callA_fpk : minvc_close_callA_fpk_stmt.
  Proof.
    unfold minvc_close_callA_fpk_stmt.
    intros librep' F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X AOK MO SPL SPS FPLE ZP XOK HP' SOE AEF' MI' RT' ST'
           REL' WF' EAR ET EP EC LR'.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (KS : forall x, sp <= x < 2^47 -> rd_keep m m' x) by (intros; eapply xkeep_stack; eassumption).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x ->
                 rd_keep m m' x) by (intros; eapply xkeep_aci; eassumption).
    assert (KH : forall a', ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a'
                            \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
                 rd_keep m m' (shadow_of a')) by (intros; eapply xkeep_sh; eassumption).
    assert (NHK : forall x, AddrAU.img_lo <= x < AddrAU.d_fa_n \/ (addr! (AddrAU.d_fa_n + 0x4)) <= x < AddrAU.d_tramp_armed + 8 \/ AddrAU.d_tramp_armed + 12 <= x ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x).
    { intros x Hx Hh. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    assert (XPL : forall a, X a ->
              ((exists b, In b (lib_arenaA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b
                          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a))
      by (intros a Xa; eapply x_place; eassumption).
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a')) by (intros a' Ha'; eapply x_not_shadow; eassumption).
    (* V's fake frame *)
    destruct VFK as (cf & INF & VSZ).
    assert (INFL : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFL) as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in VB0.
    assert (KV : forall x, ac_fr F <= x < ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
                 rd_keep m m' x).
    { intros x Hx. eapply xkeep_of; try eassumption; [lia| right; right; left; exists (FKBa cf (ac_fr F)); split; [exact INFL| cbn; lia]|].
      intros Xa. destruct (XPL x Xa) as [(b' & Hb' & Hr' & BK')|Hh].
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left.
          rewrite (lib_scr_tailA LA). apply in_or_app; left; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL IN'
                      ltac:(destruct b' as [[??]?]; discriminate)) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact V|].
      intros x Hx. rewrite vcells_size in Hx. apply KV. unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* the input buffer's block and the scratch blocks are not library-arena blocks *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NBUF : forall b', In b' (lib_arenaA LA) -> to_ablock (ac_buf F) <> to_ablock b').
    { intros b' Hb'. unfold LBa in ND. rewrite map_app, <- app_assoc in ND.
      eapply nodup_app_neq; [exact ND| apply in_map; exact INB|].
      apply in_or_app; left. apply in_map. apply in_or_app; left. apply In_lib_arenaA. exact Hb'. }
    assert (KBUF : forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> rd_keep m m' x).
    { intros x Hx. eapply xkeep_blk_ne; try eassumption. apply in_or_app; left; exact INB. }
    assert (KSCR : forall b x, In b (scr_tailA LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x).
    { intros b x Hb Hx.
      assert (INb : In b (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact Hb).
      assert (NLb : forall b', In b' (lib_arenaA LA) -> to_ablock b <> to_ablock b').
      { intros b' Hb'. eapply (scr_neqA AI); [exact HP| exact Hb|].
        apply in_or_app; left. apply in_map. apply in_or_app; right; apply in_or_app; left; exact Hb'. }
      eapply xkeep_blk_ne with (b := b) (x := x); first [exact INb| exact NLb| exact Hx| eassumption]. }
    (* the stack's shadow window *)
    set (LW := ac_sp F - ARM_STACK_A) in *.
    assert (LW8 : LW mod 8 = 0) by (unfold LW, ARM_STACK_A; lia).
    assert (LWA : ATOP <= LW) by (unfold LW, ARM_STACK_A in *; lia).
    assert (NW : Z.of_nat (nshz LW ARM_STACK_A) = ARM_STACK_A / 8).
    { rewrite nshz_val by (unfold LW, ARM_STACK_A in *; lia). unfold ARM_STACK_A. Z.div_mod_to_equations. lia. }
    assert (KW : forall i, 0 <= i < Z.of_nat (nshz LW ARM_STACK_A) -> rd_keep m m' (shadow_of LW + i)).
    { intros i Hi. rewrite NW in Hi.
      replace (shadow_of LW + i) with (shadow_of (LW + 8 * i))
        by (unfold shadow_of; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by lia; ring).
      apply KH. left. unfold LW, ARM_STACK_A in *. lia. }
    (* ---- the conjuncts ---- *)
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split.
    { rewrite EAR. eapply arena_chain_keepHA; [| exact CH]. intros b x Hb HS Hx.
      eapply xkeep_hdr; try eassumption; [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
    split.
    { pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                         & S1 & S2 & S3 & S4 & J1 & J2 & J3).
      assert (TL3 : scr_tailA LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]) by (rewrite ELA; apply scr3_tailA).
      assert (KG : forall A0 cs, rw_cells psegs m A0 cs -> AddrAU.d_fa_n + 4 <= A0 ->
                   A0 + Z.of_nat (cells_size cs) <= AddrAU.d_tramp_armed + 8 -> rw_cells psegs m' A0 cs).
      { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
        pose proof ACI_DSLC as (iv & IN & IL & IH). intros x Hx.
        apply (KI iv x IN); [unfold A_DSLC_LO, A_DSLC_HI in *; lia|].
        apply NHK. lia. }
      unfold scratch_okA. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split; [apply KG; [exact S1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact S3| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S4| cbn; lia| cbn; lia]|].
      assert (E1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
      assert (E2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
      assert (E3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
      split; [| split].
      - apply (A_sitesA.cb_keepA m m'); [exact J1|]. intros x Hx. rewrite E1 in Hx.
        apply (KSCR (p1, A1, 8208) x); [rewrite TL3; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
      - apply (A_sitesA.cb_keepA m m'); [exact J2|]. intros x Hx. rewrite E2 in Hx.
        apply (KSCR (p2, A2, 16400) x); [rewrite TL3; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
      - apply (A_sitesA.cb_keepA m m'); [exact J3|]. intros x Hx. rewrite E3 in Hx.
        apply (KSCR (p3, A3, 32784) x); [rewrite TL3; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
    split; [exact HP'|].
    split; [exact LR'|].
    split; [exact AEF'|].
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
      { pose proof ACI_FILE as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia|]. apply NHK. lia. }
      split; [exact F2|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
      { pose proof ACI_BUF as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia|]. apply NHK. lia. }
      split; [exact F4|]. split; [exact F5| exact F6]. }
    assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegs m' A0 bs).
    { intros A0 bs H B1 B2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KBUF (A0 + Z.of_nat i) ltac:(lia))). }
    rewrite EP, EC.
    split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|].
      pose proof ACI_ERRNO as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia|]. apply NHK.
      unfold RERRNO_A in *. lia. }
    split.
    { destruct SPC as [P1 P2]. split.
      - apply ACI_GOTSTD. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP').   (* H35: the RELRO cells at any heap state *)
      - apply ACI_STDC. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP'). }
    split; [exact MI'|].
    split.
    { pose proof STK as (S0 & S1 & SS). pose proof ST' as (_ & _ & SS'). split; [exact S0|]. split; [exact S1|].
      intros a Ha. destruct (Z.lt_ge_cases a sp) as [Hl|Hg]; [apply SS'; lia|].
      destruct (KS a ltac:(lia)) as [RD WV]. destruct (SS a Ha) as [W1 (b0 & R1)].
      split; [apply WV; exact W1| exists b0; rewrite RD; exact R1]. }
    split.
    { destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia|]. apply NHK.
        unfold RAUXV_CELL in *. lia.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length (rauxv_listA auvs aur rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|].
    split.
    { unfold stk_shz0, shz0, u8ro in *. fold LW in SZS0 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZS0|]. intros i Hi.
      rewrite repeat_length in Hi. apply (proj1 (KW (Z.of_nat i) ltac:(lia))). }
    split.
    { unfold stk_shw, shw in *. fold LW in SW0 |- *. eapply A_sitesA.wr_at_keepA; [exact SW0|]. intros x Hx.
      replace x with (shadow_of LW + (x - shadow_of LW)) by ring. apply KW. lia. }
    split.
    { unfold shz0, u8ro in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZV|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (V_A F) A_V_SIZE)) by lia.
      rewrite nshz_val in Hi' by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
      replace (shadow_of (V_A F) + Z.of_nat i) with (shadow_of (8 * (V_A F / 8) + 8 * Z.of_nat i)).
      - assert (INF' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (LBa F LA LBL) (8 * (V_A F / 8) + 8 * Z.of_nat i)).
        { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [exact INFL|]. unfold V_A, A_V_OFF, A_V_SIZE in *. Z.div_mod_to_equations. lia. }
        apply (proj1 (KH _ (or_intror (or_intror INF')))).
      - unfold shadow_of. rewrite !Z.shiftr_div_pow2 by (unfold V_A, A_V_OFF in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. unfold V_A, A_V_OFF in *. Z.div_mod_to_equations. lia. }
    split.
    { apply (GS_ACI m m' GS). intros a (iv & IN & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLo.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply ZP.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a.
        split; [right; left; exists iv; split; [exact IN| exact Hr]| symmetry; apply A_sitesA.shad_shadow_of].
      - apply XNS. lia. }
    split.
    { destruct VH as (VHW & VHR).
      split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact VHR| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.vhull_zapart AI F _ _ _ _ AOK HP')]].
      (* r2 AU (         's A_minvA         ): vhullA_in_frame takes 2048 <= fs; fk_fsize_2048 gives it from V's 480 + 648 *)
      assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
        by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
      pose proof (vhullA_in_frame (ac_fr F) _ FR32 ltac:(lia) FS) as (HL1 & HL64 & HH64 & HLH & HH1).
      fold (V_A F) in HL1, HL64, HH64, HLH, HH1.
      set (HL := vhullA_lo (V_A F)) in *. set (HH := vhullA_hi (V_A F)) in *.
      unfold shw in *. eapply A_sitesA.wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte HL HH x ltac:(lia) HL64 HH64 HLH Hx) as (RA & EX). rewrite <- EX.
      apply KH. right; right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
      split; [exact INFL| lia]. }
    destruct PEN as (PENm & PENr). split.
    - eapply (penvA_m_keepXA m m'); [| | exact HP| exact HP'| exact PENm].
      + intros a Ha.
        assert (HC : exists iv, In iv CI /\ fst iv <= a < snd iv).
        { destruct Ha as [Ha|Ha].
          - destruct ACI_SSP as (iv & IN & L & H). exists iv. split; [exact IN| lia].
          - destruct ACI_RSEG as (iv & IN & L & H). exists iv. split; [exact IN| lia]. }
        apply ZP; [lia| right; left; exact HC|].
        intros Xa. destruct (XPL a Xa) as [(b' & Hb' & Hr' & BK')|Hh].
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK'. lia.
        * exact (NHK a ltac:(unfold PAEF_BLOCK in *; lia) Hh).
      + intros a' (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLo.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
        apply ZP.
        * unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        * right; right; right. exists a'.
          split; [right; left; exists iv; split; [exact IN| exact Hr]| symmetry; apply A_sitesA.shad_shadow_of].
        * apply XNS. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.penvA_rng_fpk; [exact FPLE| exact PENr].
  Qed.

  (* the fp_le form, from the fpk one *)
  Lemma minvc_close_callA : minvc_close_callA_stmt.
  Proof.
    unfold minvc_close_callA_stmt. intros librep' F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X AOK MO SPL SPS FPLE.
    exact (minvc_close_callA_fpk librep' F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X AOK MO SPL SPS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE)).
  Qed.
End PendGA.
