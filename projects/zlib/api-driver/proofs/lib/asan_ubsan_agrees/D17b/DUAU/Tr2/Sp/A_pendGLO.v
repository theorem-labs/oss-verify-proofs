(*                      (                            , helper scope (2);            row Sp/A_pendGLO,                   ):
                                = the AU RELABEL of the placed ASan                             (md5         , 0 replay lines),
   by            's                                         (paths and AddrA. qualifiers only); relabel_au         no REVIEW-ZLIB
   (the text walks no code; it is a contract / close lemma over the AU vocabulary). REVIEW-VOCAB ArmStmtA: the build over
                      decides (rc 0, the AU ArmStmtA's statements fit).
   RELABEL DATA CHECK (                   /       ; the     's        class check), every numeric literal of the text:
   - LAYOUT / MODEL values, not image data: 16 (block header), 47 / 64 (2^47, 2^64, the 64-byte granule), 63, 0x1000 (a page),
     2147450880 (the ASan shadow offset, the same on AU), 2048 (fk_fsize_2048's bound), and dsl.c's scratch sizes 8192 / 8208 /
     16384 / 16400 / 32768 / 32784 (the AU ArmStmtA.scratch_okA's own values);
   - IMAGE DATA, each checked against the AU image (AddrAU's symbol sizes, StdioFilesA): RSTDOUT + 232 = the AU __stdout_FILE
     (dz 232); RSTDOUT_BUF + 1024 inside the AU stdout buf (RSTDOUT_BUF = d_stdout__buf + 0x8, dz 1032); d_stdin__buf + 0x20
     inside the AU stdin buf (dz 1032), the AU canonical ACI_BUFH bound; d_fa_n + 0x4 = the end of the 4-byte fa_n (AU dz 32
     with its redzone); d_tramp_armed + 8 .. + 12 = exactly the AU d_tramp_n (4 bytes); d_sc_win + 0x8 = the end of the 8-byte
     sc_win pointer (AU dz 32 with its redzone). All hold on AU as on ASan.
   REVIEW-RSEG (4 rows): the ASan R segment [img_lo, seg1_lo + 0x1000) set to the AU canonical [AddrAU.seg0_lo,
   AddrAU.seg0_hi + 0x1000), as the placed AU              (its l.109 / 344 / 408 / 431-434): ACI_RSEG, the guard range, CI1,
   the shadow bound (                         ). ACI_BUFH came out in the AU canonical form. Nothing else changed. *)
(* reloc14 c53fa32a1048decc786f6fa639cf79c6 *)
(*         (          ,           item 3: A_refileOS's proof): a copy of        's A_pendGLA (        ) for a call that
   ALSO writes a scratch block's payload (deflateParams / deflate writing sc_out's 16384 bytes): [call_X_okLO] adds
   a fourth place for X, a scr_tailA block past its 16-byte header. The close [minvc_close_callLO] takes the scratch
   blocks' facts after the call (scratch_okA m' d' LA) as a premise, in place of keeping them; the rest of its proof
   is        's /        's, with x_place's fourth case carried through.        's A_pendGLA is untouched. Its header
   follows.
           (          , for refile_def; my        ask,           FIT        "call_X_okA's LBL clause FITS"): a copy of
          's A_pendGA (b286d5f4) with ONE change: the call's write set X may also lie in a library heap block of LBL
   (an in-place call writes its stream's state blocks), [call_X_okLA LA LBL X]. The close's proof is        's, with
   x_place's third case carried through (an LBL block is a heap block: ablk, below ATOP, apart from the caller's blocks,
   the arena and the fake frames by the heap list's NoDup).        's A_pendGA is untouched. Its header follows.
           (ASan copy tail, r0 STATEMENT           ; A_pendGA placed with         by                 , statement filed for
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_sitesA A_zallocA PenvKeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
(** a fake frame's heap block (ArmFrameA's notation) *)
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

Section PendGA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** A_sitesA's laws, as there (one text each) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  (** where a call's written set X may lie: library payload (a lib_arenaA block past its header), the hook's counters,
      (       ) a library heap block of LBL, or (       ) a scratch block past its header *)
  Definition call_X_okLO (LA LBL : list ablk3) (X : Z -> Prop) : Prop :=
    forall a, X a ->
      (exists b, In b (lib_arenaA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b)
      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
      \/ (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
      \/ (exists b, In b (scr_tailA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b).

  (** THE CLOSE: the opened invariant before the call (at librep), the call's frame rule over X and its post, the model's
      side at the new D-state, the scratch blocks after the call, and the representation after the call (librep') -> the
      opened invariant after it *)
  Definition minvc_close_callLO_stmt : Prop :=
    forall (librep' : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
           (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL NL : list ablk3) (errv : word) (sp : Z) (X : Z -> Prop),
      actx_siteA F -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
      (* the call's frame rule, and where X lies *)
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      call_X_okLO LA LBL X ->
      (* the call's post *)
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the model's side: V's record at the new D-state, the fields a library call keeps *)
      vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
      d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
      (* the scratch blocks after the call (         the call may write a scratch payload) *)
      scratch_okA m' d' LA ->
      (* the representation after the call *)
      librep' m' d' (pws c) LA (NL ++ LBL) ->
      MemInvAo librep' hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv.

  (*         (the release path): the same close across an fpk call (a call that can free) *)
  Definition minvc_close_callLO_fpk_stmt : Prop :=
    forall (librep' : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
           (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL NL : list ablk3) (errv : word) (sp : Z) (X : Z -> Prop),
      actx_siteA F -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
      (* the call's frame rule, and where X lies *)
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      call_X_okLO LA LBL X ->
      (* the call's post *)
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the model's side: V's record at the new D-state, the fields a library call keeps *)
      vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
      d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
      (* the scratch blocks after the call (         the call may write a scratch payload) *)
      scratch_okA m' d' LA ->
      (* the representation after the call *)
      librep' m' d' (pws c) LA (NL ++ LBL) ->
      MemInvAo librep' hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv.

  (* ------------------------------------------------------------------ *)
  (** ** the keeps across a call that keeps every client address outside X (A_sitesA's ZKeep, with X)   *)
  (* ------------------------------------------------------------------ *)
  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs).

  (** the arena chain reads only each block's 16-byte header *)
  Lemma arena_chain_keepHA : forall m m' head ar LA,
    (forall b x, In b LA -> 16 <= ab3_size b -> ab3_addr b <= x < ab3_addr b + 16 -> rd_keep m m' x) ->
    arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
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
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : PStateA)
              (LA LBL : list ablk3) (sp : Z) (m m' : mem) (X : Z -> Prop).
    Hypothesis AOK : actx_siteA F.
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m.
    Hypothesis SPL : ac_lo F <= sp.
    Hypothesis ZP : forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
    Hypothesis XOK : call_X_okLO LA LBL X.

    Lemma xkeep_of : forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a -> rd_keep m m' a.
    Proof.
      intros a Ha HC NX. destruct (ZP a Ha HC NX) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption.
    Qed.

    (** a library block's address range, from the heap *)
    Lemma xblk_range : forall b, In b (ac_lb F ++ LA ++ LBL) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b) /\ 1 <= ab3_size b
      /\ ab3_addr b + ab3_size b <= ATOP.
    Proof. intros b Hb. exact (blkA_range AI _ _ _ F LA LBL m b HP Hb). Qed.

    (** where X lies: below ATOP, outside the shadow region, and (in the image) only the hook's counters *)
    Lemma x_place : forall a, X a ->
      ((exists b, In b (lib_arenaA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
       \/ (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
       \/ (exists b, In b (scr_tailA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))).
    Proof.
      intros a Xa. destruct (XOK a Xa) as [(b & Hb & Hr)|[Hh|[(b & Hb & Hr)|(b & Hb & Hr)]]];
        [left| right; left; exact Hh| right; right; left| right; right; right].
      - exists b. split; [exact Hb|]. split; [exact Hr|].
        apply (proj1 (xblk_range b ltac:(apply in_or_app; right; apply in_or_app; left;
                                           rewrite (lib_scr_tailA LA); apply in_or_app; left; exact Hb))).
      - exists b. split; [exact Hb|]. split; [exact Hr|].
        apply (proj1 (xblk_range b ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb))).
      - exists b. split; [exact Hb|]. split; [exact Hr|].
        apply (proj1 (xblk_range b ltac:(apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact Hb))).
    Qed.

    Lemma x_lt_atop : forall a, X a -> a < ATOP.
    Proof.
      intros a Xa. pose proof (@ATOP_lo rc).
      destruct (x_place a Xa) as [(b & Hb & Hr & BK)|[Hh|[(b & Hb & Hr & BK)|(b & Hb & Hr & BK)]]].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK. lia.
    Qed.

    Lemma x_not_shadow : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a').
    Proof.
      intros a' Ha Xa. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (x_place _ Xa) as [(b & Hb & Hr & BK)|[Hh|[(b & Hb & Hr & BK)|(b & Hb & Hr & BK)]]].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. unfold SHB in SR. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia.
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
      intros Xa. destruct (x_place x Xa) as [(b & Hb & Hr & BK)|[Hh|[(b & Hb & Hr & BK)|(b & Hb & Hr & BK)]]];
        [| exact (NH Hh)| |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia.
    Qed.

    Lemma xkeep_sh : forall a', ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a'
                                \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
      rd_keep m m' (shadow_of a').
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
    Lemma xkeep_blk_ne : forall b x, In b (ac_lb F ++ LA ++ LBL) ->
      (forall b', In b' (lib_arenaA LA) -> to_ablock b <> to_ablock b') ->
      (forall b', In b' LBL -> to_ablock b <> to_ablock b') ->
      (forall b', In b' (scr_tailA LA) -> to_ablock b <> to_ablock b') ->
      ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x.
    Proof.
      intros [[p A] k] x Hb NL NLB NLS Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      apply xkeep_of; [pose proof (@ATOP_hi rc); lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (x_place x Xa) as [(b' & Hb' & Hr' & BK')|[Hh|[(b' & Hb' & Hr' & BK')|(b' & Hb' & Hr' & BK')]]].
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left.
          rewrite (lib_scr_tailA LA). apply in_or_app; left; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN'
                      (NL b' Hb')) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; right; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN'
                      (NLB b' Hb')) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left. apply In_scr_tailA. exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN'
                      (NLS b' Hb')) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
    Qed.

    (** a block's 16-byte header (the arena chain's cells): X lies past it in its own block, apart from the others *)
    Lemma xkeep_hdr : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + 16 ->
      ab3_addr b + 16 <= ab3_addr b + ab3_size b ->
      (forall b', In b' LBL -> to_ablock b <> to_ablock b') -> rd_keep m m' x.
    Proof.
      intros [[p A] k] x Hb Hx HS NLB. unfold ab3_addr, ab3_size in Hx, HS. cbn [fst snd] in Hx, HS.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      apply xkeep_of; [pose proof (@ATOP_hi rc); lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (x_place x Xa) as [(b' & Hb' & Hr' & BK')|[Hh|[(b' & Hb' & Hr' & BK')|(b' & Hb' & Hr' & BK')]]].
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left.
          rewrite (lib_scr_tailA LA). apply in_or_app; left; exact Hb'. }
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'.
        destruct (Z.eq_dec A A') as [EA|NEA]; [subst A'; lia|].
        assert (NEb : to_ablock (p, A, k) <> to_ablock (p', A', k')) by (unfold to_ablock; intros E; injection E; intros; lia).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN' NEb) as DJ.
        cbn in DJ. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; right; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN'
                      (NLB b' Hb')) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left. apply In_scr_tailA. exact Hb'. }
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'.
        destruct (Z.eq_dec A A') as [EA|NEA]; [subst A'; lia|].
        assert (NEb : to_ablock (p, A, k) <> to_ablock (p', A', k')) by (unfold to_ablock; intros E; injection E; intros; lia).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN' NEb) as DJ.
        cbn in DJ. lia.
    Qed.
  End XKeepA.

  (** PenvKeepA.penvA_m_keepA with the client image keeps narrowed to the two ranges penvA_m reads bytes of (the stack
      guard's cell and the R segment's strings): a call that bumps the hook's counters (client image too) keeps penvA_m *)
  Lemma penvA_m_keepXA : forall m m' L RNG st LB0 L' RNG' st' LB',
    (forall a, (AddrAU.d___stack_chk_guard <= a < AddrAU.d___stack_chk_guard + 8 \/ AddrAU.seg0_lo <= a < (AddrAU.seg0_hi + 0x1000)) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a', (exists iv, In iv CI /\ fst iv <= a' < snd iv) ->
       m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
       /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)) ->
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
        apply (proj1 (KSH RSTDOUT_BUF (RSTDOUT_BUF + 1024) s0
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

  Lemma scr3_tailA : forall (LA0 : list ablk3) b4 b3 b2 b1, scr_tailA (LA0 ++ [b4; b3; b2; b1]) = [b3; b2; b1].
  Proof.
    intros LA0 b4 b3 b2 b1. unfold scr_tailA. rewrite length_app. cbn [length].
    replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
    rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. reflexivity.
  Qed.

  Lemma minvc_close_callLO_fpk : minvc_close_callLO_fpk_stmt.
  Proof.
    unfold minvc_close_callLO_fpk_stmt.
    intros librep' F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X AOK MO SPL SPS FPLE ZP XOK HP' SOE AEF' MI' RT' ST'
           REL' WF' EAR ET EP EC SCR' LR'.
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
    assert (NHK : forall x, AddrAU.img_lo <= x < AddrAU.d_fa_n \/ (AddrAU.d_fa_n + 0x4) <= x < AddrAU.d_tramp_armed + 8 \/ AddrAU.d_tramp_armed + 12 <= x ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x).
    { intros x Hx Hh. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    assert (XPL : forall a, X a ->
              ((exists b, In b (lib_arenaA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b
                          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
               \/ (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b
                             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
               \/ (exists b, In b (scr_tailA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b
                             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))))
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
      intros Xa. destruct (XPL x Xa) as [(b' & Hb' & Hr' & BK')|[Hh|[(b' & Hb' & Hr' & BK')|(b' & Hb' & Hr' & BK')]]].
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left.
          rewrite (lib_scr_tailA LA). apply in_or_app; left; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL IN'
                      ltac:(destruct b' as [[??]?]; discriminate)) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; right; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL IN'
                      ltac:(destruct b' as [[??]?]; discriminate)) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left. apply In_scr_tailA. exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL IN'
                      ltac:(destruct b' as [[??]?]; discriminate)) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact V|].
      intros x Hx. rewrite vcells_size in Hx. apply KV. unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* the input buffer's block and the scratch blocks are not library-arena blocks *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NBUF : forall b', In b' (lib_arenaA LA) -> to_ablock (ac_buf F) <> to_ablock b').
    { intros b' Hb'. unfold LBa in ND. rewrite map_app, <- app_assoc in ND.
      eapply nodup_app_neq; [exact ND| apply in_map; exact INB|].
      apply in_or_app; left. apply in_map. apply in_or_app; left. apply In_lib_arenaA. exact Hb'. }
    assert (NBUFL : forall b', In b' LBL -> to_ablock (ac_buf F) <> to_ablock b').
    { intros b' Hb'. unfold LBa in ND. rewrite map_app, <- app_assoc in ND.
      eapply nodup_app_neq; [exact ND| apply in_map; exact INB|].
      apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb'. }
    (*          the arena's blocks and LBL's are distinct (the heap list's NoDup) *)
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL -> to_ablock b1 <> to_ablock b2).
    { intros b1 b2 H1 H2. pose proof ND as ND2. unfold LBa in ND2. apply NoDup_app_remove_r in ND2.
      rewrite !map_app in ND2. apply NoDup_app_remove_l in ND2.
      eapply nodup_app_neq; [exact ND2| apply in_map; exact H1| apply in_map; exact H2]. }
    assert (NBUFS : forall b', In b' (scr_tailA LA) -> to_ablock (ac_buf F) <> to_ablock b').
    { intros b' Hb'. unfold LBa in ND. rewrite map_app, <- app_assoc in ND.
      eapply nodup_app_neq; [exact ND| apply in_map; exact INB|].
      apply in_or_app; left. apply in_map. apply in_or_app; left. apply In_scr_tailA. exact Hb'. }
    assert (KBUF : forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> rd_keep m m' x).
    { intros x Hx. eapply xkeep_blk_ne; try eassumption. apply in_or_app; left; exact INB. }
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
      eapply xkeep_hdr; try eassumption;
        [apply in_or_app; right; apply in_or_app; left; exact Hb| lia| intros b' Hb'; exact (LALBL b b' Hb Hb')]. }
    split.
    { (*          the scratch blocks after the call are the caller's (a call may write sc_out) *)
      exact SCR'. }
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
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia|]. apply NHK.
        unfold RAUXV_CELL in *. lia.
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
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
        intros Xa. destruct (XPL a Xa) as [(b' & Hb' & Hr' & BK')|[Hh|[(b' & Hb' & Hr' & BK')|(b' & Hb' & Hr' & BK')]]].
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK'. lia.
        * exact (NHK a ltac:(unfold PAEF_BLOCK in *; lia) Hh).
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK'. lia.
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK'. lia.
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
  Lemma minvc_close_callLO : minvc_close_callLO_stmt.
  Proof.
    unfold minvc_close_callLO_stmt. intros librep' F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X AOK MO SPL SPS FPLE.
    exact (minvc_close_callLO_fpk librep' F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X AOK MO SPL SPS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE)).
  Qed.
End PendGA.
