(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                      (                        , A_refileIP's import closure; api r2         , lps         ): the AU KIT
                                = the RELABEL (                                      ) of            's placed ASan r2
   D17b/DUA/Tr2/Sp/A_pendGOA.v (0 replay lines). By hand, after the tool's REVIEW lines: ACI_BUFH / ACI_RSEG spelled as the
   placed AU A_refileIG / A_pendGA (the d_stdin__buf bound by addr!, the AU canonical page range
   [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000)); the ASan header's image literal dropped. Same names otherwise.
   The ASan header follows. *)
(*                        (              import chain,                  ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Sp/A_pendGOA.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Sp/A_pendGOA.v (0 replay
   lines; relabel renamed             -> d_tramp_armed by content), with the two Section-hypothesis hand rows spelled as
                's A_refileOA 475b9511 and A_pendGA: ACI_BUFH's bound d_stdin__buf + 0x20 and ACI_RSEG's page bound
   (relabel_a1 had written Allocator::ReInitialize + 0x170). Same names. *)
(* reloc14 a40e5593a29dcd4cc37c75d9cfda1476 *)
(*         (ASan arm 20's re-file after inflate, r0           ,          ): THE CLOSE across a library call that also
   writes sc_out's scratch payload (inflate() and deflate() write their output there: dsl.c passes next_out = sc_out).
   A copy of        's A_pendGLA.minvc_close_callLA (       's A_pendGA with the LBL clause) with these changes:
   - X may also lie in the output run [outp, outp + ocap) ([call_X_okOA]); the run is sc_out's payload, read from
     AddrAU.d_sc_out, at most its 16384 bytes, and the call leaves a run of any bytes there (         's        two
     lines for refileOS r2: `0 <= outp < 2^64` and `exists jo, rw_cells m' outp [CB (Z.to_nat ocap) jo]`);
   - the keeps take X inside any block of LA past its header ([call_X_okSA], the run folded into sc_out's block);
   - scratch_okA after the call: sc_in's and sc_dict's payloads and the four pointer cells kept, sc_out's payload the
     call's run followed by the kept rest;
   - the table may change (inflate's header write-back): the premise is the four scratch flags, not d_t d' = d_t d.
   The rest of the proof is A_pendGLA's word for word; its arena_chain_keepHA, scr3_tailA and penvA_m_keepXA are
   cited from there.        's refileOS (deflate's output) can close with the same lemma. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_sitesA A_zallocA PenvKeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA A_pendGLA AFpZoneA.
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

Section PendGOA.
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
  (** where a call's written set X may lie: A_pendGLA's call_X_okLA, or the output run [outp, outp + ocap) *)
  Definition call_X_okOA (LA LBL : list ablk3) (outp ocap : Z) (X : Z -> Prop) : Prop :=
    forall a, X a ->
      (outp <= a < outp + ocap)
      \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b)
      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
      \/ (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
  (** the same, with the output run's block folded in: X lies in a block of LA past its header (the keeps below) *)
  Definition call_X_okSA (LA LBL : list ablk3) (X : Z -> Prop) : Prop :=
    forall a, X a ->
      (exists b, In b LA /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b)
      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
      \/ (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b).

  (** THE CLOSE: A_pendGLA.minvc_close_callLA_stmt with X widened by the output run [outp, outp + ocap): sc_out's
      scratch payload (the pointer dsl.c passes as next_out, read from AddrAU.d_sc_out), at most its 16384 bytes, and a
      run of any bytes there after the call (scratch_okA keeps any bytes; the rest of the payload is kept) *)
  Definition minvc_close_call_outA_stmt : Prop :=
    forall (librep' : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
           (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL NL : list ablk3) (errv : word) (sp : Z) (X : Z -> Prop) (outp ocap : Z),
      actx_siteA F -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
      (* the call's frame rule, and where X lies *)
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      call_X_okOA LA LBL outp ocap X ->
      (* the output run: sc_out's payload, and its bytes after the call *)
      rw_cells psegs m AddrAU.d_sc_out [C8 (wz outp)] -> 0 <= outp < 2^64 -> 0 <= ocap <= 16384 ->
      (exists jo, rw_cells psegs m' outp [CB (Z.to_nat ocap) jo]) ->
      (* the call's post *)
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the model's side: V's record at the new D-state, the fields a library call keeps *)
      vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
      (* the table may change (inflate's header write-back), but not the four scratch flags *)
      d_arena d' = d_arena d -> zt_in_ok (d_t d') = zt_in_ok (d_t d) -> zt_out_ok (d_t d') = zt_out_ok (d_t d) ->
      zt_dict_ok (d_t d') = zt_dict_ok (d_t d) -> zt_win_ok (d_t d') = zt_win_ok (d_t d) ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
      (* the representation after the call *)
      librep' m' d' (pws c) LA (NL ++ LBL) ->
      MemInvAo librep' hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv.

  (*         (the release path): the same close across an fpk call (a call that can free) *)
  Definition minvc_close_call_outA_fpk_stmt : Prop :=
    forall (librep' : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
           (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL NL : list ablk3) (errv : word) (sp : Z) (X : Z -> Prop) (outp ocap : Z),
      actx_siteA F -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
      (* the call's frame rule, and where X lies *)
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      call_X_okOA LA LBL outp ocap X ->
      (* the output run: sc_out's payload, and its bytes after the call *)
      rw_cells psegs m AddrAU.d_sc_out [C8 (wz outp)] -> 0 <= outp < 2^64 -> 0 <= ocap <= 16384 ->
      (exists jo, rw_cells psegs m' outp [CB (Z.to_nat ocap) jo]) ->
      (* the call's post *)
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the model's side: V's record at the new D-state, the fields a library call keeps *)
      vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
      (* the table may change (inflate's header write-back), but not the four scratch flags *)
      d_arena d' = d_arena d -> zt_in_ok (d_t d') = zt_in_ok (d_t d) -> zt_out_ok (d_t d') = zt_out_ok (d_t d) ->
      zt_dict_ok (d_t d') = zt_dict_ok (d_t d) -> zt_win_ok (d_t d') = zt_win_ok (d_t d) ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
      (* the representation after the call *)
      librep' m' d' (pws c) LA (NL ++ LBL) ->
      MemInvAo librep' hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv.

  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs).

  Section XKeepOA.
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : PStateA)
              (LA LBL : list ablk3) (sp : Z) (m m' : mem) (X : Z -> Prop).
    Hypothesis AOK : actx_siteA F.
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m.
    Hypothesis SPL : ac_lo F <= sp.
    Hypothesis ZP : forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
    Hypothesis XOK : call_X_okSA LA LBL X.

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
      ((exists b, In b LA /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
       \/ (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))).
    Proof.
      intros a Xa. destruct (XOK a Xa) as [(b & Hb & Hr)|[Hh|(b & Hb & Hr)]]; [left| right; left; exact Hh| right; right].
      - exists b. split; [exact Hb|]. split; [exact Hr|].
        apply (proj1 (xblk_range b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))).
      - exists b. split; [exact Hb|]. split; [exact Hr|].
        apply (proj1 (xblk_range b ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb))).
    Qed.

    Lemma x_lt_atop : forall a, X a -> a < ATOP.
    Proof.
      intros a Xa. pose proof (@ATOP_lo rc). destruct (x_place a Xa) as [(b & Hb & Hr & BK)|[Hh|(b & Hb & Hr & BK)]].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK. lia.
    Qed.

    Lemma x_not_shadow : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a').
    Proof.
      intros a' Ha Xa. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (x_place _ Xa) as [(b & Hb & Hr & BK)|[Hh|(b & Hb & Hr & BK)]].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. unfold SHB in SR. lia.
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
      intros Xa. destruct (x_place x Xa) as [(b & Hb & Hr & BK)|[Hh|(b & Hb & Hr & BK)]]; [| exact (NH Hh)|].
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
      (forall b', In b' LA -> to_ablock b <> to_ablock b') ->
      (forall b', In b' LBL -> to_ablock b <> to_ablock b') ->
      ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x.
    Proof.
      intros [[p A] k] x Hb NL NLB Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      apply xkeep_of; [pose proof (@ATOP_hi rc); lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (x_place x Xa) as [(b' & Hb' & Hr' & BK')|[Hh|(b' & Hb' & Hr' & BK')]].
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left. exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN'
                      (NL b' Hb')) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; right; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN'
                      (NLB b' Hb')) as DJ.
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
      intros Xa. destruct (x_place x Xa) as [(b' & Hb' & Hr' & BK')|[Hh|(b' & Hb' & Hr' & BK')]].
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left. exact Hb'. }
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
    Qed.
  End XKeepOA.

  Lemma minvc_close_call_outA_fpk : minvc_close_call_outA_fpk_stmt.
  Proof.
    unfold minvc_close_call_outA_fpk_stmt.
    intros librep' F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X outp ocap AOK MO SPL SPS FPLE ZP XOK OUTP OUTR OC OUTW
           HP' SOE AEF' MI' RT' ST' REL' WF' EAR ET1 ET2 ET3 ET4 EP EC LR'.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the output run is sc_out's payload: the pointer cell holds A2 + 16 *)
    pose proof SCR as (ST1 & ST2 & ST3 & ST4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & SC1 & SC2 & SC3 & SC4 & SJ1 & SJ2 & SJ3).
    assert (TL3 : scr_tailA LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)])
      by (rewrite ELA; apply A_pendGLA.scr3_tailA).
    assert (INO : In (p2, A2, 16400) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
    assert (INOL : In (p2, A2, 16400) LA) by (apply In_scr_tailA; exact INO).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INOL)) as (BKO & _ & BOT).
    unfold ab3_addr, ab3_size in BOT. cbn [fst snd] in BOT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ab3_addr, ab3_size in BKO. cbn [fst snd] in BKO.
    assert (EO : outp = A2 + 16).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_C8_eqHA m _ _ _ OUTP SC2) as E.
      apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E.
      change (bv_modulus 64) with (2 ^ 64) in E. rewrite !Z.mod_small in E by lia. exact E. }
    assert (XOKS : call_X_okSA LA LBL X).
    { intros a Xa. destruct (XOK a Xa) as [Ho|[(b & Hb & Hr)|[Hh|(b & Hb & Hr)]]].
      - left. exists (p2, A2, 16400). split; [exact INOL|]. unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - left. exists b. split; [apply In_lib_arenaA; exact Hb| exact Hr].
      - right; left; exact Hh.
      - right; right. exists b. auto. }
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
              ((exists b, In b LA /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b
                          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
               \/ (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b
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
      intros Xa. destruct (XPL x Xa) as [(b' & Hb' & Hr' & BK')|[Hh|(b' & Hb' & Hr' & BK')]].
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left. exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL IN'
                      ltac:(destruct b' as [[??]?]; discriminate)) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; right; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL IN'
                      ltac:(destruct b' as [[??]?]; discriminate)) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact V|].
      intros x Hx. rewrite vcells_size in Hx. apply KV. unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* the input buffer's block and the scratch blocks are not library-arena blocks *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NBUF : forall b', In b' LA -> to_ablock (ac_buf F) <> to_ablock b').
    { intros b' Hb'. unfold LBa in ND. rewrite map_app, <- app_assoc in ND.
      eapply nodup_app_neq; [exact ND| apply in_map; exact INB|].
      apply in_or_app; left. apply in_map. apply in_or_app; left. exact Hb'. }
    assert (NBUFL : forall b', In b' LBL -> to_ablock (ac_buf F) <> to_ablock b').
    { intros b' Hb'. unfold LBa in ND. rewrite map_app, <- app_assoc in ND.
      eapply nodup_app_neq; [exact ND| apply in_map; exact INB|].
      apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb'. }
    (*          the arena's blocks and LBL's are distinct (the heap list's NoDup) *)
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL -> to_ablock b1 <> to_ablock b2).
    { intros b1 b2 H1 H2. pose proof ND as ND2. unfold LBa in ND2. apply NoDup_app_remove_r in ND2.
      rewrite !map_app in ND2. apply NoDup_app_remove_l in ND2.
      eapply nodup_app_neq; [exact ND2| apply in_map; exact H1| apply in_map; exact H2]. }
    assert (KBUF : forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> rd_keep m m' x).
    { intros x Hx. eapply xkeep_blk_ne; try eassumption. apply in_or_app; left; exact INB. }
    (* a scratch block's byte outside the output run: no part of X (the run is the only part of X in a scratch block) *)
    assert (KSCR : forall b x, In b (scr_tailA LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
                   ~ (outp <= x < outp + ocap) -> rd_keep m m' x).
    { intros [[pb Ab] kb] x Hb Hx NO. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (INb : In (pb, Ab, kb) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact Hb).
      assert (IN : In (to_ablock (pb, Ab, kb)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact INb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      eapply xkeep_of; try eassumption; [lia| right; right; left; exists (to_ablock (pb, Ab, kb)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (XOK x Xa) as [Ho|[(b' & Hb' & Hr')|[Hh|(b' & Hb' & Hr')]]].
      - exact (NO Ho).
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. exact Hb'. }
        assert (NE : to_ablock (pb, Ab, kb) <> to_ablock b').
        { eapply (scr_neqA AI); [exact HP| exact Hb|].
          apply in_or_app; left. apply in_map. apply in_or_app; right; apply in_or_app; left; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN' NE) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia.
      - assert (IN' : In (to_ablock b') (LBa F LA LBL)).
        { apply in_or_app; left; apply in_map. apply in_or_app; right; apply in_or_app; right; exact Hb'. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN'
                      (LALBL _ b' (In_scr_tailA _ _ Hb) Hb')) as DJ.
        destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia. }
    (* the other two scratch blocks are apart from sc_out's (their sizes differ, so they are other blocks) *)
    assert (SDJ : forall pb Ab kb, In (pb, Ab, kb) (scr_tailA LA) -> kb <> 16400 -> Ab + kb <= A2 \/ A2 + 16400 <= Ab).
    { intros pb Ab kb Hb NK.
      assert (IN1 : In (to_ablock (pb, Ab, kb)) (LBa F LA LBL))
        by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact Hb).
      assert (IN2 : In (to_ablock (p2, A2, 16400)) (LBa F LA LBL))
        by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; exact INOL).
      assert (NE : to_ablock (pb, Ab, kb) <> to_ablock (p2, A2, 16400)) by (unfold to_ablock; intros E; injection E; intros; lia).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NE) as DJ.
      cbn in DJ. lia. }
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
    { rewrite EAR. eapply A_pendGLA.arena_chain_keepHA; [| exact CH]. intros b x Hb HS Hx.
      eapply xkeep_hdr; try eassumption;
        [apply in_or_app; right; apply in_or_app; left; exact Hb| lia| intros b' Hb'; exact (LALBL b b' Hb Hb')]. }
    split.
    { assert (KG : forall A0 cs, rw_cells psegs m A0 cs -> AddrAU.d_fa_n + 4 <= A0 ->
                   A0 + Z.of_nat (cells_size cs) <= AddrAU.d_tramp_armed + 8 -> rw_cells psegs m' A0 cs).
      { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
        pose proof ACI_DSLC as (iv & IN & IL & IH). intros x Hx.
        apply (KI iv x IN); [unfold A_DSLC_LO, A_DSLC_HI in *; lia|].
        apply NHK. lia. }
      assert (E1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
      assert (E2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
      assert (E3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
      (* sc_out's payload after the call: the call's run of ocap bytes, then the rest of the old payload, kept *)
      destruct OUTW as (jo & OW). rewrite EO in OW.
      set (k1 := Z.to_nat ocap) in OW |- *. set (k2 := Z.to_nat (16384 - ocap)).
      assert (OK1 : Z.of_nat k1 = ocap) by (unfold k1; apply Z2Nat.id; lia).
      assert (OK2 : Z.of_nat k2 = 16384 - ocap) by (unfold k2; apply Z2Nat.id; lia).
      assert (K12 : (k1 + (k2 + 0))%nat = 16384%nat).
      { apply Nat2Z.inj. rewrite !Nat2Z.inj_add, OK1, OK2, E2. cbn [Z.of_nat]. lia. }
      pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j2 [] [k1; k2] SJ2 K12) as SP.
      cbn [app mk_CB_cells] in SP.
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m (A2 + 16)
                      [CB k1 (firstn k1 j2)] [CB k2 (firstn k2 (skipn k1 j2))])) in SP.
      destruct SP as [_ SP2]. cbn [cells_size csize] in SP2. rewrite Nat.add_0_r, OK1 in SP2.
      assert (SP2' : rw_cells psegs m' (A2 + 16 + ocap) [CB k2 (firstn k2 (skipn k1 j2))]).
      { apply (A_sitesA.cb_keepA m m'); [exact SP2|]. intros x Hx. rewrite OK2 in Hx.
        apply (KSCR (p2, A2, 16400) x INO); [unfold ab3_addr, ab3_size; cbn [fst snd]; lia| lia]. }
      assert (OW2 : rw_cells psegs m' (A2 + 16) ([CB k1 jo] ++ [CB k2 (firstn k2 (skipn k1 j2))])).
      { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m' (A2 + 16)
                        [CB k1 jo] [CB k2 (firstn k2 (skipn k1 j2))])).
        split; [exact OW|]. cbn [cells_size csize]. rewrite Nat.add_0_r, OK1. exact SP2'. }
      pose proof (rw_cells_merge psegs m' (A2 + 16) [] ([CB k1 jo] ++ [CB k2 (firstn k2 (skipn k1 j2))]) [] OW2) as MG.
      cbn [app] in MG.
      assert (SZ : cells_size [CB k1 jo; CB k2 (firstn k2 (skipn k1 j2))] = 16384%nat)
        by (cbn [cells_size csize]; exact K12).
      rewrite SZ in MG.
      unfold scratch_okA. rewrite ET1, ET2, ET3, ET4. split; [exact ST1|]. split; [exact ST2|]. split; [exact ST3|].
      split; [exact ST4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, (cells_bytes [CB k1 jo; CB k2 (firstn k2 (skipn k1 j2))]), j3.
      split; [exact ELA|].
      split; [apply KG; [exact SC1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact SC2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact SC3| cbn; lia| cbn; lia]|]. split; [apply KG; [exact SC4| cbn; lia| cbn; lia]|].
      split; [| split; [exact MG|]].
      - apply (A_sitesA.cb_keepA m m'); [exact SJ1|]. intros x Hx. rewrite E1 in Hx.
        assert (IN1 : In (p1, A1, 8208) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
        destruct (SDJ p1 A1 8208 IN1 ltac:(lia)) as [D|D];
          (apply (KSCR (p1, A1, 8208) x IN1); [unfold ab3_addr, ab3_size; cbn [fst snd]; lia| lia]).
      - apply (A_sitesA.cb_keepA m m'); [exact SJ3|]. intros x Hx. rewrite E3 in Hx.
        assert (IN3 : In (p3, A3, 32784) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
        destruct (SDJ p3 A3 32784 IN3 ltac:(lia)) as [D|D];
          (apply (KSCR (p3, A3, 32784) x IN3); [unfold ab3_addr, ab3_size; cbn [fst snd]; lia| lia]). }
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
    - eapply (A_pendGLA.penvA_m_keepXA AI ACI_BUFH ACI_RSEG m m'); [| | exact HP| exact HP'| exact PENm].
      + intros a Ha.
        assert (HC : exists iv, In iv CI /\ fst iv <= a < snd iv).
        { destruct Ha as [Ha|Ha].
          - destruct ACI_SSP as (iv & IN & L & H). exists iv. split; [exact IN| lia].
          - destruct ACI_RSEG as (iv & IN & L & H). exists iv. split; [exact IN| lia]. }
        apply ZP; [lia| right; left; exact HC|].
        intros Xa. destruct (XPL a Xa) as [(b' & Hb' & Hr' & BK')|[Hh|(b' & Hb' & Hr' & BK')]].
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK'. lia.
        * exact (NHK a ltac:(unfold PAEF_BLOCK in *; lia) Hh).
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
  Lemma minvc_close_call_outA : minvc_close_call_outA_stmt.
  Proof.
    unfold minvc_close_call_outA_stmt. intros librep' F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X outp ocap AOK MO SPL SPS FPLE.
    exact (minvc_close_call_outA_fpk librep' F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X outp ocap AOK MO SPL SPS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE)).
  Qed.
End PendGOA.
