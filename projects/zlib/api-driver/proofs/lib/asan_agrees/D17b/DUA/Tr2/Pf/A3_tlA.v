(*                      (api r2         , ASan pin         , lps         ): D17b/DUA/Tr2/Pf/A3_tlA.v = ARM 3's TAIL on the
   r2 ASan target_run, for row A_A03's proof. Base:            relabel/e11 D17b/DUA/Tr2/Sp/A3_tlA.v (the 11-15        
   D17b/DUA/Sp/A3_tlA.v r1, replay-free, relabelled and repathed), FITTED to r2 by hand to my r2 walk rows
   (Pf/A_A03_rows, published         ):
   - the 11-15 rows A3_segA.a3A_n1 / n2 / d / h0 are replaced by mine; V is in s10 on r2 and s6 .. s11 are ArmStmtA r2's
     arm_regsA words (s6 = SHB, s7 = the fake frame's shadow, s9 = V + 576, s11 = V + 192), s8 = the stream;
   - r2's frame words: the op index in the scratch word 424 (11-15: 496), the shadow base in 456 (11-15: 512); the
     plain flag in the scratch word 168 and the strategy in 248 (r2's a3A_n1 / n2 read them for the note);
   - the entry registers are r2's (A_A03_rows.a3A_z's two continuations): s3 / s4 = (strategy, window bits) or
     (window bits, op index) by the flag, s5 = the level, s6 = the memory level;
   - the two ends' register files are r2's: rc 0 at the accounting piece target_run+0x2adc with s4 = the op index
     and s6 = SHB (A_tr_closeA.arm_selfQ8A's form), rc 1 back from note_msg at target_run+0x38cc with s3 = the op
     index and s6 = SHB (arm_selfQ3A's form); s8 free at both.
   Nothing else of the base's proof is changed. The base's header follows.
   r1 = r0          OVER THE CONTRACT SET r4 (          ): NO STATEMENT CHANGED; the hput site's new bullet
   `sp <= ac_sp F - 32` (`clear - ESPn; lia`) right after the frame's equation.
   r0 (      ,                 ,           ; G2, ORIG_T asan, piece 3: arm 3).
   Orig/DUA/Sp/A3_tlA.v: ARM 3 [def_new]'s TAIL ON THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run):
   op_def_new from its library call on, the port of the patched                            (which has no Orig twin)
   over MY segments (A3_segA) in target_run's own frame (sp = s1 = ac_s1 F), in the idiom of       's Orig
   A_copyTA.copy_tail_genA. AT THE CONCRETE LIBRARY REPRESENTATION (LibRepA.librepA over ZdRepA / ZiRepA / ZtRepA,
   hp = LibRepA.hpA), as my kit A38_kitA.
   At deflateInit2_'s entry (plain: after deflateInit_'s seven instructions, walked in A3_segA.a3A_z), after the
   choices, the flag and the inlined dsl_zalloc: the opened invariant at the grown arena list (the new block at its
   head, a fresh z_stream at its payload), the representation before the grant. The walk:
   - the call: deflateInit2_ (A_d2wStmt.deflateInit2_stmtA), at (15, 8, 0) when plain;
   - a3A_n2 / a3A_n1, the note "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n";
   - Z_OK: A_pendCloseA.pend_closeA_fpk, the note at the pending library, a3A_d, dsl_hput (A_hputLS), a3A_h0: the
     machine at target_run + 0x2b94 (the rc 0 accounting piece), result DSL_OK;
   - otherwise: plain_closeA_fpk, the note at the library form librepQdA (the msg cell's word kept), a3A_d, note_msg
     (A_notemsgS; A_zmsgA's string for ERR_MSG(Z_MEM_ERROR)): the machine back from note_msg at target_run + 0x3b7c
     (the rc 1 accounting piece) with s8 = THE STREAM, result DSL_LIBERR.
   THE TWO ENDS ARE CONTINUATION PREMISES (KOK, KERR) over ANY post Q: each gets       's A_tr_closeA.arm_endRA at the
   end's memory. The board        (2): the predicate for the second end (s8 free) is asked of       ; the top names
   the predicates, this text names none.
   DEFINITIONS OF THIS TEXT (the patched A_new3TA's, restated here by the     's        of         the patched tail
   is arm 3's helper text): dnew_line, dnew_kA, m3_cb, librepQdA (+ its frame and vm laws, minvo_lrA).
   A LITERAL TO NAME (the board        (2)): MSTR's string address is [a1115] here (the patched text has [a1115]):
   it is the address Orig/DUA/Sp/A_zmsgA.zmsg_memerrA is stated and proved at against the original image, and
   Orig/DUA/Sp/GlobShzImg2A.mstrTopA's. ACI_SSP / ACI_BUFH / ACI_RSEG are Orig/DUA/Sp/A_pendCloseA's, word for word. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit RtCellsA Callee6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA A_zallocA A_sitesA ShadowKitA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hputLS A_pendGA A_pendCloseA A_nsiteS A_nsiteSo A_notemsgS A_zmsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP ArmKitM1A ASpPres AFpZoneA A_tr_closeA ASpKitS A_copyTA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA A38_kitA AFrameWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A03_rows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
Local Notation PAi := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i.

(** the note's line (dsl.c "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n"): the patched A_new3TA's definition *)
Definition dnew_line (lv wb ml st pl rc : Z) : list Z :=
  DslBytes.s "def_new lvl="%string ++ sdecZ lv ++ DslBytes.s " wb="%string ++ sdecZ wb ++ DslBytes.s " ml="%string
  ++ sdecZ ml ++ DslBytes.s " st="%string ++ sdecZ st ++ DslBytes.s " plain="%string ++ sdecZ pl
  ++ DslBytes.s " rc="%string ++ sdecZ rc ++ DslZlib.nl.

Lemma dnew_line_lenA : forall lv wb ml st pl rc, 1 <= zlength (dnew_line lv wb ml st pl rc) <= 239.
Proof.
  intros lv wb ml st pl rc. unfold dnew_line, zlength, DslZlib.nl.
  pose proof (A_copyTA.sdecZ_lengthCT lv) as L1. pose proof (A_copyTA.sdecZ_lengthCT wb) as L2.
  pose proof (A_copyTA.sdecZ_lengthCT ml) as L3. pose proof (A_copyTA.sdecZ_lengthCT st) as L4.
  pose proof (A_copyTA.sdecZ_lengthCT pl) as L5. pose proof (A_copyTA.sdecZ_lengthCT rc) as L6.
  generalize dependent (sdecZ lv). generalize dependent (sdecZ wb). generalize dependent (sdecZ ml).
  generalize dependent (sdecZ st). generalize dependent (sdecZ pl). generalize dependent (sdecZ rc). intros.
  rewrite !length_app. cbn [Datatypes.length DslBytes.s String.length]. lia.
Qed.
Lemma dnew_line_bytesA : forall lv wb ml st pl rc, Forall (fun ch => 0 <= ch < 256) (dnew_line lv wb ml st pl rc).
Proof.
  intros lv wb ml st pl rc. unfold dnew_line, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Section New3TailA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation TR := ZtRepA.trepA.
  #[local] Abbreviation TF := ZtRepA.tfpA.
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation KILLDA := (@z_killD PStateA aptrA zkill_def zkill_inf).
  #[local] Abbreviation LIB := (librepA SD SI TR TF).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** op_def_new from its library call on (by conversion): the patched A_new3TA's definition *)
  Definition dnew_kA (plain : bool) (lv ml st wb0 : Z) : MD PStateA aptrA zt zobj Z :=
    let wb := if plain then 15 else wb0 in
    r <- zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => if plain
                      then Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) lv Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL
                             Z_DEFAULT_STRATEGY
                      else Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) lv Z_DEFLATED wb ml st) ;;
    let '(os, zr) := r in
    znote psa_so set_so_psa (dnew_line lv wb ml st (if plain then 1 else 0) (zr_rc zr)) ;;;
    match os with
    | Some ds =>
        if zr_rc zr =? Z_OK
        then (_ <- DslPrimD.dsl_hput DslZlib.Lz KILLDA K_DEF (Some (ZO_def (zr_strm zr) ds)) (wb + WB_BIAS) ;;
              DslPrimD.ret DSL_OK)
        else (ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa (zr_strm zr) ;;; DslPrimD.ret DSL_LIBERR)
    | None => ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa (zr_strm zr) ;;; DslPrimD.ret DSL_LIBERR
    end.

  (** *** the sites and laws the tail cites (the patched text's, at the Orig twins and the concrete representation) *)
  Hypothesis HPUT : A_hputLS.hput_siteLA_stmt SD SI TR TF hp AI glob_shzA zkill_def zkill_inf.
  Hypothesis NSITE_P : forall o pv n nb,
    A_nsiteS.note_siteA_stmt (A_hputLS.librepPendA SD SI TR TF o pv n nb) hp AI glob_shzA.
  Hypothesis NMSG_H : forall HA,
    A_notemsgS.note_msg_siteAo_stmt (librepAH SD SI TR TF HA) hp AI glob_shzA.
  Hypothesis TFP : TREP_FP_A TR TF.
  Hypothesis TAR : TREP_ARENA_A TR TF.
  Hypothesis PI : A_hputLS.PEND_INTRO_A SD SI TR TF.
  Hypothesis SDF : SREP_DEF_FRAME_A SD.
  Hypothesis SIF : SREP_INF_FRAME_A SI.
  Hypothesis TRF : TREP_FRAME_A TR TF.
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
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the call *)
  Hypothesis DW2 : A_d2wStmt.deflateInit2_stmtA AI RESV.
  (** the version string's first byte and its shadow *)
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.
  (** the message strm->msg points at after ERR_MSG(Z_MEM_ERROR): its shadow and window, the instance's global
      shadow. THE ADDRESS IS THE ORIGINAL IMAGE's: A_zmsgA.zmsg_memerrA's and GlobShzImg2A.mstrTopA's *)
  Hypothesis MSTR : forall m, mem_inv psegs m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.shz psegs m AddrA.d_zutil____str__6 20
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m AddrA.d_zutil____str__6 20.

  (** the library's vm law at a pinned header map (LibRepAP.lrx_vmA) *)
  Lemma LVM : forall HA m (d d' : DS) ps LA LBL, librepAx SD SI TR TF m d ps LA LBL HA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    librepAx SD SI TR TF m d' ps LA LBL HA.
  Proof.
    intros HA m d d' ps LA LBL LX EH ET EB _.
    exact (LibRepAP.lrx_vmA SD SI TR TF m d d' ps LA LBL HA LX EH ET EB).
  Qed.

  (** the init call's return address, by the plain flag (deflateInit_ jumps to deflateInit2_, which returns there) *)
  Definition m3_cb (plain : bool) : Z := if plain then A_A03_rows.A3_RET_I1 else A_A03_rows.A3_RET_I2.

  (** the library at a pinned header map with a failed z_stream's msg cell (q + 48) kept: the word ma, its shadow byte
      zero, inside an arena block (the patched A_new3TA's definition) *)
  Definition librepQdA (HA : Z -> option Z) (q ma : Z) (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop :=
    librepAH SD SI TR TF HA m d ps LA LBL /\ 0 <= q /\ q + 56 <= 2^47
    /\ rw_cells psegs m (q + 48) [C8 (wz ma)] /\ u8ro psegs m (shadow_of (q + 48)) [Z_to_bv 8 0]
    /\ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= q + 48 /\ q + 56 <= ab3_addr b + ab3_size b).

  (** its frame law, from the pinned library's *)
  Lemma librepQdA_frameA : forall HA q ma,
    (forall m m' d ps LA LBL, librepAH SD SI TR TF HA m d ps LA LBL ->
       (forall a, 0 <= a < 2^64 ->
          (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
           \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
          m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       arena_blocks_ofA d LA -> librepAH SD SI TR TF HA m' d ps LA LBL) ->
    forall m m' d ps LA LBL, librepQdA HA q ma m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librepQdA HA q ma m' d ps LA LBL.
  Proof.
    intros HA q ma LRH m m' d ps LA LBL (LR & Q0 & QH & C48 & S48 & (b & Hb & B1 & B2)) K AB.
    split; [exact (LRH m m' d ps LA LBL LR K AB)|]. split; [exact Q0|]. split; [exact QH|].
    split.
    { eapply A_hsiteA.rw_cells_agreeA; [exact C48|]. intros a Ha. cbn in Ha.
      refine (proj1 (K a _ _)); [lia| right; left; exists b; split; [exact Hb| lia]]. }
    split.
    { eapply A_zallocA.bytes_at_keep; [exact S48|]. intros i Hi. cbn in Hi. destruct i as [|i]; [| lia].
      rewrite Z.add_0_r. unfold Mem.mrd.
      assert (SR : 0 <= shadow_of (q + 48) < 2^64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      assert (KS : m' (Mem.wa (shadow_of (q + 48))) = m (Mem.wa (shadow_of (q + 48)))).
      { refine (proj1 (K (shadow_of (q + 48)) SR _)).
        right; right; right. exists (q + 48). split; [right; exists b; split; [exact Hb| lia]| reflexivity]. }
      rewrite KS. reflexivity. }
    exists b. split; [exact Hb|]. split; lia.
  Qed.

  Lemma librepQdA_vmA : forall HA q ma m (d d' : DS) ps LA LBL, librepQdA HA q ma m d ps LA LBL ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    librepQdA HA q ma m d' ps LA LBL.
  Proof.
    intros HA q ma m d d' ps LA LBL (LR & REST) EH ET EB EA. split; [| exact REST].
    exact (LVM HA m d d' ps LA LBL LR EH ET EB EA).
  Qed.

  (** MemInvAo at one library form carries to another that holds at the same state (its one librep conjunct) *)
  Lemma minvo_lrA : forall (l1 l2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG d s m c LA LBL errv,
    MemInvAo l1 hp AI glob_shzA F RNG d s m c LA LBL errv -> l2 m d (pws c) LA LBL ->
    MemInvAo l2 hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros l1 l2 F RNG d s m c LA LBL errv MO L2.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & REST). exact (conj V (conj REL (conj WF (conj CH (conj SCR
      (conj HP (conj L2 REST))))))).
  Qed.

  (** the note site at that library form *)
  Hypothesis NSITE_Qd : forall HA q ma, A_nsiteS.note_siteA_stmt (librepQdA HA q ma) hp AI glob_shzA.

  (** THE TAIL STATEMENT: at deflateInit2_'s entry in target_run's own frame (sp = s1 = ac_s1 F): the opened
      invariant at the grown arena list (at a fixed header map) and the representation before the grant; the new
      block holding a fresh z_stream; target_run's frame with the op index 3 in its word 424 (r2) and the fake frame's
      locals; the arm-level preservation and the model frame so far -> any post Q that holds at the two ends *)
  Definition new3_tail_stmtA : Prop :=
    forall (Q : Z * DS -> PStateA -> footprint -> machine_state -> Prop)
           (F : actxA) (RNG0 RNG : footprint) (d00 d0 d : DS)
           (s : PStateA) (m00 m : mem) (c : vmc) (pb : aptrA) (Ab : Z) (LA0 LBL : list ablk3) (errv : word)
           (HA : Z -> option Z) (k : Z) (plain : bool) (lv ml st wb0 : Z)
           (T : atrsA) (X : ascrA) (hv sn stw h2 : word) (fsv : list cell)
           (s0 x5 x6 x7 x18 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 -> fpk (ac_L F) RNG0 RNG ->
      MemInvAo (librepAH SD SI TR TF HA) hp AI glob_shzA F RNG d s m c ((pb, Ab, 128) :: LA0) LBL errv ->
      librepAx SD SI TR TF m d0 (pws c) LA0 LBL HA ->
      d_t d0 = d_t d -> d_h d0 = d_h d -> d_blocks d0 = d_blocks d ->
      (* the arm's room at its entry, the ticks and lines so far (k), the init's ticks and the two lines *)
      dinv d -> 0 < zlength (d_prog d) -> mf k d00 d -> 0 <= k -> arm_room d00 ->
      k + A_d2wStmt.D2W_TICKS + 2 <= ARM_TICKS_MAX ->
      presFA AI F (winArmA F) m00 m ->
      (* the parameters (op_def_new: level -2 .. 9, memLevel 0 .. 10, strategy 0 .. 5, ZArmsGen.wb_of: -15 .. 31) *)
      -2 <= lv <= 9 -> 0 <= ml <= 10 -> 0 <= st <= 5 -> -15 <= wb0 <= 31 ->
      (* the inlined dsl_zalloc's block, at the arena's head, holds a fresh z_stream *)
      rw_cells psegs m (Ab + 16) A_i2wStmt.fresh_zstreamA ->
      (* target_run's frame (r2: its scratch words 424 / 168 / 248 hold the op index, the plain flag and the
         strategy) and the fake frame's locals *)
      cells_size fsv = 104%nat -> aframeA F T X hv sn stw h2 fsv m -> afkA F m -> ax_424 X = 3 ->
      ax_168 X = (if plain then 1 else 0) -> ax_248 X = st ->
      frm0 fc ->
      (* the allocator's reserve *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      (* THE TWO ENDS (r2). KOK: at the rc 0 accounting piece (target_run + 0x2adc) with s4 = the op index, s6 = SHB,
         s8 free; KERR: back from note_msg at the rc 1 accounting piece (target_run + 0x38cc) with s3 = the op index,
         s6 = SHB and s8 = whatever the arm left there (the stream) *)
      (forall (RNGe : footprint) (de : DS) (se : PStateA) (me : mem) (FRe : bvmap 5 word) (fce : bv 32)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 : word),
         A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG0 d00 m00 T X hv sn stw h2 fsv de se RNGe me fce ->
         Q (DSL_OK, de) se RNGe
           (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                    y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz 3) y21 (wz SHB) (wz (shadow_of (ac_fr F))) y24
                    (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
               FRe (wz A_A03_rows.A3_ACC0) fce None me (seg_rom psegs))) ->
      (forall (RNGe : footprint) (de : DS) (se : PStateA) (me : mem) (FRe : bvmap 5 word) (fce : bv 32)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y24 y28 y29 y30 y31 : word),
         A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG0 d00 m00 T X hv sn stw h2 fsv de se RNGe me fce ->
         Q (DSL_LIBERR, de) se RNGe
           (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                    y10 y11 y12 y13 y14 y15 y16 y17 y18 (wz 3) y20 y21 (wz SHB) (wz (shadow_of (ac_fr F))) y24
                    (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
               FRe (ret_pc (wz A_A03_rows.A3_RET_MSG)) fce None me (seg_rom psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (dnew_kA plain lv ml st wb0 d) s Q
        (MS (mkR (wz (m3_cb plain)) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F))
                 (wz (Ab + 16)) (wz lv) (wz 8)
                 (wz (if plain then 15 else wb0)) (wz (if plain then 8 else ml)) (wz (if plain then 0 else st))
                 (wz A_i2wStmt.A_ZLIB_VERSION_A) (wz 112)
                 x18 (wz (if plain then wb0 else st)) (wz (if plain then 3 else wb0)) (wz lv) (wz ml)
                 (wz (shadow_of (ac_fr F))) (wz (Ab + 16)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
                 x28 x29 x30 x31)
            FR (wz AddrA.f_deflateInit2_) fc None m (seg_rom psegs)).

  Theorem new3_tailA : new3_tail_stmtA.
  Proof.
    unfold new3_tail_stmtA.
    intros Q F RNG0 RNG d00 d0 d s m00 m c pb Ab LA0 LBL errv HA k plain lv ml st wb0 T X hv sn stw h2 fsv
           s0 x5 x6 x7 x18 x28 x29 x30 x31 FR fc
           AOK ESP FP0 FPLE0 MO LX0 ET0 EH0 EB0 DI PRG MF0 K0 ROOM TKB PR0 LVR MLR STR WBR FRESH FSV AFR AFK E424 E168
           E248 FRM0 ARS KOK KERR.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STKm
                      & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    assert (FP : fpA F RNG)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG0 RNG RNG _ _ m AOKs HP FPLE0 FP0).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    pose proof LR as (_ & _ & LRL & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    (* ---- the new block (the arena's head): the fresh z_stream at its payload ---- *)
    assert (INQ : In (to_ablock (pb, Ab, 128)) (LBa F ((pb, Ab, 128) :: LA0) LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    destruct (A_copyTA.blk_sliceA AI _ _ _ _ _ pb Ab 128 (Ab + 16) 112 HP INQ ltac:(lia)
                ltac:(replace (Ab + 16 - Ab) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
      as (RQ & RQS & ZQ & BKQ & A16 & ATQ).
    assert (BKQ' := BKQ). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKQ'.
    destruct (stk_split psegs _ _ (ac_s1 F) _ STKm ltac:(unfold ARM_STACK_A in *; lia)) as [STlo SThi].
    pose proof (VERS m MI GLOB) as (VB & VS).
    assert (Q8 : (Ab + 16) mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (S16c : ac_s1 F mod 16 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    assert (S1U : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by (apply unsigned_lit; lia).
    (* the call's premises that do not depend on the flag *)
    assert (BLKQ : exists b, In b (ac_lb F ++ (pb, Ab, 128) :: LA0) /\ ab3_addr b <= Ab + 16
                             /\ Ab + 16 + A_i2wStmt.ZSTRM_SIZE_A <= ab3_addr b + ab3_size b).
    { exists (pb, Ab, 128). split; [apply in_or_app; right; left; reflexivity|].
      unfold ab3_addr, ab3_size, A_i2wStmt.ZSTRM_SIZE_A; cbn [fst snd]; lia. }
    assert (SZW : stk_shz0 psegs m (ac_s1 F) A_d2wStmt.D2W_STACK_A).
    { unfold stk_shz0 in *.
      eapply (ShadowKitA.shz0_sub psegs); [| | | | | exact SZ0];
        unfold ARM_STACK_A, A_d2wStmt.D2W_STACK_A in *; lia. }
    assert (FRAS : Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; r]
                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)))
                          A_d2wStmt.D2W_FREE_RAS).
    { unfold A_d2wStmt.D2W_FREE_RAS.
      repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]|]).
      apply Forall_nil. }
    assert (HKT : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC;
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)))
      by (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]).
    (* ==== the init call (DW2, d2w_postA): deflateInit2_ at (15, 8, 0) when plain ==== *)
    unfold dnew_kA.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono RNG _ s
              (A_d2wStmt.d2w_postA AI (wz (m3_cb plain)) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) s0
                 (wz (ac_s1 F)) x18 (wz (if plain then wb0 else st)) (wz (if plain then 3 else wb0)) (wz lv) (wz ml)
                 (wz (shadow_of (ac_fr F))) (wz (Ab + 16)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
                 (ac_L F) RNG d s
                 (ac_lb F ++ (pb, Ab, 128) :: LA0) LBL (ac_fk F) (ac_lo F) (Ab + 16) (if plain then 15 else wb0) m)).
    { destruct plain; [eapply (DW2 (ac_L F) RNG d s (ac_lb F ++ (pb, Ab, 128) :: LA0) LBL (ac_fk F) m
                        (wz (m3_cb true)) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0
                        (wz (ac_s1 F)) x18 (wz wb0) (wz 3) (wz lv) (wz ml)
                        (wz (shadow_of (ac_fr F))) (wz (Ab + 16)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
                        x28 x29 x30 x31 FR fc
                        (ac_lo F) (Ab + 16) lv 15 8 0)
      | eapply (DW2 (ac_L F) RNG d s (ac_lb F ++ (pb, Ab, 128) :: LA0) LBL (ac_fk F) m
                        (wz (m3_cb false)) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0
                        (wz (ac_s1 F)) x18 (wz st) (wz wb0) (wz lv) (wz ml)
                        (wz (shadow_of (ac_fr F))) (wz (Ab + 16)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
                        x28 x29 x30 x31 FR fc
                        (ac_lo F) (Ab + 16) lv wb0 ml st)];
        rewrite ?S1U;
        lazymatch goal with
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact ARS
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
        | |- LibRepA.lbl_relA _ _ => exact LRL
        | |- aef_cells _ _ _ _ _ => exact AEF
        | |- 0 <= d_sched32 _ < _ => exact (vw_sched32 _ WF)
        | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ WF); lia
        | |- d_alloc_n _ + A_d2wStmt.D2W_TICKS < _ =>
            pose proof (mf_alloc_n _ _ _ MF0); unfold ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia
        | |- Forall _ (d_cfg _) => exact (vw_cfg _ WF)
        | |- Forall _ A_d2wStmt.D2W_FREE_RAS => exact FRAS
        | |- ids_ok _ _ => exact (di_ids _ DI)
        | |- mem_inv _ _ => exact MI
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTC
        | |- stk _ _ _ _ => exact STlo
        | |- ATOP + 4096 <= _ => exact ALO
        | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; lia
        | |- _ + A_d2wStmt.D2W_LO_A <= _ =>
            unfold ARM_STACK_A, A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in *; lia
        | |- ac_s1 _ mod 16 = 0 => exact S16c
        | |- bv_unsigned (Z_to_bv 64 (m3_cb _)) mod 2 = 0 => vm_compute; reflexivity
        | |- stk_shz0 _ _ _ _ => exact SZW
        | |- _ = Z_to_bv 64 RATP_A => reflexivity
        | |- frm0 _ => exact FRM0
        | |- In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; _] _ => exact HKT
        | |- In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] _ => exact UZ1
        | |- bytes_at _ _ _ _ => exact VB
        | |- exists _, _ => first [exact VS| exact BLKQ]
        | |- rw_cells _ _ _ _ => exact FRESH
        | |- shz0 _ _ _ _ => exact ZQ
        | |- amem_rng _ _ => unfold amem_rng, A_i2wStmt.ZSTRM_SIZE_A, SHB, HIGHMEM_LO; lia
        | |- _ \/ _ => left; unfold A_i2wStmt.ZSTRM_SIZE_A; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
            first [exact FSTK| exact FSTKS| exact FIMG| exact FIMGS| exact RQ| exact RQS]
        | |- -2^31 <= _ < 2^31 => lia
        | |- (_ + 16) mod 8 = 0 => assumption
        | |- _ => lia
        end. }
    cbv beta. intros [[os zr] d1] s1' RNG1 ms1 PO.
    cbv beta iota delta [A_d2wStmt.d2w_postA] in PO.
    destruct PO as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1
                    & m1 & nb & NL & -> & FRM01 & ED1 & AN1 & IDS1 & NDnb & LRn & HP1 & SO1 & AEF1 & MI1 & RT1 & ST1 & SZ1
                    & ZP1 & RCR & OS).
    cbn [fst snd]. cbv beta iota.
    rewrite S1U in ST1, SZ1, ZP1.
    rewrite <- app_assoc in HP1, ZP1.
    set (wbn := if plain then 15 else wb0) in *.
    set (fl := if plain then 1 else 0) in *.
    assert (WBNR : -15 <= wbn <= 31) by (subst wbn; destruct plain; lia).
    assert (FLR : 0 <= fl <= 1) by (subst fl; destruct plain; lia).
    (* ---- the walk from the call's return to the note's entry (a3A_n1 / a3A_n2) ---- *)
    assert (S3P : forall (Q' : machine_state -> Prop) (RNG' : footprint)
                         (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32) (r : word)
                         (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
              rw_cells psegs m' (ac_s1 F + 168) [C8 (wz fl)] -> rw_cells psegs m' (ac_s1 F + 248) [C8 (wz st)] ->
              rngF RNG' (ac_s1 F + 168) 8 -> rngF RNG' (ac_s1 F + 248) 8 ->
              evtF psegs RNG' Q'
                (MS (mkR (wz A_A03_rows.A3_RET_NOTE) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0
                         (wz (ac_s1 F)) (wz (V_A F)) (wz A_A03_rows.A_FMT_def_newA) (wz lv) (wz wbn) (wz ml) (wz st)
                         (wz fl) r r (wz st) (wz wbn) (wz lv) (wz ml) (wz (shadow_of (ac_fr F))) (wz (Ab + 16))
                         (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
                    FR' (wz AddrA.f_dsl_note) fc' None m' (seg_rom psegs)) ->
              evtF psegs RNG' Q'
                (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0
                         (wz (ac_s1 F)) r y11 y12 y13 y14 y15 y16 y17
                         x18 (wz (if plain then wb0 else st)) (wz (if plain then 3 else wb0)) (wz lv) (wz ml)
                         (wz (shadow_of (ac_fr F))) (wz (Ab + 16))
                         (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
                    FR' (ret_pc (wz (m3_cb plain))) fc' None m' (seg_rom psegs))).
    { intros Q' RNG' m' FR' fc' r y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 C168 C248 R168 R248 K.
      subst wbn fl. destruct plain.
      - eapply (A_A03_rows.a3A_n1 FR' fc' (ac_s1 F) (V_A F) Q' RNG' m' r (wz lv) (wz ml) (wz st) (wz 1));
          [ lia | lia | exact C168 | exact C248 | exact R168 | exact R248 | exact K ].
      - eapply (A_A03_rows.a3A_n2 FR' fc' (ac_s1 F) (V_A F) Q' RNG' m' r (wz lv) (wz ml) (wz st) (wz 0) (wz wb0));
          [ lia | lia | exact C168 | exact R168 | exact K ]. }
    (* ---- what every path keeps: target_run's frame (the call keeps the stack at/above its sp), the fake frame's
       locals and their shadow (every presFA at F) ---- *)
    unfold aframeA in AFR.
    set (frame := aframe_cells (ac_fr F) T X hv sn stw h2 fsv) in *.
    assert (FSZ : Z.of_nat (cells_size frame) = 704)
      by (subst frame; rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    assert (SLOTS : forall mm, rw_cells psegs mm (ac_s1 F) frame ->
              rw_cells psegs mm (ac_s1 F + 424) [C8 (wz 3)] /\ rw_cells psegs mm (ac_s1 F + 456) [C8 (wz SHB)]
              /\ rw_cells psegs mm (ac_s1 F + 168) [C8 (wz fl)] /\ rw_cells psegs mm (ac_s1 F + 248) [C8 (wz st)]).
    { intros mm H.
      assert (W424 : rw_cells psegs mm (ac_s1 F + 424) [C8 (wz (ax_424 X))])
        by exact (AFrameWA.aframe_wordA F T X hv sn stw h2 fsv mm 53 ltac:(lia) H).
      assert (W168 : rw_cells psegs mm (ac_s1 F + 168) [C8 (wz (ax_168 X))])
        by exact (AFrameWA.aframe_wordA F T X hv sn stw h2 fsv mm 21 ltac:(lia) H).
      assert (W248 : rw_cells psegs mm (ac_s1 F + 248) [C8 (wz (ax_248 X))])
        by exact (AFrameWA.aframe_wordA F T X hv sn stw h2 fsv mm 31 ltac:(lia) H).
      destruct (A38_kitA.aframe_slots38A F T X hv sn stw h2 fsv mm H) as (C456 & _).
      rewrite E424 in W424. rewrite E168 in W168. rewrite E248 in W248.
      split; [exact W424|]. split; [exact C456|]. split; [exact W168| exact W248]. }
    assert (XB : forall a, A_d2wStmt.d2wX (Ab + 16) a ->
                 (exists b, In b ((pb, Ab, 128) :: LA0) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a [Hs|Hh]; [left| right; exact Hh]. exists (pb, Ab, 128). split; [left; reflexivity|].
      unfold fp_strmA in Hs. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    assert (XNA : forall a, ac_s1 F <= a < 2^47 -> ~ A_d2wStmt.d2wX (Ab + 16) a).
    { intros a Ha [Hs|Hh]; [unfold fp_strmA in Hs; unfold ARM_STACK_A in *; lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. unfold ARM_STACK_A in *. lia. }
    assert (FRC1 : rw_cells psegs m1 (ac_s1 F) frame).
    { eapply A_hsiteA.rw_cells_agreeA; [exact AFR|]. rewrite FSZ. intros a Ha.
      refine (proj1 (ZP1 a _ _ (XNA a _))); [unfold ARM_STACK_A in *; lia| left; unfold ARM_STACK_A in *; lia| lia]. }
    assert (PR1 : presFA AI F (winVA F) m m1).
    { eapply (A_copyTA.presF_callXA AI F RNG RNG1 s s1' ((pb, Ab, 128) :: LA0) LBL NL (ac_s1 F) m m1
                (A_d2wStmt.d2wX (Ab + 16)));
        [ exact AOKs | exact HP | exact HP1 | unfold ARM_STACK_A in *; lia | lia | exact ZP1 | exact XB ]. }
    assert (AFK1 : afkA F m1) by exact (ASpKitS.afk_keepVA AI F m m1 AOK PR1 AFK).
    (* ---- the D-state after the call ---- *)
    pose proof (mf_alloc_n _ _ _ MF0) as MFan. pose proof (mf_pc _ _ _ MF0) as MFpc. pose proof (mf_fe _ _ _ MF0) as MFfe.
    pose proof (mf_out_bytes _ _ _ MF0) as MFob. pose proof (mf_prog _ _ _ MF0) as MFpg.
    assert (E1 : d_h d1 = d_h d /\ d_t d1 = d_t d /\ d_blocks d1 = nb ++ d_blocks d /\ d_arena d1 = d_arena d
                 /\ d_prog d1 = d_prog d /\ d_cfg d1 = d_cfg d /\ d_pc d1 = d_pc d /\ d_fe d1 = d_fe d
                 /\ d_out_bytes d1 = d_out_bytes d) by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1 & Eob1).
    assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c) by (rewrite ED1; exact REL).
    assert (WF1 : vm_wf d1).
    { rewrite ED1. destruct WF; constructor; cbn; try assumption. unfold ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *. lia. }
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DI) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI1 : dinv d1).
    { rewrite ED1. destruct DI as [W L Ar H0 HB [FI NDb]]. constructor; cbn; try assumption.
      - destruct W; constructor; cbn; try assumption. unfold ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *. lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply List.NoDup_app; [exact NDnb| exact NDb|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (MF1 : mf A_d2wStmt.D2W_TICKS d d1)
      by (rewrite ED1; constructor; cbn; try reflexivity; try lia; exists []; reflexivity).
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    assert (OB1 : d_out_bytes d1 + 239 < 2^63)
      by (rewrite Eob1; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia).
    pose proof (dnew_line_lenA lv wbn ml st fl (zr_rc zr)) as LL1.
    pose proof (dnew_line_bytesA lv wbn ml st fl (zr_rc zr)) as LB1.
    (* the note's six arguments as dsl_note reads them *)
    assert (ARGS : forall rcv, -2^31 <= rcv < 2^31 ->
              A_nsiteS.args_staticA ([wz lv; wz wbn; wz ml; wz st; wz fl; wz rcv] ++ [])
                [PAi lv; PAi wbn; PAi ml; PAi st; PAi fl; PAi rcv]).
    { intros rcv RR. cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA].
      rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite !A_copyTA.mod64_mod32CT.
      split; [split; [lia| reflexivity]|]. split; [split; [lia| reflexivity]|].
      split; [split; [lia| reflexivity]|]. split; [split; [lia| reflexivity]|].
      split; [split; [lia| reflexivity]|].
      split; [split; [exact RR| reflexivity]| exact I]. }
    (* r2: the frame words the note's argument walk reads (a3A_n1 / a3A_n2), at the call's return *)
    destruct (SLOTS m1 FRC1) as (_ & _ & C168_1 & C248_1).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSF1 & _).
    destruct os as [dst|].
    - (* ======== Z_OK: the new stream pends; the note; filed by dsl_hput ======== *)
      destruct OS as (RC0 & PMd & SRd & HD0 & DEFH).
      rewrite RC0 in LL1, LB1 |- *.
      assert (ZOKd : zt_slot_okA (d_t d) (A_hsiteS.hput_eA (kind_ofA (Some (ZO_def (zr_strm zr) dst))) (ZO_def (zr_strm zr) dst)
                                          (wbn + WB_BIAS))).
      { unfold zt_slot_okA; cbn [h_p h_n A_hsiteS.hput_eA]; split; [left; exact HD0| exact (DEFH (d_t d))]. }
      assert (MP1 : MemInvAo (A_hputLS.librepPendA SD SI TR TF (ZO_def (zr_strm zr) dst) (Ab + 16)
                                (wbn + WB_BIAS) nb) hp AI glob_shzA
                      F RNG1 d1 s1' m1 c ((pb, Ab, 128) :: LA0) (NL ++ LBL) errv).
      { eapply (A_pendCloseA.pend_closeA_fpk SD SI TR TF AI TFP TAR PI hp glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
                  ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG F RNG RNG1 d0 d d1 s s1' m m1 c
                  (pb, Ab, 128) LA0 LBL NL errv (ac_s1 F) (ZO_def (zr_strm zr) dst) (wbn + WB_BIAS) nb HA).
        all: first [ exact AOKs | exact MO | exact LX0 | exact ET0 | exact EH0 | exact EB0
                   | exact FPLE1 | exact ZP1 | exact HP1 | exact SO1 | exact AEF1 | exact MI1 | exact RT1 | exact ST1
                   | exact REL1 | exact WF1 | exact Ea1 | exact Et1 | exact Ep1 | exact Ec1 | exact Eh1 | exact Eb1
                   | exact LRn | exact FRS | exact PMd | exact ZOKd
                   | (unfold A_hputLS.srep_ofA, ab3_addr; cbn [fst snd]; apply SRd)
                   | (cbn; lia) | (unfold ARM_STACK_A in *; lia) | lia | reflexivity ]. }
      assert (MC1 : MemInvAc (A_hputLS.librepPendA SD SI TR TF (ZO_def (zr_strm zr) dst) (Ab + 16)
                                (wbn + WB_BIAS) nb) hp AI glob_shzA F RNG1 d1 s1' m1 c)
        by (apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG1 d1 s1' m1 c));
            exists ((pb, Ab, 128) :: LA0), (NL ++ LBL), errv; exact MP1).
      (* ==== the note ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (S3P _ RNG1 m1 FR1 fc1 (wz Z_OK));
        [ exact C168_1 | exact C248_1 | exact (RSF1 168 ltac:(lia) ltac:(lia)) | exact (RSF1 248 ltac:(lia) ltac:(lia)) | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NSITE_P (ZO_def (zr_strm zr) dst) (Ab + 16) (wbn + WB_BIAS) nb F RNG1 d1 s1' m1 c
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_new_lvl (dnew_line lv wbn ml st fl Z_OK)
                  [PAi lv; PAi wbn; PAi ml; PAi st; PAi fl; PAi Z_OK]
                  A_A03_rows.A_FMT_def_newA (ac_s1 F) []);
          [ exact AOKs | exact FP1 | exact MC1 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
          | exact S16c
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
          | vm_compute; reflexivity
          | apply ARGS; unfold Z_OK; lia
          | unfold dnew_line, DslZlib.nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlinesD.zline_def_new; unfold Z_OK; lia
          | vm_compute; reflexivity
          | exact LL1 | exact LB1 | exact OB1 | exact FRM01 ]. }
      cbv beta. intros [[] d2] s2' RNG2 ms2 (FPLE2 & PO2).
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02
                       & Ed2 & MC2 & PR12 & MU2 & WM2 & KP2).
      cbn [snd] in Ed2. subst d2. cbn [fst snd]. cbv beta iota. rewrite Z.eqb_refl.
      set (l1 := dnew_line lv wbn ml st fl Z_OK) in *.
      change (A_nsiteS.vnote_dA true l1 d1) with (vnote_d true l1 d1) in *.
      pose proof (ArmKitM1A.vnote_d_pcfe true l1 d1) as (P2 & F2e & O2).
      assert (DI2 : dinv (vnote_d true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
      assert (MFn : mf 1 d1 (vnote_d true l1 d1)) by (apply vnote_d_mf; [lia| rewrite Epc1, Efe1; lia]).
      assert (MF2 : mf (k + A_d2wStmt.D2W_TICKS + 1) d00 (vnote_d true l1 d1)).
      { eapply mf_trans; [eapply mf_trans; [exact MF0| exact MF1| |]| exact MFn| |]; unfold A_d2wStmt.D2W_TICKS; lia. }
      assert (FP2 : fpA F RNG2)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG2 RNG _ _ m AOKs HP FPLE2 FP1).
      assert (FRC2 : rw_cells psegs m2 (ac_s1 F) frame).
      { eapply A_hsiteA.rw_cells_agreeA; [exact FRC1|]. rewrite FSZ. intros a Ha. apply KP2. lia. }
      assert (AFK2 : afkA F m2) by exact (ASpKitS.afk_keepVA AI F m1 m2 AOK PR12 AFK1).
      destruct (proj1 (MemInvAc_iff _ hp AI glob_shzA F RNG2 _ s2' m2 _) MC2) as (LA2 & LBL2 & errv2 & MO2).
      destruct (SLOTS m2 FRC2) as (C424b & C456b & _ & _).
      destruct (A38_kitA.frame_rngs38A F RNG2 AOK ESP FP2) as (RSF2 & _).
      (* ==== rc = 0: dsl_hput(V, K_DEF, the stream, wb + 64) ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (A_A03_rows.a3A_d FR2 fc2 (ac_s1 F) (V_A F) _ RNG2 m2 Z_OK wbn (Ab + 16) (wz 3));
        [ unfold Z_OK; lia | lia | lia | exact C424b | exact C456b
        | exact (RSF2 424 ltac:(lia) ltac:(lia)) | exact (RSF2 456 ltac:(lia) ltac:(lia))
        | intros _ | intros X0; exfalso; apply X0; reflexivity ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (HPUT F RNG2 (vnote_d true l1 d1) s2' m2 _ LA2 LBL2 errv2 K_DEF (ZO_def (zr_strm zr) dst) (Ab + 16)
                  (wbn + WB_BIAS) nb (ac_s1 F) frame);
          [ exact AOKs | exact FP2 | exact MO2 | exact DI2
          | rewrite (mf_prog _ _ _ MFn), Ep1; exact PRG
          | exact FRC2 | rewrite FSZ; lia | clear - ESPn; lia | exact S16c
          | unfold ARM_STACK_A, KILL_STACK_A in *; lia
          | left; split; [reflexivity| exists (zr_strm zr), dst; reflexivity]
          | unfold WB_BIAS; lia
          | vm_compute; reflexivity
          | exact FRM02 ]. }
      cbv beta. intros [slot3 d3] s3' RNG3 ms3 (FPLE3 & PO3).
      cbv beta iota delta [A_hputLS.hputLA_postA] in PO3.
      destruct PO3 as (ra3 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR3 & fc3 & m3 & dk
                       & c3 & -> & FRM03 & MC3 & FRc3 & PR23 & Eslot & KF3 & DK3 & Ed3 & DI3 & SL16 & PW3 & WV3).
      cbn [fst snd]. cbv beta.
      assert (FP3 : fpA F RNG3)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG2 RNG3 RNG _ _ m AOKs HP FPLE3 FP2).
      destruct (SLOTS m3 FRc3) as (C424c & C456c & _ & _).
      destruct (A38_kitA.frame_rngs38A F RNG3 AOK ESP FP3) as (RSF3 & _).
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A03_rows.a3A_h0 FR3 fc3 (ac_s1 F) (V_A F) _ RNG3 m3 (wz 3));
        [ lia | lia | exact C424c | exact C456c
        | exact (RSF3 424 ltac:(lia) ltac:(lia)) | exact (RSF3 456 ltac:(lia) ltac:(lia))
        | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      assert (MF3 : mf (k + A_d2wStmt.D2W_TICKS + 1) d00 d3).
      { rewrite Ed3. replace (k + A_d2wStmt.D2W_TICKS + 1) with (k + A_d2wStmt.D2W_TICKS + 1 + 0) by lia.
        eapply mf_trans; [exact MF2| eapply A_copyTA.mf0_hput_shapeA; [exact KF3| rewrite P2, F2e, Epc1, Efe1; lia]| |];
          unfold A_d2wStmt.D2W_TICKS; lia. }
      assert (FPLE03 : fpk (ac_L F) RNG0 RNG3).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE0|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE2| exact FPLE3]. }
      cbv beta.
      eapply KOK.
      eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNG3 d00 d3 s3' m00 m3 c3 T X hv sn stw h2 fsv
                (k + A_d2wStmt.D2W_TICKS + 1));
        [ exact FPLE03 | exact FP3 | exact ESP | exact AOK | exact MC3 | exact FRc3
        | exact (ASpKitS.afk_keepVA AI F m2 m3 AOK PR23 AFK2)
        | eapply (ASpPres.presFA_trans AI F); [exact PR0|];
          eapply (ASpPres.presFA_weaken AI F (winVA F)); [| exact WVA];
          eapply (ASpPres.presFA_trans AI F); [exact PR1|];
          eapply (ASpPres.presFA_trans AI F); [exact PR12| exact PR23]
        | exact DI3 | exact MF3
        | unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia
        | exact FRM03 ].
    - (* ======== the init failed: no grant; the note; note_msg; DSL_LIBERR ======== *)
      destruct OS as (RCN & -> & -> & (ma0 & ZMS & C48m) & MSGC).
      assert (MP1 : MemInvAo (librepAH SD SI TR TF HA) hp AI glob_shzA F RNG1 d1 s1' m1 c
                      ((pb, Ab, 128) :: LA0) ([] ++ LBL) errv).
      { eapply (A_pendCloseA.plain_closeA_fpk SD SI TR TF AI TFP TAR hp glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
                  ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG SDF SIF TRF LVM F RNG RNG1 d0 d d1 s s1'
                  m m1 c (pb, Ab, 128) LA0 LBL errv (ac_s1 F) HA).
        all: first [ exact AOKs | exact MO | exact LX0 | exact ET0 | exact EH0 | exact EB0
                   | exact FPLE1 | exact ZP1 | exact HP1 | exact SO1 | exact AEF1 | exact MI1 | exact RT1 | exact ST1
                   | exact REL1 | exact WF1 | exact Ea1 | exact Et1 | exact Ep1 | exact Ec1 | exact Eh1
                   | (rewrite Eb1; reflexivity)
                   | (cbn; lia) | (unfold ARM_STACK_A in *; lia) | lia ]. }
      (* ---- the failed stream's msg cell (the word ma: NULL or z_errmsg's entry) and its shadow, carried in the
         library form librepQdA ---- *)
      set (ma := ma0 mod 2^64) in *.
      assert (C48 : rw_cells psegs m1 (Ab + 16 + 48) [C8 (wz ma)]).
      { assert (WMA : Z_to_bv 64 ma = Z_to_bv 64 ma0).
        { apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). unfold ma.
          apply Z.mod_mod. lia. }
        rewrite WMA. exact C48m. }
      (* the model's msg: NULL (ma = 0), or ERR_MSG(Z_MEM_ERROR) (ma = z_errmsg[6], the string A_zmsgA reads) *)
      assert (MNUL : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0).
      { intros EN. destruct ZMS as [[_ E0]|(err & EE & ER & _)].
        - unfold ma. rewrite E0. reflexivity.
        - exfalso. rewrite EN in EE. revert EE. unfold MSG_NULL, MSG_ERR.
          assert (B : ((err <? -6) || (2 <? err))%bool = false)
            by (apply Bool.orb_false_iff; split; apply Z.ltb_ge; lia).
          rewrite B. lia. }
      assert (MERR : zs_msg (zr_strm zr) <> MSG_NULL ->
                     forall m', mem_inv psegs m' -> glob_shzA m' ->
                     0 < ma /\ A_notemsgS.msg_strA m' ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))).
      { intros NN m' MI' GL'. destruct MSGC as [EN|EM]; [exfalso; exact (NN EN)|].
        destruct ZMS as [[EN' _]|(err & EE & ER & CL)]; [exfalso; exact (NN EN')|].
        assert (E4 : err = Z_MEM_ERROR).
        { rewrite EM in EE. revert EE. unfold MSG_ERR, Z_MEM_ERROR.
          assert (B : ((err <? -6) || (2 <? err))%bool = false)
            by (apply Bool.orb_false_iff; split; apply Z.ltb_ge; lia).
          rewrite B. cbn. lia. }
        subst err. pose proof (MSTR m' MI' GL') as (SHZ & AW).
        destruct (A_zmsgA.zmsg_memerrA m' ma0 MI' CL SHZ AW) as (EMA & MS).
        rewrite EM. unfold ma. rewrite EMA. split; [lia| exact MS]. }
      assert (INQ1 : In (to_ablock (pb, Ab, 128)) (LBa F ((pb, Ab, 128) :: LA0) ([] ++ LBL)))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
      pose proof MP1 as (_ & _ & _ & _ & _ & HPm1 & LR1 & _).
      fold (LBa F ((pb, Ab, 128) :: LA0) ([] ++ LBL)) in HPm1.
      destruct (A_copyTA.blk_sliceA AI _ _ _ _ _ pb Ab 128 (Ab + 16) 112 HPm1 INQ1 ltac:(lia)
                  ltac:(replace (Ab + 16 - Ab) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
        as (_ & _ & ZQ1 & _).
      assert (S48 : u8ro psegs m1 (shadow_of (Ab + 16 + 48)) [Z_to_bv 8 0]).
      { unfold shz0 in ZQ1.
        assert (N14 : nshz (Ab + 16) 112 = 14%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          replace ((Ab + 16 + 112 - 1) / 8 - (Ab + 16) / 8 + 1) with 14 by (clear - Q8; Z.div_mod_to_equations; lia).
          reflexivity. }
        rewrite N14 in ZQ1. change (repeat (Z_to_bv 8 0) 14) with (repeat (Z_to_bv 8 0) 6 ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 7)
          in ZQ1.
        pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) ZQ1)) as ZR.
        pose proof (proj1 (proj1 (bytes_at_app _ _ _ _ _) ZR)) as ZM.
        rewrite repeat_length in ZM. cbn [Z.of_nat Pos.of_succ_nat] in ZM.
        replace (shadow_of (Ab + 16 + 48)) with (shadow_of (Ab + 16) + 6); [exact ZM|].
        rewrite !shadow_of_div. clear - Q8. Z.div_mod_to_equations. lia. }
      pose proof LX0 as (_ & _ & _ & _ & _ & LEN4 & _).
      assert (LQ1 : librepQdA HA (Ab + 16) ma m1 d1 (pws c) ((pb, Ab, 128) :: LA0) ([] ++ LBL)).
      { split; [exact LR1|]. split; [lia|]. split; [lia|]. split; [exact C48|]. split; [exact S48|].
        exists (pb, Ab, 128). split; [apply A_hsiteA.head_in_lib_arenaA; cbn [length]; lia|].
        unfold ab3_addr, ab3_size; cbn [fst snd]; lia. }
      pose proof (minvo_lrA _ _ F RNG1 d1 s1' m1 c _ _ errv MP1 LQ1) as MQ1.
      assert (MC1 : MemInvAc (librepQdA HA (Ab + 16) ma) hp AI glob_shzA F RNG1 d1 s1' m1 c)
        by (apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG1 d1 s1' m1 c));
            exists ((pb, Ab, 128) :: LA0), ([] ++ LBL), errv; exact MQ1).
      (* ==== the note ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (S3P _ RNG1 m1 FR1 fc1 (wz (zr_rc zr)));
        [ exact C168_1 | exact C248_1 | exact (RSF1 168 ltac:(lia) ltac:(lia)) | exact (RSF1 248 ltac:(lia) ltac:(lia)) | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NSITE_Qd HA (Ab + 16) ma F RNG1 d1 s1' m1 c
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_new_lvl
                  (dnew_line lv wbn ml st fl (zr_rc zr))
                  [PAi lv; PAi wbn; PAi ml; PAi st; PAi fl; PAi (zr_rc zr)]
                  A_A03_rows.A_FMT_def_newA (ac_s1 F) []);
          [ exact AOKs | exact FP1 | exact MC1 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
          | exact S16c
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
          | vm_compute; reflexivity
          | apply ARGS; exact RCR
          | unfold dnew_line, DslZlib.nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlinesD.zline_def_new; lia
          | vm_compute; reflexivity
          | exact LL1 | exact LB1 | exact OB1 | exact FRM01 ]. }
      cbv beta. intros [[] d2] s2' RNG2 ms2 (FPLE2 & PO2).
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02
                       & Ed2 & MC2 & PR12 & MU2 & WM2 & KP2).
      cbn [snd] in Ed2. subst d2. cbn [fst snd]. cbv beta iota.
      set (l1 := dnew_line lv wbn ml st fl (zr_rc zr)) in *.
      change (A_nsiteS.vnote_dA true l1 d1) with (vnote_d true l1 d1) in *.
      pose proof (ArmKitM1A.vnote_d_pcfe true l1 d1) as (P2 & F2e & O2).
      assert (DI2 : dinv (vnote_d true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
      assert (MFn : mf 1 d1 (vnote_d true l1 d1)) by (apply vnote_d_mf; [lia| rewrite Epc1, Efe1; lia]).
      assert (MF2 : mf (k + A_d2wStmt.D2W_TICKS + 1) d00 (vnote_d true l1 d1)).
      { eapply mf_trans; [eapply mf_trans; [exact MF0| exact MF1| |]| exact MFn| |]; unfold A_d2wStmt.D2W_TICKS; lia. }
      assert (FP2 : fpA F RNG2)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG2 RNG _ _ m AOKs HP FPLE2 FP1).
      assert (FRC2 : rw_cells psegs m2 (ac_s1 F) frame).
      { eapply A_hsiteA.rw_cells_agreeA; [exact FRC1|]. rewrite FSZ. intros a Ha. apply KP2. lia. }
      assert (AFK2 : afkA F m2) by exact (ASpKitS.afk_keepVA AI F m1 m2 AOK PR12 AFK1).
      destruct (proj1 (MemInvAc_iff _ hp AI glob_shzA F RNG2 _ s2' m2 _) MC2) as (LA2 & LBL2 & errv2 & MQ2).
      pose proof MQ2 as (_ & _ & _ & _ & _ & HPq & (LR2 & Q0q & _ & C48b & S48b & EXq) & _).
      pose proof (minvo_lrA _ (librepAH SD SI TR TF HA) F RNG2 _ s2' m2 _ LA2 LBL2 errv2 MQ2 LR2) as MO2.
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _ & _ & _ & _ & _ & _ & GL2 & _).
      assert (OB2 : d_out_bytes (vnote_d true l1 d1) + 239 < 2^63)
        by (rewrite O2, Eob1; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia).
      (* the msg cell and its shadow byte in the footprint after the note: the heap there holds the arena block
         librepQdA names (AI_block) *)
      assert (R48 : rngF RNG2 (Ab + 16 + 48) 8 /\ rngF RNG2 (shadow_of (Ab + 16 + 48)) 1).
      { destruct EXq as ([[pq Aq] nq] & INq & Aq1 & Aq2).
        unfold ab3_addr, ab3_size in Aq1, Aq2; cbn [fst snd] in Aq1, Aq2.
        fold (LBa F LA2 LBL2) in HPq.
        assert (INq2 : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pq) Aq nq) (LBa F LA2 LBL2))
          by (change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pq) Aq nq) with (to_ablock (pq, Aq, nq));
              apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact (A_hsiteA.In_lib_arenaA _ _ INq)).
        destruct (A_hsiteA.blk_rng_subA AI _ _ _ _ _ pq Aq nq (Ab + 16 + 48) 8 HPq INq2
                    ltac:(clear - Aq1; lia) ltac:(clear - Aq2; lia) ltac:(reflexivity)) as (RQ2 & RQS2).
        split; [exact RQ2|].
        eapply rng_sub; [exact RQS2| apply Z.le_refl|].
        rewrite nshz_val by (clear - Q0q; lia). clear - Q0q. Z.div_mod_to_equations. lia. }
      destruct R48 as (R48a & R48s).
      destruct (SLOTS m2 FRC2) as (C424b & C456b & _ & _).
      destruct (A38_kitA.frame_rngs38A F RNG2 AOK ESP FP2) as (RSF2 & _).
      (* ==== rc <> 0: note_msg(V, the stream) (the opened note_msg site at the pinned library) ==== *)
      apply A_zallocA.implMDA_prefix.
      rewrite <- (ASegKitA.wz_modS (zr_rc zr)).
      eapply (A_A03_rows.a3A_d FR2 fc2 (ac_s1 F) (V_A F) _ RNG2 m2 (zr_rc zr mod 2 ^ 64) wbn (Ab + 16) (wz 3));
        [ apply Z.mod_pos_bound; lia | lia | lia | exact C424b | exact C456b
        | exact (RSF2 424 ltac:(lia) ltac:(lia)) | exact (RSF2 456 ltac:(lia) ltac:(lia))
        | intros X0; exfalso; apply RCN; unfold Z_OK; clear - X0 RCR; Z.div_mod_to_equations; lia
        | intros _ ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NMSG_H HA F RNG2 (vnote_d true l1 d1) s2' m2 _ LA2 LBL2 errv2 (zr_strm zr) (Ab + 16) ma (ac_s1 F));
          [ exact AOKs | exact FP2 | exact MO2 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *; lia
          | lia
          | exact S16c
          | exact C48b | clear - Q8; Z.div_mod_to_equations; lia | lia
          | left; lia | lia
          | exact S48b
          | exact R48a
          | exact R48s
          | exact MNUL
          | intros NN; exact (MERR NN m2 MI2 GL2)
          | exact OB2 | exact FRM02 ]. }
      cbv beta. intros [[] d3] s3' RNG3 ms3 (FPLE3 & PO3).
      unfold A_nsiteSo.note_postAo in PO3.
      destruct PO3 as (n0 & n1 & n2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & n3 & n4 & n5 & n6 & FR3 & fc3 & m3 & -> & FRM03
                       & Ed3 & MO3 & PR23 & MU3 & WM3 & KP3).
      cbn [snd] in Ed3. subst d3. cbn [snd].
      set (l2 := A_notemsgS.nm_lineA (zr_strm zr)) in *.
      change (A_nsiteS.vnote_dA true l2 (vnote_d true l1 d1)) with (vnote_d true l2 (vnote_d true l1 d1)) in *.
      assert (L2L : zlength l2 <= 239).
      { unfold l2, A_notemsgS.nm_lineA.
        destruct MSGC as [EM|EM]; rewrite EM; vm_compute; intros HC; discriminate HC. }
      assert (DI3 : dinv (vnote_d true l2 (vnote_d true l1 d1))) by (apply vnote_d_dinv; [lia| exact OB2| exact DI2]).
      assert (MFn2 : mf 1 (vnote_d true l1 d1) (vnote_d true l2 (vnote_d true l1 d1)))
        by (apply vnote_d_mf; [lia| rewrite P2, F2e, Epc1, Efe1; lia]).
      assert (MF3 : mf (k + A_d2wStmt.D2W_TICKS + 2) d00 (vnote_d true l2 (vnote_d true l1 d1))).
      { replace (k + A_d2wStmt.D2W_TICKS + 2) with (k + A_d2wStmt.D2W_TICKS + 1 + 1) by lia.
        eapply mf_trans; [exact MF2| exact MFn2| |]; unfold A_d2wStmt.D2W_TICKS; lia. }
      apply A_hsiteA.implMDA_retD'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      assert (MC3H : MemInvAc (librepAH SD SI TR TF HA) hp AI glob_shzA F RNG3
                       (vnote_d true l2 (vnote_d true l1 d1)) s3' m3 _)
        by (apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG3 _ s3' m3 _)); exists LA2, LBL2, errv2; exact MO3).
      pose proof (A_copyTA.minvc_closeHA SD SI TR TF hp AI glob_shzA HA F RNG3 _ s3' m3 _ MC3H) as MC3L.
      assert (FP3 : fpA F RNG3)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG2 RNG3 RNG _ _ m AOKs HP FPLE3 FP2).
      assert (FRC3 : rw_cells psegs m3 (ac_s1 F) frame).
      { eapply A_hsiteA.rw_cells_agreeA; [exact FRC2|]. rewrite FSZ. intros a Ha. apply KP3. lia. }
      assert (FPLE03 : fpk (ac_L F) RNG0 RNG3).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE0|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE2| exact FPLE3]. }
      cbv beta.
      eapply KERR.
      eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNG3 d00 (vnote_d true l2 (vnote_d true l1 d1)) s3' m00 m3 _ T X hv sn
                stw h2 fsv (k + A_d2wStmt.D2W_TICKS + 2));
        [ exact FPLE03 | exact FP3 | exact ESP | exact AOK | exact MC3L | exact FRC3
        | exact (ASpKitS.afk_keepVA AI F m2 m3 AOK PR23 AFK2)
        | eapply (ASpPres.presFA_trans AI F); [exact PR0|];
          eapply (ASpPres.presFA_weaken AI F (winVA F)); [| exact WVA];
          eapply (ASpPres.presFA_trans AI F); [exact PR1|];
          eapply (ASpPres.presFA_trans AI F); [exact PR12| exact PR23]
        | exact DI3 | exact MF3
        | unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia
        | exact FRM03 ].
  Qed.
End New3TailA.
