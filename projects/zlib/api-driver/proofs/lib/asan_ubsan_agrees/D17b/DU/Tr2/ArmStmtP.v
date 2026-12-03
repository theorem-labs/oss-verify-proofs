(*                       (api r2         , UBSAN pin            , lps         ): D17b/DU/Tr2/ArmStmtP.v = the r2 UBSan
   ARM CONTRACT (dsl_step is inlined in the r2 UBSan target_run), made from the r2 plain D17b/DP/Tr2/ArmStmtP.v by
                          UBSan image modules (AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_iface, ExitKitU);
   P_SER_RA_SNAP / P_SER_RA_OBJ = the UBSan call sites; winArmP / pscratch over the UBSan bands (scratch [SPF, +48),
   [SPF+64, +96), [SPF+144, +152), line @264, locals @1152); arm_regsP = the UBSan loop register file (s3 = basis, s4 = 8,
   s6 = SPF+696, s7 = 255, s8 = statics, s9 = SPF+1080, s11 = 1), the op index in s5, s10 free. The names keep the plain
   file's (arm_stmtPxB, MemInvP, ...), so the segment statements are shared text. *)
(*                       (api r2         , PLAIN pin            , lps         ): D17b/DP/Tr2/ArmStmtP.v = the r2 ARM
   CONTRACT, made from D17b/DslSpec/ArmStmtP.v (the 11-15 text below its header) by                       r2 changes only:
   the r2 frame (D17b/DP/Tr2/PSpFrame); P_SER_RA_OBJ (the r2 expect-obj call site); PCONSTS_any over the two-flag band;
   winArmP and pscratch over the r2 frame bands (scratch [SPF, +80), op spill word @264, line @280, locals @1168);
   arm_regsP = the r2 loop register file (s4 = SPF+712, s5 = 1, s6 = cfg, s7 = SPF+1096, s8 = statics, s9 = basis,
   s10 = cfg_len), so s10 is no longer a binder of arm_regsP / arm_postP / arm_stmtP / arm_stmtPx / arm_stmtPxB. *)
(*                       (G2, ORIG_S, the plain ORIGINAL image): Orig/ edition r0 of DslSpec/ArmStmtP, THE ARM CONTRACT
   of the original image. In the original dsl_step is INLINED in target_run (as in the issued build of 10-26 and before,
   whose target_run equals the original up to relocation:                                         a56b1ab7). So the arm
   boundary is the ISSUED internal-label form (md5           entry = the jump-table target [P_ARM_ENTRY k], exit = the
   [li s11,255] before the join [P_ARM_EXIT], the accounting tail inside the arm, the constant band and the scratch
   bands), lifted to the x form (the libc exit cells LAST) and the xB form (the arm budget LAST), on top of the CURRENT
   text (md5           every library-representation revision since 10-26). No patch 13 in the original: no serializer
   refusal. Addresses only through Orig.DP.AddrU. NOT COMPILED. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.   (* image-free, shared *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (*             the r2 UBSan frame *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require ExitKitU.   (* the libc exit cells *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.   (* C, the arm budget (       ): dbud, bud_pre, bud_post *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr zt zobj).

(* ===================================================================== *)
(** ** Image constants (P)                                                *)
(* ===================================================================== *)
(* the arm entries [P_ARM_ENTRY k] / exit [P_ARM_EXIT], [P_DSL_SERIALIZE], [P_TR_FRAME] 1344, [P_V_OFF] 536, [P_S_OFF] 296,
   [P_FNV_PRIME], [P_FNV_BASIS], [pconst] / [const_cells] / [PCONSTS] are Orig/DP/Sp/PSpFrame's (ported issued frame) *)
Definition P_DEFLATE_END   : Z := AddrU.f_deflateEnd.   (** dsl_hclear: kind 3 -> [j deflateEnd] *)
Definition P_INFLATE_END   : Z := AddrU.f_inflateEnd.   (** kind 4 -> [j inflateEnd] *)
Definition P_SER_RA_SNAP   : Z := (addr! (AddrU.f_target_run + 0x41c)).   (** ra of the      loop's [jal dsl_serialize] (+ 0x418) *)
Definition P_SER_RA_OBJ    : Z := (addr! (AddrU.f_target_run + 0x269c)).  (** ra of expect-obj's [jal dsl_serialize] (+ 0x2698) *)
(** library-writable image statics on P: dsl.c's fa_n / ser_win / sc_* / ihdr block and            's ext + block =
    [PLIB_W_LO, PLIB_W_HI) (DP/RDriver_iface), musl's allocator statics and errno ([ralloc_static]), the stdout FILE [RSTDOUT]
    (232) and its buffer [RSTDOUT_BUF] (1024) *)
Definition plib_w (a : Z) : Prop :=
  (PLIB_W_LO <= a < PLIB_W_HI) \/ ralloc_static a \/ (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024).
(** the relro page [PRELRO_LO, PRELRO_HI = RGOT_SSP) reads as the image: DP/RDriver_iface.harness_cells (same body) *)
Definition prelro_cells0 (m : mem) : Prop := forall a, PRELRO_LO <= a < PRELRO_HI -> m (wz a) = None.
Definition ARM_STACK_P  : Z := 65536.
Definition KILL_STACK_P : Z := 16384.
Definition SER_STACK_P  : Z := 16384.

Section ArmStmtP.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  (** the OPAQUE library representation [librep m d ps LA LBL] and the memory-free handle-word token [hp] (nullness): see
      ArmStmtU *)
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.

  (** the frame context of target_run, constant across an action *)
  Record actxP : Type := ACTX {
    ac_sp : Z;          (** target_run's sp (SPF); V = ac_sp + 536 *)
    ac_gp : Z;          (** gp as the start-up code left it *)
    ac_buf : block;     (** cli.c's input buffer (model block, address, capacity) — read-only for everyone *)
    ac_lb : list block; (** ALL of the caller's heap blocks ([ac_buf] among them) — read-only for everyone *)
    ac_pay : Z;         (** payload address  = content + 6 + config_len *)
    ac_cfg : Z;         (** config address   = content + 2 *)
    ac_lo : Z;          (** the stack floor of the run (ATOP <= lo) *)
    ac_ab : Z;          (** the auxv bound ([rauxv_ok m ab]; sp + frame <= ab <= 2^47) *)
    ac_k : pconst       (** P: the per-run inputs the constant band [SPF+96, SPF+288) is a function of (PSpFrame.const_cells) *)
  }.

  (** P: the constant band as the arm sees it: the three spine-owned flag slots (any_failed, status, rep) are SOME values it
      neither reads nor writes (outside [winArmP], so [presP] keeps them for the spine) *)
  Definition PCONSTS_any (F : actxP) (m : mem) : Prop :=
    exists af rp : Z, PCONSTS m (ac_sp F) (ac_k F) af rp.

  (** the SCRATCH LAYER of dsl.c, concretely (pf m0151): dsl_begin's four arena blocks (sc_in 8192, sc_out 16384, sc_dict 32768, sc_win
      32768) are the four OLDEST entries of the arena chain, all four granted; their payload addresses sit in the statics' four pointer
      cells; the CONTENTS of in/out/dict are free, sc_win's content is the library's ([zt_win], inside [librep]) *)
  Definition scratch_ok (m : mem) (d : DS) (LA : list block) : Prop :=
    zt_in_ok (d_t d) = true /\ zt_out_ok (d_t d) = true /\ zt_dict_ok (d_t d) = true /\ zt_win_ok (d_t d) = true
    /\ exists (LA0 : list block) (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (j1 j2 j3 : list byte),
         LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
         /\ rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]
         /\ rw_cells psegs m (A1 + 16) [CB 8192 j1] /\ rw_cells psegs m (A2 + 16) [CB 16384 j2] /\ rw_cells psegs m (A3 + 16) [CB 32768 j3].
  (** the arena blocks whose payloads the library representation may depend on: all but sc_in / sc_out / sc_dict *)
  Definition lib_arena (LA : list block) : list block := firstn (length LA - 3) LA.
  (** the arena blocks a PAYLOAD may sit in: [lib_arena] without sc_win (LibRepU revision           , kept text-identical with
      ArmStmtU's) *)
  Definition pay_arena (LA : list block) : list block := firstn (length LA - 4) LA.
  (** the 16 handle address words of V's cell record *)
  Definition pws (c : vmc) : list Z := map (fun x : Z * Z * Z => snd (fst x)) (mv_h c).

  (** the memory relation at an action boundary, V's cell record [c] exposed ([MemInvP] hides it) *)
  Definition MemInvPc (F : actxP) (d : DS) (s : PState) (m : mem) (c : vmc) : Prop :=
    exists (LA LBL : list block) (errv : word),
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ PCONSTS_any F m                                                            (* P, inlined design *)
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m /\ librep m d (pws c) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).
  Definition MemInvP (F : actxP) (d : DS) (s : PState) (m : mem) : Prop := exists c : vmc, MemInvPc F d s m c.

  (** the same at a DESTRUCTOR's entry (dsl_hclear's tail jump): V already shows slot [i] cleared ([ArmSpec.hclr i d]) while the
      library representation is still that of [d] with slot [i]'s address word still [pv] — slot [i]'s stream and its blocks are
      what the destructor consumes *)
  Definition MemInvPKc (F : actxP) (i : N) (pv : Z) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) : Prop :=
    exists (errv : word),
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c /\ vm_wf d
      /\ PCONSTS_any F m                                                            (* P, inlined design *)
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m /\ librep m d (set_nthN i (pws c) pv) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).
  Definition MemInvPK (F : actxP) (i : N) (pv : Z) (d : DS) (s : PState) (m : mem) : Prop :=
    exists (c : vmc) (LA LBL : list block), MemInvPKc F i pv d s m c LA LBL.

  (** what an action leaves unchanged: the stack at/above SPF outside the window [W], the input block, image data outside [plib_w] *)
  Definition pclient (F : actxP) (W : Z -> Prop) (a : Z) : Prop :=
    (ac_sp F <= a /\ ~ W a) \/ in_block (ac_lb F) a \/ (PRELRO_LO <= a < GLOBALS_TOP /\ ~ plib_w a).
  Definition presP (F : actxP) (W : Z -> Prop) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> pclient F W a -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
  Definition winVP (F : actxP) (a : Z) : Prop := ac_sp F + P_V_OFF <= a < ac_sp F + P_V_OFF + 648.
  Definition winVSP (F : actxP) (a : Z) : Prop := winVP F a \/ ac_sp F + P_S_OFF <= a < ac_sp F + P_S_OFF + 20.   (* 20 written bytes, pad excluded (as U) *)
  (** P: what an inlined arm may write in target_run's frame: the outgoing-args / temporaries band [SPF, SPF+96) and
      [SPF+288, SPF+1240) = hn, the        band (aliased with arm locals), V, the 56 local bytes below the saves *)
  Definition winArmP (F : actxP) (a : Z) : Prop :=
    (ac_sp F <= a < ac_sp F + P_BANDC_OFF) \/ (ac_sp F + 64 <= a < ac_sp F + P_BAND_OFF) \/ (ac_sp F + 144 <= a < ac_sp F + P_BANDB_OFF)
    \/ (ac_sp F + P_S_OFF <= a < ac_sp F + P_SAVES_OFF).

  (** P: the three junk bands of target_run's frame an INLINED arm may use as its own scratch (outgoing varargs / temporaries
      [SPF, SPF+96), hn + the        band [SPF+288, SPF+536), the locals [SPF+1184, SPF+1240)): handed to the arm as SOME writable
      cells and handed back as SOME writable cells (contents free: they are dead for the spine between frames) *)
  Definition pscratch (F : actxP) (m : mem) : Prop :=
    (exists scr : list byte, rw_cells psegs m (ac_sp F) [CB 48 scr])
    /\ (exists sc2 : list byte, rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
    /\ (exists sc3 : list byte, rw_cells psegs m (ac_sp F + 144) [CB 8 sc3])
    /\ (exists hl : list byte, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl])
    /\ (exists loc : list byte, rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc]).

  (** the standing side conditions on the context *)
  Definition pactx_ok (F : actxP) : Prop :=
    ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
    /\ In (ac_buf F) (ac_lb F).

  (* ------------------------------------------------------------------- *)
  (** *** arm k: the INLINED dsl_step arm of target_run, internal-label form (P, the original image)                       *)
  (* ------------------------------------------------------------------- *)
  (** the register file target_run's loop hands to an arm and wants back: sp, s3, s4, s6..s9, s11 fixed (r2 UBSan PSpFrame.plregs) *)
  Definition arm_regsP (F : actxP) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word) : bvmap 5 word :=
    mkR ra (wz (ac_sp F)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
        (wz P_FNV_BASIS) (wz 8) s5 (wz (ac_sp F + P_VH_OFF)) (wz 255) (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END))
        s10 (wz 1) t3 t4 t5 t6.

  Definition arm_postP (F : actxP) (k : N) (d : DS) (m : mem) (gp tp : word)
      (r : unit * DS) (s' : PState) (ms' : machine_state) : Prop :=
    let '(_, d') := r in
    exists (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (arm_regsP F ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6)
               FR' (wz P_ARM_EXIT) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvP F d' s' m' /\ pscratch F m' /\ presP F (winArmP F) m m'
      /\ fl_rel (Z.of_N k) d d'.
  (** [SpinePure.fl_rel opn d d' := exists rc d4, 0 <= rc <= 2 /\ dinv d4 /\ arm_frame d d4 /\ d' = account_fun opn rc d4]: the arm's
      own step ends in some [d4] with rc, the accounting tail turns it into [d']. *)

  Definition arm_stmtP (k : N) : Prop :=
    forall (F : actxP) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      pactx_ok F -> MemInvP F d s m -> pscratch F m -> dinv d -> arm_room d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->     (* the accounting headroom (budget++ done) *)
      d_nbits d = 0 ->     (* the inlined dsl_flag is compiled knowing nbits = 0 (frame_iterD zeroes it before dtD_step) *)
      gp = wz (ac_gp F) -> tp = wz RATP -> s5 = wz (Z.of_N k) -> frm0 fc ->
      implM psegs (bindD (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) k)
                         (fun r => accountD (Z.of_N k) r) d) s
            (arm_postP F k d m gp tp)
            (MS (arm_regsP F ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6)
                FR (wz (P_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  (** ([dtD_step zlib_targetDP k] is [zstepD k] for k <> 27 and [op_mutateD] for k = 27: one statement shape for all 28 arms;
      the record asks it for k <> 27, [mutate_stmtP] is the k = 27 instance) *)
  Definition mutate_stmtP : Prop := arm_stmtP 27%N.
  (** the x form: [arm_stmtP] with the libc exit cells (Orig/DP/ExitKitU.exit_kitU) as ONE more premise, LAST *)
  Definition arm_stmtPx (k : N) : Prop :=
    forall (F : actxP) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      pactx_ok F -> MemInvP F d s m -> pscratch F m -> dinv d -> arm_room d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
      d_nbits d = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP -> s5 = wz (Z.of_N k) -> frm0 fc -> ExitKitU.exit_kitU m ->
      implM psegs (bindD (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) k)
                         (fun r => accountD (Z.of_N k) r) d) s
            (arm_postP F k d m gp tp)
            (MS (arm_regsP F ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6)
                FR (wz (P_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  Lemma arm_stmtPx_of : forall k, arm_stmtP k -> arm_stmtPx k.
  Proof. intros k H. unfold arm_stmtPx. intros. apply H; assumption. Qed.
  (** the xB form: [arm_stmtPx] with [BudDef.bud_pre] as ONE more premise, LAST, and [BudDef.bud_post] of the result (the
      accounted state: account_fun changes neither d_h nor d_steps) in the post; the record asks this form *)
  Definition arm_stmtPxB (k : N) : Prop :=
    forall (F : actxP) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      pactx_ok F -> MemInvP F d s m -> pscratch F m -> dinv d -> arm_room d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
      d_nbits d = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP -> s5 = wz (Z.of_N k) -> frm0 fc -> ExitKitU.exit_kitU m -> bud_pre d ->
      implM psegs (bindD (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) k)
                         (fun r => accountD (Z.of_N k) r) d) s
            (fun r s' ms' => arm_postP F k d m gp tp r s' ms' /\ bud_post (snd r))
            (MS (arm_regsP F ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6)
                FR (wz (P_ARM_ENTRY k)) fc None m (seg_rom psegs)).

  (* ------------------------------------------------------------------- *)
  (** *** kill: deflateEnd / inflateEnd from dsl_hclear's tail jump       *)
  (* ------------------------------------------------------------------- *)
  (** the arena blocks (headers included) are untouched by a destructor except the victim's 112-byte z_stream at [pv]
      (pf m0070 / su / rl: the bytes just copied into a FRESH arena block survive the eviction's kill) *)
  Definition presA (LA : list block) (pv : Z) (m m' : mem) : Prop :=
    forall a, in_block LA a -> ~ (pv <= a < pv + 112) -> m' (wa a) = m (wa a).
  (*            (su m0100): the post names the entry's cell record [c] (the destructor returns V's cells as they were: they lie above
     its sp), so dsl_hput's tail can re-file through lr_file over the same [pws c] *)
  Definition kill_postP (F : actxP) (LA : list block) (pv : Z) (c : vmc) (dc : DS) (m : mem) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (r : unit * DS) (s' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvPc F (snd r) s' m' c /\ presP F (fun _ => False) m m' /\ presA LA pv m m'
      /\ (forall a, bv_unsigned sp <= a < 2^64 -> m' (wa a) = m (wa a))
      /\ dinv (snd r) /\ kill_frame dc (snd r)
      /\ (forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).   (* keep fix A, as kill_postU *)

  (** the destructor of the stream in slot [i] of [d], entered (tail jump from dsl_hclear, any 16-aligned sp inside the arm stack
      allowance, any even ra) with V's slot already cleared: the D-action runs from [hclr i d] exactly as in DslPrimD.dsl_hclear *)
  Definition kill_stmtP (entry : Z) (act : DS -> Monad.M PState (unit * DS)) (pv : Z) (F : actxP) (i : N) (d : DS) : Prop :=
    forall (s : PState)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc) (LA LBL : list block),
      pactx_ok F -> MemInvPKc F i pv d s m c LA LBL -> dinv d ->
      ac_sp F - ARM_STACK_P + KILL_STACK_P <= bv_unsigned sp <= ac_sp F -> bv_unsigned sp mod 16 = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP -> bv_unsigned ra mod 2 = 0 -> a0 = wz pv -> frm0 fc ->
      implM psegs (act (hclr i d)) s (kill_postP F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz entry) fc None m (seg_rom psegs)).

  (* ------------------------------------------------------------------- *)
  (** *** serialize: dsl_serialize(kind, p, n, &S) for the library kinds   *)
  (* ------------------------------------------------------------------- *)
  (** S at entry: { h = FNV basis; n = 0; truncated = 0 } at SPF + 296 (P); at exit: the stream's accepted prefix folded/counted/flagged *)
  Definition PS_cells0 (m : mem) (F : actxP) : Prop :=
    rw_cells psegs m (ac_sp F + P_S_OFF) [C8 (wz fnv_basis); C8 (wz 0); C4 (wz 0)].
  Definition PS_cellsN (m : mem) (F : actxP) (stream : list Z) : Prop :=
    let acc := firstn (Z.to_nat 4194304) stream in
    rw_cells psegs m (ac_sp F + P_S_OFF)
      [C8 (wz (fnv64 acc)); C8 (wz (zlength acc)); C4 (wz (if zlength stream <=? 4194304 then 0 else 1))].   (* over Z (su m0027: the nat literal blows the stack) *)

  Definition ser_postP (F : actxP) (m : mem) (stream : list Z) (d : DS) (s : PState) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvP F d s m' /\ PS_cellsN m' F stream /\ presP F (winVSP F) m m'.

  (** slot [i]'s payload [o] of kind [kind] with handle size [n]; a1 = the slot's address word as V holds it ([MemInvPc] exposes
      V's cell record); the action is SILENT (no event, D-state unchanged) *)
  Definition ser_stmtP (kind : Z) (streamf : DS -> zobj -> Z -> option (list Z)) : Prop :=
    forall (F : actxP) (d : DS) (s : PState) (c : vmc) (i : N) (o : zobj) (n : Z) (stream : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      pactx_ok F -> MemInvPc F d s m c -> dinv d -> PS_cells0 m F ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream ->
      sp = wz (ac_sp F) -> gp = wz (ac_gp F) -> tp = wz RATP -> (ra = wz P_SER_RA_SNAP \/ ra = wz P_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (ac_sp F + P_S_OFF) -> frm0 fc ->
      evt psegs (ser_postP F m stream d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz P_DSL_SERIALIZE) fc None m (seg_rom psegs)).

  (** the original has no patch 13: the K_DEF serializer always returns its stream *)
  Definition ser_def_streamf (d : DS) (o : zobj) (n : Z) : option (list Z) :=
    match o with ZO_def z ds => Some (zser_def (d_t d) n z ds) | _ => None end.
  Definition ser_inf_streamf (d : DS) (o : zobj) (n : Z) : option (list Z) :=
    match o with ZO_inf z st => Some (zser_inf (d_t d) n z st) | _ => None end.
  (** K_RAW / K_ZBUF: the handle's own bytes (closable in M1b by walking dsl_ser_bytes        ) *)
  Definition ser_bytes_streamf (d : DS) (o : zobj) (n : Z) : option (list Z) :=
    match o with ZO_raw bs | ZO_zbuf bs => Some bs | _ => None end.

  (* ------------------------------------------------------------------- *)
  (** *** The record                                                      *)
  (* ------------------------------------------------------------------- *)
  (** "after dsl_begin" on the D-side (the statics / scratch-block CELLS are stated concretely with su's dsl_begin segment R3 in
      DslSpec/SpineStmtU: sc_in/out/dict/win = the four fresh zeroed arena blocks' payload addresses or 0, ihdr zero) *)
  Definition begun_ok (m : mem) (d : DS) : Prop :=
    Forall (fun e => e = h_empty) (d_h d) /\ d_blocks d = [] /\ zt_heads (d_t d) = [] /\ zt_ibufs (d_t d) = [] /\ zt_ihdr (d_t d) = 0
    /\ 1 <= zt_next_hid (d_t d).   (* LibRepU revision 3 (          ): text-identical to ArmStmtU.begun_ok *)
  (** the arena blocks of [d] as heap blocks (names agree, in order) *)
  Definition arena_blocks_of (d : DS) (LA : list block) : Prop :=
    map (fun b : block => fst (fst b)) LA = map fst (d_arena d).

  (** route X on P (          , LUX_SLOT_TFP_P; ArmStmtU's twin): the FILE law of a byte object, no longer a field of
      [arm_machP]: a byte filer takes it as a hypothesis, runs at LibRepP's [librepPH HA] (where it holds) and is lifted by
      [LibRepP.arm_stmtP_of_H]. The old premises stay word for word; appended LAST: a library          before the payload's
      grant at the same table, whose arena list is the present one without the granted block, and the payload fresh (apart
      from dsl.c's statics and that older non-scratch arena) *)
  Definition lr_file_stmt : Prop :=
    forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
        (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> 0 < pv < 2^64 -> bytes_at psegs m pv (to_bytes bs) ->
        (exists p A t, In (p, A, t) (pay_arena LA) /\ pv = A + 16 /\ 16 + zlength bs <= t) ->
        (* LibRepU revision             the new word differs from every other occupied slot's word *)
        (forall j, (j < 16)%N -> j <> i -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv) ->
        forall (m0 : mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> d_t d0 = d_t d -> LA = blk :: LA0 ->
        (forall a, pv <= a < pv + zlength bs -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ in_block (lib_arena LA0) a) ->
        librep m (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})) (set_nthN i ps pv) LA LBL.

  Record arm_machP : Prop := mkArmMachP {
    (** laws of the opaque representation the spine needs *)
    (* framing: memory that agrees with [m] on the library's blocks, the NON-SCRATCH arena blocks' payloads ([lib_arena]: not sc_in /
       sc_out / sc_dict, whose contents the arms overwrite freely) and the library statics represents the same *)
    lr_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> librep m' d ps LA LBL;
    (*            (pf m0099): the FINE frame — the statics disjunct shrunk to dsl.c's own 88-byte block (the     tick counter cell,
       which every ticked library call changes, lies inside the coarse statics range) *)
    lr_frame_s : forall m m' d ps LA LBL, librep m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> librep m' d ps LA LBL;
    (* the spine's own D-state updates (counters, cursor, bits, out_*, digest, the ghost fields) are invisible to it *)
    lr_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
        librep m d' ps LA LBL;
    (* clearing a slot that holds NO library payload (empty / K_RAW / K_ZBUF) keeps it; for K_DEF / K_INF slots the destructor
       premises below take over from the UNCLEARED [d] ([MemInvPK]) — a representation may insist that every block is some slot's *)
    lr_clear : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
        librep m (hclr i d) (set_nthN i ps 0) LA LBL;
    (* a fresh arena block (dsl_zalloc: zeroed, joins the head of the chain and of [LA]) is invisible to it *)
    lr_arena : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
        d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL;   (* 1st premise dropped           , rl m0050 *)
    (* route X on P (          , LUX_SLOT_TFP_P): the byte FILE law left the record: [lr_file_stmt] above, an arm hypothesis *)
    (* [comment removed for export]
 *)
    (* after dsl_begin: the statics hold the four fresh ZEROED scratch blocks (or 0), ihdr is zero, no handle is live, no library block *)
    (* REVISED            (gs LibRepU/LibRepP: a CONCRETE representation constrains the statics' ihdr bytes and sc_win's cells, so
       the begin law takes the memory facts dsl_begin leaves — su's BegunU / rl's BegunP carry them — and the D-side shape) *)
    lr_begin : forall m d ps (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (cs40 : list cell),
        begun_ok m d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat -> zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 ->
        cells_size cs40 = 40%nat -> rw_cells psegs m PDSL_STATICS cs40 ->
        rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->    (* [comment removed for export] *)
        rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
        rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
        librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [];
    (* once every slot is cleared (end of teardown) the library holds no block *)
    lr_empty : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [];
    (* dsl.c's statics block (sc_in/out/dict/win, ihdr: 88 bytes at PDSL_STATICS) is always some cells (dsl_end overwrites it blind) *)
    lr_statics : forall m d ps LA LBL, librep m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs;
    (* [comment removed for export] *)
    lr_fa_ready : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]];
    (* the K_RAW / K_ZBUF payloads: [n] bytes at the slot's address word, inside a NON-SCRATCH arena block *)
    lr_bytes : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
        h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
        h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
        /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t;
    (* a live slot's kind and payload constructor agree; its [p] cell is what [hp] says *)
    lr_kinds : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs));
    lr_hp_none : forall pv, hp None pv <-> pv = 0;
    lr_hp_some : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv;   (* rl m0050 *)
    lr_hp_nz : forall o pv, hp (Some o) pv -> 0 < pv;   (* rl m0080: a live slot's word is non-null *)
    (* a library stream's z_stream struct (112 bytes at the slot's word) sits inside a NON-SCRATCH arena block (pf m0085: disjointness
       from a fresh block when using [presA]) *)
    lr_zstrm : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
        lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t;
    (** the 27 library arms *)
    am_step : forall k, (k < 28)%N -> k <> 27%N -> arm_stmtPxB k;   (* the inlined xB form above *)
    (** the two destructors (entered with the z_stream's address [pv] of the stream in slot [i]) *)
    am_kill_def : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
        kill_stmtP P_DEFLATE_END (zkill_def z ds) pv F i d;
    am_kill_inf : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
        kill_stmtP P_INFLATE_END (zkill_inf z st) pv F i d;
    (** the two library serializers *)
    am_ser_def : ser_stmtP K_DEF ser_def_streamf;
    am_ser_inf : ser_stmtP K_INF ser_inf_streamf;
    (** the two byte-object serializers (dsl_ser_bytes on the handle's arena block: M2's [librep]/[hp] say where the bytes sit) *)
    am_ser_raw : ser_stmtP K_RAW ser_bytes_streamf;
    am_ser_zbuf : ser_stmtP K_ZBUF ser_bytes_streamf;
    (**            Orig r1 (          ), appended last: the model z_serD refuses a K_DEF stream when patch 13 window check
        fires (DslZlibD.dslp_win13); the ORIGINAL has no such check, so the representation must show it never fires at a
        represented stream (the carrier: srep_def carries ZdRdiDefU.dsk_rdi, and ZdNoGuardU.rdi_win13_false) *)
    lr_ser_nowin13 : forall m d ps LA LBL i z ds, librep m d ps LA LBL ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false
  }.
End ArmStmtP.
